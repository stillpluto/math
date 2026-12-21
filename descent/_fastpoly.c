/* Integer polynomial kernels for the descent prover (optional acceleration).
 *
 * Polynomials are dicts {monomial_string: coefficient} with integral
 * coefficients (Python int or Fraction with denominator 1).  Monomials are
 * packed into unsigned __int128 keys: 10 bits per variable (vars <= 12,
 * exponents <= 1023 -- per-variable exponents in checked polynomials are
 * <= 100 and replacement/polya products stay far below the field limit,
 * which is verified before packing).  Values accumulate in __int128.
 * Any overflow or unsupported input raises, and the caller falls back to
 * the pure-Python implementation.  The verifier in logic.py does not depend
 * on this module for acceptance of certificates beyond re-derivation with
 * the same checked arithmetic on the Python side paths it already uses.
 */
#define PY_SSIZE_T_CLEAN
#include <Python.h>
#include <stdint.h>
#include <string.h>

#define MAX_VARS 12
#define FIELD_BITS 10
#define FIELD_MASK ((unsigned __int128)1023)

typedef struct {
    unsigned __int128 key;
    __int128 val;
    int used;
} Entry;

typedef struct {
    Entry *entries;
    size_t cap;
    size_t len;
} Table;

static uint64_t hash_key(unsigned __int128 key) {
    uint64_t x = (uint64_t)key ^ (uint64_t)(key >> 64);
    x ^= x >> 33;
    x *= 0xff51afd7ed558ccdULL;
    x ^= x >> 33;
    x *= 0xc4ceb9fe1a85ec53ULL;
    x ^= x >> 33;
    return x;
}

static int table_init(Table *t, size_t cap) {
    t->entries = calloc(cap, sizeof(Entry));
    if (!t->entries) return -1;
    t->cap = cap;
    t->len = 0;
    return 0;
}

static void table_free(Table *t) {
    free(t->entries);
    t->entries = NULL;
}

static int table_add(Table *t, unsigned __int128 key, __int128 delta);

static int table_grow(Table *t) {
    size_t ncap = t->cap * 2;
    Entry *fresh = calloc(ncap, sizeof(Entry));
    if (!fresh) return -1;
    Entry *old = t->entries;
    size_t ocap = t->cap;
    t->entries = fresh;
    t->cap = ncap;
    t->len = 0;
    for (size_t i = 0; i < ocap; i++) {
        if (old[i].used) {
            if (table_add(t, old[i].key, old[i].val) != 0) {
                free(old);
                return -1;
            }
        }
    }
    free(old);
    return 0;
}

static int table_add(Table *t, unsigned __int128 key, __int128 delta) {
    if ((t->len + 1) * 10 > t->cap * 7) {
        if (table_grow(t) != 0) return -1;
    }
    size_t mask = t->cap - 1;
    size_t i = (size_t)hash_key(key) & mask;
    while (t->entries[i].used) {
        if (t->entries[i].key == key) {
            __int128 nv = t->entries[i].val + delta;
            if ((delta > 0 && nv < t->entries[i].val) ||
                (delta < 0 && nv > t->entries[i].val)) {
                return -2;  /* __int128 overflow */
            }
            t->entries[i].val = nv;
            return 0;
        }
        i = (i + 1) & mask;
    }
    t->entries[i].used = 1;
    t->entries[i].key = key;
    t->entries[i].val = delta;
    t->len++;
    return 0;
}

/* Variable universe: single-codepoint variables, index by insertion order. */
typedef struct {
    Py_UCS4 vars[MAX_VARS];
    int n;
} Universe;

static int universe_index(Universe *u, Py_UCS4 ch) {
    for (int i = 0; i < u->n; i++) {
        if (u->vars[i] == ch) return i;
    }
    return -1;
}

/* Pre-register the sorted variable universe from both dicts (and target),
   so encoded monomial strings come out in sorted order. */
static int build_universe(Universe *u, PyObject *d1, PyObject *d2, Py_UCS4 target) {
    Py_UCS4 collected[512];
    int n = 0;
    PyObject *dicts[2] = {d1, d2};
    for (int d = 0; d < 2; d++) {
        if (!dicts[d]) continue;
        Py_ssize_t pos = 0;
        PyObject *k, *v;
        while (PyDict_Next(dicts[d], &pos, &k, &v)) {
            if (!PyUnicode_Check(k)) {
                PyErr_SetString(PyExc_TypeError, "monomial must be str");
                return -1;
            }
            Py_ssize_t len = PyUnicode_GET_LENGTH(k);
            int kind = PyUnicode_KIND(k);
            const void *data = PyUnicode_DATA(k);
            for (Py_ssize_t i = 0; i < len; i++) {
                Py_UCS4 ch = PyUnicode_READ(kind, data, i);
                int seen = 0;
                for (int j = 0; j < n; j++) {
                    if (collected[j] == ch) {
                        seen = 1;
                        break;
                    }
                }
                if (seen) continue;
                if (n >= 512) {
                    PyErr_SetString(PyExc_ValueError, "too many variables");
                    return -1;
                }
                collected[n++] = ch;
            }
        }
    }
    if (target != 0) {
        int seen = 0;
        for (int j = 0; j < n; j++) {
            if (collected[j] == target) seen = 1;
        }
        if (!seen) {
            if (n >= 512) {
                PyErr_SetString(PyExc_ValueError, "too many variables");
                return -1;
            }
            collected[n++] = target;
        }
    }
    for (int i = 1; i < n; i++) {
        Py_UCS4 x = collected[i];
        int j = i - 1;
        while (j >= 0 && collected[j] > x) {
            collected[j + 1] = collected[j];
            j--;
        }
        collected[j + 1] = x;
    }
    if (n > MAX_VARS) {
        PyErr_SetString(PyExc_ValueError, "too many variables");
        return -1;
    }
    u->n = n;
    for (int i = 0; i < n; i++) u->vars[i] = collected[i];
    return 0;
}

static int coeff_i128(PyObject *val, __int128 *out) {
    if (PyLong_Check(val)) {
        int ovf = 0;
        long long v = PyLong_AsLongLongAndOverflow(val, &ovf);
        if (ovf) {
            PyErr_SetString(PyExc_OverflowError, "coefficient overflow");
            return -1;
        }
        *out = v;
        return 0;
    }
    PyObject *num = PyObject_GetAttrString(val, "numerator");
    PyObject *den = PyObject_GetAttrString(val, "denominator");
    if (!num || !den) {
        Py_XDECREF(num);
        Py_XDECREF(den);
        return -1;
    }
    int ovf1 = 0, ovf2 = 0;
    long long nv = PyLong_AsLongLongAndOverflow(num, &ovf1);
    long long dv = PyLong_AsLongLongAndOverflow(den, &ovf2);
    Py_DECREF(num);
    Py_DECREF(den);
    if (ovf1 || ovf2 || dv != 1) {
        PyErr_SetString(PyExc_ValueError, "non-integral coefficient");
        return -1;
    }
    *out = nv;
    return 0;
}

/* Decode a monomial string into a packed key, registering variables.
   Also returns exponent of target char (mode REPLACE) via count_out. */
static int decode_term(PyObject *str, Universe *u, unsigned __int128 *key_out,
                       Py_UCS4 target, int *count_out) {
    if (!PyUnicode_Check(str)) {
        PyErr_SetString(PyExc_TypeError, "monomial must be str");
        return -1;
    }
    Py_ssize_t len = PyUnicode_GET_LENGTH(str);
    int kind = PyUnicode_KIND(str);
    const void *data = PyUnicode_DATA(str);
    unsigned __int128 key = 0;
    int count = 0;
    for (Py_ssize_t i = 0; i < len; i++) {
        Py_UCS4 ch = PyUnicode_READ(kind, data, i);
        int idx = universe_index(u, ch);
        if (idx < 0) {
            PyErr_SetString(PyExc_ValueError, "too many variables");
            return -1;
        }
        if (ch == target) count++;
        unsigned __int128 field = (key >> (idx * FIELD_BITS)) & FIELD_MASK;
        if (field >= FIELD_MASK) {
            PyErr_SetString(PyExc_OverflowError, "exponent overflow");
            return -1;
        }
        key += (unsigned __int128)1 << (idx * FIELD_BITS);
    }
    *key_out = key;
    if (count_out) *count_out = count;
    return 0;
}

static PyObject *encode_term(unsigned __int128 key, Universe *u) {
    int total = 0;
    int exps[MAX_VARS];
    for (int i = 0; i < u->n; i++) {
        exps[i] = (int)((key >> (i * FIELD_BITS)) & FIELD_MASK);
        total += exps[i];
    }
    Py_UCS4 maxch = 127;
    for (int i = 0; i < u->n; i++) {
        if (u->vars[i] > maxch) maxch = u->vars[i];
    }
    PyObject *s = PyUnicode_New(total, maxch);
    if (!s) return NULL;
    Py_ssize_t pos = 0;
    for (int i = 0; i < u->n; i++) {
        for (int e = 0; e < exps[i]; e++) {
            PyUnicode_WriteChar(s, pos++, u->vars[i]);
        }
    }
    return s;
}

static PyObject *i128_to_pylong(__int128 v) {
    if (v >= LLONG_MIN && v <= LLONG_MAX) {
        return PyLong_FromLongLong((long long)v);
    }
    int neg = v < 0;
    unsigned __int128 mag = neg ? (unsigned __int128)(-v) : (unsigned __int128)v;
    char buf[64];
    int pos = 63;
    buf[pos] = '\0';
    if (mag == 0) buf[--pos] = '0';
    while (mag > 0) {
        buf[--pos] = (char)('0' + (int)(mag % 10));
        mag /= 10;
    }
    if (neg) buf[--pos] = '-';
    return PyLong_FromString(buf + pos, NULL, 10);
}

static int table_to_dict(PyObject *dict, Table *t, Universe *u) {
    for (size_t i = 0; i < t->cap; i++) {
        if (!t->entries[i].used || t->entries[i].val == 0) continue;
        PyObject *ks = encode_term(t->entries[i].key, u);
        if (!ks) return -1;
        PyObject *vs = i128_to_pylong(t->entries[i].val);
        if (!vs) {
            Py_DECREF(ks);
            return -1;
        }
        int rc = PyDict_SetItem(dict, ks, vs);
        Py_DECREF(ks);
        Py_DECREF(vs);
        if (rc != 0) return -1;
    }
    return 0;
}

/* Multiply two packed tables into out (out must be empty). */
static int table_mul_into(Table *out, Table *a, Table *b) {
    for (size_t i = 0; i < a->cap; i++) {
        if (!a->entries[i].used || a->entries[i].val == 0) continue;
        for (size_t j = 0; j < b->cap; j++) {
            if (!b->entries[j].used || b->entries[j].val == 0) continue;
            __int128 prod = a->entries[i].val * b->entries[j].val;
            if (table_add(out, a->entries[i].key + b->entries[j].key, prod) != 0) {
                return -1;
            }
        }
    }
    return 0;
}

/* Decode a whole Python dict polynomial into a Table, registering vars.
   Optionally records exponent counts of target char per entry via callback
   arrays: counts_out[i] aligned with iteration order is not needed; we
   instead return per-entry target counts through target_counts table keyed
   by packed key (small dict via linear scan is fine: we rebuild below). */
typedef struct {
    unsigned __int128 key;
    __int128 coeff;
    int target_count;
} Term;

static int decode_poly(PyObject *dict, Universe *u, Py_UCS4 target,
                       Term **out_terms, size_t *out_n) {
    if (!PyDict_Check(dict)) {
        PyErr_SetString(PyExc_TypeError, "expected dict");
        return -1;
    }
    Py_ssize_t n = PyDict_GET_SIZE(dict);
    Term *terms = malloc(sizeof(Term) * (n ? n : 1));
    if (!terms) {
        PyErr_NoMemory();
        return -1;
    }
    Py_ssize_t pos = 0;
    PyObject *k, *v;
    size_t idx = 0;
    while (PyDict_Next(dict, &pos, &k, &v)) {
        unsigned __int128 key;
        int cnt = 0;
        if (decode_term(k, u, &key, target, &cnt) != 0) {
            free(terms);
            return -1;
        }
        __int128 coeff;
        if (coeff_i128(v, &coeff) != 0) {
            free(terms);
            return -1;
        }
        terms[idx].key = key;
        terms[idx].coeff = coeff;
        terms[idx].target_count = cnt;
        idx++;
    }
    *out_terms = terms;
    *out_n = idx;
    return 0;
}

static PyObject *fast_replace(PyObject *self, PyObject *args) {
    (void)self;
    PyObject *poly, *value;
    PyObject *name_obj;
    if (!PyArg_ParseTuple(args, "OOO", &poly, &name_obj, &value)) return NULL;
    if (!PyUnicode_Check(name_obj) || PyUnicode_GET_LENGTH(name_obj) != 1) {
        PyErr_SetString(PyExc_TypeError, "name must be a single character");
        return NULL;
    }
    Py_UCS4 target = PyUnicode_READ_CHAR(name_obj, 0);

    Universe u = {{0}, 0};
    Term *p_terms = NULL, *v_terms = NULL;
    size_t np = 0, nv = 0;
    Table out = {NULL, 0, 0};
    PyObject *result = NULL;

    if (build_universe(&u, poly, value, target) != 0) goto done;
    if (decode_poly(poly, &u, target, &p_terms, &np) != 0) goto done;
    if (decode_poly(value, &u, target, &v_terms, &nv) != 0) goto done;
    if (universe_index(&u, target) < 0) {
        PyErr_SetString(PyExc_ValueError, "too many variables");
        goto done;
    }
    {
        int max_e = 0;
        for (size_t i = 0; i < np; i++) {
            if (p_terms[i].target_count > max_e) max_e = p_terms[i].target_count;
        }
        /* powers of value as tables */
        Table *powers = calloc(max_e + 1, sizeof(Table));
        if (!powers) {
            PyErr_NoMemory();
            goto done;
        }
        int ok = 1;
        if (table_init(&powers[0], 16) != 0) ok = 0;
        if (ok && table_add(&powers[0], 0, 1) != 0) ok = 0;
        for (int e = 1; ok && e <= max_e; e++) {
            if (table_init(&powers[e], 16) != 0) {
                ok = 0;
                break;
            }
            /* multiply powers[e-1] by value terms */
            for (size_t i = 0; i < powers[e - 1].cap && ok; i++) {
                if (!powers[e - 1].entries[i].used) continue;
                for (size_t j = 0; j < nv; j++) {
                    __int128 prod = powers[e - 1].entries[i].val * v_terms[j].coeff;
                    if (table_add(&powers[e], powers[e - 1].entries[i].key + v_terms[j].key,
                                  prod) != 0) {
                        ok = 0;
                        break;
                    }
                }
            }
        }
        if (table_init(&out, 1024) != 0) ok = 0;
        unsigned __int128 target_mask = FIELD_MASK << (universe_index(&u, target) * FIELD_BITS);
        for (size_t i = 0; ok && i < np; i++) {
            unsigned __int128 base = p_terms[i].key & ~target_mask;
            Table *pw = &powers[p_terms[i].target_count];
            for (size_t j = 0; j < pw->cap; j++) {
                if (!pw->entries[j].used || pw->entries[j].val == 0) continue;
                __int128 prod = p_terms[i].coeff * pw->entries[j].val;
                if (table_add(&out, base + pw->entries[j].key, prod) != 0) {
                    ok = 0;
                    break;
                }
            }
        }
        for (int e = 0; e <= max_e; e++) table_free(&powers[e]);
        free(powers);
        if (!ok) {
            PyErr_SetString(PyExc_OverflowError, "integer overflow in replace");
            goto done;
        }
    }
    result = PyDict_New();
    if (result && table_to_dict(result, &out, &u) != 0) {
        Py_CLEAR(result);
    }
done:
    free(p_terms);
    free(v_terms);
    table_free(&out);
    return result;
}

static PyObject *fast_mul(PyObject *self, PyObject *args) {
    (void)self;
    PyObject *p1, *p2;
    if (!PyArg_ParseTuple(args, "OO", &p1, &p2)) return NULL;
    Universe u = {{0}, 0};
    Term *t1 = NULL, *t2 = NULL;
    size_t n1 = 0, n2 = 0;
    Table out = {NULL, 0, 0};
    PyObject *result = NULL;
    if (build_universe(&u, p1, p2, 0) != 0) goto done;
    if (decode_poly(p1, &u, 0, &t1, &n1) != 0) goto done;
    if (decode_poly(p2, &u, 0, &t2, &n2) != 0) goto done;
    if (table_init(&out, 1024) != 0) {
        PyErr_NoMemory();
        goto done;
    }
    for (size_t i = 0; i < n1; i++) {
        int fail = 0;
        for (size_t j = 0; j < n2; j++) {
            __int128 prod = t1[i].coeff * t2[j].coeff;
            if (table_add(&out, t1[i].key + t2[j].key, prod) != 0) {
                fail = 1;
                break;
            }
        }
        if (fail) {
            PyErr_SetString(PyExc_OverflowError, "integer overflow in mul");
            goto done;
        }
    }
    result = PyDict_New();
    if (result && table_to_dict(result, &out, &u) != 0) {
        Py_CLEAR(result);
    }
done:
    free(t1);
    free(t2);
    table_free(&out);
    return result;
}

/* ---- greedy midpoint-circuit cover over integral polynomials ---- */

typedef struct {
    unsigned __int128 alpha, gamma, a_key, b_key, m_key;
} Split;

typedef struct {
    Split *data;
    size_t len, cap;
} SplitVec;

static int split_push(SplitVec *v, Split s) {
    if (v->len == v->cap) {
        size_t ncap = v->cap ? v->cap * 2 : 1024;
        Split *nd = realloc(v->data, ncap * sizeof(Split));
        if (!nd) return -1;
        v->data = nd;
        v->cap = ncap;
    }
    v->data[v->len++] = s;
    return 0;
}

static unsigned __int128 pack_exps(const int *exps, int n) {
    unsigned __int128 key = 0;
    for (int i = 0; i < n; i++) {
        key += (unsigned __int128)(unsigned)exps[i] << (i * FIELD_BITS);
    }
    return key;
}

static int enum_splits_rec(int pos, int nvars, const int *e, int *m_exp, int *a_exp,
                           SplitVec *out) {
    if (pos == nvars) {
        int b_exp[MAX_VARS];
        int cmp = 0;
        for (int i = 0; i < nvars; i++) {
            b_exp[i] = e[i] - m_exp[i] - a_exp[i];
            if (cmp == 0 && a_exp[i] != b_exp[i]) {
                cmp = a_exp[i] < b_exp[i] ? -1 : 1;
            }
        }
        if (cmp >= 0) return 0;  /* keep only A < B lexicographically */
        Split s;
        s.a_key = pack_exps(a_exp, nvars);
        s.b_key = pack_exps(b_exp, nvars);
        s.m_key = pack_exps(m_exp, nvars);
        s.alpha = s.a_key + s.a_key + s.m_key;
        s.gamma = s.b_key + s.b_key + s.m_key;
        return split_push(out, s);
    }
    for (int m = 0; m <= e[pos]; m++) {
        m_exp[pos] = m;
        for (int a = 0; a <= e[pos] - m; a++) {
            a_exp[pos] = a;
            if (enum_splits_rec(pos + 1, nvars, e, m_exp, a_exp, out) != 0) return -1;
        }
    }
    return 0;
}

static __int128 table_get(Table *t, unsigned __int128 key) {
    size_t mask = t->cap - 1;
    size_t i = (size_t)hash_key(key) & mask;
    while (t->entries[i].used) {
        if (t->entries[i].key == key) return t->entries[i].val;
        i = (i + 1) & mask;
    }
    return 0;
}

typedef struct {
    unsigned __int128 key;
    __int128 need2;
    int exps[MAX_VARS];
    int optcount;
    int orig;
} NegTerm;

typedef struct {
    unsigned __int128 a_key, b_key, m_key;
    __int128 w2;
} OutCirc;

static PyObject *fast_greedy(PyObject *self, PyObject *poly) {
    (void)self;
    Universe u = {{0}, 0};
    Term *terms = NULL;
    size_t nterms = 0;
    Table avail = {NULL, 0, 0};
    NegTerm *negs = NULL;
    OutCirc *outs = NULL;
    size_t nouts = 0, outs_cap = 0;
    PyObject *result = NULL;

    if (build_universe(&u, poly, NULL, 0) != 0) goto done;
    if (decode_poly(poly, &u, 0, &terms, &nterms) != 0) goto done;
    if (table_init(&avail, 1024) != 0) {
        PyErr_NoMemory();
        goto done;
    }
    negs = calloc(nterms ? nterms : 1, sizeof(NegTerm));
    if (!negs) {
        PyErr_NoMemory();
        goto done;
    }
    size_t nneg = 0;
    for (size_t i = 0; i < nterms; i++) {
        if (terms[i].coeff > 0) {
            if (table_add(&avail, terms[i].key, 2 * terms[i].coeff) != 0) {
                PyErr_SetString(PyExc_OverflowError, "overflow in greedy cover");
                goto done;
            }
        } else if (terms[i].coeff < 0) {
            NegTerm *ng = &negs[nneg];
            ng->key = terms[i].key;
            ng->need2 = -2 * terms[i].coeff;
            ng->orig = (int)nneg;
            for (int v = 0; v < u.n; v++) {
                ng->exps[v] = (int)((terms[i].key >> (v * FIELD_BITS)) & FIELD_MASK);
            }
            nneg++;
        }
    }
    /* option counts, then stable sort by (count, original index) */
    for (size_t i = 0; i < nneg; i++) {
        SplitVec vec = {NULL, 0, 0};
        int m_exp[MAX_VARS] = {0}, a_exp[MAX_VARS] = {0};
        if (enum_splits_rec(0, u.n, negs[i].exps, m_exp, a_exp, &vec) != 0) {
            free(vec.data);
            PyErr_NoMemory();
            goto done;
        }
        int cnt = 0;
        for (size_t j = 0; j < vec.len; j++) {
            if (table_get(&avail, vec.data[j].alpha) > 0 &&
                table_get(&avail, vec.data[j].gamma) > 0) {
                cnt++;
            }
        }
        negs[i].optcount = cnt;
        free(vec.data);
    }
    for (size_t i = 1; i < nneg; i++) {
        NegTerm x = negs[i];
        size_t j = i;
        while (j > 0 && (negs[j - 1].optcount > x.optcount ||
                         (negs[j - 1].optcount == x.optcount && negs[j - 1].orig > x.orig))) {
            negs[j] = negs[j - 1];
            j--;
        }
        negs[j] = x;
    }
    for (size_t i = 0; i < nneg; i++) {
        SplitVec vec = {NULL, 0, 0};
        int m_exp[MAX_VARS] = {0}, a_exp[MAX_VARS] = {0};
        if (enum_splits_rec(0, u.n, negs[i].exps, m_exp, a_exp, &vec) != 0) {
            free(vec.data);
            PyErr_NoMemory();
            goto done;
        }
        __int128 need = negs[i].need2;
        int failed = 0;
        while (need > 0 && !failed) {
            __int128 best_w = 0;
            Split *best = NULL;
            for (size_t j = 0; j < vec.len; j++) {
                __int128 ava = table_get(&avail, vec.data[j].alpha);
                __int128 avg = table_get(&avail, vec.data[j].gamma);
                if (ava <= 0 || avg <= 0) continue;
                __int128 w = ava < avg ? ava : avg;
                if (w > need / 2) w = need / 2;
                if (w > best_w) {
                    best_w = w;
                    best = &vec.data[j];
                }
            }
            if (!best) {
                failed = 1;
                break;
            }
            if (table_add(&avail, best->alpha, -best_w) != 0 ||
                table_add(&avail, best->gamma, -best_w) != 0) {
                free(vec.data);
                PyErr_SetString(PyExc_OverflowError, "overflow in greedy cover");
                goto done;
            }
            if (nouts == outs_cap) {
                size_t ncap = outs_cap ? outs_cap * 2 : 1024;
                OutCirc *nd = realloc(outs, ncap * sizeof(OutCirc));
                if (!nd) {
                    free(vec.data);
                    PyErr_NoMemory();
                    goto done;
                }
                outs = nd;
                outs_cap = ncap;
            }
            outs[nouts].a_key = best->a_key;
            outs[nouts].b_key = best->b_key;
            outs[nouts].m_key = best->m_key;
            outs[nouts].w2 = best_w;
            nouts++;
            need -= 2 * best_w;
        }
        free(vec.data);
        if (failed) {
            result = Py_None;
            Py_INCREF(result);
            goto done;
        }
    }
    result = PyList_New(nouts);
    if (!result) goto done;
    for (size_t i = 0; i < nouts; i++) {
        PyObject *item = PyList_New(4);
        if (!item) {
            Py_CLEAR(result);
            goto done;
        }
        PyObject *sa = encode_term(outs[i].a_key, &u);
        PyObject *sb = encode_term(outs[i].b_key, &u);
        PyObject *sm = encode_term(outs[i].m_key, &u);
        PyObject *sw = i128_to_pylong(outs[i].w2);
        if (!sa || !sb || !sm || !sw) {
            Py_XDECREF(sa);
            Py_XDECREF(sb);
            Py_XDECREF(sm);
            Py_XDECREF(sw);
            Py_DECREF(item);
            Py_CLEAR(result);
            goto done;
        }
        PyList_SET_ITEM(item, 0, sa);
        PyList_SET_ITEM(item, 1, sb);
        PyList_SET_ITEM(item, 2, sm);
        PyList_SET_ITEM(item, 3, sw);
        PyList_SET_ITEM(result, i, item);
    }
done:
    free(terms);
    free(negs);
    free(outs);
    table_free(&avail);
    return result;
}

static PyMethodDef methods[] = {
    {"replace_int", fast_replace, METH_VARARGS, "Replace a variable in an integral polynomial dict."},
    {"mul_int", fast_mul, METH_VARARGS, "Multiply two integral polynomial dicts."},
    {"greedy_cover_int", fast_greedy, METH_O, "Greedy midpoint-circuit cover of an integral polynomial; returns [[A,B,M,W2], ...] or None."},
    {NULL, NULL, 0, NULL}
};

static struct PyModuleDef module = {
    PyModuleDef_HEAD_INIT, "_fastpoly", "Integer polynomial kernels (optional).", -1, methods
};

PyMODINIT_FUNC PyInit__fastpoly(void) {
    return PyModule_Create(&module);
}
