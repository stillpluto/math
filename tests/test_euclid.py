import copy
import unittest
from fractions import Fraction
from pathlib import Path

from descent import discocheck as dc, euclid

GAUSS = ((1, 0, 1), (1, 0, 0, -1, 0, 1, 1, 0), (1, 0))
EISENSTEIN = ((1, -1, 1), (1, 0, 0, -1, 0, 1, 1, -1), (1, 0))
SQRT3_ORDER = ((1, 0, 3), (1, 0, 0, -3, 0, 1, 1, 0), (1, 0))


class EuclidTests(unittest.TestCase):
    def test_voronoi_exact_values(self):
        expected = {(1, 0, 1): Fraction(1, 2), (1, -1, 1): Fraction(1, 3),
                    (1, 0, 3): Fraction(1), (1, -1, 2): Fraction(4, 7),
                    (1, 0, 2): Fraction(3, 4), (1, -1, 3): Fraction(9, 11)}
        for form, value in expected.items():
            with self.subTest(form=form):
                exact, point = dc.voronoi_upper_bound(form)
                self.assertEqual(exact, value)
                self.assertTrue(dc.verify_lower_bound(form, point, value))

    def test_discriminant_alone_does_not_determine_M(self):
        # 同判别式 -16 的两个二次型给出不同的 M（形式层面）。
        self.assertEqual(dc.voronoi_upper_bound((2, 0, 2))[0], Fraction(1))
        self.assertEqual(dc.voronoi_upper_bound((1, 0, 4))[0], Fraction(5, 4))

    def test_classify_fixtures(self):
        cache = {}
        for (form, law, unit), status, m in (
                (GAUSS, 'PROVED', Fraction(1, 2)),
                (EISENSTEIN, 'PROVED', Fraction(1, 3)),
                (SQRT3_ORDER, 'DISPROVED', Fraction(1))):
            with self.subTest(form=form):
                cert = euclid.classify(form, law, unit, cache)
                self.assertEqual(cert['status'], status)
                self.assertEqual(Fraction(*cert['M']['lower']), m)
                self.assertTrue(dc.verify_euclidean_certificate(cert))

    def test_tampered_certificates_rejected(self):
        cert = euclid.classify(*GAUSS, {})
        for tamper in (
                lambda c: c['M'].update(lower=[3, 4]),
                lambda c: c['covering'].update(upper=[1, 4]),
                lambda c: c.update(status='DISPROVED'),
                lambda c: c.update(conjugation=[[1, 1], [0, 1], [0, 1], [1, 1]])):
            bad = copy.deepcopy(cert)
            tamper(bad)
            self.assertFalse(dc.verify_euclidean_certificate(bad))

    def test_classify_rings_counts(self):
        analysed = [{'form': list(f), 'law': list(l), 'unit': list(u),
                     'associative': True, 'unit_integral': True}
                    for f, l, u in (GAUSS, EISENSTEIN, SQRT3_ORDER)]
        result = euclid.classify_rings(analysed)
        self.assertEqual(result['counts'], {'PROVED': 2, 'DISPROVED': 1, 'UNKNOWN': 0})
        for cert in result['certificates']:
            self.assertTrue(dc.verify_euclidean_certificate(cert))

    def test_euclid_does_not_import_old_searcher(self):
        source = Path(euclid.__file__).read_text(encoding='utf-8')
        imports = [line for line in source.splitlines()
                   if line.startswith(('from ', 'import '))]
        self.assertFalse(any('search' in line or 'binary' in line for line in imports),
                         imports)


if __name__ == '__main__':
    unittest.main()
