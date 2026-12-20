// 统一输入符号，使用本地字体排版初等数学表达式和递降报告。
export function normalize(source) {
  const raised = '⁰¹²³⁴⁵⁶⁷⁸⁹';
  return source.trim().replace(/[⁰¹²³⁴⁵⁶⁷⁸⁹]+/g,
    s => '^' + [...s].map(c => raised.indexOf(c)).join(''))
    .replaceAll('**', '^').replaceAll('＝', '=').replaceAll('＋', '+')
    .replaceAll('−', '-').replaceAll('≤','<=').replaceAll('≥','>=')
    .replaceAll('≠','!=').replaceAll('∣','|').replaceAll('×','*').replaceAll('÷','/')
    .replaceAll('（','(').replaceAll('）',')').replaceAll('，',',').replaceAll('；',';');
}

export function element(tag, cls = '', value = '') {
  const el = document.createElement(tag);
  if (cls) el.className = cls;
  if (value !== '') el.textContent = String(value);
  return el;
}

export function formula(source) {
  const math = element('span', 'math');
  const text = source.replace(/\\(?:cdot|gcd|le|ge|equiv|qquad|pmod)\b\s*/g, token => ({
    cdot:'·', gcd:'gcd', le:'≤', ge:'≥', equiv:'≡', qquad:' 　', pmod:' mod '
  })[token.slice(1).trim()]).replaceAll('<=','≤').replaceAll('>=','≥').replaceAll('!=','≠')
    .replaceAll('*','·').replaceAll('|','∣').replaceAll('-','−');
  const pattern = /\^\{?(\d+)\}?|\\overline\{([^}]+)\}|\\bar\s*([a-zA-Z])|[A-Za-z][a-zA-Z0-9]*|\s*([+−=<>≤≥≠≡∣])\s*|\s*·\s*|./gu;
  for (const [raw, sup, line, bar, op] of text.matchAll(pattern)) {
    if (sup) math.append(element('sup', '', sup));
    else if (line || bar) math.append(element('i', 'over', line || bar));
    else if (op) math.append(' ' + op + ' ');
    else if (raw.includes('·')) math.append(' · ');
    else if (/^[A-Za-z]/.test(raw) && !['gcd','mod','sum'].includes(raw)) math.append(element('i','',raw));
    else math.append(raw);
  }
  return math;
}

export function appendText(el, source) {
  for (const [i, part] of source.split('$').entries()) {
    if (i % 2) el.append(formula(part));
    else el.append(part);
  }
}

export function factText(source) {
  const text = element('span');
  for (const part of source.split(/([\u3400-\u9fff，。、「」]+)/)) {
    if (/[\u3400-\u9fff，。、「」]/.test(part)) text.append(part);
    else if (part) text.append(formula(part));
  }
  return text;
}

// 仅处理 report.markdown 输出的标题、段落、公式和统计表，不执行 HTML。
export function report(markdown) {
  const fragment = document.createDocumentFragment();
  let display = false, table = null;
  for (const line of markdown.split('\n')) {
    if (!line) continue;
    if (line === '$$') { display = !display; continue; }
    if (display) {
      const block = element('div','equation-block');
      block.append(formula(line));
      fragment.append(block);
      continue;
    }
    if (line.startsWith('|')) {
      if (/^\|[\s|:-]+$/.test(line)) continue;
      const header = !table;
      if (!table) {
        table = element('table');
        const outer = element('div','table-wrap');
        outer.append(table);
        fragment.append(outer);
      }
      const row = table.insertRow();
      for (const raw of line.slice(1,-1).split('|')) {
        const cell = element(header?'th':'td');
        appendText(cell, raw.trim());
        row.append(cell);
      }
      continue;
    }
    table = null;
    const heading = line.match(/^(#{1,6}) (.*)$/);
    const el = element(heading?'h'+heading[1].length:'p');
    const body = heading ? heading[2] : line;
    const ref = body.match(/^(.*)\[([^\]]+)\]\((https:\/\/[^)]+)\)(.*)$/);
    if (ref) {
      appendText(el, ref[1]);
      const a = element('a','',ref[2]);
      a.href = ref[3]; a.target = '_blank'; a.rel = 'noopener noreferrer';
      el.append(a, ref[4]);
    } else appendText(el, body);
    fragment.append(el);
  }
  return fragment;
}
