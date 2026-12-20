import {element, formula, report, factText, appendText} from './math.js';
import {SearchTree, actions, label} from './tree.js';
import {triangleFigure} from './triangle.js';

const $ = id => document.getElementById(id);
const icons = {
  help:'M12 22a10 10 0 1 0 0-20 10 10 0 1 0 0 20M9 9a3 3 0 1 1 5 2.3c-1.8 1.3-2 1.5-2 2.7m0 3h.01',
  down:'m6 9 6 6 6-6', plus:'M5 12h14M12 5v14', minus:'M5 12h14',
  play:'M6 4l13 8-13 8Z',pause:'M6 5h4v14H6zM14 5h4v14h-4z',stop:'M5 5h14v14H5z',
  next:'M17 5v14M6 5l10 7-10 7Z',prev:'M7 5v14M18 5 8 12l10 7Z',
  reset:'M3 5v6h6m-6 0a9 9 0 1 1 2 7',download:'M12 3v12m-5-5 5 5 5-5M4 16v4h16v-4',
  doc:'M5 2h9l5 5v15H5zM14 2v6h5M9 12h6m-6 4h6', code:'m8 7-5 5 5 5m8-10 5 5-5 5M14 4l-4 16',
  nodes:'M8 12h4m0-6v12m0-12h4m-4 12h4M3 10h5v4H3zM16 4h5v4h-5zM16 16h5v4h-5z',
  undo:'M9 4 3 10l6 6M4 10h10a6 6 0 0 1 0 12h-2',
  layers:'M12 2 2 7l10 5 10-5zM2 12l10 5 10-5M2 17l10 5 10-5',
  timer:'M21 13a9 9 0 1 1-18 0 9 9 0 1 1 18 0M9 2h6m-3 6v5l3 2',
  tree:'M10 3h4v4h-4zM3 16h5v5H3zM16 16h5v5h-5zM12 7v5m-7 4v-4h14v4',
  list:'M3 5h1m4 0h13M3 12h1m4 0h13M3 19h1m4 0h13',
  copy:'M8 8h13v13H8zM16 8V3H3v13h5', fit:'M3 9V3h6m6 0h6v6m0 6v6h-6m-6 0H3v-6',
  x:'m6 6 12 12M6 18 18 6',ok:'M12 22a10 10 0 1 0 0-20 10 10 0 1 0 0 20m-4-10 3 3 5-6',
  info:'M12 22a10 10 0 1 0 0-20 10 10 0 1 0 0 20m0-10v4m0-8h.01'
};
function icon(name) {
  const ns='http://www.w3.org/2000/svg',svg=document.createElementNS(ns,'svg');
  svg.setAttribute('viewBox','0 0 24 24');
  svg.setAttribute('class','icon i-'+name);
  svg.setAttribute('aria-hidden','true');
  const path=document.createElementNS(ns,'path');
  path.setAttribute('d',icons[name]);
  svg.append(path);return svg;
}
document.querySelectorAll('[data-icon]').forEach(i=>i.replaceWith(icon(i.dataset.icon)));

const generalRules = [
  ['REUSE','定理复用','自动匹配已核验的实数不等式，检查代入后的前提与幂比较。'],
  ['FACTORIZE','多项式分解','用已知等式消元，尝试提取平方及非负因子。需要平方非负和乘积符号。'],
  ['SCALE_DOWN','齐次式递降','搜索能推出公因数的模数，尝试同比缩小正整数解。需要整除同余和无穷递降。'],
  ['ORDER','大小分类','按选中变量的全部大小顺序分类，包含相等情形。'],
  ['SYMMETRY','对称复用','仅在全部前提和目标均保持不变时复用证明。'],
  ['AUX','差变量','用已知大小关系构造新的非负差变量。'],
  ['LEMMA','辅助命题','将目标按非负变量的幂分组，逐个搜索系数非负的证明。'],
  ['IDENTITY','等式与展开','通过多项式展开、整理与恒等关系核验结论。'],
  ['COMBINE','关系组合','组合已知等式及不等式，推导新的关系。'],
  ['COEFF','系数非负','各项系数均为非负且每个变量均非负时直接成立。'],
  ['OVERLAY','中点电路覆盖','用 (A-B)²·M 型电路覆盖负系数，可配合 Pólya 乘子。'],
  ['SQUARE','平方非负','尝试利用平方非负建立不等式。'],
  ['PRODUCT','乘积符号','利用因子符号确定乘积的符号。'],
  ['RESIDUE','整除同余','依据整数的整除关系与剩余类推理。'],
  ['INDUCTION','数学归纳','对有限和的恒等关系尝试归纳证明。'],
  ['DESCENT','无穷递降','尝试由最小正整数解构造更小的解。'],
  ['WITNESS','反例搜索','验证是否有满足全部条件并违背结论的取值。'],
  ['ALTITUDE','作高','从几何条件出发添加垂线，建立新的三角形关系。'],
  ['SIMILAR','相似三角形','利用三角形相似关系推出对应边的比例。']
];
const descentRules = [
  ['EQ','等式变形','代入等量，展开、合并和消去相同的项。'],
  ['DIV','整除关系','利用整除关系引入正整数商。'],
  ['POW','幂的整除','从同次幂的整除关系推出底数的整除关系。'],
  ['GCD','最大公因数','考察两个同次幂的底数能否同时约分。'],
  ['COP','互素推理','推导更多互素关系，为拆分乘积检查前提。'],
  ['MOD','同余推理','比较剩余类，确定奇偶或排除不可能的分支。'],
  ['CASE','分类讨论','分别证明所有可能情况，包括对称分支。'],
  ['ORD','大小比较','把已证不等式连接起来，检查是否严格下降。'],
  ['MIN','最小解','从最小解出发寻找更小解。所有递降搜索都需要这条规则。'],
  ['PY','勾股参数化','将本原勾股数改写成两个互素参数的表达式。需要平方积拆分等规则。'],
  ['SQ','平方积拆分','乘积是平方数且各因子两两互素时，每个因子都是平方数。'],
  ['POWER','高次幂拆分','将互素乘积的拆分推广到更高次幂。'],
  ['CONJ','平方差消项','把和式与差式相乘，消去交叉项。'],
  ['FACTOR','因式分解','找出齐次式中的一次因子，并检查因子的公共素因子。'],
  ['NORM','整数对范数','利用整数对乘法，展开二次型的所有可能参数分支。']
];
const rules = [...generalRules,...descentRules];
const domainNames={real:'实数',integer:'整数',natural:'非负整数',positive:'正整数'};
const examples = [
  ['勾股定理','AC² + BC² = AB²','三角形 ABC，∠C = 90°','real','已知三角形 ABC，∠C = 90°，求证 AC² + BC² = AB²'],
  ['莫茨金多项式','x^4*y^2+x^2*y^4+1>=3*x^2*y^2','','real'],
  ['零和三变量乘积上界','(a^2+b^2+c^2)^3>=54*a^2*b^2*c^2','a+b+c=0','real'],
  ['平方和方程无正整数解','x^2+y^2!=3*z^2','','positive'],
  ['三元均值不等式','(a+b+c)^3 >= 27abc','a>=0, b>=0, c>=0','real'],
  ['舒尔不等式（三次）','a(a-b)(a-c)+b(b-a)(b-c)+c(c-a)(c-b)>=0','a>=0, b>=0, c>=0','real'],
  ['非负数的平方比较','a^2 >= b^2','a >= b\nb >= 0','real'],
  ['反例 · 去掉非负条件','a^2 >= b^2','a >= b','real'],
  ['不等式传递','a >= c','a >= b\nb >= c','real'],
  ['用和与积求平方和','x^2 + y^2 = 58','x + y = 10\nxy = 21','real'],
  ['配方与平方非负','x^2 + y^2 >= 2xy','','real'],
  ['代数恒等式','(a+b)^2 = a^2+2ab+b^2','','real'],
  ['整除与同余','6 | n^3-n','','integer'],
  ['平方和公式','sum(k,1,n,k^2)=n*(n+1)*(2n+1)/6','','natural'],
  ['费马大定理 · 三次','x^3 + y^3 != z^3','','positive'],
  ['费马大定理 · 四次','x^4 + y^4 != z^4','','positive'],
  ['混合幂方程无解','x^4 + y^2 != z^4','','positive'],
  ['反例 · 勾股数','x^2 + y^2 != z^2','','positive']
];
const formatNumber=new Intl.NumberFormat('zh-CN');
const form=$('settings'), range=$('cursor');
const tree=new SearchTree($('drawing'),$('tip'),chooseNode);
let config, request=null, run, current=0, cursor=0, selected=0, view='tree';
let clock=0, playing=0, follow=true, frame=0, logIndex=0;
let mode='whole', lastField=$('text'), composition=false, waiting=false;
let parsed=null, pending=null, parseTimer=0, linked=null, cleared=null, domainBeforeInference=null;

function connected(online) {
  $('engine').className=online?'online':'offline';
  $('engine').lastElementChild.textContent=online?'本地引擎已连接':'连接中断';
}
function installRules() {
  if (!config.rules.every(r=>rules.some(([id])=>r===id))) throw new Error('规则清单已更新，请刷新页面。');
  $('rules').replaceChildren();
  $('descent-rules').replaceChildren();
  $('glossary').replaceChildren();
  for (const [id,name,description] of rules) {
    if (!config.rules.includes(id)) continue;
    const item=element('label','rule'), input=element('input');
    input.type='checkbox';input.name='rule';input.value=id;input.checked=true;
    item.title=id+' · '+description;
    item.append(input,element('span','',name));
    $(generalRules.some(([code])=>code===id)?'rules':'descent-rules').append(item);
    $('glossary').append(element('dt','',name+' · '+id),element('dd','',description));
  }
}
function searchSettings(){
  return {
    max_depth:$('depth').valueAsNumber,
    generalize:$('generalize').checked,reverse:$('reverse').checked,
    rules:new FormData(form).getAll('rule')
  };
}
function options(problem){
  return {given:problem.given.join('\n'),goal:problem.goal,domain:problem.domain,...searchSettings()};
}
function validate(opts) {
  if (!Number.isInteger(opts.max_depth)||opts.max_depth<0||opts.max_depth>30) return '搜索深度需要是 0 至 30 的整数。';
  return '';
}
function inputPayload(){
  const domain=$('domain').value;
  return mode==='whole'?{domain,text:$('text').value}:{domain,given:$('given').value,goal:$('goal').value};
}
function inputKey(){return JSON.stringify(inputPayload())}
function splitKey(){return JSON.stringify([$('given').value,$('goal').value])}
function wholeText(given,goal){
  return given.trim()?'已知 '+given+'\n求证 '+goal:goal;
}
function grow(field){
  if(field.closest('[hidden]'))return;
  field.style.height='auto';
  field.style.height=(field.scrollHeight+2)+'px';
}
function growEditor(){
  for(const field of [$('text'),$('given'),$('goal')])grow(field);
}
function clearError(){
  for(const id of ['text','given','goal','domain','depth'])$(id).removeAttribute('aria-invalid');
  $('parse-error').hidden=true;
  $('suggest-domain').hidden=true;
}
function showParseError(error){
  $('parse-result').hidden=true;
  $('parse-status').textContent='请检查题目';
  $('parse-preview').className='invalid';
  $('parse-error').hidden=false;
  $('parse-error-text').textContent=error.error;
  const field=$(error.field|| (mode==='whole'?'text':'goal'));
  field?.setAttribute('aria-invalid','true');
  const suggestion=error.suggest_domain;
  if(domainNames[suggestion]){
    $('suggest-domain').textContent='改用'+domainNames[suggestion];
    $('suggest-domain').hidden=false;
    $('suggest-domain').onclick=()=>{
      domainBeforeInference=null;
      $('domain').value=suggestion;
      invalidateDraft();
    };
  }
}
function showPreview(problem){
  clearError();
  const host=$('parse-result');
  $('parse-preview').className='recognized';
  $('parse-status').textContent=problem.kind==='geometry'?'已识别 · 平面几何':'已识别 · '+domainNames[problem.domain];
  host.replaceChildren();
  if(problem.given.length){
    const conditions=element('span','preview-part');
    conditions.append(element('span','preview-label','已知'));
    for(const [i,line] of problem.given.entries()){
      if(i)conditions.append('，');
      conditions.append(factText(line));
    }
    host.append(conditions);
  }else host.append(element('span','preview-label','无额外条件'));
  const conclusion=element('span','preview-part');
  conclusion.append(element('span','preview-label','求证'),formula(problem.goal));
  host.append(conclusion);
  const pair=problem.kind==='algebra'&&[...problem.given,problem.goal].join(' ').match(/[A-Z]{2}/);
  if(pair){
    const side=pair[0];
    host.append(element('span','preview-label',side+' 按 '+side.split('').join(' × ')+
      ' 计算。若指边长，请在条件里写明三角形及角的关系。'));
  }
  host.hidden=false;
}
function invalidateDraft(){
  clearTimeout(parseTimer);
  const key=inputKey();
  if(pending?.key!==key){pending?.controller.abort();pending=null}
  if(parsed?.key!==key)parsed=null;
  clearError();
  if(parsed?.problem)showPreview(parsed.problem);
  else {
    $('parse-preview').className='';
    $('parse-status').textContent='等待识别…';
    $('parse-result').hidden=true;
    parseTimer=setTimeout(()=>parseLatest(),220);
  }
  refreshForm();
}
async function parseLatest(){
  clearTimeout(parseTimer);
  const payload=inputPayload(), key=JSON.stringify(payload);
  if(parsed?.key===key&&parsed.problem)return parsed.problem;
  if(pending?.key===key)return pending.promise;
  pending?.controller.abort();
  const controller=new AbortController();
  const entry={key,controller};
  pending=entry;
  const promise=(async()=>{
    try{
      clearError();
      $('parse-preview').className='';
      $('parse-status').textContent='识别中…';
      const response=await fetch('/api/parse',{method:'POST',signal:controller.signal,
        headers:{'Content-Type':'application/json'},body:key});
      const data=await response.json();
      if(inputKey()!==key||pending!==entry)return null;
      if(!response.ok){
        parsed={key,error:data};showParseError(data);refreshForm();return null;
      }
      parsed={key,problem:data};
      showPreview(data);refreshForm();
      return data;
    }catch(error){
      if(inputKey()!==key||pending!==entry||controller.signal.aborted)return null;
      showParseError({error:'暂时无法识别题目，请检查本地引擎连接。'});
      refreshForm();return null;
    }finally{
      if(pending===entry)pending=null;
    }
  })();
  entry.promise=promise;
  return promise;
}
function setMode(next){
  mode=next;
  $('whole-input').hidden=next!=='whole';
  $('split-input').hidden=next!=='split';
  for(const button of document.querySelectorAll('[data-mode]'))
    button.setAttribute('aria-pressed',String(button.dataset.mode===next));
  lastField=next==='whole'?$('text'):$('goal');
  growEditor();
  invalidateDraft();
}
async function switchMode(next){
  if(mode===next||composition)return;
  if(next==='split'){
    const key=inputKey(), raw=$('text').value, wholeDomain=$('domain').value;
    const paired=linked?.whole===raw&&linked.wholeDomain===wholeDomain;
    let splitDomain=wholeDomain;
    if(!raw.trim()){
      $('given').value='';$('goal').value='';
    }else if(paired){
      splitDomain=linked.splitDomain;
    }else{
      const problem=await parseLatest();
      if(inputKey()!==key||mode!=='whole')return;
      if(problem){
        $('given').value=problem.given.join('\n');$('goal').value=problem.goal;
        splitDomain=problem.domain;
      }else{
        $('given').value='';$('goal').value=raw;
      }
    }
    if(splitDomain!==wholeDomain)domainBeforeInference??=wholeDomain;
    $('domain').value=splitDomain;
    linked={whole:raw,split:splitKey(),wholeDomain,splitDomain};
  }else {
    const splitDomain=$('domain').value;
    const paired=linked?.split===splitKey()&&linked.splitDomain===splitDomain;
    $('text').value=paired?linked.whole:wholeText($('given').value,$('goal').value);
    const wholeDomain=paired?linked.wholeDomain:splitDomain;
    $('domain').value=wholeDomain;
    if(wholeDomain===domainBeforeInference)domainBeforeInference=null;
    linked={whole:$('text').value,split:splitKey(),wholeDomain,splitDomain};
  }
  setMode(next);
}
for(const button of document.querySelectorAll('[data-mode]'))button.onclick=()=>switchMode(button.dataset.mode);
for(const field of [$('text'),$('given'),$('goal')]){
  field.addEventListener('focus',()=>lastField=field);
  field.addEventListener('compositionstart',()=>{
    composition=true;clearTimeout(parseTimer);
    pending?.controller.abort();pending=null;parsed=null;
    clearError();$('parse-preview').className='';
    $('parse-status').textContent='输入中…';$('parse-result').hidden=true;
    refreshForm();
  });
  field.addEventListener('compositionend',()=>{composition=false;grow(field);invalidateDraft()});
  field.addEventListener('input',e=>{
    grow(field);cleared=null;$('undo-clear').hidden=true;
    if(!composition&&!e.isComposing)invalidateDraft();
  });
}
window.addEventListener('resize',growEditor);
function insertSymbol(button){
  const field=lastField;
  field.focus();
  const start=field.selectionStart,end=field.selectionEnd,selection=field.value.slice(start,end);
  const insert=button.dataset.insert;
  let value=insert, caret=start+insert.length;
  if(button.dataset.wrap==='power'){
    const base=selection?(selection.length===1?selection:'('+selection+')'):
      /[\p{L}\p{N})）]$/u.test(field.value.slice(0,start))?'':'x';
    value=base+insert;caret=start+value.length;
  }else if(button.dataset.wrap==='pair'){
    value='('+selection+')';caret=start+value.length-(selection?0:1);
  }
  field.setRangeText(value,start,end,'end');
  field.setSelectionRange(caret,caret);
  field.dispatchEvent(new Event('input',{bubbles:true}));
}
for(const button of document.querySelectorAll('[data-insert]')){
  button.addEventListener('pointerdown',e=>e.preventDefault());
  button.onclick=()=>{if(!composition)insertSymbol(button)};
}
$('clear').onclick=()=>{
  if(!$('text').value&&!$('given').value&&!$('goal').value)return;
  cleared={mode,text:$('text').value,given:$('given').value,goal:$('goal').value,domain:$('domain').value,domainBeforeInference,linked};
  $('text').value=$('given').value=$('goal').value='';
  linked=null;
  if(domainBeforeInference)$('domain').value=domainBeforeInference;
  domainBeforeInference=null;
  $('undo-clear').hidden=false;
  growEditor();invalidateDraft();lastField.focus();
};
$('undo-clear').onclick=()=>{
  if(!cleared)return;
  const saved=cleared;cleared=null;
  $('undo-clear').hidden=true;
  for(const id of ['text','given','goal'])$(id).value=saved[id];
  $('domain').value=saved.domain;domainBeforeInference=saved.domainBeforeInference;
  linked=saved.linked;setMode(saved.mode);lastField.focus();
};
function message(text,kind='') {
  $('message').hidden=!text;
  $('message').className=kind;
  $('message').textContent=text;
}
function status(kind,text) {
  const badge=$('state');
  badge.className=kind;
  badge.replaceChildren(kind==='success'?icon('ok'):kind==='busy'?element('i','pulse'):icon('info'),text);
}
function showHypotheses(opts) {
  const host=$('hypotheses'), givens=element('span','givens');
  const parts=opts.given.split('\n').filter(line=>line.trim());
  host.replaceChildren(element('span','domain',run?.kind==='geometry'?'平面几何':'变量范围 · '+domainNames[opts.domain]));
  if(parts.length){
    givens.append(element('span','','已知'));
    for(const [i,line] of parts.entries()){
      if(i)givens.append('，');
      givens.append(factText(line));
    }
    host.append(givens);
  } else host.append(element('span','','无额外条件'));
}
function refreshForm() {
  const opts=searchSettings(), count=opts.rules.length;
  const total=config?.rules.length??rules.length;
  const legacyCount=opts.rules.filter(id=>descentRules.some(([code])=>code===id)).length;
  const legacyTotal=$('descent-rules').querySelectorAll('input').length;
  $('count').textContent=count+' / '+total;
  $('descent-count').textContent=legacyCount+' / '+legacyTotal;
  $('select-rules').textContent=count===total?'全不选':'全选';
  $('depth-range').style.setProperty('--percent',+$('depth-range').value/30*100+'%');
  $('less').disabled=opts.max_depth<=0;
  $('more').disabled=opts.max_depth>=30;
  $('start').disabled=!config||waiting;
  if (!run) return;
  const changed=!parsed?.problem||parsed.key!==inputKey()||
    JSON.stringify(options(parsed.problem))!==JSON.stringify(run.options);
  form.classList.toggle('changed',changed);
  $('result-caption').textContent=changed?'上次搜索结果':'搜索结果';
  $('equation').hidden=!changed;
  $('hypotheses').hidden=!changed;
  showMessage();
}
function depth(n) {
  $('depth').value=Math.max(0,Math.min(30,n));
  $('depth-range').value=$('depth').value;
  refreshForm();
}
$('less').onclick=()=>depth(Number($('depth').value)-1);
$('more').onclick=()=>depth(Number($('depth').value)+1);
$('depth-range').oninput=()=>depth(+$('depth-range').value);
form.addEventListener('input',e=>{
  if(e.target===$('domain')){domainBeforeInference=null;invalidateDraft();return}
  if(e.target===$('depth')&&$('depth').value!=='') $('depth-range').value=$('depth').value;
  if(e.target!==$('depth-range'))refreshForm();
});
$('select-rules').onclick=()=>{
  if(!config)return;
  const all=searchSettings().rules.length===config.rules.length;
  for(const item of form.querySelectorAll('[name=rule]'))item.checked=!all;
  refreshForm();
};
function loadExample(example) {
  const [,goal,given,domain,text]=example;
  $('goal').value=goal;
  $('given').value=given;
  $('domain').value=domain;
  $('text').value=text??wholeText(given,goal);
  linked={whole:$('text').value,split:splitKey(),wholeDomain:domain,splitDomain:domain};
  domainBeforeInference=null;
  cleared=null;$('undo-clear').hidden=true;
  growEditor();invalidateDraft();
}
$('reset').onclick=()=>{
  domainBeforeInference=null;
  $('domain').value='real';
  for (const item of form.querySelectorAll('[name=rule]'))item.checked=true;
  $('descent-settings').open=false;
  $('generalize').checked=true;
  $('reverse').checked=false;
  depth(config?.defaultDepth??11);
  invalidateDraft();
};
function menusOff() {
  document.querySelectorAll('.menu').forEach(m=>m.hidden=true);
  document.querySelectorAll('[aria-controls]').forEach(b=>b.setAttribute('aria-expanded','false'));
}
for (const btn of document.querySelectorAll('[aria-controls]')) {
  btn.onclick=()=>{
    const menu=$(btn.getAttribute('aria-controls')), open=menu.hidden;
    menusOff();
    if(open){menu.hidden=false;btn.setAttribute('aria-expanded','true')}
  };
}
document.addEventListener('click',e=>{if(!e.target.closest('.menu-box')) menusOff()});
document.addEventListener('keydown',e=>{
  if(e.key==='Escape')menusOff();
  if((e.metaKey||e.ctrlKey)&&e.key==='Enter'&&!$('help').open&&!composition&&!e.isComposing&&e.keyCode!==229) {
    e.preventDefault();
    if(!request&&config)form.requestSubmit();
  }
});
if(!/Mac/.test(navigator.platform))$('key').textContent='Ctrl ↵';
for (const example of examples) {
  const [name,source]=example;
  const button=element('button');
  button.type='button';
  button.append(element('span','',name),formula(source));
  button.onclick=()=>{
    menusOff();loadExample(example);lastField.focus();
  };
  $('examples').append(button);
}
$('help-open').onclick=()=>$('help').showModal();
$('help-close').onclick=()=>$('help').close();
$('help').onclick=e=>{if(e.target===$('help'))$('help').close()};

function showMessage() {
  if (!run) return;
  const result=run.result;
  if (run.error) return message(run.error,'warning');
  if (result?.status==='unknown') {
    let why=result.exhausted?
      '当前规则和搜索范围内未找到证明。':'已达到深度上限，仍有分支未能证明。';
    const causes=Object.keys(result.blockers??{});
    const cause=causes.find(k=>k.includes('规则未启用')||k.includes('上限')) ||
      causes.findLast(k=>!k.includes('未找到反例')) || causes[0];
    if (cause) why+=' '+cause+'。';
    return message(why+' 命题尚未解决。','warning');
  }
  if (result?.status==='disproved') {
    const assignments=Object.entries(result.counterexample??{}).map(([v,value])=>v+' = '+value);
    return message('反例'+(assignments.length?'（'+assignments.join('，')+'）':'')+'满足已知条件，并违背结论。','warning');
  }
  message('');
}

function changeTab(next) {
  view=next;
  pause();
  if(next==='log'&&!request){logIndex=0;$('events').scrollTop=0}
  for (const btn of document.querySelectorAll('[data-view]')){
    btn.setAttribute('aria-pressed',String(btn.dataset.view===next));
    $(btn.dataset.view).hidden=btn.dataset.view!==next;
  }
  $('round').parentElement.hidden=next==='proof';
  $('copy').hidden=next!=='proof'||!run?.result?.markdown;
  render();
}
document.querySelectorAll('[data-view]').forEach(b=>b.onclick=()=>changeTab(b.dataset.view));

function addRound(event) {
  const round={target:event.target,limit:event.limit,nodes:[],events:[],deepest:0,finished:false,expanded:false,counter:false,general:false,factNodes:new Map()};
  run.rounds.push(round);
  const idx=run.rounds.length-1;
  const text='第 '+(idx+1)+' 轮 · 深度 '+event.limit;
  const choice=new Option(text+' · '+event.target,idx);
  $('round').append(choice);
  if(follow){current=idx;cursor=0;selected=0;logIndex=0}
}
function receive(event) {
  if (event.type==='error') throw new Error(event.error);
  if (event.type==='start'){
    run.candidates=event.candidates;
    $('equation').replaceChildren(formula(run.options.goal));
    return;
  }
  if (event.type==='round'){addRound(event);return}
  const r=run.rounds.at(-1);
  if (event.type==='visit'){
    const node=event;
    node.index=r.nodes.length;
    node.up=node.parent===null?null:run.nodes[node.parent];
    node.children=[];
    if(node.up)node.up.children.push(node);
    r.deepest=Math.max(r.deepest,node.depth);
    if(node.closure==='COUNTER')r.counter=true;
    if(generalRules.some(([code])=>code===node.op)||node.facts.some(rec=>rec.detail))r.general=true;
    run.deepest=Math.max(run.deepest,node.depth);
    run.nodes[node.id]=node;
    r.nodes.push(node);r.events.push(node);
    for(const rec of node.facts)if(!r.factNodes.has(rec.id))r.factNodes.set(rec.id,node.index);
    if(follow){cursor=node.index;selected=cursor}
  } else if (event.type==='backtrack'||event.type==='blocked'){
    if(event.type==='backtrack')run.backs++;
    r.events.push(event);
  } else if (event.type==='round_end'){
    r.finished=true;r.counts=event.counts;r.kept=event.kept.length;
    for(const id of event.kept)run.nodes[id].kept=true;
    if(follow&&event.kept.length){
      const leaf=r.nodes.find(n=>n.kept&&['GOAL','COUNTER','MIN'].includes(n.closure));
      if(leaf)selected=leaf.index;
    }
  } else if(event.type==='done'){
    run.result=event;
  }
}

function showStats(){
  const result=run?.result;
  $('visits').textContent=formatNumber.format(result?.totals.visited??(run?run.nodes.length-1:0));
  $('backs').textContent=formatNumber.format(result?.totals.backtracks??run?.backs??0);
  $('reached').textContent=(result?.depth??run?.deepest??0)+' 步';
  const elapsed=result?.elapsed_ms??run?.elapsed??(run?performance.now()-run.start:0);
  $('time').textContent=elapsed>1000?(elapsed/1000).toFixed(2)+' s':Math.round(elapsed)+' ms';
}
function selectRound(i) {
  pause();
  current=i;logIndex=0;
  const r=run.rounds[i];
  cursor=selected=Math.max(0,r.nodes.length-1);
  follow=!request;
  render();
}
$('round').onchange=()=>selectRound(+$('round').value);
$('follow').onclick=()=>{
  selectRound(run.rounds.length-1);follow=true;render();
};
function chooseNode(i){
  pause(); follow=false;
  const r=run.rounds[current];
  if(!r.nodes[i].kept)r.expanded=true;
  selected=i;cursor=Math.max(i,cursor);render();
}
function seek(i) {
  const r=run?.rounds[current];
  if(!r?.nodes.length)return;
  r.expanded=true;
  follow=false;cursor=Math.min(Math.max(0,i),r.nodes.length-1);selected=cursor;render();
}
$('density').onclick=()=>{
  const r=run.rounds[current];
  r.expanded=!r.expanded;
  if(!r.expanded && !r.nodes[selected].kept)selected=r.nodes.findLast(n=>n.kept).index;
  tree.fit();render();
};
function pause() {
  clearTimeout(playing); playing=0;
  $('play').replaceChildren(icon('play'));
  $('play').title='回放本轮';$('play').setAttribute('aria-label','回放本轮');
}
function tick() {
  const r=run.rounds[current];
  if(cursor>=r.nodes.length-1){pause();return}
  const step=r.nodes.length>1000?Math.ceil(r.nodes.length/800):1;
  const delay=(r.nodes[cursor].kept?630:r.nodes.length>140?58:240)/Number($('speed').value);
  playing=setTimeout(()=>{seek(cursor+step);tick()},delay);
}
$('play').onclick=()=>{
  if(playing){pause();return}
  const r=run.rounds[current];
  if(cursor===r.nodes.length-1)seek(0);
  $('play').replaceChildren(icon('pause'));
  $('play').title='暂停回放';$('play').setAttribute('aria-label','暂停回放');
  tick();
};
$('prev').onclick=()=>{pause();seek(cursor-1)};
$('next').onclick=()=>{pause();seek(cursor+1)};
range.oninput=()=>{pause();seek(+range.value)};
$('zoom-in').onclick=()=>tree.zoom(1.4);
$('zoom-out').onclick=()=>tree.zoom(1/1.4);
$('fit').onclick=()=>tree.fit();

function inspect(node,r) {
  const top=$('node-head'),body=$('node-facts');
  top.replaceChildren();body.replaceChildren();
  if(!node){top.textContent=request?'正在等待搜索状态…':'本次没有访问任何状态';return}
  const name=actions[node.op]||node.op;
  const outcomes={MIN:'找到更小解',FALSE:'条件矛盾',GOAL:'推出结论',SUBGOAL:'子目标成立',COUNTER:'找到反例'};
  const outcome=outcomes[node.closure]||(!r.finished?'':node.kept?'保留在结果中':'未入选');
  top.append(element('strong','',name),element('span','numeric','节点 '+(node.index+1)+' · 深度 '+node.depth));
  if(outcome)top.append(element('span',node.kept?'kept':'',outcome));
  if(node.up){
    const parent=element('button','link','上级节点');
    parent.type='button';parent.onclick=()=>chooseNode(node.up.index);top.append(parent);
  }
  if(node.facts.length&&r.general){
    for(const rec of node.facts){
      const row=element('div','fact-row'), statement=element('div','fact-statement');
      statement.append(factText(rec.fact));
      if(rec.id!==undefined)statement.append(element('span','fact-id','事实 #'+rec.id));
      row.append(statement);
      if(rec.detail){
        const detail=element('p','fact-detail');
        appendText(detail,rec.detail);
        row.append(detail);
      }
      if(rec.from?.length){
        const refs=element('div','fact-refs');
        refs.append('推理依据');
        for(const id of rec.from){
          const index=r.factNodes.get(id);
          if(index===undefined||index===node.index)refs.append(element('span','','#'+id));
          else{
            const button=element('button','link','事实 #'+id);
            button.type='button';
            button.onclick=()=>chooseNode(index);
            refs.append(button);
          }
        }
        row.append(refs);
      }
      body.append(row);
    }
  } else if(node.facts.length){
    for(const [i,rec] of node.facts.entries()){
      if(i>0)body.append(element('span','separator',' / '));
      body.append(factText(rec.fact));
    }
  } else body.textContent=label(node);
  if (node.closure==='MIN' && node.kept && node.proofAction) {
    const path=node.proofAction[2];
    const chain=path[0][0]+path.map(([,sign,right])=>' '+sign+' '+right).join('');
    body.append(element('span','separator',' / '),formula(chain));
  }
  $('inspector').scrollTop=0;
}

function drawLog(r) {
  const host=$('events');
  if(!r) {host.replaceChildren(element('p','empty','本次没有推理记录。'));return}
  const size=120, total=r.events.length;
  if(follow&&request)logIndex=Math.max(0,Math.floor((total-1)/size)*size);
  const frag=document.createDocumentFragment();
  const group=document.createElement('div');
  for(const evt of r.events.slice(logIndex,logIndex+size)) {
    const n=run.nodes[evt.id];
    const row=element('button','event '+evt.type);
    row.type='button';
    const act=actions[evt.op]||evt.op;
    const what=evt.type==='visit'?act:evt.type==='backtrack'?'回溯':'受阻';
    const desc=evt.type==='visit'?n.facts.map(f=>f.fact).join('，') || label(n):
      evt.type==='backtrack'?'放弃「'+act+'」，尝试其他动作。':act+' · '+evt.reason;
    row.append(element('span','numeric',n.index+1),element('span','numeric',n.depth),
      element('span','',what),eventText(desc));
    row.onclick=()=>{chooseNode(n.index);changeTab('tree')};
    group.append(row);
  }
  frag.append(group);
  if(total>size) {
    const footer=element('div','pagination');
    for(const [name,off] of [['上一页',-size],['下一页',size]]) {
      const b=element('button','outlined',name);
      b.disabled=logIndex+off<0||logIndex+off>=total;
      b.onclick=()=>{follow=false;logIndex+=off;drawLog(r);host.scrollTop=0};
      footer.append(b);
    }
    footer.prepend(element('span','', (logIndex+1)+' – '+Math.min(total,logIndex+size)+' / '+total));
    frag.append(footer);
  }
  host.replaceChildren(frag);
  if(request&&follow)host.scrollTop=host.scrollHeight;
}
function eventText(text){
  const item=element('span','event-detail',text);
  item.title=text;return item;
}
function render(){
  if(!run)return;
  showStats();
  const r=run.rounds[current], end=(r?.nodes.length||1)-1;
  $('round').disabled=!r;
  $('round').value=String(current);
  $('follow').hidden=!request||follow;
  if(view==='tree'){
    const counter=Boolean(r?.counter);
    $('path-key').textContent=r?.kept?(counter?'反例路径':'证明路径'):'当前路径';
    $('excluded-key').textContent=counter?'找到反例':'排除分支';
    $('other-key').textContent=r?.finished?'未入选':'其他路径';
    $('prev').disabled=!cursor;
    $('play').disabled=range.disabled=!end;
    $('next').disabled=cursor>=end;
    range.max=end;range.value=cursor;
    range.style.setProperty('--percent',(end?100*cursor/end:0)+'%');
    $('position').textContent=r?.nodes.length?(cursor+1)+' / '+r.nodes.length:'0 / 0';
    const dense=r?.kept && end>=99 && end===cursor;
    $('density').hidden=!dense;
    $('density').textContent=r?.expanded?'合并灰色分支':'展开灰色分支';
    tree.show(r,cursor,selected,Boolean(dense&&!r.expanded));
    inspect(r?.nodes[selected],r);
  }
  if(view==='log')drawLog(r);
}
function queueRender(){
  if(!frame)frame=requestAnimationFrame(()=>{frame=0;render()});
}
function finish() {
  clearInterval(clock);request=null;
  const result=run.result;
  const proved=result?.status==='proved';
  const disproved=result?.status==='disproved';
  const hasReport=Boolean(result?.markdown);
  $('start').classList.remove('running');
  $('start').firstElementChild.replaceWith(icon('play'));
  $('start').querySelector('span').textContent='开始搜索';
  $('export-open').disabled=!hasReport;
  $('export-menu').querySelector('[data-download=json]').disabled=!result?.certificate&&!disproved;
  $('proof-dot').hidden=!hasReport;
  $('proof-dot').classList.toggle('counter',disproved);
  $('proof-tab').textContent=disproved?'反例报告':'完整证明';
  $('copy').hidden=!hasReport||view!=='proof';
  $('copy').querySelector('span').textContent=disproved?'复制反例':'复制证明';
  if(proved) {
    // 用核验过的动作给证明节点补充严格不等链。对称分支不产生额外访问。
    function bind(node,cert){
      if(!node||!cert)return;
      node.proofAction=cert.action;
      for(const child of node.children)if(child.kept)bind(child,cert.branches?.[child.branch]);
    }
    bind(run.rounds.at(-1)?.nodes[0],result.certificate?.descent?.tree);
    status('success','已证明 · 已核验');
  } else if(disproved) {
    status('disproved','已找到反例');
  } else {
    const title=run.error?(run.stopped?'已停止':'搜索未完成'):'未找到证明';
    status('unknown',title);
    $('article').replaceChildren(element('p','empty',run.error||'当前条件下没有生成证明。请检查规则或调整搜索深度。'));
  }
  if(hasReport){
    $('article').replaceChildren(report(result.markdown));
    if(result.diagram)$('article').querySelector('h1')?.after(triangleFigure(result.diagram));
  }
  $('proof').scrollTop=0;
  refreshForm();render();
}

async function submit(){
  if(request){request.abort();return}
  if(!config||waiting||composition)return;
  waiting=true;
  refreshForm();
  const key=inputKey(), problem=await parseLatest();
  waiting=false;
  refreshForm();
  if(!problem||key!==inputKey())return;
  const opts=options(problem), error=validate(opts);
  if(error){
    showParseError({error,field:'depth'});
    $('depth').focus();return;
  }
  menusOff();pause();
  request=new AbortController();
  current=cursor=selected=logIndex=0;follow=true;
  run={options:opts,kind:problem.kind,rounds:[],start:performance.now(),backs:0,deepest:0,nodes:[null]};
  $('round').replaceChildren();$('export-open').disabled=true;
  $('proof-dot').hidden=true;$('proof-tab').textContent='完整证明';
  $('article').replaceChildren(element('p','empty','搜索结束后，将在这里显示已核验的证明或反例。'));
  $('equation').replaceChildren(formula(opts.goal));
  showHypotheses(opts);
  status('busy','搜索中'); message('');refreshForm();
  $('start').classList.add('running');
  $('start').firstElementChild.replaceWith(icon('stop'));
  $('start').querySelector('span').textContent='停止搜索';
  changeTab('tree');
  clock=setInterval(showStats,100);
  try{
    const response=await fetch('/api/prove',{method:'POST',signal:request.signal,
      headers:{'Content-Type':'application/json'}, body:JSON.stringify(opts)});
    connected(true);
    if (!response.ok) throw new Error((await response.json()).error);
    const reader=response.body.pipeThrough(new TextDecoderStream()).getReader();
    let partial='';
    while (true) {
      const {done,value}=await reader.read();
      if(done) break;
      const lines=(partial+value).split('\n');
      partial=lines.pop();
      for(const line of lines)if(line)receive(JSON.parse(line));
      queueRender();
    }
    if(partial.trim())receive(JSON.parse(partial));
    if(!run.result)throw new Error('未接收到完整搜索结果。');
  }catch(error){
    run.stopped=request.signal.aborted;
    if (!run.stopped && error instanceof TypeError) {
      connected(false);
      run.error='本地引擎连接中断。检查服务是否仍在运行，然后重试。';
    } else run.error=run.stopped?'已停止搜索，已访问的状态仍可回看。':error.message;
    run.elapsed=performance.now()-run.start;
    request.abort();
  }finally{finish()}
}
form.onsubmit=e=>{e.preventDefault();submit()};

for(const choice of document.querySelectorAll('[data-download]')){
  choice.onclick=()=>{
    menusOff();
    const ext=choice.dataset.download, result=run.result;
    const evidence=result.certificate??{status:result.status,counterexample:result.counterexample,problem:run.options};
    const text=ext==='md'?result.markdown:JSON.stringify(evidence,null,2);
    const url=URL.createObjectURL(new Blob([text],{type:ext==='md'?'text/markdown;charset=utf-8':'application/json'}));
    const anchor=element('a');
    anchor.download=(result.status==='disproved'?'counterexample':'proof')+'.'+ext;anchor.href=url;
    anchor.click();setTimeout(()=>URL.revokeObjectURL(url),2000);
  };
}
$('copy').onclick=async()=>{
  const display=$('copy').querySelector('span');
  try{
    await navigator.clipboard.writeText(run.result.markdown);
    display.textContent='已复制';
  }catch{
    display.textContent='请手动复制';
    const selection=window.getSelection();
    selection.selectAllChildren($('article'));
  }
  setTimeout(()=>display.textContent=run.result?.status==='disproved'?'复制反例':'复制证明',1800);
};
async function connect() {
  const initial=inputKey();
  try{
    const res=await fetch('/api/methods');
    if(!res.ok)throw new Error('读取规则列表失败');
    config=await res.json();installRules();
    connected(true);depth(config.defaultDepth);
    $('start').disabled=false;
    if(inputKey()===initial)submit();
    else invalidateDraft();
  }catch(error){
    connected(false);
    status('unknown','无法连接');
    message('请用 python3 -m descent serve 启动服务并刷新页面。','warning');
  }
}
$('equation').hidden=true;
growEditor();
linked={whole:$('text').value,split:splitKey(),wholeDomain:$('domain').value,splitDomain:$('domain').value};
connect();
