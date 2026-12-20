// 只绘制核验后返回的几何构造。坐标用于示意，不参与任何一步推理。
import {element, formula} from './math.js';

function svgNode(name, attrs) {
  const node=document.createElementNS('http://www.w3.org/2000/svg',name);
  for(const [attr,value] of Object.entries(attrs))node.setAttribute(attr,value);
  return node;
}

export function triangleFigure({vertices,right,foot,matches}) {
  const [a,b]=[...vertices].filter(x=>x!==right);
  const figure=element('figure','triangle-proof');
  figure.style.cssText='margin:18px 0;display:flex;align-items:center;flex-wrap:wrap;gap:10px 32px;padding:12px 18px;border-block:1px solid var(--rule)';
  const caption=element('figcaption');
  caption.style.cssText='font-size:14px;line-height:1.9;color:var(--sub)';
  const desc=foot?'从 '+right+' 向 '+a+b+' 作高，垂足为 '+foot+'。':'直角顶点为 '+right+'。';
  const svg=svgNode('svg',{viewBox:'0 0 320 188',role:'img','aria-label':'三角形 '+vertices+'。'+desc});
  svg.style.cssText='width:296px;max-width:100%;height:auto;display:block';
  const points={[a]:[24,157],[b]:[296,157],[right]:[120,157-Math.sqrt(96*176)]};
  if(foot)points[foot]=[120,157];
  const draw=(name,attrs)=>svg.appendChild(svgNode(name,attrs));
  const coords=keys=>keys.map(k=>points[k].join(',')).join(' ');
  const accent='var(--accent)';
  draw('polygon',{points:coords([a,b,right]),fill:'#ecf7f4'});
  if(foot){
    draw('polygon',{points:coords([b,foot,right]),fill:'#eaf2f7'});
    draw('polyline',{points:coords([foot,right]),stroke:accent,'stroke-dasharray':'5 4','stroke-width':1.8});
    draw('path',{d:'M120 146 h11 v11',stroke:accent,fill:'none','stroke-width':1.5});
  }
  draw('polygon',{points:coords([a,b,right]),stroke:'var(--ink)',fill:'none','stroke-linejoin':'round','stroke-width':2.1});
  // 直角标记的两条边分别沿两条直角边方向。
  const [x,y]=points[right];
  const offset=k=>{
    const dx=points[k][0]-x,dy=points[k][1]-y,length=Math.hypot(dx,dy);
    return [13*dx/length,13*dy/length];
  };
  const [u,v]=offset(a),[s,t]=offset(b);
  draw('path',{d:'M'+(x+u)+' '+(y+v)+' l'+s+' '+t+' l'+(-u)+' '+(-v),
    stroke:accent,'stroke-width':1.6,fill:'none'});
  for(const [name,[px,py]] of Object.entries(points)){
    const dx=name===a?-10:name===b?10:0;
    const label=draw('text',{x:px+dx,y:py+(name===right?-9:name===foot?22:7),
      fill:name===foot?accent:'var(--ink)','font-family':'var(--math)','font-size':19,
      'font-style':'italic','text-anchor':'middle'});
    label.textContent=name;
  }
  caption.append(element('div','',desc));
  for(const [left,right] of matches) {
    const line=element('div');
    line.append(formula('△'+left+' ∼ △'+right));
    caption.append(line);
  }
  caption.append(element('small','','示意图，边长不按比例绘制'));
  figure.append(svg,caption);
  return figure;
}
