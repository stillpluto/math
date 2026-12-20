const ink = '#1c3e44', green = '#078578', link = '#36a99c';
const amber = '#c77020', pale = '#a4b7c0', paper = '#fdfefe';

export const actions = {
  REUSE:'定理复用', FACTORIZE:'多项式分解', SCALE_DOWN:'齐次式递降',
  ORDER:'大小分类', SYMMETRY:'对称复用', AUX:'差变量', LEMMA:'辅助命题',
  ROOT:'搜索起点', GCD:'最大公因数', PARITY:'奇偶分类', SCALE:'约去公因子',
  PY:'勾股参数化', SUB:'等式代入', CONJ:'平方差消项', CANCEL:'约去平方因子',
  SQ:'平方积拆分', ORIENT:'同余选项', DISTRIBUTE:'素因子分配', NORM:'整数对参数化',
  COMPOSE:'代入整数对', ABS:'提取绝对值', POWER:'互素积拆幂',
  IDENTITY:'等式与展开', COMBINE:'关系组合', SQUARE:'平方非负',
  PRODUCT:'乘积符号', RESIDUE:'整除同余', INDUCTION:'数学归纳',
  DESCENT:'无穷递降', WITNESS:'反例搜索', ALTITUDE:'作高', SIMILAR:'相似三角形'
};

export function label(n) {
  if (n.count) return n.count + ' 个未入选状态，点击展开';
  if (n.closure === 'MIN') return '更小解';
  if (n.closure === 'FALSE') return '条件矛盾';
  if (n.closure === 'SUBGOAL') return '子目标成立';
  if (n.closure === 'GOAL') return '推出结论';
  if (n.closure === 'COUNTER') return '找到反例';
  if (n.op === 'GCD') return n.branch === '=1' ? '互素' : '有公因子';
  if (n.op === 'PARITY') return ({'11':'同奇','00':'同偶','10':'奇、偶','01':'偶、奇'})[n.branch] || '奇偶分类';
  if (n.op === 'NORM') return n.branch;
  if (n.op === 'ORIENT') {
    const p = parseInt(n.facts[0]?.fact,10);
    if (p) return '模 ' + p*p;
  }
  return actions[n.op] || n.op;
}

// 大树只压缩已知不属于证明的子树，原始节点和访问顺序仍保留用于回放。
function grouped(round) {
  const scene=[];
  for (let i=round.nodes.length-1;i>=0;i--) {
    const n=round.nodes[i];
    n.size=1+n.children.reduce((sum,c)=>sum+c.size,0);
  }
  function append(n,up) {
    const item={...n,up,children:[]};
    scene.push(item);
    const discarded=n.children.filter(child=>!child.kept);
    if (discarded.length) {
      const count=discarded.reduce((total,child)=>total+child.size,0);
      const group={up:item,depth:n.depth+1,children:[],count,index:discarded[0].index};
      scene.push(group);item.children.push(group);
    }
    for(const child of n.children)if(child.kept)item.children.push(append(child,item));
    return item;
  }
  append(round.nodes[0],null);
  return scene;
}

function layout(nodes, deepest, width, height) {
  if (!nodes.length) return;
  const inset = Math.min(65,Math.max(35,width*.068)), top = 68, bottom = 43;
  const span = Math.max(50,height-top-bottom);
  const layers = Math.max(1,deepest);
  const step = Math.min(160,(width-2*inset)/layers);
  const left = (width-step*deepest)/2;
  let leaves = 0;
  for (const n of nodes) {
    n.weight = 0;
    if (!n.children.length) leaves++;
    n.x = left + step*n.depth;
  }
  const extra = Math.max(1.5,leaves*.085);
  let total = 0;
  for (const n of nodes) {
    if (n.children.length) continue;
    n.weight = n.count ? 2.2 : n.kept ? extra+1 : 1;
    total += n.weight;
  }
  let pos = 0;
  for (const n of nodes) {
    if (n.children.length) continue;
    n.y = top + span*(pos+n.weight/2)/total;
    pos += n.weight;
  }
  for (let i=nodes.length-1;i>=0;i--) {
    const n = nodes[i];
    if (!n.children.length) continue;
    n.y = (n.children[0].y+n.children.at(-1).y)/2;
  }
  // 分叉之后相邻列的中心可能靠得过近，给图标和计数保留可点击空间。
  const columns=Array.from({length:deepest+1},()=>[]);
  for(const n of nodes)columns[n.depth].push(n);
  for (const column of columns) {
    if(column.length<2)continue;
    const minGap=Math.min(34,span/(column.length-1));
    let bottomY=height-bottom;
    for(let i=column.length-1;i>=0;i--) {
      const n=column[i];
      n.y=Math.min(bottomY,Math.max(n.y,top+i*minGap));
      bottomY=n.y-minGap;
    }
  }
  return span/total;
}

function dot(ctx, x, y, r, color, stroke, lineWidth=1) {
  ctx.beginPath();
  ctx.arc(x,y,r,0,Math.PI*2);
  ctx.fillStyle = color;
  ctx.fill();
  if (stroke) {
    ctx.strokeStyle = stroke; ctx.lineWidth = lineWidth; ctx.stroke();
  }
}

function segment(ctx,x,y,x1,y1) {
  ctx.moveTo(x,y); ctx.lineTo(x1,y1);
}

function nodeMark(ctx,n,picked) {
  const {x,y} = n;
  const contradiction = n.closure === 'FALSE' || n.closure === 'COUNTER';
  const color = contradiction ? amber : green;
  if (picked) dot(ctx,x,y,15,contradiction?'#fae8d5':'#d3efea',color,1.25);
  if (n.closure) {
    dot(ctx,x,y,10,color,paper,2);
    ctx.strokeStyle = paper; ctx.lineWidth = 1.9; ctx.beginPath();
    if (contradiction) {
      segment(ctx,x-3,y-3,x+3,y+3); segment(ctx,x-3,y+3,x+3,y-3);
    } else {
      ctx.moveTo(x-4,y); ctx.lineTo(x-1,y+3); ctx.lineTo(x+4.5,y-3.5);
    }
    ctx.stroke();
  } else if (n.depth === 0) {
    dot(ctx,x,y,10,ink,paper,2); dot(ctx,x,y,3,paper);
  } else {
    dot(ctx,x,y,6.7,paper,green,2.3);
    if (n.children.length>1 || picked) dot(ctx,x,y,3.1,green);
  }
}

export class SearchTree {
  constructor(host, tooltip, choose) {
    this.host = host;
    this.tip = tooltip;
    this.choose = choose;
    this.canvas = document.createElement('canvas');
    this.canvas.setAttribute('role','img');
    this.canvas.setAttribute('aria-label','搜索树。由左向右逐步推理，可使用下方的访问位置滑块逐个检查节点。');
    this.ctx = this.canvas.getContext('2d');
    host.append(this.canvas);
    this.reset();
    this.bind();
    this.observer = new ResizeObserver(()=>this.draw(true));
    this.observer.observe(host);
  }

  reset() {
    this.scale=1; this.tx=0; this.ty=0; this.hover=null;
    this.tip.hidden=true;
  }

  fit() {this.reset(); this.draw()}
  zoom(factor,x=this.w/2,y=this.h/2) {
    const z=Math.max(1,Math.min(12,this.scale*factor));
    this.tx=x-(x-this.tx)*z/this.scale; this.ty=y-(y-this.ty)*z/this.scale;
    this.scale=z; this.tip.hidden=true; this.draw();
  }

  bind() {
    const c=this.canvas;
    c.addEventListener('wheel',e=>{
      if (!e.ctrlKey && !e.metaKey) return;
      e.preventDefault();
      this.zoom(Math.exp(-e.deltaY*.007),e.offsetX,e.offsetY);
    },{passive:false});
    c.onpointerdown=e=>{
      if (e.button!==0) return;
      this.drag={x:e.clientX,y:e.clientY,tx:this.tx,ty:this.ty};
      c.setPointerCapture(e.pointerId);
    };
    c.onpointermove=e=>{
      if (this.drag) {
        this.tx=this.drag.tx+e.clientX-this.drag.x;
        this.ty=this.drag.ty+e.clientY-this.drag.y;
        this.tip.hidden=true;
        this.draw(); return;
      }
      const n=this.nearest(e.offsetX,e.offsetY);
      c.style.cursor=n?'pointer':this.scale>1?'grab':'default';
      if (n!==this.hover) {
        this.hover=n;this.draw();
      }
      this.tip.hidden=!n;
      if (!n) return;
      this.tip.textContent=n.count?label(n):(n.index+1)+' · '+label(n)+'  '+(n.facts[0]?.fact || '');
      this.tip.style.left=Math.max(8,Math.min(e.offsetX+16,this.w-this.tip.offsetWidth-8))+'px';
      this.tip.style.top=Math.max(6,e.offsetY-this.tip.offsetHeight-15)+'px';
    };
    c.onpointerup=e=>{
      const start=this.drag;
      this.drag=null;
      if (!start || Math.hypot(e.clientX-start.x,e.clientY-start.y)>5) return;
      const n=this.nearest(e.offsetX,e.offsetY);
      if (n) this.choose(n.index);
    };
    c.onpointercancel=()=>{this.drag=null};
    c.onpointerleave=()=>{this.hover=null; this.tip.hidden=true; this.draw()};
  }

  nearest(x,y) {
    let selected=null, distance=18;
    for (const n of this.scene||[]) {
      if(n.index>this.index)continue;
      const delta=Math.hypot(x-n.x*this.scale-this.tx, y-n.y*this.scale-this.ty);
      if (delta<distance) {distance=delta; selected=n}
    }
    return selected;
  }

  show(round,index,selected,compact) {
    if (this.round!==round) this.reset();
    this.round=round; this.index=index; this.selected=selected; this.compact=compact;
    this.draw();
  }

  draw(resize=false) {
    const w=this.host.clientWidth, h=this.host.clientHeight;
    if (!w || !h) return;
    const canvas=this.canvas, ctx=this.ctx, ratio=window.devicePixelRatio||1;
    if (resize || this.w!==w || this.h!==h) {
      this.w=w; this.h=h;
      canvas.width=Math.round(w*ratio); canvas.height=Math.round(h*ratio);
      this.layoutKey=null;
    }
    ctx.setTransform(ratio,0,0,ratio,0,0);
    ctx.clearRect(0,0,w,h);
    const round=this.round;
    if (!round?.nodes.length) {this.scene=[];return}
    if (this.laidOut!==round || this.layoutKey!==round.nodes.length ||
        this.wasDone!==round.finished || this.wasCompact!==this.compact) {
      this.scene=this.compact?grouped(round):round.nodes;
      this.spacing=layout(this.scene,round.deepest,w,h);
      this.laidOut=round; this.layoutKey=round.nodes.length; this.wasDone=round.finished;
      this.wasCompact=this.compact;
      this.hover=null; this.tip.hidden=true;
    }
    const nodes=this.scene;
    // 通用推导允许一条结论依赖多个已证事实。主父节点用于布局，其余依据也连到结论。
    const byIndex=round.general?new Map(nodes.filter(n=>!n.count).map(n=>[n.index,n])):null;
    this.tx=Math.max(w-w*this.scale,Math.min(0,this.tx));
    this.ty=Math.max(h-h*this.scale,Math.min(0,this.ty));
    const path=new Set();
    for(let n=round.nodes[this.selected];n;n=n.up) path.add(n.index);
    const relevant=n=>Boolean(!n.count && (n.kept || (!round.kept && path.has(n.index))
       || (!round.finished && n.closure)));
    const screen=n=>({x:n.x*this.scale+this.tx,y:n.y*this.scale+this.ty});
    const sparse=this.spacing*this.scale>9;
    ctx.lineCap='round'; ctx.lineJoin='round';
    ctx.save();
    ctx.translate(this.tx,this.ty); ctx.scale(this.scale,this.scale);
    for (let pass=0;pass<2;pass++) {
      ctx.beginPath();
      for(let i=1;i<nodes.length;i++){
        const n=nodes[i], p=n.up;
        if (n.index>this.index || !p || Number(relevant(n))!==pass) continue;
        const parents=new Set([p]);
        if(byIndex&&pass)for(const rec of n.facts){
          for(const id of rec.from??[]){
            const src=byIndex.get(round.factNodes.get(id));
            if(src&&src.depth>0&&src.depth<n.depth)parents.add(src);
          }
        }
        for(const source of parents){
          const x=(source.x+n.x)/2;
          ctx.moveTo(source.x,source.y);ctx.bezierCurveTo(x,source.y,x,n.y,n.x,n.y);
        }
      }
      ctx.lineWidth=(pass?2.15:sparse?1.45:.8)/this.scale;
      ctx.strokeStyle=pass?link:sparse?'#b6c7ce':'rgba(151,174,183,.67)';
      ctx.stroke();
    }
    ctx.restore();
    const focus=[], boxes=[];
    for (const n of nodes) {
      if(n.index>this.index) continue;
      const {x,y}=screen(n);
      if (x < -18 || y < -18 || x > w+18 || y > h+18) continue;
      if (n.count) {
        const width=20+String(n.count).length*7;
        ctx.fillStyle=this.hover===n?'#d2e7e8':'#e8eff2';
        ctx.beginPath();ctx.roundRect(x-width/2,y-10,width,20,6);ctx.fill();
        ctx.fillStyle='#476270';ctx.font='500 11px -apple-system,sans-serif';
        ctx.textAlign='center';ctx.textBaseline='middle';ctx.fillText('+'+n.count,x,y);
        boxes.push([x-width/2,y-11,x+width/2,y+11]);
      } else if (relevant(n)) {
        focus.push(n);
        boxes.push([x-11,y-11,x+11,y+11]);
      } else {
        if(this.hover===n || n.index===this.selected) {
          dot(ctx,x,y,10,paper,'#607a86',1.8);
          dot(ctx,x,y,5,'#607a86');
        } else dot(ctx,x,y,sparse?3.6:Math.max(1,Math.min(3,this.spacing*this.scale*.42)),pale);
      }
    }
    for(const n of focus){
      const p=screen(n);
      nodeMark(ctx,{...n,...p},n.index===this.selected||n===this.hover);
    }
    // 给落点与当前节点优先放标签，其余标签只在有空间时出现。
    const priority=n=>n.index===this.selected?3:n.closure?2:n.kept?1:0;
    focus.sort((a,b)=>priority(b)-priority(a));
    ctx.textAlign='center';ctx.textBaseline='middle';
    ctx.font='500 12px -apple-system, BlinkMacSystemFont, "PingFang SC", sans-serif';
    for (const n of focus) {
      const {x,y}=screen(n), title=label(n), width=ctx.measureText(title).width+10;
      const cx=Math.min(w-width/2-6,Math.max(width/2+6,x));
      const offsets=n.depth%2 || n.closure ? [25,-25] : [-25,25];
      for(const off of offsets) {
        const cy=y+off, left=cx-width/2;
        const bounds=[left,cy-10,left+width,cy+10];
        if (cy<45 || cy>h-11 || (cy>h-51 && cx+width/2>w-126)) continue;
        if (boxes.some(([a,b,c,d])=>bounds[0]<c && bounds[2]>a && cy-11<d && cy+11>b)) continue;
        ctx.fillStyle='rgba(253,254,254,.95)';
        ctx.beginPath(); ctx.roundRect(left,cy-9,width,18,4);ctx.fill();
        ctx.fillStyle=['FALSE','COUNTER'].includes(n.closure)?'#99511a':n.index===this.selected?green:ink;
        ctx.fillText(title,cx,cy+1);
        boxes.push(bounds); break;
      }
    }
  }
}
