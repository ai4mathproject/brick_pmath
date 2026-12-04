import {placeScene, placeCopy} from './place-value.mjs';

// Mathematical manipulatives. Counts change only after a checked move.
function node(doc,tag,cls,text) {
  const n=doc.createElement(tag); if(cls)n.className=cls; if(text!==undefined)n.textContent=text; return n;
}
function group(doc,label) {
  const n=node(doc,'section','workmat'); n.setAttribute('aria-label',label);
  n.append(node(doc,'h2','mat-title',label)); return n;
}
function beads(doc,count,color='green') {
  const n=node(doc,'div','loose'); n.setAttribute('aria-label',count+' 颗');
  for(let i=0;i<count;i++){const b=node(doc,'i','bead '+color);b.setAttribute('aria-hidden','true');n.append(b);}
  return n;
}
function frame(doc,count,fill,hot) {
  const n=node(doc,'div','ten-frame');n.setAttribute('aria-label','两排各五格，已放 '+count+' 颗珠子');
  for(let i=0;i<10;i++){
    const canTap=i>=count && !!hot;
    const slot=node(doc,canTap?'button':'span','slot'+(i>=count?' empty':''));
    if(i<count) slot.append(node(doc,'i','bead '+(i>=fill?'gold':'green')));
    if(canTap){slot.type='button';slot.setAttribute('aria-label','把一颗珠子放进空格');slot.textContent='＋';slot.addEventListener('click',hot);}
    n.append(slot);
  }
  return n;
}
function stands(doc,rows) {
  const table=node(doc,'div','place-board');table.append(node(doc,'span'),node(doc,'strong','','满盒'),node(doc,'strong','','散珠'));
  for(const [label,t,u] of rows){
    table.append(node(doc,'b','row-name',label));
    const packs=node(doc,'div','bundles');packs.setAttribute('aria-label',t+' 盒');
    for(let j=0;j<t;j++){const box=node(doc,'span','small-box');box.append(node(doc,'span','','10'));packs.append(box);}
    table.append(packs,u===0?node(doc,'span','empty-tray','空'):beads(doc,u,'gold'));
  }
  return table;
}
function ribbons(doc,d,n,label,color) {
  const line=node(doc,'div','ribbon-line'); line.append(node(doc,'b','',label));
  const strip=node(doc,'div','ribbon');strip.style.gridTemplateColumns='repeat('+d+', 1fr)';
  strip.setAttribute('aria-label',d+' 等份，涂了 '+n+' 份');
  for(let i=0;i<d;i++) strip.append(node(doc,'span',i<n?color:''));
  line.append(strip);return line;
}
function readAnswer(lesson,actions,id) {
  const a=actions.find(a=>a.id===id), m=lesson.moves.find(m=>m.id===id);
  return a?.number ?? m?.options.find(o=>o.key===a?.choice)?.label;
}

function decimalExpansion(doc) {
  const mathNS='http://www.w3.org/1998/Math/MathML';
  function mathNode(tag,...children) {
    const element=doc.createElementNS(mathNS,tag);
    element.append(...children);
    return element;
  }
  const lower=mathNode('mrow',mathNode('mi','i'),mathNode('mo','='),mathNode('mn','0'));
  const sigma=mathNode('munderover',mathNode('mo','∑'),lower,mathNode('mi','k'));
  const digit=mathNode('msub',mathNode('mi','d'),mathNode('mi','i'));
  const unit=mathNode('msup',mathNode('mn','10'),mathNode('mi','i'));
  const equation=mathNode('math',mathNode('mi','N'),mathNode('mo','='),sigma,digit,mathNode('mo','×'),unit);
  equation.setAttribute('display','block');
  equation.setAttribute('aria-label','N 等于从 i 等于零到 k，将每一位的数字乘十的 i 次方，再逐项相加');
  const box=node(doc,'div','decimal-formula');
  box.append(equation,node(doc,'p','mat-caption','∑ 表示逐项相加。i 从个位的 0 数到最高位的 k。'));
  return box;
}

export function workboard(doc,l,actions,route,putOne) {
  const scene=placeScene(l.id,actions);
  if(scene) {
    const board=group(doc,scene.title);
    if(scene.decimalFormula)board.append(decimalExpansion(doc));
    const table=node(doc,'table','place-ledger');
    const head=node(doc,'thead'), header=node(doc,'tr');
    for(const title of ['记录',...scene.columns]) {
      const cell=node(doc,'th','',title);cell.scope='col';header.append(cell);
    }
    head.append(header);table.append(head);
    const body=node(doc,'tbody');
    for(const [label,...values] of scene.rows) {
      const row=node(doc,'tr'), name=node(doc,'th','',label);name.scope='row';row.append(name);
      for(const value of values)row.append(node(doc,'td','',value));
      body.append(row);
    }
    table.append(body);board.append(table);
    if(scene.caption)board.append(node(doc,'p','mat-caption',scene.caption));
    return board;
  }
  const did=id=>actions.some(a=>a.id===id);
  const final=did('move-3');
  if(l.id==='pm-01-1' || l.id==='pm-01-6' || l.id==='pm-01-7') {
    const first=l.id==='pm-01-1', start=l.id==='pm-01-7'?8:9, reserve=first?1:start===9?4:7;
    const used=did('move-1')?10-start:0;
    const board=group(doc,'十格盒');
    const surface=node(doc,'div','bead-table');
    surface.append(frame(doc,start+used,start,first&&!used?putOne:null));
    const spare=node(doc,'div','saucer');spare.append(node(doc,'span','tray-label','盒外'),beads(doc,reserve-used,'gold'));
    surface.append(spare);board.append(surface);
    board.append(node(doc,'p','mat-caption',used?'最后的空格填满了。':'每格放一颗，上下各有五格。'));
    if(l.id==='pm-01-6'&&did('move-3')){
      const text=did('reason-6')?'9 ＋ (1 ＋ □) ＝ (9 ＋ 1) ＋ □':
        did('move-5')?'(9 ＋ 1) ＋ □':'9 ＋ (1 ＋ □)';
      board.append(node(doc,'p','equation',text));
    }
    return board;
  }
  if(l.id==='pm-01-23') {
    const board=group(doc,'把零遮起来读一读');
    for(const [old,smaller] of [['302','32'],['320','32']]) {
      board.append(node(doc,'p','equation',old+'　→　'+smaller));
    }
    return board;
  }
  if(['pm-03-1','pm-03-2','pm-03-3'].includes(l.id)) {
    const board=group(doc,'竖式方格');
    const carry=l.id==='pm-03-2',misplaced=l.id==='pm-03-3';
    const top=carry?'42':misplaced?'43':'32';
    const bottom=carry?' 8':misplaced?(did('move-1')?' 5':'5 '):'45';
    const grid=node(doc,'div','columns');
    const cells=(op,t,u,cls='')=>{for(const v of [op,t,u])grid.append(node(doc,'span',cls,v.trim()||'　'));};
    cells('','十位','个位','col-name');
    if(carry)cells('',did('move-2')?'进 1':'　',' ','carry');
    cells('',...top);cells('＋',...bottom);
    const unit=carry?(did('move-2')?'0':'□'):misplaced?(did('move-2')?'8':'□'):(did('move-1')?'7':'□');
    const ten=carry?(did('move-3')?'5':'□'):misplaced?(did('move-2')?'4':'□'):(did('move-2')?'7':'□');
    cells('',ten,unit,'sum');board.append(grid);
    board.append(node(doc,'p','mat-caption',misplaced?(did('move-1')?'现在把五移到了个位。':'先看看写错的那一行。五放在哪一列？'):
      carry&&did('move-2')?'十个一换成一个十，移到左边一栏。':'每个数字都占一个位置。'));
    return board;
  }
  if(l.id==='pm-35-11') {
    const board=group(doc,'绳子的分段记录');
    const rows=[['1071','462','147'],['462','147','21'],['147','21','0']];
    const table=node(doc,'div','remainders');
    for(const title of ['绳长','每段长','剩下'])table.append(node(doc,'b','col-name',title));
    for(const [i,row] of rows.entries()){
      if(i>0&&!did('move-'+i))break;
      for(const [j,n] of row.entries())table.append(node(doc,'span','',j===2&&!did('move-'+(i+1))?'□':n));
    }
    board.append(table);return board;
  }
  if(l.id==='pm-01-22') {
    const board=group(doc,'十根扎成一捆');
    const tray=node(doc,'div','sticks');tray.setAttribute('aria-label',did('move-1')?'一捆十根和七根散棒':'十七根散棒');
    for(let i=0;i<17;i++)tray.append(node(doc,'i',did('move-1')&&i<10?'tied':''));
    board.append(tray);return board;
  }
  const places={
    'pm-01-2': [['桌上',did('move-1')?1:0,did('move-1')?3:13]],
    'pm-01-3':[['甲桌',1,2],['乙桌',2,1]],
    'pm-01-4':[['桌上',2,0]],
    'pm-01-5':[['桌上',did('move-1')?2:1,did('move-1')?1:11]],
    'pm-01-26':[['第一桌',did('move-1')?0:1,did('move-1')?11:1],['第二桌',0,did('move-2')?11:2]],
    'pm-01-8':[['合起来',did('move-1')?3:2,did('move-1')?2:12]],
    'pm-01-9':[['桌上',did('move-1')?2:3,final?7:did('move-1')?12:2]],
    'pm-01-10':[['桌上',did('move-1')?3:4,did('move-2')?5:did('move-1')?11:1]],
  };
  if(places[l.id]) {
    const board=group(doc,'一盒装十颗');board.append(stands(doc,places[l.id]));return board;
  }
  if(l.id==='pm-01-11') {
    const board=group(doc,'从三十出发');const line=node(doc,'div','number-line');
    for(let i=0;i<=5;i++){const tick=node(doc,'span','tick'+(i===3&&did('move-2')?' marked':''));tick.textContent=(i===0||i===5||did('move-1'))?String(30+i*2):'·';line.append(tick);}
    board.append(line);return board;
  }
  if(l.id==='pm-12-1'||l.id==='pm-14-1') {
    const first=l.id==='pm-12-1'; const board=group(doc,first?'一条单位绳':'同样长的两条纸带');
    const val=Number(readAnswer(l,actions,'move-1'));
    if(first) board.append(ribbons(doc,5,did('move-2')?3:did('move-1')?1:0,'单位绳','green'));
    else if(Number.isInteger(val)&&val>0&&val<=60) {
      board.append(ribbons(doc,val,val/3,'第一段','green'),ribbons(doc,val,val/6,'第二段','gold'));
      board.append(node(doc,'p','mat-caption','每条纸带都分成 '+val+' 个相等的小格。'));
    } else {
      board.append(ribbons(doc,3,1,'三分之一','green'),ribbons(doc,6,1,'六分之一','gold'));
      if(Number.isInteger(val)&&val>60) board.append(node(doc,'p','mat-caption','你选的共同刻度是每单位 '+val+' 格。'));
    }
    return board;
  }
  if(l.id==='pm-23-29') {
    const board=group(doc,'笼里的线索');const facts=node(doc,'div','clues');
    facts.append(node(doc,'span','clue','12 个头'),node(doc,'span','clue gold','34 条腿'));board.append(facts);
    if(route!==null) {
      const steps=chickens[route];
      const last=actions.at(-1);
      const shown=last?chickenStep(l,last.id)?.[1]:steps[0][0];
      if(shown) board.append(node(doc,'p','equation',shown));
    }
    return board;
  }
  return null;
}

const cards={
  'pm-01-1': [
    ['空几格？放几颗就能装满？','补上 1 颗，十格盒装满了。','数一数虚线圈。只有一个空位。'],
    ['现在盒里一共有几颗珠子？','9 ＋ 1 ＝ 10','上面一排五颗，下面一排也有五颗。']
  ],
  'pm-01-2': [
    ['十三颗珠子能装满几盒？','十颗装成了一盒。','每盒要装满十颗。看看十三颗够装几盒。'],
    ['装好一盒，还散着几颗？','一盒和三颗，就是 13。','从十三颗里拿走装盒的十颗。']
  ],
  'pm-01-22': [
    ['十七根小棒可以扎几满捆？','十根扎成了一捆。'],
    ['满捆旁边还剩几根散棒？','1 个十和 7 个一，合起来是 17。']
  ],
  'pm-01-23': [
    ['把 302 中间的零擦掉，数变小了多少？','302 − 32 ＝ 270'],
    ['把 320 末尾的零擦掉，又少了多少？','320 − 32 ＝ 288']
  ],
  'pm-01-5': [
    ['十一颗散珠还可以装满几盒？','从散珠里取十颗，换到一整盒。'],
    ['装盒后还剩几颗散珠？','十一颗用掉十颗，还剩一颗。'],
    ['怎么把原来的盒、新盒和散珠合起来？','两盒加一颗，10 ＋ 10 ＋ 1 ＝ 21。']
  ],
  'pm-01-26': [
    ['把第一桌的盒子打开，共有几颗散珠？','十颗加一颗，第一桌有十一颗。'],
    ['第二桌已有两颗，再添几颗就一样多？','2 ＋ 9 ＝ 11，两桌现在一样多。']
  ],
  'pm-01-3': [
    ['乙桌有两个满盒，旁边还有几颗？','乙桌有两个十和一个一。'],
    ['哪张号码牌属于乙桌？','两个十和一个一，写作 21。']
  ],
  'pm-01-4': [
    ['个位栏是空的，要挂哪张数字牌？','散珠有 0 颗。'],
    ['两盒、零颗，合起来写成什么数？','20 里的 0 留住了个位的位置。']
  ],
  'pm-01-6': [
    ['从盒外的四颗中，移几颗就能凑十？','移进 1 颗，盒子正好满了。'],
    ['盒外还剩几颗？','4 颗拆成 1 颗和 3 颗。'],
    ['怎样把满盒和剩下的珠子合起来数？','9 ＋ 4 ＝ 10 ＋ 3 ＝ 13'],
    null,
    ['把 10 拆成「原来的九颗」和「补进去的几颗」？','10 ＝ 9 ＋ 1。盒外的 □ 颗仍在原处。']
  ],
  'pm-01-7': [
    ['八颗还要补几颗，才能装满盒？','从七颗中拿了 2 颗。'],
    ['盒外原有七颗，现在还剩几颗？','7 ＝ 2 ＋ 5'],
    ['把满盒和剩余的珠子加起来吧。','8 ＋ 7 ＝ 10 ＋ 5 ＝ 15']
  ],
  'pm-01-8': [
    ['十二颗散珠可以再换几盒？','10 颗散珠换成 1 个十。'],
    ['连同原有的两盒，怎样得到新的十位？','2 个十加 1 个十，得到 3 个十。'],
    ['个位上还要写几？','27 ＋ 5 ＝ 32']
  ],
  'pm-01-9': [
    ['打开一整盒后，还剩几个满盒？','打开 1 盒，还剩 2 盒。'],
    ['送走以前，桌上散着几颗？','原来的 2 颗加打开的 10 颗，共 12 颗。'],
    ['怎样算出送走五颗后桌上的总数？','32 − 5 ＝ 27']
  ],
  'pm-01-10': [
    ['打开一盒后，十位应该写几？','4 个十拆开 1 个，还剩 3 个十。'],
    ['从十一颗散珠中拿去六颗，剩几颗？','11 − 6 ＝ 5'],
    ['怎样把两栏合起来，检查减法答案？','41 − 6 ＝ 35；35 ＋ 6 ＝ 41。']
  ],
  'pm-14-1':[
    ['把每条纸带分成几格，才能同时量出这两段？',null,'所选格数要能同时被 3 和 6 整除。'],
    ['第一段占新尺的几格？',null,'把你选的总格数均分三份，第一段取一份。'],
    ['第二段占同一把尺的几格？',null,'每单位分的格数保持相同，第二段占六分之一。'],
    ['合起来的长度，用哪张最简分数牌表示？','两段合起来正好是半条纸带。','先把格数加起来，再看分子、分母还能不能同时约小。']
  ]
};
export function copyFor(level,id) {
  const place=placeCopy(level.id,id);
  if(place)return place;
  if(level.id==='pm-01-6'&&id==='reason-6')return ['怎样移动括号，让盒里先凑成十？','9 ＋ (1 ＋ □) ＝ (9 ＋ 1) ＋ □，珠子一颗也没变。'];
  const m=/^move-(\d+)$/u.exec(id);
  return m?cards[level.id]?.[Number(m[1])-1]:undefined;
}
const chickens=[
  [
    ['假设每个头都是鸡，先给它配几条腿？','12 × 2 ＝ 24 条腿','给每个头先配两条腿'],
    ['还有哪些腿没有算进去？','34 − 24 ＝ 10 条额外的腿','从实际的 34 条里拿掉已经配的 24 条'],
    ['每把一只鸡换成兔，会多两条腿。十条腿能换几只？','10 ÷ 2 ＝ 5 只兔','把多出来的腿两条分一组'],
    ['兔数有了，怎么找鸡数？','12 − 5 ＝ 7 只鸡','从总头数里减去兔数']
  ],
  [
    ['如果全是兔，每个头先配几条腿？','12 × 4 ＝ 48 条腿','给每个头先配四条腿'],
    ['假想的腿比实际多多少？','48 − 34 ＝ 14 条多配的腿','用假想的 48 条减去实际的 34 条'],
    ['每把一只兔换成鸡会少两条腿。怎样找鸡数？','14 ÷ 2 ＝ 7 只鸡','把多配的腿两条分一组'],
    ['已知鸡数，怎么找兔数？','12 − 7 ＝ 5 只兔','用总头数减去鸡数']
  ],
  [
    ['只用兔数，怎样写出鸡数？','鸡数 ＝ 12 − 兔数','从总头数中减去兔数'],
    ['如何把腿数写成只含兔数的一行？','2 × (12 − 兔数) ＋ 4 × 兔数 ＝ 34','把每处鸡数换成「12 减兔数」'],
    ['笼里只有十二个头，兔数可以有多大？','兔数从 0 到 12，都是整只','给兔数标出从零到总头数的范围'],
    ['怎样从腿数这行找到兔数？','24 ＋ 2 × 兔数 ＝ 34，所以兔数 ＝ 5','从两边去掉 24，再平分成两份'],
    ['把求出的兔数放回哪一行？','12 − 5 ＝ 7 只鸡','回到头数那行找鸡数']
  ]
];
export function chickenStep(level,id) {
  if(level.id!=='pm-23-29')return undefined;
  for(const [i,r] of level.routes.entries()) {
    const index=r.turns.indexOf(id);
    if(index>=0)return chickens[i][index];
  }
}
