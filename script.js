let ROWS=4, COLS=4, NUM_PITS=3;
let grid=[], agent={r:0,c:0}, gold={r:-1,c:-1};
let wumpus={r:-1,c:-1}, pits=[];
let visited=new Set(), safe=new Set(), pitConf=new Set(), wumpusConf=new Set();
let KB=[], inferenceCount=0, stepCount=0, autoTimer=null;
let gameOver=false, hasGold=false, wumpusAlive=true, frontier=[];
let kbLog=[];

function key(r,c){return r+','+c;}
function inBounds(r,c){return r>=0&&r<ROWS&&c>=0&&c<COLS;}
function neighbors(r,c){
  return [[r-1,c],[r+1,c],[r,c-1],[r,c+1]].filter(([nr,nc])=>inBounds(nr,nc));
}

function initGame(){
  ROWS=Math.max(3,Math.min(8,parseInt(document.getElementById('inp-rows').value)||4));
  COLS=Math.max(3,Math.min(8,parseInt(document.getElementById('inp-cols').value)||4));
  NUM_PITS=Math.max(1,Math.min(Math.floor(ROWS*COLS/3),parseInt(document.getElementById('inp-pits').value)||3));
  visited=new Set(); safe=new Set(); pitConf=new Set(); wumpusConf=new Set();
  KB=[]; inferenceCount=0; stepCount=0; gameOver=false; hasGold=false; wumpusAlive=true;
  kbLog=[]; frontier=[];
  if(autoTimer){clearInterval(autoTimer);autoTimer=null;document.getElementById('btn-auto').textContent='Auto ▷▷';}

  // Place hazards - never at (0,0) or (0,1) or (1,0)
  let forbidden=new Set(['0,0','0,1','1,0']);
  pits=[];
  let allCells=[];
  for(let r=0;r<ROWS;r++) for(let c=0;c<COLS;c++) if(!forbidden.has(key(r,c))) allCells.push([r,c]);
  allCells.sort(()=>Math.random()-0.5);
  for(let i=0;i<NUM_PITS&&i<allCells.length-1;i++) pits.push({r:allCells[i][0],c:allCells[i][1]});
  // Wumpus
  let wCands=allCells.filter(([r,c])=>!pits.some(p=>p.r===r&&p.c===c));
  let wCell=wCands[Math.floor(Math.random()*wCands.length)];
  wumpus={r:wCell[0],c:wCell[1]};
  // Gold
  let gCands=wCands.filter(([r,c])=>!(wumpus.r===r&&wumpus.c===c));
  let gCell=gCands[Math.floor(Math.random()*gCands.length)];
  gold={r:gCell[0],c:gCell[1]};

  agent={r:0,c:0};
  safe.add(key(0,0));
  visitCell(0,0);
  updateMetrics();
  addLog('info','=== New Episode ===');
  addLog('tell',`TELL KB: Safe(0,0) — start cell always safe`);
  addLog('info',`Grid: ${ROWS}×${COLS} | Pits: ${NUM_PITS} | Gold at hidden cell`);
  renderGrid();
  setStatus('Agent at (0,0). Use Step or Auto to navigate.');
}

function visitCell(r,c){
  visited.add(key(r,c));
  safe.add(key(r,c));
  let percepts=getPercepts(r,c);
  tellKB(r,c,percepts);
  runInference();
  computeFrontier();
}

function getPercepts(r,c){
  let p=[];
  let adjCells=neighbors(r,c);
  if(adjCells.some(([nr,nc])=>pits.some(p=>p.r===nr&&p.c===nc))) p.push('Breeze');
  if(adjCells.some(([nr,nc])=>wumpus.r===nr&&wumpus.c===nc&&wumpusAlive)) p.push('Stench');
  if(gold.r===r&&gold.c===c&&!hasGold) p.push('Glitter');
  return p;
}

function tellKB(r,c,percepts){
  let adj=neighbors(r,c);
  if(percepts.includes('Breeze')){
    // B_{r,c} <=> OR of P for each adjacent
    let clause={type:'breeze',r,c,adj:adj.map(([nr,nc])=>({r:nr,c:nc}))};
    KB.push(clause);
    addLog('tell',`TELL: B(${r},${c}) ⟺ ${adj.map(([nr,nc])=>`P(${nr},${nc})`).join(' ∨ ')}`);
    // Mark all adjacent unvisited as possibly dangerous
    adj.filter(([nr,nc])=>!visited.has(key(nr,nc))).forEach(([nr,nc])=>{
      addLog('warn',`  Candidate pit: (${nr},${nc})`);
    });
  } else {
    // No breeze means NO pit in any adjacent cell
    adj.forEach(([nr,nc])=>{
      if(!visited.has(key(nr,nc))){
        KB.push({type:'no_pit',r:nr,c:nc});
        safe.add(key(nr,nc));
        addLog('tell',`TELL: ¬P(${nr},${nc}) — no breeze at (${r},${c})`);
      }
    });
  }
  if(percepts.includes('Stench')&&wumpusAlive){
    let clause={type:'stench',r,c,adj:adj.map(([nr,nc])=>({r:nr,c:nc}))};
    KB.push(clause);
    addLog('tell',`TELL: S(${r},${c}) ⟺ ${adj.map(([nr,nc])=>`W(${nr},${nc})`).join(' ∨ ')}`);
  } else if(!percepts.includes('Stench')&&wumpusAlive){
    adj.forEach(([nr,nc])=>{
      KB.push({type:'no_wumpus',r:nr,c:nc});
      addLog('tell',`TELL: ¬W(${nr},${nc}) — no stench at (${r},${c})`);
    });
  }
  updateMetrics();
}

// Resolution Refutation: Prove ¬P(r,c) and ¬W(r,c)
function askKBSafe(r,c){
  inferenceCount++;
  let steps=0;
  // To prove ¬P(r,c), assume P(r,c) and find contradiction
  // Check if any clause explicitly says no_pit here
  let noPit=KB.some(cl=>cl.type==='no_pit'&&cl.r===r&&cl.c===c);
  let noWump=KB.some(cl=>cl.type==='no_wumpus'&&cl.r===r&&cl.c===c)||!wumpusAlive;
  // Resolution: if ALL breeze clauses that reference (r,c) have ALL other alternatives confirmed safe/visited,
  // then (r,c) must be the pit; if NONE of them require (r,c), then it's proven safe
  // More sophisticated: for each breeze, check if P(r,c) is necessary
  if(!noPit){
    // Check if any breeze clause forces P(r,c): all other adj are confirmed safe -> P(r,c) is forced
    let breezesForcingPit=KB.filter(cl=>cl.type==='breeze'&&cl.adj.some(a=>a.r===r&&a.c===c)).filter(cl=>{
      let others=cl.adj.filter(a=>!(a.r===r&&a.c===c));
      return others.every(a=>safe.has(key(a.r,a.c))&&!pitConf.has(key(a.r,a.c)));
    });
    steps++;
    if(breezesForcingPit.length>0){
      addLog('danger',`RES: P(${r},${c}) CONFIRMED by resolution (forced by breeze)`);
      pitConf.add(key(r,c));
      inferenceCount++;
      return false;
    }
    // Proof of safety: appear in no breeze clause as candidate, or all breezes have other explanations
    let breezesCiting=KB.filter(cl=>cl.type==='breeze'&&cl.adj.some(a=>a.r===r&&a.c===c));
    steps++;
    if(breezesCiting.length===0) noPit=true;
  }
  if(!noWump&&wumpusAlive){
    let stenchesForcingWump=KB.filter(cl=>cl.type==='stench'&&cl.adj.some(a=>a.r===r&&a.c===c)).filter(cl=>{
      let others=cl.adj.filter(a=>!(a.r===r&&a.c===c));
      return others.every(a=>safe.has(key(a.r,a.c)));
    });
    steps++;
    if(stenchesForcingWump.length>0){
      addLog('warn',`RES: W(${r},${c}) CONFIRMED by resolution (forced by stench)`);
      wumpusConf.add(key(r,c));
      inferenceCount++;
      return false;
    }
    let stenchesCiting=KB.filter(cl=>cl.type==='stench'&&cl.adj.some(a=>a.r===r&&a.c===c));
    steps++;
    if(stenchesCiting.length===0) noWump=true;
  }
  inferenceCount+=steps;
  updateMetrics();
  if(noPit&&noWump){
    addLog('inference',`ASK KB: ¬P(${r},${c}) ∧ ¬W(${r},${c}) → PROVED SAFE (${steps} res. steps)`);
    safe.add(key(r,c));
    return true;
  }
  addLog('inference',`ASK KB: (${r},${c}) → UNKNOWN after ${steps} resolution steps`);
  return null;
}

function runInference(){
  // Re-check all unvisited cells adjacent to visited
  let candidates=new Set();
  visited.forEach(k=>{
    let [r,c]=k.split(',').map(Number);
    neighbors(r,c).forEach(([nr,nc])=>{
      if(!visited.has(key(nr,nc))) candidates.add(key(nr,nc));
    });
  });
  candidates.forEach(k=>{
    let [r,c]=k.split(',').map(Number);
    if(!safe.has(k)&&!pitConf.has(k)&&!wumpusConf.has(k)){
      askKBSafe(r,c);
    }
  });
  updateMetrics();
  renderGrid();
}

function computeFrontier(){
  frontier=[];
  visited.forEach(k=>{
    let [r,c]=k.split(',').map(Number);
    neighbors(r,c).forEach(([nr,nc])=>{
      let nk=key(nr,nc);
      if(!visited.has(nk)&&safe.has(nk)&&!pitConf.has(nk)&&!wumpusConf.has(nk)){
        if(!frontier.find(f=>f.r===nr&&f.c===nc)) frontier.push({r:nr,c:nc});
      }
    });
  });
}

function agentStep(){
  if(gameOver) return;
  stepCount++;
  let r=agent.r,c=agent.c;
  let percepts=getPercepts(r,c);
  updatePercepts(r,c,percepts);

  // Grab gold if present
  if(percepts.includes('Glitter')){
    hasGold=true;
    addLog('success',`*** GOLD FOUND at (${r},${c})! Agent grabs it! ***`);
    setStatus(`🏆 GOLD FOUND at (${r},${c})! Returning home...`);
  }

  computeFrontier();
  if(frontier.length>0){
    // Pick frontier cell (prefer unvisited neighbors of current position for locality)
    let best=frontier.find(f=>neighbors(r,c).some(([nr2,nc2])=>nr2===f.r&&nc2===f.c));
    if(!best) best=frontier[0];
    moveAgent(best.r,best.c);
  } else {
    // No safe frontier - must take a risk or backtrack
    let unvisited=[];
    for(let nr=0;nr<ROWS;nr++) for(let nc=0;nc<COLS;nc++){
      let nk=key(nr,nc);
      if(!visited.has(nk)&&!pitConf.has(nk)&&!wumpusConf.has(nk)) unvisited.push([nr,nc]);
    }
    if(unvisited.length>0&&!hasGold){
      // Risk a random unconfirmed cell (exploration)
      let pick=unvisited[Math.floor(Math.random()*unvisited.length)];
      addLog('warn',`No safe frontier! Taking risk on (${pick[0]},${pick[1]})`);
      moveAgent(pick[0],pick[1]);
    } else {
      // Return home if we have gold or explored everything
      if(r===0&&c===0){
        gameOver=true;
        let msg=hasGold?'🏆 Agent climbed out with the GOLD! VICTORY!':'Agent returned home. Episode ended.';
        addLog('success',msg);
        setStatus(msg);
        if(autoTimer){clearInterval(autoTimer);autoTimer=null;document.getElementById('btn-auto').textContent='Auto ▷▷';}
        revealAll();
        renderGrid();
        return;
      }
      // Navigate back to origin (simple BFS)
      let path=bfsPath(r,c,0,0);
      if(path&&path.length>1) moveAgent(path[1][0],path[1][1]);
    }
  }
  updateMetrics();
  renderGrid();
}

function moveAgent(r,c){
  agent={r,c};
  let k=key(r,c);
  // Check for death
  if(pits.some(p=>p.r===r&&p.c===c)){
    addLog('danger',`DEATH! Agent fell into pit at (${r},${c})!`);
    setStatus(`💀 Agent fell into a PIT at (${r},${c})! Game over.`);
    gameOver=true;
    if(autoTimer){clearInterval(autoTimer);autoTimer=null;document.getElementById('btn-auto').textContent='Auto ▷▷';}
    revealAll(); renderGrid(); return;
  }
  if(wumpus.r===r&&wumpus.c===c&&wumpusAlive){
    addLog('danger',`DEATH! Agent eaten by Wumpus at (${r},${c})!`);
    setStatus(`💀 Agent eaten by WUMPUS at (${r},${c})! Game over.`);
    gameOver=true;
    if(autoTimer){clearInterval(autoTimer);autoTimer=null;document.getElementById('btn-auto').textContent='Auto ▷▷';}
    revealAll(); renderGrid(); return;
  }
  addLog('info',`Move → (${r},${c})`);
  visitCell(r,c);
  let percepts=getPercepts(r,c);
  updatePercepts(r,c,percepts);
}

function bfsPath(sr,sc,er,ec){
  let q=[[sr,sc,[]]];
  let seen=new Set([key(sr,sc)]);
  while(q.length){
    let [r,c,path]=q.shift();
    let np=[...path,[r,c]];
    if(r===er&&c===ec) return np;
    neighbors(r,c).forEach(([nr,nc])=>{
      let k=key(nr,nc);
      if(!seen.has(k)&&(visited.has(k)||safe.has(k))){
        seen.add(k);
        q.push([nr,nc,np]);
      }
    });
  }
  return null;
}

function toggleAuto(){
  if(autoTimer){
    clearInterval(autoTimer);autoTimer=null;
    document.getElementById('btn-auto').textContent='Auto ▷▷';
  } else {
    document.getElementById('btn-auto').textContent='Stop ■';
    let ms=()=>parseInt(document.getElementById('speed').value)||700;
    autoTimer=setInterval(()=>{
      if(gameOver){clearInterval(autoTimer);autoTimer=null;document.getElementById('btn-auto').textContent='Auto ▷▷';return;}
      agentStep();
    }, ms());
    // Update interval on speed change
    document.getElementById('speed').oninput=()=>{
      if(autoTimer){clearInterval(autoTimer);autoTimer=setInterval(()=>{if(gameOver){clearInterval(autoTimer);autoTimer=null;return;}agentStep();},ms());}
    };
  }
}

function revealAll(){
  pits.forEach(p=>pitConf.add(key(p.r,p.c)));
  if(wumpusAlive) wumpusConf.add(key(wumpus.r,wumpus.c));
}

function updatePercepts(r,c,percepts){
  document.getElementById('agent-pos').textContent=`(${r},${c})`;
  let pl=document.getElementById('percept-list');
  if(percepts.length===0){
    pl.innerHTML='<span class="percept-tag none">None (OK)</span>';
  } else {
    pl.innerHTML=percepts.map(p=>`<span class="percept-tag ${p.toLowerCase()}">${p}</span>`).join('');
  }
}

function updateMetrics(){
  document.getElementById('m-steps').textContent=stepCount;
  document.getElementById('m-infer').textContent=inferenceCount;
  document.getElementById('m-safe').textContent=safe.size;
  document.getElementById('m-kb').textContent=KB.length;
}

function addLog(type,msg){
  kbLog.push({type,msg});
  if(kbLog.length>120) kbLog.shift();
  let el=document.getElementById('kb-log');
  el.innerHTML=kbLog.map(e=>`<div class="kb-entry ${e.type}">${e.msg}</div>`).join('');
  el.scrollTop=el.scrollHeight;
}

function setStatus(msg){
  document.getElementById('status-bar').textContent=msg;
}

function renderGrid(){
  let g=document.getElementById('grid');
  let size=Math.min(70, Math.floor((window.innerWidth>650?480:300)/Math.max(ROWS,COLS)));
  g.style.gridTemplateColumns=`repeat(${COLS},${size}px)`;
  g.innerHTML='';
  for(let r=ROWS-1;r>=0;r--){
    for(let c=0;c<COLS;c++){
      let cell=document.createElement('div');
      cell.className='cell';
      cell.style.width=size+'px';
      cell.style.height=size+'px';
      let k=key(r,c);
      let isAgent=agent.r===r&&agent.c===c;
      let isVisited=visited.has(k);
      let isSafe=safe.has(k);
      let isPitC=pitConf.has(k);
      let isWumpC=wumpusConf.has(k);
      if(isPitC) cell.classList.add('pit-confirmed');
      else if(isWumpC) cell.classList.add('wumpus-confirmed');
      else if(isVisited) cell.classList.add('visited');
      else if(isSafe) cell.classList.add('safe');
      else cell.classList.add('unknown');
      if(isAgent) cell.classList.add('agent');
      if(r===0&&c===0) cell.classList.add('start');
      // Coords
      let coord=document.createElement('div');
      coord.className='cell-coords';
      coord.textContent=`${r},${c}`;
      cell.appendChild(coord);
      // Icon
      let iconEl=document.createElement('div');
      iconEl.className='cell-icon';
      let icon='';
      if(isAgent) icon='🤖';
      else if(isPitC) icon='🕳';
      else if(isWumpC) icon='👾';
      else if(!isVisited&&!isSafe) icon='?';
      else if(isSafe&&!isVisited) icon='✓';
      else if(r===0&&c===0&&!isAgent) icon='🏠';
      iconEl.style.fontSize=(size*0.35)+'px';
      iconEl.textContent=icon;
      cell.appendChild(iconEl);
      // Percept hints for visited
      if(isVisited&&!gameOver){
        let p=getPercepts(r,c);
        if(p.length>0){
          let pl=document.createElement('div');
          pl.className='cell-percept';
          pl.style.fontSize=Math.max(7,size*0.12)+'px';
          pl.textContent=p.map(x=>x[0]).join('');
          cell.appendChild(pl);
        }
      }
      // Gold marker after game ends
      if(gameOver&&gold.r===r&&gold.c===c&&!isAgent){
        let gl=document.createElement('div');
        gl.className='cell-icon gold-tag';
        gl.style.fontSize=(size*0.28)+'px';
        gl.textContent='🏆';
        cell.appendChild(gl);
      }
      g.appendChild(cell);
    }
  }
}

// Init on load
window.addEventListener('load',()=>{ initGame(); });
