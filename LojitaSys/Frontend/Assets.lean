import LojitaCtx.Posix.Types
namespace LojitaSys.Frontend.Assets

def styles : String := r###"
:root{
 color-scheme:dark;--bg:#121518;--rail:#191d20;--side:#161a1d;--card:#1d2225;--line:#32383b;--soft:#282e31;
 --ink:#ecf1ed;--mute:#a4afb0;--dim:#899596;--mint:#a5e8c5;--tint:#25382e;--bad:#f2b6a3;
 --mono:ui-monospace,SFMono-Regular,Consolas,"Liberation Mono",monospace;
 font:14px/1.5 system-ui,-apple-system,"Segoe UI",sans-serif;background:var(--bg);color:var(--ink)
}
*{box-sizing:border-box}body{margin:0}button,input,textarea,select{font:inherit;color:inherit}
button,select{cursor:pointer}button{border:1px solid var(--line);background:var(--card);border-radius:7px;padding:6px 10px}
button:hover:not(:disabled){border-color:#61716c;background:#29312e}button:disabled,select:disabled{opacity:.43;cursor:default}
:focus-visible{outline:2px solid var(--mint);outline-offset:3px}[hidden]{display:none!important}
h1,h2,h3,p,pre{margin:0}svg{flex:none;vertical-align:middle}.mono,code,.badge,.pill,.eyebrow,.cap,kbd{font-family:var(--mono)}
#app{height:100vh;height:100dvh;display:grid;grid-template-columns:252px minmax(0,1fr) 320px;overflow:hidden}
#app.drawer-off{grid-template-columns:252px minmax(0,1fr) 0}
#sidebar,#inspector{min-height:0;min-width:0;display:flex;flex-direction:column}
#sidebar{background:var(--rail);border-right:1px solid var(--line);padding:24px 16px 14px;gap:18px}
.brand{display:flex;align-items:center;gap:11px;padding:1px 6px}.brand strong{font-size:23px;font-weight:650;letter-spacing:-1.2px}
.brand .cap{display:block;color:var(--dim);font-size:10px;letter-spacing:.1em}
.mark{width:37px;height:37px;background:var(--mint);color:#18271e;border-radius:10px;display:grid;place-items:center}
.kernelBox{margin:0 4px;padding:11px 12px;border:1px solid var(--line);border-radius:9px;background:var(--side)}
.krow,.pair,.row,.tabbar,.metrics,.chips{display:flex;align-items:center;gap:8px}.pair,.krow{justify-content:space-between}
.krow{font-size:12px}.krow+.krow{margin-top:9px}.key,.sub{color:var(--mute)}.live{display:inline-flex;align-items:center;gap:6px}
.dot{width:7px;height:7px;border-radius:50%;background:#9c9383}.live[data-online=true] .dot{background:var(--mint);box-shadow:0 0 0 3px #a5e8c512}
.pill,.badge{font-size:10.5px;border:1px solid var(--line);border-radius:5px;padding:2px 6px;color:#b9c2c1;white-space:nowrap}
#closure{color:var(--mint);background:#202d26;border-color:#34463c}
#newThread{background:#28322d;border-color:#405047;color:#e1f2e5;text-align:left;font-weight:570;display:flex;align-items:center;justify-content:space-between;padding:10px 12px}
#newThread span:first-child{display:flex;gap:9px;align-items:center}kbd{font-size:10px;color:var(--mute);font-weight:400}
.eyebrow{font-size:10px;text-transform:uppercase;letter-spacing:.14em;color:var(--dim);font-weight:600}
.listhead{padding:0 6px}#threadList{min-height:0;overflow:auto;flex:1;margin-top:-9px}
.listEmpty{padding:12px;color:var(--dim);font-size:12px}.thread{display:grid;width:100%;gap:4px;text-align:left;padding:9px 10px;margin:3px 0;border-color:transparent;background:transparent}
.thread[aria-current=true]{background:#262f2a;border-color:#3a493f}.thread strong{font-size:13px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.thread small{font-size:11.5px;color:var(--dim);overflow:hidden;text-overflow:ellipsis;white-space:nowrap}.badge{padding:1px 5px;font-size:9px}
.badge[data-state=running],.badge[data-state=solved]{color:var(--mint)}.badge[data-state=refuted]{color:var(--bad)}
.sidefoot{border-top:1px solid var(--line);padding:14px 5px 0;display:grid;gap:5px}
#wsPath{direction:rtl;text-align:left;white-space:nowrap;overflow:hidden;text-overflow:ellipsis;color:var(--mute);font-size:11.5px}
#main{min-width:0;min-height:0;display:grid;grid-template-rows:auto minmax(0,1fr) auto}
header.bar,.drawerHead{height:68px;border-bottom:1px solid var(--line);padding:0 22px;display:flex;align-items:center;justify-content:space-between;gap:10px}
.bar .titleStack{min-width:0}.bar h1{font-size:16px;letter-spacing:-.35px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}.bar .eyebrow{font-size:9px}
.metrics{gap:6px;font:10px var(--mono);color:var(--mute)}.quietButton{font-size:12px;white-space:nowrap;display:inline-flex;align-items:center;gap:6px}
#timeline{min-width:0;overflow:auto;display:flex;flex-direction:column;scrollbar-color:#37413c transparent}
.hero{width:min(580px,100%);padding:42px clamp(22px,4vw,58px);margin:auto;align-self:center}
.glyph{position:relative;display:grid;place-items:center;width:64px;height:64px;color:var(--mint);border-radius:14px;background:#1d2a24;border:1px solid #35473c}
.hero .eyebrow{color:var(--mint);margin:20px 0 8px}.hero h2{font-size:clamp(26px,2.6vw,40px);font-weight:580;line-height:1.14;letter-spacing:-1.5px}
.hero p{color:var(--mute);font-size:14px;line-height:1.7;margin:13px 0 19px;max-width:410px}
.hero button{background:transparent}.feed{width:min(850px,100%);padding:24px clamp(16px,3vw,42px);margin:0 auto}
.turn{margin:0 0 22px}.turn h3,.seals h3{display:flex;gap:9px;align-items:center;font-size:12px;letter-spacing:.015em;margin:0 0 9px}
.turn h3:before{content:"";width:7px;height:7px;background:#b7c6df;border-radius:2px}.turn.reply h3:before{background:var(--mint)}
.bodytext{white-space:pre-wrap;overflow-wrap:anywhere;line-height:1.7}
.turn.user .bodytext{padding:12px 15px;border:1px solid var(--line);border-radius:4px 11px 11px;background:var(--card)}
.events{margin:0 0 20px;border:1px solid var(--line);background:#151a19;border-radius:8px}.events summary{cursor:pointer;color:var(--mute);padding:8px 11px;font:11.5px var(--mono)}
.events pre{max-height:235px;overflow:auto;white-space:pre-wrap;overflow-wrap:anywhere;padding:10px 12px;border-top:1px solid var(--soft);font:11.5px/1.65 var(--mono);color:#c0ccbf}
.seal{padding:10px 12px;border:1px solid var(--line);border-left:2px solid #78bb94;border-radius:5px;background:var(--card);margin:8px 0;font-size:12px;overflow-wrap:anywhere}
.seal.refuted{border-left-color:#d59e89}.seal b{color:var(--mint);font:11px var(--mono)}.seal.refuted b{color:var(--bad)}.seal code{display:block;color:var(--mute);font-size:10px;padding-top:4px}
#composer{padding:8px clamp(14px,2.5vw,38px) 16px;width:min(930px,100%);margin:auto}
.composeBox{border:1px solid #404b46;border-radius:13px;padding:12px 14px;background:var(--card);box-shadow:0 8px 20px #0002}
.composeBox:focus-within{border-color:#687e71}textarea{display:block;width:100%;resize:vertical;min-height:60px;max-height:22vh;border:0;background:none;outline:0;font-size:14px;padding:0}
textarea::placeholder{color:#98a59e}.controls{display:flex;align-items:flex-end;gap:8px;flex-wrap:wrap;margin-top:5px}
.controls label{display:grid;gap:3px;color:var(--dim);font:9px var(--mono);letter-spacing:.04em}
select{font:11px var(--mono);background:#202629;border:1px solid var(--line);border-radius:5px;padding:4px 3px;max-width:150px}
.primary{background:var(--mint);color:#12261a;border-color:var(--mint);font-weight:650}.primary:hover:not(:disabled){background:#c9f4da;color:#102419}
#send{margin-left:auto;align-self:flex-end;min-width:68px}#send.stopping{background:#47322e;color:#ffdbcf;border-color:#76554b}
.hints{display:flex;align-items:center;justify-content:space-between;margin-top:8px;font-size:10px;color:var(--dim)}
#notice{min-height:0;color:var(--bad);font-size:12px;margin:0 0 6px;overflow-wrap:anywhere}
#inspector{background:var(--side);border-left:1px solid var(--line);overflow:hidden}
.drawer-off #inspector{visibility:hidden}.drawerHead{padding:0 18px;height:68px;flex-shrink:0}.drawerHead h2{font-size:14px;font-weight:600}
.drawerHead .eyebrow{font-size:9px}.iconBtn{border-color:transparent;background:transparent;color:var(--mute);padding:3px 7px}
#inspector .contents{overflow:auto;min-height:0;padding:16px}.tabbar{gap:0;background:#101315;border:1px solid var(--line);border-radius:7px;padding:3px}
.tabbar button{flex:1;font-size:12px;background:transparent;border:0;color:var(--mute);padding:5px}.tabbar button[aria-selected=true]{color:var(--ink);background:#2b3331}
.tabcap{margin:22px 2px 9px}.drawerEmpty{color:var(--dim);padding:15px 12px;border:1px dashed var(--line);border-radius:7px;font-size:12px}
.file{width:100%;text-align:left;color:#b9d5c5;font:12px var(--mono);padding:6px;background:transparent;border-color:transparent;overflow-wrap:anywhere}
.file[aria-current=true]{background:var(--tint)}.codeBox{margin-top:14px}.codeBox p{color:var(--mint);font:11px var(--mono);overflow-wrap:anywhere;margin-bottom:6px}
.codeBox pre{background:#101416;border:1px solid var(--soft);padding:10px;overflow:auto;max-height:52vh;font:11.5px/1.65 var(--mono)}
dialog{width:min(390px,90vw);border:1px solid #48544c;background:var(--rail);color:var(--ink);border-radius:13px;padding:22px}
dialog::backdrop{background:#080b0caa}dialog h2{font-size:21px;margin:3px 0 15px}dialog input{display:block;width:100%;background:#101516;border:1px solid var(--line);border-radius:6px;padding:9px;margin:5px 0}
dialog small{color:var(--dim)}dialog .row{margin-top:18px;justify-content:flex-end}#createError{color:var(--bad);font-size:12px}
#mobileNav,#hideNav{display:none}
@media(max-width:1100px){#app{grid-template-columns:222px minmax(0,1fr) 280px}#app.drawer-off{grid-template-columns:222px minmax(0,1fr) 0}.bar{flex-wrap:wrap}.metrics{display:none}}
@media(max-width:900px){#app,#app.drawer-off{grid-template-columns:212px minmax(0,1fr)}#inspector{position:fixed;z-index:4;right:0;top:0;bottom:0;width:min(340px,94vw);box-shadow:-16px 0 40px #0005}.drawer-off #inspector{display:none}}
@media(max-width:640px){#hideNav{display:block;margin-left:auto}#app,#app.drawer-off{grid-template-columns:minmax(0,1fr)}#sidebar{display:none}#app.show-nav #sidebar{display:flex;position:fixed;z-index:5;inset:0 auto 0 0;width:min(280px,90vw);box-shadow:15px 0 45px #0007}#mobileNav{display:block}header.bar{padding:0 12px;gap:6px}#topRole{display:none}#composer{padding:6px 10px 10px}.controls{gap:5px}.hero{padding:24px}.hero h2{font-size:30px}}
@media(prefers-reduced-motion:no-preference){button{transition:background-color .12s,border-color .12s}}
"###

def workspaceView : String := r###"
<div id="app" data-app-ready="false">
<aside id="sidebar" aria-label="Thread sidebar">
  <div class="brand"><span class="mark" aria-hidden="true"><svg width="25" height="25" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linejoin="round"><path d="M3 6l6 3.5v7l6-3.5 6 3.5-12 7-6-3.5z" transform="translate(0 -2)"/><path d="M9 7.5l6-3.5 6 3.5-6 3.5z"/></svg></span><div><strong>Lojita</strong><span class="cap">LOCAL WORKBENCH</span></div><button id="hideNav" class="iconBtn" aria-label="Close threads">×</button></div>
  <div class="kernelBox"><div class="krow"><span class="key mono">kerneld</span><span id="kernel" class="live"><i class="dot"></i><span id="kernelText">Checking…</span></span></div><div class="krow"><span class="key">Closure</span><code id="closure" class="pill">—</code></div></div>
  <button id="newThread"><span><b aria-hidden="true">＋</b> New Thread</span><kbd>N</kbd></button>
  <div class="pair listhead"><span class="eyebrow">Threads</span><span class="badge" id="threadCount">0</span></div>
  <nav id="threadList" aria-label="Threads"><div class="listEmpty">Loading threads…</div></nav>
  <div class="sidefoot"><span class="eyebrow">Workspace</span><code id="wsPath">Connecting…</code></div>
</aside>
<main id="main"><header class="bar">
  <div class="row" style="min-width:0"><button id="mobileNav" class="iconBtn" aria-label="Show threads">☰</button><div class="titleStack"><div class="eyebrow">Run console</div><h1 id="title">Workspace</h1></div></div>
  <div class="row"><code id="topRole" class="pill">sys_integrator</code><span id="metrics" class="metrics" title="Solved / refuted">0 solved · 0 refuted</span><button id="toggle" class="quietButton" aria-controls="inspector" aria-expanded="true"><svg width="14" height="14" viewBox="0 0 16 16" fill="none" stroke="currentColor"><rect x="1.5" y="2.5" width="13" height="11" rx="2"/><path d="M9.5 3v10"/></svg> Inspector</button></div>
</header>
<section id="timeline" aria-label="Run timeline"><div id="hero" class="hero">
  <div class="glyph" aria-hidden="true"><svg width="39" height="39" viewBox="0 0 40 40" fill="none" stroke="currentColor" stroke-width="1.7"><path d="M7 10h7l10 10h8M7 30h7l10-10M7 20h7"/><circle cx="6" cy="10" r="2.5" fill="#1d2a24"/><circle cx="6" cy="30" r="2.5" fill="#1d2a24"/><circle cx="33" cy="20" r="2.5" fill="#1d2a24"/></svg></div>
  <div class="eyebrow" id="heroKicker">Thread workspace</div><h2 id="heroTitle">Start a thread.</h2>
  <p id="heroText">Give a task its own space. Send a prompt, follow the run, and inspect its source and verified seals.</p><button id="heroAction">Create a thread →</button>
</div><div id="feed" class="feed" hidden></div></section>
<form id="composer" aria-label="Prompt composer"><div id="notice" role="alert"></div><div class="composeBox">
  <textarea id="prompt" rows="2" aria-label="Prompt" placeholder="Describe a task for Lojita…"></textarea>
  <div class="controls"><label>Role<select id="role"><option>sys_integrator</option></select></label><label>Mode<select id="mode"><option>solve</option><option>refute</option></select></label><label>Session<select id="session"><option>fresh</option><option>resume</option></select></label><button id="send" class="primary" disabled>Run ↑</button></div>
</div><div class="hints"><span id="sync" role="status">Connecting to server…</span><kbd>Ctrl / ⌘ + Enter</kbd></div></form>
</main>
<aside id="inspector" aria-label="Inspector"><div class="drawerHead"><div><div class="eyebrow">Thread artifacts</div><h2>Inspector</h2></div><button id="closeInspector" aria-label="Close inspector" class="iconBtn">×</button></div>
<div class="contents"><div class="tabbar" role="tablist" aria-label="Artifacts"><button id="filesTab" role="tab" aria-selected="true" aria-controls="filePanel">Files</button><button id="ledgerTab" role="tab" aria-selected="false" aria-controls="ledgerPanel">Ledger</button></div>
<section id="filePanel" role="tabpanel"><div class="eyebrow tabcap">src/</div><div id="fileList" class="drawerEmpty">Select a thread to browse source.</div><div class="codeBox" id="codeBox" hidden><p id="codePath"></p><pre tabindex="0"><code id="code"></code></pre></div></section>
<section id="ledgerPanel" role="tabpanel" hidden><div class="eyebrow tabcap">Verified entries</div><div id="seals"></div></section></div>
</aside></div>
<dialog id="createDlg"><form id="createForm"><div class="eyebrow">Workspace / create</div><h2>New thread</h2><label for="slug">Thread name</label><input id="slug" maxlength="64" required autocomplete="off" placeholder="e.g. ledger-review"><small>Letters, digits, dots, dashes and underscores.</small><div id="createError" role="alert"></div><div class="row"><button type="button" id="cancel">Cancel</button><button id="createBtn" class="primary">Create thread</button></div></form></dialog>"###

def client : String := r###"
'use strict';
const $=id=>document.getElementById(id), app=$('app');
const el=(tag,cls,txt)=>{const n=document.createElement(tag);if(cls)n.className=cls;if(txt!==undefined)n.textContent=txt;return n};
let active='', detail=null, rows=[], roles=[], epoch=0, pending=false, timer, fileEpoch=0;
let filePath='', initControls=true, detailSig='', followLog=true;
const drafts=new Map();
const errText=e=>e instanceof Error ? e.message : String(e);
const notice=m=>{$('notice').textContent=m||''};
function clientFault(m){app.dataset.clientError='true';notice(m||'Unexpected client error')}
addEventListener('error',e=>clientFault(e.message));
addEventListener('unhandledrejection',e=>clientFault(errText(e.reason)));
async function api(path,data){
 const opts=data===undefined?{}:{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify(data)};
 const resp=await fetch('/api/'+path,{...opts,cache:'no-store'});
 const j=await resp.json();if(!resp.ok)throw new Error(j.error||('HTTP '+resp.status));return j
}
function configureDrawer(on){
 app.classList.toggle('drawer-off',!on);$('toggle').setAttribute('aria-expanded',String(on));
 $('inspector').inert=!on
}
configureDrawer(!matchMedia('(max-width:900px)').matches);
$('toggle').onclick=()=>configureDrawer(app.classList.contains('drawer-off'));
$('closeInspector').onclick=()=>{configureDrawer(false);$('toggle').focus()};
$('mobileNav').onclick=()=>app.classList.toggle('show-nav');
$('hideNav').onclick=()=>{app.classList.remove('show-nav');$('mobileNav').focus()};
function tab(ledger){
 $('filesTab').setAttribute('aria-selected',String(!ledger));$('ledgerTab').setAttribute('aria-selected',String(ledger));
 $('filePanel').hidden=ledger;$('ledgerPanel').hidden=!ledger
}
$('filesTab').onclick=()=>tab(false);$('ledgerTab').onclick=()=>tab(true);
function createDialog(){
 $('slug').value='';$('createError').textContent='';$('createDlg').showModal();$('slug').focus()
}
$('newThread').onclick=createDialog;$('cancel').onclick=()=>$('createDlg').close();
function selectThread(n){
 app.classList.remove('show-nav');if(active===n)return;drafts.set(active,$('prompt').value);active=n;$('prompt').value=drafts.get(n)||'';
 detail=null;detailSig='';initControls=true;fileEpoch++;filePath='';$('codeBox').hidden=true;
 app.classList.remove('show-nav');notice('');renderDetail();buttons()
}
function listView(){
 const nav=$('threadList');nav.replaceChildren();$('threadCount').textContent=rows.length;
 if(!rows.length)nav.append(el('div','listEmpty','No threads yet.'));
 for(const t of rows){
  const b=el('button','thread');b.setAttribute('aria-current',String(t.name===active));
  const head=el('span','pair'),name=el('strong','',t.name),badge=el('span','badge',t.status);
  badge.dataset.state=t.status;head.append(name,badge);b.append(head,el('small','',t.lastPromptPreview||t.role));
  b.onclick=()=>{selectThread(t.name);listView();refresh()};nav.append(b)
 }
}
function statusView(s){
 $('kernel').dataset.online=String(s.kernelOnline);$('kernelText').textContent=s.kernelOnline?'Online':'Offline';
 $('closure').textContent=s.closureHash.slice(0,9);$('closure').title=s.closureHash;
 $('wsPath').textContent=s.workspace;$('wsPath').title=s.workspace;
 if(JSON.stringify(roles)!==JSON.stringify(s.roles)){
  const v=$('role').value;roles=s.roles;$('role').replaceChildren(...roles.map(x=>el('option','',x)));
  $('role').value=roles.includes(v)?v:(roles.includes('sys_integrator')?'sys_integrator':roles[0]||'')
 }
}
function sealCard(e,neg){
 const c=el('div','seal '+(neg?'refuted':'solved'));
 c.append(el('b','',neg?'Refute':'ModSeal'),document.createTextNode('  '+e.modName),el('div','sub',e.key),el('code','',e.snapHash));return c
}
function turn(label,value,kind){
 const t=el('article','turn '+kind);t.append(el('h3','',label),el('div','bodytext',value));return t
}
function timeline(){
 const d=detail,feed=$('feed'),hero=$('hero');
 const has=d&&(d.prompt||d.eventsTail||d.lastMessage||d.running||d.ledger.solved.length||d.ledger.refuted.length);
 hero.hidden=!!has;feed.hidden=!has;
 if(!has){
  $('heroKicker').textContent=active?'Run console / ready':'Thread workspace';
  $('heroTitle').textContent=active?'What should we work on?':'Start a thread.';
  $('heroText').textContent=active?'Describe a task below. Execution events, the final reply, and kernel-verified seals will appear here.':'Give a task its own space. Send a prompt, follow the run, and inspect its source and verified seals.';
  $('heroAction').textContent=active?'Write a prompt ↓':'Create a thread →';
  $('heroAction').onclick=active?()=>$('prompt').focus():createDialog;return
 }
 const lane=$('timeline'),atEnd=lane.scrollHeight-lane.scrollTop-lane.clientHeight<80;
 const old=feed.querySelector('.events pre'),logY=old?old.scrollTop:0,logEnd=!old||old.scrollHeight-old.scrollTop-old.clientHeight<40;
 feed.replaceChildren();
 if(d.prompt)feed.append(turn('You',d.prompt,'user'));
 if(d.eventsTail||d.running){
  const block=el('details','events');block.open=followLog;block.ontoggle=()=>{if(block.isConnected)followLog=block.open};
  const log=el('pre','',d.eventsTail||'Waiting for execution output…');
  block.append(el('summary','',d.running?'Execution feed · running':'Execution feed'),log);feed.append(block);
  log.scrollTop=logEnd?log.scrollHeight:logY
 }
 if(d.lastMessage)feed.append(turn(d.lastMessageCurrent?'Lojita':'Lojita · previous reply',d.lastMessage,'reply'));
 if(d.ledger.solved.length+d.ledger.refuted.length){
  const box=el('section','seals');box.append(el('h3','','Verification ledger'));
  for(const x of d.ledger.solved)box.append(sealCard(x,false));
  for(const x of d.ledger.refuted)box.append(sealCard(x,true));feed.append(box)
 }
 if(atEnd)lane.scrollTop=lane.scrollHeight
}
async function showFile(path){
 const token=++fileEpoch,n=active;filePath=path;$('codeBox').hidden=false;$('codePath').textContent=path;$('code').textContent='Loading…';
 for(const f of $('fileList').children)f.setAttribute('aria-current',String(f.textContent===path));
 try{const j=await api('file/'+encodeURIComponent(n)+'/'+path.split('/').map(encodeURIComponent).join('/'));
  if(token===fileEpoch)$('code').textContent=j.content
 }catch(e){if(token===fileEpoch)$('code').textContent=errText(e)}
}
function artifacts(){
 const d=detail,files=d?d.srcFiles:[],fs=$('fileList'),ss=$('seals');fs.replaceChildren();ss.replaceChildren();
 fs.className=files.length?'':'drawerEmpty';
 if(!files.length)fs.textContent=active?'No source files in this thread.':'Select a thread to browse source.';
 for(const path of files){const f=el('button','file',path);f.setAttribute('aria-current',String(filePath===path));f.onclick=()=>showFile(path);fs.append(f)}
 if(!files.includes(filePath)){$('codeBox').hidden=true;filePath='';fileEpoch++}
 if(d){for(const e of d.ledger.solved)ss.append(sealCard(e,false));for(const e of d.ledger.refuted)ss.append(sealCard(e,true))}
 if(!ss.childElementCount)ss.append(el('div','drawerEmpty','No verified entries yet.'))
}
function buttons(){
 const running=!!detail?.running,locked=pending||!active||!detail;
 $('send').textContent=running?'Stop ■':'Run ↑';$('send').classList.toggle('stopping',running);
 $('send').disabled=locked||(!running&&(!$('prompt').value.trim()||!$('role').value));
 for(const id of ['role','mode','session'])$(id).disabled=locked||running;
 $('prompt').disabled=!active;$('prompt').placeholder=active?'Describe a task for Lojita…':'Create a thread to send a prompt…'
}
function renderDetail(){
 const d=detail;$('title').textContent=active||'Workspace';
 $('metrics').textContent=(d?.ledger.solved.length||0)+' solved · '+(d?.ledger.refuted.length||0)+' refuted';
 $('topRole').textContent=d?.session.role||'sys_integrator';
 if(d&&initControls){initControls=false;if(roles.includes(d.session.role))$('role').value=d.session.role;
  $('session').value=d.session.ref?'resume':'fresh'}
 timeline();artifacts();buttons()
}
function schedule(){clearTimeout(timer);timer=setTimeout(refresh,rows.some(t=>t.status==='running')?2000:8000)}
async function refresh(){
 clearTimeout(timer);const ticket=++epoch;
 try{
  const [s,t]=await Promise.all([api('status'),api('threads')]);
  if(ticket!==epoch)return;if(!s.ok||!Array.isArray(t.threads))throw new Error('Invalid workspace response');
  rows=t.threads;statusView(s);
  if(!rows.some(x=>x.name===active))selectThread(rows[0]?.name||'');listView();
  const d=active?await api('thread/'+encodeURIComponent(active)):null;
  if(ticket!==epoch)return;const sig=JSON.stringify(d);detail=d;
  if(sig!==detailSig){detailSig=sig;renderDetail()}else buttons();
  app.dataset.appReady='true';$('sync').textContent=rows.some(x=>x.status==='running')?'Live · polling every 2 s':'Workspace synced'
 }catch(e){if(ticket===epoch){app.dataset.appReady='false';$('sync').textContent='Connection issue · '+errText(e)}}
 finally{if(ticket===epoch)schedule()}
}
$('createForm').onsubmit=async e=>{
 e.preventDefault();const name=$('slug').value.trim();
 $('createError').textContent='';$('createBtn').disabled=true;
 try{const r=await api('threads',{name});selectThread(r.name);$('createDlg').close();await refresh();$('prompt').focus()}
 catch(e){$('createError').textContent=errText(e)}finally{$('createBtn').disabled=false}
};
$('prompt').oninput=buttons;
$('composer').onsubmit=async e=>{
 e.preventDefault();if($('send').disabled||pending||!detail)return;
 const name=active,stop=detail.running,txt=$('prompt').value;
 pending=true;buttons();notice('');
 try{const path='thread/'+encodeURIComponent(name);
  if(stop)await api(path+'/abort',{});
  else{await api(path+'/run',{prompt:txt,role:$('role').value,branchMode:$('mode').value,sessionMode:$('session').value});
   if(active===name&&$('prompt').value===txt)$('prompt').value='';drafts.delete(name)}
 }catch(e){notice(errText(e))}finally{await refresh();pending=false;buttons()}
};
document.addEventListener('keydown',e=>{
 if(e.key==='Enter'&&(e.ctrlKey||e.metaKey)&&!$('createDlg').open&&!detail?.running&&!$('send').disabled){e.preventDefault();$('composer').requestSubmit()}
 const typing=/^(INPUT|TEXTAREA|SELECT)$/.test(e.target.tagName);
 if(!typing&&!e.metaKey&&!e.ctrlKey&&!e.altKey&&e.key==='n'&&!$('createDlg').open){e.preventDefault();createDialog()}
 if(e.key==='Escape'){app.classList.remove('show-nav');if(matchMedia('(max-width:900px)').matches)configureDrawer(false)}
});
refresh();
"###

def html : String :=
  r###"<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1"><meta name="color-scheme" content="dark"><link rel="icon" href="data:,"><title>Lojita · Local workbench</title><style>"### ++ styles ++ "</style></head><body>" ++ workspaceView ++
  "<script>" ++ client ++ "</script></body></html>"

def pageBytes : LojitaCtx.Posix.Bytes := html.toUTF8.data.toList

end LojitaSys.Frontend.Assets
