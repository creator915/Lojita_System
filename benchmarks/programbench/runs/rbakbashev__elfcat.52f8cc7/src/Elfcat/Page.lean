import Elfcat.Types
import Elfcat.Layout
namespace Elfcat.Page
open Elfcat.Types

def style : String := r###":root {
  color-scheme: light dark;
  --bg: #f6f8fa; --paper: #fff; --text: #202831; --dim: #546371;
  --line: #c9d3dc; --accent: #095e9c; --stripe: #f6f8fa; --mark: #ffdc83;
}
@media(prefers-color-scheme:dark) {
  :root {--bg:#191e24;--paper:#212831;--text:#e6edf3;--dim:#bac6d0;--line:#465565;
         --accent:#88c8ff;--stripe:#28313b;--mark:#675321;}
}
* {box-sizing:border-box}
body {margin:0;background:var(--bg);color:var(--text);font:15px/1.45 system-ui,sans-serif}
h1,h2,h3,p {margin:0 0 .6em} h1 {font-size:1.65rem;overflow-wrap:anywhere}
h2 {font-size:1.25rem} h3 {font-size:1.05rem;margin-top:1em}
a {color:var(--accent);text-underline-offset:.16em}
a:focus-visible,button:focus-visible,input:focus-visible,[tabindex]:focus-visible {outline:2px solid var(--accent);outline-offset:2px}
header, main, footer {width:min(95%,92rem);margin:auto}
header {padding:1.5em 0 .65em} header p,footer,.panel>p,.summary {color:var(--dim)}
nav {display:flex;gap:.9em;flex-wrap:wrap;margin-bottom:.5em} nav a {font-weight:600}
code, pre, .hexdump, .hex-head, output {font-family:ui-monospace,SFMono-Regular,Consolas,"Liberation Mono",monospace}
.panel,.elf-tables-panel,.contents-panel {background:var(--paper);border:1px solid var(--line);border-radius:6px;padding:1rem;margin:.8em 0}
.elf-tables-panel,.elf-table-scroll,.contents-panel,details {overflow:auto}
table {font-size:.92em;border-collapse:collapse;color:inherit;min-width:22em}
thead th {background:var(--stripe);text-align:left}
td,th {padding:.3em .6em;border:1px solid var(--line);vertical-align:top}
tbody th {text-align:left;font-weight:600} tbody tr:nth-child(even) {background:var(--stripe)}
caption {font-weight:bold;text-align:left;padding:.35em 0} details>summary {cursor:pointer;font-weight:600}
:target {outline:2px solid var(--accent);outline-offset:1px}
.band {display:grid;align-items:center;grid-template-columns:5.5em 1fr;gap:.4em;margin:.45em 0}
.band-track {position:relative;height:1.1em;border:1px solid var(--line);border-radius:3px;background:var(--stripe)}
.region {position:absolute;top:0;height:100%;min-width:2px;border-right:1px solid var(--paper);--color:#549db5;background:var(--color)}
.region.phdr,.region.seg {--color:#9c87bd}.region.shdr,.region.sect {--color:#4d9a83}
.region.shade1 {filter:brightness(.83)}.region.shade2 {filter:brightness(1.25)}
.region.shade3 {filter:brightness(.95)}.region.shade4 {filter:saturate(1.85)}
.region:hover,.region.hit {z-index:1;outline:2px solid var(--text);outline-offset:-1px}
.map-axis {display:flex;justify-content:space-between;margin-left:6em;color:var(--dim);font:small monospace}
#byte-view {overflow:hidden} .bar {display:flex;gap:1em;align-items:center;flex-wrap:wrap}
.bar form {display:flex;align-items:center;gap:.4em}.bar h2 {margin:0 auto 0 0}
input,button {font:inherit;border:1px solid var(--line);color:var(--text);background:var(--paper);border-radius:3px;padding:.15em .45em}
input {width:9em}button {cursor:pointer} .hint {color:var(--dim);margin:.45em 0;font-size:.9em}
#inspector {min-height:2.4em;padding:.38em .65em;background:var(--stripe);border:1px solid var(--line);border-bottom:0}
#inspector a {margin-left:.65em}.dump-scroll {border:1px solid var(--line);overflow:auto;max-height:73vh;max-height:min(52em,73vh)}
.hexdump,.hex-head {font-size:14px;line-height:1.5;white-space:pre;tab-size:4}
.hexdump {padding:.35em .6em;width:max-content;min-width:100%;font-variant-ligatures:none}
.hex-row {height:1.5em;cursor:crosshair}
.address {color:var(--dim);display:inline-block;min-width:9ch}
.hex,.ascii {display:inline-block}.hex {min-width:47ch}.ascii {color:var(--dim);margin-left:1ch}
.hex-head {padding:0 .6em;font-weight:bold;color:var(--dim)}
.range .hex {background:linear-gradient(to right,transparent var(--hs),var(--mark) var(--hs),var(--mark) var(--he),transparent var(--he))}
.range .ascii {background:linear-gradient(to right,transparent var(--as),var(--mark) var(--as),var(--mark) var(--ae),transparent var(--ae))}
#unit {position:absolute;visibility:hidden;pointer-events:none;white-space:pre}
footer {font-size:.88em;padding:.7em 0 1.5em}
@media(max-width:700px) {header,main,footer {width:98%}.panel,.elf-tables-panel {padding:.55rem}}
@media print {body {background:white;color:black}nav,form,.hint {display:none}.dump-scroll {max-height:none;overflow:visible}}
"###

def script : String := r###"(() => {
  'use strict';
  const byId = id => document.getElementById(id);
  const map = byId('file-map'), dump = byId('hexdump'), view = byId('dump-scroll');
  if (!map || !dump || !view) return;
  const ds = map.dataset, size = Number(ds.size), wide = ds.bits === '64';
  const inspector = byId('inspector'), field = byId('offset-input');
  const address = n => '0x' + n.toString(16);
  const regions = Array.from(map.querySelectorAll('.region'), a => ({
    el:a, name:a.dataset.label, dest:a.dataset.target,
    s:Number(a.dataset.start), e:Number(a.dataset.start)+Number(a.dataset.size)
  })).sort((a,b) => a.s-b.s || b.e-a.e);
  const ends = [];
  regions.forEach((r,i) => ends.push(Math.max(r.e,i ? ends[i-1] : 0)));
  function matches(p) {
    let lo=0,hi=regions.length;
    while (lo<hi) { const mid=Math.floor((lo+hi)/2); if (regions[mid].s<=p) lo=mid+1; else hi=mid; }
    const found=[];
    for (let i=lo-1;i>=0 && ends[i]>p;i--) if (regions[i].e>p) found.push(regions[i]);
    return found.sort((a,b)=>(a.e-a.s)-(b.e-b.s));
  }
  const w=wide ? 8 : 4;
  const eh=[['Magic',4],['EI_CLASS',1],['EI_DATA',1],['EI_VERSION',1],['EI_OSABI',1],
    ['EI_ABIVERSION',1],['EI_PAD',7],['e_type',2],['e_machine',2],['e_version',4],
    ['e_entry',w],['e_phoff',w],['e_shoff',w],['e_flags',4],['e_ehsize',2],['e_phentsize',2],
    ['e_phnum',2],['e_shentsize',2],['e_shnum',2],['e_shstrndx',2]];
  const ph=wide ? [['p_type',4],['p_flags',4],['p_offset',8],['p_vaddr',8],['p_paddr',8],
    ['p_filesz',8],['p_memsz',8],['p_align',8]] : [['p_type',4],['p_offset',4],['p_vaddr',4],
    ['p_paddr',4],['p_filesz',4],['p_memsz',4],['p_flags',4],['p_align',4]];
  const sh=[['sh_name',4],['sh_type',4],['sh_flags',w],['sh_addr',w],['sh_offset',w],
    ['sh_size',w],['sh_link',4],['sh_info',4],['sh_addralign',w],['sh_entsize',w]];
  function fieldAt(p) {
    function lookup(fields,d,pos,name,id) {
      for (const [k,len] of fields) { if(d<len) return {name:name+k, dest:id, s:pos, e:pos+len};
        d-=len; pos+=len; }
    }
    for (const [k,fields,title,id] of [['ph',ph,'Program header ','phdr-'],['sh',sh,'Section header ','shdr-']]) {
      const start=Number(ds[k+'off']), stride=Number(ds[k+'ent']), n=Number(ds[k+'num']);
      if (stride>0 && p>=start && p-start<stride*n) {
        const i=Math.floor((p-start)/stride), off=start+i*stride;
        const result=lookup(fields,p-off,off,title+i+' · ',id+i); if(result) return result;
      }
    }
    return lookup(eh,p,0,'','elf-header');
  }
  function rowAt(p) { return dump.children[Math.floor(p/16)]; }
  const cachedBytes = new WeakMap();
  function bytesOf(row) {
    let bytes=cachedBytes.get(row);
    if(!bytes) { bytes=[...row.querySelector('.hex').textContent.matchAll(/[0-9a-f]{2}/gi)]; cachedBytes.set(row,bytes); }
    return bytes;
  }
  function octet(p) {
    const row=rowAt(p), m=row && bytesOf(row)[p%16];
    return m ? parseInt(m[0],16) : 0;
  }
  function stringAt(region,p) {
    if(octet(p)===0) return 'NUL terminator';
    let i=p, j=p;
    while(i>region.s && p-i<64 && octet(i-1)!==0) --i;
    while(j<region.e && j-p<96 && octet(j)!==0) ++j;
    const chars=[];
    for(let k=i;k<j;k++) {const n=octet(k);
      chars.push(n>=32&&n<127 ? String.fromCharCode(n) : '\\x'+n.toString(16).padStart(2,'0'));
    }
    return 'string: “'+(i>region.s&&octet(i-1)!==0?'…':'')+chars.join('')+
      (j<region.e&&octet(j)!==0?'…':'')+'”';
  }
  function decoded(f) {
    const panel=byId(f.dest), range='[data-start="'+f.s+'"][data-size="'+(f.e-f.s)+'"]';
    if(!panel) return '';
    if(f.dest==='elf-header') {
      const link=panel.querySelector('td:last-child a'+range);
      const tr=link && link.closest('tr');
      return tr && tr.cells[1] ? tr.cells[1].textContent.trim() : '';
    }
    const link=panel.querySelector('td a'+range);
    return link ? link.textContent.trim() : '';
  }
  let marked=[], outlines=[], active=null, pinned=null;
  function clearPaint() {
    for(const row of marked) row.classList.remove('range');
    for(const a of outlines) a.classList.remove('hit');
    marked=[]; outlines=[];
  }
  function draw() {
    clearPaint();
    if(!active) return;
    const s=active.s,e=active.e;
    for(const r of matches(s)) {r.el.classList.add('hit'); outlines.push(r.el);}
    const first=dump.firstElementChild;
    if(!first) return;
    const height=first.getBoundingClientRect().height || 21;
    const top=Math.max(Math.floor((view.scrollTop-first.offsetTop+dump.offsetTop)/height)-2,0);
    const i0=Math.max(Math.floor(s/16),top);
    const i1=Math.min(Math.ceil(e/16),top+Math.ceil(view.clientHeight/height)+6,dump.childElementCount);
    for(let i=i0;i<i1;i++) {
      const row=dump.children[i], bytes=bytesOf(row);
      const a=Math.max(0,s-i*16), b=Math.min(bytes.length,e-i*16);
      if(b<=a||!bytes[a]||!bytes[b-1]) continue;
      for(const [k,v] of [['--hs',bytes[a].index],['--he',bytes[b-1].index+2],['--as',a],['--ae',b]])
        row.style.setProperty(k,v+'ch');
      row.classList.add('range'); marked.push(row);
    }
  }
  const prompt='Hover over a byte for details. Click to keep a selection.';
  function show(r) {
    if((!r&&!active)||(r&&active&&r.s===active.s&&r.e===active.e&&r.name===active.name)) return;
    active=r; inspector.textContent=r ? '' : prompt;
    if(r) {
      const from=r.s, code=document.createElement('code'); code.textContent=address(from);
      inspector.append(code);
      if(r.e===from+1) {
        const row=rowAt(from); const pair=row && bytesOf(row)[from%16];
        if(pair) inspector.append(' = 0x'+pair[0]+' ('+parseInt(pair[0],16)+')');
      } else inspector.append(' – '+address(r.e-1)+' · '+(r.e-from)+' bytes');
      if(r.name) inspector.append(' · '+r.name);
      const f=fieldAt(from), regionsHere=matches(from);
      if(f) {
        const value=decoded(f);
        if(value) f.name+=': '+value;
      }
      for(const hit of [...(f?[f]:[]),...regionsHere]) {
        const a=document.createElement('a'); a.href='#'+hit.dest; a.textContent=hit.name;
        inspector.append(a);
      }
      const strings=regionsHere.find(k=>k.el.classList.contains('strtab'));
      if(strings && r.e===from+1) inspector.append(' · '+stringAt(strings,from));
    }
    draw();
  }
  function byte(p) {return {s:p,e:p+1,name:''};}
  function go(r,hash) {
    if(!Number.isSafeInteger(r.s)||r.s<0||r.s>=size) return false;
    r.e=Math.min(Math.max(r.e,r.s+1),size); pinned=r;
    const row=rowAt(r.s); if(!row) return false;
    row.scrollIntoView({block:'center'});
    if(hash && history.replaceState) {
      try { history.replaceState(null,'','#byte-'+r.s); } catch (_) {}
    }
    field.value=address(r.s); show(r); draw(); return true;
  }
  function dataRange(el) {
    const s=Number(el.dataset.start), n=Number(el.dataset.size);
    if(!Number.isSafeInteger(s)||s<0||s>=size||!(n>0)) return null;
    return {s:s,e:Math.min(s+n,size),name:el.dataset.label||el.title||''};
  }
  function under(e) {
    const row=e.target.closest('.hex-row');
    if(row && dump.contains(row)) {
      const s=Number(row.dataset.off), hex=e.target.closest('.hex'), ascii=e.target.closest('.ascii');
      let i=0;
      if(hex || ascii) {
        const span=hex||ascii, ch=byId('unit').getBoundingClientRect().width||8;
        const col=Math.floor((e.clientX-span.getBoundingClientRect().left)/ch);
        const bytes=bytesOf(row);
        i=ascii ? col : bytes.reduce((n,b,j)=>col>=b.index ? j : n,0);
        i=Math.max(0,Math.min(i,bytes.length-1));
      }
      return byte(Math.min(s+i,size-1));
    }
    const a=e.target.closest('[data-start][data-size]'); return a && dataRange(a);
  }
  document.addEventListener('pointermove', e => {
    if(e.target.closest('#inspector')) return;
    const r=under(e); show(r || pinned);
  });
  document.addEventListener('click', e => {
    const a=e.target.closest('a[href^="#byte-"]');
    if(a && !e.metaKey && !e.ctrlKey && !e.shiftKey) {
      const r=dataRange(a)||byte(Number(a.hash.slice(6)));
      if(go(r,true)) e.preventDefault();
    } else if(e.target.closest('.hex-row')) {
      const r=under(e); if(r) { pinned=r; show(r); field.value=address(r.s); }
    }
  });
  const followHash=() => { const m=/^#byte-(\d+)$/.exec(location.hash); if(m) go(byte(Number(m[1])),false); };
  window.addEventListener('hashchange',followHash);
  let frame=false;
  function queuePaint() { if(!frame) {frame=true; requestAnimationFrame(()=>{frame=false;draw();});} }
  view.addEventListener('scroll',queuePaint,{passive:true}); window.addEventListener('resize',queuePaint);
  byId('jump').addEventListener('submit', e => {
    e.preventDefault(); const s=field.value.trim();
    if (!/^(?:\d+|0x[\da-f]+)$/i.test(s)||!go(byte(Number(s)),true)) {
      field.setCustomValidity('Enter an offset from 0 through '+address(size-1)+'.'); field.reportValidity();
    }
  });
  field.addEventListener('input',()=>field.setCustomValidity(''));
  view.addEventListener('keydown', e => {
    const step={ArrowRight:1,ArrowLeft:-1,ArrowDown:16,ArrowUp:-16};
    if (Object.hasOwn(step,e.key)) {
      e.preventDefault(); const p=(pinned||active||{s:0}).s;
      go(byte(Math.max(0,Math.min(size-1,p+step[e.key]))),false);
    } else if(e.key==='Escape') {pinned=null; show(null);}
  });
  followHash();
})();"###

private def docTitle (path : String) : String :=
  escapeHtml ((path.splitOn "/").getLast?.getD path)

def opening (path : String) (f : ElfFile) (tables contents : String) : String :=
  let title := docTitle path
  let summary := (if f.header.cls == 1 then "ELF32 · 32-bit" else "ELF64 · 64-bit") ++
    (if f.header.encoding == 1 then " · Little endian" else " · Big endian") ++
    " · " ++ toString f.data.size ++ " bytes (" ++ hex0x f.data.size ++ ")"
  "<!DOCTYPE html>\n<html lang=\"en\">\n<head>\n<meta charset=\"utf-8\">\n" ++
    "<meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">\n" ++
    "<meta name=\"generator\" content=\"elfcat 0.1.10\">\n<title>" ++ title ++
    " - elfcat</title>\n<style>\n" ++ style ++ "</style>\n</head>\n<body>\n" ++
    "<header><h1>elfcat · " ++ title ++ "</h1><p class=\"summary\"><strong>File:</strong> <code>" ++
    escapeHtml path ++ "</code> · " ++ summary ++ "</p>\n<nav aria-label=\"Report sections\">" ++
    "<a href=\"#file-map\">File layout</a><a href=\"#elf-header\">ELF header</a>" ++
    "<a href=\"#program-headers\">Program headers</a><a href=\"#section-headers\">Section headers</a>" ++
    (if contents.isEmpty then "" else "<a href=\"#contents\">Contents</a>") ++
    "<a href=\"#byte-view\">Hexdump</a></nav></header>\n<main>\n" ++
    Layout.render f ++ tables ++ (if contents.isEmpty then "" else
      "<div id=\"contents\" class=\"contents-panel\">\n" ++ contents ++ "</div>\n") ++
    "<section id=\"byte-view\" class=\"panel\"><div class=\"bar\"><h2>Hexdump</h2>" ++
    "<form id=\"jump\"><label for=\"offset-input\">File offset</label><input id=\"offset-input\" placeholder=\"0x0\" autocomplete=\"off\"><button type=\"submit\">Go</button></form></div>" ++
    "<p class=\"hint\">Addresses on the left are hexadecimal file offsets. The right column shows printable ASCII. Use the arrow keys in the dump to move a selection, or Escape to clear it.</p>\n" ++
    "<div id=\"inspector\">Hover over a byte for details. Click to keep a selection.</div>\n" ++
    "<div id=\"dump-scroll\" class=\"dump-scroll\" tabindex=\"0\" role=\"region\" aria-label=\"File hexdump\">" ++
    "<div class=\"hex-head\"><span id=\"unit\">0</span>Offset    Hexadecimal                                      ASCII</div>\n" ++
    "<div id=\"hexdump\" class=\"hexdump\">\n"

def closing : String :=
  "</div></div></section>\n</main><footer>Generated by elfcat 0.1.10</footer>\n" ++
    "<script>\n" ++ script ++ "\n</script>\n</body>\n</html>\n"

end Elfcat.Page
