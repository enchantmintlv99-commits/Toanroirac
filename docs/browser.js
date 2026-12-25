// Presentation and transport only. All mathematical work is done by Python.
const root=document.getElementById('root'),busy=document.getElementById('busy');
let worker,pending=false,started=false,requestId=0,activeId=0;
function reportError(message){
 busy.hidden=true;pending=false;
 if(!started){document.getElementById('loadline').hidden=true;document.getElementById('boot-status').textContent='Không khởi động được Python: '+message+'. Hãy thử tải lại hoặc dùng phiên bản Python chạy cục bộ.';return}
 const r=document.getElementById('result');if(r){r.replaceChildren();let b=document.createElement('div');b.className='banner bad';b.textContent='Không thể thực hiện: '+message;r.append(b)}
}
function pageFromUrl(){return new URLSearchParams(location.search).get('page')||'analyze'}
function send(page,data={},push=false){
 if(pending)return;
 if(push)history.pushState({page},'', '?page='+encodeURIComponent(page));
 activeId=++requestId;pending=true;if(started)busy.hidden=false;
 worker.postMessage({id:activeId,page,data})
}
try{
 if(location.protocol==='file:')throw Error('Bạn đang mở file index.html trực tiếp. Mở CMD trong thư mục docs, chạy python -m http.server 8000 --bind 127.0.0.1, sau đó dùng http://localhost:8000');
 worker=new Worker('python-worker.js');worker.onmessage=({data:m})=>{
  if(m.type==='progress'){if(!started)document.getElementById('boot-status').textContent=m.message;return}
  if(m.type==='ready'){send(pageFromUrl());return}
  if(m.type==='error'){reportError(m.message);return}
  if(m.type==='page'&&m.id===activeId){
   const doc=new DOMParser().parseFromString(m.html,'text/html');
   root.replaceChildren(...Array.from(doc.body.children).filter(el=>el.tagName!=='SCRIPT').map(el=>document.importNode(el,true)));
   document.title=doc.title;busy.hidden=true;pending=false;started=true;window.scrollTo(0,0);
  }
 };
 worker.onerror=()=>reportError('Trình thông dịch hoặc mã Python không tải được');
}catch(e){reportError(e.message)}
document.addEventListener('click',e=>{
 const b=e.target.closest('button');if(b){
  if(b.id==='menu'){document.querySelector('#sidebar')?.classList.toggle('open');return}
  const t=document.getElementById(b.dataset.target);
  if(t&&b.dataset.symbol){t.setRangeText(b.dataset.symbol,t.selectionStart,t.selectionEnd,'end');t.focus();return}
  if(t&&b.dataset.example){t.value=b.dataset.example;t.focus();return}
 }
 const a=e.target.closest('a[href]');if(a&&!a.hasAttribute('download')){
  const u=new URL(a.href,location.href);if(u.origin===location.origin&&u.pathname===location.pathname&&u.searchParams.has('page')){e.preventDefault();send(u.searchParams.get('page'),{},true)}
 }
});
document.addEventListener('submit',e=>{
 if(!e.target.matches('form'))return;e.preventDefault();
 const fd=new FormData(e.target);if(e.submitter?.name)fd.set(e.submitter.name,e.submitter.value);
 send(fd.get('page')||pageFromUrl(),Object.fromEntries(fd))
});
window.addEventListener('popstate',()=>send(pageFromUrl()));
