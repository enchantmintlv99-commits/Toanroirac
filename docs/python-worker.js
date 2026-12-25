// Pyodide is the CPython WebAssembly runtime. Python files are served by this site.
let py;
async function boot(){
 try{
  postMessage({type:'progress',message:'Đang tải trình thông dịch Python (Pyodide)…'});
  importScripts('https://cdn.jsdelivr.net/pyodide/v0.26.4/full/pyodide.js');
  py=await loadPyodide({indexURL:'https://cdn.jsdelivr.net/pyodide/v0.26.4/full/'});
  postMessage({type:'progress',message:'Đang nạp bộ thuật toán LogicLab bằng Python…'});
  py.FS.mkdir('/logiclab');
  for(const name of ['logic.py','discrete.py','checker.py','lean_export.py','app.py','test_logic.py']){
   const res=await fetch('python/'+name);if(!res.ok)throw Error('Không tải được '+name);
   py.FS.writeFile('/logiclab/'+name,await res.text(),{encoding:'utf8'});
  }
  await py.runPythonAsync("import sys, json\nsys.path.insert(0, '/logiclab')\nimport app");
  postMessage({type:'ready'});
 }catch(e){postMessage({type:'error',message:String(e.message||e)})}
}
self.onmessage=async ({data:m})=>{
 try{
  py.globals.set('request_json',JSON.stringify({page:m.page,data:m.data}));
  const html=await py.runPythonAsync("request = json.loads(request_json)\npage = request['page'] if request['page'] in app.PAGES else 'analyze'\napp.layout(page, app.render(page, request['data']))");
  postMessage({type:'page',id:m.id,html});
 }catch(e){postMessage({type:'error',message:String(e.message||e)})}
};
boot();
