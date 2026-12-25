// Presentation only: all mathematics and exercise grading run in Python.
document.addEventListener('click',e=>{
 const b=e.target.closest('button');if(!b)return;
 if(b.id==='menu'){document.querySelector('#sidebar').classList.toggle('open');return}
 const target=document.getElementById(b.dataset.target);if(!target)return;
 if(b.dataset.symbol){target.setRangeText(b.dataset.symbol,target.selectionStart,target.selectionEnd,'end');target.focus()}
 if(b.dataset.example){target.value=b.dataset.example;target.focus()}
});
