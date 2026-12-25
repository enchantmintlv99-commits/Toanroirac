"""Generate Lean 4 proofs; invoke local Lean if installed. No user-supplied code is executed."""
from pathlib import Path
import tempfile, subprocess, shutil
import logic as L

def expr(n,ids):
    op=n[0]
    if op=='var':return ids[n[1]]
    if op=='const':return 'true' if n[1] else 'false'
    if op=='not':return f'(!{expr(n[1],ids)})'
    a,b=expr(n[1],ids),expr(n[2],ids)
    if op=='imp':return f'(bimp {a} {b})'
    if op=='xor':return f'(bxor {a} {b})'
    return '('+a+' '+{'and':'&&','or':'||','iff':'=='}[op]+' '+b+')'
def export(steps):
    vs=sorted(set().union(*(L.variables(s['n']) for s in steps)))
    if len(vs)>10:raise L.LimitError('Lean giới hạn 10 biến.')
    ids={x:'p'+str(i) for i,x in enumerate(vs)}
    args=list(ids.values());bind=' ('+' '.join(args)+' : Bool)' if args else ''
    def cases(xs):return (' <;> '.join('cases '+x for x in xs)+' <;> decide') if xs else 'decide'
    text=['-- LogicLab Python: generated Boolean equivalence proof',
          '-- '+', '.join(f'{i} = {x}' for x,i in ids.items()),
          'def bimp (a b : Bool) : Bool := (!a) || b',
          'def bxor (a b : Bool) : Bool := !(a == b)','']
    used=sorted({s.get('key') for s in steps[1:] if s.get('key') in L.RULES})
    for key in used:
        law,a,b=L.RULES[key];xs=sorted(L.variables(a)|L.variables(b));env={x:x.lower() for x in xs};argsl=list(env.values())
        text.extend([f'-- {law}',f'theorem law_{key} ('+' '.join(argsl)+f' : Bool) : {expr(a,env)} = {expr(b,env)} := by' if argsl else f'theorem law_{key} : {expr(a,env)} = {expr(b,env)} := by','  '+cases(argsl),''])
    for i,s in enumerate(steps[1:],1):
        prev=steps[i-1]['n'];after=s['n'];text.extend([f'-- {s["law"]}',f'theorem step_{i}{bind} : {expr(prev,ids)} = {expr(after,ids)} := by'])
        k=s.get('key')
        if k in L.RULES:
            _,left,right=L.RULES[k];xs=sorted(L.variables(left)|L.variables(right));env=s['args']
            # The hole is a fresh sentinel, impossible to collide with parser variables.
            ctx=L.replace(prev,s['path'],L.V('$hole'))
            context=expr(ctx,{**ids,'$hole':'z'})
            call='law_'+k+''.join(' '+expr(env[x],ids) for x in xs)
            text.append(f'  exact congrArg (fun z : Bool => {context}) ({call})')
        else:
            text.append('  '+cases(args))
        text.append('')
    text.append(f'theorem logiclab_equiv{bind} : {expr(steps[0]["n"],ids)} = {expr(steps[-1]["n"],ids)} := by')
    if len(steps)==1:text.append('  rfl')
    else:
        text.append('  calc')
        for i,s in enumerate(steps[1:],1):
            text.append('    '+(expr(steps[0]['n'],ids) if i==1 else '_')+' = '+expr(s['n'],ids)+' := step_'+str(i)+(' '+' '.join(args) if args else ''))
    return '\n'.join(text)+'\n'
def check(source,timeout=15):
    exe=shutil.which('lean')
    if exe is None:return {'status':'NOT_INSTALLED','detail':'Chưa cài Lean 4. Tải tệp để kiểm tra bên ngoài.'}
    if len(source)>300000:return {'status':'LIMIT','detail':'Tệp vượt giới hạn kiểm tra.'}
    with tempfile.TemporaryDirectory() as d:
        p=Path(d)/'LogicLab.lean';p.write_text(source,encoding='utf-8')
        try:
            r=subprocess.run([exe,str(p)],capture_output=True,text=True,timeout=timeout)
            return {'status':'PASS' if r.returncode==0 else 'FAIL','detail':(r.stdout+r.stderr)[-6000:] or 'Lean trả về mã 0.'}
        except subprocess.TimeoutExpired:return {'status':'TIMEOUT','detail':'Lean vượt giới hạn thời gian.'}
