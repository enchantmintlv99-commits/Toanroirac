"""Acceptance experiments. Results are measured, never inferred or fabricated."""
import argparse,csv,json,random,time,statistics,shutil
from pathlib import Path
import logic as L
import lean_export as Lean
from checker import verify_certificate

OUT=Path('results')
def save(name,rows):
    OUT.mkdir(exist_ok=True)
    (OUT/(name+'.json')).write_text(json.dumps(rows,ensure_ascii=False,indent=2),encoding='utf-8')
    if rows:
        keys=list(dict.fromkeys(k for r in rows for k in r))
        with (OUT/(name+'.csv')).open('w',encoding='utf-8-sig',newline='') as f:
            w=csv.DictWriter(f,fieldnames=keys);w.writeheader();w.writerows(rows)
    print(f'{len(rows)} dòng: {OUT/name}.csv')
def checked(cs,r):
    if r['status']=='UNSAT':
        ok,msg=verify_certificate({'clauses':cs,'steps':r['proof']})
        if not ok:return 'UNKNOWN'
    return r['status']
def n1(count):
    rng=random.Random(17);target=OUT/'lean';target.mkdir(parents=True,exist_ok=True);rows=[]
    lawrows=[];lawdir=OUT/'lean_laws';lawdir.mkdir(exist_ok=True)
    for key,(name,a,b) in L.RULES.items():
        if not L.equivalent(a,b)[0]:raise AssertionError(key)
        src=Lean.export(L.rule_steps(key));path=lawdir/('law_'+key+'.lean')
        path.write_text(src,encoding='utf-8');r=Lean.check(src)
        lawrows.append({'key':key,'law':name,'left':L.fmt(a),'right':L.fmt(b),'truth_table':'PASS','lean_status':r['status']})
    save('N1_laws',lawrows)
    for i in range(count):
        n=L.random_formula(2,rng);steps=L.normalize(n,'cnf' if i%2 else 'dnf')
        assert all(L.equivalent(n,s['n'])[0] for s in steps)
        src=Lean.export(steps);p=target/f'case_{i+1:03}.lean';p.write_text(src,encoding='utf-8')
        r=Lean.check(src);rows.append({'case':p.name,'formula':L.fmt(n),'steps':len(steps)-1,'lean_status':r['status'],'detail':r['detail']})
    save('N1_lean',rows)
    print('Luật được kiểm tra:',len(L.RULES),'| Lean PASS:',sum(r['lean_status']=='PASS' for r in rows))
def dimacs(path):
    import gzip
    opener=gzip.open if path.suffix=='.gz' else open
    cs=[];row=[];n=m=None
    with opener(path,'rt',encoding='ascii') as f:
        for line in f:
            line=line.strip()
            if not line or line.startswith('c'):continue
            if line.startswith('%'):break
            if line.startswith('p'):
                _,fmt,n,m=line.split();n=int(n);m=int(m)
                if fmt!='cnf':raise ValueError('Không phải CNF.')
                continue
            for x in map(int,line.split()):
                if x==0:cs.append(row);row=[]
                else:row.append(x)
    if n is None or row or len(cs)!=m or any(abs(l)>n for c in cs for l in c):raise ValueError('DIMACS không hợp lệ.')
    return n,cs
def n2(folder,seconds):
    try:from pysat.solvers import Minisat22
    except ImportError:raise SystemExit('Cài python-sat: python -m pip install python-sat')
    rows=[];files=sorted([p for p in Path(folder).rglob('*') if p.name.endswith(('.cnf','.cnf.gz'))])
    if not files:raise SystemExit('Không thấy tệp DIMACS .cnf/.cnf.gz.')
    for path in files:
        n,cs=dimacs(path);r=L.dpll(cs,n,time_limit=seconds,node_limit=1_000_000);status=checked(cs,r)
        t=time.perf_counter()
        with Minisat22(bootstrap_with=cs) as solver:
            msat=solver.solve();ms=1000*(time.perf_counter()-t);st=solver.accum_stats()
        mini='SAT' if msat else 'UNSAT'
        rows.append({'file':str(path),'group':path.parent.name,'vars':n,'clauses':len(cs),'logiclab':status,'minisat':mini,'match':status==mini,'logiclab_ms':r['ms'],'minisat_ms':ms,'ratio_time':r['ms']/max(ms,1e-9),'dpll_nodes':r['nodes'],'minisat_decisions':st.get('decisions'),'certificate_checked':status=='UNSAT'})
        if len(rows)%100==0:print('Đã chạy',len(rows),flush=True)
    save('N2_satlib',rows)
    groups={g:[r for r in rows if r['group']==g] for g in set(r['group'] for r in rows)}
    summary=[{'group':g,'cases':len(rs),'match':sum(r['match'] for r in rs),'unknown':sum(r['logiclab']=='UNKNOWN' for r in rs),'median_dpll_ms':statistics.median(r['logiclab_ms'] for r in rs),'median_minisat_ms':statistics.median(r['minisat_ms'] for r in rs)} for g,rs in groups.items()]
    save('N2_summary',summary);print('Lưu ý: nút DPLL và quyết định MiniSat là đại lượng khác nhau.')
def n3(samples,seconds):
    rng=random.Random(24);rows=[];ph=[]
    for n in (50,75,100):
        for ratio in (3,3.5,4,4.26,4.5,5,5.5,6):
            counts={'SAT':0,'UNSAT':0,'UNKNOWN':0};nodes=[];times=[]
            for _ in range(samples):
                cs=L.random3(n,round(n*ratio),rng);r=L.dpll(cs,n,time_limit=seconds,node_limit=1_000_000);counts[checked(cs,r)]+=1;nodes.append(r['nodes']);times.append(r['ms'])
            rows.append({'n':n,'ratio':ratio,**counts,'sat_fraction_all':counts['SAT']/samples,'median_nodes':statistics.median(nodes),'median_ms':statistics.median(times)})
            print(n,ratio,counts,flush=True)
    for n in range(1,11):
        names,cs=L.php(n);r=L.dpll(cs,len(names)-1,time_limit=seconds,node_limit=1_000_000)
        ph.append({'n':n,'status':checked(cs,r),'nodes':r['nodes'],'ms':r['ms']})
    save('N3_phase',rows);save('N3_php',ph)
    try:
        import matplotlib.pyplot as plt
        for n in (50,75,100):
            a=[r for r in rows if r['n']==n];plt.plot([r['ratio'] for r in a],[r['sat_fraction_all'] for r in a],marker='o',label=f'n={n}')
        plt.axvline(4.26,linestyle='--',color='gray');plt.xlabel('Clauses / variables');plt.ylabel('SAT fraction of all samples');plt.legend();plt.tight_layout();plt.savefig(OUT/'N3_phase.png');plt.close()
        plt.semilogy([r['n'] for r in ph],[r['nodes'] for r in ph],marker='o')
        for r in ph:
            if r['status']=='UNKNOWN':plt.annotate('UNKNOWN',(r['n'],r['nodes']))
        plt.xlabel('n');plt.ylabel('DPLL nodes (log scale)');plt.tight_layout();plt.savefig(OUT/'N3_php.png');plt.close()
    except ImportError:print('Cài matplotlib để xuất biểu đồ PNG; CSV đã lưu.')
def sympy_cost(expr):
    from sympy import true,false,Symbol,Not
    from sympy.logic.boolalg import And,Or
    if expr in (true,false):return 0
    if isinstance(expr,(Symbol,Not)):return 1
    if isinstance(expr,(And,Or)):return sum(sympy_cost(a) for a in expr.args)
    raise ValueError('Biểu thức SymPy không phải SOP.')
def n4(count):
    try:
        from sympy import symbols
        from sympy.logic.boolalg import SOPform
    except ImportError:raise SystemExit('Cài sympy: python -m pip install sympy')
    rng=random.Random(426);rows=[]
    for i in range(count):
        n=1+i%10;vs=[f'x{j}' for j in range(n)];s=symbols(' '.join(vs),seq=True)
        mins=[j for j in range(1<<n) if rng.random()<.35]
        start=time.perf_counter()
        try:q=L.minimize_minterms(vs,mins);status='COMPLETE';a=q['cost']
        except L.LimitError:status='UNKNOWN';a=None
        ourms=1000*(time.perf_counter()-start)
        start=time.perf_counter();sp=SOPform(s,mins);spms=1000*(time.perf_counter()-start);b=sympy_cost(sp)
        rows.append({'case':i+1,'n':n,'minterms':len(mins),'status':status,'logiclab_literals':a,'sympy_literals':b,'literal_pass':a is not None and a<=b,'logiclab_ms':ourms,'sympy_ms':spms,'within_2x':ourms<=2*spms})
        if (i+1)%10==0:print('N4',i+1,flush=True)
    save('N4_sympy',rows)
if __name__=='__main__':
    p=argparse.ArgumentParser();sp=p.add_subparsers(dest='cmd',required=True)
    a=sp.add_parser('n1');a.add_argument('--count',type=int,default=200)
    a=sp.add_parser('n2');a.add_argument('folder');a.add_argument('--seconds',type=float,default=5)
    a=sp.add_parser('n3');a.add_argument('--samples',type=int,default=5);a.add_argument('--seconds',type=float,default=2)
    a=sp.add_parser('n4');a.add_argument('--count',type=int,default=200)
    q=p.parse_args()
    if q.cmd=='n1':n1(q.count)
    elif q.cmd=='n2':n2(q.folder,q.seconds)
    elif q.cmd=='n3':n3(q.samples,q.seconds)
    else:n4(q.count)
