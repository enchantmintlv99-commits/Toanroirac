"""Reproducible correctness checks (independent finite enumeration)."""
import itertools, random, unittest
import logic as L
import discrete as D
from checker import verify_certificate
import lean_export as Lean

def brute_sat(cs,n):
    return any(all(any(v[abs(l)-1]==(l>0) for l in c) for c in cs) for v in itertools.product((False,True),repeat=n))

def dp_cube_optima(n):
    """Independent exact oracle: DP over unions of all 3^n cubes, no QM code."""
    full=1<<(1<<n);costs=[10**9]*full;costs[0]=0;cubes=[]
    for pat in itertools.product((-1,0,1),repeat=n):
        m=0
        for i in range(1<<n):
            if all(a==-1 or a==((i>>(n-j-1))&1) for j,a in enumerate(pat)):m|=1<<i
        cubes.append((m,sum(a!=-1 for a in pat)))
    for old in range(full):
        if costs[old]==10**9:continue
        for c,w in cubes:
            new=old|c
            if new!=old and costs[new]>costs[old]+w:costs[new]=costs[old]+w
    return costs

def check_all_4():
    oracle=dp_cube_optima(4);vs=list('abcd')
    for mask,best in enumerate(oracle):
        q=L.minimize_minterms(vs,[i for i in range(16) if mask>>i&1])
        if q['cost']!=best:raise AssertionError((mask,q['cost'],best))
        actual=sum((1<<i) for i,v in enumerate(L.assignments(vs)) if L.value(q['n'],v))
        if actual!=mask:raise AssertionError(('incorrect function',mask,actual))
    return len(oracle)

def run_small():
    rng=random.Random(20261225);groups=[];passed=failed=0
    def group(name,check):
        nonlocal passed,failed
        try:n=check();passed+=n;groups.append({'name':name,'status':f'{n} đạt'})
        except Exception as exc:failed+=1;groups.append({'name':name,'status':str(exc)})
    def laws():
        for key,(_,a,b) in L.RULES.items():assert L.equivalent(a,b)[0],key
        for key in L.RULES:
            assert 'theorem law_'+key in Lean.export(L.rule_steps(key)),key
        actual=[''.join('T' if x else 'F' for x in row) for row in L.six_operation_table()]
        assert actual==['TTFTTFTT','TFFFTTFF','FTTFTTTF','FFTFFFTT'],actual
        # Exact rows of Tables 1.5 and 1.6, checked as ASTs against the original textbook.
        exact=[
          ('A→B','¬A∨B'),('A→B','¬B→¬A'),('A∨B','¬A→B'),('A∧B','¬(A→¬B)'),('¬(A→B)','A∧¬B'),
          ('(A→B)∧(A→C)','A→(B∧C)'),('(A→C)∧(B→C)','(A∨B)→C'),
          ('(A→B)∨(A→C)','A→(B∨C)'),('(A→C)∨(B→C)','(A∧B)→C'),
          ('A↔B','(A→B)∧(B→A)'),('A↔B','¬A↔¬B'),('A↔B','(A∧B)∨(¬A∧¬B)'),
          ('¬(A↔B)','A⊕B'),('A⊕B','(A∨B)∧¬(A∧B)')]
        assert len(L.RELATED_RULES)==14
        for key,(a,b) in zip(L.RELATED_RULES,exact):assert L.RULES[key][1:]==(L.parse(a),L.parse(b)),key
        return len(L.RULES)+4+len(exact)
    def parsing():
        assert L.parse('p -> q -> r')==L.parse('p -> (q -> r)')
        assert L.parse('p ∨ q ∧ r')==L.parse('p | (q & r)')
        assert L.parse('p ^^ q')==L.parse('p ⊕ q')
        try:L.parse('p & (q |)')
        except L.ParseError as exc:assert 'vị trí' in str(exc)
        else:raise AssertionError('Cú pháp sai được chấp nhận.')
        assert L.parse('¬p∧q→r∨s')==L.parse('((¬p)∧q)→(r∨s)')
        assert L.parse('p∨q⊕r')==L.parse('(p∨q)⊕r')
        assert L.parse('p↔q↔r')==L.parse('(p↔q)↔r')
        assert list(L.display_assignments(['p','q']))[0]=={'p':True,'q':True}
        return 8
    def transforms():
        count=0
        for _ in range(80):
            n=L.random_formula(2,rng)
            for mode in ('cnf','dnf','pcnf','pdnf'):
                steps=L.normalize(n,mode)
                assert all(L.equivalent(n,s['n'])[0] for s in steps),L.fmt(n)
                assert L.is_normal(steps[-1]['n'],'cnf' if mode.endswith('cnf') else 'dnf')
                count+=1
            q=L.minimum_dnf(n);assert L.equivalent(n,q['n'])[0];count+=1
        return count
    def dpll_test():
        count=0
        for _ in range(250):
            n=rng.randint(3,7);cs=L.random3(n,rng.randint(2,35),rng)
            r=L.dpll(cs,n);assert r['status']==('SAT' if brute_sat(cs,n) else 'UNSAT'),r
            if r['status']=='UNSAT':assert verify_certificate({'clauses':cs,'steps':r['proof']})[0]
            else:assert all(any(r['model'][abs(l)]==(l>0) for l in c) for c in cs)
            count+=1
        for n in range(1,5):
            names,cs=L.php(n);r=L.dpll(cs,len(names)-1);assert r['status']=='UNSAT' and verify_certificate({'clauses':cs,'steps':r['proof']})[0];count+=1
        return count
    def tseitin_test():
        count=0
        for _ in range(45):
            n=L.random_formula(2,rng);names,cs=L.tseitin(n)
            for a in L.assignments(sorted(L.variables(n))):
                fixed=cs+[[names.index(k) if v else -names.index(k)] for k,v in a.items()]
                r=L.dpll(fixed,len(names)-1)
                assert r['status']==('SAT' if L.value(n,a) else 'UNSAT'),L.fmt(n)
                if r['status']=='UNSAT':assert verify_certificate({'clauses':fixed,'steps':r['proof']})[0]
                count+=1
        return count
    def qm_test():
        oracle=dp_cube_optima(3)
        for mask,best in enumerate(oracle):
            q=L.minimize_minterms(list('abc'),[i for i in range(8) if mask>>i&1])
            assert q['cost']==best,mask
            assert sum(1<<i for i,v in enumerate(L.assignments(list('abc'))) if L.value(q['n'],v))==mask
        return len(oracle)
    def lean_test():
        for _ in range(30):
            n=L.random_formula(2,rng);steps=L.normalize(n,'dnf');s=Lean.export(steps)
            assert 'sorry' not in s and 'theorem logiclab_equiv' in s
        return 30 # generation only, not a Lean compiler test
    def predicate_test():
        d=['a','b'];pred={'R':[['a','b'],['b','a']]}
        assert L.predicate_eval(L.parse('∀x. ∃y. R(x,y)',True),d,pred)['r']
        t=L.predicate_eval(L.parse('∃x. ∀y. R(x,y)',True),d,pred)
        assert not t['r'] and all(not x['r'] for x in t['children'])
        assert not verify_certificate({'clauses':[[1],[-1]],'steps':[{'source':0,'c':[1]},{'i':0,'j':0,'p':1,'c':[]} ]})[0]
        for P,k in [([],False),(['a'],True),(['a','b'],False)]:
            assert L.predicate_eval(L.parse('∃!x P(x)',True),d,{'P':P})['r']==k
        n=L.parse('∀x ∃y R(x,y)',True)
        assert not L.predicate_eval(L.negate_predicate(n),d,pred)['r']
        assert L.parse(L.fmt(n),True)==n
        for _,ps,q,valid in L.INFERENCE_RULES:
            n=L.inference_formula(ps,q)
            assert all(L.value(n,v) for v in L.assignments(sorted(L.variables(n))))==valid
        return 3+3+2+len(L.INFERENCE_RULES)
    def finite_sets():
        U=set('abc')
        for a,b,c in itertools.product(D.powerset(U),repeat=3):
            S={'A':a,'B':b,'C':c}
            assert D.evaluate_set(D.parse_set('A ∩ (B ∪ C)'),U,S)==a&(b|c)
            assert D.evaluate_set(D.parse_set('¬(A ∪ B)'),U,S)==U-(a|b)
            assert D.evaluate_set(D.parse_set('A∖B'),U,S)==a-b
            assert D.evaluate_set(D.parse_set('A△B'),U,S)==a^b
            assert D.bitset(a,U)&D.bitset(b,U)==D.bitset(a&b,U)
        for x,y in itertools.product(range(16),repeat=2):
            got=dict(D.bits_calc(f'{x:04b}',f'{y:04b}'))
            assert int(got['A ⊕ B'],2)==x^y and int(got['¬A'],2)==15-x
        return 8**3+16**2
    def relations():
        A=list('abc');pairs=list(itertools.product(A,repeat=2))
        for mask in range(1<<len(pairs)):
            R={pair for i,pair in enumerate(pairs) if mask>>i&1}
            # Independent BFS reachability with paths of positive length.
            oracle=set()
            for a in A:
                todo=[b for x,b in R if x==a];reached=set()
                while todo:
                    b=todo.pop()
                    if b in reached:continue
                    reached.add(b);todo.extend(c for x,c in R if x==b)
                oracle|={(a,b) for b in reached}
            C,steps=D.warshall(A,R);assert C==oracle and len(steps)==len(A)+1
            w=D.relation_properties(A,R)
            assert (w['Bắc cầu'] is None)==(C==R)
            assert (w['Phản xạ'] is None)==all((a,a) in R for a in A)
            assert (w['Đối xứng'] is None)==all((b,a) in R for a,b in R)
            assert (w['Phản đối xứng'] is None)==all(a==b or (b,a) not in R for a,b in R)
            classes=D.equivalence_classes(A,R)
            if classes is not None:assert D.from_partition(A,__import__('json').dumps([sorted(c) for c in classes]))==R
            info=D.order_info(A,R,set(A[:2]))
            if info is not None:
                cover=info['cover'];reach,_=D.warshall(A,cover)
                assert reach|{(a,a) for a in A}==R
                assert all(not any((a,c) in R and (c,b) in R for c in A if c not in (a,b)) for a,b in cover)
        return 512
    def graph_tools():
        A=list('abc')
        pairs=list(itertools.product(A,repeat=2))
        for mask in range(1<<len(pairs)):
            R={pair for i,pair in enumerate(pairs) if mask>>i&1}
            classes,steps=D.union_find_partition(A,R)
            # Independent oracle: reflexive, symmetric and transitive closure.
            undirected=R|{(b,a) for a,b in R}
            E,_=D.warshall(A,undirected|{(a,a) for a in A})
            assert {(a,b) for c in classes for a in c for b in c}==E
            assert len(steps)==len(R)
            order,steps,left=D.topological_sort(A,R)
            exists=any(all(p.index(a)<p.index(b) for a,b in R) for p in itertools.permutations(A))
            assert (not left)==exists
            assert len(set(order))==len(order) and set(order)|set(left)==set(A)
            if exists:assert all(order.index(a)<order.index(b) for a,b in R)
        return 512
    for name,fn in [('Luật logic',laws),('Cú pháp',parsing),('Biến đổi và DNF',transforms),('DPLL và chứng chỉ',dpll_test),('Tseitin dưới phép gán cố định',tseitin_test),('DNF tối thiểu mọi hàm 3 biến',qm_test),('Sinh mã Lean (chưa biên dịch)',lean_test),('Vị từ, lượng từ và suy diễn',predicate_test),('Tập hợp và phép toán bit',finite_sets),('Quan hệ và Warshall',relations),('Union–Find và sắp xếp tôpô',graph_tools)]:group(name,fn)
    return {'passed':passed,'failed':failed,'groups':groups}

if __name__=='__main__':
    import sys,json
    result=run_small()
    print(json.dumps(result,ensure_ascii=False,indent=2))
    if result['failed']:sys.exit(1)
    if '--all4' in sys.argv:print(f'N4: Đạt toàn bộ {check_all_4():,} hàm 4 biến.')
