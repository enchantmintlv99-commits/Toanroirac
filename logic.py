"""LogicLab – algorithms implemented in pure Python (no eval/exec on user input)."""
from __future__ import annotations
from itertools import product
from collections import defaultdict, Counter, deque
import re, time, random, itertools

OPS={'not':'¬','and':'∧','or':'∨','imp':'→','iff':'↔','xor':'⊕'}
def V(x): return ('var',x)
def C(x): return ('const',bool(x))
def N(op,*xs): return (op,*xs)
class LimitError(Exception): pass
class ParseError(ValueError): pass
TOKEN=re.compile(r'\s+|<->|<=>|↔|⇔|->|=>|→|⇒|&&|\|\||\^\^|∃!|[¬!~∧&^∨|⊕∀∃⊤⊥(),.:=]|[^\W\d]\w*|-?\d+',re.UNICODE)
ALIAS={'<->':'iff','<=>':'iff','↔':'iff','⇔':'iff','iff':'iff','->':'imp','=>':'imp','→':'imp','⇒':'imp','implies':'imp','¬':'not','!':'not','~':'not','not':'not','∧':'and','&':'and','&&':'and','^':'and','and':'and','∨':'or','|':'or','||':'or','or':'or','⊕':'xor','^^':'xor','xor':'xor','∀':'all','forall':'all','∃':'some','exists':'some','∃!':'unique','exists_unique':'unique','⊤':'const','⊥':'const','true':'const','false':'const','1':'const','0':'const'}
class Parser:
    def __init__(self,s,predicate=False):
        if len(s)>3000: raise LimitError('Tối đa 3000 ký tự.')
        self.ts=[]; self.i=0; self.predicate=predicate
        i=0
        while i<len(s):
            m=TOKEN.match(s,i)
            if not m: raise ParseError(f'Ký tự không hợp lệ tại vị trí {i+1}: {s[i]}')
            t=m.group()
            if not t.isspace():
                k=ALIAS.get(t.lower(), t if t in '(),.:=' else 'id')
                if not predicate and t in ['T','F']: k='const'
                self.ts.append((k,t,i+1))
            i=m.end()
        self.ts.append(('end','',len(s)+1))
        if len(self.ts)>700: raise LimitError('Công thức quá dài.')
    def peek(self): return self.ts[self.i][0]
    def fail(self,msg): raise ParseError(f'{msg} tại vị trí {self.ts[self.i][2]}')
    def take(self,k=None):
        if k is not None and self.peek()!=k: self.fail(f'Cần {k}')
        t=self.ts[self.i]; self.i+=1; return t
    def term(self):
        if self.peek()=='id' or (self.peek()=='const' and self.ts[self.i][1] in ('0','1')):return self.take()[1]
        self.fail('Cần biến hoặc phần tử miền')
    def atom(self):
        k=self.peek()
        if k=='not': self.take(); return N('not',self.atom())
        if self.predicate and k in ('all','some','unique'):
            self.take(); x=self.take('id')[1]
            if self.peek() in ('.',':',','):self.take()
            return N(k,x,self.iff())
        if k=='(': self.take(); a=self.iff(); self.take(')');return a
        if k=='const':
            _,t,_=self.take()
            if self.predicate and t in ('0','1') and self.peek()=='=':
                self.take();return N('eq',t,self.term())
            return C(t.lower() in ('true','1','⊤','t'))
        if k=='id':
            x=self.take()[1]
            if self.predicate and self.peek()=='(':
                self.take(); args=[]
                if self.peek()!=')':
                    args.append(self.term())
                    while self.peek()==',': self.take();args.append(self.term())
                self.take(')');return N('pred',x,tuple(args))
            if self.predicate and self.peek()=='=': self.take();return N('eq',x,self.term())
            if not self.predicate and x.lstrip('-').isdigit(): self.fail('Tên biến cần bắt đầu bằng chữ hoặc _')
            return V(x)
        self.fail('Cần biến, hằng hoặc dấu (')
    def binary(self,sub,ops):
        a=sub()
        while self.peek() in ops:
            op=self.take()[0]; a=N(op,a,sub())
        return a
    def and_(self):return self.binary(self.atom,('and',))
    def or_(self):return self.binary(self.and_,('or','xor'))
    def imp(self):
        a=self.or_()
        return N('imp',a,(self.take(),self.imp())[1]) if self.peek()=='imp' else a
    def iff(self):return self.binary(self.imp,('iff',))
    def parse(self):
        a=self.iff()
        if self.peek()!='end':self.fail('Ký hiệu dư')
        return a
def parse(s,predicate=False):
    try:return Parser(s,predicate).parse()
    except RecursionError:raise LimitError('Công thức lồng quá sâu.')
def fmt(n):
    op=n[0]
    if op=='var':return n[1]
    if op=='const':return '⊤' if n[1] else '⊥'
    if op=='not':return '¬'+fmt(n[1])
    if op in ('all','some','unique'):return '('+{'all':'∀','some':'∃','unique':'∃!'}[op]+n[1]+'. '+fmt(n[2])+')'
    if op=='pred':return n[1]+'('+', '.join(n[2])+')'
    if op=='eq':return n[1]+' = '+n[2]
    return f'({fmt(n[1])} {OPS[op]} {fmt(n[2])})'
def variables(n):
    if n[0]=='var':return {n[1]}
    if n[0]=='const':return set()
    return set().union(*(variables(t) for t in n[1:]))
def value(n,v):
    op=n[0]
    if op=='var':return bool(v[n[1]])
    if op=='const':return n[1]
    a=value(n[1],v)
    if op=='not':return not a
    b=value(n[2],v)
    return binary_value(op,a,b)
def binary_value(op,a,b):return {'and':a and b,'or':a or b,'imp':not a or b,'iff':a==b,'xor':a!=b}[op]
def assignments(vs,limit=12):
    if len(vs)>limit:raise LimitError(f'Giới hạn {limit} biến để lập bảng chân lý.')
    for bits in product((False,True),repeat=len(vs)):yield dict(zip(vs,bits))
def display_assignments(vs,limit=12):
    if len(vs)>limit:raise LimitError(f'Giới hạn {limit} biến để lập bảng chân lý.')
    for bits in product((True,False),repeat=len(vs)):yield dict(zip(vs,bits))
def display_table(n):
    vs=sorted(variables(n));return vs,[(v,value(n,v)) for v in display_assignments(vs)]
def subformulas(n):
    seen=set();out=[]
    def visit(t):
        if t in seen:return
        if t[0] not in ('var','const'):
            for c in t[1:]:visit(c)
        seen.add(t)
        if t[0]!='var':out.append(t)
    visit(n)
    return out
def table(n):
    vs=sorted(variables(n));return vs,[(v,value(n,v)) for v in assignments(vs)]
def equivalent(a,b):
    vs=sorted(variables(a)|variables(b))
    for v in assignments(vs):
        if value(a,v)!=value(b,v):return False,v
    return True,None
def fold(op,xs):
    xs=list(xs)
    if not xs:return C(op=='and')
    a=xs[0]
    for b in xs[1:]:a=N(op,a,b)
    return a
def flatten(n,op):
    return flatten(n[1],op)+flatten(n[2],op) if n[0]==op else [n]

# Local Boolean rewrite rules, encoded with metavariables as variables A, B, C.
A,B,D=V('A'),V('B'),V('C')
neg=lambda a:N('not',a)
and_=lambda a,b:N('and',a,b)
or_=lambda a,b:N('or',a,b)
RULES={
 'imp':('Khử kéo theo',N('imp',A,B),or_(neg(A),B)),
 'iff':('Khử tương đương',N('iff',A,B),and_(or_(neg(A),B),or_(neg(B),A))),
 'xor':('Khử XOR',N('xor',A,B),or_(and_(A,neg(B)),and_(neg(A),B))),
 'double_neg':('Phủ định kép',neg(neg(A)),A),
 'demorgan_and':('De Morgan (hội)',neg(and_(A,B)),or_(neg(A),neg(B))),
 'demorgan_or':('De Morgan (tuyển)',neg(or_(A,B)),and_(neg(A),neg(B))),
 'not_true':('Phủ định hằng đúng',neg(C(1)),C(0)),
 'not_false':('Phủ định hằng sai',neg(C(0)),C(1)),
 'and_dist_l':('Phân phối hội qua tuyển',and_(or_(A,B),D),or_(and_(A,D),and_(B,D))),
 'and_dist_r':('Phân phối hội qua tuyển',and_(A,or_(B,D)),or_(and_(A,B),and_(A,D))),
 'or_dist_l':('Phân phối tuyển qua hội',or_(and_(A,B),D),and_(or_(A,D),or_(B,D))),
 'or_dist_r':('Phân phối tuyển qua hội',or_(A,and_(B,D)),and_(or_(A,B),or_(A,D))),
}
for op,f,neutral,absorbing in [('and',and_,True,False),('or',or_,False,True)]:
    other=or_ if op=='and' else and_
    RULES.update({
     op+'_idem':('Lũy đẳng', f(A,A),A),
     op+'_comm':('Giao hoán', f(A,B),f(B,A)),
     op+'_assoc':('Kết hợp', f(f(A,B),D),f(A,f(B,D))),
     op+'_unit_l':('Đồng nhất',f(C(neutral),A),A), op+'_unit_r':('Đồng nhất',f(A,C(neutral)),A),
     op+'_zero_l':('Nuốt (trội)',f(C(absorbing),A),C(absorbing)),op+'_zero_r':('Nuốt (trội)',f(A,C(absorbing)),C(absorbing)),
     op+'_comp_l':('Phủ định (phần bù)',f(neg(A),A),C(absorbing)),op+'_comp_r':('Phủ định (phần bù)',f(A,neg(A)),C(absorbing)),
     op+'_abs_l':('Hấp thụ',f(A,other(A,B)),A),op+'_abs_r':('Hấp thụ',f(other(A,B),A),A),
     op+'_abs_l2':('Hấp thụ',f(A,other(B,A)),A),op+'_abs_r2':('Hấp thụ',f(other(B,A),A),A),
    })
# Full Table 1.5, textbook pp. 24–26. Reordered into actual conjunction/disjunction columns.
REFERENCE_GROUPS=[
    ('Đồng nhất','and_unit_r','or_unit_r'),
    ('Nuốt (trội)','and_zero_r','or_zero_r'),
    ('Lũy đẳng','and_idem','or_idem'),
    ('Phủ định kép','double_neg',('not_true','not_false')),
    ('Giao hoán','and_comm','or_comm'),
    ('Kết hợp','and_assoc','or_assoc'),
    ('Phân phối','and_dist_r','or_dist_r'),
    ('De Morgan','demorgan_and','demorgan_or'),
    ('Hấp thụ','and_abs_l','or_abs_l'),
    ('Phủ định','and_comp_r','or_comp_r'),
]
# Exact 14 numbered equivalences of Table 1.6, plus supplementary rules.
imp=lambda a,b:N('imp',a,b)
iff=lambda a,b:N('iff',a,b)
RULES.update({
    'contrapositive':('Phản đảo',imp(A,B),imp(neg(B),neg(A))),
    'or_as_imp':('Tuyển qua kéo theo',or_(A,B),imp(neg(A),B)),
    'and_as_imp':('Hội qua kéo theo',and_(A,B),neg(imp(A,neg(B)))),
    'neg_imp':('Phủ định kéo theo',neg(imp(A,B)),and_(A,neg(B))),
    'imp_same_left_and':('Hội các kéo theo cùng tiền đề',and_(imp(A,B),imp(A,D)),imp(A,and_(B,D))),
    'imp_same_right_and':('Hội các kéo theo cùng kết luận',and_(imp(A,D),imp(B,D)),imp(or_(A,B),D)),
    'imp_same_left_or':('Tuyển các kéo theo cùng tiền đề',or_(imp(A,B),imp(A,D)),imp(A,or_(B,D))),
    'imp_same_right_or':('Tuyển các kéo theo cùng kết luận',or_(imp(A,D),imp(B,D)),imp(and_(A,B),D)),
    'iff_as_imp':('Tương đương qua hai kéo theo',iff(A,B),and_(imp(A,B),imp(B,A))),
    'iff_neg_both':('Phủ định hai vế tương đương',iff(A,B),iff(neg(A),neg(B))),
    'iff_as_dnf':('Tương đương qua hội và tuyển',iff(A,B),or_(and_(A,B),and_(neg(A),neg(B)))),
    'neg_iff':('Phủ định tương đương',neg(iff(A,B)),iff(A,neg(B))),
    'xor_as_neg_iff':('XOR qua tương đương',N('xor',A,B),neg(iff(A,B))),
    'neg_iff_as_xor':('Phủ định tương đương (luật 13)',neg(iff(A,B)),N('xor',A,B)),
    'xor_as_cnf':('Khử XOR (luật 14)',N('xor',A,B),and_(or_(A,B),neg(and_(A,B)))),
    'converse_inverse':('Mệnh đề đảo và mệnh đề phản',imp(B,A),imp(neg(A),neg(B))),
})
RELATED_RULES=['imp','contrapositive','or_as_imp','and_as_imp','neg_imp',
    'imp_same_left_and','imp_same_right_and','imp_same_left_or','imp_same_right_or',
    'iff_as_imp','iff_neg_both','iff_as_dnf','neg_iff_as_xor','xor_as_cnf']

def rule_steps(key):
    name,a,b=RULES[key]
    return [{'n':a,'law':'Ban đầu'},{'n':b,'law':name,'key':key,'path':(),
        'args':{x:V(x) for x in variables(a)|variables(b)}}]

def six_operation_table():
    # Table 1.1 order: TT, TF, FT, FF.
    return [(a,b,not a,*(binary_value(op,a,b) for op in ('and','or','xor','imp','iff')))
        for a,b in product((True,False),repeat=2)]

def match(pattern,n,env):
    if pattern[0]=='var':
        x=pattern[1]
        if x in env:return env[x]==n
        env[x]=n;return True
    if pattern[0]!=n[0] or len(pattern)!=len(n):return False
    if pattern[0]=='const':return pattern==n
    return all(match(a,b,env) for a,b in zip(pattern[1:],n[1:]))
def subst(p,env):
    if p[0]=='var':return env[p[1]]
    if p[0]=='const':return p
    return (p[0],*(subst(x,env) for x in p[1:]))
def replace(n,path,new):
    if not path:return new
    a=list(n);a[path[0]]=replace(a[path[0]],path[1:],new);return tuple(a)
def find(n,rules,path=()):
    for k in rules:
        _,l,r=RULES[k];env={}
        if match(l,n,env):return path,k,env,subst(r,env)
    if n[0] not in ('var','const'):
        for i,c in enumerate(n[1:],1):
            res=find(c,rules,path+(i,))
            if res:return res
    return None
def size(n):return 1 if n[0] in ('var','const') else 1+sum(size(x) for x in n[1:])
def normalize(n,mode):
    if mode in ('pdnf','pcnf'):
        if len(variables(n))>8:raise LimitError('Dạng chính tắc giới hạn 8 biến.')
        vs,rows=display_table(n);d=mode=='pdnf';out=fold('or' if d else 'and',[fold('and' if d else 'or',[V(x) if v[x]==d else neg(V(x)) for x in vs]) for v,r in rows if r==d])
        return [{'n':n,'law':'Ban đầu'},{'n':out,'law':'Khai triển minterm/maxterm từ bảng chân lý','key':'table'}]
    if mode not in ('cnf','dnf'):raise ValueError('Dạng chuẩn không hợp lệ.')
    steps=[{'n':n,'law':'Ban đầu'}];simpl=[k for k in RULES if k.startswith(('and_','or_')) and k.split('_',1)[1] in ('idem','unit_l','unit_r','zero_l','zero_r','comp_l','comp_r','abs_l','abs_r','abs_l2','abs_r2')]
    phases=[['imp','iff_as_imp','xor_as_cnf'],['double_neg','demorgan_and','demorgan_or','not_true','not_false'],simpl,
      ['or_dist_l','or_dist_r'] if mode=='cnf' else ['and_dist_l','and_dist_r'],simpl]
    for phase in phases:
        while (res:=find(n,phase)) is not None:
            path,k,env,new=res;n=replace(n,path,new)
            if len(steps)>250 or size(n)>3500:raise LimitError('Vượt giới hạn biến đổi (250 bước / 3500 nút).')
            steps.append({'n':n,'law':RULES[k][0],'key':k,'path':path,'args':env})
    return steps
def is_normal(n,mode):
    literal=lambda t:t[0] in ('var','const') or (t[0]=='not' and t[1][0]=='var')
    outer,inner=('and','or') if mode=='cnf' else ('or','and')
    return all(all(literal(t) for t in flatten(c,inner)) for c in flatten(n,outer))

def prime_implicants(nbits,mins,limit=350000):
    cur={(i,0) for i in mins};primes=set();rounds=[];ops=0
    while cur:
        used=set();next_=set()
        for bits,mask in cur:
            for j in range(nbits):
                ops+=1
                if ops>limit:raise LimitError('Vượt giới hạn Quine–McCluskey.')
                b=1<<j
                if (bits|mask)&b:continue
                if (bits|b,mask) in cur:
                    used.update(((bits,mask),(bits|b,mask)));next_.add((bits,mask|b))
        primes|=cur-used;rounds.append((len(cur),len(next_)));cur=next_
    return sorted(primes),rounds
def minimize_minterms(vs,mins,limit=200000):
    n=len(vs)
    if n>10:raise LimitError('DNF tối thiểu giới hạn 10 biến.')
    mins=sorted(set(mins))
    if not mins:return {'n':C(0),'cost':0,'greedy_cost':0,'primes':[],'selected':[],'rounds':[],'nodes':0}
    primes,rounds=prime_implicants(n,mins);covers=[];costs=[]
    for b,m in primes:
        covers.append(frozenset(i for i in mins if i&~m==b));costs.append(n-m.bit_count())
    # Weighted set cover: essential primes, disconnected components and
    # bitset branch-and-bound. These reductions preserve the optimal literal count.
    idx={m:i for i,m in enumerate(mins)}
    masks=[sum(1<<idx[i] for i in c) for c in covers]
    full=(1<<len(mins))-1
    options=[tuple(k for k,c in enumerate(masks) if c&(1<<i)) for i in range(len(mins))]
    def bits(mask):
        while mask:
            l=mask&-mask;yield l.bit_length()-1;mask-=l
    def greedy_cover(rem):
        out=[]
        while rem:
            k=max(range(len(masks)),key=lambda k:(rem&masks[k]).bit_count()/max(costs[k],1))
            out.append(k);rem&=~masks[k]
        return out
    greedy=greedy_cover(full);nodes=0
    essentials=[]
    for i,ids in enumerate(options):
        if len(ids)==1 and ids[0] not in essentials:essentials.append(ids[0])
    rem=full
    for k in essentials:rem&=~masks[k]
    # Each component shares no prime implicant with any other component.
    comps=[]
    while rem:
        seed=rem&-rem;comp=seed;front=seed;seen=set()
        while front:
            new=0
            for i in bits(front):
                for k in options[i]:
                    if k not in seen:seen.add(k);new|=masks[k]&rem
            front=new&~comp;comp|=front
        comps.append(comp);rem&=~comp
    best=essentials[:]
    from functools import lru_cache
    for comp in comps:
        pool=sorted(set(k for i in bits(comp) for k in options[i]))
        # Column dominance: equal or greater coverage at no higher cost.
        pool=[k for k in pool if not any(j!=k and costs[j]<=costs[k] and
            (masks[k]&comp)&~masks[j]==0 and
            (costs[j]<costs[k] or (masks[j]&comp)!=(masks[k]&comp) or j<k)
            for j in pool)]
        local=[tuple(k for k in options[i] if k in pool) for i in range(len(mins))]
        def local_greedy(mask):
            out=[]
            while mask:
                k=max(pool,key=lambda k:(mask&masks[k]).bit_count()/max(costs[k],1));out.append(k);mask&=~masks[k]
            return out
        incumbent=local_greedy(comp);bestc=sum(costs[k] for k in incumbent);memo={}
        def lower_bound(mask):
            # select uncovered minterms with pairwise disjoint candidate-prime sets
            used=set();bound=0
            for i in sorted(bits(mask),key=lambda i:len(local[i])):
                opts=local[i]
                if not used.intersection(opts):used.update(opts);bound+=min(costs[k] for k in opts)
            return bound
        def search(mask,sel,cost):
            nonlocal nodes,incumbent,bestc
            nodes+=1
            if nodes>limit:raise LimitError('Tìm kiếm nhánh cận chưa hoàn tất; chưa khẳng định tối ưu.')
            if not mask:
                if cost<bestc:incumbent=sel;bestc=cost
                return
            if cost>=bestc or memo.get(mask,float('inf'))<=cost:return
            memo[mask]=cost
            if cost+lower_bound(mask)>=bestc:return
            i=min(bits(mask),key=lambda i:len(local[i]))
            choices=sorted(local[i],key=lambda k:costs[k]/max(1,(mask&masks[k]).bit_count()))
            for k in choices:search(mask&~masks[k],sel+[k],cost+costs[k])
        search(comp,[],0);best.extend(incumbent)
    best_cost=sum(costs[k] for k in best)
    def pattern(p):
        b,m=p;return ''.join('-' if m&(1<<j) else '1' if b&(1<<j) else '0' for j in range(n-1,-1,-1))
    def term(p):
        return fold('and',[V(x) if c=='1' else neg(V(x)) for x,c in zip(vs,pattern(p)) if c!='-'])
    return {'n':fold('or',[term(primes[k]) for k in best]),'cost':best_cost,'greedy_cost':sum(costs[k] for k in greedy),'primes':[pattern(p) for p in primes],'selected':[pattern(primes[k]) for k in best],'rounds':rounds,'nodes':nodes}
def minimum_dnf(n):
    vs,rows=table(n);return minimize_minterms(vs,[i for i,(v,r) in enumerate(rows) if r])
def direct_cnf(n):
    names=[None]+sorted(variables(n));ids={s:i for i,s in enumerate(names) if i};clauses=[]
    for c in flatten(n,'and'):
        row=[]
        for t in flatten(c,'or'):
            if t[0]=='var':row.append(ids[t[1]])
            elif t[0]=='not' and t[1][0]=='var':row.append(-ids[t[1][1]])
            elif t==C(0):continue
            elif t==C(1):break
            else:return None
        else:clauses.append(sorted(set(row)))
    return names,clauses
def tseitin(n):
    names=[None]+sorted(variables(n));ids={s:i for i,s in enumerate(names) if i};clauses=[]
    def go(n):
        op=n[0]
        if op=='var':return ids[n[1]]
        if op=='not':return -go(n[1])
        if op=='const':
            z=len(names);names.append(f'$t{z}');clauses.append([z if n[1] else -z]);return z
        a,b=go(n[1]),go(n[2]);z=len(names);names.append(f'$t{z}')
        for av,bv in product((False,True),repeat=2):
            c={-a if av else a,-b if bv else b,z if binary_value(op,av,bv) else -z}
            if not any(-l in c for l in c):clauses.append(sorted(c))
        return z
    clauses.append([go(n)]);return names,clauses

def dpll(clauses,nvars,time_limit=2.0,node_limit=100000):
    """DPLL with two watched literals; proof at each failed branch is falsified by its input assignment."""
    start=time.perf_counter();original=[tuple(sorted(set(c))) for c in clauses];p=[{'c':list(c),'source':i} for i,c in enumerate(original)];nodes=units=pures=0
    def check_budget():
        if nodes>node_limit or len(p)>node_limit*4 or time.perf_counter()-start>time_limit:raise LimitError('Vượt giới hạn thời gian/nút.')
    def resolve(i,j,l):
        a,b=set(p[i]['c']),set(p[j]['c'])
        if l not in a or -l not in b:raise RuntimeError('Pivot không hợp lệ.')
        p.append({'c':sorted((a-{l})|(b-{-l})),'i':i,'j':j,'p':l});return len(p)-1
    def search(base):
        nonlocal nodes,units,pures
        nodes+=1;check_budget();a=base.copy();trail=[];q=deque();watch=defaultdict(set);wp={};init=[]
        def val(l):
            v=a.get(abs(l));return 0 if v is None else (1 if v==(l>0) else -1)
        def assign(l,reason):
            a[abs(l)]=l>0;trail.append((l,reason));q.append(l)
        def unwind(k):
            for l,r in reversed(trail):
                if -l in p[k]['c']:
                    if r is None:raise RuntimeError('Xung đột chứa phủ định biến thuần nhất.')
                    k=resolve(k,r,-l)
            return None,k
        for i,c in enumerate(original):
            avail=[j for j,l in enumerate(c) if val(l)!=-1]
            if not avail:return None,i
            x=avail[0];y=avail[1] if len(avail)>1 else x;wp[i]=(x,y);watch[c[x]].add(i);watch[c[y]].add(i)
            if len(avail)==1 and val(c[x])==0:init.append((c[x],i))
        for l,k in init:
            if val(l)==-1:return unwind(k)
            if val(l)==0:assign(l,k);units+=1
        while True:
            check_budget()
            while q:
                l=-q.popleft()
                for k in list(watch[l]):
                    c=original[k];x,y=wp[k]
                    if c[x]!=l:x,y=y,x
                    if c[x]!=l or val(c[y])==1:continue
                    new=next((j for j,t in enumerate(c) if j!=x and j!=y and val(t)!=-1),None)
                    if new is not None:watch[l].discard(k);watch[c[new]].add(k);wp[k]=(new,y)
                    elif val(c[y])==-1:return unwind(k)
                    elif val(c[y])==0:assign(c[y],k);units+=1
            freq=Counter();sign=defaultdict(set);any_un=False
            for i,c in enumerate(original):
                if any(val(l)==1 for l in c):continue
                rem=[l for l in c if val(l)==0]
                if not rem:return unwind(i)
                any_un=True
                for l in rem:freq[abs(l)]+=1;sign[abs(l)].add(l>0)
            if not any_un:return a,None
            pure=[(v,next(iter(s))) for v,s in sign.items() if len(s)==1]
            if pure:
                for v,t in pure:assign(v if t else -v,None);pures+=1
                continue
            v=freq.most_common(1)[0][0]
            m,i=search({**a,v:True})
            if m is not None:return m,None
            if -v not in p[i]['c']:return unwind(i)
            m,j=search({**a,v:False})
            if m is not None:return m,None
            if v not in p[j]['c']:return unwind(j)
            return unwind(resolve(i,j,-v))
    def compact(k):
        used=set();todo=[k]
        while todo:
            t=todo.pop()
            if t in used:continue
            used.add(t)
            if 'source' not in p[t]:todo.extend((p[t]['i'],p[t]['j']))
        ids=sorted(used);mp={old:i for i,old in enumerate(ids)}
        return [dict(p[i]) if 'source' in p[i] else {**p[i],'i':mp[p[i]['i']],'j':mp[p[i]['j']]} for i in ids]
    try:
        model,k=search({})
        if model is not None:
            model={i:model.get(i,False) for i in range(1,nvars+1)}
            if not all(any(model[abs(l)]==(l>0) for l in c) for c in clauses):raise RuntimeError('Mô hình không hợp lệ.')
            ans={'status':'SAT','model':model}
        elif p[k]['c']:raise RuntimeError('Không thu được mệnh đề rỗng.')
        else:ans={'status':'UNSAT','proof':compact(k)}
    except (LimitError,RuntimeError,RecursionError) as e:ans={'status':'UNKNOWN','message':str(e)}
    return {**ans,'nodes':nodes,'units':units,'pures':pures,'ms':(time.perf_counter()-start)*1000}

def php(n):
    names=[None]+[f'p{i+1}_{j+1}' for i in range(n+1) for j in range(n)]
    id_=lambda i,j:i*n+j+1
    clauses=[[id_(i,j) for j in range(n)] for i in range(n+1)]
    clauses.extend([-id_(i,j),-id_(k,j)] for j in range(n) for i in range(n+1) for k in range(i+1,n+1))
    return names,clauses
def random3(n,m,rng=None):
    rng=rng or random;return [[v if rng.randrange(2) else -v for v in rng.sample(range(1,n+1),3)] for _ in range(m)]
def predicate_eval(n,domain,preds):
    if not domain or len(domain)>25 or len(set(domain))!=len(domain):raise ValueError('Miền gồm 1–25 phần tử không trùng.')
    count=0
    def term(t,env):
        if t in env:return env[t]
        if t in domain:return t
        raise ValueError('Biến/phần tử chưa khai báo: '+t)
    def f(n,env):
        nonlocal count
        count+=1
        if count>30000:raise LimitError('Quá giới hạn truy vết lượng từ.')
        op=n[0];label=fmt(n);children=[]
        if op in ('all','some','unique'):
            for d in domain:
                c=f(n[2],{**env,n[1]:d});c['label']=f'{n[1]} = {d} · '+c['label'];children.append(c)
            matches=sum(c['r'] for c in children)
            r=matches==len(children) if op=='all' else matches>0 if op=='some' else matches==1
            if op=='unique':label+=f' — {matches} nhân chứng'
        elif op=='pred':
            vals=tuple(term(t,env) for t in n[2]);p=preds.get(n[1])
            if not isinstance(p,list):raise ValueError('Chưa khai báo vị từ '+n[1])
            rows=[tuple(map(str,x)) if isinstance(x,list) else (str(x),) for x in p]
            if any(len(x)!=len(vals) or any(t not in domain for t in x) for x in rows):raise ValueError('Bộ giá trị vị từ không hợp lệ: '+n[1])
            r=vals in rows;label+=' ['+', '.join(vals)+']'
        elif op=='eq':r=term(n[1],env)==term(n[2],env)
        elif op=='const':r=n[1]
        elif op=='var':raise ValueError('Vị từ cần có dấu ngoặc và đối số: '+n[1])
        else:
            a=f(n[1],env);children=[a]
            if op=='not':r=not a['r']
            else:
                b=f(n[2],env);children.append(b);r=binary_value(op,a['r'],b['r'])
        return {'label':label,'r':r,'children':children,'quant':op if op in ('all','some','unique') else None}
    return f(n,{})
def negate_predicate(n):
    # Push negation through ordinary quantifiers. Unique existence remains a negated node.
    op=n[0]
    if op=='all':return N('some',n[1],negate_predicate(n[2]))
    if op=='some':return N('all',n[1],negate_predicate(n[2]))
    if op=='not':return n[1]
    if op=='and':return N('or',negate_predicate(n[1]),negate_predicate(n[2]))
    if op=='or':return N('and',negate_predicate(n[1]),negate_predicate(n[2]))
    if op=='imp':return N('and',n[1],negate_predicate(n[2]))
    if op=='const':return C(not n[1])
    return N('not',n)

# Table 1.8 and 1.9: inference rules and invalid patterns.
INFERENCE_RULES=[
 ('Modus ponens',['p','p→q'],'q',True),
 ('Modus tollens',['¬q','p→q'],'¬p',True),
 ('Tam đoạn luận giả định',['p→q','q→r'],'p→r',True),
 ('Tam đoạn luận tuyển',['p∨q','¬p'],'q',True),
 ('Cộng',['p'],'p∨q',True),
 ('Rút gọn',['p∧q'],'p',True),
 ('Hội',['p','q'],'p∧q',True),
 ('Phân giải',['p∨q','¬p∨r'],'q∨r',True),
 ('Chứng minh theo trường hợp',['p∨q','p→r','q→r'],'r',True),
 ('Ngụy biện khẳng định kết luận',['p→q','q'],'p',False),
 ('Ngụy biện phủ định giả thiết',['p→q','¬p'],'¬q',False),
]
def inference_formula(premises,conclusion):
    return N('imp',fold('and',map(parse,premises)),parse(conclusion))

def random_formula(depth,rng=None):
    rng=rng or random
    if depth<=0 or rng.random()<.2:return V(rng.choice(['p','q','r','s']))
    if rng.random()<.25:return neg(random_formula(depth-1,rng))
    return N(rng.choice(['and','or','imp','iff','xor']),random_formula(depth-1,rng),random_formula(depth-1,rng))
