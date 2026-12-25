"""Finite-set and relation laboratory (textbook sections 1.5–1.6)."""
from itertools import product, combinations
import json,re
import logic as L

def finite_set(text, limit=50):
    text=text.strip()
    if text in ('∅','⌀','{}','[]',''):return set()
    if text.startswith('['):
        data=json.loads(text)
        if not isinstance(data,list) or any(not isinstance(x,(str,int)) or isinstance(x,bool) for x in data):
            raise ValueError('Nhập danh sách JSON gồm chuỗi hoặc số nguyên.')
    else:
        data=text.strip('{}').split(',')
    vals={str(x).strip() for x in data}
    if '' in vals or any(len(x)>60 for x in vals) or len(vals)>limit:
        raise ValueError(f'Tập gồm tối đa {limit} tên khác rỗng, mỗi tên tối đa 60 ký tự.')
    return vals

def powerset(A):
    if len(A)>10:raise L.LimitError('Hiển thị tập lũy thừa tối đa 10 phần tử.')
    a=sorted(A)
    return [frozenset(c) for k in range(len(a)+1) for c in combinations(a,k)]

def bitset(A, U):
    if not A<=U:raise ValueError('Tập phải là tập con của U.')
    return sum(1<<i for i,x in enumerate(sorted(U)) if x in A)

def bits_calc(a,b):
    a,b=a.strip(),b.strip()
    if a.startswith('0b'):a=a[2:]
    if b.startswith('0b'):b=b[2:]
    if not re.fullmatch('[01]{1,64}',a) or not re.fullmatch('[01]{1,64}',b):
        raise ValueError('Nhập 1–64 bit, chỉ gồm 0 và 1.')
    n=max(len(a),len(b));x,y=int(a,2),int(b,2);mask=(1<<n)-1
    return [(op,format(val,f'0{n}b')) for op,val in [('A',x),('B',y),('¬A',(~x)&mask),('¬B',(~y)&mask),('A ∧ B',x&y),('A ∨ B',x|y),('A ⊕ B',x^y)]]

SET_TOKEN=re.compile(r'\s+|[ABC U∅⌀∩∪△∆∖\\~!¬()ᶜ&|^]|[a-zA-Z_][a-zA-Z_0-9]*')
def parse_set(s):
    if len(s)>400:raise L.LimitError('Biểu thức tập hợp tối đa 400 ký tự.')
    ts=[];i=0
    while i<len(s):
        m=SET_TOKEN.match(s,i)
        if not m:raise L.ParseError(f'Ký hiệu tập hợp không hợp lệ tại vị trí {i+1}.')
        t=m.group()
        if not t.isspace():ts.append((t,i+1))
        i=m.end()
    ts.append(('',len(s)+1));i=0
    def peek():return ts[i][0]
    def take():
        nonlocal i
        t=ts[i][0];i+=1;return t
    def fail(msg):raise L.ParseError(f'{msg} tại vị trí {ts[i][1]}.')
    def atom():
        t=peek()
        if t in ('¬','~','!'):take();a=L.neg(atom())
        elif t=='(':
            take();a=union()
            if peek()!=')':fail('Cần dấu )')
            take()
        elif t in ('A','B','C','U','∅','⌀'):
            take();a=L.V(t) if t in ('A','B','C') else L.C(t=='U')
        else:fail('Cần A, B, C, U, ∅ hoặc (')
        while peek()=='ᶜ':take();a=L.neg(a)
        return a
    def inter():
        a=atom()
        while peek() in ('∩','&','\\','∖'):
            op=take();b=atom();a=L.and_(a,L.neg(b) if op in ('\\','∖') else b)
        return a
    def union():
        a=inter()
        while peek() in ('∪','|','△','∆','^'):
            op=take();a=L.N('or' if op in ('∪','|') else 'xor',a,inter())
        return a
    a=union()
    if peek():fail('Ký hiệu dư')
    return a

def set_fmt(n):
    op=n[0]
    if op=='const':return 'U' if n[1] else '∅'
    if op=='var':return n[1]
    if op=='not':return '('+set_fmt(n[1])+')ᶜ'
    return '('+set_fmt(n[1])+' '+{'and':'∩','or':'∪','xor':'△'}[op]+' '+set_fmt(n[2])+')'

def evaluate_set(n,U,sets):
    return {x for x in U if L.value(n,{k:x in a for k,a in sets.items()})}

def parse_relation(text,A):
    raw=json.loads(text or '[]')
    if not isinstance(raw,list) or len(raw)>len(A)**2+100:raise ValueError('Quan hệ phải là danh sách JSON các cặp.')
    R=set()
    for t in raw:
        if not isinstance(t,list) or len(t)!=2 or any(not isinstance(x,(str,int)) or isinstance(x,bool) for x in t):
            raise ValueError('Mỗi cặp có hai tên phần tử, ví dụ ["a","b"].')
        a,b=map(str,t)
        if a not in A or b not in A:raise ValueError(f'Cặp ({a}, {b}) nằm ngoài A×A.')
        R.add((a,b))
    return R

def relation_matrix(A,R):return [[int((a,b) in R) for b in A] for a in A]

def relation_properties(A,R):
    A=sorted(A)
    witnesses={
      'Phản xạ':next(((a,a) for a in A if (a,a) not in R),None),
      'Phản phản xạ':next(((a,a) for a in A if (a,a) in R),None),
      'Đối xứng':next(((a,b) for a,b in sorted(R) if (b,a) not in R),None),
      'Phản đối xứng':next(((a,b) for a,b in sorted(R) if a!=b and (b,a) in R),None),
      'Bắc cầu':next(((a,b,c) for a,b,c in product(A,repeat=3) if (a,b) in R and (b,c) in R and (a,c) not in R),None),
      'Mọi cặp so sánh được':next(((a,b) for a,b in product(A,repeat=2) if (a,b) not in R and (b,a) not in R),None)}
    return witnesses

def compose(R,S):
    """S ∘ R: first R, then S."""
    adj={}
    for b,c in S:adj.setdefault(b,set()).add(c)
    return {(a,c) for a,b in R for c in adj.get(b,())}

def relation_power(A,R,k):
    if not 1<=k<=30:raise ValueError('Số mũ k từ 1 đến 30.')
    out=set(R)
    for _ in range(k-1):out=compose(out,R)
    return out

def warshall(A,R):
    A=sorted(A);W=relation_matrix(A,R);snapshots=[[row[:] for row in W]]
    for k in range(len(A)):
        for i in range(len(A)):
            for j in range(len(A)):
                W[i][j]=int(W[i][j] or W[i][k] and W[k][j])
        snapshots.append([row[:] for row in W])
    return {(a,b) for i,a in enumerate(A) for j,b in enumerate(A) if W[i][j]},snapshots

def equivalence_classes(A,R):
    w=relation_properties(A,R)
    if any(w[k] is not None for k in ('Phản xạ','Đối xứng','Bắc cầu')):return None
    return sorted({frozenset(b for b in A if (a,b) in R) for a in A},key=lambda x:tuple(sorted(x)))

def from_partition(A,raw):
    parts=json.loads(raw)
    if not isinstance(parts,list) or any(not isinstance(p,list) or not p for p in parts):raise ValueError('Phân hoạch là danh sách các khối khác rỗng.')
    blocks=[{str(x) for x in p} for p in parts]
    if sum(map(len,blocks))!=len(A) or set().union(*blocks)!=set(A):raise ValueError('Các khối cần rời nhau và hợp bằng A.')
    return {(a,b) for p in blocks for a in p for b in p}

def order_info(A,R,B):
    A=set(A);B=set(B)
    w=relation_properties(A,R)
    if any(w[k] is not None for k in ('Phản xạ','Phản đối xứng','Bắc cầu')):return None
    if not B<=A:raise ValueError('B phải là tập con của A.')
    strict={(a,b) for a,b in R if a!=b}
    cover={(a,b) for a,b in strict if not any((a,c) in strict and (c,b) in strict for c in A)}
    maximal={a for a in A if not any((a,b) in strict for b in A)}
    minimal={a for a in A if not any((b,a) in strict for b in A)}
    top={a for a in A if all((b,a) in R for b in A)}
    bottom={a for a in A if all((a,b) in R for b in A)}
    def bounds(B):
        lo={a for a in A if all((a,b) in R for b in B)}
        hi={a for a in A if all((b,a) in R for b in B)}
        inf={a for a in lo if all((b,a) in R for b in lo)}
        sup={a for a in hi if all((a,b) in R for b in hi)}
        return lo,hi,inf,sup
    lo,hi,inf,sup=bounds(B)
    layers=[];left=set(A)
    while left:
        level=sorted(a for a in left if not any((b,a) in strict for b in left))
        layers.append(level);left-=set(level)
    lattice=bool(A) and all(bool(x[2]) and bool(x[3]) for x in (bounds({a,b}) for a,b in product(A,repeat=2)))
    return dict(cover=cover,layers=layers,maximal=maximal,minimal=minimal,top=top,bottom=bottom,lo=lo,hi=hi,inf=inf,sup=sup,lattice=lattice,total=w['Mọi cặp so sánh được'] is None)


def union_find_partition(A, edges):
    """Smallest equivalence relation containing edges; union by rank + path compression.

    Return the final classes and the partition after each union. The order of
    operations may vary, but the final partition is unique.
    """
    A = sorted(set(A))
    parent = {a: a for a in A}
    rank = dict.fromkeys(A, 0)
    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a
    def classes():
        groups = {}
        for a in A:
            groups.setdefault(find(a), []).append(a)
        return sorted(tuple(group) for group in groups.values())
    steps = []
    for a, b in sorted(set(edges)):
        if a not in parent or b not in parent:
            raise ValueError('Cặp hợp nhất phải nằm trong tập A.')
        x,y = find(a),find(b)
        merged = x != y
        if merged:
            if rank[x] < rank[y]:
                x,y = y,x
            parent[y] = x
            if rank[x] == rank[y]:
                rank[x] += 1
        steps.append((a,b,merged,classes()))
    return classes(),steps


def topological_sort(A, edges):
    """Kahn's algorithm, deterministic order, with an indegree trace.

    The input is a directed graph of dependencies, not a reflexive poset.
    A cycle makes a complete linear ordering impossible.
    """
    A = sorted(set(A))
    edges = set(edges)
    successors = {a: set() for a in A}
    degree = dict.fromkeys(A,0)
    for a,b in edges:
        if a not in successors or b not in successors:
            raise ValueError('Cung phải có hai đầu thuộc tập A.')
        successors[a].add(b)
        degree[b] += 1
    import heapq
    queue = [a for a in A if degree[a]==0]
    heapq.heapify(queue)
    order,steps=[],[]
    while queue:
        ready=sorted(queue)
        a=heapq.heappop(queue)
        order.append(a)
        for b in sorted(successors[a]):
            degree[b]-=1
            if degree[b]==0:
                heapq.heappush(queue,b)
        steps.append((ready,a,tuple(sorted(queue))))
    return order,steps,sorted(set(A)-set(order))
