"""LogicLab Python – a dependency-free WSGI web application."""
from __future__ import annotations
from html import escape
from pathlib import Path
from urllib.parse import parse_qs
import json, base64, random, os, time, statistics
import logic as L
import discrete as D
import lean_export as Lean
from checker import verify_certificate

ROOT=Path(__file__).resolve().parent
PAGES={
 'analyze':('⌘','Phân tích công thức','Nhập công thức, xem cây cú pháp và bảng chân lý.','F1 · F2'),
 'equiv':('≡','Tương đương logic','So sánh hai biểu thức và tìm phản ví dụ.','F3'),
 'laws':('§','Tra cứu luật logic','Bảng chân lý, các luật cơ bản và kiểm chứng từng luật.','1.1.2 · 1.2.2'),
 'normal':('⇄','Biến đổi chuẩn tắc','CNF, DNF, dạng chính tắc hoàn toàn và DNF tối thiểu.','F4'),
 'sat':('✓','SAT & phân giải','DPLL, Tseitin và chứng chỉ bác bỏ phân giải.','F5 · T2 · T3'),
 'infer':('⊢','Kiểm tra suy luận','Kiểm tra tiền đề có suy ra kết luận hay không.','F5'),
 'predicate':('∀','Logic vị từ','Đánh giá lượng từ lồng nhau trên miền hữu hạn.','F6'),
 'bits':('▤','Phép toán bit','Thực hành NOT, AND, OR và XOR trên chuỗi bit.','1.1.4'),
 'sets':('∪','Tập hợp','Các phép toán, lũy thừa, tích Descartes và đẳng thức.','1.5'),
 'relations':('≼','Quan hệ & Hasse','Ma trận, bao đóng, phân hoạch và thứ tự bộ phận.','1.6'),
 'algorithms':('⇢','Union–Find & tôpô','Hợp nhất các lớp tương đương và sắp thứ tự phụ thuộc bằng Kahn.','1.6.6–1.6.7'),
 'lean':('λ','Xuất Lean 4','Tạo chứng minh tương đương dùng bổ đề và congrArg.','F7'),
 'practice':('✎','Luyện tập','Bài tập ngẫu nhiên và chấm tự động.','F8'),
 'experiment':('▥','Thực nghiệm','Kiểm thử thuật toán và khảo sát chuyển pha 3-SAT, PHP.','N1–N4'),
 'check':('◇','Kiểm chứng độc lập','Kiểm chứng JSON không sử dụng bộ giải DPLL.','N2'),
 'docs':('?','Thuật toán & hướng dẫn','Cơ sở toán học và tình trạng đối chiếu nghiệm thu.','T1–T6 · N1–N5')}
def e(x):return escape(str(x),quote=True)
def f(n):return e(L.fmt(n))
def card(title,body,desc=''):return '<section class="card"><h2>'+title+'</h2>'+('<p class="desc">'+desc+'</p>' if desc else '')+body+'</section>'
def banner(title,msg='',kind=''):return f'<div class="banner {kind}"><strong>{e(title)}</strong><p>{msg}</p></div>'
def stat(v,l):return '<div class="stat"><small>'+e(l)+'</small><strong>'+e(v)+'</strong></div>'
def stats(*xs):return '<div class="stats">'+''.join(xs)+'</div>'
def field(name,label,value='',plain=False,rows=2):
    return f'<div class="field"><label class="label" for="{name}">{e(label)}</label><textarea class="entry {"plain" if plain else ""}" name="{name}" id="{name}" rows="{rows}" spellcheck="false">{e(value)}</textarea></div>'
def select(name,label,options,selected):
    return f'<div class="field"><label class="label" for="{name}">{e(label)}</label><select id="{name}" name="{name}">'+''.join(f'<option value="{e(k)}"' + (' selected' if str(k)==str(selected) else '')+'>'+e(t)+'</option>' for k,t in options)+'</select></div>'
def btn(label,act='run',secondary=False):return f'<button class="btn {"secondary" if secondary else ""}" name="action" value="{e(act)}">{e(label)}</button>'
def sym(pred=False,target='formula'):
    chars=['¬','∧','∨','→','↔','⊕','(',')','⊤','⊥']+(['∀','∃','∃!','.',',','='] if pred else [])
    return '<div class="symbols">'+''.join(f'<button type="button" class="symbol" data-symbol="{e(s)}" data-target="{target}" aria-label="Chèn {e(s)}">{s}</button>' for s in chars)+'</div>'
def examples(xs,target='formula'):
    return '<div class="examples"><p class="hint">Ví dụ có thể thử</p>'+''.join(f'<button type="button" class="example" data-example="{e(x)}" data-target="{target}">{e(x)}</button>' for x in xs)+'</div>'
def table(heads,rows,left=(),truth=False):
    h='<div class="scroll"><table><thead><tr>'+''.join('<th>'+str(x)+'</th>' for x in heads)+'</tr></thead><tbody>'
    for row in rows:
        h+='<tr>'
        for i,x in enumerate(row):
            if isinstance(x,bool):h+=f'<td class="{"true" if x else "false"}">{('T' if x else 'F') if truth else int(x)}</td>'
            else:h+='<td'+(' class="left"' if i in left else '')+'>'+str(x)+'</td>'
        h+='</tr>'
    return h+'</tbody></table></div>'
def download(name,source,mime='text/plain'):
    # A download uses only data the application just generated.
    b=base64.b64encode(source.encode()).decode()
    return f'<a class="btn secondary linkbtn" download="{e(name)}" href="data:{mime};base64,{b}">Tải {e(name)}</a>'
def assign(v):return ' · '.join(f'{e(k)} = {int(x)}' for k,x in v.items()) or 'Phép gán rỗng'
def tree(n):
    leaves=0;nodes=[];edges=[]
    def walk(n,d):
        nonlocal leaves
        i=len(nodes);nodes.append([n,d,0]);cs=[] if n[0] in ('var','const') else list(n[1:])
        if cs:
            kids=[walk(c,d+1) for c in cs];nodes[i][2]=sum(nodes[k][2] for k in kids)/len(kids);edges.extend((i,k) for k in kids)
        else:nodes[i][2]=leaves*104+52;leaves+=1
        return i
    walk(n,0)
    if len(nodes)>120:return '<p class="hint">Cây quá lớn để vẽ trong giao diện.</p>'
    w=max(260,leaves*104);height=max(x[1] for x in nodes)*76+65
    s=f'<div class="treebox"><svg role="img" aria-label="Cây cú pháp" width="{w}" viewBox="0 0 {w} {height}">'
    for a,b in edges:s+=f'<line x1="{nodes[a][2]}" y1="{nodes[a][1]*76+30}" x2="{nodes[b][2]}" y2="{nodes[b][1]*76+30}"/>'
    for t,d,x in nodes:
        leaf=t[0] in ('var','const');label=L.fmt(t) if leaf else L.OPS[t[0]]
        s+=f'<rect class="{"leaf" if leaf else "gate"}" x="{x-36}" y="{d*76+12}" width="72" height="36" rx="8"/><text x="{x}" y="{d*76+36}" text-anchor="middle">{e(label[:11])}</text>'
    return s+'</svg></div>'
def rules_panel():
    return card('Thứ tự ưu tiên','<ul class="rules">'+''.join(f'<li><strong>{op}</strong><span>{name}<br><span class="hint">{e(ascii)}</span></span></li>' for op,name,ascii in [('¬','Phủ định','! ~ not'),('∧','Hội','& && ^ and'),('∨ / ⊕','Tuyển / XOR','| || ^^ xor'),('→','Kéo theo','-> =>'),('↔','Tương đương','<-> <=>')])+'</ul><p class="hint">Từ cao xuống thấp; kéo theo kết hợp phải. Hằng: ⊤, ⊥, T, F, true, false, 1, 0. Đã đối chiếu đúng Bảng 1.3, mục 1.1.3 của giáo trình (tr. 22). ¬ và → kết hợp phải; ∧, ∨, ⊕, ↔ kết hợp trái.</p>')
def rule_formula(k):
    if k is None:return '—'
    if isinstance(k,tuple):return ' · '.join(rule_formula(x) for x in k)
    _,a,b=L.RULES[k]
    return '<span class="formula wrap">'+f(a)+' ≡ '+f(b)+'</span>'

def laws_reference():
    op_rows=[['T' if x else 'F' for x in row] for row in L.six_operation_table()]
    groups=[(e(name),rule_formula(a),rule_formula(b)) for name,a,b in L.REFERENCE_GROUPS]
    candidates=[(i+1,e(L.RULES[k][0]),rule_formula(k)) for i,k in enumerate(L.RELATED_RULES)]
    return card('Bảng chân lý sáu phép toán — mục 1.1.2',table(['p','q','¬p','p ∧ q','p ∨ q','p ⊕ q','p → q','p ↔ q'],op_rows)+'<p class="hint">T: đúng, F: sai. Kéo theo chỉ sai khi tiền đề đúng và kết luận sai; XOR đúng nếu hai vế khác nhau.</p>')+card('Mười nhóm luật cơ bản — mục 1.2.2',table(['Tên luật','Dạng hội','Dạng tuyển'],groups,(0,1,2))+'<p class="hint">Đầy đủ các công thức ở Bảng 1.5. A, B, C là các công thức bất kỳ; các luật được sắp xếp theo phép hội/tuyển thực tế (một vài ô trong sách đặt ngược cột).</p>')+card('Luật liên quan đến kéo theo và tương đương',table(['#','Luật','Tương đương'],candidates,(1,2))+'<p class="hint">Đủ 14 luật, đúng thứ tự Bảng 1.6. Mệnh đề phản đảo tương đương mệnh đề gốc; mệnh đề đảo và mệnh đề phản không nhất thiết tương đương mệnh đề gốc.</p>')

def law_result(key,check_lean=False):
    if key not in L.RULES:raise ValueError('Luật không hợp lệ.')
    name,a,b=L.RULES[key];vs=sorted(L.variables(a)|L.variables(b));ok,_=L.equivalent(a,b)
    source=Lean.export(L.rule_steps(key))
    status=Lean.check(source) if check_lean else {'status':'NOT_RUN','detail':'Chưa chạy trình biên dịch Lean.'}
    return card('Kiểm chứng: '+e(name),banner('Luật đúng trên mọi phép gán' if ok else 'Luật không đúng',rule_formula(key),'' if ok else 'bad')+table([*map(e,vs),'Vế trái','Vế phải'],[[*v.values(),L.value(a,v),L.value(b,v)] for v in L.display_assignments(vs)],truth=True)+banner(status['status'],e(status['detail']),'' if status['status']=='PASS' else 'warn')+download('law_'+key+'.lean',source)+' <a href="https://live.lean-lang.org/" target="_blank" rel="noopener">Mở Lean trực tuyến</a>')

def infer_reference():
    rows=[]
    for name,ps,q,valid in L.INFERENCE_RULES:
        rows.append((e(name),e(', '.join(ps)+' ∴ '+q), 'Hợp lệ' if valid else 'Ngụy biện'))
    return card('Bảng 1.8–1.9 · Quy tắc suy diễn',table(['Quy tắc','Dạng ký hiệu','Kết luận'],rows,(0,1))+'<p class="hint">Chọn quy tắc ở trên để chạy kiểm chứng. Hợp lệ không đồng nghĩa các tiền đề đúng trong thực tế.</p>')

def set_text(S):
    return '∅' if not S else '{'+', '.join(sorted(map(str,S)))+'}'
def pair_text(R):
    return '∅' if not R else '{'+', '.join('('+a+', '+b+')' for a,b in sorted(R))+'}'
def set_laws_reference():
    def fmtkey(k):
        if not k:return '—'
        _,a,b=L.RULES[k]
        return e(D.set_fmt(a)+' = '+D.set_fmt(b))
    rows=[]
    for name,k1,k2 in L.REFERENCE_GROUPS:
        if name=='Phủ định kép':rows.append(('Bù kép',fmtkey(k1),'—'))
        else:rows.append((e(name),fmtkey(k1),fmtkey(k2)))
    return card('Bảng 1.12 · Đại số tập hợp',table(['Luật','Dạng hội','Dạng tuyển'],rows,(0,1,2))+'<p class="hint">Chứng minh đẳng thức tổng quát bằng bảng thuộc: ∩ tương ứng ∧, ∪ tương ứng ∨, phần bù tương ứng ¬, U tương ứng ⊤ và ∅ tương ứng ⊥.</p>')
def set_result(get,action):
    U=D.finite_set(get('universe'),50);A=D.finite_set(get('seta'));B=D.finite_set(get('setb'));C=D.finite_set(get('setc'))
    if not (A|B|C)<=U:raise ValueError('A, B và C phải là tập con của U.')
    sets={'A':A,'B':B,'C':C}
    if action=='identity':
        a=D.parse_set(get('left'));b=D.parse_set(get('right'));vs=sorted(L.variables(a)|L.variables(b));ok,ce=L.equivalent(a,b)
        x,y=D.evaluate_set(a,U,sets),D.evaluate_set(b,U,sets)
        return card('Kiểm chứng đẳng thức',banner('Đúng với mọi tập hợp' if ok else 'Không phải đẳng thức tổng quát','Bảng thuộc giống nhau.' if ok else 'Phản ví dụ mức thuộc: '+assign(ce),'' if ok else 'bad')+'<p><b>Vế trái trên U:</b> '+e(set_text(x))+' · <b>Vế phải:</b> '+e(set_text(y))+'</p><p class="hint">'+('Bằng nhau trên U đã nhập.' if x==y else 'Khác nhau trên U đã nhập, phần tử phản ví dụ: '+e(set_text(x^y)))+'</p>'+table([*map(e,vs),'Vế trái','Vế phải'],[[*map(int,v.values()),int(L.value(a,v)),int(L.value(b,v))] for v in L.display_assignments(vs)]))
    if action=='power':
        ps=D.powerset(A)
        return card('Tập lũy thừa P(A)',stats(stat(len(A),'|A|'),stat(len(ps),'|P(A)| = 2^|A|'))+table(['#','Tập con'],[(i+1,e(set_text(x))) for i,x in enumerate(ps)],(1,)))
    if action=='product':
        R={(a,b) for a in A for b in B}
        return card('Tích Descartes A × B',stats(stat(len(A),'|A|'),stat(len(B),'|B|'),stat(len(R),'|A × B|'))+'<p class="formula wrap">'+e(pair_text(R))+'</p>')
    ops=[('A ∪ B',A|B),('A ∩ B',A&B),('A ∖ B',A-B),('B ∖ A',B-A),('Aᶜ',U-A),('Bᶜ',U-B),('A △ B',A^B),('A ∪ B ∪ C',A|B|C),('A ∩ B ∩ C',A&B&C)]
    relation=[('A ⊆ B',A<=B,A-B),('B ⊆ A',B<=A,B-A),('A = B',A==B,A^B),('A ⊊ B',A<B,A-B)]
    return card('Các phép toán',table(['Phép toán','Kết quả','Lực lượng'],[(e(n),e(set_text(x)),len(x)) for n,x in ops],(0,1)))+card('Bao hàm và bằng nhau',table(['Khẳng định','Đúng?','Phần tử chênh lệch'],[(e(n),ok,e(set_text(w)) if not ok else '—') for n,ok,w in relation],(0,2)))+card('Vector bit trên U',table(['Tập',*map(e,sorted(U)),'Số nguyên bitset'],[(e(n),*[int(x in a) for x in sorted(U)],D.bitset(a,U)) for n,a in sets.items()])+'<p class="hint">Bit thứ i của số nguyên ứng với phần tử thứ i theo thứ tự U; đây là cách lưu tập hợp ở mục 1.5.6.</p>')

def matrix_card(title,A,R=None,M=None):
    if M is None:M=D.relation_matrix(A,R)
    return card(title,table(['',*map(e,A)],[[e(a),*row] for a,row in zip(A,M)]))
def hasse_svg(info):
    layers=info['layers']
    if not layers:return '<p class="hint">Tập rỗng.</p>'
    width=max(320,max(map(len,layers))*112+48);height=max(180,len(layers)*92+70);pts={}
    for i,layer in enumerate(layers):
        for j,a in enumerate(layer):pts[a]=(width*(j+1)/(len(layer)+1),height-48-i*92)
    s=f'<div class="treebox"><svg width="{width}" viewBox="0 0 {width} {height}" role="img" aria-label="Sơ đồ Hasse">'
    for a,b in info['cover']:
        x1,y1=pts[a];x2,y2=pts[b];s+=f'<line x1="{x1}" y1="{y1}" x2="{x2}" y2="{y2}"/>'
    for a,(x,y) in pts.items():s+=f'<rect class="leaf" x="{x-38}" y="{y-17}" width="76" height="34" rx="9"/><text x="{x}" y="{y+5}" text-anchor="middle">{e(a[:10])}</text>'
    return s+'</svg></div>'
def digraph(A,R):
    import math
    if len(A)>12:return '<p class="hint">Đồ thị giới hạn 12 đỉnh; ma trận vẫn được hiển thị.</p>'
    if not A:return '<p class="hint">Tập rỗng.</p>'
    if len(R)>65:return '<p class="hint">Quan hệ dày; dùng ma trận để đọc chính xác.</p>'
    w=440;h=400;coords={a:(w/2+145*math.cos(2*math.pi*i/len(A)-math.pi/2),h/2+145*math.sin(2*math.pi*i/len(A)-math.pi/2)) for i,a in enumerate(A)}
    s=f'<div class="treebox"><svg width="{w}" viewBox="0 0 {w} {h}" role="img" aria-label="Đồ thị có hướng"><defs><marker id="relarr" markerWidth="7" markerHeight="7" refX="6" refY="3.5" orient="auto" markerUnits="strokeWidth"><path d="M0 0 L7 3.5 L0 7 Z" fill="#517b83"/></marker></defs>'
    for a,b in sorted(R):
        x,y=coords[a];u,v=coords[b]
        if a==b:s+=f'<path d="M {x-15} {y-12} C {x-56} {y-64}, {x+56} {y-64}, {x+15} {y-12}" class="rel-edge" marker-end="url(#relarr)"/>'
        else:
            dx,dy=u-x,v-y;d=math.hypot(dx,dy);nx,ny=dx/d,dy/d
            qx,qy=(x+u)/2-ny*22,(y+v)/2+nx*22
            s+=f'<path d="M {x+nx*22} {y+ny*22} Q {qx} {qy} {u-nx*25} {v-ny*25}" class="rel-edge" marker-end="url(#relarr)"/>'
    for a,(x,y) in coords.items():s+=f'<circle class="rel-node" cx="{x}" cy="{y}" r="22"/><text x="{x}" y="{y+5}" text-anchor="middle">{e(a[:6])}</text>'
    return s+'</svg></div>'
def relation_result(get,action):
    A=sorted(D.finite_set(get('relset'),20))
    R=D.from_partition(A,get('parts')) if action=='partition' else D.parse_relation(get('relr'),A)
    if action=='compose':
        S=D.parse_relation(get('rels'),A);C=D.compose(R,S);k=int(get('power','2'));P=D.relation_power(A,R,k)
        return card('Hợp thành và lũy thừa','<p><b>S ∘ R:</b> '+e(pair_text(C))+'</p><p><b>R^'+str(k)+':</b> '+e(pair_text(P))+'</p><p class="hint">S ∘ R: đi qua R trước, S sau. Nhân ma trận Boole Mᴿ ⊙ Mˢ.</p>')+matrix_card('Ma trận S ∘ R',A,C)+matrix_card('Ma trận R^'+str(k),A,P)
    if action=='closure':
        C,steps=D.warshall(A,R);ref=R|{(a,a) for a in A};sym=R|{(b,a) for a,b in R}
        return card('Ba loại bao đóng',table(['Bao đóng','Cặp được thêm'],[('Phản xạ',e(pair_text(ref-R))),('Đối xứng',e(pair_text(sym-R))),('Bắc cầu R*',e(pair_text(C-R)))],(0,1)))+matrix_card('Ma trận bao đóng bắc cầu R*',A,C)+card('Warshall — từng bước',''.join(f'<details class="article" {"open" if i==len(A) else ""}><summary><b>W({i})</b> · '+e('Ban đầu' if i==0 else 'Đỉnh trung gian '+A[i-1])+'</summary>'+table(['',*map(e,A)],[[e(a),*row] for a,row in zip(A,m)])+'</details>' for i,m in enumerate(steps))+'<p class="hint">Wᵢⱼ ← Wᵢⱼ ∨ (Wᵢₖ ∧ Wₖⱼ). R* ở đây có đường đi độ dài ≥ 1, không tự thêm đường chéo.</p>')
    w=D.relation_properties(A,R);classes=D.equivalence_classes(A,R)
    info=D.order_info(A,R,D.finite_set(get('relsubset'),20) if action=='order' else set())
    rows=[(e(n),v is None,e(', '.join(v)) if v is not None else '—') for n,v in w.items()]
    result=card('Tính chất quan hệ',stats(stat(len(A),'Phần tử'),stat(len(R),'Cặp'),stat('2^'+str(len(A)**2),'Số quan hệ có thể có'))+table(['Tính chất','Đúng?','Phản ví dụ'],rows,(0,2)))+matrix_card('Ma trận quan hệ',A,R)+card('Đồ thị có hướng',digraph(A,R))
    result+=card('Quan hệ tương đương',banner('Là quan hệ tương đương',e(' · '.join(set_text(c) for c in classes))) if classes is not None else banner('Không phải quan hệ tương đương','Cần phản xạ, đối xứng và bắc cầu.','neutral'))
    if info:
        result+=card('Thứ tự bộ phận — Hasse',banner('Thứ tự toàn phần' if info['total'] else 'Thứ tự bộ phận','Là dàn' if info['lattice'] else 'Không là dàn')+hasse_svg(info)+'<p><b>Cạnh phủ:</b> '+e(pair_text(info['cover']))+'</p>'+table(['Tính chất','Tập phần tử'],[(n,e(set_text(info[k]))) for k,n in [('minimal','Tối tiểu'),('maximal','Tối đại'),('bottom','Nhỏ nhất'),('top','Lớn nhất')]],(0,1))+(table(['Với B đã nhập','Tập phần tử'],[(n,e(set_text(info[k]))) for k,n in [('lo','Cận dưới'),('hi','Cận trên'),('inf','Inf B'),('sup','Sup B')]],(0,1)) if action=='order' else ''))
    else:result+=card('Thứ tự bộ phận',banner('Không phải thứ tự bộ phận','Cần phản xạ, phản đối xứng và bắc cầu.','neutral'))
    return result

def graph_algorithm_result(get,action):
    A=sorted(D.finite_set(get('nodes'),20))
    if not A:raise ValueError('Cần ít nhất một phần tử.')
    R=D.parse_relation(get('edges'),A)
    if action=='union':
        classes,steps=D.union_find_partition(A,R)
        E={(a,b) for c in classes for a in c for b in c}
        return card('Phân hoạch nhỏ nhất',stats(stat(len(A),'Phần tử'),stat(len(classes),'Số lớp'))+banner('Các lớp tương đương',e(' · '.join(set_text(c) for c in classes)))+table(['Hợp nhất','Thao tác','Phân hoạch'],[(e(a+' ~ '+b),'Hợp hai lớp' if changed else 'Đã cùng lớp',e(' · '.join(set_text(c) for c in groups))) for a,b,changed,groups in steps],(0,2))+matrix_card('Ma trận quan hệ tương đương sinh ra',A,E))
    order,steps,remaining=D.topological_sort(A,R)
    return card('Sắp xếp tôpô',banner('Có thứ tự thực hiện' if not remaining else 'Không thể sắp xếp toàn bộ: có chu trình',e(' → '.join(order) or 'Không có đỉnh bậc vào 0')+(' · Còn lại: '+e(set_text(remaining)) if remaining else ''),'' if not remaining else 'bad')+table(['Bước','Đỉnh có thể chọn','Đỉnh đã chọn','Đỉnh sẵn sàng tiếp theo'],[(i+1,e(set_text(ready)),e(a),e(set_text(after))) for i,(ready,a,after) in enumerate(steps)],(1,2,3))+'<p class="hint">Mỗi bước lấy một đỉnh bậc vào 0, xóa các cung ra của nó. Nếu còn đỉnh nhưng không có đỉnh bậc vào 0, đồ thị có chu trình.</p>')+card('Đồ thị đầu vào',digraph(A,R))

def predicate_reference():
    return card('Bảng 1.7 và 1.10 · Lượng từ và suy diễn',table(['Mệnh đề','Điều kiện đúng'],[
     ('∀x ∀y P(x,y)','Mọi cặp đều thỏa P'),('∀x ∃y P(x,y)','Mỗi x có một y thích hợp'),('∃x ∀y P(x,y)','Có ít nhất một x sao cho mọi y đều thỏa P (không đòi x duy nhất)'),('∃x ∃y P(x,y)','Có ít nhất một cặp thỏa P')],(0,1))+table(['Quy tắc','Dạng','Điều kiện'],[
     ('UI','∀x P(x) → P(c)','c thuộc miền'),('UG','P(c) ⇒ ∀x P(x)','c tùy ý, không dùng giả thiết riêng về c'),('EI','∃x P(x) ⇒ P(c)','c là ký hiệu mới đại diện một nhân chứng; không được chọn c tùy ý'),('EG','P(c) → ∃x P(x)','c thuộc miền')],(0,1,2))+'<p class="hint">UG và EI là quy tắc chứng minh có điều kiện, không phải các phép kéo theo phổ quát với hằng c tùy ý.</p>')

def clause(c,names):return ' ∨ '.join(('¬' if x<0 else '')+e(names[abs(x)] if abs(x)<len(names) else f'x{abs(x)}') for x in c) or '□'
def proof_tree(proof,names):
    count=0
    def branch(i,depth):
        nonlocal count
        count+=1
        if count>300:return '<p class="hint">Xem dãy mệnh đề đầy đủ.</p>'
        s=proof[i];label=f'#{i+1} · '+clause(s['c'],names)
        if 'source' in s:return f'<div class="proofnode"><div class="leafproof">{label} <span class="hint">CNF {s["source"]+1}</span></div></div>'
        if depth>=10:return '<div class="leafproof">'+label+' (xem dòng tương ứng)</div>'
        return '<details class="proofnode" '+('open' if depth<2 else '')+'><summary>'+label+' <span class="hint">pivot '+e(names[abs(s['p'])])+'</span></summary><div class="proofchildren">'+branch(s['i'],depth+1)+branch(s['j'],depth+1)+'</div></details>'
    return '<div class="treebox">'+branch(len(proof)-1,0)+'</div>'
def solve_formula(n,infer=False):
    cnf=L.direct_cnf(n);method='CNF trực tiếp'
    if cnf is None:cnf=L.tseitin(n);method='Tseitin — thỏa được đồng thời, biến phụ $t…'
    names,cs=cnf;r=L.dpll(cs,len(names)-1);status=r['status'];doc=None
    if status=='SAT':
        v={x:r['model'][names.index(x)] for x in sorted(L.variables(n))}
        if not L.value(n,v):raise RuntimeError('Mô hình không hợp lệ với công thức gốc.')
        h=banner('Suy luận không hợp lệ · SAT' if infer else 'SAT — Thỏa được',('Phản ví dụ: ' if infer else 'Phép gán: ')+assign(v),'neutral')
    elif status=='UNSAT':
        doc={'format':'logiclab-resolution-v1','names':names,'clauses':cs,'steps':r['proof']}
        ok,msg=verify_certificate(doc)
        if not ok:status='UNKNOWN';h=banner('UNKNOWN',e(msg),'warn')
        else:h=banner('Suy luận hợp lệ · UNSAT' if infer else 'UNSAT — Không thỏa được','Chứng chỉ bác bỏ đã qua bộ kiểm tra độc lập.')
    else:h=banner('UNKNOWN — Chưa có kết luận',e(r.get('message','')),'warn')
    h+=stats(stat(r['nodes'],'Nút DPLL'),stat(f"{r['ms']:.2f} ms",'Thời gian'),stat(len(cs),'Mệnh đề'),stat(len(names)-1,'Biến CNF'))
    h+=card('Mã hóa CNF','<p class="hint">'+method+'</p>'+table(['#','Mệnh đề'],[(i+1,clause(c,names)) for i,c in enumerate(cs)],(1,))+f'<p class="hint">Gán đơn vị: {r["units"]} · Gán biến thuần nhất: {r["pures"]}</p>')
    if status=='UNSAT':
        p=r['proof'];h+=card('Chứng chỉ bác bỏ',banner('Kiểm chứng độc lập thành công',e(msg))+download('LogicLab-certificate.json',json.dumps(doc,ensure_ascii=False,indent=2),'application/json')+'<h3>Cây phân giải: gốc là □</h3>'+proof_tree(p,names)+'<h3>Dãy mệnh đề</h3>'+table(['#','Mệnh đề','Căn cứ'],[(i+1,clause(s['c'],names),f'CNF {s["source"]+1}' if 'source' in s else f'Phân giải {s["i"]+1}, {s["j"]+1}, pivot '+e(names[abs(s['p'])])) for i,s in enumerate(p)],(1,2)))
    return h
def trace(t,d=0):
    title=e(t['label'])+' <b class="'+('true' if t['r'] else 'false')+'">'+('Đúng' if t['r'] else 'Sai')+'</b>'
    children=t['children']
    if not children:return '<div class="trace">'+title+'</div>'
    if t['quant']:children=sorted(children,key=lambda x:x['r'])
    return '<details class="trace" '+('open' if d<2 else '')+'><summary>'+title+'</summary>'+''.join(trace(c,d+1) for c in children)+'</details>'
def mode_steps(n,mode):
    if mode=='min':
        q=L.minimum_dnf(n);return [{'n':n,'law':'Ban đầu'},{'n':q['n'],'law':'Quine–McCluskey, phủ tập bằng nhánh cận','key':'table'}],q
    return L.normalize(n,mode),None
def normal_result(n,mode,do_lean=False,check_lean=False):
    steps,q=mode_steps(n,mode)
    # Equivalence of every displayed step is verified by enumeration.
    if not all(L.equivalent(steps[i-1]['n'],s['n'])[0] for i,s in enumerate(steps[1:],1)):raise RuntimeError('Bước biến đổi không tương đương.')
    ans=steps[-1]['n'];h=card('Kết quả biến đổi',banner('Đã kiểm tra tương đương',f'{len(steps)-1} bước, đối chiếu bảng chân lý.')+'<div class="formula wrap">'+f(ans)+'</div>'+''.join(f'<div class="step"><small>{("Bước "+str(i)+" · ") if i else ""}{e(s["law"])}</small><div class="formula">{f(s["n"])}</div></div>' for i,s in enumerate(steps)))
    if q:h+=card('Nguyên nhân nguyên tố và phủ tập',stats(stat(q['cost'],'Literal tối ưu'),stat(q['greedy_cost'],'Literal tham lam'),stat(len(q['primes']),'Nguyên nhân nguyên tố'))+'<p>Thứ tự biến: '+', '.join(map(e,sorted(L.variables(n))))+'</p><p class="formula wrap">'+e(' · '.join(q['primes']))+'</p><p><b>Phủ tối ưu:</b> '+e(' · '.join(q['selected']))+'</p><p class="hint">Số nút nhánh cận: '+str(q['nodes'])+'</p>'+table(['Vòng','Nhóm','Hợp nhất'],[(i+1,a,b) for i,(a,b) in enumerate(q['rounds'])]))
    if do_lean:
        source=Lean.export(steps)
        r=Lean.check(source) if check_lean else {'status':'NOT_RUN','detail':'Mã nguồn đã sinh; hãy chọn Kiểm tra Lean trên máy có Lean 4.'}
        h+=card('Lean 4',banner(r['status'],e(r['detail']),' ' if r['status']=='PASS' else 'warn')+download('LogicLab.lean',source)+' <a href="https://live.lean-lang.org/" target="_blank" rel="noopener">Mở Lean trực tuyến</a><pre>'+e(source)+'</pre><p class="hint">CNF/DNF: một bổ đề luật cho từng bước, áp dụng qua congrArg. Dạng chính tắc và DNF tối thiểu: bổ đề chứng minh bằng vét cạn Bool. Chỉ trạng thái PASS xác nhận Lean đã chạy thành công.</p>')
    return h
def random_exercise(difficulty):
    n=L.random_formula({'easy':1,'medium':2,'hard':3}.get(difficulty,1))
    return L.fmt(n)
def check_exercise(n,answer,d):
    if d=='hard':
        a=L.parse(answer);ok,ce=L.equivalent(n,a);good=ok and L.is_normal(a,'cnf')
        return good,'Tương đương và đúng dạng CNF.' if good else ('Không tương đương: '+assign(ce) if not ok else 'Tương đương nhưng chưa đúng CNF.')+' Một đáp án: '+f(L.normalize(n,'cnf')[-1]['n'])
    vs,rows=L.display_table(n);count=sum(r for _,r in rows);correct='taut' if count==len(rows) else 'contra' if count==0 else 'sat'
    return answer==correct,'Đáp án: '+{'taut':'Hằng đúng','contra':'Hằng sai','sat':'Thỏa được, không hằng đúng'}[correct]+f' ({count}/{len(rows)} phép gán đúng).'
def new_question(topic,difficulty):
    size={'easy':3,'medium':4,'hard':5}.get(difficulty,3)
    if topic=='logic':return {'formula':random_exercise(difficulty)}
    if topic=='sets':
        U=list(map(str,range(1,size+2)))
        return {'A':random.sample(U,random.randint(1,len(U))), 'B':random.sample(U,random.randint(1,len(U))), 'op':random.choice(['∪','∩','∖','△'] if difficulty!='easy' else ['∪','∩'])}
    if topic=='relations':
        A=list(map(str,range(1,size+1)))
        style=random.randrange(4)
        if style==0:R=[(a,b) for a in A for b in A if int(a)<=int(b)]
        elif style==1:R=[(a,b) for a in A for b in A if (int(a)-int(b))%2==0]
        else:R=[(a,b) for a in A for b in A if random.random()<.45]
        return {'A':A,'R':R,'property':random.choice(['Phản xạ','Đối xứng','Phản đối xứng','Bắc cầu'])}
    A=list(map(str,range(1,size+1)))
    if difficulty=='hard':
        R=[(a,b) for a in A for b in A if random.random()<.4]
        return {'A':A,'pred':{'R':R},'formula':random.choice(['∀x. ∃y. R(x,y)','∃y. ∀x. R(x,y)','∀x. ∃!y. R(x,y)'])}
    return {'A':A,'pred':{'P':random.sample(A,random.randint(0,len(A)))},'formula':random.choice(['∀x. P(x)','∃x. P(x)','∃!x. P(x)'])}
def question_text(q,topic,difficulty):
    if topic=='logic':
        return ('Nhập CNF tương đương với ' if difficulty=='hard' else 'Phân loại: ')+q['formula']
    if topic=='sets':return 'A = '+set_text(q['A'])+'; B = '+set_text(q['B'])+'. Tính A '+q['op']+' B.'
    if topic=='relations':return 'A = '+set_text(q['A'])+'; R = '+pair_text([tuple(x) for x in q['R']])+'. R có tính '+q['property'].lower()+' không?'
    return 'D = '+set_text(q['A'])+'; bộ giá trị đúng: '+json.dumps(q['pred'],ensure_ascii=False)+'. Xác định: '+q['formula']
def grade_question(q,topic,difficulty,answer):
    if topic=='logic':return check_exercise(L.parse(q['formula']),answer,difficulty)
    if topic=='sets':
        A,B=set(q['A']),set(q['B']);expected={'∪':A|B,'∩':A&B,'∖':A-B,'△':A^B}[q['op']]
        return D.finite_set(answer)==expected,'Đáp án: '+e(set_text(expected))
    if topic=='relations':
        w=D.relation_properties(q['A'],{tuple(x) for x in q['R']})[q['property']]
        return (answer=='yes')==(w is None),('Đúng: thỏa tính chất.' if w is None else 'Sai. Phản ví dụ: '+e(', '.join(w)))
    t=L.predicate_eval(L.parse(q['formula'],True),q['A'],q['pred'])
    return (answer=='yes')==t['r'],('Mệnh đề đúng.' if t['r'] else 'Mệnh đề sai.')+trace(t)

def run_experiment(kind,n,reps):
    rng=random.Random(2026);data=[]
    if kind=='php':
        for i in range(1,n+1):
            names,cs=L.php(i);r=L.dpll(cs,len(names)-1,time_limit=.3,node_limit=15000)
            if r['status']=='UNSAT' and not verify_certificate({'clauses':cs,'steps':r['proof']})[0]:r['status']='UNKNOWN'
            data.append({'n':i,'status':r['status'],'nodes':r['nodes'],'ms':round(r['ms'],3)})
        import math
        maxh=max(1,max(math.log10(max(1,x['nodes'])) for x in data));bars=[(str(x['n']),str(x['nodes']),math.log10(max(1,x['nodes']))/maxh) for x in data]
        tb=table(['n','Trạng thái','Nút','ms'],[(x['n'],x['status'],x['nodes'],x['ms']) for x in data])
        title='PHP: số nút DPLL (log₁₀)'
    else:
        for ratio in (3,3.5,4,4.26,4.5,5,6):
            counts={'SAT':0,'UNSAT':0,'UNKNOWN':0};times=[]
            for _ in range(reps):
                cs=L.random3(n,round(n*ratio),rng);r=L.dpll(cs,n,time_limit=.3,node_limit=15000)
                if r['status']=='UNSAT' and not verify_certificate({'clauses':cs,'steps':r['proof']})[0]:r['status']='UNKNOWN'
                counts[r['status']]+=1;times.append(r['ms'])
            data.append({'ratio':ratio,**counts,'median_ms':round(statistics.median(times),3)})
        bars=[(str(x['ratio']),f"{x['SAT']}/{reps}",x['SAT']/reps) for x in data];tb=table(['Tỉ lệ','SAT','UNSAT','UNKNOWN','Trung vị ms'],[(x['ratio'],x['SAT'],x['UNSAT'],x['UNKNOWN'],x['median_ms']) for x in data]);title='3-SAT: tỉ lệ mẫu SAT'
    graph='<div class="chartbars">'+''.join(f'<div class="barcol"><b>{v}</b><div class="bar" style="height:{max(2,h*170)}px"></div>{l}</div>' for l,v,h in bars)+'</div>'
    return card(title,graph+tb+download('experiment.json',json.dumps(data,indent=2),'application/json')+'<p class="hint">Seed 2026, mỗi mẫu giới hạn 300 ms và 15.000 nút. UNKNOWN không được đếm là UNSAT. Số nút UNKNOWN chỉ là phần tìm kiếm đã thực hiện. Chưa phải bộ dữ liệu SATLIB.</p>')
def quick_tests():
    import test_logic
    r=test_logic.run_small()
    return card('Kiểm thử tự động',banner('Đạt' if not r['failed'] else 'Cần xem lại',f"{r['passed']} đạt · {r['failed']} lỗi",'' if not r['failed'] else 'bad')+table(['Nhóm','Kết quả'],[(e(x['name']),e(x['status'])) for x in r['groups']])+ '<p class="hint">Kiểm thử nhỏ; không thay thế toàn bộ N1–N5.</p>')
def docs():
    return card('Mã nguồn & hướng dẫn','<p>Phiên bản 4 theo giáo trình Toán rời rạc VJU, tr. 18–61.</p><p>Để chạy cục bộ, mở thư mục mã nguồn và chạy <code>python app.py</code>. Bản GitHub Pages chạy Python qua Pyodide, cần Internet để tải trình thông dịch.</p>')+card('Lộ trình theo giáo trình VJU (số trang trong mục lục)',table(['Mục','Trang','Khu vực thực hành'],[
      ('1.1','19–24','Phân tích công thức, bảng chân lý, luật, phép toán bit'),
      ('1.2','24–32','Tương đương, chuẩn tắc, SAT, Lean 4'),
      ('1.3','33–38','Vị từ, lượng từ lồng nhau, phủ định, quy tắc lượng từ'),
      ('1.4','39–43','Suy luận hợp lệ, ngụy biện, phân giải'),
      ('1.5','44–53','Tập hợp, đẳng thức, tích Descartes, bitset'),
      ('1.6','54–61','Quan hệ, ma trận, Warshall, phân hoạch, Union–Find và thứ tự Hasse')],(0,2)))+card('Hướng dẫn','<p>Chọn mục bên trái, nhập công thức Unicode hoặc ASCII. Toán học xử lí hoàn toàn bằng Python (trên máy chủ cục bộ hoặc Pyodide trong trình duyệt). Bảng chân lý tối đa 12 biến, DNF tối thiểu 10 biến; dạng chính tắc 8 biến; DPLL giới hạn thời gian và số nút. Phân giải UNSAT được xác minh trước khi hiển thị.</p>')+card('Cơ sở toán học',''.join(f'<details class="article"><summary><b>{e(t)}</b></summary><p>{e(s)}</p></details>' for t,s in [
      ('T1 · Văn phạm đệ quy xuống','Iff ::= Imp (↔ Imp)*; Imp ::= Or (→ Imp)?; Or ::= And ((∨|⊕) And)*; And ::= Atom (∧ Atom)*; Atom ::= ¬ Atom | (Iff) | biến | hằng. Mỗi lớp ưu tiên và quy tắc kết hợp xác định duy nhất cây cú pháp; quy nạp cấu trúc cho tính không nhập nhằng.'),
      ('T2 · DPLL','Đơn vị là gán bắt buộc; biến thuần nhất có thể gán không làm giảm tính thỏa được; phân nhánh bao phủ hai giá trị. Quy nạp theo số biến chưa gán. Khi một nhánh thất bại, mệnh đề xung đột sai dưới phép gán vào nhánh. Đưa mệnh đề qua phép gán đơn vị bằng phân giải với mệnh đề lý do; hai nhánh thất bại phân giải theo biến nhánh, tại gốc thu được □.'),
      ('T3 · Tseitin','Mỗi phép toán nhị ngôi có tối đa bốn mệnh đề bảo đảm biến phụ bằng kết quả phép toán. Mô hình gốc mở rộng duy nhất theo cây cú pháp; mô hình CNF thỏa đơn vị gốc suy ra công thức đúng. Kích thước tuyến tính; tuyển n hội hai literal có CNF phân phối 2ⁿ mệnh đề.'),
      ('T4 · Phân giải','Từ A∨p, B∨¬p suy ra A∨B đúng trong mọi mô hình chung. Để chứng minh đầy đủ, khử p bằng giữ các mệnh đề không chứa p và thêm mọi hợp giải giữa các mệnh đề chứa p và ¬p. Mô hình phần còn lại mở rộng được trừ khi p bị buộc cả hai giá trị; trường hợp ấy làm sai một hợp giải. Quy nạp đến tập chỉ còn hằng cho □.'),
      ('T5 · Quine–McCluskey','Hợp nhất minterm khác một bit, thu nguyên nhân nguyên tố. Hạng tử không nguyên tố có thể mở rộng bằng bỏ literal nên không thể tối ưu theo tổng literal. Phủ tập có trọng số literal: nhánh cận giải chính xác; tham lam chọn gain/chi phí. Gán phí bằng chi phí/điểm mới phủ; tổng phí trên tập kích thước d ≤ H(d) lần chi phí tập, suy ra cận tổng.'),
      ('T6 · PHP','Mỗi chim ở ít nhất một lỗ, hai chim không cùng lỗ; với n+1 chim, n lỗ thì UNSAT. Haken (1985) cho cận dưới độ dài bác bỏ phân giải mũ đối với PHP. Cây DPLL chuyển thành phân giải dạng cây với chi phí đa thức mỗi nút, suy ra cận dưới mũ. Số liệu thực nghiệm không thay thế chứng minh.')
    ]))+card('Tình trạng nghiệm thu',table(['Mục','Tình trạng'],[
      ('F1–F6, F8','Có chức năng; thứ tự ưu tiên và kết hợp khớp Bảng 1.3. Bổ sung lượng từ ∃! và phủ định lượng từ.'),
      ('F7/N1','Đã đối chiếu và kiểm tra đầy đủ Bảng 1.5–1.6, 10 nhóm và 14 luật đánh số. Có tệp Lean và lệnh kiểm tra khi có Lean; chưa xác nhận 200 tệp trên trình biên dịch.'),
      ('Mở rộng tr. 44–61','Có công cụ bit, tập hợp, quan hệ, Warshall, phân hoạch, Union–Find, Hasse, cận trên/dưới và sắp xếp tôpô (Kahn).'),
      ('N2','Có bộ so sánh MiniSat và đọc DIMACS trong benchmark.py; cần dữ liệu SATLIB/PySAT.'),
      ('N3','Có thực nghiệm giới hạn trên web và chạy mở rộng CLI.'),
      ('N4','Có nhánh cận và tham lam; benchmark.py hỗ trợ kiểm chứng vét cạn 4 biến và so SymPy.'),
      ('N5','Cần khảo sát thật với ≥30 người học; không tạo dữ liệu giả.')
    ],(0,1)))
MODE=[('cnf','CNF — Dạng chuẩn hội'),('dnf','DNF — Dạng chuẩn tuyển'),('pcnf','CNF chính tắc hoàn toàn'),('pdnf','DNF chính tắc hoàn toàn'),('min','DNF tối thiểu')]
def render(page,data):
    defaults={'algorithms':{'nodes':'a, b, c, d, e','edges':'[["a","b"],["a","c"],["b","d"],["c","d"],["d","e"]]'},'bits':{'bita':'1100','bitb':'1010'},'sets':{'universe':'1, 2, 3, 4, 5','seta':'1, 2, 3','setb':'2, 4','setc':'3, 5','left':'A ∩ (B ∪ C)','right':'(A ∩ B) ∪ (A ∩ C)'},'relations':{'relset':'1, 2, 3, 6','relr':'[[1,1],[2,2],[3,3],[6,6],[1,2],[1,3],[1,6],[2,6],[3,6]]','relsubset':'2, 3','rels':'[[1,2],[2,6],[3,6]]','parts':'[[1,3],[2,6]]','power':'2'}}
    data={**defaults.get(page,{}),**data}
    def get(k,d=''):return data.get(k,d)
    action=get('action');res='';title=PAGES[page][1]
    form='<form method="post" action="?page='+page+'"><input type="hidden" name="page" value="'+page+'">'
    if page=='analyze':
        formula=get('formula','(p → q) ∧ (¬q → ¬p)')
        body=card('Công thức đầu vào',field('formula','Công thức mệnh đề',formula)+sym()+btn('Phân tích công thức')+examples(['p ∨ ¬p','p ∧ ¬p','(p → q) ↔ (¬q → ¬p)']))
        aside=rules_panel()
        if not action:action='run'
    elif page=='equiv':
        body=card('Hai công thức',field('formula','Công thức φ',get('formula','¬(p ∧ q)'))+field('formula2','Công thức ψ',get('formula2','¬p ∨ ¬q'))+sym()+btn('Kiểm tra tương đương'))
        aside=card('Nguyên tắc','<p>Hai công thức tương đương nếu có cùng giá trị trên mọi phép gán.</p><div class="formula">φ ≡ ψ ⇔ φ ↔ ψ là hằng đúng</div>')
    elif page=='laws':
        options=[(k,t+' · '+L.fmt(a)+' ≡ '+L.fmt(b)) for k,(t,a,b) in L.RULES.items()]
        body=card('Kiểm chứng một luật',select('law','Chọn luật',options,get('law','demorgan_and'))+btn('Kiểm tra bằng bảng chân lý')+' '+btn('Kiểm tra Lean 4','leancheck',True))
        aside=card('Đối chiếu giáo trình','<p>Đã đối chiếu Bảng 1.3, 1.5 và 1.6 trong bản Word giáo trình: 6 phép toán, 10 nhóm luật và 14 tương đương đánh số.</p><p class="hint">Các quy tắc bổ sung trong thư viện cũng được kiểm chứng bằng Python; 14 luật của Bảng 1.6 được hiển thị riêng.</p>')
        if not action:action='run'
    elif page in ('normal','lean'):
        body=card('Công thức cần biến đổi',field('formula','Công thức φ',get('formula','¬(p → (q ∧ r))'))+sym()+select('mode','Dạng đích',MODE,get('mode','cnf'))+btn('Sinh mã Lean 4' if page=='lean' else 'Biến đổi công thức')+(' '+btn('Sinh và kiểm tra Lean','leancheck',True) if page=='lean' else '')+examples(['(p → q) ∧ (q → r)','(p ∧ q) ∨ (p ∧ ¬q)','¬(p ∨ q)']))
        aside=card('Các dạng chuẩn','<p><b>CNF</b> là hội của các tuyển literal; <b>DNF</b> là tuyển của các hội literal.</p><div class="formula">(p ∨ q) ∧ (¬p ∨ r)</div><div class="hr"></div><div class="formula">(p ∧ q) ∨ (¬p ∧ r)</div><p class="hint">Mỗi bước áp dụng một luật cục bộ. Chế độ Lean sinh bổ đề và chứng minh từng bước.</p>')
    elif page=='sat':
        body=card('Công thức SAT',field('formula','Công thức hoặc CNF',get('formula','(p ∨ q) ∧ (¬p ∨ r) ∧ ¬r ∧ ¬q'))+sym()+btn('Giải SAT bằng DPLL')+examples(['(p ∨ q) ∧ ¬p','p ∧ ¬p','(p ∨ q) ∧ (¬p ∨ q) ∧ ¬q']))
        aside=card('Quy trình','<ol><li>CNF trực tiếp hoặc Tseitin.</li><li>Lan truyền đơn vị với hai literal theo dõi.</li><li>Biến thuần nhất và phân nhánh.</li><li>Sinh bác bỏ phân giải; kiểm tra độc lập.</li></ol><p class="hint">Vượt giới hạn: UNKNOWN, không được kết luận UNSAT.</p>')
    elif page=='infer':
        if action=='rule':
            try:
                _,ps,q,_=L.INFERENCE_RULES[int(get('rule','0'))];data['premises']='\n'.join(ps);data['formula']=q
            except (IndexError,ValueError):action=''
        body=card('Tiền đề và kết luận',field('premises','Tiền đề (mỗi dòng một công thức)',get('premises','p → q\np'))+field('formula','Kết luận ψ',get('formula','q'))+sym()+btn('Kiểm tra suy luận')+select('rule','Thử quy tắc trong Bảng 1.8–1.9',[(i,r[0]) for i,r in enumerate(L.INFERENCE_RULES)],get('rule','0'))+btn('Kiểm chứng quy tắc','rule',True))
        aside=card('Phản chứng','<div class="formula">φ₁ ∧ … ∧ φₖ ∧ ¬ψ</div><p>UNSAT chứng minh suy luận hợp lệ; SAT cung cấp một phản ví dụ.</p>')
    elif page=='predicate':
        body=card('Khai báo mô hình',field('domain','Miền (phân tách dấu phẩy)',get('domain','a, b, c'),True,1)+field('preds','Bộ giá trị đúng của vị từ (JSON)',get('preds','{\n  "P": ["a", "b"],\n  "R": [["a","b"], ["b","c"], ["c","c"]]\n}'),True,5)+field('formula','Mệnh đề có lượng từ',get('formula','∀x. ∃y. R(x,y)'))+sym(True)+btn('Đánh giá mệnh đề'))
        aside=card('Cách khai báo','<p><code>"P": ["a","b"]</code> nghĩa là P(a), P(b) đúng.</p><p><code>"R": [["a","b"]]</code> nghĩa là R(a,b) đúng. Các bộ còn lại sai.</p><p>Dùng ∀x. φ, ∃x. φ, ∃!x. φ (tồn tại duy nhất) hoặc forall, exists, exists_unique. Dấu chấm, phẩy hoặc hai chấm sau biến là tùy chọn; lượng từ lấy toàn bộ phần còn lại trong ngoặc.</p>'+examples(['∀x. P(x)','∃!x. P(x)','∃x. ∀y. R(x,y)','∀x. ∃y. R(x,y)']))
    elif page=='bits':
        body=card('Hai chuỗi bit',field('bita','A',get('bita','1100'),True,1)+field('bitb','B',get('bitb','1010'),True,1)+btn('Tính các phép toán bit'))
        aside=card('Bảng 1.4','<p>Python: ~ là NOT, &amp; là AND, | là OR, ^ là XOR. Phủ định trong công cụ này được giới hạn ở độ dài chung; không phải số nguyên âm vô hạn bit của Python.</p>')
        if not action:action='run'
    elif page=='sets':
        body=card('Khai báo tập hữu hạn',field('universe','Tập vũ trụ U',get('universe','1, 2, 3, 4, 5'),True,1)+field('seta','Tập A',get('seta','1, 2, 3'),True,1)+field('setb','Tập B',get('setb','2, 4'),True,1)+field('setc','Tập C',get('setc','3, 5'),True,1)+btn('Tính các phép toán')+' '+btn('Tập lũy thừa A','power',True)+' '+btn('Tích A × B','product',True))
        aside=card('Kiểm tra đẳng thức tổng quát',field('left','Vế trái',get('left','A ∩ (B ∪ C)'))+field('right','Vế phải',get('right','(A ∩ B) ∪ (A ∩ C)'))+btn('Kiểm chứng bằng bảng thuộc','identity')+'<p class="hint">Dùng A, B, C, U, ∅; ∪, ∩, △, dấu ∖ hoặc dấu gạch chéo ngược, phần bù Aᶜ hoặc ¬A. Tập rỗng: ∅, {} hoặc để trống. Hỗ trợ danh sách đơn giản, không hỗ trợ tập lồng nhau trong đầu vào.</p>')
        if not action:action='run'
    elif page=='relations':
        body=card('Khai báo quan hệ trên A',field('relset','Tập A',get('relset','1, 2, 3, 6'),True,1)+field('relr','Quan hệ R (cặp JSON)',get('relr','[[1,1],[2,2],[3,3],[6,6],[1,2],[1,3],[1,6],[2,6],[3,6]]'),True,4)+btn('Phân tích quan hệ')+' '+btn('Bao đóng Warshall','closure',True)+field('relsubset','Tập con B để tìm các cận',get('relsubset','2, 3'),True,1)+btn('Thứ tự, Hasse và các cận','order',True))
        aside=card('Hợp thành, lũy thừa',field('rels','Quan hệ S (cặp JSON)',get('rels','[[1,2],[2,6],[3,6]]'),True,2)+select('power','Số mũ k',[(i,str(i)) for i in range(1,11)],get('power','2'))+btn('Tính S ∘ R và R^k','compose'))+card('Phân hoạch → quan hệ',field('parts','Các khối (JSON)',get('parts','[[1,3],[2,6]]'),True,2)+btn('Sinh quan hệ tương đương','partition'))
        if not action:action='run'
    elif page=='algorithms':
        body=card('Tập phần tử và danh sách cặp',field('nodes','Đỉnh / phần tử (cách nhau bằng dấu phẩy)',get('nodes','a, b, c, d, e'),True,2)+field('edges','Các cặp (JSON)',get('edges','[["a","b"],["a","c"],["b","d"],["c","d"],["d","e"]]'),True,5)+btn('Sắp xếp tôpô (Kahn)','topo')+' '+btn('Hợp nhất lớp (Union–Find)','union',True))
        aside=card('Hai cách đọc danh sách cặp','<p><b>Tôpô:</b> (a,b) nghĩa là a phải đứng trước b. Không thêm khuyên phản xạ. Một thứ tự hợp lệ có thể không duy nhất.</p><p><b>Union–Find:</b> (a,b) yêu cầu a và b cùng lớp. Thuật toán dùng nén đường đi và hợp theo hạng để sinh quan hệ tương đương nhỏ nhất.</p><p class="hint">Giáo trình: mục 1.6.6 và 1.6.7. Nhập tối đa 20 phần tử.</p>')
        if not action:action='topo'
    elif page=='practice':
        d=get('difficulty','easy');topic=get('topic','logic')
        if d not in ('easy','medium','hard'):d='easy'
        if topic not in ('logic','sets','relations','predicate'):topic='logic'
        q=None
        if action=='grade' and get('qtopic')==topic and get('qdiff')==d:
            try:
                q=json.loads(get('question'));prompt=question_text(q,topic,d)
                if len(prompt)>2000:raise ValueError('Bài quá dài')
            except (ValueError,TypeError,KeyError,AttributeError):q=None
        if q is None:q=new_question(topic,d);action='new'
        prompt=question_text(q,topic,d)
        if topic=='logic' and d!='hard':
            answer=select('answer','Câu trả lời',[('taut','Hằng đúng'),('contra','Hằng sai'),('sat','Thỏa được, không hằng đúng')],get('answer','taut'))
        elif topic in ('relations','predicate'):answer=select('answer','Câu trả lời',[('yes','Đúng / Có'),('no','Sai / Không')],get('answer','yes'))
        else:answer=field('answer','Câu trả lời (tập rỗng: ∅)' if topic=='sets' else 'CNF',get('answer'))+(sym(target='answer') if topic=='logic' else '')
        body=card('Bài tập',select('topic','Chủ đề',[('logic','Logic mệnh đề'),('predicate','Vị từ và lượng từ'),('sets','Tập hợp'),('relations','Quan hệ')],topic)+select('difficulty','Độ khó',[('easy','Cơ bản'),('medium','Trung bình'),('hard','Nâng cao')],d)+'<input type="hidden" name="qtopic" value="'+e(topic)+'"><input type="hidden" name="qdiff" value="'+e(d)+'"><input type="hidden" name="question" value="'+e(json.dumps(q,ensure_ascii=False))+'"><p class="hint">Chọn chủ đề và độ khó, rồi bấm Sinh bài mới.</p><div class="formula wrap" style="background:#e7f4ed;padding:16px;border-radius:8px;margin-bottom:14px">'+e(prompt)+'</div>'+answer+btn('Chấm bài','grade')+' '+btn('Sinh bài mới','new',True))
        aside=card('Cách chấm','<p>Logic: so bảng chân lý và cấu trúc CNF. Vị từ: đánh giá mô hình hữu hạn. Tập hợp: so sánh phần tử, không phụ thuộc thứ tự. Quan hệ: tìm phản ví dụ cho tính chất.</p>')
    elif page=='experiment':
        body=card('3-SAT ngẫu nhiên',select('n','Số biến',[(20,'20 (thử nhanh)'),(50,'50'),(75,'75'),(100,'100')],get('n','20'))+select('reps','Mẫu mỗi tỉ lệ',[(1,'1'),(3,'3'),(5,'5')],get('reps','1'))+btn('Chạy 3-SAT','random'))+card('Kiểm thử nhanh','<p>Đối chiếu quy luật, DPLL, chứng chỉ và DNF tối thiểu trên mẫu nhỏ.</p>'+btn('Chạy kiểm thử tự động','tests'))
        aside=card('Nguyên lý Dirichlet',select('phpn','Số lỗ tối đa',[(4,'4'),(6,'6'),(8,'8'),(10,'10')],get('phpn','4'))+'<p class="hint">Đo số nút; UNKNOWN được ghi riêng nếu dừng sớm.</p>'+btn('Chạy PHP','php'))
    elif page=='check':
        body=card('Chứng chỉ JSON',field('cert','Dán nội dung tệp chứng chỉ JSON',get('cert'),True,10)+btn('Kiểm tra độc lập'))
        aside=card('Cách sử dụng','<p>Tải JSON ở mục SAT & phân giải, mở tệp và dán nội dung. Bộ kiểm tra chấp nhận chỉ khi mọi bước hợp lệ và kết thúc bằng □.</p>')
    else:return docs()
    try:
        if action:
            if page=='analyze':
                n=L.parse(formula);vs,rows=L.display_table(n);count=sum(r for _,r in rows);cl='Hằng đúng' if count==len(rows) else 'Hằng sai' if count==0 else 'Thỏa được'
                sub=L.subformulas(n) if len(rows)<=256 and len(L.subformulas(n))<=24 else [n]
                sub=[t for t in sub if t!=n]+[n]
                res='<div class="grid equal">'+card('Kết quả phân tích',banner(cl,'Cú pháp hợp lệ.', 'bad' if count==0 else '')+'<div class="formula wrap">'+f(n)+'</div>'+stats(stat(len(vs),'Biến'),stat(len(rows),'Phép gán'),stat(count,'Giá trị đúng')))+card('Cây cú pháp',tree(n))+'</div>'+card('Bảng chân lý',table([*map(e,vs),*[f(t) for t in sub]],[[*v.values(),*[L.value(t,v) for t in sub]] for v,r in rows],truth=True))
            elif page=='equiv':
                a,b=L.parse(get('formula')),L.parse(get('formula2'));ok,v=L.equivalent(a,b);vs=sorted(L.variables(a)|L.variables(b))
                res=card('Kết quả kiểm tra',banner('Hai công thức tương đương' if ok else 'Không tương đương','Mọi phép gán cho kết quả giống nhau.' if ok else 'Phản ví dụ: '+assign(v),'' if ok else 'bad')+table([*map(e,vs),'φ','ψ'],[[*v.values(),L.value(a,v),L.value(b,v)] for v in L.display_assignments(vs)],truth=True))
            elif page=='laws':res=law_result(get('law','demorgan_and'),action=='leancheck')
            elif page in ('normal','lean'):res=normal_result(L.parse(get('formula')),get('mode','cnf'),page=='lean',action=='leancheck')
            elif page=='sat':res=solve_formula(L.parse(get('formula')))
            elif page=='infer':
                premises=[L.parse(t) for t in get('premises').splitlines() if t.strip()]
                if not premises:raise ValueError('Cần ít nhất một tiền đề.')
                res=solve_formula(L.and_(L.fold('and',premises),L.neg(L.parse(get('formula')))),True)
            elif page=='predicate':
                domain=[x.strip() for x in get('domain').split(',') if x.strip()];preds=json.loads(get('preds'))
                if not isinstance(preds,dict):raise ValueError('Vị từ phải là đối tượng JSON.')
                t=L.predicate_eval(L.parse(get('formula'),True),domain,preds)
                n=L.parse(get('formula'),True);neg=L.negate_predicate(n)
                res=card('Giá trị chân lý',banner('ĐÚNG (1)' if t['r'] else 'SAI (0)','Mở từng tầng lượng từ để xem phép gán làm đúng hoặc sai.','' if t['r'] else 'bad')+trace(t))+card('Phủ định mệnh đề — mục 1.3.4','<div class="formula wrap">'+f(neg)+'</div><p class="hint">Đổi ∀ ↔ ∃ khi đẩy phủ định qua lượng từ. Với ∃!, giữ phủ định nếu chưa khai triển điều kiện duy nhất.</p>')
            elif page=='bits':res=card('Kết quả phép toán bit',table(['Phép toán','Kết quả'],[(e(a),e(b)) for a,b in D.bits_calc(get('bita'),get('bitb'))],(0,1)))
            elif page=='sets':res=set_result(get,action)
            elif page=='relations':res=relation_result(get,action)
            elif page=='algorithms':res=graph_algorithm_result(get,action)
            elif page=='practice' and action=='grade':
                ok,msg=grade_question(q,topic,d,get('answer'));res=banner('Chính xác!' if ok else 'Cần xem lại',msg,'' if ok else 'bad')
            elif page=='experiment':
                if action=='tests':res=quick_tests()
                elif action=='php':res=run_experiment('php',max(1,min(10,int(get('phpn','4')))),1)
                elif action=='random':
                    n=int(get('n','20'));reps=int(get('reps','1'))
                    if n not in (20,50,75,100) or not 1<=reps<=5:raise ValueError('Tham số không hợp lệ.')
                    res=run_experiment('random',n,reps)
            elif page=='check':
                ok,msg=verify_certificate(json.loads(get('cert')));res=banner('Chứng chỉ hợp lệ' if ok else 'Chứng chỉ không hợp lệ',e(msg),'' if ok else 'bad')
    except (ValueError,L.LimitError,RecursionError,RuntimeError,KeyError,TypeError) as exc:
        res=banner('Không thể thực hiện',e(exc),'bad')
    return form+'<div class="grid">'+body+aside+'</div></form><div id="result">'+(res or '<div class="empty">Kết quả sẽ xuất hiện sau khi thực hiện.</div>')+'</div>'+(laws_reference() if page=='laws' else infer_reference() if page=='infer' else set_laws_reference() if page=='sets' else predicate_reference() if page=='predicate' else '')
def layout(page,body):
    nav=''
    for k,(icon,title,desc,tag) in PAGES.items():
        if k=='analyze':nav+='<div class="nav-label">LOGIC MỆNH ĐỀ</div>'
        if k=='predicate':nav+='<div class="nav-label">VỊ TỪ & TOÁN RỜI RẠC</div>'
        if k=='lean':nav+='<div class="nav-label">CHỨNG MINH & HỌC TẬP</div>'
        if k=='experiment':nav+='<div class="nav-label">NGHIÊN CỨU</div>'
        nav+=f'<a href="?page={k}" class="navlink {"active" if k==page else ""}"><span class="navicon">{icon}</span>{e(title)}</a>'
    title=PAGES[page][1];desc=PAGES[page][2];tag=PAGES[page][3]
    return f'''<!doctype html><html lang="vi"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>LogicLab Python — {e(title)}</title><link rel="stylesheet" href="static/style.css"></head><body>
    <header class="mobile"><button type="button" id="menu" class="icon-button" aria-label="Mở menu">☰</button><strong>LogicLab<span class="mint">.</span></strong><span class="mobile-label">Python Edition</span></header>
    <div class="layout"><aside id="sidebar"><div class="brand"><div class="logo">∴</div><div><strong>LogicLab<span class="mint">.</span></strong><small>Python · Toán rời rạc</small></div></div><div class="side-scroll"><nav>{nav}</nav></div><div class="side-bottom"><div class="side-status"><span></span> Bộ xử lí Python</div><small>Bản 4 · Giáo trình tr. 18–61</small></div></aside>
    <main><div class="topline"><span>Không gian thực hành <b>/</b> {e(title)}</span><a class="quiet" href="?page=docs">Hướng dẫn sử dụng</a></div><header class="pagehead"><div><p class="kicker">LogicLab / Python Edition</p><h1>{e(title)}</h1><p class="sub">{e(desc)}</p></div><span class="tag">{e(tag)}</span></header>{body}<footer>LogicLab Python · Toán rời rạc · Logic và suy luận</footer></main></div><script src="static/ui.js"></script></body></html>'''
def application(environ,start_response):
    path=environ.get('PATH_INFO','/')
    if path in ('/static/style.css','/static/ui.js'):
        file=ROOT/path.removeprefix('/');content=file.read_bytes();mime='text/css' if path.endswith('.css') else 'application/javascript'
    elif path=='/health':
        content=b'{"status":"ok","engine":"Python"}';mime='application/json'
    elif path=='/':
        q=parse_qs(environ.get('QUERY_STRING',''),keep_blank_values=True);page=q.get('page',['analyze'])[0];data={}
        if environ.get('REQUEST_METHOD')=='POST':
            try:
                length=int(environ.get('CONTENT_LENGTH','0') or 0)
                if length>2_000_000 or length<0:raise ValueError('Du lieu qua lon')
                data={k:v[-1] for k,v in parse_qs(environ['wsgi.input'].read(length).decode('utf-8'),keep_blank_values=True,max_num_fields=30).items()}
                page=data.get('page',page)
            except (ValueError,UnicodeDecodeError):
                start_response('400 Bad Request',[('Content-Type','text/plain; charset=utf-8')]);return [b'Invalid request']
        if page not in PAGES:page='analyze'
        content=layout(page,render(page,data)).encode();mime='text/html'
    else:
        start_response('404 Not Found',[('Content-Type','text/plain; charset=utf-8')]);return [b'Not found']
    start_response('200 OK',[('Content-Type',mime+'; charset=utf-8'),('Content-Length',str(len(content))),('X-Content-Type-Options','nosniff'),('Referrer-Policy','no-referrer')]);return [content]
if __name__=='__main__':
    from wsgiref.simple_server import make_server
    port=int(os.environ.get('PORT','8000'));host=os.environ.get('HOST','127.0.0.1')
    print(f'LogicLab Python: http://{host}:{port}',flush=True)
    with make_server(host,port,application) as srv:srv.serve_forever()
