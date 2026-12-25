"""Independent checker. No imports from logic.py or the SAT solver."""
def verify_certificate(doc):
    def valid(c):return isinstance(c,list) and all(type(x) is int and x!=0 for x in c)
    if not isinstance(doc,dict):return False,'Tài liệu không hợp lệ.'
    base,steps=doc.get('clauses'),doc.get('steps')
    if not isinstance(base,list) or not all(valid(c) for c in base) or not isinstance(steps,list) or not steps:return False,'Thiếu CNF hoặc dãy bước.'
    for k,s in enumerate(steps):
        if not isinstance(s,dict) or not valid(s.get('c')):return False,f'Mệnh đề không hợp lệ tại bước {k+1}.'
        if 'source' in s:
            i=s['source']
            if type(i) is not int or not 0<=i<len(base) or set(base[i])!=set(s['c']):return False,f'Tiền đề không hợp lệ tại bước {k+1}.'
        else:
            i,j,p=(s.get(x) for x in ('i','j','p'))
            if any(type(x) is not int for x in (i,j,p)) or not 0<=i<k or not 0<=j<k or not p:return False,f'Chỉ số không hợp lệ tại bước {k+1}.'
            a,b=set(steps[i]['c']),set(steps[j]['c'])
            if p not in a or -p not in b or (a-{p})|(b-{-p})!=set(s['c']):return False,f'Phân giải sai tại bước {k+1}.'
    return (True,f'{len(steps)} bước, kết thúc bằng □.') if not steps[-1]['c'] else (False,'Bước cuối không rỗng.')
