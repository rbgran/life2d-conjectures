N8=[(dx,dy) for dx in(-1,0,1) for dy in(-1,0,1) if (dx,dy)!=(0,0)]
def cnt(S,p): return sum((p[0]+dx,p[1]+dy) in S for dx,dy in N8)
def halo(S):
    c=set()
    for p in S:
        for dx in(-1,0,1):
            for dy in(-1,0,1): c.add((p[0]+dx,p[1]+dy))
    return c
def isl(S):
    S=set(S)
    for p in halo(S):
        c=cnt(S,p)
        if p in S:
            if c not in (2,3): return False
        elif c in (3,4): return False
    return True
def viol(S):
    S=set(S);out=[]
    for p in halo(S):
        c=cnt(S,p)
        if p in S:
            if c not in (2,3): out.append((p,'live',c))
        elif c in (3,4): out.append((p,'dead',c))
    return out
def rle(s):
    S=set();y=0
    for row in s.replace('\n','').rstrip('!').split('$'):
        x=0;n=''
        for ch in row:
            if ch.isdigit(): n+=ch;continue
            k=int(n) if n else 1;n=''
            for i in range(k):
                if ch in 'oA': S.add((x,y))
                x+=1
        y+=1
    return S
def show(S):
    xs=[a for a,b in S];ys=[b for a,b in S]
    return '\n'.join(''.join('O' if (x,y) in S else '.' for x in range(min(xs)-1,max(xs)+2)) for y in range(min(ys)-1,max(ys)+2))
def comps(S):
    S=set(S);seen=set();out=[]
    for p in S:
        if p in seen: continue
        st=[p];c=set()
        while st:
            q=st.pop()
            if q in c: continue
            c.add(q)
            for dx,dy in N8:
                r=(q[0]+dx,q[1]+dy)
                if r in S and r not in c: st.append(r)
        seen|=c;out.append(c)
    return out
