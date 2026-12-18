import sys, time, json
from pysat.solvers import Cadical195
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from lib import *
from sat_search import known

def build(W,H,exclude_known=True):
    pool=IDPool()
    def v(x,y):
        if x<0 or y<0 or x>=W or y>=H: return None
        return pool.id(('c',x,y))
    s=Cadical195()
    def lits(x,y): return [v(x+dx,y+dy) for dx,dy in N8 if v(x+dx,y+dy) is not None]
    for x in range(-1,W+1):
        for y in range(-1,H+1):
            L=lits(x,y); c=v(x,y)
            if c is None:
                if len(L)>=3:
                    s.append_formula(CardEnc.atmost(L,2,vpool=pool,encoding=EncType.seqcounter).clauses)
                continue
            for cl in CardEnc.atleast(L,2,vpool=pool,encoding=EncType.seqcounter).clauses: s.add_clause([-c]+cl)
            for cl in CardEnc.atmost(L,3,vpool=pool,encoding=EncType.seqcounter).clauses: s.add_clause([-c]+cl)
            a=pool.id(('le2',x,y)); b=pool.id(('ge5',x,y))
            s.add_clause([c,a,b])
            for cl in CardEnc.atmost(L,2,vpool=pool,encoding=EncType.seqcounter).clauses: s.add_clause([-a]+cl)
            if len(L)>=5:
                for cl in CardEnc.atleast(L,5,vpool=pool,encoding=EncType.seqcounter).clauses: s.add_clause([-b]+cl)
            else: s.add_clause([-b])
    for side in ([v(0,y) for y in range(H)],[v(W-1,y) for y in range(H)],[v(x,0) for x in range(W)],[v(x,H-1) for x in range(W)]):
        s.add_clause(side)
    # connectivity: root = first live cell in row-major order; level numbers increase along edges to root
    L=W*H+1
    def root(x,y): return pool.id(('r',x,y))
    def lev(x,y,k): return pool.id(('l',x,y,k))
    cells=[(x,y) for y in range(H) for x in range(W)]
    for i,(x,y) in enumerate(cells):
        prev=cells[:i]
        # root(x,y) <-> live(x,y) and no earlier live
        r=root(x,y)
        s.add_clause([-r, v(x,y)])
        for (px,py) in prev:
            s.add_clause([-r, -v(px,py)])
        s.add_clause([r, -v(x,y)] + [v(px,py) for px,py in prev])
        # root -> level 0
        s.add_clause([-r, lev(x,y,0)])
        s.add_clause([r, -lev(x,y,0)])
        # live -> some level
        s.add_clause([-v(x,y)]+[lev(x,y,k) for k in range(L)])
        # level -> live
        for k in range(L):
            s.add_clause([-lev(x,y,k), v(x,y)])
            if k>0:
                # level k -> some king-neighbour at level k-1
                nb=[lev(x+dx,y+dy,k-1) for dx,dy in N8 if v(x+dx,y+dy) is not None]
                s.add_clause([-lev(x,y,k)]+nb)
    if exclude_known:
        K=known()
        for name,T in K:
            bw=max(a for a,b in T)+1; bh=max(b for a,b in T)+1
            for ox in range(W-bw+1):
                for oy in range(H-bh+1):
                    placed=set((a+ox,b+oy) for a,b in T)
                    s.add_clause([(-v(x,y) if (x,y) in placed else v(x,y)) for x,y in cells])
    return s,v,pool

if __name__=='__main__':
    W,H=int(sys.argv[1]),int(sys.argv[2])
    t0=time.time()
    s,v,pool=build(W,H, exclude_known=(len(sys.argv)<4))
    res=s.solve()
    out={'W':W,'H':H,'sat':res,'time':time.time()-t0}
    if res:
        m=set(l for l in s.get_model() if l>0)
        S=set((x,y) for x in range(W) for y in range(H) if v(x,y) in m)
        out['solution']=sorted(S); out['still_life']=isl(S); out['components']=len(comps(S))
        print(show(S))
    print(json.dumps(out))
