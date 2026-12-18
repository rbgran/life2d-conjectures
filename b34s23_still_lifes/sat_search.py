import sys, json, time
from pysat.solvers import Cadical195
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

N8=[(dx,dy) for dx in(-1,0,1) for dy in(-1,0,1) if (dx,dy)!=(0,0)]

def known():
    pats={'block':[(0,0),(1,0),(0,1),(1,1)],
      'boat':[(0,0),(1,0),(0,1),(2,1),(1,2)],
      'ship':[(0,0),(1,0),(0,1),(2,1),(1,2),(2,2)],
      'beehive':[(1,0),(2,0),(0,1),(3,1),(1,2),(2,2)],
      'longship':[(0,0),(1,0),(0,1),(2,1),(1,2),(3,2),(2,3),(3,3)]}
    out=[]
    for name,P in pats.items():
        for f in range(8):
            T=[]
            for x,y in P:
                if f&1: x=-x
                if f&2: y=-y
                if f&4: x,y=y,x
                T.append((x,y))
            mx=min(a for a,b in T);my=min(b for a,b in T)
            T=frozenset((a-mx,b-my) for a,b in T)
            if T not in [o[1] for o in out]: out.append((name,T))
    return out

def search(W,H,limit=1000,exclude_known=True,connected_seed=True):
    pool=IDPool()
    def v(x,y):
        if x<0 or y<0 or x>=W or y>=H: return None
        return pool.id(('c',x,y))
    s=Cadical195()
    # helper: count vars
    def cnt_lits(x,y):
        return [v(x+dx,y+dy) for dx,dy in N8 if v(x+dx,y+dy) is not None]
    # cells in box and one-cell halo
    for x in range(-1,W+1):
        for y in range(-1,H+1):
            lits=cnt_lits(x,y)
            c=v(x,y)
            if c is None:
                # halo dead: count <=2 (can't be >=5 since only <=3 neighbours in box... actually corner halo has <=1)
                if len(lits)>=3:
                    enc=CardEnc.atmost(lits,2,vpool=pool,encoding=EncType.seqcounter)
                    s.append_formula(enc.clauses)
                continue
            n=len(lits)
            # live -> count in {2,3}: count>=2 and count<=3
            for enc_ in [CardEnc.atleast(lits,2,vpool=pool,encoding=EncType.seqcounter)]:
                for cl in enc_.clauses: s.add_clause([-c]+cl)
            for enc_ in [CardEnc.atmost(lits,3,vpool=pool,encoding=EncType.seqcounter)]:
                for cl in enc_.clauses: s.add_clause([-c]+cl)
            # dead -> not (count==3 or count==4): i.e. count<=2 or count>=5
            # encode: dead -> (count<=2) or (count>=5)
            a=pool.id(('le2',x,y)); b=pool.id(('ge5',x,y))
            s.add_clause([c,a,b])
            enc=CardEnc.atmost(lits,2,vpool=pool,encoding=EncType.seqcounter)
            for cl in enc.clauses: s.add_clause([-a]+cl)
            if n>=5:
                enc=CardEnc.atleast(lits,5,vpool=pool,encoding=EncType.seqcounter)
                for cl in enc.clauses: s.add_clause([-b]+cl)
            else:
                s.add_clause([-b])
    # touch all four borders
    s.add_clause([v(0,y) for y in range(H)])
    s.add_clause([v(W-1,y) for y in range(H)])
    s.add_clause([v(x,0) for x in range(W)])
    s.add_clause([v(x,H-1) for x in range(W)])
    if exclude_known:
        K=known()
        allcells=[(x,y) for x in range(W) for y in range(H)]
        for name,T in K:
            bw=max(a for a,b in T)+1; bh=max(b for a,b in T)+1
            for ox in range(W-bw+1):
                for oy in range(H-bh+1):
                    placed=set((a+ox,b+oy) for a,b in T)
                    # forbid S == placed
                    s.add_clause([(-v(x,y) if (x,y) in placed else v(x,y)) for x,y in allcells])
    sols=[]
    t0=time.time()
    while len(sols)<limit and s.solve():
        m=set(l for l in s.get_model() if l>0)
        S=frozenset((x,y) for x in range(W) for y in range(H) if v(x,y) in m)
        sols.append(S)
        s.add_clause([-v(x,y) if (x,y) in S else v(x,y) for x in range(W) for y in range(H)])
    return sols, time.time()-t0

if __name__=='__main__':
    W,H=int(sys.argv[1]),int(sys.argv[2])
    sols,dt=search(W,H,limit=int(sys.argv[3]) if len(sys.argv)>3 else 1000)
    print(W,H,'solutions',len(sols),'time %.2f'%dt)
    for S in sols[:50]:
        print(len(S),sorted(S))
