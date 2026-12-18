# Independent verification (pure Python, no numpy) of the 7x14 p2 phoenix agar of density 2/7.
A = """.......
..OO.OO
.......
O.OO..O
.......
O..OO.O
.......
OO.OO..
.......
OO..OO.
.......
.OO.OO.
.......
.OO..OO"""
A2 = """.......
.O.OO.O
.......
OO.O.O.
.......
O.O.OO.
.......
.OO.O.O
.......
.O.O.OO
.......
O.OO.O.
.......
O.O.O.O"""
def parse(s):
    rows=s.split('\n'); return [[1 if c=='O' else 0 for c in r] for r in rows]
def step(g):
    H=len(g); W=len(g[0]); out=[[0]*W for _ in range(H)]
    for y in range(H):
        for x in range(W):
            n=sum(g[(y+j)%H][(x+i)%W] for j in (-1,0,1) for i in (-1,0,1) if (i,j)!=(0,0))
            out[y][x]=1 if (n==3 or (g[y][x] and n==2)) else 0
    return out
for name,S in (('agar1',A),('agar2',A2)):
    a=parse(S); b=step(a); c=step(b)
    H=len(a); W=len(a[0])
    pop=sum(map(sum,a))
    overlap=sum(a[y][x]&b[y][x] for y in range(H) for x in range(W))
    overlap2=sum(b[y][x]&c[y][x] for y in range(H) for x in range(W))
    # is it venetian blinds? VB: all rows equal with period-4 ..OO pattern, or all columns equal likewise
    def vb(g):
        for gg in (g, [list(col) for col in zip(*g)]):
            if all(r==gg[0] for r in gg):
                r=gg[0]; n=len(r)
                if n%4==0 and any(all(r[(x+s)%n]==(1 if x%4 in (0,1) else 0) for x in range(n)) for s in range(4)):
                    return True
        return False
    print(name, f'{W}x{H}', 'population', pop, 'density', f'{pop}/{W*H}', pop/(W*H),
          'A&B overlap', overlap, 'B&C overlap', overlap2, 'period 2 (C==A)', c==a, 'B != A', b!=a,
          'venetian blinds:', vb(a))
    for r in b: print(''.join('.O'[v] for v in r))
    print()
