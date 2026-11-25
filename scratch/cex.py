import sympy as sp, itertools, sys
sys.path.insert(0,'.')
from exact import kern, genpos, Q, cj, I, second, miquel
R=sp.Rational
c2=[R(-3844889,9972703)-R(11534667,9972703)*I, -R(11534667,789061)*I, R(-3844889,738275)-R(7689778,738275)*I, R(-11534667,11415781)-R(7689778,11415781)*I, R(-7689778,2232139)-R(7689778,2232139)*I, R(3844889,302649)-R(3844889,907947)*I]
print('GenPosN exact:',genpos(c2))
P,Qq=kern(c2); print('P3 (Clifford point denominator):',P[3],' Q2:',Qq[2]!=0)
def circ(p,q,r):
    # circle through p,q,r: centre o (exact), check noncollinear
    D=Q(sp.im(cj(q-p)*(r-p)))
    assert D!=0
    x,y=sp.symbols('x y',real=True); o=x+I*y
    sol=sp.solve([sp.expand(abs(p-o)**2-abs(q-o)**2), sp.expand(abs(p-o)**2-abs(r-o)**2)],[x,y])
    o=sol[x]+I*sol[y]; return (o, sp.nsimplify(sp.expand(abs(p-o)**2)))
def on(C,z): return sp.simplify(sp.expand(abs(z-C[0])**2)-C[1])==0
ok=True
for S in itertools.combinations(range(6),4):
    cs=[c2[k] for k in S]; M=miquel(cs)
    G={T:circ(*[second(cs[a],cs[b]) for a,b in itertools.combinations(T,2)]) for T in itertools.combinations(range(4),3)}
    assert all(on(G[T],M) for T in G)
    # second common point of G012 and G013 is P01; check P01 not on G023 (else 4 circles could share 2 points)
    P01=second(cs[0],cs[1])
    extra = P01!=M and on(G[(0,2,3)],P01) and on(G[(1,2,3)],P01)
    if extra or P01==M: ok=False; print('non-unique level4?',S)
print('level-4 points unique:',ok)
lines=[]
for i in range(6):
    sub=[c2[k] for k in range(6) if k!=i]
    pts=[miquel([sub[k] for k in T]) for T in itertools.combinations(range(5),4)]
    d=[Q(p-pts[0]) for p in pts]
    print('sub',i,'distinct pts:',len(set(pts)),' collinear:',all(Q(sp.im(x*cj(d[1])))==0 for x in d))
    lines.append((pts[0],d[1]))
# common point of the six lines?
(p,v),(q,w)=lines[0],lines[1]
s,t=sp.symbols('s t',real=True)
sol=sp.solve([sp.re(sp.expand(p+s*v-q-t*w)),sp.im(sp.expand(p+s*v-q-t*w))],[s,t])
X=Q(p+sol[s]*v); print('L0∩L1 =',X)
for i in range(2,6):
    p,v=lines[i]; print(' X on L%d:'%i, Q(sp.im((X-p)*cj(v)))==0)
