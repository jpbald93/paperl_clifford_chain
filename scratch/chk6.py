import mpmath as mp, itertools, sys
sys.path.insert(0,'.')
from d6 import kern, genpos_min
mp.mp.dps=40
def second(c,d): return (mp.conj(c)*d-c*mp.conj(d))/(mp.conj(c)-mp.conj(d))
def lev4(c):  # miquel point via formula (line-picture interpolation), verified vs classical earlier
    P,Q=kern(c); return -Q[1]/P[2]
import re
def pc(s):
    m=re.match(r'([-+]?[0-9.e]+)([-+][0-9.e]+)j',s); return mp.mpc(mp.mpf(m.group(1)),mp.mpf(m.group(2)))
c=[pc(s) for s in sys.argv[1:]]
print('genpos',mp.nstr(genpos_min(c),5))
P,Q=kern(c); print('P3/|.|',mp.nstr(abs(P[3]),5), 'Q2', mp.nstr(abs(Q[2]),5))
lines=[]
for i in range(6):
    sub=[c[k] for k in range(6) if k!=i]
    pts=[lev4([sub[k] for k in S]) for S in itertools.combinations(range(5),4)]
    p0=pts[0]; v=pts[1]-p0
    res=max(abs(mp.im((p-p0)/v))*abs(v) for p in pts)
    Pp,Qq=kern(sub)
    print(i,'collinear resid',mp.nstr(res,5),' P0(level5)',mp.nstr(abs(Pp[0]),5),' distinct pts min dist',mp.nstr(min(abs(a-b) for a,b in itertools.combinations(pts,2)),5))
    lines.append((p0,v))
# pairwise intersections of the lines
def inter(L1,L2):
    (p,v),(q,w)=L1,L2
    # p+s v = q + t w
    A=mp.matrix([[mp.re(v),-mp.re(w)],[mp.im(v),-mp.im(w)]]); s=mp.lu_solve(A,mp.matrix([mp.re(q-p),mp.im(q-p)]))
    return p+s[0]*v
X=inter(lines[0],lines[1])
print('intersection of L0,L1',mp.nstr(X,10))
for i in range(2,6):
    p,v=lines[i]; print(' dist of X to L%d'%i, mp.nstr(abs(mp.im((X-p)/v))*abs(v),5))
