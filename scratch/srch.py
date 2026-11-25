import sys,random,math
sys.path.insert(0,'.')
from gq import *
from fractions import Fraction as F
def lcm(a,b): return a*b//math.gcd(a,b)
def height(cs):
    L=1
    for z in cs: L=lcm(L,lcm(z.r.denominator,z.i.denominator))
    ints=[int(v*L) for z in cs for v in (z.r,z.i)]
    g=0
    for v in ints: g=math.gcd(g,v)
    ints=[v//g for v in ints]; return max(abs(v) for v in ints), ints
random.seed(int(sys.argv[1])); R=int(sys.argv[2]); best=10**30
for trial in range(int(sys.argv[3])):
    c=[G(random.randint(-R,R),random.randint(-R,R)) for _ in range(6)]
    if len(set(c))<6 or any(z.iszero() for z in c): continue
    try:
        P,Q=kern(c)
        if P[3].iszero(): continue
        Z=-Q[2]/P[3]
        if Z.iszero(): continue
        Pw=G(1)/Z.conj()
        c2=[]
        for ck in c:
            den=1-2*(ck.conj()*Pw).r
            if den==0: raise ZeroDivisionError
            c2.append(ck/G(den))
    except ZeroDivisionError: continue
    H,ints=height(c2)
    if H<best and genpos(c2):
        P2,Q2=kern(c2); assert P2[3].iszero()
        best=H; print(H,ints,flush=True)
