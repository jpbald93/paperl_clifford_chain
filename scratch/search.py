import sympy as sp, itertools, sys, random
sys.path.insert(0,'.')
from exact import kern, genpos, Q, cj, I
random.seed(int(sys.argv[1])); R=int(sys.argv[2]); best=None
def h(z):
    z=sp.nsimplify(z); r,i=sp.re(z),sp.im(z); return max(abs(sp.fraction(r)[0]),abs(sp.fraction(r)[1]),abs(sp.fraction(i)[0]),abs(sp.fraction(i)[1]))
for trial in range(int(sys.argv[3])):
    c=[sp.Integer(random.randint(-R,R))+I*random.randint(-R,R) for _ in range(6)]
    if len(set(c))<6 or 0 in c: continue
    try:
        P,Qq=kern(c)
        if P[3]==0: continue
        Z=Q(-Qq[2]/P[3])
        if Z==0: continue
        Pw=Q(1/cj(Z))
        c2=[Q(ck/(1-2*sp.re(cj(ck)*Pw))) for ck in c]
    except Exception as e: continue
    H=max(h(x) for x in c2)
    if best is None or H<best[0]:
        if genpos(c2):
            best=(H,c,c2); print(H,c2,flush=True)
