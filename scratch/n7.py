import mpmath as mp, itertools, random, sys
sys.path.insert(0,'.')
from d6 import kern, genpos_min
mp.mp.dps=50
cx=[mp.mpc(3,-6),mp.mpc(6,-3),mp.mpc(1,2),mp.mpc(-2,-1),mp.mpc(0,-4),mp.mpc(4,0)]
random.seed(7)
for trial in range(3):
    c=cx+[mp.mpc(random.uniform(-3,3),random.uniform(-3,3))]
    print('genpos min',mp.nstr(genpos_min(c),4))
    pts=[]
    for i in range(7):
        sub=[c[k] for k in range(7) if k!=i]; P,Q=kern(sub)
        if abs(P[3])<1e-30: print(' omit',i,': level-6 point at infinity'); continue
        pts.append(-Q[2]/P[3])
    p0=pts[0]; v=pts[1]-p0
    print(' finite level-6 points:',len(pts),' collinearity resid',mp.nstr(max(abs(mp.im((p-p0)/v)) for p in pts),4))
    P,Q=kern(c); print(' level-7 P0 (zz̄ coeff):',mp.nstr(abs(P[0]),4))
