import plan7 as _p7
ORDER=_p7.ORDER
R=[]
def r(t, sub, *pats):
    for p in pats: R.append((p, t, sub))
r("H22","jet の鋭さの当てはめ（NT から）", r"^New\.NumberTheory\.Size\.NearPairs$")
r("E16e","持ち上げの D の層（核の大きさ）", r"^New\.ThetaLift\.Kernels\.(DefiniteKernelScale|DefiniteKernelSize)$")
R += _p7.R
EFIX=_p7.EFIX; EXTRA=_p7.EXTRA
