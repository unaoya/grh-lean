"""格子（grid）の言葉が、どこまで広がっているかを数える（「格子は、まとめる所だけ」の進み具合を見る道具）。

使い方：grid_spread.py <宣言の表のフォルダ> <出力のフォルダ>
  <宣言の表のフォルダ>：decls.decls.tsv・decls.deps.tsv の在る所（印の tables/、または dump_decls.lean の出力）。
出すもの：型（主張）に格子の定義が現れる宣言の数（層・主題・フォルダごと）と、その一覧。証明の中でだけ使う宣言の数。
数え方：格子の核＝AutomorphicTheory.ThetaLift.Grid の下の、定理でない宣言と、名前で挙げたもの（下の named）。
  格子から作った定義＝型の依存が核に届く、定理でない宣言（定義の型の閉包）。
読むだけの道具。ソースも成果物も書き換えない。
"""
import sys,re,collections,os
T,OUT=sys.argv[1],sys.argv[2]
aux=re.compile(r'(_proof|\.match_\d|\._|\.eq_\d|\.induct|\.rec$|\.casesOn|\.noConfusion|sizeOf|\.brecOn|\.below|\.recOn|\.ibelow|\.binductionOn|\.eq_def|_sunfold|_unfold|\.injEq|\.inj$|\.ext_iff|\.mk\.)')
D={}
for i,l in enumerate(open(f'{T}/decls.decls.tsv')):
    if i==0: continue
    f=l.rstrip('\n').split('\t'); D[f[0]]=dict(mod=f[1],kind=f[2],inst=f[3],prop=f[4],line=int(f[5]),end=int(f[6]),internal=f[7],private=f[8])
TD={};VD={}
for i,l in enumerate(open(f'{T}/decls.deps.tsv')):
    if i==0: continue
    f=l.rstrip('\n').split('\t')
    TD[f[0]]=set(f[1].split()) if len(f)>1 and f[1] else set()
    VD[f[0]]=set(f[2].split()) if len(f)>2 and f[2] else set()
named=set("""DiscreteSeries.GridNodeIndex DiscreteSeries.gridSignsAt DiscreteSeries.gridParamAt DiscreteSeries.gridIndexNumberAt DiscreteSeries.gridBlockEquivAt DiscreteSeries.gridBaseNumber DiscreteSeries.gridSignsOnBlocks DiscreteSeries.gridParameterOnBlocks DiscreteSeries.gridWeightAt DiscreteSeries.gridDiagonalEquivAt DiscreteSeries.orderedGridDiagonalMatching DiscreteSeries.orderedGridSubdiagonalMatching New.Data.gridBlocks
MatrixAlgebra.Exchange.IsTriangle ThetaLift.Exchange.IsEdgeFamily ThetaLift.gridLiftChar ThetaLift.HasGridTameCharacters ThetaLift.gridNodeResidueLevelIndex ThetaLift.GridPath.formMap ThetaLift.TwoGridPath.periodSum""".split())
def isgridmod(m): return m.startswith('AutomorphicTheory.ThetaLift.Grid.')
core=set()
for n,d in D.items():
    if d['kind']=='thm' or aux.search(n): continue
    if isgridmod(d['mod']) or n in named: core.add(n)
# Names in other places matching grid words (defs)
pat=re.compile(r'([Gg]rid|TwoGridPath|GridCorner|FirstPath|LastPath|DiagonalTurn|IsTriangle|Triangle)')
excl=re.compile(r'^(GoodTwists|PoincareMap|NumberFields\.squareCorner|DiscreteSeries\.toCorner|ThetaLift\.IsInCornerBlock)')
for n,d in D.items():
    if d['kind']=='thm' or aux.search(n) or excl.match(n): continue
    if pat.search(n.split('.')[-1]) or re.search(r'\.(GridCorner|TwoGridPath|GridPath)\.',n): core.add(n)
# closure: non-thm decls whose type deps hit grid
grid=set(core)
changed=True
while changed:
    changed=False
    for n,d in D.items():
        if n in grid or d['kind']=='thm' or aux.search(n) or d['prop']=='1': continue
        if TD.get(n,set())&grid: grid.add(n); changed=True
derived=grid-core
def layer(m): return m.split('.')[0]
def sub(m,k=3): return '.'.join(m.split('.')[:k])
rows=[]
for n,d in D.items():
    if (aux.search(n) and not n.startswith("_private")) or ".match_" in n or "proof_" in n: continue
    if d['kind']=='thm' or d['prop']=='1':
        t=TD.get(n,set())&grid; v=VD.get(n,set())&grid
        cls='type' if t else ('proof' if v else None)
        if cls: rows.append((cls,n,d['mod'],d['line'],d['end']-d['line']+1,' '.join(sorted(t))[:300]))
os.makedirs(OUT,exist_ok=True)
with open(f'{OUT}/grid_core.tsv','w') as f:
    for n in sorted(core): f.write(f"{D[n]['kind']}\t{n}\t{D[n]['mod']}\n")
with open(f'{OUT}/grid_derived.tsv','w') as f:
    for n in sorted(derived): f.write(f"{D[n]['kind']}\t{n}\t{D[n]['mod']}\t{' '.join(sorted(TD[n]&grid))[:200]}\n")
with open(f'{OUT}/grid_thms.tsv','w') as f:
    for r in sorted(rows,key=lambda r:(r[2],r[3])): f.write('\t'.join(map(str,r))+'\n')
print('core',len(core),'derived',len(derived))
c=collections.Counter((r[0]) for r in rows); print(c)
for k in (1,2,3):
    cc=collections.Counter((sub(r[2],k),r[0]) for r in rows)
    keys=sorted({a for a,_ in cc})
    print(f'--- depth {k}')
    for a in keys: print(f'{a}\t{cc[(a,"type")]}\t{cc[(a,"proof")]}')

# ---- tiers: W = arrangement (nodes, paths, tuples over all edges, triangles), I = index formulas, S = one-step objects
S_names=set("""ThetaLift.Exchange.IsEdgeFamily ThetaLift.gridLiftChar ThetaLift.gridLiftCharOn ThetaLift.gridLiftTamePart DiscreteSeries.gridWeightAt ThetaLift.HasGridTameCharacters ThetaLift.reducedPointDatum ThetaLift.liftSourceDetExp ThetaLift.edgeVacuumScale ThetaLift.triangleLevelFactor ThetaLift.liftDenominator ThetaLift.lastPathLiftCoeff ThetaLift.lowerChainPairingFactor ThetaLift.firstPathLevelFactor ThetaLift.firstPathIntegralFactor ThetaLift.lastPathProportionalFactor ThetaLift.IsSumOfRootsOfUnity""".split())
I_pat=re.compile(r'(GridNodeIndex|gridSignsAt|gridParamAt|gridBlockEquivAt|gridIndexNumberAt|gridBaseNumber|gridSignsOnBlocks|gridParameterOnBlocks|gridDiagonalEquivAt|GridDiagonalMatching|GridSubdiagonalMatching|gridSquareEquivAt|gridBlocks|gridCentres)')
def tier(n):
    if n in S_names: return 'S'
    if I_pat.search(n) and not n.startswith('New.Data'): return 'I'
    return 'W'
rank={'S':0,'I':1,'W':2}
T2={n:tier(n) for n in core}
for n in derived: T2[n]='W'
rows2=[]
for r in rows:
    if r[0]!='type': continue
    ts={T2[x] for x in TD[r[1]]&grid}
    t=max(ts,key=lambda x:rank[x])
    rows2.append((t,)+r[1:])
with open(f'{OUT}/grid_thms_tier.tsv','w') as f:
    for r in sorted(rows2,key=lambda r:(r[2],r[3])): f.write('\t'.join(map(str,r))+'\n')
print('tiers',collections.Counter(r[0] for r in rows2))
for k in (2,3):
    cc=collections.Counter((sub(r[2],k),r[0]) for r in rows2)
    print(f'--- tier depth {k}  W I S')
    for a in sorted({a for a,_ in cc}): print(f'{a}\t{cc[(a,"W")]}\t{cc[(a,"I")]}\t{cc[(a,"S")]}')
