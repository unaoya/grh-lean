import sys, csv, re, pickle, collections, json, os, importlib
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
planmod = sys.argv[1] if len(sys.argv)>1 else "plan"
P = importlib.import_module(planmod)
G = pickle.load(open("graph.pkl","rb")); D = pickle.load(open("dinfo.pkl","rb"))
mod, succ, kind = G["mod"], G["succ"], G["kind"]
dset, usesD, takesD = D["dset"], D["usesD"], D["takesD"]
order = [t for t,_,_ in P.ORDER]; idx = {t:i for i,t in enumerate(order)}
rules = [(re.compile(p), t, s) for p,t,s in P.R]
mt = {}
for m in set(mod.values()):
    for rx,t,s in rules:
        if rx.search(m): mt[m]=(t,s); break
    else: mt[m]=None
miss = sorted(m for m,v in mt.items() if v is None)
if miss: print("規則の無いモジュール", miss); 
T = {n: mt[mod[n]][0] for n in mod}; F = {n: mod[n] for n in mod}; SUB={n: mt[mod[n]][1] for n in mod}
# 上書き
DR = "/Users/sugakubunka/LEAN_Projects/grh-lean/study/drafts/"
def load(path, fn, tag):
    out=[]
    for r in csv.DictReader(open(DR+path, encoding="utf-8"), delimiter="\t"):
        n=r["宣言名"].strip(); 
        n = n if n in mod else ("New."+n if "New."+n in mod else None)
        if n is None: print("無い", path, r["宣言名"]); continue
        dest = fn(r["行き先のまとまり"].strip(), (r.get("行き先のファイル名の案") or "").strip().replace("/",".").removesuffix(".lean"), n)
        if dest is None: continue
        t, f = dest
        out.append((n, t, f or mod[n], tag))
    return out
def galois(k,f,n):
    if k=="H90": return ("B4", f)
    if k=="CohBase": return ("G20", f)
    if "AdelicTorsion" in f: return ("B4", f)
    if "NumberedRoots" in f: return ("D12", f)
    if "Unitary.Hilbert90" in f: return ("C9", f)
    if n.startswith("New.AutChar") or n.startswith("New.WeilData"): return ("B5", f)
    if n=="New.torsionClass_induction": return ("B4","Lib.Adelic.AdelicTorsion")
    if k=="LibLow": return ("A1" if "Variety" in n else "B4", f)
    return None
def general5(k,f,n): return ("B5",f) if k=="CF" else ("G21",f)
GC = {"G5":"A1","B0":"A1","G7":"A1","G6":"A2","C1":"B4","C2":"B5"}
def general4(k,f,n):
    if "HolomorphicIntegrals" in f: return ("A2",f)
    return (GC[k],f)
AC = {"数体のアデール":"B4","基礎":"A2","ヴェイユ表現":"D13"}
def auto3(k,f,n):
    if k=="一般の代数と測度": return ("A1",f)
    return (AC[k],f)
SN = {"NT.LevelN":"E16","NT.Places":"B6","NT.Sizes":"H24","Set.Sizes":"H24"}
def sn(k,f,n):
    if k=="Upper": return ("E16b","NumberTheory.Twists.LiftCharacters") if "ThetaLift" in f else ("D14",f)
    return (SN[k], f)
YD = {"YD.General":"C10","YD.Params":"C11","YD.FiniteGL":"C8","YD.Indices":"E16"}
def yd(k,f,n):
    if k=="Upper": return ("E16", f)   # chosenGL・e₀ の系 → AF の D の層
    t=YD[k]
    if t=="C10" and ("BlockIndex" in f or "Signs" in f or "Arithmetic" in f): t="C11"
    if "ColumnCounts" in f: t="C10"
    return (t,f)
OV = []
OV += load("lib-layout/galois/split2.tsv", galois, "galois")
OV += load("lib-layout/general/split5.tsv", general5, "general5")
OV += load("lib-layout/general/split_clusters4.tsv", general4, "general4")
OV += load("lib-layout/automorphic/split3.tsv", auto3, "auto3")
OV += load("bottom-layout/setting-numbertheory/split-sn-out.tsv", sn, "sn")
OV += load("bottom-layout/youngdiagram/split-yd.tsv", yd, "yd")
for n,t,f,tag in getattr(P, "EXTRA", []):
    n = n if n in mod else "New."+n
    assert n in mod, n
    OV.append((n,t,f or mod[n],tag))
seen = {}
for n,t,f,tag in OV:
    if hasattr(P,'EFIX'): n,t,f,tag = P.EFIX(n,t,f,tag)
    if n in seen and seen[n][0]!=t: print("食い違い", n, seen[n], (t,tag))
    if hasattr(P,'EFIX'): n,t,f,tag = P.EFIX(n,t,f,tag)
    seen[n]=(t,tag); T[n]=t; F[n]=f; SUB[n]="上書き:"+tag
# import の届き
imp={}
for line in open("/Users/sugakubunka/LEAN_Projects/grh-lean/study/data/grh-snapshot/decls.modules.tsv"):
    m,_,rest=line.rstrip("\n").partition("\t"); imp[m]=rest.split()
memo={}
def reach(m):
    if m not in memo:
        s={m}; st=[m]
        while st:
            for y in imp.get(st.pop(),()):
                if y not in s: s.add(y); st.append(y)
        memo[m]=s
    return memo[m]
SETD = lambda v: mod[v].startswith("New.Setting.") and T[v]=="H24"
def isA(v):
    if SETD(v): return True
    if mod[v].startswith(("New.NumberTheory","New.YoungDiagram")) and (v in usesD or v in takesD): return True
    return False
back=[]; fake=0
for u in mod:
    for v in succ[u]:
        if idx[T[v]]>idx[T[u]]:
            if mod[v] not in reach(mod[u]): fake+=1; continue
            back.append((u,v))
A=[e for e in back if isA(e[1])]; I=[e for e in back if not isA(e[1])]
print("逆向きの辺（宣言の対）", len(back), " (ア)", len(A), " (イ)", len(I), " 見かけ", fake)
pa=collections.Counter((T[u],T[v]) for u,v in A)
pi=collections.Counter((T[u],T[v]) for u,v in I)
print("(ア) 主題の対"); [print("  ",k,c) for k,c in sorted(pa.items(), key=lambda x:(idx[x[0][0]],idx[x[0][1]]))]
print("(イ) 主題の対")
for k,c in sorted(pi.items(), key=lambda x:(idx[x[0][0]],idx[x[0][1]])):
    ex=[(u,v) for u,v in I if (T[u],T[v])==k]
    vs=collections.Counter(v for u,v in ex).most_common(4)
    print("  ",k,c, "使う側の宣言",len({u for u,v in ex}), "使われる側",len({v for u,v in ex}), " 代表:", "; ".join(f"{v.removeprefix('New.')}[{mod[v].removeprefix('New.')}]({x})" for v,x in vs))
    us=collections.Counter(mod[u] for u,v in ex).most_common(3); print("       使う側のファイル:", us)
# 輪
fs=collections.defaultdict(set)
for u in mod:
    for v in succ[u]:
        if F[u]!=F[v] and mod[v] in reach(mod[u]): fs[F[u]].add(F[v])
sys.setrecursionlimit(100000)
index={}; low={}; on=set(); st=[]; res=[]; c=[0]
def sc(v):
    index[v]=low[v]=c[0]; c[0]+=1; st.append(v); on.add(v)
    for w in fs.get(v,()):
        if w not in index: sc(w); low[v]=min(low[v],low[w])
        elif w in on: low[v]=min(low[v],index[w])
    if low[v]==index[v]:
        comp=[]
        while True:
            w=st.pop(); on.discard(w); comp.append(w)
            if w==v: break
        if len(comp)>1: res.append(comp)
for v in sorted(set(F.values())):
    if v not in index: sc(v)
print("ファイルの輪", len(res)); [print("  ", sorted(x)) for x in res]
pickle.dump(dict(T=T,F=F,SUB=SUB,back=back,A=A,I=I,mt=mt,OV=OV), open(f"result_{planmod}.pkl","wb"))
