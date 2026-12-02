"""いまの版で、付け替えた行き先を検査する。
使い方：python3 -P -s -B check2.py <層の案のモジュール> <出力名>
層の案のモジュールは ORDER（(番号, 層, 主題) の列）と、任意で RETOPIC(T, mod) -> 宣言ごとの行き先の書き換え を持つ。"""
import sys, os, pickle, collections, importlib
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
P=importlib.import_module(sys.argv[1]); out=sys.argv[2]
from fill import FILL, LANE
G=pickle.load(open("graph.pkl","rb")); D=pickle.load(open("dinfo.pkl","rb")); C=pickle.load(open("carry.pkl","rb"))
mod,succ=G["mod"],G["succ"]; usesD,takesD=D["usesD"],D["takesD"]
T=dict(C["T"])
for n in mod:
    if T[n] is None: T[n]=FILL[mod[n]]
    if mod[n] in LANE: T[n]=LANE[mod[n]]
O=pickle.load(open("../map/graph.pkl","rb")); RO=pickle.load(open("../map/result_plan8.pkl","rb"))
F={}
for n in mod:
    o=C["src"].get(n)
    F[n]= RO["F"][o] if (C["why"][n].startswith("上書き") and o) else mod[n]
for n in mod:
    if mod[n] in LANE or F[n].split(".")[-1]==mod[n].split(".")[-1]: F[n]=mod[n]   # レーンがもう動かしたもの
if hasattr(P,"RETOPIC"): T=P.RETOPIC(T, mod, F)
order=[t for t,_,_ in P.ORDER]; idx={t:i for i,t in enumerate(order)}
miss={T[n] for n in mod}-set(order)
assert not miss, miss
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
DLAYER=getattr(P,"DTOPICS",{"H24"})
def isA(v):
    if mod[v].startswith("New.Setting.") and T[v] in DLAYER: return True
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
pi=collections.Counter((T[u],T[v]) for u,v in I)
print("(イ) 主題の対")
for k,c in sorted(pi.items(), key=lambda x:(idx[x[0][0]],idx[x[0][1]])):
    ex=[(u,v) for u,v in I if (T[u],T[v])==k]
    vs=collections.Counter(v for u,v in ex).most_common(5)
    print("  ",k,c, "使う側",len({u for u,v in ex}), "使われる側",len({v for u,v in ex}), " 代表:", "; ".join(f"{v}[{mod[v]}]({x})" for v,x in vs))
    us=collections.Counter(mod[u] for u,v in ex).most_common(3); print("       使う側のファイル:", us)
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
pickle.dump(dict(T=T,F=F,back=back,A=A,I=I), open(f"result_{out}.pkl","wb"))
