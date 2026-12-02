import pickle,collections,sys
sys.path.insert(0,".")
import plan10 as P
N=pickle.load(open("graph.pkl","rb")); R=pickle.load(open("result_p10.pkl","rb")); D=pickle.load(open("dinfo.pkl","rb"))
mod,succ=N["mod"],N["succ"]; T=R["T"]
order=[t for t,_,_ in P.ORDER]; idx={t:i for i,t in enumerate(order)}; lay={t:l for t,l,_,_ in P.TOP}; nm={t:n for t,_,_,n in P.TOP}
isD=lambda n: n in D["usesD"] or n in D["takesD"]
lib=collections.Counter(); new=collections.Counter(); dn=collections.Counter()
for n in mod:
    (lib if mod[n].startswith("Lib") else new)[T[n]]+=1
    if isD(n): dn[T[n]]+=1
users=collections.defaultdict(collections.Counter); uses=collections.defaultdict(collections.Counter)
for u in mod:
    for v in succ[u]:
        if T[u]!=T[v]: users[T[v]][T[u]]+=1; uses[T[u]][T[v]]+=1
A=collections.Counter(T[u] for u,v in R["A"])
print("## 層と主題")
print("| 層 | 番号 | 主題 | Lib 宣言 | New 宣言 | D を使う宣言 | (ア) 辺 | すぐ上の使い手（辺） |")
print("|---|---|---|---:|---:|---:|---:|---|")
for t in order:
    up=sorted([x for x in users[t] if idx[x]>idx[t]], key=lambda x:-users[t][x])[:4]
    print(f"| {P.LAYER[lay[t]]} | {P.NUM[t]} | {nm[t]} | {lib[t]} | {new[t]} | {dn[t]} | {A[t]} | {'、'.join(f'{P.NUM[x]}（{users[t][x]}）' for x in up)} |")
print("計", sum(lib.values()), sum(new.values()), sum(dn.values()))
# 層ごと
L=collections.defaultdict(lambda:[0,0,0])
for t in order: L[lay[t]][0]+=lib[t]; L[lay[t]][1]+=new[t]; L[lay[t]][2]+=dn[t]
for l,(a,b,c) in L.items(): print(P.LAYER[l], a,b,c)
print("## 鍵の定理")
upper=lambda x: lay[x] in "LH"
for t in ["F17","F18","F18b","K21"]:
    ex=collections.Counter(); exu=collections.defaultdict(collections.Counter)
    for u in mod:
        if upper(T[u]):
            for v in succ[u]:
                if T[v]==t: ex[v]+=1; exu[v][T[u]]+=1
    print(f"### {nm[t]}  Lib {lib[t]} New {new[t]} D {dn[t]}  出口の宣言 {len(ex)}  出口への辺 {sum(ex.values())}")
    for v,c in ex.most_common(6): print(f"   {v} [{mod[v]}] {c} {dict(exu[v])}")
    print("   使う下の主題:", "、".join(f"{P.NUM[x]} {nm[x]}（{uses[t][x]}）" for x in sorted(uses[t], key=lambda x:-uses[t][x]) if idx[x]<idx[t]))
    print("   上への使い手:", dict(users[t]))
