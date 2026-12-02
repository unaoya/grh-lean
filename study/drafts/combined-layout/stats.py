import sys, os, pickle, collections, importlib
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
P=importlib.import_module(sys.argv[1] if len(sys.argv)>1 else "plan6")
G=pickle.load(open("graph.pkl","rb")); R=pickle.load(open("result_"+(sys.argv[1] if len(sys.argv)>1 else "plan6")+".pkl","rb")); D=pickle.load(open("dinfo.pkl","rb"))
mod,succ=G["mod"],G["succ"]; T,F=R["T"],R["F"]
order=[t for t,_,_ in P.ORDER]; name={t:(l,n) for t,l,n in P.ORDER}; idx={t:i for i,t in enumerate(order)}
num={"A1":"1","A2":"2","A3":"3","B4":"4","B5":"5","B6":"6","B7":"7","C8":"8","C9":"9","C11":"10","C10":"11","D12":"12","D13":"13","D14":"14","D15":"15","E16a":"16a","E16b":"16b","E16d":"16c","E16e":"16d","E16f":"16e","F17":"17","F18":"18","F18b":"18b","G19":"19","G20":"20","G21":"21","H22":"22","H23":"23","H24":"24","H25":"25"}
lib=collections.Counter(); new=collections.Counter(); dn=collections.Counter()
for n in mod:
    (lib if mod[n].startswith("Lib") else new)[T[n]]+=1
    if n in D["usesD"] or n in D["takesD"]: dn[T[n]]+=1
users=collections.defaultdict(collections.Counter)
for u in mod:
    for v in succ[u]:
        if T[u]!=T[v]: users[T[v]][T[u]]+=1
A=R["A"]
aby=collections.Counter(T[u] for u,v in A); adec=collections.defaultdict(set)
for u,v in A: adec[T[u]].add(u)
print("| 番号 | 層 | 主題 | Lib 宣言 | New 宣言 | D を使う宣言 | (ア) 辺 | すぐ上の使い手（辺の多い順、上位） | 使い手の主題の数 |")
for t in order:
    us=users[t]
    nb=[x for x in us if idx[x]>idx[t]]
    top=sorted(nb, key=lambda x:-us[x])[:4]
    print(f"| {num[t]} | {name[t][0]} | {name[t][1]} | {lib[t]} | {new[t]} | {dn[t]} | {aby[t]}（{len(adec[t])} 宣言） | {'、'.join(f'{num[x]}（{us[x]}）' for x in top)} | {len(nb)} |")
print(sum(lib.values()), sum(new.values()))
# (ア) by target kind
k=collections.Counter()
for u,v in A:
    kind = "Setting（D・大きさ）" if mod[v].startswith("New.Setting") else mod[v].split(".")[1]+":"+T[v]
    k[(T[u],kind)]+=1
for x,c in sorted(k.items(), key=lambda x:(idx[x[0][0]],x[0][1])): print(num[x[0]], x, c)
pickle.dump(dict(num=num,name=name), open("names.pkl","wb"))
