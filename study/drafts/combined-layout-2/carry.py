"""前の案（印 snap-20261202-13、plan8）の行き先を、いまの版の宣言に付け替える。
宣言の行き先：
  - 前の版の同じ宣言（名前が同じ／renamed.tsv／private は module を除いた名前）を引く。
  - 前の案で「上書き」（モジュールの規則と違う行き先）だった宣言で、モジュールが変わっていないもの → 前の行き先のまま（まだ動いていない移動）。
  - それ以外 → いまのモジュールの多数決の行き先（モジュールの多数決は、前の行き先が分かる宣言のうち、動いていない上書きを除いたもの）。
"""
import pickle, csv, collections, re, sys
O=pickle.load(open("../map/graph.pkl","rb")); R=pickle.load(open("../map/result_plan8.pkl","rb"))
N=pickle.load(open("graph.pkl","rb"))
mo, mn = O["mod"], N["mod"]; To, mto = R["T"], R["mt"]
ren={}
for r in csv.DictReader(open("/Users/sugakubunka/LEAN_Projects/grh-lean/grh-export/snapshots/snap-20261203-3/renamed.tsv"),delimiter="\t"):
    ren[r["new"]]=r["old"]
PRIV=re.compile(r"^_private\.(.+?)\.0\.(.*)$")
def pkey(n, modname):
    m=PRIV.match(n)
    if m and m.group(1)==modname: return m.group(2)
    return None
oldpriv=collections.defaultdict(list)
for n in mo:
    k=pkey(n, mo[n])
    if k: oldpriv[k].append(n)
src={}
for n in mn:
    if n in mo: src[n]=n
    elif ren.get(n) in mo: src[n]=ren[n]
    else:
        k=pkey(n, mn[n])
        if k and len(oldpriv.get(k,[]))==1: src[n]=oldpriv[k][0]
print("引けた", len(src), "引けない", len(mn)-len(src), file=sys.stderr)
def isov(o): return mto[mo[o]] is None or To[o]!=mto[mo[o]][0]
# 前のモジュールごとの「主な後継」（その宣言を一番多く受け取った今のモジュール）
succn=collections.defaultdict(collections.Counter)
for n,o in src.items(): succn[mo[o]][mn[n]]+=1
main={m:c.most_common(1)[0][0] for m,c in succn.items()}
def kept(n):
    o=src.get(n)
    return o is not None and isov(o) and main[mo[o]]==mn[n]
bym=collections.defaultdict(list)
for n in mn: bym[mn[n]].append(n)
modtopic={}; modnote={}
for m,ns in bym.items():
    c=collections.Counter()
    for n in ns:
        o=src.get(n)
        if o is None: continue
        if kept(n): continue
        c[To[o]]+=1
    if not c:
        for n in ns:
            o=src.get(n)
            if o: c[To[o]]+=1
    if c: modtopic[m]=c.most_common(1)[0][0]; modnote[m]="多数決"
    else: modtopic[m]=None
T={}; why={}
for n in mn:
    o=src.get(n)
    if kept(n):
        T[n]=To[o]; why[n]="上書き（前の案のまま。前のモジュールの主な後継にいる）"
    else:
        T[n]=modtopic[mn[n]]; why[n]="モジュール"
none=[m for m,t in modtopic.items() if t is None]
print("行き先が決まらないモジュール", none, file=sys.stderr)
pickle.dump(dict(T=T,why=why,modtopic=modtopic,src=src), open("carry.pkl","wb"))
# 前と比べて行き先が変わった宣言
ch=collections.Counter()
for n,o in src.items():
    if T[n]!=To[o]: ch[(To[o],T[n])]+=1
print("前と行き先が変わった宣言", sum(ch.values()), file=sys.stderr)
for k,c in ch.most_common(40): print(" ",k,c, file=sys.stderr)
