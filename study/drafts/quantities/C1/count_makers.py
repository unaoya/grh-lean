"""述語ごとに、主張に現れる宣言を「結論に現れる（作る）」「仮定だけに現れる（使う）」に分けて数える。読むだけ。
使い方：python3 -P -s count_makers.py <リポジトリの根> <版> <完全な名前> ..."""
import os, re, sys, collections
root, ed = sys.argv[1], sys.argv[2]
sys.path.insert(0, os.path.join(root, "study", "tools"))
from depgraph import Graph
g = Graph(ed)
def stmt(n):
    d = g.decls[n]
    path = os.path.join(root, ed, "src", *d["module"].split(".")) + ".lean"
    a, b = int(d["line"]), int(d["end_line"])
    if not a: return None
    lines = open(path, encoding="utf-8").read().split("\n")[a-1:b]
    t = "\n".join(lines)
    t = re.sub(r"/--.*?-/", "", t, flags=re.S)
    i = t.find(":=")
    return t if i < 0 else t[:i]
def split(t):
    depth = 0; pos = -1
    for i, ch in enumerate(t):
        if ch in "([{⟨": depth += 1
        elif ch in ")]}⟩": depth -= 1
        elif ch == ":" and depth == 0 and t[i+1:i+2] != "=": pos = i; break
    return (t[:pos], t[pos+1:]) if pos >= 0 else (t, "")
for target in sys.argv[3:]:
    short = target.split(".")[-1]
    mk, us, both, oth = [], [], [], []
    for n in sorted(g.nodes):
        if target in g.type_deps.get(n, ()) and n != target and not n.startswith(target + "."):
            t = stmt(n)
            if t is None: oth.append(n); continue
            hyp, concl = split(t)
            # 結論の中の矢印より後だけを「結論」と見るのは難しいので、コロンの後ろ全体を結論側とする
            c, h = short in concl, short in hyp
            (both if c and h else mk if c else us if h else oth).append(n)
    fold = collections.Counter()
    print(f"## {target}: 結論側 {len(mk)}、両方 {len(both)}、仮定だけ {len(us)}、その他（展開で現れるなど） {len(oth)}")
    for lab, L in (("結論側", mk), ("両方", both), ("仮定だけ", us)):
        print("  " + lab + ": " + ", ".join(x.replace("New.", "") for x in L[:40]) + (" …" if len(L) > 40 else ""))
