"""決めた量（実数の定義）について、その量が主張に現れる宣言を一つずつ並べ、互いの依存を図にする。読むだけ。

使い方：python3 -I study/tools/quantity_uses.py <版> [--spec study/tools/quantities.json] [--out quantities]
  study/data/<版>/<出力名>.md に書く。
- 量の一覧、式、宣言ごとの「主張（式）」「役割」「組」は、--spec の JSON に書く（人が Lean の主張を読んで書いた注記）。
  JSON に注記の無い宣言は、docstring の最初の文を出し、「注記なし」と印を付ける（量を足したとき、書き足す所が分かる）。
- 機械で出すもの：量が主張（型）に現れる宣言、証明や定義の値の中だけで使う宣言、それぞれを直接使う宣言、
  主な定理（主不等式、A(a)、A(b)、B、C）のどれの閉包に入るか、宣言どうしの依存の図（間の宣言は飛ばす）。
辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。
"""
import argparse
import builtins
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from decl_graph import first_sentence  # noqa: E402
from depgraph import Graph, md_table  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT_DIR = os.path.dirname(os.path.dirname(HERE))
KEYS = ["star", "Aa", "Ab", "B", "C"]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("ed")
    ap.add_argument("--spec", default=os.path.join(HERE, "quantities.json"))
    ap.add_argument("--out", default="quantities")
    a = ap.parse_args()
    spec = json.load(open(a.spec, encoding="utf-8"))
    buf = []

    def print(*x):  # noqa: A001
        builtins.print(*x)
        buf.append(" ".join(str(y) for y in x))

    def cell(t):
        """表の区切りと紛れる縦棒を、別の字に替える。"""
        return t.replace("|", "∣")

    g = Graph(a.ed, drop_shared_proofs=True)
    us = g.users()
    short = lambda n: n.removeprefix("New.").removeprefix("Data.")  # noqa: E731
    loc = lambda n: f"{g.module(n).removeprefix('New.')}:{g.decls[n]['line']}"  # noqa: E731
    notes = {g.resolve(k): v for k, v in spec["notes"].items()}
    keyc = {}
    for k in KEYS:
        try:
            keyc[g.names[k]["label"].split()[0]] = g.closure([g.resolve(k)])
        except KeyError:
            pass
    qs = [(g.resolve(q["name"]), q) for q in spec["quantities"]]
    qset = {n for n, _ in qs}
    instmt = {n: sorted(u for u in us[n] if n in g.type_deps[u] and u not in qset) for n, _ in qs}
    inproof = {n: sorted(u for u in us[n] if n not in g.type_deps[u]) for n, _ in qs}
    allthm = sorted({u for n in instmt for u in instmt[n]} | set(notes))

    print(f"## {a.ed}：{spec['title']}\n")
    print("### 量の一覧\n")
    print(md_table(["記号", "名前", "Lean の定義", "場所", "式", "主張に現れる宣言", "証明・定義の中だけ"],
                   [[q["symbol"], q["label"], f"`{short(n)}`", loc(n), q["formula"], len(instmt[n]), len(inproof[n])] for n, q in qs]) + "\n")
    if spec.get("related"):
        print("関係する量（定義の値に、上の量や同じ材料を使うもの）：\n")
        print(md_table(["記号", "Lean の定義", "場所", "中身", "直接使う宣言の数"],
                       [[r["symbol"], f"`{short(g.resolve(r['name']))}`", loc(g.resolve(r["name"])), r["note"], len(us[g.resolve(r["name"])])]
                        for r in spec["related"]]) + "\n")

    # 全体の図：量が主張に現れる宣言（と、注記のある宣言）の間の依存。間の宣言は飛ばす
    print("### 宣言どうしの依存（全体）\n")
    edges = g.contracted(allthm)
    ids = {n: f"n{i}" for i, n in enumerate(allthm)}
    grp = {}
    for n in allthm:
        grp.setdefault(notes.get(n, {}).get("group", "none"), []).append(n)
    mer = ["flowchart TD"]
    for gi, (k, ns) in enumerate(grp.items()):
        mer.append(f'  subgraph g{gi}["{spec["groups"].get(k, "注記なし")}"]')
        for n in ns:
            mer.append(f'    {ids[n]}["{short(n).split(".")[-1]}"]')
        mer.append("  end")
    # 推移的な辺は省く
    succ = {u: {v for (x, v) in edges if x == u} for u in allthm}

    def reach(u, skip):
        seen, st = set(), [w for w in succ[u] if w != skip]
        while st:
            y = st.pop()
            if y not in seen:
                seen.add(y)
                st.extend(succ[y])
        return seen
    for (u, v) in sorted(edges):
        if v not in reach(u, v):
            mer.append(f"  {ids[u]} --> {ids[v]}")
    print("```mermaid\n" + "\n".join(mer) + "\n```\n")
    print("図：矢印 A → B は「A の証明が、B を（間の宣言を通して）使う」。量が主張に現れる宣言と、注記のある宣言だけを節点にした。推移的な辺は省いた。\n")

    # 量ごと
    for n, q in qs:
        print(f"### {q['symbol']}（{q['label']}）：`{short(n)}`\n")
        print(f"定義（{loc(n)}）：{q['formula']}\n")
        rows = []
        for u in sorted(instmt[n], key=lambda u: (list(spec["groups"]).index(notes.get(u, {}).get("group", "elem")) if notes.get(u, {}).get("group") in spec["groups"] else 99, loc(u))):
            nt = notes.get(u)
            rows.append([f"`{short(u)}`", loc(u), g.decls[u]["kind"],
                         spec["groups"].get(nt["group"], "") if nt else "",
                         cell(nt["stmt"]) if nt else "（注記なし）" + first_sentence(a.ed, g.module(u), int(g.decls[u]["line"] or 0)),
                         cell(nt["role"]) if nt else "",
                         "、".join(f"`{short(x).split('.')[-1]}`" for x in sorted(us[u])[:5]) + ("…" if len(us[u]) > 5 else "") or "（無い）",
                         "、".join(k for k in keyc if u in keyc[k]) or "—"])
        print(f"**主張に {q['symbol']} が現れる宣言（{len(rows)}）**\n")
        print(md_table(["宣言", "場所", "種類", "組", "主張（式）", "役割", "直接使う宣言", "閉包に含む主な定理"], rows) + "\n")
        if inproof[n]:
            print(f"**証明や定義の値の中だけで {q['symbol']} を使う宣言（{len(inproof[n])}）**：" +
                  "、".join(f"`{short(u)}`（{g.decls[u]['kind']}）" for u in inproof[n]) + "\n")
    # 注記はあるが、どの量も主張に現れない宣言
    rest = [u for u in notes if all(u not in instmt[n] for n in instmt)]
    if rest:
        print("### 量が主張に現れないが、つながりの上にある宣言\n")
        print(md_table(["宣言", "場所", "組", "主張（式）", "役割", "直接使う宣言"],
                       [[f"`{short(u)}`", loc(u), spec["groups"].get(notes[u]["group"], ""), cell(notes[u]["stmt"]), cell(notes[u]["role"]),
                         "、".join(f"`{short(x).split('.')[-1]}`" for x in sorted(us[u])[:5]) or "（無い）"] for u in rest]) + "\n")
    missing = [u for n in instmt for u in instmt[n] if u not in notes]
    if missing:
        print("注記の無い宣言：" + "、".join(f"`{short(u)}`" for u in sorted(set(missing))) + "\n")
    open(os.path.join(ROOT_DIR, "study", "data", a.ed, a.out + ".md"), "w", encoding="utf-8").write("\n".join(buf) + "\n")


if __name__ == "__main__":
    main()
