"""一つの概念（芯になる宣言の集まり）が、証明のどこに、どう現れるかを並べる。読むだけ。

使い方：python3 -I study/tools/concept_position.py <版> --spec <JSON> [--out 出力名]
  study/data/<版>/<出力名>.md に書く（既定の出力名は JSON の名前）。
JSON：title（題）、name（概念の呼び名）、core（芯の宣言）、core_notes（宣言ごとの一言。無くてもよい）、
      keys（主な部品。呼び名の表 names.json の呼び名か、宣言の名前）。
角度：
1. 芯の宣言：場所、docstring の最初の文、注記。
2. 芯を直接使う宣言：主張（型）に出るか、中身（証明・定義の値）だけか。種類ごと、フォルダごと。
3. 芯を引数や値に持つ定義（主張に芯が現れる def・構造体）：使う宣言が多い順。概念を「何に」付けているかが分かる。
4. 芯に依存する宣言（推移的）：フォルダごとの数。
5. 主な部品ごとに：主張に芯が直接現れるか、閉包に芯が入るか、閉包の中で芯を直接使う宣言の数。
辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。
（ヤング図形・テータ持ち上げには、先に作った専用の道具 young_diagram.py・theta_lift.py がある。新しい概念は、この道具に JSON を渡す。）
"""
import argparse
import builtins
import collections
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from decl_graph import first_sentence  # noqa: E402
from depgraph import Graph, md_table  # noqa: E402

ROOT_DIR = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("ed")
    ap.add_argument("--spec", required=True)
    ap.add_argument("--out", default="")
    ap.add_argument("--top", type=int, default=30)
    a = ap.parse_args()
    spec = json.load(open(a.spec, encoding="utf-8"))
    out = a.out or os.path.splitext(os.path.basename(a.spec))[0]
    buf = []

    def print(*x):  # noqa: A001
        builtins.print(*x)
        buf.append(" ".join(str(y) for y in x))

    g = Graph(a.ed, drop_shared_proofs=True)
    us = g.users()
    short = lambda n: n.removeprefix("New.").removeprefix("Data.")  # noqa: E731
    loc = lambda n: f"{g.module(n).removeprefix('New.')}:{g.decls[n]['line']}"  # noqa: E731
    fs = lambda n: first_sentence(a.ed, g.module(n), int(g.decls[n]["line"] or 0))  # noqa: E731
    fol = lambda n: ".".join(g.module(n).split(".")[1:3]) if g.is_new(n) else g.folder(n, 2)  # noqa: E731
    core = [g.resolve(c) for c in spec["core"]]
    cs = set(core)
    name = spec["name"]
    print(f"## {a.ed}：{spec['title']}\n")
    print("### 1. 芯の宣言\n")
    notes = {g.resolve(k): v for k, v in spec.get("core_notes", {}).items()}
    print(md_table(["宣言", "場所", "種類", "注記", "docstring の最初の文", "直接使う宣言"],
                   [[f"`{short(c)}`", loc(c), g.decls[c]["kind"], notes.get(c, ""), fs(c), len(us[c])] for c in core]) + "\n")
    U = set().union(*(us[c] for c in core)) - cs
    T = {u for u in U if g.type_deps[u] & cs}
    print(f"### 2. {name}を直接使う宣言：{len(U)}（主張・型に出る {len(T)}、中身だけ {len(U - T)}）\n")
    kinds = collections.Counter(g.decls[u]["kind"] for u in U)
    print("種類ごと：" + "、".join(f"{k} {v}" for k, v in kinds.most_common()) + "\n")
    fc, ft = collections.Counter(fol(u) for u in U), collections.Counter(fol(u) for u in T)
    print(md_table(["フォルダ", "使う宣言", "うち主張に出る"], [[f"`{f}`", n, ft[f]] for f, n in fc.most_common()]) + "\n")
    defs = sorted((u for u in T if g.decls[u]["kind"] in ("def", "inductive")), key=lambda u: -len(us[u]))
    print(f"### 3. {name}を引数や値に持つ定義：{len(defs)}（使う宣言が多い順に {min(a.top, len(defs))} 個）\n")
    print(md_table(["定義", "場所", "種類", "使う宣言", "docstring の最初の文"],
                   [[f"`{short(u)}`", loc(u), g.decls[u]["kind"], len(us[u]), fs(u)] for u in defs[:a.top]]) + "\n")
    # 推移的
    dep = set()
    st = list(core)
    while st:
        x = st.pop()
        for y in us[x]:
            if y not in dep:
                dep.add(y)
                st.append(y)
    newall = [n for n in g.nodes if g.is_new(n)]
    dn = [n for n in dep if g.is_new(n)]
    print(f"### 4. {name}に依存する宣言（推移的）：{len(dep)}（New {len(dn)}、New 全体 {len(newall)} の {round(100 * len(dn) / len(newall))}%）\n")
    allf, depf = collections.Counter(fol(n) for n in newall), collections.Counter(fol(n) for n in dn)
    print(md_table(["フォルダ", "フォルダの宣言", "うち依存する", "割合（%）"],
                   [[f"`{f}`", allf[f], depf[f], round(100 * depf[f] / allf[f])] for f, _ in sorted(allf.items(), key=lambda kv: -depf[kv[0]]) if allf[f] >= 20]) + "\n")
    print(f"### 5. 主な部品と{name}\n")
    rows = []
    for k in spec.get("keys", []):
        try:
            r = g.resolve(k)
        except KeyError:
            continue
        clo = g.closure([r])
        lab = g.names[k]["label"] if k in g.names else short(r)
        inst = "○" if g.type_deps[r] & cs else ""
        direct = "○" if g.succ[r] & cs else ""
        rows.append([lab, f"`{short(r).split('.')[-1]}`", inst, direct, "○" if clo & cs else "", len(clo & U)])
    print(md_table(["部品", "宣言", "主張に現れる", "直接使う", "閉包に入る", "閉包の中で直接使う宣言"], rows) + "\n")
    open(os.path.join(ROOT_DIR, "study", "data", a.ed, out + ".md"), "w", encoding="utf-8").write("\n".join(buf) + "\n")


if __name__ == "__main__":
    main()
