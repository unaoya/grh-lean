"""決めた宣言（定義や構造体のフィールド）が、どこで、どのくらい使われているかを並べる。読むだけ。

使い方：python3 -I study/tools/decl_usage.py <版> --spec <JSON> [--out 出力名]
  study/data/<版>/<出力名>.md に書く（既定の出力名は JSON の名前）。
- 対象の宣言、記号、役割の注記、組分けは、--spec の JSON に書く（例：data-roles.json。データ D の成分）。
  "also" に書いた宣言（同じ量の別の形。自然数と対数など）は、使う宣言を合わせて数える。
- 機械で出すもの：直接使う宣言の数（全部／主張に現れるもの）、フォルダごとの数、主な定理の閉包に入るか、
  使う宣言が少ないとき（--list 個以下。既定 8）はその名前。
- JSON の成分に "with"（区分の名前と、定義の一覧）があれば、成分が主張に現れる宣言のうち、同じ主張にその定義も現れるものを数える。
- 最後に「成分 × 概念」の表：成分を直接使う宣言のうち、各概念（key_map.py の CONCEPTS。概念のフォルダの宣言と、
  芯の宣言を直接使う宣言）に属するものの数。成分が、どの概念の宣言の中で使われているかが分かる。
辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。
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

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT_DIR = os.path.dirname(os.path.dirname(HERE))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("ed")
    ap.add_argument("--spec", required=True)
    ap.add_argument("--out", default="")
    ap.add_argument("--list", type=int, default=8)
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
    keyc = {k: g.closure([g.resolve(v)]) for k, v in spec.get("keys", {}).items()}
    print(f"## {a.ed}：{spec['title']}\n")
    print("列の意味：「使う宣言」は、その成分を直接使う宣言の数（かっこ内は、主張にその成分が現れるもの）。「フォルダ」は、使う宣言の New のフォルダごとの数。"
          "「閉包に含む」は、その成分が、jet の評価 ①〜④ と定理 A(a)・A(b)・B・C のどの閉包に入るか。\n")
    for grp in spec["groups"]:
        print(f"### {grp['title']}\n")
        if grp.get("intro"):
            print(grp["intro"] + "\n")
        rows, few = [], []
        for it in grp["items"]:
            names = [n for n in [it["name"], *it.get("also", [])] if n in g.nodes]
            missing = [n for n in [it["name"], *it.get("also", [])] if n not in g.nodes]
            if not names:
                rows.append([it["symbol"], f"`{short(it['name'])}`（この版に無い）", "", it["role"], "", "", ""])
                continue
            U = set().union(*(us[n] for n in names)) - set(names)
            T = {u for u in U if any(n in g.type_deps[u] for n in names)}
            fol = collections.Counter(g.folder(u, 2).removeprefix("New.") for u in U if g.is_new(u))
            n0 = names[0]
            rows.append([it["symbol"],
                         "、".join(f"`{short(n)}`" for n in names) + ("（無い：" + "、".join(short(n) for n in missing) + "）" if missing else ""),
                         f"{g.module(n0).removeprefix('New.')}:{g.decls[n0]['line']}",
                         it["role"],
                         f"{len(U)}（{len(T)}）",
                         "、".join(f"{k} {v}" for k, v in fol.most_common(5)),
                         " ".join(k for k in keyc if any(n in keyc[k] for n in names)) or "—"])
            if 0 < len(U) <= a.list:
                few.append((it["symbol"], sorted(U, key=lambda u: g.module(u))))
        print(md_table(["記号", "Lean の宣言", "場所", "役割（注記）", "使う宣言", "フォルダ", "閉包に含む"], rows) + "\n")
        for sym, U in few:
            print(f"- {sym} を直接使う宣言（{len(U)}）：" + "、".join(f"`{short(u)}`（{'.'.join(g.module(u).split('.')[1:3])}）" for u in U))
        if few:
            print("")
    # 一緒に現れるもの：成分が、どういう対象を通して主張に入るか
    rows = []
    for grp in spec["groups"]:
        for it in grp["items"]:
            if not it.get("with") or it["name"] not in g.nodes:
                continue
            n = it["name"]
            T = {u for u in us[n] if n in g.type_deps[u]}
            seen = set()
            for w in it["with"]:
                ds = {x for x in w["decls"] if x in g.nodes}
                hit = {u for u in T if g.type_deps[u] & ds}
                seen |= hit
                rows.append([it["symbol"], len(T), w["label"], f"{len(hit)}（{round(100 * len(hit) / max(len(T), 1))}）"])
            rows.append([it["symbol"], len(T), "どれとも一緒でない", f"{len(T - seen)}（{round(100 * len(T - seen) / max(len(T), 1))}）"])
    if rows:
        print("### 成分は、何を通して主張に入るか\n")
        print("成分が主張（型）に現れる宣言について、同じ主張に、決めた対象（かっこ内の定義のどれか）も現れるものを数えた。一つの宣言が、いくつもの区分に入ることがある。かっこ内は割合（%）。\n")
        print(md_table(["成分", "主張に現れる宣言", "一緒に現れるもの", "数"], rows) + "\n")

    # 成分 × 概念
    from key_map import CONCEPTS  # noqa: E402
    mem = {}
    for cid, lab, scope, core, prefixes, note in CONCEPTS:
        m = {x for x in g.nodes if g.module(x).startswith(tuple(prefixes))} if prefixes else set()
        for c in core:
            try:
                r = g.resolve(c)
            except KeyError:
                continue
            m.add(r)
            m |= us.get(r, set())
        mem[lab] = m
    labs = list(mem)
    print("### 成分 × 概念：成分を使う宣言は、どの概念の宣言か\n")
    print("成分を直接使う宣言のうち、各概念に属するものの数。概念に属する宣言とは、その概念のフォルダの宣言と、芯の宣言を直接使う宣言である（一つの宣言が、いくつもの概念に属することがある）。"
          "「どれでもない」は、どの概念にも属さない宣言の数。かっこ内は、使う宣言全体に対する割合（%）。\n")
    rows = []
    for grp in spec["groups"]:
        for it in grp["items"]:
            names = [n for n in [it["name"], *it.get("also", [])] if n in g.nodes]
            if not names:
                continue
            U = set().union(*(us[n] for n in names)) - set(names)
            if len(U) < 30:
                continue
            none = [u for u in U if not any(u in mem[lab] for lab in labs)]
            pct = lambda k: f"{k}（{round(100 * k / len(U))}）" if k else ""  # noqa: E731
            rows.append([it["symbol"], len(U)] + [pct(len(U & mem[lab])) for lab in labs] + [pct(len(none))])
    print(md_table(["成分", "使う宣言"] + labs + ["どれでもない"], rows) + "\n")
    open(os.path.join(ROOT_DIR, "study", "data", a.ed, out + ".md"), "w", encoding="utf-8").write("\n".join(buf) + "\n")


if __name__ == "__main__":
    main()
