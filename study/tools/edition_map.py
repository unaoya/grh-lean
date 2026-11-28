"""二つの版の、star_inequality の下の枝の対応。読むだけ。

使い方：python3 -I study/tools/edition_map.py <版 1 のデータのフォルダ> <版 2 のデータのフォルダ> <出力の Markdown>
例：python3 -I study/tools/edition_map.py study/data/grh-compact study/data/grh study/data/editions-branch-map.md

照合：枝の中の宣言のうち、両方の版で名前が同じもの（`New.` の有無は無視）が、相手の版のどの枝に入るかを数える。
名前が同じでも主張が同じとは限らない（型の指紋はまだ無い）。名前の重なりは New で 3 割ほどなので、対応の手がかりにとどまる。
"""
import collections
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from summarize_decls import read_tsv, role  # noqa: E402


def strip(n):
    return n[4:] if n.startswith("New.") else n


def branches(datadir):
    dom = {r["name"]: r for r in read_tsv(os.path.join(datadir, "decls.domtree.tsv"))}
    root = next(r for r in ("star_inequality", "New.star_inequality") if r in dom)
    kids = collections.defaultdict(list)
    for n, r in dom.items():
        if r["module"].startswith("New"):
            kids[r["new_idom"]].append(n)
    size = {}

    def sz(n):
        if n not in size:
            size[n] = 1 + sum(sz(c) for c in kids[n])
        return size[n]
    heads = sorted((c for c in kids[root] if sz(c) >= 10), key=lambda c: -sz(c))
    b = {}
    for h in heads:
        st = [h]
        while st:
            x = st.pop()
            b[strip(x)] = h
            st.extend(kids[x])
    under, st = set(), [root]
    while st:
        x = st.pop()
        under.add(strip(x))
        st.extend(kids[x])
    mods = {strip(n): r["module"] for n, r in dom.items()}
    return {"b": b, "under": under, "heads": heads, "sz": sz, "mods": mods, "name": os.path.basename(os.path.normpath(datadir))}


def table(A, B, w):
    w(f"## {B['name']} の枝 → {A['name']} の枝\n")
    w(f"{B['name']} の枝の中の宣言のうち、{A['name']} にも同じ名前があるものが、{A['name']} のどの枝に入るか。\n")
    w(f"| {B['name']} の枝の頂点 | 役割 | 宣言 | 同じ名前 | {A['name']} での行き先（宣言の数） | 主なフォルダ |")
    w("|---|---|---:|---:|---|---|")
    for h in B["heads"]:
        mem = [n for n, x in B["b"].items() if x == h]
        common = [n for n in mem if n in A["under"]]
        dist = collections.Counter((A["b"][n].rsplit(".", 1)[-1] if n in A["b"] else "共有") for n in common)
        fol = collections.Counter(".".join(B["mods"][n].split(".")[:2]).replace("New.", "") for n in mem if n in B["mods"])
        w(f"| `{h}` | {role(h)} | {B['sz'](h)} | {len(common)} | " + "、".join(f"{k} {v}" for k, v in dist.most_common(4)) +
          " | " + "、".join(f"{k} {v}" for k, v in fol.most_common(2)) + " |")
    w("")


def main(d1, d2, out):
    A, B = branches(d1), branches(d2)
    L = []
    w = L.append
    w("# 二つの版の枝の対応\n")
    w("生成：`study/tools/edition_map.py`。材料は両方の版の支配木（`decls.domtree.tsv`）。機械の集計。名前が同じ宣言で照合した手がかりで、主張の同一は確かめていない。\n")
    table(A, B, w)
    table(B, A, w)
    with open(out, "w", encoding="utf-8") as f:
        f.write("\n".join(L) + "\n")
    print("\n".join(L[:12]))


if __name__ == "__main__":
    main(*sys.argv[1:4])
