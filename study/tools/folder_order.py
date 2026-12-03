"""フォルダの輪を、ファイルを動かすだけで解くと、どれくらい動かすことになるかの目安。読むだけ。

使い方：python3 -I study/tools/folder_order.py <接頭辞> <出力の Markdown> <出力の JSON>

やること：
1. 宣言の依存をファイルどうしの辺にまとめる（重み＝宣言の辺の本数。補助の定理は summarize_decls.fold_parents で寄せる）。
2. Lib と New それぞれで、フォルダ（2 段目）を一列に並べる。逆向き（土台の側が上の段を使う）の辺の重みが小さくなるよう、
   貪欲に並べてから隣どうしの入れ替えで改善する（近似。最適とは限らない）。
3. その並びで、逆向きの辺を持つファイルと、逆向きの辺の多いフォルダの組を数える。
数は目安。ファイルを動かす計画は、これを材料に人が決める。
"""
import collections
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from summarize_decls import read_tsv, fold_parents  # noqa: E402


def fol(m):
    return ".".join(m.split(".")[:2])


def main(pre, out_md, out_json):
    rows = {r["name"]: r for r in read_tsv(pre + ".decls.tsv")}
    par = fold_parents(rows)
    mod = {n: rows[p]["module"] for n, p in par.items() if p}
    E = collections.Counter()
    for r in read_tsv(pre + ".deps.tsv"):
        if not par.get(r["name"]):
            continue
        a = rows[r["name"]]["module"]
        for x in r["type_deps"].split() + r["value_deps"].split():
            b = mod.get(x)
            if b and b != a:
                E[(a, b)] += 1
    L = []
    w = L.append
    w(f"# フォルダの並びと、逆向きの依存：`{pre}`\n")
    w("生成：`study/tools/folder_order.py`。機械の集計。並びは近似（貪欲＋隣の入れ替え）。\n")
    out = {}
    for side in ("Lib", "New"):
        files = sorted({m for e in E for m in e if m.startswith(side + ".")})
        F = sorted({fol(m) for m in files})
        FE = collections.Counter()
        for (a, b), k in E.items():
            if a in files and b in files and fol(a) != fol(b):
                FE[(fol(a), fol(b))] += k

        def back(order):
            r = {f: i for i, f in enumerate(order)}
            return sum(k for (a, b), k in FE.items() if r[b] > r[a])
        rem, order = set(F), []
        while rem:
            best = min(sorted(rem), key=lambda f: sum(FE[(f, g)] for g in rem if g != f) - sum(FE[(g, f)] for g in rem if g != f))
            order.append(best)
            rem.remove(best)
        improved = True
        while improved:
            improved = False
            for i in range(len(order) - 1):
                o2 = order[:]
                o2[i], o2[i + 1] = o2[i + 1], o2[i]
                if back(o2) < back(order):
                    order, improved = o2, True
        rank = {f: i for i, f in enumerate(order)}
        tot, bk = sum(FE.values()), back(order)
        vf = collections.Counter()
        vp = collections.Counter()
        for (a, b), k in E.items():
            if a in files and b in files and fol(a) != fol(b) and rank[fol(b)] > rank[fol(a)]:
                vf[a] += k
                vp[(fol(a), fol(b))] += k
        w(f"## {side}\n")
        w(f"- フォルダ {len(F)}、ファイル {len(files)}")
        w(f"- 並び（土台 → 上）：" + " < ".join(f"`{f.split('.', 1)[1]}`" for f in order))
        w(f"- フォルダの間の宣言の辺の重み {tot}、うち逆向き {bk}（{bk / max(tot, 1):.1%}）")
        w(f"- 逆向きの辺を持つファイル：{len(vf)} / {len(files)}\n")
        w("逆向きの辺の多いフォルダの組（使う側 → 使われる側。並びでは使われる側が上）：\n")
        w("| 使う側 | 使われる側 | 宣言の辺 |")
        w("|---|---|---:|")
        for (a, b), k in vp.most_common(12):
            w(f"| `{a}` | `{b}` | {k} |")
        w("")
        w("逆向きの辺の多いファイル（上位 12）：\n")
        w("| ファイル | 逆向きの宣言の辺 |")
        w("|---|---:|")
        for f, k in vf.most_common(12):
            w(f"| `{f}` | {k} |")
        w("")
        out[side] = {"order": order, "total": tot, "backward": bk, "files_backward": len(vf), "files": len(files)}
    with open(out_md, "w", encoding="utf-8") as f:
        f.write("\n".join(L) + "\n")
    json.dump(out, open(out_json, "w", encoding="utf-8"), ensure_ascii=False)
    print("\n".join(L[:12]))


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2], sys.argv[3])
