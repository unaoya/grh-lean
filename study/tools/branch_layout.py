"""枝の形（一本道を縮めた支配木）と、枝の宣言のファイル・フォルダへの配置。読むだけ。

使い方：python3 -I study/tools/branch_layout.py <版のデータのフォルダ> <出力の Markdown> <出力の JSON>

材料：decls.domtree.tsv（graph_new.py の支配木。根は New.grh、New の宣言だけに射影したもの）。
枝：star_inequality の直下の部分木（New の宣言 10 以上）。それ以外は「共有」（star_inequality が直接支配する宣言と小さい枝）。

1. 枝の形：枝の頂点から、支配木を下る。子のうち支配する宣言が T 以上のものが一つだけで、ほかの子が小さい間は一本道として縮める。
   枝分かれの点で改行する。各点のファイルを添える。
2. ファイルごと：そのファイルの New の宣言（主定理の閉包の中）が、どの枝に何個あるか。一番多い枝の割合（純度）。
3. フォルダ × 枝：宣言の数。
"""
import collections
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from summarize_decls import read_tsv, resolve, role  # noqa: E402

ROOT = "star_inequality"
LABEL = {"Data.integral_forms_long": "C", "Data.exists_family_covolumeSq_le": "A＋B",
         "Data.ramifiedColumns_fill_rows": "filling", "Data.seesaw": "シーソー", "Data.exists_besselSystem": "ベッセル",
         "exchange_theorem": "交換", "IsTwoFactor.laplace_method": "ラプラス"}
T = 5


def main(datadir, out_md, out_json):
    dom = {r["name"]: r for r in read_tsv(os.path.join(datadir, "decls.domtree.tsv"))}
    global ROOT
    ROOT = resolve(dom, "star_inequality", "New.star_inequality")
    newn = {n for n, r in dom.items() if r["module"].startswith("New")}
    kids = collections.defaultdict(list)
    for n in newn:
        kids[dom[n]["new_idom"]].append(n)
    size = {}

    def sz(n):
        if n not in size:
            size[n] = 1 + sum(sz(c) for c in kids[n])
        return size[n]
    heads = sorted((c for c in kids[ROOT] if sz(c) >= 10), key=lambda c: -sz(c))
    for h_ in heads:
        LABEL.setdefault(h_, role(h_).split("：")[0] or h_)
    branch_of = {}
    for h in heads:
        st = [h]
        while st:
            x = st.pop()
            branch_of[x] = h
            st.extend(kids[x])
    # star_inequality より上（New.grh など）と、star_inequality の直下の小さいもの
    under_star = set()
    st = [ROOT]
    while st:
        x = st.pop()
        under_star.add(x)
        st.extend(kids[x])
    def bname(n):
        if n in branch_of:
            return LABEL.get(branch_of[n], branch_of[n])
        return "共有" if n in under_star else "骨格より上"
    short = lambda m: m.replace("New.", "")

    L = []
    w = L.append
    w("# 枝の形と、ファイル・フォルダへの配置\n")
    w("生成：`study/tools/branch_layout.py`。材料は支配木（`decls.domtree.tsv`）。機械の集計。\n")
    w("## 1. 枝の形（一本道を縮めた支配木）\n")
    w(f"枝の頂点から支配木を下る。支配する宣言が {T} 以上の子が一つだけで、ほかの子が小さい（合わせて 3 以下）間は、一本道として「→」でつなぐ。"
      "枝分かれの点で一段下げる。［］は支配する New の宣言の数、｛｝はその一本道の宣言のファイル。\n")
    shapes = {}
    for h in heads:
        lines = []

        def rec(n, ind):
            chain, x = [n], n
            while True:
                big = [c for c in kids[x] if sz(c) >= T]
                if len(big) == 1 and sum(sz(c) for c in kids[x] if sz(c) < T) <= 3:
                    x = big[0]
                    chain.append(x)
                else:
                    break
            files = collections.Counter(short(dom[c]["module"]) for c in chain)
            lines.append("  " * ind + f"- {' → '.join('`' + c + '`' for c in chain)} ［{sz(n)}］ ｛" +
                         "、".join(f"{f}" + (f" ×{k}" if k > 1 else "") for f, k in files.items()) + "｝")
            small = [c for c in kids[x] if sz(c) < T]
            for c in sorted((c for c in kids[x] if sz(c) >= T), key=lambda c: -sz(c)):
                rec(c, ind + 1)
            if small:
                lines.append("  " * (ind + 1) + f"- （小さい子 {len(small)}、計 {sum(sz(c) for c in small)} 宣言）")
        rec(h, 0)
        shapes[h] = lines
        w(f"### {LABEL.get(h, h)}：`{h}`（{sz(h)}）\n")
        L.extend(lines)
        w("")

    # 2. ファイルごと
    w("## 2. ファイルごとの、枝への配置\n")
    w("そのファイルの New の宣言のうち、主定理の閉包に入るものを、どの枝に属するかで数える。純度＝一番多い枝の割合。"
      "純度が低いファイルは、複数の枝の宣言が同じファイルに置かれている。\n")
    cols = [LABEL.get(h, h) for h in heads] + ["共有", "骨格より上"]
    per = collections.defaultdict(collections.Counter)
    for n in newn:
        per[dom[n]["module"]][bname(n)] += 1
    w("| ファイル | 宣言 | 純度 | 主な枝 | " + " | ".join(cols) + " |")
    w("|---|---:|---:|---|" + "---:|" * len(cols))
    file_rows = []
    for f in sorted(per, key=lambda f: (f.split(".")[1], f)):
        c = per[f]
        tot = sum(c.values())
        top, k = c.most_common(1)[0]
        file_rows.append({"file": f, "total": tot, "purity": k / tot, "top": top, "counts": dict(c)})
        w(f"| `{short(f)}` | {tot} | {k / tot:.0%} | {top} | " + " | ".join(str(c[x]) if c[x] else "" for x in cols) + " |")
    w("")
    pur = [r["purity"] for r in file_rows]
    w(f"ファイル {len(file_rows)}。純度 100% のファイル {sum(1 for p in pur if p == 1)}、80% 以上 {sum(1 for p in pur if p >= .8)}、"
      f"50% 未満 {sum(1 for p in pur if p < .5)}。\n")

    # 3. フォルダ × 枝
    w("## 3. フォルダ × 枝（宣言の数）\n")
    fo = collections.defaultdict(collections.Counter)
    for n in newn:
        fo[".".join(dom[n]["module"].split(".")[:2])][bname(n)] += 1
    w("| フォルダ | 宣言 | " + " | ".join(cols) + " |")
    w("|---|---:|" + "---:|" * len(cols))
    for f in sorted(fo, key=lambda f: -sum(fo[f].values())):
        c = fo[f]
        w(f"| `{short(f)}` | {sum(c.values())} | " + " | ".join(str(c[x]) if c[x] else "" for x in cols) + " |")
    w("")
    w("## 4. 枝ごとの、ファイルとフォルダの広がり\n")
    w("| 枝 | 宣言 | ファイル | フォルダ | 主なフォルダ（宣言） |")
    w("|---|---:|---:|---:|---|")
    for h in heads:
        ms = [n for n in newn if branch_of.get(n) == h]
        fs = collections.Counter(dom[n]["module"] for n in ms)
        ds = collections.Counter(".".join(dom[n]["module"].split(".")[:2]) for n in ms)
        w(f"| {LABEL.get(h, h)} | {len(ms)} | {len(fs)} | {len(ds)} | " + "、".join(f"{short(d)} {k}" for d, k in ds.most_common(4)) + " |")
    w("")
    with open(out_md, "w", encoding="utf-8") as fh:
        fh.write("\n".join(L) + "\n")
    json.dump({"shapes": shapes, "files": file_rows}, open(out_json, "w", encoding="utf-8"), ensure_ascii=False)
    print("\n".join(L[-12:]))


if __name__ == "__main__":
    main(*sys.argv[1:4])
