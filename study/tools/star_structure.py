"""star_inequality から Lib に着くまでの、New の中の依存の構造。読むだけ。

使い方：python3 -I study/tools/star_structure.py <版のデータのフォルダ> <ソースの src フォルダ> <出力の Markdown> <出力の JSON>
例：python3 -I study/tools/star_structure.py study/data/grh-compact grh-compact/src \
      study/data/grh-compact/star-structure.md study/data/grh-compact/star-structure.json

グラフ：New の宣言だけを、New から New への辺でたどる（Lib は New を使わないので、New の宣言は全部 New の道で届く）。
Lib の宣言は、そこで止める「出口」として数える。

出すもの：
1. 規模：New の宣言の数、New の葉（New の宣言を使わないもの）、Lib を直接使う New の宣言の数、New の中での高さ。
2. 枝：支配木（graph_new.py の decls.domtree.tsv）で star_inequality の直下の枝（New の宣言 10 以上）。
   枝ごとに、頂点の主張（ソースの docstring）、大きさ、New の中での深さ、概念（concept/tree.tsv）の内訳、Lib への出口。
3. 共有の部分：どの枝にも支配されない宣言を、どの枝の組から届くかで分け、概念の内訳を出す。
"""
import collections
import json
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from summarize_decls import read_tsv, resolve, role  # noqa: E402
from concept_tree import load  # noqa: E402

ROOT = "star_inequality"


def fol(m):
    return ".".join(m.split(".")[:2])


def docstring(src, module, line):
    """宣言の docstring（/-- … -/）をソースから読む。Lean の宣言の範囲は docstring を含むので、開始行から下へ探す。"""
    path = os.path.join(src, *module.split(".")) + ".lean"
    try:
        lines = open(path, encoding="utf-8").read().split("\n")
    except OSError:
        return ""
    start = int(line) - 1
    head = "\n".join(lines[start:start + 60])
    m = re.match(r"\s*/--(.*?)-/", head, re.S)
    # 表の列の区切りと混ざらないよう、| は全角にする
    return re.sub(r"\s+", " ", m.group(1)).strip().replace("|", "｜") if m else ""


def main(datadir, src, out_md, out_json):
    pre = os.path.join(datadir, "decls")
    decls, nodes, td, vd = load(pre)
    global ROOT
    ROOT = resolve(nodes, "star_inequality", "New.star_inequality")
    mod = {n: decls[n]["module"] for n in nodes}
    isnew = {n: mod[n].startswith("New") for n in nodes}
    succ = {n: (td[n] | vd[n]) & nodes for n in nodes}
    R, st = {ROOT}, [ROOT]
    while st:
        x = st.pop()
        for y in succ[x]:
            if isnew[y] and y not in R:
                R.add(y)
                st.append(y)
    nsucc = {n: {m for m in succ[n] if m in R} for n in R}
    lib = {n: {m for m in succ[n] if mod[m].startswith("Lib")} for n in R}
    H = {}
    sys.setrecursionlimit(100000)

    def h(n, stack=()):
        if n in H:
            return H[n]
        if n in stack:
            return 0
        H[n] = 1 + max([h(m, stack + (n,)) for m in nsucc[n]], default=-1)
        return H[n]
    for n in R:
        h(n)
    dom = {r["name"]: r for r in read_tsv(pre + ".domtree.tsv")}

    def branch(n):
        p, k = n, 0
        while p in dom and dom[p]["new_idom"] != ROOT and p != ROOT and k < 400:
            p, k = dom[p]["new_idom"], k + 1
        return p if p in dom and dom[p]["new_idom"] == ROOT else None
    B = {n: branch(n) for n in R if n != ROOT}
    size = collections.Counter(B.values())
    heads = [b for b, k in size.most_common() if b and k >= 10]
    members = {hd: [n for n, b in B.items() if b == hd] for hd in heads}
    core = [n for n, b in B.items() if b not in heads]
    reach = {}
    for hd in heads:
        s, st = {hd}, [hd]
        while st:
            x = st.pop()
            for y in nsucc[x]:
                if y not in s:
                    s.add(y)
                    st.append(y)
        reach[hd] = s
    tree = {}
    tp = os.path.join(datadir, "concept", "tree.tsv")
    if os.path.exists(tp):
        tree = {r["name"]: r for r in read_tsv(tp)}
    concept = lambda n: tree.get(n, {}).get("concept", "")
    short = {hd: hd.replace("Data.", "") for hd in heads}
    label = {h_: role(h_) for h_ in heads}

    L = []
    w = L.append
    w(f"# `{ROOT}` から Lib に着くまで：New の中の依存の構造\n")
    w("生成：`study/tools/star_structure.py`。機械の集計。枝の役割の名前（A・B・C など）は GUIDE と `New/Main.lean` の冒頭のコメントによる。\n")
    w("## 1. 規模\n")
    w(f"- `{ROOT}` から New の中だけをたどって届く New の宣言：{len(R)}")
    w(f"- New の葉（New の宣言を一つも使わず、Lib と Mathlib だけを使う）：{sum(1 for n in R if not nsucc[n])}")
    w(f"- Lib を直接使う New の宣言：{sum(1 for n in R if lib[n])}（{sum(1 for n in R if lib[n]) / len(R):.0%}）。Lib との境は下の端ではなく、全体に広がっている")
    w(f"- New の中での高さ（New の葉まで下る最長の段数）：`{ROOT}` が {H[ROOT]}")
    w("")
    w("## 2. 枝\n")
    w(f"支配木で `{ROOT}` の直下にある枝（New の宣言 10 以上）。枝の中の宣言は、その頂点の証明のためだけにある。\n")
    w("各列：**頂点**＝枝の中の New の宣言の数（頂点を含む。枝は、この頂点を頂点とする部分グラフ）。"
      "**中の辺**＝枝の中の宣言どうしの辺。**New へ**＝枝から枝の外の New の宣言（共有の土台など）への辺の本数／相手の宣言の数。"
      "**Lib へ**＝枝から Lib の宣言への辺の本数／相手の宣言の数。**深さ**＝頂点から New の辺だけを下って New の葉に着くまでの最長の段数（道は枝の外も通る）。"
      "主定理から使われる宣言の中では、枝の外から枝の中へ入る辺は、頂点へのものしか無い。\n")
    w("| 枝の頂点 | 役割 | 頂点 | 中の辺 | New へ（辺／相手） | Lib へ（辺／相手） | 深さ | 主な概念 | 主な Lib のフォルダ（辺） |")
    w("|---|---|---:|---:|---:|---:|---:|---|---|")
    jb = []
    for hd in heads:
        ms = sorted(set(members[hd]) | {hd})
        mset = set(ms)
        inner = sum(1 for n in ms for m in nsucc[n] if m in mset)
        out_new = [m for n in ms for m in nsucc[n] if m not in mset]
        out_lib = [m for n in ms for m in lib[n]]
        cc = collections.Counter(concept(n) for n in ms if concept(n))
        lc = collections.Counter(fol(mod[m]) for m in out_lib)
        w(f"| `{hd}` | {label.get(hd, '')} | {len(ms)} | {inner} | {len(out_new)}／{len(set(out_new))} | {len(out_lib)}／{len(set(out_lib))} | {H[hd]} | " +
          "、".join(f"{c} {k}" for c, k in cc.most_common(3)) + " | " + "、".join(f"{f.split('.')[1]} {k}" for f, k in lc.most_common(4)) + " |")
        jb.append({"head": hd, "label": label.get(hd, ""), "size": len(ms), "depth": H[hd], "inner": inner,
                   "out_new": len(out_new), "out_lib": len(out_lib), "lib_distinct": len(set(out_lib)),
                   "lib": dict(lc.most_common(6)), "concepts": dict(cc.most_common(5)),
                   "doc": docstring(src, mod[hd], decls[hd]["line"]), "module": mod[hd]})
    w("")
    for b in jb:
        w(f"**`{b['head']}`**（{b['module']}）：{b['doc'] or '（docstring なし）'}\n")
    w("## 3. 共有の部分\n")
    w(f"どの枝にも支配されない New の宣言 {len(core)}（小さい枝を含む）。二つ以上の枝から使われる。どの枝の組から届くかで分ける。\n")
    w("| 届く枝の組 | 宣言 | 主な概念 | 主な Lib のフォルダ |")
    w("|---|---:|---|---|")
    sig = collections.defaultdict(list)
    for n in core:
        sig[tuple(h_ for h_ in heads if n in reach[h_])].append(n)
    js = []
    for k, ns in sorted(sig.items(), key=lambda kv: -len(kv[1])):
        cc = collections.Counter(concept(n) for n in ns if concept(n))
        lc = collections.Counter(fol(mod[m]) for n in ns for m in lib[n])
        names = "・".join(label.get(x, short[x]) for x in k) or "（どの枝からも届かない：star_inequality が直接使う）"
        w(f"| {names} | {len(ns)} | " + "、".join(f"{c} {v}" for c, v in cc.most_common(3)) + " | " +
          "、".join(f"{f.split('.')[1]} {v}" for f, v in lc.most_common(3)) + " |")
        js.append({"branches": list(k), "size": len(ns), "concepts": dict(cc.most_common(5))})
    w("")
    # 枝の間の辺（頂点への辺だけのはず）と、枝から共有の部分への辺
    w("## 4. 枝と共有の部分の間の辺\n")
    w("支配木の性質から、外から枝の中へ入る辺は、枝の頂点へのものしか無い。枝から共有の部分へ出る辺の本数：\n")
    w("| 枝 | 共有の部分への辺 | 他の枝の頂点への辺 |")
    w("|---|---:|---:|")
    coreset = set(core)
    for hd in heads:
        ms = set(members[hd]) | {hd}
        to_core = sum(1 for n in ms for m in nsucc[n] if m in coreset)
        to_heads = sum(1 for n in ms for m in nsucc[n] if m in heads and m != hd)
        w(f"| {label.get(hd, short[hd])} | {to_core} | {to_heads} |")
    w("")
    # 枝の頂点どうしの到達関係（New の道）。推移的に簡約した辺だけを残す
    hr = {a: {b for b in heads if b != a and b in reach[a]} for a in heads}
    hedges = [(a, b) for a in heads for b in hr[a] if not any(b in hr[c] for c in hr[a] if c != b)]
    top = [h_ for h_ in heads if not any(h_ in hr[o] for o in heads if o != h_)]
    direct = {h_: sorted(u for u in R if h_ in nsucc[u]) for h_ in heads}
    w("## 5. 枝の頂点どうしの関係\n")
    w(f"`{ROOT}` が直接使う枝：" + "、".join(f"{label.get(x, x)}（`{x}`）" for x in heads if x in nsucc[ROOT]) + "。")
    w("ほかの枝は、二つ以上の枝から使われるので、支配木では `star_inequality` の直下に出る（道具の枝）。\n")
    w("| 枝の頂点 | この頂点を直接使う宣言 | その枝から届く他の枝の頂点（推移的に簡約） |")
    w("|---|---|---|")
    for h_ in heads:
        w(f"| {label.get(h_, h_)} | " + "、".join(f"`{u}`" for u in direct[h_][:6]) + (" ほか" if len(direct[h_]) > 6 else "") +
          " | " + "、".join(label.get(b, b) for a, b in hedges if a == h_) + " |")
    w("")
    # 大きい枝の中を、支配木で二段下まで分ける
    kidsd = collections.defaultdict(list)
    for n, r in dom.items():
        if n in R:
            kidsd[r["new_idom"]].append(n)
    szd = {}

    def sz(n):
        if n not in szd:
            szd[n] = 1 + sum(sz(c) for c in kidsd[n])
        return szd[n]
    w("## 6. 大きい枝の中（支配木で二段下まで）\n")
    w("各行は、その枝の中で支配する宣言が 10 以上のもの。数は支配する New の宣言の数（自身を含む）。主張は docstring の先頭。\n")
    sub_rows = []
    for hd in heads:
        if sz(hd) < 200:
            continue
        w(f"### {label.get(hd, hd)}：`{hd}`（{sz(hd)}）\n")
        w("| 段 | 宣言 | 支配 | モジュール | 主張（docstring の先頭） |")
        w("|---:|---|---:|---|---|")
        def rec(n, d):
            for c in sorted(kidsd[n], key=lambda x: -sz(x)):
                if sz(c) < 10:
                    continue
                doc = docstring(src, mod[c], decls[c]["line"])
                w(f"| {d} | `{c}` | {sz(c)} | {mod[c].replace('New.', '')} | {doc[:220] + ('…' if len(doc) > 220 else '')} |")
                sub_rows.append({"branch": hd, "level": d, "name": c, "size": sz(c), "module": mod[c], "doc": doc})
                if d < 2:
                    rec(c, d + 1)
        rec(hd, 1)
        small = [c for c in kidsd[hd] if sz(c) < 10]
        w(f"\n頂点の直下のうち、支配する宣言が 10 未満のもの：{len(small)} 個（計 {sum(sz(c) for c in small)} 宣言）。\n")
    w("**A＋B について**：Lean では A と B を一つの定理 `exists_family_covolumeSq_le` にまとめている（`New/Main.lean` の冒頭のコメント）。"
      "全部の辺の見方では、B の `Data.enough_forms` 自身が支配するのは 2 宣言だけで、B が使う filling とシーソー恒等式は C からも届くので枝の外に出る。"
      "存在定理を `choose` する辺と `finrank_rows_ne_zero` の辺を除くと、それらも A＋B の枝に入る（`edge-kinds.md`）。\n")

    # 枝ごとの宣言のグラフ（枝の中の辺だけ）。小さい枝は推移的に簡約したグラフ、大きい枝は枝の中の支配木の骨組み
    SMALL = 130
    graphs = {}
    for hd in heads:
        ms = sorted(set(members[hd]) | {hd})
        mset = set(ms)
        inner = {n: {m for m in nsucc[n] if m in mset} for n in ms}
        if len(ms) <= SMALL:
            # 推移的な簡約：u → v を、u から他の子を通って v に届くなら落とす
            memo = {}

            def desc(n, stack=()):
                if n in memo:
                    return memo[n]
                out = set()
                for m in inner[n]:
                    if m not in stack:
                        out |= {m} | desc(m, stack + (n,))
                memo[n] = out
                return out
            edges = []
            for u in ms:
                for v in inner[u]:
                    if not any(v in desc(x) for x in inner[u] if x != v):
                        edges.append((u, v))
            graphs[hd] = {"kind": "full", "nodes": ms, "edges": edges}
        else:
            kids = collections.defaultdict(list)
            for n in ms:
                if n != hd and n in dom:
                    kids[dom[n]["new_idom"]].append(n)
            sz = {}

            def size_of(n):
                if n not in sz:
                    sz[n] = 1 + sum(size_of(c) for c in kids[n])
                return sz[n]
            size_of(hd)
            thr = 1
            while sum(1 for n in ms if sz.get(n, 0) >= thr) > 60:
                thr += 1
            keep = [n for n in ms if sz.get(n, 0) >= thr]
            edges = [(dom[n]["new_idom"], n) for n in keep if n != hd and dom[n]["new_idom"] in keep]
            # 支配木の向き（親 → 子）は「子は親の証明のためだけにある」。依存の向きと同じ（親が子を使う）
            graphs[hd] = {"kind": "domtree", "threshold": thr, "nodes": keep, "edges": edges,
                          "sizes": {n: sz[n] for n in keep}}
    for hd in heads:
        g = graphs[hd]
        g["modules"] = {n: mod[n] for n in g["nodes"]}
        g["kinds"] = {n: decls[n]["kind"] for n in g["nodes"]}
    with open(out_md, "w", encoding="utf-8") as f:
        f.write("\n".join(L) + "\n")
    json.dump({"root": ROOT, "size": len(R), "branches": jb, "sub_branches": sub_rows, "shared": js, "head_edges": hedges, "top": top, "graphs": graphs,
               "root_uses": [x for x in heads if x in nsucc[ROOT]]}, open(out_json, "w", encoding="utf-8"), ensure_ascii=False)
    print("\n".join(L[:30]))


if __name__ == "__main__":
    main(*sys.argv[1:5])
