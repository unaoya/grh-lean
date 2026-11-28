"""議論のステップの頂点（主張）ごとに、そのステップ固有の宣言と共通の土台を分ける。読むだけ。

使い方：python3 -I study/tools/step_owners.py <版のデータのフォルダ> <頂点の表.csv> <出力.md> [見方] [土台の名前の表.csv]
土台の名前の表（AI の判断）：prefix,name。共通の土台の宣言に、モジュールの接頭辞（一番長く一致するもの）で名前を付ける。
出力.md と同じ名前で .tsv（宣言ごと：name, module, kind, owner（頂点のラベルか「共通」）, heads, foundation）と .json（HTML 用）も出す。
見方は edge_kinds.py と同じ（既定は「全部」。「定義の中の定理を除く」なら、定義の値の中の定理への辺をたどらない）。
頂点の表（AI の判断）：label,name（宣言名。New. の有無は問わない）。
各頂点から依存をたどり、ほかの頂点に着いたらそこで止める（その頂点は含めない）。
New の宣言 x について、x に届く頂点の集合 S(x) を求める。
  |S(x)| = 1 ならその頂点の固有の宣言、|S(x)| ≥ 2 なら共通の土台（S(x) の組ごとに数える）。
主不等式（star_inequality）の閉包の New の宣言だけを数える。
"""
import collections
import csv
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from bound_composition import edges  # noqa: E402
from summarize_decls import resolve  # noqa: E402


def main(datadir, headfile, out, view="全部", foundfile=None):
    decls, nodes, succ = edges(datadir, view)
    root = resolve(nodes, "New.star_inequality", "star_inequality")
    heads = []
    with open(headfile, encoding="utf-8") as f:
        for r in csv.DictReader(f):
            n = resolve(nodes, r["name"], "New." + r["name"])
            heads.append((r["label"], n))
    H = {n: l for l, n in heads}
    star = set()
    st = [root]
    while st:
        x = st.pop()
        if x in star:
            continue
        star.add(x)
        st.extend(succ[x])
    S = collections.defaultdict(set)
    for l, h in heads:
        seen = {h}
        st = list(succ[h])
        while st:
            x = st.pop()
            if x in seen or x in H:
                continue
            seen.add(x)
            S[x].add(l)
            st.extend(succ[x])
    new = [n for n in star if decls[n]["module"].startswith("New") and n not in H]
    own = collections.Counter()
    share = collections.Counter()
    none = 0
    share_mod = collections.defaultdict(collections.Counter)
    for n in new:
        s = S.get(n, set())
        if not s:
            none += 1
        elif len(s) == 1:
            own[next(iter(s))] += 1
        else:
            k = tuple(sorted(s))
            share[k] += 1
            share_mod[k][".".join(decls[n]["module"].split(".")[1:3])] += 1
    nshare = sum(share.values())
    L = []
    w = L.append
    w(f"# 議論のステップ固有の宣言と共通の土台（{os.path.basename(datadir.rstrip('/'))}、見方：{view}）\n")
    w("生成：`study/tools/step_owners.py`。頂点の表は AI の判断（`" + headfile + "`）。数は機械の集計。\n")
    w(f"主不等式の閉包の New の宣言（頂点を除く）{len(new)}：固有 {sum(own.values())}、共通の土台 {nshare}、"
      f"どの頂点からも届かない {none}（主不等式の証明が直接使うものなど）。\n")
    w("## 1. 頂点ごとの固有の宣言\n")
    w("| 頂点 | 宣言 | 固有の宣言 |")
    w("|---|---|---:|")
    for l, h in heads:
        w(f"| {l} | `{h}` | {own[l]} |")
    w("（同じラベルの頂点は一つのステップとして数える。固有の数はラベルごと。）")
    w("")
    w("## 2. 共通の土台：使う頂点の組（多い順に 40）\n")
    w("| 使う頂点の組 | 宣言 | 主なフォルダ |")
    w("|---|---:|---|")
    for k, c in sorted(share.items(), key=lambda kv: (-kv[1], kv[0]))[:40]:
        w(f"| {'、'.join(k)} | {c} | " + "、".join(f"{m} {v}" for m, v in sorted(share_mod[k].items(), key=lambda kv: (-kv[1], kv[0]))[:3]) + " |")
    w("")
    sz = collections.Counter()
    for k, c in share.items():
        sz[len(k)] += c
    w("## 3. 共通の土台の、使う頂点の数ごとの宣言\n")
    w("| 使う頂点の数 | 宣言 |")
    w("|---:|---:|")
    for k in sorted(sz):
        w(f"| {k} | {sz[k]} |")
    w("")
    import json
    frules = []
    if foundfile:
        with open(foundfile, encoding="utf-8") as f:
            frules = sorted(((r["prefix"], r["name"]) for r in csv.DictReader(f)), key=lambda r: -len(r[0]))

    def fname(m):
        for p_, q in frules:
            if m.startswith(p_):
                return q
        return "（名前なし）"
    rows = []
    for n in sorted(new):
        s_ = S.get(n, set())
        owner = next(iter(s_)) if len(s_) == 1 else ("共通" if s_ else "（頂点から届かない）")
        rows.append(dict(name=n, module=decls[n]["module"], kind=decls[n]["kind"], owner=owner,
                         heads="、".join(sorted(s_)), foundation=fname(decls[n]["module"]) if owner == "共通" else ""))
    base = os.path.splitext(out)[0]
    with open(base + ".tsv", "w", encoding="utf-8", newline="") as f:
        wr = csv.DictWriter(f, fieldnames=list(rows[0]), delimiter="\t")
        wr.writeheader()
        wr.writerows(rows)
    if frules:
        fd = collections.defaultdict(lambda: {"count": 0, "heads": collections.Counter(), "mods": collections.Counter()})
        for r in rows:
            if r["owner"] == "共通":
                x = fd[r["foundation"]]
                x["count"] += 1
                x["mods"][".".join(r["module"].split(".")[1:3])] += 1
                for hh in r["heads"].split("、"):
                    x["heads"][hh] += 1
        w("## 4. 共通の土台の名前ごと（名前は AI の判断）\n")
        w("| 土台 | 宣言 | 主なフォルダ | 使う頂点（宣言の数の多い順） |")
        w("|---|---:|---|---|")
        for k, x in sorted(fd.items(), key=lambda kv: (-kv[1]["count"], kv[0])):
            w(f"| {k} | {x['count']} | " + "、".join(f"{m} {v}" for m, v in sorted(x["mods"].items(), key=lambda kv: (-kv[1], kv[0]))[:3]) + " | "
              + "、".join(f"{hh} {v}" for hh, v in sorted(x["heads"].items(), key=lambda kv: (-kv[1], kv[0]))[:6]) + " |")
        w("")
    w("## 5. 頂点ごとの固有の宣言の内訳（フォルダ）\n")
    w("| 頂点 | 固有 | 主なフォルダ |")
    w("|---|---:|---|")
    byown = collections.defaultdict(collections.Counter)
    for r in rows:
        if r["owner"] not in ("共通", "（頂点から届かない）"):
            byown[r["owner"]][".".join(r["module"].split(".")[1:3])] += 1
    for l, _ in heads:
        if l in byown and sum(byown[l].values()):
            w(f"| {l} | {sum(byown[l].values())} | " + "、".join(f"{m} {v}" for m, v in sorted(byown[l].items(), key=lambda kv: (-kv[1], kv[0]))[:4]) + " |")
    w("")
    labels = []
    for l, _ in heads:
        if l not in labels:
            labels.append(l)
    with open(base + ".json", "w", encoding="utf-8") as f:
        json.dump(dict(view=view, heads=[dict(label=l, name=h) for l, h in heads], labels=labels,
                       own={l: own[l] for l in labels}, rows=rows), f, ensure_ascii=False)
    with open(out, "w", encoding="utf-8") as f:
        f.write("\n".join(L) + "\n")
    print("\n".join(L[:70]))


if __name__ == "__main__":
    main(*sys.argv[1:6])
