"""概念の木（grh 用）。`vendor/serre-original/assign6.py` の規則を、このリポジトリのデータに移したもの。読むだけ。
元：SerrePositivity の `research/cleanup-zero-base/whole/assign6.py`（Copyright (c) 2026 Naoya Umezaki、Apache License 2.0）。

使い方：python3 -I study/tools/concept_tree.py <接頭辞> <読んだ定義の CSV（複数可、カンマ区切り）> <出力のフォルダ>
例：python3 -I study/tools/concept_tree.py study/data/grh-compact/decls \
      study/data/grh-compact/concept/assign-new-1.csv,study/data/grh-compact/concept/assign-new-2.csv \
      study/data/grh-compact/concept

規則（2026-11-20 の決定。`vendor/serre-original/decisions-2026-11-20.md`）：
- 核は本体の全ての定義（定理でない宣言。instance は除く。自動生成は親に寄せる）。
  New の定義は、読んだ結果（CSV の concept・subconcept）。Lib の定義は、まだ読んでいないので、仮に
  「Lib：<2 段目のフォルダ>」（小概念は 3 段目のフォルダ）とする（印「仮」）。
- 概念の上下：A の定義のうち B の定義を使うもの（型か値）が 5% 以上で、逆向きの割合の 2 倍を超えるとき、B を A の土台とする（推移的に閉じる）。
- 定義でない宣言（定理、instance）：主張（型）に現れる核の定義の概念から、他の概念の土台になっているものを除く。
  一つ残ればその概念（小概念は、その概念の定義のうち主張に現れる最も高いもの）。
  複数残れば、段の最も高い概念の下の小概念「〈相手〉との関係」。
  主張に核の定義が無ければ、値（証明）に現れる核の定義で同じことをする（印「本体から」）。それも無ければ未割り当て。
- 支配木（graph_new.py の decls.domtree.tsv）があれば、概念ごとに、`star_inequality` の下のどの枝に属するかも数える。
"""
import collections
import csv
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from summarize_decls import read_tsv, fold_parents  # noqa: E402

LIB_MARK = "Lib："


def load(pre):
    decls = {r["name"]: r for r in read_tsv(pre + ".decls.tsv")}
    raw = {r["name"]: (r["type_deps"].split(), r["value_deps"].split()) for r in read_tsv(pre + ".deps.tsv")}

    parent = fold_parents(decls)
    for n in [n for n, q in parent.items() if q is None]:
        del decls[n]
    tdeps = collections.defaultdict(set)
    vdeps = collections.defaultdict(set)
    for n, (t, v) in raw.items():
        pn = parent.get(n)
        if pn is None:
            continue
        # 自動生成の宣言の型は親の値の一部とみなす（親の主張には入れない）
        own_type = pn == n
        for m in t:
            if parent.get(m) and parent[m] != pn:
                (tdeps if own_type else vdeps)[pn].add(parent[m])
        for m in v:
            if parent.get(m) and parent[m] != pn:
                vdeps[pn].add(parent[m])
    nodes = {parent[n] for n in decls}
    return decls, nodes, tdeps, vdeps


def main(pre, csvs, outdir):
    decls, nodes, tdeps, vdeps = load(pre)
    mod = {n: decls[n]["module"] for n in nodes}
    is_new = {n: mod[n].startswith("New") or mod[n] in ("Main", "Statements") for n in nodes}
    ishub = {n: decls[n]["kind"] in ("def", "inductive", "opaque") and decls[n]["instance"] == "0" for n in nodes}
    hubs = {n for n in nodes if ishub[n]}

    # 読んだ定義
    read = {}
    for path in csvs:
        for r in csv.DictReader(open(path, encoding="utf-8")):
            read[r["definition"]] = (r["concept"].strip(), r["subconcept"].strip(), r["confidence"].strip())
    con, sub, how = {}, {}, {}
    missing = []
    for n in hubs:
        if n in read:
            con[n], sub[n] = read[n][0], read[n][1]
            how[n] = "読んだ定義（" + read[n][2] + "）"
        elif is_new[n]:
            missing.append(n)
        else:
            parts = mod[n].split(".")
            con[n] = LIB_MARK + (parts[1] if len(parts) > 1 else mod[n])
            sub[n] = parts[2] if len(parts) > 2 else ""
            how[n] = "仮（Lib のフォルダ）"
    for n in missing:  # New の定義で読んでいないもの（あれば）：本体の定義から
        cs = collections.Counter(con[m] for m in tdeps[n] | vdeps[n] if m in con)
        con[n] = cs.most_common(1)[0][0] if cs else "（未割り当て）"
        sub[n], how[n] = "", "読んでいない New の定義"

    # 概念の上下（定義だけから）
    size = collections.Counter(con[n] for n in hubs)
    E = collections.Counter()
    for n in hubs:
        a = con[n]
        for b in {con[m] for m in tdeps[n] | vdeps[n] if m in hubs} - {a}:
            E[(a, b)] += 1
    up = collections.defaultdict(set)
    for (a, b), k in E.items():
        if k / size[a] >= 0.05 and k / size[a] > 2 * E.get((b, a), 0) / size[b]:
            up[a].add(b)

    def anc(a, seen):
        for b in up.get(a, ()):
            if b not in seen:
                seen.add(b)
                anc(b, seen)
        return seen
    UP = {a: anc(a, set()) - {a} for a in size}
    LEVEL = {}

    def lv(a, stack=()):
        if a in LEVEL:
            return LEVEL[a]
        if a in stack:
            return 0
        LEVEL[a] = 1 + max([lv(b, stack + (a,)) for b in sorted(up.get(a, ()))], default=-1)
        return LEVEL[a]
    for a in sorted(size):
        lv(a)

    # 定義の「高さ」（同じ概念の中で、主張に現れる最も高い定義の小概念を採る）
    hh = {}

    def height(n, stack=()):
        if n in hh:
            return hh[n]
        if n in stack:
            return 0
        hh[n] = 1 + max([height(m, stack + (n,)) for m in tdeps[n] | vdeps[n] if m in hubs], default=-1)
        return hh[n]

    def decide(hs):
        cs = {con[m] for m in hs}
        mx = [c for c in cs if not any(c in UP.get(o, ()) for o in cs if o != c)] or sorted(cs)
        if len(mx) == 1:
            c = mx[0]
            best = max((m for m in hs if con[m] == c), key=lambda m: (height(m), m))
            return c, sub[best], "一つ"
        mx.sort(key=lambda c: (-LEVEL.get(c, 0), c))
        others = [o.replace(LIB_MARK, "Lib ") for o in mx[1:3]]
        return mx[0], "〈" + "・".join(others) + ("ほか" if len(mx) > 3 else "") + "〉との関係", "関係"

    for n in nodes:
        if n in con:
            continue
        hs = [m for m in tdeps[n] if m in hubs]
        tag = "主張"
        if not hs:
            hs = [m for m in vdeps[n] if m in hubs]
            tag = "本体"
        if hs:
            c, s, k = decide(hs)
            con[n], sub[n], how[n] = c, s, f"{tag}：{k}"
        else:
            con[n], sub[n], how[n] = "（Mathlib の概念だけ）", "", "主張にも本体にも本体の定義が無い"

    # 支配木の枝
    branch = {}
    dom_path = pre + ".domtree.tsv"
    if os.path.exists(dom_path):
        dom = {r["name"]: r for r in read_tsv(dom_path)}
        top = {r["name"] for r in dom.values() if r["new_idom"] == "star_inequality" and int(r["dominated_new"]) >= 40}
        for n in dom:
            p, seen = n, 0
            while p and p in dom and p not in top and p != "star_inequality" and seen < 200:
                p = dom[p]["new_idom"] if p in dom else ""
                seen += 1
            branch[n] = p if p in top else ("（共有）" if p == "star_inequality" else "（骨格より上・閉包の外）")

    os.makedirs(outdir, exist_ok=True)
    with open(os.path.join(outdir, "tree.tsv"), "w", encoding="utf-8") as f:
        f.write("name\tmodule\tkind\tconcept\tsubconcept\thow\tbranch\n")
        for n in sorted(nodes):
            f.write(f"{n}\t{mod[n]}\t{decls[n]['kind']}\t{con[n]}\t{sub[n]}\t{how[n]}\t{branch.get(n, '')}\n")

    # Markdown
    lines = []
    w = lines.append
    w("# 概念の木：grh-compact の New（版 1）\n")
    w("生成：`study/tools/concept_tree.py`。New の定義は読んで分類したもの（`assign-new-*.csv`）。"
      "Lib の定義はまだ読んでおらず、仮に Lib のフォルダを概念とした（「Lib：…」）。"
      "定義でない宣言（定理・instance）は、主張に現れる定義の概念から機械で決めた。木は見取り図で、数字だけを根拠に何かを決めない。\n")
    newn = [n for n in nodes if is_new[n]]
    hc = collections.Counter(how[n].split("：")[0].split("（")[0] for n in newn)
    w(f"- New の宣言（親に寄せた後）：{len(newn)}。決め方：" + "、".join(f"{k} {v}" for k, v in hc.most_common()))
    rel = sum(1 for n in newn if how[n].endswith("関係"))
    w(f"- うち「関係」：{rel}（{rel / len(newn):.1%}）。New の宣言で Lib の仮の概念に入ったもの："
      f"{sum(1 for n in newn if con[n].startswith(LIB_MARK))}")
    newcon = sorted({con[n] for n in hubs if is_new[n]})
    w(f"- New の概念：{len(newcon)}。小概念：{len({(con[n], sub[n]) for n in hubs if is_new[n] and sub[n]})}\n")

    # 概念の段（New の概念だけ）
    w("## 1. 概念の段と土台\n")
    w("段＝土台の概念へ下る最長の段数（0 が一番下）。土台は「この概念の定義の 5% 以上が使う概念」（Lib の仮の概念を含む）。\n")
    w("| 段 | 概念 | 定義 | New の宣言（全部） | 直接の土台（使う割合） |")
    w("|---:|---|---:|---:|---|")
    allcount = collections.Counter(con[n] for n in newn)
    for c in sorted(newcon, key=lambda c: (-LEVEL.get(c, 0), c)):
        direct = sorted(((E[(c, b)] / size[c], b) for b in up.get(c, ()) if size[c]), reverse=True)
        w(f"| {LEVEL.get(c, 0)} | {c} | {size[c]} | {allcount[c]} | " +
          "、".join(f"{b} {p:.0%}" for p, b in direct[:5]) + " |")
    w("")

    # 概念 × 枝
    if branch:
        w("## 2. 概念と議論の枝（支配木）\n")
        w("New の宣言を、概念と、`star_inequality` の下のどの枝に支配されるかで数える（枝は New の宣言 40 以上を支配するもの）。\n")
        bs = collections.Counter(branch.get(n, "") for n in newn)
        cols = [b for b, _ in bs.most_common() if b]
        short = {b: b.replace("Data.", "") for b in cols}
        w("| 概念 | " + " | ".join(short[b] for b in cols) + " |")
        w("|---|" + "---:|" * len(cols))
        cb = collections.Counter((con[n], branch.get(n, "")) for n in newn)
        for c in sorted(newcon, key=lambda c: -allcount[c]):
            w(f"| {c} | " + " | ".join(str(cb[(c, b)]) if cb[(c, b)] else "" for b in cols) + " |")
        w("")

    # 木
    w("## 3. 木（概念 → 小概念）\n")
    w("数は「定義 / New の宣言（全部）」。小概念は読んだ時に付けたもの（「関係」は機械が付けたもの）。\n")
    subs = collections.defaultdict(collections.Counter)
    subd = collections.defaultdict(collections.Counter)
    for n in newn:
        subs[con[n]][sub[n] or "（小概念なし）"] += 1
        if n in hubs:
            subd[con[n]][sub[n] or "（小概念なし）"] += 1
    for c in sorted(newcon, key=lambda c: (-LEVEL.get(c, 0), c)):
        w(f"### {c}（段 {LEVEL.get(c, 0)}、{size[c]} / {allcount[c]}）\n")
        for s, k in sorted(subs[c].items(), key=lambda kv: (kv[0].endswith("との関係"), -kv[1])):
            w(f"- {s}：{subd[c][s]} / {k}")
        w("")
    libc = collections.Counter(con[n] for n in newn if con[n].startswith(LIB_MARK))
    w("## 4. New の宣言が入った Lib の仮の概念\n")
    w("主張に Lib の定義しか現れない New の宣言。Lib を読んだら、ここが細かく分かれる。\n")
    for c, k in libc.most_common():
        w(f"- {c}：{k}")
    w("")
    with open(os.path.join(outdir, "tree.md"), "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")
    print("\n".join(lines[:8]))
    if missing:
        print("読んでいない New の定義：", len(missing), missing[:10])


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2].split(","), sys.argv[3])
