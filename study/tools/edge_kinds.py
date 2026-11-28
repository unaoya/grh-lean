"""依存の辺を種類に分けて、star_inequality の下の構造を見直す。読むだけ。

使い方：python3 -I study/tools/edge_kinds.py <版のデータのフォルダ> <出力の Markdown> <出力の JSON>
例：python3 -I study/tools/edge_kinds.py study/data/grh-compact study/data/grh-compact/edge-kinds.md study/data/grh-compact/edge-kinds.json

辺 u → v（自動生成の宣言は親に寄せる）の種類：
- 主張：v が u の型（主張）に現れる。
- 存在を構成に：u が定義（def・instance・opaque。値を持つ定理でないもの）で、u の値の中で v（本体の定理）が
  `Exists.choose`・`Classical.choose` などで選ばれている（choose_uses.lean の出力 decls.choose.tsv）。
  数学的には「v の命題が成り立つこと」だけを使う（証明の無関係性）が、Lean の項は v の証明の定数を参照する。
- 定義の中の証明：u が定義で、v が定理だが、選ばれてはいない（添字の範囲、部分型の条件などの証明）。
- 証明：それ以外（定理の証明、定義の値が定義を使う）。

見方（どの辺でたどるか）：
- 全部：すべての辺。
- 存在を除く：「存在を構成に」の辺を除く。
- 定義の中の定理を除く：「存在を構成に」と「定義の中の証明」の辺を除く（定義は、定義と主張だけに依る）。
- 仮に整理の案 2 も：上に加えて、`Data.finrank_rows_ne_zero` → `Data.ramifiedColumns_fill_rows` の辺を除く
  （`study/notes/refactor-ideas.md` の案 2 を仮に当てた見方。実際のコードではない）。
"""
import collections
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from summarize_decls import read_tsv, fold_parents, resolve, role  # noqa: E402
from concept_tree import load  # noqa: E402
from graph_new import dominators  # noqa: E402

HYP = "仮に整理の案 2 も"
VIEWS = ["全部", "存在を除く", "定義の中の定理を除く", HYP]


def main(datadir, out_md, out_json):
    pre = os.path.join(datadir, "decls")
    decls, nodes, td, vd = load(pre)
    ROOT = resolve(nodes, "star_inequality", "New.star_inequality")
    ss = json.load(open(os.path.join(datadir, "star-structure.json"), encoding="utf-8"))
    MAIN = ss["root_uses"]  # star_inequality が直接使う枝の頂点
    TOOLS = {b["head"]: (b["label"] or b["head"]) for b in ss["branches"] if b["head"] not in MAIN and b["size"] >= 40}
    LABEL = {h: (role(h) or h) for h in MAIN}
    LABEL.update(TOOLS)
    raw_deps = {r["name"]: r["value_deps"].split() + r["type_deps"].split() for r in read_tsv(pre + ".deps.tsv")}
    rows = {r["name"]: r for r in read_tsv(pre + ".decls.tsv")}
    par = fold_parents(rows)
    mod = {n: decls[n]["module"] for n in nodes}
    isnew = {n: mod[n].startswith("New") for n in nodes}
    isthm = {n: decls[n]["kind"] == "thm" for n in nodes}

    chosen = collections.Counter()
    for r in read_tsv(pre + ".choose.tsv"):
        a, b = par.get(r["definition"]), par.get(r["theorem"])
        if not (a and b and a in nodes and b in nodes):
            continue
        if a != b:
            chosen[(a, b)] += int(r["count"])
        else:
            # 定義の中に書いた存在の証明（a._proof_N）を選んでいる。その証明が使う本体の定理を、存在を構成に使う辺とする
            for x in raw_deps.get(r["theorem"], []):
                y = par.get(x)
                if y and y in nodes and y != a and decls[y]["kind"] == "thm":
                    chosen[(a, y)] += int(r["count"])

    kind = {}
    for u in nodes:
        for v in (td[u] | vd[u]) & nodes:
            if v in td[u]:
                k = "主張"
            elif not isthm[u] and isthm[v]:
                k = "存在を構成に" if (u, v) in chosen else "定義の中の証明"
            else:
                k = "証明"
            kind[(u, v)] = k

    def succ_view(view):
        drop = {"全部": set(), "存在を除く": {"存在を構成に"}, "定義の中の定理を除く": {"存在を構成に", "定義の中の証明"},
                HYP: {"存在を構成に", "定義の中の証明"}}[view]
        s = collections.defaultdict(set)
        for (u, v), k in kind.items():
            if k not in drop:
                s[u].add(v)
        if view == HYP:
            for a_, b_ in (("Data.finrank_rows_ne_zero", "Data.ramifiedColumns_fill_rows"),):
                s[a_].discard(b_)
        return s

    L = []
    w = L.append
    w("# 依存の辺の種類と、star_inequality の下の構造\n")
    w("生成：`study/tools/edge_kinds.py`。材料は `decls.deps.tsv` と、Lean の環境から拾った `decls.choose.tsv`（`choose_uses.lean`）。機械の集計。\n")
    w("辺の種類：**主張**（型に現れる）／**存在を構成に**（定義の値の中で、本体の定理が `choose` で選ばれる）／"
      "**定義の中の証明**（定義の値の中の、選ばれない定理。添字の範囲などの証明）／**証明**（それ以外）。\n")

    # 1. 辺の数
    w("## 1. 辺の数\n")
    w("| 種類 | New → New | New → Lib | Lib → Lib |")
    w("|---|---:|---:|---:|")
    cnt = collections.Counter()
    for (u, v), k in kind.items():
        side = ("New" if isnew[u] else "Lib") + "→" + ("New" if isnew[v] else "Lib")
        cnt[(k, side)] += 1
    for k in ("主張", "証明", "定義の中の証明", "存在を構成に"):
        w(f"| {k} | {cnt[(k, 'New→New')]} | {cnt[(k, 'New→Lib')]} | {cnt[(k, 'Lib→Lib')]} |")
    w("")

    # 2. 存在を構成に使う定義
    w("## 2. 存在定理を選んで作る定義\n")
    w("定義の値の中で、本体の定理が `choose` で選ばれている所。データと性質に分ける整理（型 12）の候補。"
      "「主張で使う宣言」は、その定義を主張（型）に含む宣言の数。\n")
    users_t = collections.Counter()
    for (u, v), k in kind.items():
        if k == "主張":
            users_t[v] += 1
    w("| 定義 | モジュール | 選ばれる定理 | 定理のモジュール | 主張で使う宣言 | 定理は枝の頂点か |")
    w("|---|---|---|---|---:|---|")
    ch_rows = []
    for (a, b), k in sorted(chosen.items(), key=lambda kv: (not isnew[kv[0][0]], -users_t[kv[0][0]], kv[0])):
        if (a, b) not in kind or isthm[a]:
            continue  # 定理の証明の中の補助の定義（match_ など）を親の定理に寄せたものは除く
        ch_rows.append({"definition": a, "module": mod[a], "theorem": b, "theorem_module": mod[b], "users": users_t[a]})
        if isnew[a]:
            w(f"| `{a}` | {mod[a]} | `{b}` | {mod[b]} | {users_t[a]} | {LABEL.get(b, '')} |")
    w(f"\nLib の定義の分：{sum(1 for r in ch_rows if not r['module'].startswith('New'))} 件（表は `edge-kinds.json`）。\n")

    # 3. 見方ごとの到達
    w("## 3. 見方ごとに、C と A＋B から道具の枝に届くか\n")
    w("New の宣言だけを、その見方の辺でたどる。\n")
    mains_short = "／".join((LABEL[m].split("：")[0]) for m in MAIN)
    w(f"`{ROOT}` が直接使う枝（主な枝）：" + "、".join(f"{LABEL[m]}（`{m}`）" for m in MAIN) + "。各欄は、主な枝それぞれから届くか（○）届かないか（×）を、この順に並べたもの：" + mains_short + "\n")
    w("| 道具の枝 | " + " | ".join(VIEWS) + " |")
    w("|---|" + "---|" * len(VIEWS))
    reach_tbl = {}
    views_succ = {view: succ_view(view) for view in VIEWS}

    def reach(s, r):
        seen, st = {r}, [r]
        while st:
            x = st.pop()
            for y in s[x]:
                if isnew[y] and y not in seen:
                    seen.add(y)
                    st.append(y)
        return seen
    reach_cache = {(view, m): reach(views_succ[view], m) for view in VIEWS for m in MAIN}
    for t, lab in TOOLS.items():
        cells = []
        for view in VIEWS:
            hits = [t in reach_cache[(view, m)] for m in MAIN]
            cells.append("".join("○" if h else "×" for h in hits))
            reach_tbl.setdefault(lab, {})[view] = hits
        w(f"| {lab} | " + " | ".join(cells) + " |")
    w("\n○＝届く、×＝届かない。\n")

    # 4. 見方ごとの支配木の枝
    w("## 4. 見方ごとの、star_inequality の直下の枝\n")
    w("New の宣言だけの部分グラフで、`star_inequality` を根に支配木を作り、直下の枝（New の宣言 10 以上）を出す。\n")
    view_branches = {}
    for view in VIEWS:
        s = succ_view(view)
        sub = collections.defaultdict(set)
        R, st = {ROOT}, [ROOT]
        while st:
            x = st.pop()
            for y in s[x]:
                if isnew[y]:
                    sub[x].add(y)
                    if y not in R:
                        R.add(y)
                        st.append(y)
        idom = dominators(ROOT, sub, R)
        kids = collections.defaultdict(list)
        for v, d in idom.items():
            if v != ROOT:
                kids[d].append(v)
        size = {}
        order, st = [], [ROOT]
        while st:
            v = st.pop()
            order.append(v)
            st.extend(kids[v])
        for v in reversed(order):
            size[v] = 1 + sum(size[c] for c in kids[v])
        heads = sorted((c for c in kids[ROOT] if size[c] >= 10), key=lambda c: -size[c])
        shared = len(R) - 1 - sum(size[c] for c in heads)
        view_branches[view] = {"total": len(R), "heads": [[h, size[h]] for h in heads], "rest": shared}
        w(f"**{view}**：New の宣言 {len(R)}。枝：" + "、".join(f"{LABEL.get(h, '`' + h + '`')} {size[h]}" for h in heads) +
          f"。枝の外（共有と小さい枝）：{shared}\n")
    # 5. 小さい事実を重い枝で証明している候補
    w("## 5. 枝の頂点を、外から直接使う定理\n")
    w("「存在を除く」見方で、枝の外の New の定理が、道具の枝の頂点を証明で直接使っている所。主張が小さい（主張に現れる本体の宣言が少ない）"
      "ものは、小さな事実を重い定理で示している候補（例：`finrank_rows_ne_zero`）。\n")
    s = succ_view("存在を除く")
    w("| 使う定理 | モジュール | 使う枝の頂点 | 主張に現れる本体の宣言 |")
    w("|---|---|---|---:|")
    cand = []
    for u in nodes:
        if not isnew[u] or not isthm[u]:
            continue
        for t in TOOLS:
            if t in s[u] and kind.get((u, t)) == "証明":
                cand.append((len(td[u] & nodes), u, t))
    for k, u, t in sorted(cand)[:25]:
        w(f"| `{u}` | {mod[u]} | {TOOLS[t]} | {k} |")
    w("")
    with open(out_md, "w", encoding="utf-8") as f:
        f.write("\n".join(L) + "\n")
    json.dump({"counts": {f"{k}|{s_}": v for (k, s_), v in cnt.items()}, "chosen": ch_rows, "reach": reach_tbl,
               "branches": view_branches}, open(out_json, "w", encoding="utf-8"), ensure_ascii=False)
    print("\n".join(L))


if __name__ == "__main__":
    main(*sys.argv[1:4])
