"""ディレクトリ・ファイル（モジュール）・宣言の三つの水準の依存を突き合わせる。読むだけ。

使い方：python3 -I study/tools/deps_levels.py <接頭辞> <出力の Markdown> <出力の JSON>
例：python3 -I study/tools/deps_levels.py study/data/grh-compact/decls study/data/grh-compact/deps-levels.md study/data/grh-compact/deps-levels.json

材料（dump_decls.lean の生の出力）：
- <接頭辞>.modules.tsv：モジュールと、それが直接 import する本体のモジュール（ファイルの依存）
- <接頭辞>.decls.tsv・<接頭辞>.deps.tsv：宣言と、その型・値が使う本体の宣言（宣言の依存。自動生成の宣言も含めたまま）

見るもの：
1. 宣言の依存から作ったモジュールの辺 A → B（A の宣言が B の宣言を使う）が、全部 import の推移閉包に入っているか（Lean では必ず入る。入らなければ材料の誤り）。
2. 直接の import A → B のうち、宣言の水準で
   - 直接使う：A の宣言が B の宣言を使う
   - 経由で要る：A の宣言が使う宣言のうち、B を通らないと届かないものがある
   - 要らない候補：どちらでもない（記法・属性・simp の集合・インスタンスの探索のためだけの import もここに入るので、候補にとどまる）
3. ディレクトリ（2 段目のフォルダ）の水準：import から作ったフォルダの辺と、宣言から作ったフォルダの辺の比較。輪（強連結成分）の比較。
"""
import collections
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from summarize_decls import fold_parents  # noqa: E402


from summarize_decls import read_tsv  # noqa: E402


def folder(module, depth=2):
    parts = module.split(".")
    return ".".join(parts[:depth]) if len(parts) > depth else module


def sccs(nodes, succ):
    index, low, onstack, stack, out = {}, {}, set(), [], []
    c = [0]
    for s in sorted(nodes):
        if s in index:
            continue
        work = [(s, iter(sorted(succ.get(s, ()))))]
        index[s] = low[s] = c[0]
        c[0] += 1
        stack.append(s)
        onstack.add(s)
        while work:
            v, it = work[-1]
            pushed = False
            for w in it:
                if w not in index:
                    index[w] = low[w] = c[0]
                    c[0] += 1
                    stack.append(w)
                    onstack.add(w)
                    work.append((w, iter(sorted(succ.get(w, ())))))
                    pushed = True
                    break
                if w in onstack:
                    low[v] = min(low[v], index[w])
            if pushed:
                continue
            work.pop()
            if work:
                low[work[-1][0]] = min(low[work[-1][0]], low[v])
            if low[v] == index[v]:
                comp = []
                while True:
                    w = stack.pop()
                    onstack.discard(w)
                    comp.append(w)
                    if w == v:
                        break
                out.append(sorted(comp))
    return out


def main(pre, out_md, out_json):
    mods = {}
    for line in open(pre + ".modules.tsv", encoding="utf-8"):
        m, _, imps = line.rstrip("\n").partition("\t")
        mods[m] = imps.split()
    rows = {r["name"]: r for r in read_tsv(pre + ".decls.tsv")}
    parent = fold_parents(rows)
    # 宣言のモジュールは、親に寄せた宣言のモジュール。外の定数の補助の定理（親が None）は数えない
    decls = {n: rows[p]["module"] for n, p in parent.items() if p is not None}
    medge = collections.Counter()  # (A, B) -> 宣言の辺の本数
    targets = collections.defaultdict(set)  # A -> A の宣言が使う宣言のモジュール
    for r in read_tsv(pre + ".deps.tsv"):
        # 使う側は、実際にその宣言が作られたモジュール（後から作られる補助の定理は、作られたモジュールの宣言を使う）
        if parent.get(r["name"]) is None:
            continue
        a = rows[r["name"]]["module"]
        for x in r["type_deps"].split() + r["value_deps"].split():
            b = decls.get(x)
            if b and b != a:
                medge[(a, b)] += 1
                targets[a].add(b)

    # import の推移閉包
    clos = {}

    def closure(m):
        if m in clos:
            return clos[m]
        seen, stack = set(), list(mods.get(m, ()))
        while stack:
            x = stack.pop()
            if x not in seen:
                seen.add(x)
                stack.extend(mods.get(x, ()))
        clos[m] = seen
        return seen
    for m in mods:
        closure(m)

    # 1. 宣言の辺が import の閉包に入っているか
    outside = [(a, b) for (a, b) in medge if b not in clos.get(a, set())]

    # 2. 直接の import の分類
    imp_rows = []
    kinds = collections.Counter()
    for a, imps in mods.items():
        for b in imps:
            via_b = {b} | clos[b]
            via_others = set()
            for c in imps:
                if c != b:
                    via_others |= {c} | clos[c]
            if (a, b) in medge:
                k = "直接使う"
            elif any(t in via_b and t not in via_others for t in targets[a]):
                k = "経由で要る"
            else:
                k = "要らない候補"
            kinds[k] += 1
            imp_rows.append({"from": a, "to": b, "kind": k, "decl_edges": medge.get((a, b), 0)})
    total_pairs = sum(len(clos[m]) for m in mods)
    used_pairs = len(medge)

    # 3. ディレクトリの水準
    fimp = collections.Counter()
    fdec = collections.Counter()
    for a, imps in mods.items():
        for b in imps:
            fa, fb = folder(a), folder(b)
            if fa != fb:
                fimp[(fa, fb)] += 1
    for (a, b), k in medge.items():
        fa, fb = folder(a), folder(b)
        if fa != fb:
            fdec[(fa, fb)] += k
    folders = sorted({folder(m) for m in mods})
    s_imp = collections.defaultdict(set)
    s_dec = collections.defaultdict(set)
    for (a, b) in fimp:
        s_imp[a].add(b)
    for (a, b) in fdec:
        s_dec[a].add(b)
    comp_imp = [c for c in sccs(folders, s_imp) if len(c) > 1]
    comp_dec = [c for c in sccs(folders, s_dec) if len(c) > 1]
    only_imp = sorted((p for p in fimp if p not in fdec), key=lambda p: -fimp[p])
    only_dec = sorted((p for p in fdec if p not in fimp), key=lambda p: -fdec[p])
    # import のフォルダ辺のうち、推移的にも宣言で使われないもの（宣言の辺はフォルダの推移閉包で見る）
    fold_rows = [{"from": a, "to": b, "imports": fimp.get((a, b), 0), "decl_edges": fdec.get((a, b), 0)}
                 for (a, b) in sorted(set(fimp) | set(fdec))]

    # 書き出し
    L = []
    w = L.append
    w(f"# 依存の三つの水準の突き合わせ：`{pre}`\n")
    w("生成：`study/tools/deps_levels.py`。材料は `dump_decls.lean` の生の出力（`modules.tsv`、`deps.tsv`）。機械の集計。\n")
    w("## 1. 宣言の依存は、import の推移閉包に入っているか\n")
    w(f"- 宣言の辺から作ったモジュールの組：{used_pairs}。import の推移閉包の組：{total_pairs}"
      f"（宣言で実際に使われる組の割合 {used_pairs / total_pairs:.1%}）")
    w(f"- 閉包の外の組：{len(outside)}（0 でなければ材料の誤り）\n")
    w("## 2. 直接の import の分類（ファイルの水準）\n")
    n_imp = sum(kinds.values())
    w(f"直接の import（本体どうし）：{n_imp}\n")
    w("| 分類 | 本数 | 割合 |")
    w("|---|---:|---:|")
    for k in ("直接使う", "経由で要る", "要らない候補"):
        w(f"| {k} | {kinds[k]} | {kinds[k] / n_imp:.1%} |")
    w("")
    w("「要らない候補」は、宣言の依存からは要らないが、記法・属性・`simp` の集合・インスタンスのためかもしれない。`lake shake` で確かめる前の候補。\n")
    cand = collections.Counter(folder(r["from"]) for r in imp_rows if r["kind"] == "要らない候補")
    w("要らない候補の多いフォルダ（import する側）：" + "、".join(f"`{f}` {k}" for f, k in cand.most_common(10)) + "\n")
    w("## 3. ディレクトリの水準\n")
    w(f"- フォルダ（2 段目）：{len(folders)}。import から作ったフォルダの辺：{len(fimp)}。宣言から作った辺：{len(fdec)}")
    w(f"- import にだけある辺（その import を通って宣言を直接は使わない）：{len(only_imp)}。"
      f"宣言にだけある辺（直接の import は無く、推移的に届いて使う）：{len(only_dec)}")
    w(f"- 輪（2 つ以上のフォルダの強連結成分）：import の水準 {len(comp_imp)}、宣言の水準 {len(comp_dec)}")
    for c in comp_imp:
        w(f"    - import：{len(c)} フォルダ：" + "、".join(f"`{x}`" for x in c))
    for c in comp_dec:
        w(f"    - 宣言：{len(c)} フォルダ：" + "、".join(f"`{x}`" for x in c))
    w("")
    w("import にだけある辺（上位 20。数は import の本数）：\n")
    for p in only_imp[:20]:
        w(f"- `{p[0]}` → `{p[1]}`：{fimp[p]}")
    w("")
    w("宣言にだけある辺（上位 20。数は宣言の辺の本数）：\n")
    for p in only_dec[:20]:
        w(f"- `{p[0]}` → `{p[1]}`：{fdec[p]}")
    w("")
    with open(out_md, "w", encoding="utf-8") as f:
        f.write("\n".join(L) + "\n")
    json.dump({
        "summary": {"module_pairs_used": used_pairs, "module_pairs_closure": total_pairs,
                    "outside": len(outside), "imports": n_imp, "import_kinds": dict(kinds),
                    "folders": len(folders), "folder_edges_import": len(fimp), "folder_edges_decl": len(fdec),
                    "only_import": len(only_imp), "only_decl": len(only_dec),
                    "scc_import": comp_imp, "scc_decl": comp_dec},
        "imports": imp_rows, "folder_edges": fold_rows,
    }, open(out_json, "w", encoding="utf-8"), ensure_ascii=False)
    print("\n".join(L[:30]))


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2], sys.argv[3])
