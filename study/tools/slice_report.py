"""一つの概念（名前空間）に関わる宣言の分布と依存。読むだけ。

使い方：python3 -I study/tools/slice_report.py <版のデータのフォルダ> <名前空間> <主張に現れたら拾う定義（カンマ区切り）> <入口の宣言（カンマ区切り）> <出力の Markdown>
例：python3 -I study/tools/slice_report.py study/data/grh ProductFormula.TwistedLattice \
      ProductFormula.TwistedLattice.CovolumeLe,New.Data.targetIndexNorm,ProductFormula.TwistedLattice.volume \
      New.star_inequality,New.Data.mul_totalRemainder_le_of_short_target_family,New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top \
      study/data/grh/slice-twisted-lattice.md

出すもの：
1. 名前空間の宣言：ファイル別の数、定義と定理。
2. 名前空間の定理：行、主定理（star_inequality）の閉包に入るか、名前空間の中で直接使う定理、名前空間の外から直接使う宣言。
3. 名前空間の外で、主張（型）に指定の定義が現れる宣言。
4. 入口の宣言ごとの閉包の大きさ（全体と New）。
"""
import collections
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from concept_tree import load  # noqa: E402
from summarize_decls import resolve  # noqa: E402


def main(datadir, ns, keys, anchors, out):
    decls, nodes, td, vd = load(os.path.join(datadir, "decls"))
    kind = {n: decls[n]["kind"] for n in nodes}
    mod = {n: decls[n]["module"] for n in nodes}
    succ = {n: (td[n] | vd[n]) & nodes for n in nodes}

    def reach(r):
        s, st = {r}, [r]
        while st:
            x = st.pop()
            for y in succ[x]:
                if y not in s:
                    s.add(y)
                    st.append(y)
        return s
    root = resolve(nodes, "star_inequality", "New.star_inequality")
    star = reach(root)
    T = {n for n in nodes if n == ns or n.startswith(ns + ".")}
    users = collections.defaultdict(set)
    for u in nodes:
        for v in succ[u]:
            if v in T and u not in T:
                users[v].add(u)
    sh = lambda n: n.replace(ns + ".", "·").replace("New.", "")
    L = []
    w = L.append
    w(f"# `{ns}` に関わる宣言の分布と依存\n")
    w("生成：`study/tools/slice_report.py`。機械の集計。依存は型か値に現れること（自動生成は親に寄せる）。\n")
    w("## 1. 名前空間の宣言\n")
    w(f"- 宣言 {len(T)}（定義 {sum(kind[n] != 'thm' for n in T)}、定理 {sum(kind[n] == 'thm' for n in T)}）")
    w("- ファイル：" + "、".join(f"`{m}` {k}" for m, k in collections.Counter(mod[n] for n in T).most_common()))
    w("- 定義：" + "、".join(f"`{sh(n)}`" for n in sorted(T) if kind[n] != "thm"))
    w("")
    w(f"## 2. 名前空間の定理（行の順）\n")
    w(f"★ は `{root}` の閉包に入るもの。\n")
    w("| 行 | 定理 | ★ | 名前空間の中で直接使う定理 | 名前空間の外から直接使う宣言 |")
    w("|---:|---|---|---|---|")
    for n in sorted((n for n in T if kind[n] == "thm"), key=lambda n: int(decls[n]["line"] or 0)):
        inner = sorted(sh(m) for m in succ[n] if m in T and kind[m] == "thm")
        outer = sorted(sh(u) for u in users[n])
        w(f"| {decls[n]['line']} | `{sh(n)}` | {'★' if n in star else ''} | " + "、".join(f"`{x}`" for x in inner) +
          " | " + "、".join(f"`{x}`" for x in outer) + " |")
    w("")
    w("## 3. 名前空間の外で、主張に指定の定義が現れる宣言\n")
    w("指定の定義：" + "、".join(f"`{k}`" for k in keys) + "\n")
    w("| 宣言 | 種類 | モジュール | 主張に現れる定義 | ★ |")
    w("|---|---|---|---|---|")
    for n in sorted(nodes, key=lambda n: (mod[n], n)):
        if n in T:
            continue
        hit = [k for k in keys if k in td[n]]
        if hit:
            w(f"| `{sh(n)}` | {kind[n]} | {mod[n]} | " + "、".join(f"`{sh(k)}`" for k in hit) + f" | {'★' if n in star else ''} |")
    w("")
    w("## 4. 入口の宣言ごとの閉包\n")
    w("| 宣言 | 閉包 | うち New |")
    w("|---|---:|---:|")
    for a in anchors:
        if a in nodes:
            s = reach(a)
            w(f"| `{sh(a)}` | {len(s)} | {sum(1 for x in s if mod[x].startswith('New'))} |")
    w("")
    with open(out, "w", encoding="utf-8") as f:
        f.write("\n".join(L) + "\n")
    print("\n".join(L[:8]))


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2], sys.argv[3].split(","), sys.argv[4].split(","), sys.argv[5])
