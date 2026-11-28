"""Lib の各フォルダに、主定理・上界・下界からどれだけ届くか。良いひねりの存在（と compact ではラベルの剛性）を除くとどうなるか。読むだけ。

使い方：python3 -I study/tools/lib_arith_reach.py > study/data/lib-arith-reach.txt
両版（grh、grh-compact）について、Lib の 2 段目のフォルダごとに、宣言の数を出す：
  主定理 New.grh の閉包／上界 A・B の閉包／C の閉包／良いひねりの存在を取り除いて主定理からたどり直した閉包
  （compact はさらに、ラベルの剛性 Data.occurringLabels_subsingleton も取り除いた閉包）。
「取り除く」＝その宣言に入る辺を使わない（その宣言とその先には、ほかの道があれば届く）。
2026-11-28 にその場で書いて実行したものを、記録としてファイルにした（出力は同じ）。
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from bound_composition import edges  # noqa: E402
from summarize_decls import resolve  # noqa: E402

CFG = {"grh": dict(up=["Data.span_short_integralRamified_eq_top", "Data.indexLe_normalizedPoincare", "Data.enough_forms"],
                   C="Data.integral_forms_long", ban1=["exists_isRegularFamily"], ban2=None),
       "grh-compact": dict(up=["Data.span_short_ramifiedColumns", "Data.enough_forms", "Data.exists_family_covolumeSq_le"],
                           C="Data.integral_forms_long", ban1=["exists_isFitFamily"],
                           ban2=["exists_isFitFamily", "Data.occurringLabels_subsingleton"])}


def main():
    for ed, c in CFG.items():
        decls, nodes, succ = edges("study/data/" + ed, "全部")
        mod = lambda n: decls[n]["module"]
        fol = lambda n: ".".join(mod(n).split(".")[:2])
        R = lambda h: resolve(nodes, h, "New." + h)

        def reach(roots, ban=()):
            ban = {R(b) for b in ban}
            s = set(roots)
            st = list(roots)
            while st:
                x = st.pop()
                for y in succ[x]:
                    if y not in s and y not in ban:
                        s.add(y)
                        st.append(y)
            return s
        root = R("grh")
        full = reach([root])
        up = reach([R(h) for h in c["up"]])
        low = reach([R(c["C"])])
        cut1 = reach([root], c["ban1"])
        cut2 = reach([root], c["ban2"]) if c["ban2"] else None
        print(f"## {ed}  （主定理 {root}、除くもの1 {c['ban1']}{'、除くもの2 ' + str(c['ban2']) if c['ban2'] else ''}）")
        hdr = "| Lib フォルダ | 主定理の閉包 | 上界 A・B の閉包 | C の閉包 | よいひねりの存在を除いて届く |" + (" ＋ラベルの剛性も除いて届く |" if cut2 else "")
        print(hdr)
        print("|---|" + "---:|" * (5 if cut2 else 4))
        for f in sorted({fol(n) for n in full if mod(n).startswith("Lib")}):
            cnt = lambda S: sum(1 for n in S if fol(n) == f)
            print(f"| {f} | {cnt(full)} | {cnt(up)} | {cnt(low)} | {cnt(cut1)} |" + (f" {cnt(cut2)} |" if cut2 else ""))
        print()


if __name__ == "__main__":
    main()
