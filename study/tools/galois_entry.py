"""ガロア表現（とセルマー群、合同）がこの証明のどこから入るか。読むだけ。

使い方：python3 -I study/tools/galois_entry.py [grh|grh-compact ...]
  版ごとに study/data/<版>/galois-entry.md に書く（標準出力にも出す）。
- 表 1：証明の主な部品（young_diagram.KEYS）の閉包に入る宣言の数を、フォルダの群 GROUPS ごとに数える
  （Lib のガロア表現、Lib のガロアコホモロジー、New の合同とセルマー、Lib のジーゲル–ヴェイユ、Lib のヘッケの L 関数）。
- 入口：下界 C の閉包で、New の合同とセルマーのフォルダの外から中へ入る辺（使う側 → 使われる側）。
- 入口の主な定理の docstring と、C からの道。
辺は共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。
"""
import builtins
import collections
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from decl_graph import first_sentence  # noqa: E402
from depgraph import base, Graph, md_table  # noqa: E402
from young_diagram import KEYS  # noqa: E402

ROOT_DIR = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
GROUPS = [("Lib のガロア表現", ("Lib.GaloisRep",)), ("Lib のガロアコホモロジー", ("NumberTheory.ClassField.GaloisCohomology",)),
          ("New の合同・セルマー", ("New.Congruences", "New.Selmer")), ("Lib のジーゲル–ヴェイユ", ("AutomorphicTheory.ThetaLift.SiegelWeil",)),
          ("Lib のヘッケの L 関数", ("NumberTheory.ClassField.HeckeL",))]
LOWER = {"grh": "New.Data.integral_forms_long_of_targetIndexNorm_le", "grh-compact": "Data.integral_forms_long"}
CONG = ("New.Congruences", "New.Selmer")


def short(n):
    for pre in ("New.", "Data.", "Parameters."):
        n = n.removeprefix(pre)
    return n


def main():
    for ed in sys.argv[1:] or ["grh", "grh-compact"]:
        buf = []

        def print(*a):  # noqa: A001
            builtins.print(*a)
            buf.append(" ".join(str(x) for x in a))
        g = Graph(ed, drop_shared_proofs=True)
        print(f"## {ed}：ガロア表現はどこから入るか\n")
        rows = []
        for lab, name in KEYS[base(ed)]:
            try:
                r = g.resolve(name)
            except KeyError:
                continue
            c = g.closure([r])
            rows.append([lab, f"`{short(r)}`"] + [sum(1 for x in c if g.module(x).startswith(p)) for _, p in GROUPS])
        print("### 主な部品の閉包に入る宣言の数\n")
        print(md_table(["部品", "宣言"] + [l for l, _ in GROUPS], rows) + "\n")
        C = g.resolve(LOWER[base(ed)])
        cc = g.closure([C])
        cong = {x for x in cc if g.module(x).startswith(CONG)}
        ent = sorted({(x, y) for x in cc if g.is_new(x) and not g.module(x).startswith(CONG)
                      for y in g.succ[x] if y in cong})
        print(f"### 下界 C から合同・セルマーへの入口：{len(ent)} 本の辺\n")
        print(md_table(["使う側", "場所", "使われる側", "場所"],
                       [[f"`{short(x)}`", g.module(x).removeprefix("New."), f"`{short(y)}`", g.module(y).removeprefix("New.")]
                        for x, y in ent]) + "\n")
        for y in sorted({y for _, y in ent}):
            print(f"- `{short(y)}`：{first_sentence(ed, g.module(y), int(g.decls[y]['line']))}")
        print()
        big = max({y for _, y in ent}, key=lambda y: len(g.closure([y])), default=None)
        if big:
            print(f"閉包が一番大きい入口 `{short(big)}`（閉包 {len(g.closure([big]))}）への C からの道：" +
                  " → ".join(f"`{short(n)}`" for n in g.path(C, big)) + "\n")
        print("合同・セルマーの New のフォルダ（C の閉包の中）：" +
              "、".join(f"`{f.removeprefix('New.')}`（{k}）" for f, k in g.count_by(cong, level=3).most_common(10)) + "\n")
        open(os.path.join(ROOT_DIR, "study", "data", ed, "galois-entry.md"), "w", encoding="utf-8").write("\n".join(buf) + "\n")


if __name__ == "__main__":
    main()
