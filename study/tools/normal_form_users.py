"""正規形（⓪）を述べる宣言を、jet の評価のどれが使うか。読むだけ（出力は標準出力）。

使い方：python3 -I study/tools/normal_form_users.py [grh|grh-compact ...]
  標準出力に出し、版ごとに study/data/<版>/normal-form-users.md にも書く（HTML の節「jet の評価の証明の依存」の末尾）。
1. 正規形・フロベニウス合同のモジュール（MODULES）にある宣言ごとに、それを閉包に含む評価（jet_to_bounds.HEADS）。
2. ⓪ の閉包（New の中の辺だけでたどる）と、ほかの評価の閉包の共通部分の大きさと、そのフォルダ。
辺は共有の補助の証明を除いた見方。
"""
import builtins
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from depgraph import base, Graph, md_table  # noqa: E402
from jet_to_bounds import HEADS, short  # noqa: E402

MODULES = {
    "grh": ["New.Derivatives.Divisibility.NormalForm", "New.Derivatives.FormalGroup.FrobeniusCongruence",
            "New.Derivatives.FormalGroup.ThetaProducts"],
    "grh-compact": ["New.Curve.ThetaProducts", "New.Curve.FormalParameter"],
}


def main():
    for ed in sys.argv[1:] or ["grh", "grh-compact"]:
        buf = []

        def print(*a):  # noqa: A001
            builtins.print(*a)
            buf.append(" ".join(str(x) for x in a))
        g = Graph(ed, drop_shared_proofs=True)
        heads = {lab: g.resolve(h) for lab, h, _ in HEADS[base(ed)]}
        full = {lab: g.closure([h]) for lab, h in heads.items()}
        newcl = {lab: g.closure([h], ban={n for n in full[lab] if not g.is_new(n)}) for lab, h in heads.items()}
        print(f"## {ed}\n")
        rows = []
        for m in MODULES[base(ed)]:
            for n in sorted(x for x in g.nodes if g.module(x) == m and g.decls[x]["kind"] in ("thm", "def")):
                rows.append([f"`{short(n)}`", f"{m.removeprefix('New.')}:{g.decls[n]['line']}", g.decls[n]["kind"],
                             "".join(lab for lab in heads if n in full[lab]) or "—"])
        print(md_table(["宣言", "場所", "種類", "使う評価"], rows) + "\n")
        Z = newcl["⓪"]
        rows = []
        for lab in heads:
            if lab == "⓪":
                continue
            inter = Z & newcl[lab]
            rows.append([lab, len(newcl[lab]), len(inter), "、".join(f"{f}（{c}）" for f, c in g.count_by(inter, level=3).most_common(4))])
        print(f"⓪ の閉包（New）{len(Z)}。ほかの評価との共通部分：\n")
        print(md_table(["評価", "閉包（New）", "⓪ と共通", "共通部分のフォルダ"], rows) + "\n")
        out = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "data", ed, "normal-form-users.md")
        open(out, "w", encoding="utf-8").write("\n".join(buf) + "\n")


if __name__ == "__main__":
    main()
