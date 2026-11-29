"""一変数の正規形の仮定（CM 格子の条件と d ≡ 7 mod 8）が、証明のどこで使われるか。読むだけ。

使い方：python3 -I study/tools/hypothesis_uses.py [grh|grh-compact ...]
  版ごとに study/data/<版>/nf-hypotheses.md に書く（標準出力にも出す）。
1. 仮定（構造体 CMLattice のフィールドと、PrimeSevenModEight.mod_eight）ごとに、根の閉包の中でそれを直接使う宣言。
2. 証明の要の補題（KEYS）ごとに、その閉包がどの仮定を含むか。
3. mod_eight が要の補題に届く道。
辺は共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。
"""
import builtins
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from depgraph import base, Graph, md_table  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
HYP = [("d ≡ 7 (mod 8)", "PrimeSevenModEight.mod_eight"), ("Λ は O_K で安定", "CMLattice.mul_mem_of_quadInt"),
       ("ωt, ω̄t ∉ Λ", "CMLattice.quadGen_mul_t_notMem"), ("2t ∈ Λ", "CMLattice.two_t_mem"), ("t ∉ Λ", "CMLattice.t_notMem"),
       ("℘''(t) = 2（g₂ の式）", "CMLattice.g₂_eq"), ("a₁² = 12℘(t)", "CMLattice.a₁_sq")]
CFG = {
    "grh": ("CMLattice.exists_exponent_tsum",
            ["CMLattice.norm_disc_eq_one", "CMLattice.norm_a₁_le_one", "CMLattice.expSubst_sub_rescale_mem",
             "CMLattice.exists_rescale_theta_eq_pow_mul_of_mem_quadInt", "CMLattice.insepDegree_piPrime_le",
             "CMLattice.exists_scaled_formalParam", "CMLattice.exists_rescale_theta_eq_pow_mul_one_add_smul",
             "CMLattice.expSubst_negLogThetaPart_sub_mem", "CMLattice.exists_functional_equation_exponentSeries",
             "CMLattice.norm_coeff_taylorVia_translatedX_eq_one"]),
    "grh-compact": ("CMLattice.exists_formal_parameter", []),
}


def short(n):
    return n.removeprefix("New.").removeprefix("CMLattice.")


def main():
    for ed in sys.argv[1:] or ["grh", "grh-compact"]:
        buf = []

        def print(*a):  # noqa: A001
            builtins.print(*a)
            buf.append(" ".join(str(x) for x in a))
        g = Graph(ed, drop_shared_proofs=True)
        root_name, keys = CFG[base(ed)]
        root = g.resolve(root_name)
        C = g.closure([root])
        print(f"## {ed}：一変数の正規形 `{short(root)}` の仮定の使われ方\n")
        hyps = []
        for label, name in HYP:
            try:
                hyps.append((label, g.resolve(name)))
            except KeyError:
                print(f"（{label}：`{name}` はこの版に無い）\n")
        rows = []
        for label, h in hyps:
            users = sorted(x for x in C if h in g.succ[x])
            rows.append([label, f"`{short(h)}`", "○" if h in C else "—",
                         "<br>".join(f"`{short(u)}`（{g.module(u)}）" for u in users) or "—"])
        print("### 仮定を直接使う宣言（根の閉包の中）\n")
        print(md_table(["仮定", "Lean", "閉包に入るか", "直接使う宣言"], rows) + "\n")
        if keys:
            rows = []
            for k in keys:
                c = g.closure([g.resolve(k)])
                rows.append([f"`{short(g.resolve(k))}`"] + ["○" if h in c else "·" for _, h in hyps])
            print("### 要の補題の閉包に入る仮定\n")
            print(md_table(["補題"] + [lab for lab, _ in hyps], rows) + "\n")
            me = dict(hyps).get("d ≡ 7 (mod 8)")
            if me:
                print("### d ≡ 7 (mod 8) が要の補題に届く道\n")
                for k in keys:
                    kk = g.resolve(k)
                    p = g.path(kk, me) if me in g.closure([kk]) else None
                    if p:
                        print("- " + " → ".join(f"`{short(x)}`" for x in p))
                print()
        out = os.path.join(ROOT, "study", "data", ed, "nf-hypotheses.md")
        open(out, "w", encoding="utf-8").write("\n".join(buf) + "\n")


if __name__ == "__main__":
    main()
