"""jet の四つの評価から上界・下界の不等式を出す段（橋の段）の宣言と依存。読むだけ。

使い方：python3 -I study/tools/jet_to_bounds.py [grh|grh-compact ...]
  標準出力に出し、版ごとに study/data/<版>/jet-to-bounds.md にも書く（HTML の節「jet から上界・下界へ」の材料）。

橋の段 = 上界（または下界）の根の閉包のうち、jet の評価の頂点（HEADS）のどれかを使う宣言（頂点そのものは除く）。
つまり、根から頂点への道の上にある宣言。jet の評価の中身と、jet を通らない材料（シーソー、ポアンカレ級数、
ガロア表現など）は箱として扱う。表には、各宣言が届く頂点と、直接使う「橋の外の New の定理」の数（ほかの材料の入り口）を出す。
頂点は study/notes/code-analysis.md の「jet の四つの評価」の表と同じ。辺は共有の補助の証明を除いた見方。
"""
import builtins
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from deduction_layer import LOWER, UPPER  # noqa: E402
from depgraph import base, Graph, md_table  # noqa: E402

HEADS = {
    "grh": [("⓪", "CyclotomicTower.Parameters.hasNormalForm_atRoot", "準備：正規形（フロベニウス合同）"),
            ("①", "CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination", "大きさ ≤ s_∞"),
            ("②", "New.Data.CriticalPair.exists_log_norm_map_norm_sq_trivialLift_eq_add_sum_jetSize", "大きさ = s_∞（L 値）"),
            ("③", "CyclotomicTower.Parameters.norm_schurJet_jetSeries_le_of_charges", "jet の付値 ≥ s_fin"),
            ("③′", "CyclotomicTower.Parameters.mem_raises_predictedDivisibility_factorialLoss", "持ち上げ一本の付値 ≥ s_fin"),
            ("④", "sharpnessVacuumScale_spec", "付値 ≤ s_fin（鋭さ）")],
    "grh-compact": [("⓪", "thetaProducts_normal_form", "準備：正規形"),
                    ("①", "norm_jet_le_of_isAdmissibleComb", "大きさ ≤ s_∞"),
                    ("②", "Data.Pair.log_norm_map_norm_sq_trivialLift", "大きさ = s_∞（L 値）"),
                    ("③′", "Data.IsGoodDatum.mem_raises", "持ち上げ一本の付値 ≥ s_fin"),
                    ("④", "Data.depth_indicator_jet", "付値 ≤ s_fin（鋭さ）")],
}


def short(n):
    return n.removeprefix("New.").removeprefix("Data.").removeprefix("Parameters.")


def main():
    for ed in sys.argv[1:] or ["grh", "grh-compact"]:
        buf = []

        def print(*a):  # noqa: A001
            builtins.print(*a)
            buf.append(" ".join(str(x) for x in a))
        g = Graph(ed, drop_shared_proofs=True)
        us = g.users()
        heads = [(lab, g.resolve(h), what) for lab, h, what in HEADS[base(ed)]]
        hset = {h for _, h, _ in heads}
        # 各頂点を使う宣言（祖先）
        anc = {}
        for lab, h, _ in heads:
            a, st = {h}, [h]
            while st:
                x = st.pop()
                for y in us.get(x, ()):
                    if y not in a:
                        a.add(y)
                        st.append(y)
            anc[lab] = a
        print(f"## {ed}\n")
        print("jet の評価の頂点：" + "、".join(f"{lab} `{short(h)}`（{what}）" for lab, h, what in heads) + "\n")
        print("（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。）\n")
        hcl = {lab: g.closure([h]) for lab, h, _ in heads}
        # 評価どうしの依存（評価の証明が別の評価を使う）
        print("#### 評価どうしの依存\n")
        hh = [[lab, "、".join(l2 for l2, h2, _ in heads if h2 != h and h2 in hcl[lab]) or "—"] for lab, h, _ in heads]
        print(md_table(["評価", "証明の中で使う評価"], hh) + "\n")
        for side, roots in (("上界", UPPER[base(ed)]), ("下界", LOWER[base(ed)])):
            rs = [g.resolve(r) for r in roots]
            C = g.closure(rs)
            used = [lab for lab, h, _ in heads if h in C]
            hd = {lab: h for lab, h, _ in heads}
            inner = set().union(*(hcl[lab] for lab in used))  # 評価の証明の中身
            B = {x for x in C if x not in hset and x not in inner and any(x in anc[lab] for lab in used)}
            # 評価を直接使うか（評価の中身を通らずに）
            direct = {lab for lab in used if any(hd[lab] in g.succ[x] for x in B)}
            rcl = {r: g.closure([r]) for r in rs}
            print(f"### {side}（根：" + "、".join(f"`{short(r)}`" for r in rs) + "）\n")
            print("使う評価：" + "、".join(used) + "（橋の段が直接使うのは " + "、".join(l for l in used if l in direct)
                  + (("。" + "、".join(l for l in used if l not in direct) + " は別の評価の証明の中でだけ使う") if direct != set(used) else "")
                  + "）。使わない評価：" + ("、".join(lab for lab, _, _ in heads if lab not in used) or "なし")
                  + f"。橋の段の宣言 {len(B)}（定理 {sum(g.decls[x]['kind'] == 'thm' for x in B)}）。"
                  "評価の証明の中にある宣言は橋に数えない。\n")
            rows = []
            for x in sorted(B, key=lambda n: (g.module(n), n)):
                reach = "".join(lab for lab in used if x in anc[lab])
                other = [y for y in g.succ[x] if y not in B and y not in hset and g.is_new(y)
                         and g.decls[y]["kind"] == "thm" and not any(y in anc[lab] for lab in used)]
                d = g.decls[x]
                ln = int(d["end_line"]) - int(d["line"]) + 1 if d.get("end_line") else ""
                ur = "、".join(short(r) for r in rs if x in rcl[r]) if len(rs) > 1 else ""
                rows.append([f"`{short(x)}`", f"{g.module(x)}:{d['line']}", d["kind"], ln, reach, len(other)]
                            + ([ur] if len(rs) > 1 else []))
            print(md_table(["宣言", "場所", "種類", "行数", "届く評価", "ほかの材料（New の定理、直接）"]
                           + (["使う根"] if len(rs) > 1 else []), rows) + "\n")
            # 図：推移的な辺を除き（推移簡約）、フォルダごとに枠でまとめる
            nodes = B | {hd[lab] for lab in used}
            succ = {x: (g.succ[x] & nodes) - {x} for x in nodes}
            for lab in used:  # 評価どうしの辺
                succ[hd[lab]] = {hd[l2] for l2 in used if l2 != lab and hd[l2] in hcl[lab]}
            reach_ = {}

            def rc(x):
                if x not in reach_:
                    reach_[x] = set()
                    r = set()
                    for y in succ[x]:
                        r |= {y} | rc(y)
                    reach_[x] = r
                return reach_[x]
            red = {x: {y for y in succ[x] if not any(y in rc(z) for z in succ[x] if z != y)} for x in nodes}
            ids = {n: f"n{i}" for i, n in enumerate(sorted(nodes))}
            lab_of = {h: lab for lab, h, _ in heads}
            # 枠はフォルダごと（根ごとの枠は重なって見にくいので、どの根が使うかは表の「使う根」に出す）
            key = lambda n: g.folder(n, 3).removeprefix("New.")
            groups = {}
            for n in sorted(B):
                groups.setdefault(key(n), []).append(n)
            print("```mermaid\nflowchart TD")
            for k, (gname, ms) in enumerate(sorted(groups.items())):
                print(f'  subgraph g{k}["{gname}"]')
                for n in ms:
                    print(f'    {ids[n]}[["{short(n)}"]]' if n in rs else f'    {ids[n]}["{short(n)}"]')
                print("  end")
            print('  subgraph gj["jet の評価"]')
            for lab in used:
                print(f'    {ids[hd[lab]]}(["{lab} {short(hd[lab])}"])')
            print("  end")
            for x in sorted(nodes):
                for y in sorted(red[x]):
                    print(f"  {ids[x]} --> {ids[y]}")
            # 評価の証明の中の補題を直接使う辺（点線。行き先は、その補題を含む一番小さい評価）
            allanc = set().union(*(anc[lab] for lab in used))
            for x in sorted(B):
                for y in sorted(g.succ[x]):
                    if y in inner and y not in hset and y in allanc:
                        lab = min((l for l in used if y in hcl[l]), key=lambda l: len(hcl[l]))
                        print(f'  {ids[x]} -.->|"中の {short(y)}"| {ids[hd[lab]]}')
            print("```\n")
            print("図は推移的な辺を除いた（x → y → z があるとき x → z を描かない）。二重枠が根、丸が jet の評価、"
                  "評価どうしの矢印は「証明の中で使う」。点線は、評価の証明の中にある補題を直接使う辺。\n")
        out = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "data", ed, "jet-to-bounds.md")
        open(out, "w", encoding="utf-8").write("\n".join(buf) + "\n")


if __name__ == "__main__":
    main()
