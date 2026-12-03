"""標準データのテータ級数の「辞書」（grh の exists_jetSeries_map_eq_thetaProd_pow_mul）の証明を部品に分け、
部品ごとの閉包の大きさと、どの部品だけが使う宣言か（固有の部分）を数える。あわせて、辞書を使う宣言を数える。

使い方：python3 dictionary_parts.py   →  study/data/grh/dictionary-parts.md
辺の見方：全部の辺、ほかの宣言が作った補助の証明だけを通る辺は除く（drop_shared_proofs=True）。
部品の振り分け（PARTS）は Claude の判断。
"""
import collections
import os
import sys

ED = sys.argv[1] if len(sys.argv) > 1 else "grh"  # 版（既定は grh）

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from depgraph import Graph, md_table, STUDY  # noqa: E402

ROOT = "CyclotomicTower.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul"

# 部品：名前 → (役割, 根の宣言)
PARTS = collections.OrderedDict([
    ("A 枠から θ の積の引き戻し", ("(a) 恒等式：タイトなフレームの一次写像で θ の積を引き戻し、テータ関数にして、ヴェイユのモデルのベクトル F を作る",
        ["CyclotomicTower.Parameters.exists_isResolutionProduct_of_isTightFrame"])),
    ("B 真空の展開（フーリエ反転）", ("(a) 恒等式＋(b) 係数の整数性：整な真空を F の平行移動の p 整な一次結合に書く",
        ["CyclotomicTower.Parameters.intVacuum_eq_sum_of_fourierRepresentatives"])),
    ("C 一つの曲線の整数性", ("(b) 整数性：θ の平行移動を δ̄ 倍した点で読むと θ^N × 整な級数",
        ["ThetaFunction.CMLattice.twistedTranslateThetaProdQuotient_spec"])),
    ("D フレームの存在（p と素な長さ）", ("(c) と前提：長さが p と素なタイトなフレーム",
        ["CyclotomicTower.Parameters.isTightFrame_sumElim_inv_pow_orbit"])),
    ("E 分解の整数性", ("(c) 恒等の分解 u_j が p の上で整",
        ["CyclotomicTower.Parameters.finiteImage_singleCoordDivVector_mem", "ThetaFunction.IsTightFrame.isResolution"])),
    ("F つなぎ", ("有理点への置き換え、周期への写り、thetaMultiples への所属",
        ["CyclotomicTower.Parameters.exists_rho_finiteImage_family_eq_and_mem_integralAfter",
         "CyclotomicTower.Parameters.mul_neg_sum_mul_conj_mem_cmCurve_lattice",
         "CyclotomicTower.Parameters.mem_formsWithIntegralJetQuotient_of_jetSeries_eq_prod",
         "CyclotomicTower.Parameters.finHeisenbergOp_rho_eq_smul"])),
])


def main():
    g = Graph(ED, drop_shared_proofs=True)
    root = g.resolve(ROOT)
    total = g.closure([root])
    clos = {k: g.closure([g.resolve(r) for r in v[1]]) for k, v in PARTS.items()}
    union = set().union(*clos.values())
    out = ["# grh：辞書（exists_jetSeries_map_eq_thetaProd_pow_mul）の部品ごとの大きさ", "",
           "生成：`study/tools/dictionary_parts.py`。辺は全部、補助の証明だけを通る辺は除く。部品の振り分けは Claude の判断。", "",
           f"辞書の閉包：New {sum(g.is_new(x) for x in total)}、Lib {sum(not g.is_new(x) for x in total)}。"
           f"部品の閉包の和に入らない宣言（辞書の証明の本体など）：{len(total - union)}。", ""]
    stmt = g.closure(list(g.type_deps[root] & g.nodes))
    proof_only = total - stmt
    out += ["## 主張だけで要る部分と、証明だけで要る部分", "",
            f"主張（型）の閉包：New {sum(g.is_new(x) for x in stmt)}、Lib {sum(not g.is_new(x) for x in stmt)}（主な Lib："
            + "、".join(f"{m} {n}" for m, n in collections.Counter(g.folder(x, 3) for x in stmt if not g.is_new(x)).most_common(8)) + "）。",
            "",
            f"証明だけで要る部分（閉包 − 主張の閉包）：New {sum(g.is_new(x) for x in proof_only)}、Lib {sum(not g.is_new(x) for x in proof_only)}（主な Lib："
            + "、".join(f"{m} {n}" for m, n in collections.Counter(g.folder(x, 3) for x in proof_only if not g.is_new(x)).most_common(10)) + "）。"
            "どんな別の証明に変えても、閉包から外せるのはこの部分だけ。", "", "## 部品ごと", ""]
    rows = []
    for k, (role, roots) in PARTS.items():
        c = clos[k]
        others = set().union(*(clos[j] for j in PARTS if j != k))
        own = c - others
        lib = collections.Counter(g.folder(x, 3) for x in own if not g.is_new(x)).most_common(4)
        rows.append([k, role, ", ".join(f"`{r.split('.')[-1]}`" for r in roots),
                     str(sum(g.is_new(x) for x in c)), str(sum(not g.is_new(x) for x in c)),
                     str(sum(g.is_new(x) for x in own)), str(sum(not g.is_new(x) for x in own)),
                     "、".join(f"{m} {n}" for m, n in lib)])
    out.append(md_table(["部品", "役割", "根", "閉包 New", "閉包 Lib", "固有 New", "固有 Lib", "固有の Lib の主なモジュール"], rows))
    # 部品の根を禁じて辞書からたどり直すと、閉包からいくつ減るか（その部品を別の証明に置き換えたときに外れうる量の目安）
    out += ["", "## 部品を外したときに辞書の閉包から減る宣言", "",
            "部品の根に入らないで辞書からたどり直した閉包と、元の閉包の差。根を別の証明に置き換え、その証明が何も使わないとしたときに外れる量の上限の目安。", ""]
    rows = []
    for k, (role, roots) in PARTS.items():
        rest = g.closure([root], ban=[g.resolve(r) for r in roots])
        gone = total - rest
        lib = collections.Counter(g.folder(x, 3) for x in gone if not g.is_new(x)).most_common(5)
        rows.append([k, str(sum(g.is_new(x) for x in gone)), str(sum(not g.is_new(x) for x in gone)),
                     "、".join(f"{m} {n}" for m, n in lib)])
    out.append(md_table(["部品", "減る New", "減る Lib", "減る Lib の主なモジュール"], rows))
    both = g.closure([root], ban=[g.resolve(r) for k in ("A 枠から θ の積の引き戻し", "B 真空の展開（フーリエ反転）") for r in PARTS[k][1]])
    gone = total - both
    out += ["", f"A と B を両方外すと：New {sum(g.is_new(x) for x in gone)}、Lib {sum(not g.is_new(x) for x in gone)} 減る（主な Lib："
            + "、".join(f"{m} {n}" for m, n in collections.Counter(g.folder(x, 3) for x in gone if not g.is_new(x)).most_common(6)) + "）。"]
    # 共有の大きさ
    out += ["", "## 部品の閉包の重なり（Lib の宣言数）", ""]
    ks = list(PARTS)
    rows = []
    for a in ks:
        rows.append([a] + [str(sum(not g.is_new(x) for x in clos[a] & clos[b])) for b in ks])
    out.append(md_table(["", *[k.split()[0] for k in ks]], rows))
    # 使う側
    users = g.users()
    direct = sorted(users.get(root, ()))
    rev = set()
    st = [root]
    while st:
        x = st.pop()
        for u in users.get(x, ()):
            if u not in rev:
                rev.add(u)
                st.append(u)
    out += ["", "## 辞書を使う宣言", "",
            f"直接使う宣言（{len(direct)}）：" + "、".join(f"`{d}`（{g.module(d)}）" for d in direct), "",
            f"辞書に依存する宣言の数（逆向きの閉包）：{len(rev)}（New {sum(g.is_new(x) for x in rev)}）。", ""]
    ms = collections.Counter(g.module(x) for x in rev if g.is_new(x)).most_common(15)
    out.append(md_table(["モジュール", "依存する宣言"], [[m, str(n)] for m, n in ms]))
    # 一段上の利用者（直接の利用者を使う宣言）
    out += ["", "直接の利用者を使う宣言：", ""]
    for d in direct:
        out.append(f"- `{d}` ← " + "、".join(f"`{u}`" for u in sorted(users.get(d, ()))))
    path = os.path.join(STUDY, "data", ED, "dictionary-parts.md")
    open(path, "w", encoding="utf-8").write("\n".join(out) + "\n")
    print("wrote", path)


if __name__ == "__main__":
    main()
