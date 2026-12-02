/-
# 余長を量として定義する（案）

何の案か
  付値整域 O（分数体 K、付値 v : K → ℝ ∪ {∞}。離散でなくてよい）。M は階数 r の自由加群（基底 b）、
  N は任意の部分加群。量

      colength(M, N) := inf { v(det m) : m ∈ M_r(O),  m • b ⊂ N }        （∈ [0, ∞]）

  を定義する。下では、ノルム（乗法の形、`indexNorm = sup ‖det m‖ ∈ [0, 1]`）で書く。
  対象の環は `embValRing`（= ι.integers。ノルムは ‖ιₚ ·‖）を想定。一般の付値環では値群が抽象になる。

well-defined であること
  * 基底によらない：基底の取り替えは GL_r(O)、det は単元で、ノルムは変わらない。
  * N ≤ M でなくてよい：`ColengthDvd M N z ↔ ColengthDvd M (M ⊓ N) z`（M の元の結合は M に入る）。
    だから N は M ⊓ N に取り替えてよい。量も M ⊓ N だけで決まる。
  * M ⊓ N が有限生成（すると自由）で階数 r の時：M ⊓ N の基底 b' = A • b と書くと
    colength = v(det A)、実現される（m = A）。M/(M ⊓ N) ≅ ⊕ O/(d_i)（スミス標準形）で
    colength = Σ v(d_i) = v(Fitt₀)。離散付値環では長さ（`ColengthDvd.relLength_le` と整合）。
  * M ⊓ N が有限生成でない時：inf は実現されないことがある（例：M = O、N = 極大イデアル 𝔪、
    値群 ℚ。colength = 0 だが `ColengthDvd O 𝔪 1` は偽）。だから一般には
        ColengthDvd M N z  ⟹  colength ≤ v(z)、    colength < v(z)  ⟹  ColengthDvd M N z
    で、等号の所は「実現されるか」による。有限生成なら `↔ colength ≤ v(z)`。
  * M ⊓ N の階数が r より小さい時：colength = ∞（indexNorm = 0）。
  * M が自由でない（ねじれがある、有限生成でない）時：この定義は使わない。主不等式の道筋で
    そうなるのは、単因子の定理の一般の主張（M = f.range、f は単射と仮定していない）だけ。
    当てはめる所では f は単射（`sourceFormOfValues`）。

コンパイルしていない。参考の材料。

依存する既存の宣言
  * `New.ColengthDvd`、`.trans`、`.comap`、`.map`、`.comp`、`.of_det_dvd`、`IsOntoUpToColength`
      New/Lattice/Colength.lean:39、:53、:68、:78、:95、:206、:108
  * `New.embValRing`  Lib/Adelic/AutomorphicForms/PAdicGauge.lean:182
  * `New.IsValuationPair.smith_normal_form`  Lib/General/LinearAlgebra/IntegralLattices.lean:297
  * ClaimB.lean の `free_of_finite_of_torsionFree`

`sorry` の所と理由（どれも書いていない。数学は注釈のとおり）
  * `colengthDvd_iff_inf`：定義から直接。易しい。
  * `norm_le_indexNorm_of_colengthDvd`：Φ = b に当てるだけ。易しい。
  * `colengthDvd_of_lt_indexNorm`：m を取り、`ColengthDvd.of_det_dvd`（スミス）と `.map`。中くらい。
  * `indexNorm_eq_norm_det`：N の元は b' の O 結合、だから m = m' * A、‖det m‖ ≤ ‖det A‖。易しい。
  * 規則（`indexNorm_trans` ほか）：下の注釈。
-/
import New.Lattice.Colength
import Lib.Adelic.AutomorphicForms.PAdicGauge

namespace New.IndexDraft

open Matrix Module

variable {p : ℕ} [Fact p.Prime] [PadicPlace p] {V : Type*} [AddCommGroup V] [Module embValRing V]

/-- N は M ⊓ N に取り替えてよい。 -/
theorem colengthDvd_iff_inf {M N : Submodule embValRing V} {z : embValRing} :
    ColengthDvd M N z ↔ ColengthDvd M (M ⊓ N) z := by
  sorry

/-- 基底 b を持つ自由加群 M = span b と、部分加群 N の、指数のノルム：
b を N に運ぶ整な行列の行列式のノルムの上限。余長は `-logb p indexNorm`。 -/
noncomputable def indexNorm {r : ℕ} (b : Fin r → V) (N : Submodule embValRing V) : ℝ :=
  sSup {x : ℝ | ∃ m : Matrix (Fin r) (Fin r) embValRing,
    (∀ i, ∑ k, m i k • b k ∈ N) ∧ x = ‖PadicPlace.ιₚ (m.det : ℂ)‖}

/-- 述語 ⟹ 量。 -/
theorem norm_le_indexNorm_of_colengthDvd {r : ℕ} {b : Fin r → V}
    {N : Submodule embValRing V} {z : embValRing}
    (h : ColengthDvd (Submodule.span embValRing (Set.range b)) N z) :
    ‖PadicPlace.ιₚ (z : ℂ)‖ ≤ indexNorm b N := by
  sorry

/-- 量 ⟹ 述語（狭義の不等号）。b は一次独立。 -/
theorem colengthDvd_of_lt_indexNorm {r : ℕ} {b : Fin r → V}
    (hb : LinearIndependent embValRing b) {N : Submodule embValRing V} {z : embValRing}
    (h : ‖PadicPlace.ιₚ (z : ℂ)‖ < indexNorm b N) :
    ColengthDvd (Submodule.span embValRing (Set.range b)) N z := by
  sorry

/-- M ⊓ N が基底 b' = A • b を持てば、indexNorm = ‖det A‖（実現される）。
この時 `ColengthDvd M N z ↔ ‖z‖ ≤ ‖det A‖ ↔ det A ∣ z`。 -/
theorem indexNorm_eq_norm_det {r : ℕ} {b : Fin r → V} (hb : LinearIndependent embValRing b)
    {N : Submodule embValRing V} (A : Matrix (Fin r) (Fin r) embValRing)
    (hA : Submodule.span embValRing (Set.range fun i ↦ ∑ k, A i k • b k) =
      Submodule.span embValRing (Set.range b) ⊓ N) :
    indexNorm b N = ‖PadicPlace.ιₚ (A.det : ℂ)‖ := by
  sorry

/-!
## 規則（量の形）。ℓ(M/N) := colength(M, N) と書く。M、N、P は同じ階数の自由な格子。

* 鎖（いまの `ColengthDvd.trans`）：P ≤ N ≤ M なら **等式** ℓ(M/P) = ℓ(M/N) + ℓ(N/P)（行列式の積）。
  包含が無い一般の形では不等式 ℓ(M/(M⊓P)) ≤ ℓ(M/(M⊓N)) + ℓ(N/(N⊓P))。
* 像（`.map`）：f : M → M' が全射（M' ≤ f(M) + N'）、f(N) ≤ N' なら ℓ(M'/N') ≤ ℓ(M/N)。
  M/N から M'/N' への全射があるから。不等式。
* 引き戻し（`.comap`）：f(M') ≤ M、M' ⊓ f⁻¹(N) ≤ N' なら ℓ(M'/N') ≤ ℓ(M/N)。
  M'/(M' ⊓ f⁻¹N) が M/N に入るから。不等式。（有限表示のねじれ加群の部分加群で、量が減ること。
  ここは、行列で直接示すのが早い：いまの `.comap` の証明がそれ。）
* 合成（`.comp`、`IsOntoUpToColength.prod`）：f(M) ≤ M なら
  ℓ(M/(fN + aM)) ≤ ℓ(M/(fM + aM)) + ℓ(M/(N + aM))。不等式。
  A = 行列の時：ℓ(O^r/(A O^r + p^m O^r)) = Σ_i min(v(d_i), m·v(p))（d_i は A の単因子）。等式。
* 族の指数へ（`indexAtLe_of_colengthDvd`）：y ⊂ M（n 個、一次独立とは限らない）について
  「y の指数 ≤ ℓ(M/(M ⊓ 𝒯_ι))」。ここは 𝒯_ι が無限個の共通部分なので、ℓ は inf で、述語のまま運ぶのがよい。
* 和（`indexAtLe_card_mul`、`IndexAtLe.sumElim`）：pluckerNorm(y ⊔ y') ≤ pluckerNorm(y) · pluckerNorm(y')
  （ブロック対角の行列）。不等式（span(y) + span(y') の飽和は、直和より大きいことがある）。
-/

end New.IndexDraft
