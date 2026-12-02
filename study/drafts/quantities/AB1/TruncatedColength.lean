/-
# 案 ウ：源の側の余長を、行列の量で運ぶ（切り詰めた余長 τ_m）

何の案か：
  `IsOntoUpToColength p M m Y c`（「Y は M を保ち、Y M + p^m M の余長が p^l を割る、l ≤ c」）を、
  M が自由（基底つき）で Y の行列が A の時に、存在を含まない量
      τ_m(A) = min { v(μ) : μ は d × 2d 行列 [A | p^m·1] の d 次の小行列式 }
             = min_k ( δ_k(A) + (d − k) m )      （δ_k = k 次の小行列式の付値の最小、δ_0 = 0）
             = Σ_i min(v(d_i), m)                （d_i は A の単因子）
  に替える。ここでは乗法的に `truncNorm = max ‖μ‖ = p^{-τ}` の形で定義する（実数の対数を避ける）。
  単因子の定理の結論、積の規則、局所の源の加群の余長を、この量で述べ直す。

依存する既存の宣言：
  * `New.IsOntoUpToColength`、`New.ColengthDvd`、`ColengthDvd.of_det_dvd`、`IsOntoUpToColength.prod`
    （New/Lattice/Colength.lean）
  * `New.FrobeniusCycle.elementary_divisors_edgeHeckeOperator`、`elementary_divisors`
    （New/ElementaryDivisors/ElementaryDivisorTheorem.lean:476、:530）
  * `New.Selmer.fittingIdeal`（Lib/General/Algebra/FittingIdealsAndLengths.lean:568）
  * `New.Data.localSourceModule`、`localSourceModule_spec`、`localSourceColengthExponent`
    （New/UpperBound/Divisibility/LocalDivisibility.lean）
  * `New.Columns.sourceFormOfValues`、`range_sourceFormOfValues`
    （New/AutomorphicForm/HeckeEdgeCoordinates.lean:299、:327）

コンパイルしていない。`sorry` は「書いていない」で、紙の筋を注釈に書いた。
付値は一般の付値整域 O で扱いにくい（値群が型として出る）ので、ここでは O = `embValRing`
（ℂ の中の、ι で整な数）に限り、ノルム `‖ιₚ x‖` で書く。単因子の定理そのもの（一般の O）は、
イデアル `fittingIdeal` で書く（下の `elementary_divisors_fitting`）。
-/
import New.ElementaryDivisors.ElementaryDivisorTheorem
import New.UpperBound.Divisibility.LocalDivisibility

namespace New

open Matrix Finset Selmer
open scoped NNReal

section General

variable {O E : Type} [CommRing O] [Fintype E] [DecidableEq E]

/-- 横に並べた行列 `[A | z·1]`（`E × (E ⊕ E)`）。その列が `range A + z • ⊤` を生成する。 -/
def augmented (A : Matrix E E O) (z : O) : Matrix E (E ⊕ E) O :=
  fromCols A (z • (1 : Matrix E E O))

/-- `fittingIdeal (range A + z • ⊤)` は、`[A | z·1]` の `#E` 次の小行列式が生成するイデアル。
（行が N に入る正方行列の行列式は、生成元の小行列式の一次結合：行についての多重線形性。
Lib の `fittingIdeal.mul_mem_of_smul_mem` の証明の中の展開と同じ型。）
`fittingIdeal` は「行が N に入る」で定義してあるので、転置に注意。 -/
lemma fittingIdeal_range_sup_smul_top (A : Matrix E E O) (z : O) :
    fittingIdeal (LinearMap.range A.mulVecLin ⊔ z • ⊤) =
      Ideal.span (Set.range fun e : E ↪ E ⊕ E ↦ ((augmented A z).submatrix id e).det) := by
  sorry

/-- **述語と量の関係。** 付値整域の上で
`IsOntoUpToColength p ⊤ m A.mulVecLin c ↔ ∃ l : ℕ, l ≤ c ∧ p ^ l ∈ fittingIdeal (range A + p^m • ⊤)`。
`IndexIdeal.lean` の `colengthDvd_top_iff_mem_fittingIdeal` から。 -/
lemma isOntoUpToColength_top_iff [IsDomain O] [ValuationRing O] (p : O) (A : Matrix E E O) (m : ℕ)
    (c : ℝ) :
    IsOntoUpToColength p (⊤ : Submodule O (E → O)) m A.mulVecLin c ↔
      ∃ l : ℕ, (l : ℝ) ≤ c ∧
        p ^ l ∈ fittingIdeal (LinearMap.range A.mulVecLin ⊔ p ^ m • (⊤ : Submodule O (E → O))) := by
  sorry

end General

/-! ### ノルムで書いた量（O = embValRing） -/

section Norm

variable {p : ℕ} [Fact p.Prime] [PadicPlace p] {E : Type} [Fintype E] [DecidableEq E]

/-- 切り詰めた余長の乗法的な形：`[A | p^m·1]` の `#E` 次の小行列式の、ノルムの最大。
`truncNorm A m = p^{-τ_m(A)}`、`0 < truncNorm ≤ 1`（単位行列の列だけを選ぶと `p^{-m·#E}`）。
存在を含まない。基底を取り替えても変わらない（`fittingIdeal` の生成元のノルムの最大だから）。 -/
noncomputable def truncNorm (A : Matrix E E embValRing) (m : ℕ) : ℝ≥0 :=
  (univ : Finset (E ↪ E ⊕ E)).sup fun e ↦
    ‖PadicPlace.ιₚ (((augmented A ((p : embValRing) ^ m)).submatrix id e).det : ℂ)‖₊

/-- 対数の形：`τ_m(A) = -log_p truncNorm ∈ [0, m·#E]`。 -/
noncomputable def truncColength (A : Matrix E E embValRing) (m : ℕ) : ℝ :=
  -Real.logb p (truncNorm A m)

/-- 展開：`τ_m(A) = min_k (δ_k(A) + (#E − k) m)`。乗法的には
`truncNorm A m = max_k ( p^{-m(#E−k)} · max ‖A の k 次の小行列式‖ )`。
（`[A | p^m·1]` の小行列式で、単位行列の側から `#E − k` 列を選ぶと、
`± p^{m(#E−k)} ×`（A の、残りの行と選んだ k 列の小行列式）。） -/
lemma truncNorm_eq_sup_minors (A : Matrix E E embValRing) (m : ℕ) : True := by
  trivial -- 主張を書くには k 次の小行列式の添字（`Fin k ↪ E` の対）が要る。型合わせは省いた

/-- **述語との同値。** `IsOntoUpToColength p ⊤ m A c ↔ ⌈τ_m(A)⌉ ≤ c`。
自然数 `l` は、`p^l ∈ O` と書くためだけのもので、量にすれば消える：`τ_m(A) ≤ c` と述べられる。 -/
lemma isOntoUpToColength_top_iff_truncColength (A : Matrix E E embValRing) (m : ℕ) (c : ℝ) :
    IsOntoUpToColength (p : embValRing) (⊤ : Submodule embValRing (E → embValRing)) m A.mulVecLin c ↔
      (⌈truncColength A m⌉₊ : ℝ) ≤ c := by
  sorry

/-- **積の規則（`IsOntoUpToColength.prod` の量の形）。** `τ_m(A B) ≤ τ_m(A) + τ_m(B)`。
乗法的には `truncNorm A m * truncNorm B m ≤ truncNorm (A * B) m`。
証明の道：
(a) 証人を経由：左辺の最大を実現する小行列 `B_A`、`B_B`（d×d、成分は整、列は `range + p^m ⊤` の元）に
    `ColengthDvd.of_det_dvd`、`ColengthDvd.comp`、戻りは `colengthDvd_top_iff_mem_fittingIdeal`。
(b) 量だけ：完全列 `T_B → T_{AB} → T_A → 0`（`T_X = O^d / (X O^d + p^m O^d)`）と、
    有限表示のねじれ加群の `v(Fitt₀)` の加法性・商での単調性。Lib・Mathlib に無い（下の表）。
小行列式の恒等式だけでは出ない：「最小 ≤ c」は「ある小行列式が…」という存在の主張だから。 -/
lemma truncNorm_mul_le (A B : Matrix E E embValRing) (m : ℕ) :
    truncNorm A m * truncNorm B m ≤ truncNorm (A * B) m := by
  sorry

/-- 両側から行列を掛ける規則（`colengthDvd_mul_mul_of_smul_top_le` の量の形）：
`a • ⊤ ≤ range A + span s` なら
`τ_m(d' A d) ≤ v(det d') + #E · v(a) + v(det d) + m · #s`。
真ん中の段 `τ_m(A) ≤ #E · v(a) + m · #s` は、小行列式だけで出る：
`a·1 = A X + S Y` にコーシー・ビネ → `[A | S]` の `#E` 次の小行列式で付値 `≤ #E·v(a)` のものがある
→ `S` の列は高々 `#s` 個 → `[A | p^m S]` の同じ小行列式は付値 `≤ #E·v(a) + m·#s`
→ `[A | p^m S] = [A | p^m·1] · diag(1, S)` にもう一度コーシー・ビネ。
外側の `d'`、`d` を掛ける段は、(a) 証人か (b) 長さの加法性が要る。 -/
lemma truncNorm_mul_mul_ge (d' A d : Matrix E E embValRing) {a : embValRing}
    {s : Finset (E → embValRing)}
    (h_le : a • (⊤ : Submodule embValRing (E → embValRing)) ≤
      A.mulVecLin.range ⊔ Submodule.span embValRing (s : Set (E → embValRing))) (m : ℕ) :
    ‖PadicPlace.ιₚ (d'.det : ℂ)‖₊ * ‖PadicPlace.ιₚ (a : ℂ)‖₊ ^ Fintype.card E *
        ‖PadicPlace.ιₚ (d.det : ℂ)‖₊ * (‖PadicPlace.ιₚ (p : ℂ)‖₊ ^ m) ^ #s ≤
      truncNorm (d' * A * d) m := by
  sorry

end Norm

/-! ### 単因子の定理の結論を、量で -/

namespace FrobeniusCycle

/-- **単因子の定理（座標の形）、量で述べたもの。** いまの `elementary_divisors_edgeHeckeOperator` の
結論 `IsOntoUpToColength p ⊤ m (edgeHeckeOperator …) c` を
「`p^l ∈ fittingIdeal (range A + p^m ⊤)` となる自然数 `l ≤ c` がある」に替えた形。
一般の付値整域 `O`（標数 0）のまま述べられる。`O = embValRing` なら `τ_m(A) ≤ c`、すなわち
`Σ_i min(v(d_i), m) ≤ (c_div + 2 N c₀ + θ m) · #X · #(Exponents × H)`：
「単因子のうち、大きい（`m` 以上の）ものの割合は `θ` 程度以下で、残りの付値の和は定数倍」と読める。
証明は、いまの定理と `isOntoUpToColength_top_iff` から一行。 -/
theorem elementary_divisors_fitting {N k n : ℕ} {W O : Type} [NeZero N] [CommRing W]
    [IsLocalRing W] [CommRing O] [IsDomain O] [ValuationRing O] [CharZero O]
    (T : FrobeniusCycle N W O) {X H : Type*} [Fintype X] [Fintype H] [DecidableEq H]
    (hp : ¬IsUnit (T.p : O)) {r : ℕ} {θ : ℝ} (h_large : T.IsLargeDegree k n r θ)
    [Fintype (ParahoricCosets W k r)] (𝓔 : EdgeCoordinates W O k r X H) (m : ℕ) :
    ∃ l : ℕ, (l : ℝ) ≤ (divisorConstant N T.P k n r + 2 * (N * T.multinomialExponent k : ℝ) + θ * m) *
        (Nat.card X * Nat.card (Exponents N k n × H)) ∧
      (T.p : O) ^ l ∈ fittingIdeal
        (LinearMap.range (T.edgeHeckeOperator n (Equiv.refl _) 𝓔) ⊔ (T.p : O) ^ m • ⊤) := by
  -- `X → Exponents × H → O` を `(X × Exponents × H) → O` と同一視する型合わせが要る
  sorry

end FrobeniusCycle

/-! ### 局所の源の加群の余長を、量で（定理 A(b) の出口 (ii)） -/

namespace Data

variable {P : Parameters} (D : Data P) (p : ℕ) [Fact p.Prime] [PadicPlace p]

/-- 源の整な形式 `M = IntegralSourceForm` の基底（`sourceFormOfValues` で標準基底を送ったもの）での、
局所の源の加群 `S_p = localSourceModule p` の余長 `colen_p = colen(M, S_p)`。ひねりによらない数。
定義の候補は二つ：
* 例外の素数（`S_p = Y^m M + p^j M`）：`truncColength (Y^m の行列) j`。存在を含まない。
* `p = N`（`S_p = M ∩ (Up^{ϱ+1})⁻¹(𝒜^L)`）：`PluckerRules.lean` の `colengthNorm`（座標を並べる）。
  これには `𝒜^L` が座標つきの格子であること（`𝒜^L = ev⁻¹(A·O^J)`。Lean は `⊇` だけ示している）が要る。
* ほかの `p`：`S_p = M` で `0`。
一つの定義にまとめるなら、イデアル `fittingIdeal`（`sourceFormOfValues` で `O^J` へ引き戻す）の
ノルムの上限 `⨆ x ∈ I, ‖ιₚ x‖` の `-log_p`。これは格子かどうかを問わない。 -/
noncomputable def localSourceColength : ℝ :=
  sorry

/-- **定理 A(b) の出口 (ii)、量で。** `colen_p ≤ allowedLoss p · dim(SourceForm)`。
いまの `localSourceModule_spec` の 1 番目と 2 番目の主張を一つにしたもの。
床関数 `localSourceColengthExponent = ⌊loss · dim⌋₊` が要らなくなる（自然数 `l` は `p^l` と書くためだけ）。 -/
theorem localSourceColength_le :
    D.localSourceColength p ≤ D.allowedLoss p * Module.finrank ℂ D.SourceForm := by
  sorry -- いまの `localSourceModule_spec` と、述語と量の関係（`⇒` の向き）から

end Data

end New
