/-
案（量への書き換え、定理 A・B の側、調査 2）：行列の「小行列式の大きさ」。
指数・余長・切り詰めた余長を、全部この一つの量から作るための土台。

  N(C)  := max_e ‖ι det (C の列を e で選んだ r×r 行列)‖      （C は r × J、e : r → J）
  ν(C)  := N([1 | C])  ＝ C の、すべての大きさの正方小行列式の絶対値の最大（空の小行列式 1 を含む）

読み方（数学）：
  N(C)  ＝ 1 / max{‖det u‖ : u ∈ M_r(ℂ)、u C の成分が全部 𝒪_ι}      （C の階数が r の時）
  ν(C)  ＝ 1 / max{‖det u‖ : u ∈ M_r(𝒪_ι)、u C の成分が全部 𝒪_ι}    （いつでも）
最大は実現される（クラメルの公式。`exists_mul_integral`、`exists_integral_mul_integral`）。
だから、いまの述語との関係は
  `SignedIndexAtLe`（複素の行列）  ⟷  N ≤ p^a
  `IndexAtLe`・`ColengthDvd`（成分が整な行列）  ⟷  ν ≤ p^a
になる（CoordinateLattice.lean）。

* コンパイルしていない。名前・引数の順・`simp` の補題は確かめていない。
* 依存する既存の宣言（grh-snapshot、印 snap-20261202-10）：
  - `New.PrimePadicIso`（New/Lattice/Heights.lean:33）、`PrimePadicIso.integers`
    （New/Lattice/TwistedLatticeIndex.lean:34）
  - `New.det_mul_eq_sum_minors`（コーシー・ビネ。Lib/General/MatrixMinors/MinorProducts.lean:345。
    行は `Fin k`、内側の添字は `LinearOrder`）
  - `New.isValuationPair_top.smith_normal_form`（Lib/General/LinearAlgebra/IntegralLattices.lean:297）
  - Mathlib：`Matrix.cramer_apply`、`Matrix.cramer_eq_adjugate_mulVec`、`Matrix.det_mul`、
    `Matrix.det_fromBlocks_zero₂₁`、`Matrix.fromCols`、`Matrix.fromRows`
* `sorry` の所と理由は、各補題の注釈に書いた。数学として確かめたのは：
  `minorNorm_mul_left`、`exists_mul_integral`（クラメル）、`allMinorNorm` の二つの補題、
  `minorNorm_fromRows_le`、`minorNorm_mul_diagonal_le`。
  コーシー・ビネを使う二つ（`minorNorm_mul_right_le`、`allMinorNorm_inv_le`）は、紙の上の議論。

## 仮定と、well-defined であること
* `minorNorm` は、どの行列にも定義される（ℝ≥0 の元。有限の集合の上の sup）。行が一次従属なら 0。
  列の選び方は関数 `r → J`（単射でなくてよい。単射でなければ行列式は 0 で、sup に効かない）。
  こうしておくと、クラメルの公式で「列を一つ取り替えた小行列式」がそのまま sup の項になる。
* `r` が空なら `minorNorm = 1`（0×0 の行列式は 1）。`#r > #J` なら 0。
* 対数を取った量（指数）は、`minorNorm ≠ 0` の時だけ意味を持つ。不等式は乗法的な形で述べる。
-/
import New.Lattice.TwistedLatticeIndex
import Lib.General.MatrixMinors.MinorProducts

noncomputable section

namespace New

open Matrix Finset NNReal

variable (ι : PrimePadicIso)
variable {r r' J J' : Type*} [Fintype r] [DecidableEq r] [Fintype r'] [DecidableEq r']
  [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J']

/-- `r × J` の行列 `C` の、`r` 次の小行列式の、`ι` での絶対値の最大。 -/
def minorNorm (C : Matrix r J ℂ) : ℝ≥0 :=
  (univ : Finset (r → J)).sup fun e ↦ ‖ι.iso (C.submatrix id e).det‖₊

/-- `C` の、すべての大きさの正方小行列式の最大（空の小行列式 1 を含む）。`[1 | C]` の `minorNorm`。
`[1 | C]` の `r` 次の小行列式は、符号を除いて、`C` の `k` 次の小行列式（`k ≤ #r`）である
（単位行列から `#r - k` 列、`C` から `k` 列を取ると、残りの `k` 行と、その `k` 列の小行列式）。 -/
def allMinorNorm (C : Matrix r J ℂ) : ℝ≥0 :=
  minorNorm ι (fromCols (1 : Matrix r r ℂ) C)

variable {ι}

/-- 一つの小行列式は、最大以下。 -/
lemma nnnorm_det_submatrix_le (C : Matrix r J ℂ) (e : r → J) :
    ‖ι.iso (C.submatrix id e).det‖₊ ≤ minorNorm ι C :=
  Finset.le_sup (f := fun e ↦ ‖ι.iso (C.submatrix id e).det‖₊) (mem_univ e)

/-- 左から正方行列を掛けると、行列式の絶対値だけ変わる（行の取り替え）。
`(u * C)` の列を `e` で選んだもの ＝ `u * (C の列を e で選んだもの)`。両方正方なので `det_mul`。 -/
lemma minorNorm_mul_left (u : Matrix r r ℂ) (C : Matrix r J ℂ) :
    minorNorm ι (u * C) = ‖ι.iso u.det‖₊ * minorNorm ι C := by
  unfold minorNorm
  rw [NNReal.mul_finset_sup]
  refine Finset.sup_congr rfl fun e _ ↦ ?_
  have h : (u * C).submatrix id e = u * C.submatrix id e := by
    ext i j; simp [Matrix.mul_apply]
  rw [h, det_mul, map_mul, nnnorm_mul]

/-- スカラー倍：`N(λ C) = ‖λ‖^#r N(C)`。 -/
lemma minorNorm_smul (c : ℂ) (C : Matrix r J ℂ) :
    minorNorm ι (c • C) = ‖ι.iso c‖₊ ^ Fintype.card r * minorNorm ι C := by
  have h : c • C = (c • (1 : Matrix r r ℂ)) * C := by simp
  rw [h, minorNorm_mul_left]
  simp [det_smul, map_mul, map_pow]

/-- 成分が全部 `ι` で整なら、小行列式も整。行列式は成分の整数係数の多項式で、`𝒪_ι` は部分環。 -/
lemma minorNorm_le_one {C : Matrix r J ℂ} (hC : ∀ i j, ‖ι.iso (C i j)‖ ≤ 1) :
    minorNorm ι C ≤ 1 := by
  refine Finset.sup_le fun e _ ↦ ?_
  -- `det` は置換についての和で、各項は成分の積。超距離不等式（`ι.iso` の像は超距離の体）。
  -- 既存の同じ型の議論：`norm_det_mul_det_gram_mul_det_le_one`
  -- （Lib/General/MatrixMinors/GramDeterminant.lean:81）の中。
  sorry

/-- 易しい向き：`u C` の成分が整なら `‖det u‖ · N(C) ≤ 1`。階数の仮定は要らない。 -/
lemma nnnorm_det_mul_minorNorm_le_one {u : Matrix r r ℂ} {C : Matrix r J ℂ}
    (h : ∀ i j, ‖ι.iso ((u * C) i j)‖ ≤ 1) : ‖ι.iso u.det‖₊ * minorNorm ι C ≤ 1 :=
  (minorNorm_mul_left u C).symm.trans_le (minorNorm_le_one h)

/-- **クラメルの公式による実現。** `N(C) ≠ 0` なら、`‖det u‖ · N(C) = 1` で `u C` の成分が全部整な
`u` がある。`u = (C_e)⁻¹`、`e` は最大の小行列式を与える列の選び方。

証明：`A := C.submatrix id e`、`det A ≠ 0`。`(A⁻¹ * C) i j = (cramer A (C の列 j)) i / det A`
`= det (A.updateCol i (C の列 j)) / det A`。`A.updateCol i (C の列 j) = C.submatrix id (update e i j)`
なので、分子も sup の項の一つで、`e` の最大性から比の絶対値は 1 以下。 -/
lemma exists_mul_integral {C : Matrix r J ℂ} (hC : minorNorm ι C ≠ 0) :
    ∃ u : Matrix r r ℂ, ‖ι.iso u.det‖₊ * minorNorm ι C = 1 ∧
      ∀ i j, ‖ι.iso ((u * C) i j)‖ ≤ 1 := by
  classical
  -- 最大を与える `e`
  obtain ⟨e, -, he⟩ : ∃ e ∈ (univ : Finset (r → J)),
      minorNorm ι C = ‖ι.iso (C.submatrix id e).det‖₊ := by
    by_cases hne : (univ : Finset (r → J)).Nonempty
    · exact Finset.exists_mem_eq_sup _ hne _
    · -- 空なら sup = 0 で、`hC` に反する
      exact absurd (by simp [minorNorm, Finset.not_nonempty_iff_eq_empty.1 hne]) hC
  set A : Matrix r r ℂ := C.submatrix id e with hA
  have hdet : A.det ≠ 0 := by
    intro h0
    exact hC (by simp [he, ← hA, h0])
  refine ⟨A⁻¹, ?_, fun i j ↦ ?_⟩
  · -- `det A⁻¹ = (det A)⁻¹`
    rw [he, ← hA, det_nonsing_inv, Ring.inverse_eq_inv', map_inv₀, nnnorm_inv]
    exact inv_mul_cancel₀ (by simpa using hdet)
  · -- `(A⁻¹ * C) i j = det (C.submatrix id (update e i j)) / det A`
    have h_entry : (A⁻¹ * C) i j =
        (C.submatrix id (Function.update e i j)).det / A.det := by
      -- `A⁻¹ = (det A)⁻¹ • adjugate A`、`cramer_eq_adjugate_mulVec`、`cramer_apply`、
      -- `A.updateCol i (fun k ↦ C k j) = C.submatrix id (update e i j)`（成分ごとに `Function.update`）
      sorry
    rw [h_entry, map_div₀, norm_div]
    have h_le : ‖ι.iso (C.submatrix id (Function.update e i j)).det‖ ≤ ‖ι.iso A.det‖ := by
      have := nnnorm_det_submatrix_le (ι := ι) C (Function.update e i j)
      rw [he] at this
      exact_mod_cast this
    exact div_le_one_of_le₀ h_le (norm_nonneg _)

/-- `N(C) ≠ 0` ⟺ `C` の行が一次独立。
（⇐：階数 `#r` なら、一次独立な `#r` 個の列がある。⇒：0 でない小行列式があれば行は独立。）
Lib に同じ形の補題があるかは見つけていない。`Matrix.rank` と `LinearIndependent` から書ける。 -/
lemma minorNorm_ne_zero_iff {C : Matrix r J ℂ} :
    minorNorm ι C ≠ 0 ↔ LinearIndependent ℂ C.row := by
  sorry

/-- **ブロック。** 行を縦に積むと、`N` は積以下：`N([C; C']) ≤ N(C) · N(C')`。
証明（行列で）：どちらかが 0 なら、行が従属で左辺も 0。両方 ≠ 0 なら、`exists_mul_integral` の
`u`、`u'` をブロック対角に並べて `nnnorm_det_mul_minorNorm_le_one`。
（ラプラス展開でも出る。Lib/General/MatrixMinors/MinorProducts.lean:388 に列についての展開がある。） -/
lemma minorNorm_fromRows_le (C : Matrix r J ℂ) (C' : Matrix r' J ℂ) :
    minorNorm ι (fromRows C C') ≤ minorNorm ι C * minorNorm ι C' := by
  by_cases h : minorNorm ι C = 0
  · -- 上の行が従属 → 全体も従属 → 0
    sorry
  by_cases h' : minorNorm ι C' = 0
  · sorry
  obtain ⟨u, hu_det, hu⟩ := exists_mul_integral h
  obtain ⟨u', hu'_det, hu'⟩ := exists_mul_integral h'
  have h_int : ∀ i j, ‖ι.iso ((fromBlocks u 0 0 u' * fromRows C C') i j)‖ ≤ 1 := by
    -- `fromBlocks u 0 0 u' * fromRows C C' = fromRows (u * C) (u' * C')`
    sorry
  have h_le := nnnorm_det_mul_minorNorm_le_one h_int
  rw [det_fromBlocks_zero₂₁, map_mul, nnnorm_mul] at h_le
  -- `‖det u‖ = 1 / N(C)`、`‖det u'‖ = 1 / N(C')` を入れて整理
  sorry

/-- 行の並べ替え（添字の全単射）で `N` は変わらない。 -/
lemma minorNorm_submatrix_equiv (C : Matrix r J ℂ) (f : r' ≃ r) :
    minorNorm ι (C.submatrix f id) = minorNorm ι C := by
  -- `det_submatrix_equiv_self` と、`e ↦ e ∘ f` の全単射
  sorry

/-- **座標の取り替え（対角）。** `‖δ_j‖ ≥ 1` の対角行列を右から掛けると、`N` は `∏ ‖δ_j‖` 倍以下。
列を `e` で選んだ小行列式は `∏_i δ_{e i}` 倍になる（`e` が単射でなければ 0）。族を運ぶ行列を
作らずに済む。レベルの素数 `p = N` の段の「余長」は、これと `indexNorm_map_le` だけで出る。 -/
lemma minorNorm_mul_diagonal_le (C : Matrix r J ℂ) {δ : J → ℂ} (hδ : ∀ j, 1 ≤ ‖ι.iso (δ j)‖) :
    minorNorm ι (C * diagonal δ) ≤ (∏ j, ‖ι.iso (δ j)‖₊) * minorNorm ι C := by
  refine Finset.sup_le fun e _ ↦ ?_
  -- `(C * diagonal δ).submatrix id e = C.submatrix id e * diagonal (δ ∘ e)`、
  -- `det = det (C.submatrix id e) * ∏ i, δ (e i)`。`e` が単射なら `∏ i, ‖δ (e i)‖ ≤ ∏ j, ‖δ j‖`
  -- （`hδ` で、足りない因子は 1 以上）。単射でなければ `det (C.submatrix id e) = 0`。
  sorry

/-- **座標の取り替え（整な行列）。** 成分が整な `G` を右から掛けても `N` は増えない。
コーシー・ビネ（`New.det_mul_eq_sum_minors`）：`(C G)` の小行列式は、`C` の小行列式と `G` の
小行列式の積の和。超距離不等式。 -/
lemma minorNorm_mul_right_le (C : Matrix r J ℂ) {G : Matrix J J' ℂ}
    (hG : ∀ j k, ‖ι.iso (G j k)‖ ≤ 1) : minorNorm ι (C * G) ≤ minorNorm ι C := by
  -- Lib の形は行が `Fin k`、内側の添字が `LinearOrder`。`r ≃ Fin (card r)` と `J` の順序を選んで当てる。
  sorry

/-! ### すべての大きさの小行列式 -/

lemma one_le_allMinorNorm (C : Matrix r J ℂ) : 1 ≤ allMinorNorm ι C := by
  -- 列の選び方 `Sum.inl`（単位行列の全部）の小行列式は 1
  have := nnnorm_det_submatrix_le (ι := ι) (fromCols (1 : Matrix r r ℂ) C) Sum.inl
  simpa [allMinorNorm] using this

lemma minorNorm_le_allMinorNorm (C : Matrix r J ℂ) : minorNorm ι C ≤ allMinorNorm ι C := by
  refine Finset.sup_le fun e _ ↦ ?_
  have := nnnorm_det_submatrix_le (ι := ι) (fromCols (1 : Matrix r r ℂ) C) (Sum.inr ∘ e)
  simpa [allMinorNorm] using this

/-- 易しい向き（整な行列）：`u` と `u C` の成分が整なら `‖det u‖ · ν(C) ≤ 1`。 -/
lemma nnnorm_det_mul_allMinorNorm_le_one {u : Matrix r r ℂ} {C : Matrix r J ℂ}
    (hu : ∀ i k, ‖ι.iso (u i k)‖ ≤ 1) (h : ∀ i j, ‖ι.iso ((u * C) i j)‖ ≤ 1) :
    ‖ι.iso u.det‖₊ * allMinorNorm ι C ≤ 1 := by
  refine nnnorm_det_mul_minorNorm_le_one fun i j ↦ ?_
  -- `u * fromCols 1 C = fromCols u (u * C)`
  sorry

/-- **整な行列による実現。** いつでも（階数の仮定なしで）、成分が整な `u` があって、`u C` の成分が整、
`‖det u‖ · ν(C) = 1`。`[1 | C]` は階数 `#r` なので `exists_mul_integral` が使えて、
`u [1 | C] = [u | u C]` の成分が整だから `u` 自身も整。 -/
lemma exists_integral_mul_integral (C : Matrix r J ℂ) :
    ∃ u : Matrix r r ℂ, (∀ i k, ‖ι.iso (u i k)‖ ≤ 1) ∧ (∀ i j, ‖ι.iso ((u * C) i j)‖ ≤ 1) ∧
      ‖ι.iso u.det‖₊ * allMinorNorm ι C = 1 := by
  have h_ne : minorNorm ι (fromCols (1 : Matrix r r ℂ) C) ≠ 0 :=
    (lt_of_lt_of_le one_pos (one_le_allMinorNorm C)).ne'
  obtain ⟨u, hu_det, hu⟩ := exists_mul_integral h_ne
  refine ⟨u, fun i k ↦ ?_, fun i j ↦ ?_, hu_det⟩
  · simpa [Matrix.mul_apply, fromCols] using hu i (Sum.inl k)
  · simpa [Matrix.mul_apply, fromCols] using hu i (Sum.inr j)

/-- 部分族：行の一部を取ると、`ν` は増えない（`C` の小行列式は、行を増やしても小行列式）。 -/
lemma allMinorNorm_submatrix_le (C : Matrix r J ℂ) (f : r' ↪ r) :
    allMinorNorm ι (C.submatrix f id) ≤ allMinorNorm ι C := by
  -- 部分族を運ぶ整な行列 `u'` を、残りの行では単位行列にして延ばす。
  sorry

/-- ブロック：`ν([C; C']) ≤ ν(C) · ν(C')`。`exists_integral_mul_integral` をブロック対角に。 -/
lemma allMinorNorm_fromRows_le (C : Matrix r J ℂ) (C' : Matrix r' J ℂ) :
    allMinorNorm ι (fromRows C C') ≤ allMinorNorm ι C * allMinorNorm ι C' := by
  sorry

/-- 成分が整で行列式が 0 でない正方行列 `B` の逆行列：`ν(B⁻¹) = ‖det B‖⁻¹`。
`≥` は `#r` 次の小行列式（`det B⁻¹`）。`≤` は、スミス標準形 `B = g · diag(d) · g'`
（`isValuationPair_top.smith_normal_form`）と、`GL(𝒪)` を掛けても `ν` が変わらないこと
（`minorNorm_mul_right_le` と `minorNorm_mul_left`）、`ν(diag(d)⁻¹) = ∏ ‖d_i‖⁻¹`。
（補小行列式についてのヤコビの等式でも出るが、Mathlib にも Lib にも見当たらなかった。） -/
lemma allMinorNorm_inv_le {B : Matrix r r ℂ} (hB : ∀ i j, ‖ι.iso (B i j)‖ ≤ 1)
    (hdet : B.det ≠ 0) : allMinorNorm ι B⁻¹ = ‖ι.iso B.det‖₊⁻¹ := by
  sorry

end New
