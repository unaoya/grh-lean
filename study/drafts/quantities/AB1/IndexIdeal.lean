/-
# 案 β：指数・余長を「イデアル（加群の指数）」として持つ

何の案か：
  述語 `ColengthDvd`・`IndexAtLe`・`IsOntoUpToColength` を、Lib にすでにある量
  `New.Selmer.fittingIdeal`（行が N に入る正方行列の行列式が生成するイデアル）への所属として書き直す。
  数（実数）ではなくイデアルに値を持つ量。格子でなくても（𝒯_ι でも）定義でき、下限が実現されるかの問題が出ない。
  紙の上では「加群の指数 [M : N]」（Fröhlich の module index。記憶で書いた。文献は未確認）に当たる。

依存する既存の宣言：
  * `New.Selmer.fittingIdeal`（Lib/General/Algebra/FittingIdealsAndLengths.lean:568）
  * `New.ColengthDvd`、`New.ColengthDvd.of_det_dvd`（New/Lattice/Colength.lean）
  * `New.TwistedLattice.IndexAtLe`、`integralVectors`（New/Lattice/TwistedLatticeIndex.lean）
  * `Fintype.linearCombination`（Mathlib）

コンパイルしていない。`sorry` は全部「書いていない」の意味で、理由は各所に書く。
-/
import New.Lattice.TwistedLatticeIndex

namespace New

open Matrix Submodule Selmer

variable {O V : Type} [CommRing O] [AddCommGroup V] [Module O V]

/-- 族 `Φ` の、部分加群 `N` についての指数イデアル：
`indexIdeal N Φ = ⟨ det m : m ∈ M_n(O), ∀ i, ∑ k, m i k • Φ k ∈ N ⟩ ⊆ O`。
`N` を一次結合の写像 `O^n → V` で引き戻して、Lib の `fittingIdeal` を取ったもの。
仮定は要らない（`N` は任意の部分加群、`Φ` は一次独立でなくてよい）。 -/
noncomputable def indexIdeal {n : ℕ} (N : Submodule O V) (Φ : Fin n → V) : Ideal O :=
  fittingIdeal (N.comap (Fintype.linearCombination O Φ))

/-- 展開した形。 -/
lemma mem_indexIdeal_of_matrix {n : ℕ} {N : Submodule O V} {Φ : Fin n → V}
    (m : Matrix (Fin n) (Fin n) O) (hm : ∀ i, ∑ k, m i k • Φ k ∈ N) :
    m.det ∈ indexIdeal N Φ := by
  -- `subset_span ⟨m, fun i ↦ by simpa [Fintype.linearCombination_apply] using hm i, rfl⟩`
  sorry -- 型合わせだけ

/-- 付値環の上では、イデアルの元は、生成元のどれかで割り切れる。
（有限和 `z = ∑ r_j det m_j` の中で、割り算について最小の `det m_j` が `z` を割る。） -/
lemma exists_matrix_det_dvd_of_mem_indexIdeal [IsDomain O] [ValuationRing O] {n : ℕ}
    {N : Submodule O V} {Φ : Fin n → V} {z : O} (hz : z ∈ indexIdeal N Φ) :
    ∃ m : Matrix (Fin n) (Fin n) O, m.det ∣ z ∧ ∀ i, ∑ k, m i k • Φ k ∈ N := by
  sorry -- `Submodule.mem_span_set` と `ValuationRing` の全順序。z = 0 で和が空なら m = 0（n = 0 なら m = 1）

/-- **述語と量の関係（余長）。** 付値整域の上で、`ColengthDvd M N z` は
「`M` の中のどの有限の族 `Φ` についても `z ∈ indexIdeal N Φ`」と同値。
`⇒` は定義から、`⇐` は上の補題から。スミス標準形は要らない。 -/
theorem colengthDvd_iff_forall_mem_indexIdeal [IsDomain O] [ValuationRing O]
    {M N : Submodule O V} {z : O} :
    ColengthDvd M N z ↔
      ∀ (n : ℕ) (Φ : Fin n → V), (∀ k, Φ k ∈ M) → z ∈ indexIdeal N Φ := by
  constructor
  · intro h n Φ hΦ
    obtain ⟨m, hm_det, hm_mem⟩ := h n Φ hΦ
    exact Ideal.mem_of_dvd _ hm_det (mem_indexIdeal_of_matrix m hm_mem)
  · intro h n Φ hΦ
    exact exists_matrix_det_dvd_of_mem_indexIdeal (h n Φ hΦ)

/-- **自由な `M` では、基底一つで足りる。** `M = O^ι`（`⊤`）なら
`ColengthDvd ⊤ N z ↔ z ∈ fittingIdeal N`。
`⇐` が `ColengthDvd.of_det_dvd`（スミス標準形）の中身。
だから、自由な加群の余長は、一つのイデアル `fittingIdeal N` で、族についての ∀ が消える。 -/
theorem colengthDvd_top_iff_mem_fittingIdeal [IsDomain O] [ValuationRing O] {ι : Type}
    [Fintype ι] [DecidableEq ι] {N : Submodule O (ι → O)} {z : O} :
    ColengthDvd (⊤ : Submodule O (ι → O)) N z ↔ z ∈ fittingIdeal N := by
  constructor
  · -- 標準基底（`Fin (card ι)` で並べ直す）に述語を当てる。行列 m の行が N に入り、det m ∣ z。
    sorry
  · intro hz
    -- z ∈ span (det '' …) から、行が N に入る B で det B ∣ z のものを取る（付値環）。
    -- `ColengthDvd.of_det_dvd (A := Bᵀ) (by simpa using h_dvd) (range Bᵀ.mulVecLin ≤ N)`
    sorry

/-! ### 規則（イデアルの包含として） -/

/-- `trans`：`[M:N]·[N:P] ⊆ [M:P]`。族ごとの形。証明は `ColengthDvd.trans` と同じ（行列の積）。 -/
lemma indexIdeal_mul_le {n : ℕ} {N P : Submodule O V} {Φ : Fin n → V}
    {m : Matrix (Fin n) (Fin n) O} (hm : ∀ i, ∑ k, m i k • Φ k ∈ N) :
    Ideal.span {m.det} * indexIdeal P (fun i ↦ ∑ k, m i k • Φ k) ≤ indexIdeal P Φ := by
  sorry -- m' * m の行列式

/-- `comap`・`map`：包含 `indexIdeal N (f ∘ Φ) ≤ indexIdeal (N.comap f) Φ`（実は等号）。 -/
lemma indexIdeal_comp_le {U : Type} [AddCommGroup U] [Module O U] {n : ℕ} (f : U →ₗ[O] V)
    (N : Submodule O V) (Φ : Fin n → U) :
    indexIdeal N (f ∘ Φ) = indexIdeal (N.comap f) Φ := by
  sorry -- 定義を開くだけ（`map_sum`、`map_smul`）

/-- 単調性：`N ≤ N'` なら `indexIdeal N Φ ≤ indexIdeal N' Φ`。 -/
lemma indexIdeal_mono {n : ℕ} {N N' : Submodule O V} (h : N ≤ N') (Φ : Fin n → V) :
    indexIdeal N Φ ≤ indexIdeal N' Φ := by
  sorry -- `Ideal.span_mono`

/-! ### 指数の述語 -/

namespace TwistedLattice

variable {W T : Type} [AddCommGroup W] [Module ℂ W] [One T] (L : TwistedLattice W T)

/-- **述語と量の関係（指数）。** `IndexAtLe ι y a` は
「`indexIdeal (𝒯_ι) y` の中に、ι でのノルムが `p^{-a}` 以上の元がある」と同値。
`𝒯_ι = L.integralVectors ι` は格子でなくてよい。
数にするなら `‖I‖_ι := ⨆ x ∈ I, ‖ι x‖`（`[0,1]` の中）で、
`p^{-a} < ‖I‖ → IndexAtLe → p^{-a} ≤ ‖I‖`。上限が実現されるかは `I` が単項かどうか。 -/
theorem indexAtLe_iff_exists_mem_indexIdeal (ι : PrimePadicIso) {n : ℕ} (y : Fin n → W) (a : ℝ) :
    L.IndexAtLe ι y a ↔
      ∃ x ∈ indexIdeal (L.integralVectors ι) y, ((ι.prime : ℕ) : ℝ) ^ (-a) ≤ ‖ι.iso (x : ℂ)‖ := by
  sorry -- `⇒`：x = det u。`⇐`：付値環なので x を割る det u がある。割るなら ‖ι x‖ ≤ ‖ι det u‖

end TwistedLattice

end New
