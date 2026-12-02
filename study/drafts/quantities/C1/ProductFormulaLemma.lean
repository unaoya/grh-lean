module

public import New.Lattice.TwistedLattice

/-!
# 案：積公式の補題を、高さを使わない形に（調査 1、定理 C の側）

何の案か：`New.TwistedLattice.covolume_add_index_nonneg_of_signedIndexAtLe` の、仮定
`hγ : HeightLe …`、`hZ : HeightLe …` を、次の三つに替える。
* 名指しした乗数 `H ≠ 0` と、その無限素点での評価 `∀ σ, ‖σ H‖ ≤ exp α`（ひねらない数）。
* 「二つの顔」の等式：`H * Gram(1) = |γ(ξ_ι)|^(2n') Gram(ξ_ι) * 𝒯 ι`。
* `𝒯 ι` の `ι` での評価 `‖ι (𝒯 ι)‖ ≤ p ^ t p`（ひねった数）。
素数についての和は、仮定 `h_sum` の一か所。

いまの補題との違い：
* `L.volume`、`h_card`、すべての `ξ` での単射は、この補題からは消える（等式 `h_faces` を示す側に移る）。
  要るのは `Θ_1` の単射だけ。
* `HeightLe` の計算（`pow`、`mul`）は使わない。
* 指数の仮定 `he` は、そのまま（指数を量にする案は、前の調査の `study/drafts/index-quantity/`）。

依存する既存の宣言：`New.TwistedLattice`、`CovolumeLe`、`CovolumeLe.sumElim`、
`CovolumeLe.norm_map_det_gram_le`、`SignedIndexAtLe`、`mem_integralVectors`、
`norm_pow_mul_det_gram_le_of_complex_matrix`（どれも `New/Lattice/TwistedLattice.lean` と
`TwistedLatticeIndex.lean`）、`HeightLe.nonneg_of_norm_le_of_sum_mul_log_le`（`Heights.lean`）。

**コンパイルしていない。**`sorry` は無い。`h_local` の部分は、いまの証明の 258〜274 行の写し。
最後の `refine` の中の書き換え（`rpow_add`、`Pi.add_apply`）は、確かめていない。
-/

@[expose] public section

noncomputable section

namespace New.TwistedLattice

open Finset Matrix Module Real Submodule InnerProductSpace

variable {V T : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V] [One T]
  {L : TwistedLattice V T}

/-- 積公式の補題、乗数を名指しした形。結論は
`0 ≤ (c + n' * b_short) + δ`、ここで `δ` は `α + ∑ (2 e p + t p) log p` の上界。 -/
theorem covolume_add_index_nonneg_of_two_faces {n n' : ℕ} {y : Fin n → V} {z : Fin n' → V}
    (h_inj : Function.Injective (L.lift 1))
    (h_indep : LinearIndependent ℂ (Sum.elim y z))
    {θ : PrimePadicIso → T} (hθ : ∀ ι : PrimePadicIso, L.IsAllowed ι.prime (θ ι))
    {c b_short : ℝ} (hc : L.CovolumeLe y c)
    {e : ℕ → ℝ} (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (he : ∀ ι : PrimePadicIso, L.SignedIndexAtLe ι y (e ι.prime))
    {γ : T → ℂ}
    (hz_int : ∀ (i : Fin n') (ι : PrimePadicIso) (ξ : T), L.IsAllowed ι.prime ξ →
      γ ξ • L.lift ξ (z i) ∈ L.lattice ξ ι)
    (hz_short : ∀ (i : Fin n') (σ : ℂ ≃+* ℂ), L.normSqAt (z i) σ ≤ exp b_short)
    -- ひねらない数 `H` と、その無限素点での大きさ
    {H : ℂ} (hH : H ≠ 0) {α : ℝ} (hα : ∀ σ : ℂ ≃+* ℂ, ‖σ H‖ ≤ exp α)
    -- 二つの顔：ひねらない数 `H * Gram(1)` は、`ι` ごとに、ひねった数の積
    {𝒯 : PrimePadicIso → ℂ}
    (h_faces : ∀ ι : PrimePadicIso, H * (gram ℂ (L.lift 1 ∘ Sum.elim y z)).det =
      ((‖γ (θ ι)‖ : ℂ) ^ 2) ^ n' * (gram ℂ (L.lift (θ ι) ∘ Sum.elim y z)).det * 𝒯 ι)
    -- ひねった数 `𝒯 ι` の、`ι` での大きさ
    {t : ℕ → ℝ} (h𝒯 : ∀ ι : PrimePadicIso, ‖ι.iso (𝒯 ι)‖ ≤ ((ι.prime : ℕ) : ℝ) ^ t ι.prime)
    -- 素数についての和は、ここで一度だけ
    {δ : ℝ} (h_sum : ∀ U : Finset ℕ, (∀ p ∈ U, p.Prime) → S ⊆ U →
      α + ∑ p ∈ U, (2 * e p + t p) * log p ≤ δ) :
    0 ≤ c + n' * b_short + δ := by
  set Gram1 : ℂ := (gram ℂ (L.lift 1 ∘ Sum.elim y z)).det
  let X (ι : PrimePadicIso) : ℂ :=
    ((‖γ (θ ι)‖ : ℂ) ^ 2) ^ n' * (gram ℂ (L.lift (θ ι) ∘ Sum.elim y z)).det
  -- 段 3（指数）：いまの証明の `h_local` と同じ。
  have h_local (ι : PrimePadicIso) : ‖ι.iso (X ι)‖ ≤ ((ι.prime : ℕ) : ℝ) ^ (2 * e ι.prime) := by
    obtain ⟨u, hu_det, hu_mem⟩ := he ι
    obtain ⟨u', hu'_det, hu'_mem⟩ := he ι.conj
    have h_int (μ : PrimePadicIso) (w : Matrix (Fin n) (Fin n) ℂ)
        (h_allowed : L.IsAllowed μ.prime (θ ι))
        (hw : ∀ i : Fin n, ∑ k : Fin n, w i k • y k ∈ L.integralVectors μ) :
        ∀ i : Fin n, ∑ k : Fin n, w i k • L.lift (θ ι) (y k) ∈ L.lattice (θ ι) μ :=
      fun i ↦ by
        have hξ : ∀ ξ : T, L.IsAllowed μ.prime ξ →
            L.lift ξ (∑ k : Fin n, w i k • y k) ∈ L.lattice ξ μ :=
          mem_integralVectors.1 (hw i)
        simpa using hξ (θ ι) h_allowed
    have h_bound := norm_pow_mul_det_gram_le_of_complex_matrix (hθ ι) hu_det hu'_det
      (h_int ι u (hθ ι) hu_mem) (h_int ι.conj u' (hθ ι) hu'_mem)
      (fun i ↦ hz_int i ι (θ ι) (hθ ι)) (fun i ↦ hz_int i ι.conj (θ ι) (hθ ι))
    rw [rpow_def_of_pos (mod_cast ι.prime.prop.pos), mul_comm (log _), mul_assoc]
    exact h_bound
  -- 段 1（無限素点）：共体積と、フィッシャー・アダマール。
  have h_ne : Gram1 ≠ 0 :=
    det_gram_ne_zero_iff_linearIndependent.2 (h_indep.map_injOn _ h_inj.injOn)
  have h_conj (σ : ℂ ≃+* ℂ) : ‖σ Gram1‖ ≤ exp (c + n' * b_short) :=
    (hc.sumElim hz_short).norm_map_det_gram_le σ
  -- 段 5（積公式）：一つの数 `H * Gram1` に。
  refine HeightLe.nonneg_of_norm_le_of_sum_mul_log_le (H := H * Gram1)
    (α := α + (c + n' * b_short)) (e := fun p ↦ 2 * e p + t p) S hS (mul_ne_zero hH h_ne)
    (fun σ ↦ ?_) (fun ι ↦ ?_) fun U hU hSU ↦ ?_
  · rw [map_mul, norm_mul, exp_add]
    exact mul_le_mul (hα σ) (h_conj σ) (norm_nonneg _) (exp_nonneg _)
  · rw [h_faces ι, map_mul, norm_mul, rpow_add (mod_cast ι.prime.prop.pos)]
    exact mul_le_mul (h_local ι) (h𝒯 ι) (norm_nonneg _) (by positivity)
  · linarith [h_sum U hU hSU]

end New.TwistedLattice

end
