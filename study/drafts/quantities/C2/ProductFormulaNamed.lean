/-
調査 2（定理 C の側）の案 2：積公式の補題を、高さを経由しない形にする（道 ア＋イ）。

何の案か
* いまの `TwistedLattice.covolume_add_index_nonneg_of_signedIndexAtLe` の仮定
  `HeightLe b_denom (|γ(θ ι)|²)⁻¹`、`HeightLe b_volume (Z(1) / Z(θ ι))` を、
  名指しした関数 `F : T → ℂ`（正規化した体積の逆数）についての三つの仮定に替える：
    (i)  `F ξ * Z(ξ) = F 1 * Z(1)`（すべてのひねり `ξ` で。ひねりによらない等式）
    (ii) `‖σ (F 1)‖ ≤ exp α`（ひねらない数、無限素点）
    (iii) `‖ι (F (θ ι))‖ ≤ p ^ h p`（ひねった数、自分の `ι` で。符号つきでよい）
* 積公式に乗せる一つの数は `W = F 1 * Gram(1) = F (θ ι) * Gram(θ ι)`（どの `ι` でも同じ数）。
* 素数についての和は、仮定 `h_sum` の一か所だけ。
* `HeightLe` と、`HeightLe.neg_le_of_norm_map_le_mul_of_local_norm_le` は要らなくなる。
  残るのは、本当の積公式 `HeightLe.nonneg_of_norm_le_of_sum_mul_log_le`（名前は替える）。

依存する既存の宣言
* `New.TwistedLattice`、`volume`、`volume_ne_zero`、`CovolumeLe`、`CovolumeLe.sumElim`、
  `CovolumeLe.norm_map_det_gram_le`、`SignedIndexAtLe`、`mem_integralVectors`、
  `norm_pow_mul_det_gram_le_of_complex_matrix`（`New/Lattice/TwistedLattice*.lean`）
* `New.HeightLe.nonneg_of_norm_le_of_sum_mul_log_le`（`New/Lattice/Heights.lean`）
* `det_gram_comp`、`det_gram_ne_zero_iff_linearIndependent`（Lib）

コンパイルしていない。証明は、いまの証明の写しを組み替えたもの。

`sorry` の所と理由
* `h_local` の中の、ノルムの積の並べ替え（`calc` の一段）。いまの証明の `h_factor` と同じ計算。

代数性
* いまと同じ所で出る。`nonneg_of_norm_le_of_sum_mul_log_le` が、`p = 2` で、すべての `ι` について
  `‖ι W‖` が一様に有界なことから、`W` を代数的と示す（`isAlgebraic_of_norm_complexToCp_le`）。
  (iii) と指数の仮定が「すべての `ι` で」の形なので、そのまま使える。
* `F 1`、`Gram(1)` のそれぞれが代数的かどうかは、使わない。
-/
import New.Lattice.TwistedLattice

open Finset Matrix Module Real

namespace New.TwistedLattice

variable {V T : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V] [One T]
  {L : TwistedLattice V T}

/-- 積公式の補題、名指しした正規化 `F` の形。結論の `B` は、
`α + ∑_p (2 e_p + n' g_p + h_p) log p` の上界で、足し算はここで一度だけ。 -/
theorem covolume_add_index_nonneg_of_normalizedVolume {n n' : ℕ} {y : Fin n → V} {z : Fin n' → V}
    (h_inj : ∀ ξ : T, Function.Injective (L.lift ξ))
    (h_indep : LinearIndependent ℂ (Sum.elim y z)) (h_card : finrank ℂ V = n + n')
    {θ : PrimePadicIso → T} (hθ : ∀ ι : PrimePadicIso, L.IsAllowed ι.prime (θ ι))
    {c b_short : ℝ} (hc : L.CovolumeLe y c)
    {e : ℕ → ℝ} (he : ∀ ι : PrimePadicIso, L.SignedIndexAtLe ι y (e ι.prime))
    {γ : T → ℂ} (hγ_ne : ∀ ξ : T, γ ξ ≠ 0)
    (hz_int : ∀ (i : Fin n') (ι : PrimePadicIso) (ξ : T), L.IsAllowed ι.prime ξ →
      γ ξ • L.lift ξ (z i) ∈ L.lattice ξ ι)
    (hz_short : ∀ (i : Fin n') (σ : ℂ ≃+* ℂ), L.normSqAt (z i) σ ≤ exp b_short)
    -- 局所：分母を払う数 `γ` の、`ι` での大きさ（いまは `HeightLe b_denom`、`H = 1`）
    {g : ℕ → ℝ}
    (hγ_loc : ∀ ι : PrimePadicIso,
      ‖ι.iso ((‖γ (θ ι)‖ : ℂ) ^ 2)⁻¹‖ ≤ ((ι.prime : ℕ) : ℝ) ^ g ι.prime)
    -- 名指しした正規化 `F`
    {F : T → ℂ} (hF_one : F 1 ≠ 0)
    (hF : ∀ ξ : T, F ξ * L.volume ξ = F 1 * L.volume 1)
    {α : ℝ} (hF_arch : ∀ σ : ℂ ≃+* ℂ, ‖σ (F 1)‖ ≤ exp α)
    {h : ℕ → ℝ}
    (hF_loc : ∀ ι : PrimePadicIso, ‖ι.iso (F (θ ι))‖ ≤ ((ι.prime : ℕ) : ℝ) ^ h ι.prime)
    -- 大域：素数についての和。ここだけ。
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {B : ℝ}
    (h_sum : ∀ U : Finset ℕ, (∀ p ∈ U, p.Prime) → S ⊆ U →
      α + ∑ p ∈ U, (2 * e p + n' * g p + h p) * log p ≤ B) :
    0 ≤ c + n' * b_short + B := by
  let Gram (ξ : T) : ℂ := (gram ℂ (L.lift ξ ∘ Sum.elim y z)).det
  have h_gram (ξ : T) : Gram ξ = L.volume ξ * (gram ℂ (Sum.elim y z)).det :=
    det_gram_comp (L.lift ξ) _ (by simpa using h_card)
  -- 積公式に乗せる数。どの `ξ` でも `W = F ξ * Gram ξ`。
  let W : ℂ := F 1 * Gram 1
  have hW (ξ : T) : W = F ξ * Gram ξ := by
    simp only [W, h_gram, ← mul_assoc, hF ξ]
  have h_ne : Gram 1 ≠ 0 :=
    det_gram_ne_zero_iff_linearIndependent.2 (h_indep.map_injOn _ (h_inj 1).injOn)
  have hW_ne : W ≠ 0 := mul_ne_zero hF_one h_ne
  -- 無限素点：`F 1` と、共体積。
  have hW_arch (σ : ℂ ≃+* ℂ) : ‖σ W‖ ≤ exp (α + (c + n' * b_short)) := by
    rw [map_mul, norm_mul, exp_add]
    exact mul_le_mul (hF_arch σ) ((hc.sumElim hz_short).norm_map_det_gram_le σ)
      (norm_nonneg _) (exp_nonneg _)
  -- 有限素点：`W = F (θ ι) * (|γ|²)⁻¹ ^ n' * X ι`、`X ι = (|γ|²) ^ n' * Gram (θ ι)`。
  have h_local (ι : PrimePadicIso) :
      ‖ι.iso W‖ ≤ ((ι.prime : ℕ) : ℝ) ^ (2 * e ι.prime + n' * g ι.prime + h ι.prime) := by
    obtain ⟨u, hu_det, hu_mem⟩ := he ι
    obtain ⟨u', hu'_det, hu'_mem⟩ := he ι.conj
    have h_int (μ : PrimePadicIso) (w : Matrix (Fin n) (Fin n) ℂ)
        (h_allowed : L.IsAllowed μ.prime (θ ι))
        (hw : ∀ i : Fin n, ∑ k : Fin n, w i k • y k ∈ L.integralVectors μ) :
        ∀ i : Fin n, ∑ k : Fin n, w i k • L.lift (θ ι) (y k) ∈ L.lattice (θ ι) μ :=
      fun i ↦ by simpa using mem_integralVectors.1 (hw i) (θ ι) h_allowed
    have hX : ‖ι.iso (((‖γ (θ ι)‖ : ℂ) ^ 2) ^ n' * Gram (θ ι))‖ ≤
        ((ι.prime : ℕ) : ℝ) ^ (2 * e ι.prime) := by
      have h_bound := norm_pow_mul_det_gram_le_of_complex_matrix (hθ ι) hu_det hu'_det
        (h_int ι u (hθ ι) hu_mem) (h_int ι.conj u' (hθ ι) hu'_mem)
        (fun i ↦ hz_int i ι (θ ι) (hθ ι)) (fun i ↦ hz_int i ι.conj (θ ι) (hθ ι))
      rw [rpow_def_of_pos (mod_cast ι.prime.prop.pos), mul_comm (log _), mul_assoc]
      exact h_bound
    have hγ_norm : (‖γ (θ ι)‖ : ℂ) ≠ 0 := by simpa using hγ_ne (θ ι)
    -- `W = F (θ ι) * ((|γ|²)⁻¹) ^ n' * X`、ノルムは積。指数は `h + n' g + 2 e`。
    -- いまの証明の `h_factor` と、`rpow_add`・`rpow_natCast` の並べ替え。
    sorry
  have h_nonneg : 0 ≤ (c + n' * b_short) + B :=
    HeightLe.nonneg_of_norm_le_of_sum_mul_log_le (c := (c + n' * b_short) + B)
      (α := α + (c + n' * b_short)) (e := fun p ↦ 2 * e p + n' * g p + h p) S hS hW_ne
      hW_arch h_local fun U hU hSU ↦ by linarith [h_sum U hU hSU]
  linarith

end New.TwistedLattice
