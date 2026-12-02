module

public import New.ThetaFunction.JetScale.Periods

/-! # Tight frames of powers of a root of unity -/

@[expose] public section

noncomputable section

section TightFrameExists

open Finset ComplexConjugate NumberField

namespace New

/-- Taking each vector of a tight frame `k` times as often multiplies its length by `k`. -/
lemma IsTightFrame.mul_left {E I : Type} [Field E] [CMType E] [WeilData E] [Fintype I] {w : I → E}
    {m : I → ℕ} {M : ℕ} (h_frame : IsTightFrame w m M) (k : ℕ) :
    IsTightFrame w (fun i : I ↦ k * m i) (k * M) := by
  refine ⟨h_frame.finiteImage_mem, fun σ τ ↦ ?_⟩
  simp only [Nat.cast_mul, mul_assoc, ← mul_sum, h_frame.sum_mul_conj, mul_ite, mul_zero]

namespace Parameters

variable {P : Parameters} {s p : ℕ} [Fact p.Prime] [ι : PadicPlace p]

/-- The integers of `P.E s` have integral finite image: for `a` in the ring of integers `𝓞 (P.E s)`,
the finite adele `α⁻¹ a` (`finiteImage id a`) lies in `Ô (P.E s)`. -/
lemma finiteImage_coe_mem (a : 𝓞 (P.E s)) : finiteImage id (a : P.E s) ∈ Ô (P.E s) := by
  rw [finiteImage_id_eq_inv_alpha_mul]
  exact mul_mem inv_alpha_mem (algebraMap_mem_Ô.2 a.isIntegral_coe)

/-- Two embeddings `Φ σ`, `Φ τ` of the CM type that agree on a primitive `q₁`-th root of unity
belong to the same infinite place. -/
lemma eq_of_phi_eq_of_isPrimitiveRoot {z : P.E s} (hz : IsPrimitiveRoot z (P.q₁ s))
    {σ τ : P.Φ s} (h_phi : Φ σ z = Φ τ z) : σ = τ := by
  -- Both embeddings are `K`-linear, and `z` generates `E` over `K`.
  let lift (v : P.Φ s) : P.E s →ₐ[P.K] ℂ := ⟨Φ v, P.phi_algebraMap s v⟩
  have h_lift : lift σ = lift τ := (hz.powerBasis P.K).algHom_ext h_phi
  exact Function.LeftInverse.injective mk_Φ (congrArg AlgHom.toRingHom h_lift)

/-- Orthogonality of characters: for parameters `P : Parameters`, `s : ℕ` and a primitive `q₁`-th
root of unity `z` of `E = P.E s`, with `q₁ = P.q₁ s`, the powers `z ^ i`, `0 ≤ i < q₁`, are a tight
frame of length `q₁` with all multiplicities `1`. -/
lemma isTightFrame_pow {z : P.E s} (hz : IsPrimitiveRoot z (P.q₁ s)) :
    IsTightFrame (fun i : Fin (P.q₁ s) ↦ z ^ i.val) 1 (P.q₁ s) := by
  refine ⟨fun i ↦ finiteImage_coe_mem (hz.toInteger ^ i.val), fun σ τ ↦ ?_⟩
  have h_prim (v : P.Φ s) : IsPrimitiveRoot (Φ v z) (P.q₁ s) := hz.map_of_injective (Φ v).injective
  have h_ne : Φ τ z ≠ 0 := (h_prim τ).ne_zero (NeZero.ne _)
  have h_conj : conj (Φ τ z) = (Φ τ z)⁻¹ :=
    (Complex.inv_eq_conj ((h_prim τ).norm'_eq_one (NeZero.ne _))).symm
  simp only [Pi.one_apply, Nat.cast_one, one_mul, map_pow, h_conj, ← mul_pow, ← sum_range]
  split_ifs with h_eq
  · simp [h_eq, h_ne]
  · have h_ne_one : Φ σ z * (Φ τ z)⁻¹ ≠ 1 := fun h_one ↦
      h_eq (eq_of_phi_eq_of_isPrimitiveRoot hz ((mul_inv_eq_one₀ h_ne).1 h_one))
    rw [geom_sum_eq h_ne_one]
    simp [mul_pow, (h_prim σ).pow_eq_one, (h_prim τ).pow_eq_one]

variable (P s) in
/-- The powers `ζ ^ i`, `0 ≤ i < q₁`, each taken `k` times, form a tight frame (`IsTightFrame`) with
frame bound `k * q₁`. -/
lemma isTightFrame_zeta_pow (k : ℕ) :
    IsTightFrame (fun i : Fin (P.q₁ s) ↦ P.ζ s ^ i.val) (fun _ : Fin (P.q₁ s) ↦ k)
      (k * P.q₁ s) := by
  simpa only [Pi.one_apply, mul_one] using (isTightFrame_pow isPrimitiveRoot_zeta).mul_left k

end Parameters

end New

end TightFrameExists

end
