module

public import NumberTheory.ProductFormula.CoordinateMinors

/-!
# Source colength at a rational prime

## Relation to the literature

Source: new. The logarithmic colength bound combines the norms at the embeddings over a prime
for use in the product formula.
-/

open NumberFields

@[expose] public section

open scoped NNReal ENNReal

noncomputable section

namespace ProductFormula

/-- The supremum of the local source colength norms over all embeddings at `p`. -/
def primeSourceColengthNorm (κ : PrimePadicIso → ℝ≥0∞) (p : Nat.Primes) : ℝ≥0∞ :=
  ⨆ (ι : PrimePadicIso) (_ : ι.prime = p), κ ι

/-- The logarithm to base `p` of the supremum of source colength norms over `p`. -/
def primeSourceColength (κ : PrimePadicIso → ℝ≥0∞) (p : Nat.Primes) : ℝ :=
  Real.log (primeSourceColengthNorm κ p).toReal / Real.log (p : ℕ)

/-- A power bound at every embedding above `p` bounds the logarithmic colength by its exponent. -/
lemma primeSourceColength_le (κ : PrimePadicIso → ℝ≥0∞) (p : Nat.Primes) {b : ℝ}
    (hκ : ∀ ι : PrimePadicIso, ι.prime = p → κ ι ≤ ENNReal.ofReal (((p : ℕ) : ℝ) ^ b))
    (h₁ : 1 ≤ primeSourceColengthNorm κ p) :
    primeSourceColength κ p ≤ b := by
  have hp : (1 : ℝ) < (p : ℕ) := by exact_mod_cast p.prop.one_lt
  have h_sup : primeSourceColengthNorm κ p ≤ ENNReal.ofReal (((p : ℕ) : ℝ) ^ b) :=
    iSup_le fun ι ↦ iSup_le fun he ↦ hκ ι he
  have h_fin : primeSourceColengthNorm κ p ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top h_sup
  have h_pos : 0 < (primeSourceColengthNorm κ p).toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le h₁).ne' h_fin
  have h_real := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_sup
  rw [ENNReal.toReal_ofReal (by positivity)] at h_real
  have h_log_bound := Real.log_le_log h_pos h_real
  rw [Real.log_rpow (zero_lt_one.trans hp)] at h_log_bound
  exact (div_le_iff₀ (Real.log_pos hp)).2 h_log_bound

/-- Raising `p` to the logarithmic colength recovers the positive supremum in `ℝ`. -/
lemma rpow_primeSourceColength (κ : PrimePadicIso → ℝ≥0∞) (p : Nat.Primes)
    (h_pos : 0 < (primeSourceColengthNorm κ p).toReal) :
    ((p : ℕ) : ℝ) ^ primeSourceColength κ p = (primeSourceColengthNorm κ p).toReal := by
  have hp : (1 : ℝ) < (p : ℕ) := by exact_mod_cast p.prop.one_lt
  rw [primeSourceColength, Real.rpow_def_of_pos (zero_lt_one.trans hp),
    mul_comm (Real.log (p : ℕ)), div_mul_cancel₀ _ (Real.log_pos hp).ne', Real.exp_log h_pos]

/-- Pointwise bounds for the source colength imply finite primewise suprema and bounds
on their logarithms. -/
theorem primeSourceColength_bounds_of_colengthNorm_le
    {V J : Type} [AddCommGroup V] [Module ℂ V] [Fintype J]
    (cs : PrimePadicIso → V →ₗ[ℂ] J → ℂ)
    (I : (ι : PrimePadicIso) → Submodule ι.integers V) (b : Nat.Primes → ℝ)
    (h_bound : ∀ ι, colengthNorm ι (cs ι) (I ι) ≤
      ENNReal.ofReal (((ι.prime : ℕ) : ℝ) ^ b ι.prime)) (p : Nat.Primes) :
    primeSourceColengthNorm (fun ι ↦ colengthNorm ι (cs ι) (I ι)) p ≠ ⊤ ∧
      primeSourceColength (fun ι ↦ colengthNorm ι (cs ι) (I ι)) p ≤ b p := by
  let κ (ι : PrimePadicIso) := colengthNorm ι (cs ι) (I ι)
  have h_atPrime (ι : PrimePadicIso) (h : ι.prime = p) :
      κ ι ≤ ENNReal.ofReal (((p : ℕ) : ℝ) ^ b p) := by
    simpa only [h] using h_bound ι
  have h_sup : primeSourceColengthNorm κ p ≤ ENNReal.ofReal (((p : ℕ) : ℝ) ^ b p) :=
    iSup_le fun ι ↦ iSup_le (h_atPrime ι)
  refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top h_sup, primeSourceColength_le κ p h_atPrime ?_⟩
  let : Fact (p : ℕ).Prime := ⟨p.prop⟩
  obtain ⟨iso⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero
    (Cardinal.mk_complex ▸ Cardinal.cantor Cardinal.aleph0)
    (Quotient.exact (mk_complex_eq_mk_padicAlgCl (p := (p : ℕ))))
  let ι : PrimePadicIso := ⟨p, iso⟩
  exact (one_le_colengthNorm ι (cs ι) (I ι)).trans
    (le_iSup_of_le ι (le_iSup_of_le rfl le_rfl))

open Finset

private lemma coordinateMinorNorm_le_pow_card_of_mem
    {V J S G : Type} [AddCommGroup V] [Module ℂ V] [Fintype J] [Fintype S] [DecidableEq S]
    (ι : PrimePadicIso) (c : V →ₗ[ℂ] J → ℂ) {y : S → V} (t : Finset G)
    {A : G → Set V} {b : ℝ≥0}
    (hA : ∀ s ∈ t, ∀ (n : ℕ) (z : Fin n → V), (∀ i, z i ∈ A s) → coordinateMinorNorm ι c z ≤ b)
    (hy : ∀ i : S, ∃ s ∈ t, y i ∈ A s) :
    coordinateMinorNorm ι c y ≤ b ^ t.card := by
  induction t using Finset.cons_induction generalizing S with
  | empty =>
    have : IsEmpty S := ⟨fun i ↦ by simpa using hy i⟩
    simp [coordinateMinorNorm, Matrix.maximalMinorNorm_of_isEmpty]
  | cons s t hs ih =>
    classical
    let inSet (i : S) : Prop := y i ∈ A s
    let f : Fin (Fintype.card { i : S // inSet i }) ≃ { i : S // inSet i } :=
      (Fintype.equivFin _).symm
    let left : { i : S // inSet i } → V := fun i ↦ y i
    let right : { i : S // ¬inSet i } → V := fun i ↦ y i
    have h_mem : coordinateMinorNorm ι c left ≤ b := by
      have h_eq := Matrix.maximalMinorNorm_submatrix_equiv ι.iso.toRingHom (coordinateMatrix c left) f
      have h_mat : (coordinateMatrix c left).submatrix f id = coordinateMatrix c (left ∘ f) := rfl
      rw [h_mat] at h_eq
      rw [coordinateMinorNorm, ← h_eq]
      exact hA s (Finset.mem_cons_self s t) _ (left ∘ f) (fun i ↦ (f i).prop)
    have h_rest : coordinateMinorNorm ι c right ≤ b ^ t.card :=
      ih (fun s' hs' ↦ hA s' (Finset.mem_cons_of_mem hs')) fun i ↦ by
        simpa [right, i.prop, inSet] using hy i
    have h_stack : Matrix.fromRows (coordinateMatrix c left) (coordinateMatrix c right) =
        (coordinateMatrix c y).submatrix (Equiv.sumCompl inSet) id := by
      ext (i | i) j <;> rfl
    rw [coordinateMinorNorm,
      ← Matrix.maximalMinorNorm_submatrix_equiv ι.iso.toRingHom (coordinateMatrix c y) (Equiv.sumCompl inSet),
      ← h_stack, Finset.card_cons, pow_succ']
    exact (Matrix.maximalMinorNorm_fromRows_le ι.iso.toRingHom _ _).trans (mul_le_mul' h_mem h_rest)

/-- If the normalized maps send the source coordinate lattice into the target coordinate
lattice, the full-family minor norm is bounded by the colength bound for each map and the
integer gain for each vector. -/
theorem coordinateMinorNorm_le_of_colengthNorm
    {V W G J Jsrc : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [Fintype J] [Fintype Jsrc]
    (ι : PrimePadicIso) (c : W →ₗ[ℂ] J → ℂ) (cs : V →ₗ[ℂ] Jsrc → ℂ)
    (I : Submodule ι.integers V) (κ : PrimePadicIso → ℝ≥0∞)
    (t : Finset G) (maps : G → V →ₗ[ℂ] W) (gain : ℤ) {n : ℕ} {y : Fin n → W}
    (hy : ∀ i, ∃ s ∈ t, y i ∈ maps s '' (I : Set V))
    (hmap : ∀ s ∈ t, ∀ x ∈ coordinateLattice ι cs,
      (((ι.prime : ℕ) : ℂ) ^ (-gain)) • maps s x ∈ coordinateLattice ι c)
    (hκ : colengthNorm ι cs I ≤ κ ι)
    (hκ_fin : primeSourceColengthNorm κ ι.prime ≠ ⊤) :
    (coordinateMinorNorm ι c y : ℝ) ≤
      ((ι.prime : ℕ) : ℝ) ^ (t.card * primeSourceColength κ ι.prime - n * (gain : ℝ)) := by
  let : PadicPlace ι.prime := ι.place
  let p : ℕ := ι.prime
  let a : ℂ := (p : ℂ) ^ (-gain)
  let B := primeSourceColengthNorm κ ι.prime
  have hκ_sup : κ ι ≤ B :=
    le_iSup_of_le ι (le_iSup_of_le rfl le_rfl)
  have hB : 1 ≤ B := (one_le_colengthNorm ι cs I).trans (hκ.trans hκ_sup)
  have h_real : 1 ≤ B.toReal := by simpa using ENNReal.toReal_mono hκ_fin hB
  have hp : 0 < (p : ℝ) := by exact_mod_cast ι.prime.prop.pos
  let f (s : G) : V →ₗ[ℂ] W := a • maps s
  let images (s : G) : Set W := f s '' (I : Set V)
  have h_norm : coordinateMinorNorm ι c (fun i ↦ a • y i) ≤ B.toNNReal ^ t.card := by
    apply coordinateMinorNorm_le_pow_card_of_mem ι c t (A := images)
    · intro s hs k z hz
      choose x hx h_eq using hz
      have hz_eq : z = f s ∘ x := funext fun i ↦ (h_eq i).symm
      have h_map := coordinateAllMinorNorm_map_le ι (c := cs) (c' := c) (f s) ⊤
        (fun φ _ hφ ↦ hmap s hs φ hφ) x (fun _ ↦ Submodule.mem_top)
      have h_bound := (coordinateAllMinorNorm_le_colengthNorm ι cs I
        (fun i ↦ ⟨x i, hx i⟩)).trans (hκ.trans hκ_sup)
      have h_bound' : coordinateAllMinorNorm ι cs x ≤ B.toNNReal := by
        rwa [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hκ_fin]
      rw [hz_eq]
      exact (Matrix.maximalMinorNorm_le_allMinorNorm _ _).trans (h_map.trans h_bound')
    · intro i
      obtain ⟨s, hs, x, hx, h_eq⟩ := hy i
      exact ⟨s, hs, x, hx, congrArg (fun v ↦ a • v) h_eq⟩
  have h_mat : coordinateMatrix c (fun i ↦ a • y i) = a • coordinateMatrix c y := by
    ext i j
    simp [coordinateMatrix]
  have h_scale_norm : ‖ι.iso a‖ = (p : ℝ) ^ (gain : ℝ) := by
    rw [← ι.norm_place, Real.rpow_intCast]
    simp [a, p, norm_p_eq_inv]
  have h_norm_real : ((p : ℝ) ^ (gain : ℝ)) ^ n * (coordinateMinorNorm ι c y : ℝ) ≤
      B.toReal ^ t.card := by
    unfold coordinateMinorNorm at h_norm
    rw [h_mat, Matrix.maximalMinorNorm_smul, Fintype.card_fin] at h_norm
    have h' := NNReal.coe_le_coe.mpr h_norm
    simpa only [NNReal.coe_mul, NNReal.coe_pow, coe_nnnorm,
      RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, h_scale_norm,
      ENNReal.coe_toNNReal_eq_toReal, coordinateMinorNorm] using h'
  have h_log_eq : (p : ℝ) ^ primeSourceColength κ ι.prime = B.toReal :=
    rpow_primeSourceColength κ ι.prime (zero_lt_one.trans_le h_real)
  rw [Real.rpow_sub hp, mul_comm (t.card : ℝ), Real.rpow_mul_natCast hp.le, h_log_eq,
    mul_comm (n : ℝ), Real.rpow_mul_natCast hp.le]
  exact (le_div_iff₀ (by positivity)).2 (by simpa only [mul_comm] using h_norm_real)

end ProductFormula

end
