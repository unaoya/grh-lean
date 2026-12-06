module

public import KeyTheorems.ChainVolume.CarrierForms.DeterminantKernelEquivariance
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import AutomorphicTheory.ThetaLift.Chains.AdmissibleCombinations
public import Representations.UnitaryGroups.Adelic.UnitaryArithmetic.BlockSumLevels

/-!
# Bounds for the first-factor kernels and their class sums

Rational translations carry a lattice basis to an integral point. The resulting
kernel bounds control the gauge and conjugate norm through a double class sum.

## Relation to the literature

Source: undetermined.
-/

open Analysis AutomorphicForm ClassField DiscreteSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open _root_.Exchange (CarrierIndex FlatIndex FirstFactorIndex AddedIndex firstFactorChar)

noncomputable section

namespace New.Rows

open Matrix

/-- Transpose a basis matrix in an adelic lattice and multiply by a rational
point whose translate lies in the integral level. The entries remain integral
at the given place. -/
private lemma norm_mul_transpose_le_one_of_isIntMatrix
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    (Y : Matrix n n E) (g : Gf E n)
    (h_basis : IsIntMatrix (Ô E) (((g⁻¹ : Gf E n) : Matrix n n (𝔸f E)) *
      Yᵀ.map (algebraMap E (𝔸f E)))) {p : ℕ} [Fact p.Prime]
    (σ : E →+* ℂ_[p]) {γ : U (stdSpace E n).J}
    (h_integral : (stdSpace E n).embFin γ * g ∈ integralAbove n p) (i k : n) :
    ‖σ ((Y * (γ : Matrix n n E)ᵀ) i k)‖ ≤ 1 := by
  -- The matrix γ Yᵀ = (γ g)(g⁻¹ Yᵀ) becomes a product of integral matrices.
  let Z : Matrix n n (𝔸f E) :=
    ((g⁻¹ : Gf E n) : Matrix n n (𝔸f E)) *
      Yᵀ.map (algebraMap E (𝔸f E))
  have hZ_map : IsIntMatrix NormedField.valuation.integer (Z.map (adeleExtension σ)) :=
    fun a b ↦ norm_adeleExtension_le_one σ (h_basis a b)
  have h_prod : IsIntMatrix NormedField.valuation.integer
      (((γ : Matrix n n E) * Yᵀ).map σ) := by
    simpa [Z, ← Matrix.map_mul, mul_assoc, Function.comp_def] using
      (adeleExtension_mem_intGL σ h_integral).isIntMatrix.mul hZ_map
  have h_entry :
      ‖σ (((γ : Matrix n n E) * Yᵀ) k i)‖ ≤ 1 := h_prod k i
  simpa [Matrix.mul_apply, mul_comm] using h_entry

end New.Rows

namespace ThetaLift.Rows

open NumberField (InfinitePlace)
open Matrix MvPolynomial AutomorphicForm.Rows ComplexConjugate

/-- Move the two blocks and the target to integral adelic points using rational
translations. The change of the basis rows and the Weyl action transfer the
integral coordinate bound back to the original gauge. -/
lemma weylGauge_modKernelBilin_stackedDetProdCoords_le_one_of_integral_basis
    {E N : Type} [Field E] [CMType E] [WeilData E] [Fintype N] [DecidableEq N]
    {m j r extra : ℕ} {κ : InfinitePlace E → ℕ → ℕ}
    (e : Fin (2 * m) ⊕ N ≃ Fin r ⊕ Exchange.AddedIndex m j)
    (rows : InfinitePlace E → Fin extra → Fin (2 * m) → Exchange.FlatIndex m)
    (Y : Matrix (Exchange.FlatIndex m) (Exchange.FlatIndex m) E)
    (x : Gf E (Exchange.FlatIndex m)) (w : Gf E (Exchange.CarrierIndex m))
    (h_basis : IsIntMatrix (Ô E)
      (((x⁻¹ : Gf E (Exchange.FlatIndex m)) :
        Matrix (Exchange.FlatIndex m) (Exchange.FlatIndex m) (𝔸f E)) *
        Yᵀ.map (algebraMap E (𝔸f E))))
    {χ : AutChar E} {ψ : (v : FinPlace E) → MulChar (ResField v) ℂ}
    (h_char : χ.HasWeight
      (fun τ ↦ -(Fintype.card (Exchange.DetIndex (fun i : Fin r ↦ κ τ i) extra) : ℤ)) ψ)
    {𝔪 : Modulus E} (Ψ : Matrix N (Exchange.AddedIndex m j) 𝔪.ResidueRing → ℂ)
    (c : ℂ) (H : ℤ) {p : ℕ} [Fact p.Prime] [PadicPlace p] :
    let ζ Y₀ := Exchange.stackedDetProdCoords κ e (Exchange.constantRows m j r κ rows Y₀)
    let vector Y₀ (g : Gf E (Exchange.AddedIndex m j)) (h : Gf E N) :=
      star (c • modKernelBilin (stdSpace E (Exchange.AddedIndex m j)) (stdSpace E N)
        χ χ 𝔪 (1, g) (1, h) Ψ ∘ (H • ζ Y₀))
    (∀ g' ∈ integralAbove (Exchange.AddedIndex m j) p, ∀ h' ∈ integralAbove N p,
      ∀ Y₀ : Matrix (Exchange.FlatIndex m) (Exchange.FlatIndex m) E,
        (∀ τ i k, ‖ιₚ (conj (Φ τ (Y₀ i k)))‖ ≤ 1) →
        ∀ l, ‖ιₚ (vector Y₀ g' h' l)‖ ≤ 1) →
    ∀ h, weylGauge κ 0 h (vector Y (U.blockSumOne (1, U.blockSumOne (x, w))) h) ≤ 1 := by
  let g : Gf E (AddedIndex m j) := U.blockSumOne (1, U.blockSumOne (x, w))
  refine fun h_int h ↦ ?_
  obtain ⟨γ₁, hγ₁, -⟩ := exists_mul_mem_integralAbove p x 1 (stdSpace E (FlatIndex m))
  obtain ⟨γ₂, hγ₂, -⟩ := exists_mul_mem_integralAbove p w 1 (stdSpace E (CarrierIndex m))
  obtain ⟨γ, hγ, -⟩ := exists_mul_mem_integralAbove p h 1 (stdSpace E N)
  let Γ : U (stdSpace E (AddedIndex m j)).J := U.blockSumOne (1, U.blockSumOne (γ₁, γ₂))
  let Y' : Matrix (FlatIndex m) (FlatIndex m) E := Y * (γ₁ : Matrix (FlatIndex m) (FlatIndex m) E)ᵀ
  have hΓ : (stdSpace E (AddedIndex m j)).embFin Γ * g ∈ integralAbove (AddedIndex m j) p :=
    UnitaryGroups.blockSumOne_mul_mem_localLevel (S := {v | ↑p ∈ v.asIdeal}) (γ := 1) (by simp)
      (UnitaryGroups.blockSumOne_mul_mem_localLevel hγ₁ hγ₂)
  have h_rows := Exchange.constantRows_mul_transpose_eq_mul_fromBlocks_at (j := j) (r := r)
    κ rows Y (γ₁ : Matrix (FlatIndex m) (FlatIndex m) E) (γ₂ : Matrix (CarrierIndex m) (CarrierIndex m) E)
  have hY' (τ : InfinitePlace E) (i k : FlatIndex m) : ‖ιₚ (conj (Φ τ (Y' i k)))‖ ≤ 1 :=
    New.Rows.norm_mul_transpose_le_one_of_isIntMatrix Y x h_basis ((ιₚ.comp conj).comp (Φ τ))
      hγ₁ i k
  have h_equiv := modKernelBilin_stackedDetProdCoords_change_basis κ e
    (Exchange.constantRows m j r κ rows Y) (Exchange.constantRows m j r κ rows Y')
    h_char Ψ Γ γ g h c H h_rows
  dsimp only [g] at h_equiv
  dsimp only at h_int ⊢
  rw [← h_equiv, ← weylGauge_embFin, Representation.self_inv_apply, weylGauge_le_one_iff _ hγ]
  exact h_int _ hΓ _ hγ Y' hY'

end ThetaLift.Rows

open Matrix Finset ThetaLift.Rows in
/-- Each summand of the added datum is a value of a finite additive character,
so the datum is integral at the allowed primes. -/
lemma Exchange.addedDatum_mem_integralAway
    {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
    (m j : ℕ) (modulus chosen : Modulus E)
    (reduce : modulus.ResidueRing →+* chosen.ResidueRing)
    (u : Matrix (CarrierIndex m) (FirstFactorIndex n m j) chosen.ResidueRing)
    (x : Matrix (FirstFactorIndex n m j) (AddedIndex m j) modulus.ResidueRing) (d : ℕ) :
    Exchange.addedDatum m j modulus chosen reduce u x ∈ Seesaw.integralAway d := by
  have h_char (y : Matrix (FirstFactorIndex n m j) (CarrierIndex m) chosen.ResidueRing) :
      traceChar u y ∈ Seesaw.integralAway d := fun _ _ _ ι ↦
    ((ι.compAddChar _).norm_apply _).le
  unfold Exchange.addedDatum
  split
  · exact sum_mem fun g _ ↦ h_char _
  · exact zero_mem _

open Matrix Finset Fintype ThetaLift.Rows in
/-- Each conjugate of the added datum is bounded by the number of terms in its
sum of values of a finite additive character. -/
lemma Exchange.norm_map_addedDatum_le
    {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
    (m j : ℕ) (modulus chosen : Modulus E)
    (reduce : modulus.ResidueRing →+* chosen.ResidueRing)
    (u : Matrix (CarrierIndex m) (FirstFactorIndex n m j) chosen.ResidueRing)
    (σ : ℂ ≃+* ℂ) (x : Matrix (FirstFactorIndex n m j) (AddedIndex m j) modulus.ResidueRing) :
    ‖σ (Exchange.addedDatum m j modulus chosen reduce u x)‖ ≤
      card (GL (CarrierIndex m) chosen.ResidueRing) := by
  unfold Exchange.addedDatum
  split
  · simpa using! norm_sum_le_of_le univ fun _ _ ↦ ((σ.toRingHom.compAddChar _).norm_apply _).le
  · simp

open Matrix MvPolynomial Rows Fintype

/-- Multiplying by a common multiple of the stabilizer orders for each class
sum preserves the gauge bound through a double class sum. -/
lemma _root_.AutomorphicForm.Rows.weylGauge_sq_smul_stdClassSum_stdClassSum_le_one
    {E L N V : Type} [Field E] [CMType E]
    [Fintype L] [DecidableEq L] [Fintype N] [DecidableEq N]
    [Fintype V] [DecidableEq V] {κ : NumberField.InfinitePlace E → ℕ → ℕ}
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (h : Gf E V) {A : ℕ}
    (h_left : ∀ w : Gf E L, Nat.card (classAut stdRatPoints (stdLevel E L) w) ∣ A)
    (h_right : ∀ v : Gf E N, Nat.card (classAut stdRatPoints (stdLevel E N) v) ∣ A)
    {f : Gf E L → Gf E N → WeylIndex V κ → ℂ}
    (hf : ∀ w v, weylGauge κ 0 h (f w v) ≤ 1) :
    weylGauge κ 0 h ((A ^ 2 : ℂ) • stdClassSum (stdLevel E L)
      fun w ↦ stdClassSum (stdLevel E N) (f w)) ≤ 1 := by
  have h_inner (w : Gf E L) :
      weylGauge κ 0 h ((A : ℂ) • stdClassSum (stdLevel E N) (f w)) ≤ 1 := by
    simpa using weylGauge_classSum_le_one h h_right (c := 1) (f := f w)
      (fun v ↦ by simpa using hf w v)
  simpa [pow_two] using weylGauge_classSum_le_one h h_left h_inner

open Real in
/-- Each class sum increases the conjugate Weyl norm by at most its class
number. Apply an explicit numerical bound after squaring the estimate. -/
lemma _root_.AutomorphicForm.Rows.weylNormSq_smul_stdClassSum_stdClassSum_le
    {E L N V : Type} [Field E] [CMType E]
    [Fintype L] [DecidableEq L] [Fintype N] [DecidableEq N]
    [Fintype V] [DecidableEq V] {κ : NumberField.InfinitePlace E → ℕ → ℕ}
    (σ : ℂ ≃+* ℂ) (z : ℂ) {B C : ℝ}
    {f : Gf E L → Gf E N → WeylIndex V κ → ℂ}
    (h_size : ‖σ z‖ ^ 2 * (Nat.card (StdClasses (stdLevel E L)) *
      (Nat.card (StdClasses (stdLevel E N)) * B)) ^ 2 ≤ C)
    (hf : ∀ w v, √(weylNormSq (σ ∘ f w v)) ≤ B) :
    weylNormSq (σ ∘ (z • stdClassSum (stdLevel E L)
      fun w ↦ stdClassSum (stdLevel E N) (f w))) ≤ C := by
  have h_sum : √(weylNormSq (σ ∘ stdClassSum (stdLevel E L)
      fun w ↦ stdClassSum (stdLevel E N) (f w))) ≤ Nat.card (StdClasses (stdLevel E L)) *
        (Nat.card (StdClasses (stdLevel E N)) * B) :=
    sqrt_weylNormSq_classSum_le σ fun w ↦ sqrt_weylNormSq_classSum_le σ (hf w)
  rw [weylNormSq_comp_smul]
  exact (mul_le_mul_of_nonneg_left (sqrt_le_iff.1 h_sum).2 (sq_nonneg _)).trans h_size

end
