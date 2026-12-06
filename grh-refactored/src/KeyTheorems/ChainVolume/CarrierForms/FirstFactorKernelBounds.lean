module

public import AutomorphicTheory.ThetaLift.Kernels.StandardKernelTranslation
public import AutomorphicTheory.ThetaLift.Kernels.DefiniteKernelSize
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.GramMatrix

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

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open ChainVolume

open ThetaLift

open Exchange

open Exchange

open ThetaLift.Rows Rows ThetaLift.Rows

open _root_.Exchange (CarrierIndex FlatIndex FirstFactorIndex AddedIndex firstFactorChar)

noncomputable section

namespace AdmissibleData
end AdmissibleData

namespace ThetaLift
namespace Rows
namespace IsModKernelScale
open ThetaLift.Rows.IsModKernelScale
end IsModKernelScale
end Rows
end ThetaLift

namespace ThetaLift
namespace Rows
open ThetaLift.Rows
open ThetaLift.Rows Rows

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

end Rows
end ThetaLift

namespace ThetaLift
namespace Rows
open ThetaLift.Rows
open ThetaLift.Rows Rows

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
    ThetaLift.Rows.norm_mul_transpose_le_one_of_isIntMatrix Y x h_basis ((ιₚ.comp conj).comp (Φ τ))
      hγ₁ i k
  have h_equiv := modKernelBilin_stackedDetProdCoords_change_basis κ e
    (Exchange.constantRows m j r κ rows Y) (Exchange.constantRows m j r κ rows Y')
    h_char Ψ Γ γ g h c H h_rows
  dsimp only [g] at h_equiv
  dsimp only at h_int ⊢
  rw [← h_equiv, ← weylGauge_embFin, Representation.self_inv_apply, weylGauge_le_one_iff _ hγ]
  exact h_int _ hΓ _ hγ Y' hY'

end Rows
end ThetaLift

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

namespace ThetaLift
namespace Rows
open ThetaLift.Rows
open ThetaLift.Rows Rows

open NumberField (InfinitePlace)
open Matrix MvPolynomial ThetaLift.Rows

open ThetaLift.Rows.IsModKernelScale in
/-- A normalized constant kernel is integral when its source point is integral
and its source character has weight zero. Translate the target by a rational
point before applying the estimate for integral points. -/
lemma _root_.ThetaLift.Rows.IsModKernelScale.norm_le_one_constant_of_integral_source
    {L N : Type} [Fintype L] [DecidableEq L] [Fintype N] [DecidableEq N]
    {P : Parameters} {s δ : ℕ} {c : ℂ} (hc : IsModKernelScale L N P s δ 0 c)
    {a b : AutChar (P.E s)} {eb : InfinitePlace (P.E s) → ℤ}
    {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    (ha : a.HasWeight 0 ψ) (hb : b.HasWeight eb ψ') {q : ℕ}
    {𝔪 : Modulus (P.E s)} (h_modulus : ↑(q * δ) ∈ 𝔪.ideal)
    {Ψ : Matrix N L 𝔪.ResidueRing → ℂ}
    (h_datum : ∀ x, Ψ x ∈ Seesaw.integralAway q)
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (hp : p.Coprime q)
    {g : Gf (P.E s) L} (h_integral : g ∈ integralAbove L p) (h : Gf (P.E s) N) :
    ‖ιₚ (c * modKernelStdSpace (stdSpace (P.E s) L) a b 𝔪 Ψ 1 (1, g) h)‖ ≤ 1 := by
  obtain ⟨γ, hγ, -⟩ := exists_mul_mem_integralAbove p h 1 (stdSpace (P.E s) N)
  have h_inv : modKernelStdSpace (stdSpace (P.E s) L) a b 𝔪 Ψ 1 (1, g)
      ((stdSpace (P.E s) N).embFin γ * h) =
      modKernelStdSpace (stdSpace (P.E s) L) a b 𝔪 Ψ 1 (1, g) h := by
    simpa using modKernelStdSpace_embFin_mul ha hb 𝔪 Ψ 1 1 γ g h
  rw [← h_inv]
  exact hc.norm_le_one ha hb h_modulus h_datum (isHomogeneous_one _ _) hp
    h_integral hγ (one_mem _)

open ThetaLift.Rows.IsModKernelScale in
/-- When both characters have weight zero, the source may also be translated
to an integral point. -/
lemma _root_.ThetaLift.Rows.IsModKernelScale.norm_le_one_constant_of_weight_zero
    {L N : Type} [Fintype L] [DecidableEq L] [Fintype N] [DecidableEq N]
    {P : Parameters} {s δ : ℕ} {c : ℂ} (hc : IsModKernelScale L N P s δ 0 c)
    {a b : AutChar (P.E s)}
    {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    (ha : a.HasWeight 0 ψ) (hb : b.HasWeight 0 ψ') {q : ℕ}
    {𝔪 : Modulus (P.E s)} (h_modulus : ↑(q * δ) ∈ 𝔪.ideal)
    {Ψ : Matrix N L 𝔪.ResidueRing → ℂ}
    (h_datum : ∀ x, Ψ x ∈ Seesaw.integralAway q)
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (hp : p.Coprime q)
    (g : Gf (P.E s) L) (h : Gf (P.E s) N) :
    ‖ιₚ (c * modKernelStdSpace (stdSpace (P.E s) L) a b 𝔪 Ψ 1 (1, g) h)‖ ≤ 1 := by
  obtain ⟨γ, hγ, -⟩ := exists_mul_mem_integralAbove p g 1 (stdSpace (P.E s) L)
  have h_inv : modKernelStdSpace (stdSpace (P.E s) L) a b 𝔪 Ψ 1
      (1, (stdSpace (P.E s) L).embFin γ * g) h =
      modKernelStdSpace (stdSpace (P.E s) L) a b 𝔪 Ψ 1 (1, g) h := by
    simpa using modKernelStdSpace_embFin_mul ha hb 𝔪 Ψ 1 γ 1 g h
  rw [← h_inv]
  exact hc.norm_le_one_constant_of_integral_source ha hb h_modulus h_datum hp hγ h

end Rows
end ThetaLift

namespace ChainVolume
section  -- declarations of `AdmissibleData`
open AdmissibleData
open AdmissibleData

open Real Matrix Finset Rows MvPolynomial Ideal ComplexConjugate Sum Fintype NeZero RingHom

/-- Duality for a vector `v` of homogeneous polynomials of degree `n`. Its coordinates are indexed
by the basis `WeylIndex N κ` of the Weyl module of GL_N whose diagram at each `τ : T` has `κ τ h`
columns of height `h`. The norm of a coordinate vector is the square root of `weylNormSq`, its
squared norm for the positive definite Hermitian form of the Gram matrix. Let `σ` be a ring
automorphism of ℂ. Suppose that the `σ`-conjugates of the values of `v` on a set `S` have norm at
most `B`. Suppose also that a linear form `θ` has `‖σ (θ Q)‖ ≤ C` for every homogeneous `Q` of
degree `n` with `‖σ (Q z)‖ ≤ B` on `S`. Then the `σ`-conjugate of `θ ∘ v` has norm at most `C`. -/
private lemma _root_.AdmissibleData.sqrt_weylNormSq_comp_le_of_eval_le {T N ι : Type} [Fintype T] [DecidableEq T] [Fintype N]
    [DecidableEq N] {κ : T → ℕ → ℕ} (σ : ℂ ≃+* ℂ) (θ : MvPolynomial ι ℂ →ₗ[ℂ] ℂ)
    {v : WeylIndex N κ → MvPolynomial ι ℂ} {n : ℕ} {S : Set (ι → ℂ)} {B C : ℝ}
    (hv_hom : ∀ l : WeylIndex N κ, (v l).IsHomogeneous n)
    (hv_le : ∀ z ∈ S, √(weylNormSq (σ ∘ eval z ∘ v)) ≤ B)
    (hθ : ∀ Q : MvPolynomial ι ℂ, Q.IsHomogeneous n → (∀ z ∈ S, ‖σ (Q.eval z)‖ ≤ B) →
      ‖σ (θ Q)‖ ≤ C) :
    √(weylNormSq (σ ∘ θ ∘ v)) ≤ C := by
  -- Test against a functional f of norm at most one, and apply `hθ` to Q = ∑ f l • v l.
  refine sqrt_weylNormSq_le_of_dual σ fun f hf ↦ ?_
  have hQ_hom : (∑ l, f l • v l).IsHomogeneous n :=
    (homogeneousSubmodule ι ℂ n).sum_mem fun l _ ↦ Submodule.smul_mem _ (f l) (hv_hom l)
  have hQ_le (z : ι → ℂ) (hz : z ∈ S) : ‖σ ((∑ l, f l • v l).eval z)‖ ≤ B := by
    simpa [dotProduct] using (hf (eval z ∘ v)).trans (hv_le z hz)
  simpa [dotProduct] using hθ _ hQ_hom hQ_le

/-- Bound the Weyl vector obtained by evaluating polynomial coordinates with a
scaled theta kernel. Test the vector against unit dual vectors and use the
kernel estimate on their homogeneous linear combinations. -/
lemma _root_.ThetaLift.Rows.IsModKernelScale.sqrt_weylNormSq_comp_modKernelBilin_le
    {L N : Type} [Fintype L] [DecidableEq L] [Fintype N] [DecidableEq N]
    {P : Parameters} {s δ d : ℕ} {c : ℂ} (hc : IsModKernelScale L N P s δ d c)
    {a b : AutChar (P.E s)} {ea eb : NumberField.InfinitePlace (P.E s) → ℤ}
    {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    {𝔪 : Modulus (P.E s)} {Ψ : Matrix N L 𝔪.ResidueRing → ℂ}
    {ρ X B C : ℝ} (h_radius : IsKernelPolydiscRadius P s δ d ρ)
    (h_scale : modKernelConjugateBound L N P s δ d 𝔪 ≤ Real.exp X)
    (ha : a.HasWeight ea ψ) (hb : b.HasWeight eb ψ') {A : ℕ}
    (h_datum : ∀ (σ : ℂ ≃+* ℂ) (x : Matrix N L 𝔪.ResidueRing), ‖σ (Ψ x)‖ ≤ A)
    (σ : ℂ ≃+* ℂ) {κ : NumberField.InfinitePlace (P.E s) → ℕ → ℕ}
    (v : WeylIndex N κ → MvPolynomial (NumberField.InfinitePlace (P.E s) × N × L) ℂ)
    (h_degree : ∀ l, (v l).IsHomogeneous d)
    (h_eval : ∀ z, (∀ i, ‖σ (z i)‖ ≤ ρ) → √(weylNormSq (σ ∘ eval z ∘ v)) ≤ B)
    {u : ℂ} (h_multiplier : ‖σ u‖ ≤ C) (g : Gf (P.E s) L) (h : Gf (P.E s) N) :
    √(weylNormSq (σ ∘ (u • c • modKernelBilin (stdSpace (P.E s) L) (stdSpace (P.E s) N)
      a b 𝔪 (1, g) (1, h) Ψ) ∘ v)) ≤ C * (Real.exp X * A * B) := by
  refine sqrt_weylNormSq_comp_le_of_eval_le σ _ h_degree h_eval ?_
  intro Q hQ hQ_le
  have h_kernel :
      ‖σ (c * modKernelBilin (stdSpace (P.E s) L) (stdSpace (P.E s) N)
        a b 𝔪 (1, g) (1, h) Ψ Q)‖ ≤ Real.exp X * A * B :=
    hc.norm_map_le h_radius h_scale ha hb h_datum hQ σ hQ_le g h
  simpa [smul_eq_mul, mul_assoc] using norm_mul_le_of_le h_multiplier h_kernel

end
end ChainVolume

end
