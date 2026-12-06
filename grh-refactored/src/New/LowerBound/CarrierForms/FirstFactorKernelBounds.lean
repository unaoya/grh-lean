module

public import New.LowerBound.NormalizedChainVolume.LineCoordinates
public import AutomorphicTheory.ThetaLift.Kernels.StandardKernelTranslation
public import KeyTheorems.ChainVolume.CarrierForms.DeterminantKernelEquivariance
public import KeyTheorems.ChainVolume.CarrierForms.FirstFactorKernelBounds
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import NumberTheory.ClassField.NumberTheory.Twists.TrivialTwist
public import AutomorphicTheory.AutomorphicForm.Levels.FirstFactorModulus
public import AutomorphicTheory.ThetaLift.Kernels.DefiniteKernelSize
public import New.LowerBound.NormalizedChainVolume.ClassNumberBounds

/-!
# Integrality and size bounds for the first-factor theta kernels

A rational translate tests `p`-integrality of a Weyl vector in integral coordinates. The
archimedean estimates use the squared Weyl norm, duality, and the class numbers of the groups
over which the kernels are summed.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open _root_.Exchange (CarrierIndex FlatIndex FirstFactorIndex AddedIndex)

open _root_.Exchange (firstFactorChar)

noncomputable section

namespace New.Rows

open NumberField (InfinitePlace)
open Matrix MvPolynomial ThetaLift.Rows

/-- A normalized constant kernel is integral when its source point is integral
and its source character has weight zero. Translate the target by a rational
point before applying the estimate for integral points. -/
lemma IsModKernelScale.norm_le_one_constant_of_integral_source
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

/-- When both characters have weight zero, the source may also be translated
to an integral point. -/
lemma IsModKernelScale.norm_le_one_constant_of_weight_zero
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

end New.Rows

namespace New.Data

open Real Matrix Finset Rows MvPolynomial Ideal ComplexConjugate Sum Fintype NeZero RingHom

variable {P : Parameters} {D : Data P} {ϑ : (ClassField.TameChar D.E (D.M * D.N))}

/-- Duality for a vector `v` of homogeneous polynomials of degree `n`. Its coordinates are indexed
by the basis `WeylIndex N κ` of the Weyl module of GL_N whose diagram at each `τ : T` has `κ τ h`
columns of height `h`. The norm of a coordinate vector is the square root of `weylNormSq`, its
squared norm for the positive definite Hermitian form of the Gram matrix. Let `σ` be a ring
automorphism of ℂ. Suppose that the `σ`-conjugates of the values of `v` on a set `S` have norm at
most `B`. Suppose also that a linear form `θ` has `‖σ (θ Q)‖ ≤ C` for every homogeneous `Q` of
degree `n` with `‖σ (Q z)‖ ≤ B` on `S`. Then the `σ`-conjugate of `θ ∘ v` has norm at most `C`. -/
private lemma sqrt_weylNormSq_comp_le_of_eval_le {T N ι : Type} [Fintype T] [DecidableEq T] [Fintype N]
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
lemma _root_.New.Rows.IsModKernelScale.sqrt_weylNormSq_comp_modKernelBilin_le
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

/-! ## Standard data -/

end New.Data

end
