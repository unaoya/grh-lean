module

public import AutomorphicTheory.ThetaFunction.JetScale.Periods
public import AutomorphicTheory.ThetaFunction.SpaceTheta.JetLines

/-! # Theta functions of resolution products -/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

open Weil


noncomputable section

/-!
## Vectors built from sections along a tight frame

Fourier inversion turns a product of monomial sections into the theta function of a vector.
-/

namespace ThetaFunction
end ThetaFunction
namespace CyclotomicTower.Parameters
open ThetaFunction

open NumberField Complex Finset Space CMLattice ComplexConjugate Fintype stdLattice QuadField
  WeilData Pointwise

variable {P : Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}

/-- The period `cmPeriod` lies in the lattice `cmPeriod 𝓞_K` of the curve `cmCurve`. -/
lemma cmPeriod_mem_cmCurve_lattice : (P.cmPeriod : ℂ) ∈ P.cmCurve.Λ :=
  latticeModule_cmCurve.ge (mem_scaledIdeal.2 ⟨1, by simp⟩)

section FrameProduct

variable {V : Space (P.E s) n ε} {I : Type}

/-- The point `-b ⟨γ k, w j⟩` of `ℂ` for `i = (j, k)`, where
`⟨x, y⟩ = ∑ τ, Φ τ x * conj (Φ τ y)` is the sum over the CM type. -/
def resolutionShift (b : ℂ) (w : I → P.E s) (γ : n → P.E s) (i : I × n) : ℂ :=
  b * -∑ τ : InfinitePlace (P.E s), Φ τ (γ i.2) * conj (Φ τ (w i.1))

/-- The coefficients of the linear form `z ↦ a * ∑ τ, conj (Φ τ (w j)) * z (τ, k)` for
`i = (j, k)`. -/
def resolutionFormCoeff (a : ℂ) (w : I → P.E s) (i : I × n) (y : InfinitePlace (P.E s) × n) : ℂ :=
  if y.2 = i.2 then a * conj (Φ y.1 (w i.1)) else 0

/-- The linear form `z ↦ a * ∑ τ, conj (Φ τ (w j)) * z (τ, k)` for `i = (j, k)`. -/
def resolutionLinearForm (a : ℂ) (w : I → P.E s) (i : I × n) :
    (InfinitePlace (P.E s) × n → ℂ) →L[ℂ] ℂ :=
  ∑ τ : InfinitePlace (P.E s), (a * conj (Φ τ (w i.1))) • .proj (τ, i.2)

/-- Evaluation on `z` is the dot product of the vector of coefficients with `z`. -/
lemma resolutionLinearForm_apply_eq_dotProduct (a : ℂ) (w : I → P.E s) (i : I × n)
    (z : InfinitePlace (P.E s) × n → ℂ) :
      resolutionLinearForm a w i z = resolutionFormCoeff a w i ⬝ᵥ z := by
  simp [resolutionLinearForm, resolutionFormCoeff, dotProduct, sum_prod_type]

/-- For `i = (j, k)` the linear form `resolutionLinearForm a w i` is
`z ↦ a * ∑ τ, conj (Φ τ (w j)) * z (τ, k)`. The vector `realImage γ` is the image of `γ` at the
infinite places in Fock coordinates; its entry at `(τ, k)` is `P.areaScale * Φ τ (γ k)`, with
`P.areaScale = √(2π / √d)`. At this vector the form with `a = b / P.areaScale` takes the value
`b * ∑ τ, Φ τ (γ k) * conj (Φ τ (w j))`. -/
lemma resolutionLinearForm_realImage {P : Parameters} {s : ℕ} {n I : Type} (b : ℂ) (w : I → P.E s)
    (γ : n → P.E s) (i : I × n) :
    resolutionLinearForm (b / P.areaScale) w i (realImage γ) =
      b * ∑ τ : InfinitePlace (P.E s), Φ τ (γ i.2) * conj (Φ τ (w i.1)) := by
  have h_coord (τ : InfinitePlace (P.E s)) : realImage γ (τ, i.2) = P.areaScale * Φ τ (γ i.2) := by
    simp [realImage_apply, val_scaleIdele_fst, Real.sqrt_div_self, areaScale, j, field]
  simp only [resolutionLinearForm, _root_.sum_apply, mul_sum]
  refine sum_congr rfl fun τ _ ↦ ?_
  simp [h_coord, field]

/-- Let `x`, `y` in `P.E s` have integral finite images `α⁻¹ x`, `α⁻¹ y` (`finiteImage id`). Then
multiplying `a ∈ C.Λ` by `x† y = ∑ τ, Φ τ y * conj (Φ τ x)` gives an element of the CM lattice
`C.Λ`. -/
lemma mul_sum_mul_conj_mem_lattice {C : CMLattice P.d} {a : ℂ} {x y : P.E s} (ha : a ∈ C.Λ)
    (hy : finiteImage id y ∈ Ô (P.E s)) (hx : finiteImage id x ∈ Ô (P.E s)) :
    a * ∑ τ : InfinitePlace (P.E s), Φ τ y * conj (Φ τ x) ∈ C.Λ := by
  rw [mul_comm]
  exact C.mul_mem_of_quadInt (sum_mul_conj_mem_quadInt hy hx) ha

/-- `F` is the product of the functions `f i` along the vectors `w` at scale `b`: for a rational
vector `γ`, the theta function of `V.ϱ (finVec (finiteImage γ)) F`, the translate of `F` by the
finite image of `γ`, is the product of the twisted translates of the `f i`, each evaluated at a
linear form. The factor `i = (j, k)` is translated by `resolutionShift b w γ i` in degree `m j`:
`C.twistedTranslate m l g` is `z ↦ g (z + l)` times a Gaussian factor. -/
structure IsResolutionProduct [Fintype I] (V : Space (P.E s) n ε) (C : CMLattice P.d) (b : ℂ)
    (w : I → P.E s) (m : I → ℕ) (f : I × n → ℂ → ℂ) (F : 𝒮 V) : Prop where
  /-- `F` lies in the finite part of `V`. -/
  mem_finitePart : F ∈ V.finitePart
  /-- The factors are entire. -/
  differentiable (i : I × n) : Differentiable ℂ (f i)
  /-- The product formula; `P.areaScale = √(2π / √d)`. -/
  entireTheta_translate (γ : n → P.E s) (z : InfinitePlace (P.E s) × n → ℂ) :
    entireTheta (V.ϱ (finVec (finiteImage γ)) F) z =
      ∏ i : I × n, C.twistedTranslate (m i.1) (resolutionShift b w γ i) (f i)
        (resolutionLinearForm (b / P.areaScale) w i z)

variable [Fintype I]

/-- The theta value of the translate of a resolution product `F` by the finite image of a rational
vector `γ` is the product of the values at `0` of the translated factors. -/
lemma IsResolutionProduct.theta_translate {C : CMLattice P.d} {b : ℂ} {w : I → P.E s} {m : I → ℕ}
    {f : I × n → ℂ → ℂ} {F : 𝒮 V} (hF : IsResolutionProduct V C b w m f F) (γ : n → P.E s) :
    V.θ (V.ϱ (finVec (finiteImage γ)) F) =
      ∏ i : I × n, C.twistedTranslate (m i.1) (resolutionShift b w γ i) (f i) 0 := by
  simpa only [entireTheta_zero, map_zero] using hF.entireTheta_translate γ 0

/-- Let `V` be a standard space, `C` a lattice in `ℂ` with complex multiplication by the integers of
`K`, and `F` the resolution product of the entire functions `f i`: for every rational vector `γ`,
the function `entireTheta F'` of the translate `F' = V.ϱ (finVec (finiteImage γ)) F` is the product
over `i = (j, k)` of the functions `C.twistedTranslate (m j) l (f i)`, with
`l = -b * ∑ τ, Φ τ (γ k) * conj (Φ τ (w j))`, each at the linear form `z ↦ b / P.areaScale * ∑ τ,
conj (Φ τ (w j)) * z (τ, k)`. Here `C.twistedTranslate n l g` is `z ↦ exp (-n * π * (z * conj
l + |l|² / 2) / C.area) * g (z + l)`. Then `V.jetSeries c F'`, the Taylor series at `0` of
`z ↦ entireTheta F' (c • z)`, is the product of the Taylor series of these translated functions,
each evaluated at the linear form `b / P.areaScale * c * ∑ τ, conj (Φ τ (w j)) * X (τ, k)`. -/
lemma IsResolutionProduct.jetSeries_translate {C : CMLattice P.d} {b : ℂ} {w : I → P.E s}
    {m : I → ℕ} {f : I × n → ℂ → ℂ} {F : 𝒮 V} [hV : V.IsStd]
    (hF : IsResolutionProduct V C b w m f F) (γ : n → P.E s) (c : ℂ) :
    V.jetSeries c (V.ϱ (finVec (finiteImage γ)) F) =
      ∏ i : I × n, (taylorAtZero (C.twistedTranslate (m i.1) (resolutionShift b w γ i) (f i))).subst
        (linearSeries (resolutionFormCoeff (b / P.areaScale * c) w i)) := by
  obtain rfl : ε = 1 := hV.signs_eq_one
  have h_prod (z : InfinitePlace (P.E s) × n → ℂ) :
      entireTheta (V.ϱ (finVec (finiteImage γ)) F) (c • z) =
        ∏ i : I × n, C.twistedTranslate (m i.1) (resolutionShift b w γ i) (f i)
          (resolutionFormCoeff (b / P.areaScale * c) w i ⬝ᵥ z) := by
    simp [hF.entireTheta_translate, resolutionLinearForm_apply_eq_dotProduct, resolutionFormCoeff,
      dotProduct, mul_sum, mul_assoc, mul_left_comm]
  have hf : ∀ i : I × n, Differentiable ℂ (f i) := hF.differentiable
  exact jetSeries_eq_prod_of_entireTheta_smul (rho_finVec_mem_finitePart _ hF.mem_finitePart)
    (fun i ↦ by fun_prop) h_prod

/-- Let `δ δ̄ = N ≠ 0` for an integer `δ` of `K`, and let `b δ̄` lie in the lattice `C.Λ`. Let each
finite adele `finiteImage w j = α⁻¹ w j`, with `α = P.α s`, lie in the ring `Ô E` of integral adeles
of `E = P.E s`; that is, `w j` lies in `𝔞₀ = E ∩ α Ô`. Suppose that `F` is the resolution product of
the monomial sections `θ ^ r * (σ ^ 2) ^ t * G ^ u` of `C` with exponents `x i = (r, t, u)`, of
degree `r + 2 t + 3 u = m i.1`: the theta function of each rational translate of `F` is the product
of twisted translates of these sections, evaluated at linear forms. Here `θ` is the theta function
and `σ` the sigma function of `C`, and `G = translatedYThetaCube` is the entire function that equals
`C.translatedY * θ ^ 3` away from the poles of `C.translatedY`. Then the value of `F` at `finVec y`,
the adelic vector with finite part `α y` and real part zero, is integral at the `p`-adic place
`ιₚ : ℂ →+* ℂ_[p]`. -/
lemma IsResolutionProduct.norm_iota_apply_le_one {C : CMLattice P.d} {b : ℂ} {w : I → P.E s}
    {m : I → ℕ} {F : 𝒮 V} {x : I × n → ℕ × ℕ × ℕ} {δ : 𝓞 P.K} {N : ℕ}
    (hF : IsResolutionProduct V C b w m (fun i : I × n ↦ C.monomialSection (x i)) F) (hN_ne : N ≠ 0)
    (hN : δ * conj (δ : ℂ) = N) (hw : ∀ j : I, finiteImage w j ∈ Ô (P.E s))
    (hx : ∀ i : I × n, CMLattice.monomialDeg (x i) = m i.1) (hbδ_mem : b * conj (δ : ℂ) ∈ C.Λ)
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (y : n → 𝔸f (P.E s)) : ‖ιₚ (F (finVec y))‖ ≤ 1 := by
  -- The value of `F` at `y` is the theta value of a translate, and `y` acts on `F` as the finite
  -- image of some rational `γ` does.
  obtain ⟨γ, -, hγ : V.ϱ (finVec (finiteImage γ)) F = V.ϱ (finVec y) F⟩ :=
    exists_finiteImage_approx hF.mem_finitePart y
  have h_value : F (finVec y) = ∏ i : I × n,
      C.twistedTranslate (m i.1) (resolutionShift b w γ i) (C.monomialSection (x i)) 0 := by
    rw [← theta_rho, ← hγ, hF.theta_translate γ]
  rw [h_value, map_prod, norm_prod]
  refine prod_le_one₀ (by simp) fun i _ ↦ ?_
  -- The shift is a torsion point: `L * finiteImage γ` is integral for some `L ≠ 0`, so `N * L`
  -- times the shift is a period.
  let L := minimumCommonDenominator (finiteImage γ)
  obtain ⟨hL, hLγ⟩ := minimumCommonDenominator_spec (finiteImage γ)
  change L ≠ 0 at hL
  change ∀ k : n, (L : 𝔸f (P.E s)) * finiteImage γ k ∈ Ô (P.E s) at hLγ
  have h_integral : finiteImage id (L * γ i.2) ∈ Ô (P.E s) := by
    simpa [finiteImage, mul_left_comm] using hLγ i.2
  let t : ℂ := ∑ τ : InfinitePlace (P.E s), Φ τ (L * γ i.2) * conj (Φ τ (w i.1))
  have h_period : b * conj (δ : ℂ) * t ∈ C.Λ :=
    mul_sum_mul_conj_mem_lattice hbδ_mem h_integral (hw i.1)
  have h_torsion : (N * L : ℕ) * resolutionShift b w γ i ∈ C.Λ := by
    rw [show (N * L : ℕ) * resolutionShift b w γ i = δ * -(b * conj (δ : ℂ) * t) by
      simp [t, resolutionShift, ← hN, mul_assoc, mul_left_comm b, ← mul_sum]]
    exact C.mul_mem_of_quadInt ⟨δ, rfl⟩ (neg_mem h_period)
  rw [← hx]
  exact C.hasIntegralValues_monomialSection (x i) _ ⟨N * L, mul_ne_zero hN_ne hL, h_torsion⟩

variable {C : CMLattice P.d} {b : ℂ} {w : I → P.E s} {m : I → ℕ} {f : I × n → ℂ → ℂ}

omit [DecidableEq n] in
/-- Let `w` be a tight frame of length `M` with multiplicities `m`: each `α⁻¹ * w j` is integral,
where `α = P.α s` is the finite idele of the Weil data, and `∑ j, m j * Φ σ (w j) * conj (Φ τ (w
j)) = M δ_{σ τ}`, where `Φ` is the CM type. Let the area `C.area` of a period parallelogram of `C`
be `|b|² M √d / 2`, with `d = P.d`. The forms `m j • C.hermitianForm`, where
`C.hermitianForm l z = (π / C.area) * conj l * z`, pulled back (`pullForm`) along the linear forms
of the frame at scale `b / P.areaScale`, sum to the standard hermitian form. -/
lemma sum_pullForm_resolutionLinearForm_apply {M : ℕ} (hw : IsTightFrame w m M)
    (h_area : C.area = ‖b‖ ^ 2 * M * √P.d / 2) (u v : InfinitePlace (P.E s) × n → ℂ) :
    (∑ i : I × n, pullForm (resolutionLinearForm (b / P.areaScale) w i) (m i.1 • C.hermitianForm)) u
      v =
      star u ⬝ᵥ v := by
  obtain ⟨hb, hM, hd⟩ : b ≠ 0 ∧ M ≠ 0 ∧ P.d ≠ 0 := by
    simpa [h_area, and_assoc] using (area_pos C.periodPair).ne'
  -- The area of `C` fixes the scale: the pull-back of `C.hermitianForm` carries the factor `1 / M`.
  have h_scale : Real.pi / C.area * (b / P.areaScale * conj (b / P.areaScale)) = (M : ℂ)⁻¹ := by
    simpa [h_area, ← mul_conj', areaScale, ← ofReal_pow √_, field, Real.pi_nonneg] using ⟨hb, hd⟩
  have h_term (j : I) (k : n) :
      pullForm (resolutionLinearForm (b / P.areaScale) w (j, k)) (m j • C.hermitianForm) u v =
        ∑ σ, ∑ τ, conj (u (τ, k)) * v (σ, k) / M * (m j * (Φ τ (w j) * conj (Φ σ (w j)))) := by
    simp only [div_eq_mul_inv _ (M : ℂ), ← h_scale]
    simp [resolutionLinearForm, mul_assoc, mul_comm, mul_left_comm]
  -- Multiply the frame identity at `(τ, σ)` by `conj (u (τ, k)) * v (σ, k) / M` and sum.
  calc (∑ i : I × n,
      pullForm (resolutionLinearForm (b / P.areaScale) w i) (m i.1 • C.hermitianForm)) u v
    _ = ∑ k, ∑ σ, ∑ τ, conj (u (τ, k)) * v (σ, k) / M *
        ∑ j, m j * (Φ τ (w j) * conj (Φ σ (w j))) := by
      simp [sum_prod_type_right, h_term, mul_sum, sum_comm (s := (univ : Finset I))]
    _ = star u ⬝ᵥ v := by simp [hw.sum_mul_conj, hM, dotProduct, sum_prod_type_right]

omit [DecidableEq n] in
/-- Let each `f i` be a section of degree `m i.1` of `C`: twisted translation
`C.twistedTranslate (m i.1) l` by a period `l` multiplies it by `C.multiplier l ^ m i.1`. Suppose
that the linear forms `A i` take `u` to periods, and let `B` be the sum of the pull-backs
(`pullForm`) of the forms `m i.1 • C.hermitianForm` along the `A i`. Then the normalized translation
by `u` fixes the product of the `f i ∘ A i`. -/
lemma normalizedShift_prod_comp_of_mem_lattice
    (hf : ∀ (i : I × n), ∀ l ∈ C.Λ, C.twistedTranslate (m i.1) l (f i) =
      C.multiplier l ^ m i.1 • f i)
    (A : I × n → (InfinitePlace (P.E s) × n → ℂ) →L[ℂ] ℂ) {u : InfinitePlace (P.E s) × n → ℂ}
    (hu : ∀ i : I × n, A i u ∈ C.Λ) :
    ThetaTori.normalizedShift (∑ i : I × n, pullForm (A i) (m i.1 • C.hermitianForm))
      (conj (quadGen P.d) • 1) u (∏ i : I × n, f i ∘ A i) = ∏ i : I × n, f i ∘ A i := by
  let B : RealComplexForm (InfinitePlace (P.E s) × n → ℂ) :=
    ∑ i, pullForm (A i) (m i.1 • C.hermitianForm)
  let χ : ℂ := ThetaTori.canonicalMultiplier B (conj (quadGen P.d) • 1) u
  -- The multipliers of the factors multiply to the canonical multiplier of `B`.
  have hχ : ∏ i, C.multiplier (A i u) ^ m i.1 = χ := by
    simp [χ, B, hu, multiplier_eq_canonicalMultiplier, ThetaTori.canonicalMultiplier,
      riemannForm_pullForm, ← exp_nsmul, ← exp_sum, mul_sum, mul_left_comm]
  have h_shift : B.thetaShift u (∏ i, f i ∘ A i) = χ • ∏ i, f i ∘ A i := by
    ext z
    simp [B, thetaShift_prod, hf, hu, ← hχ, prod_mul_distrib]
  change χ⁻¹ • B.thetaShift u (∏ i, f i ∘ A i) = _
  rw [h_shift, inv_smul_smul₀ (show χ ≠ 0 from exp_ne_zero _)]

end FrameProduct

/-- Reconstruct the Weil vector of the product of the monomial sections
`C.monomialSection (x i)` composed with the frame forms `resolutionLinearForm (b / P.areaScale) w i`,
using the representatives `reps` and `periods` and the reference point `q`. -/
noncomputable def resolutionProductReconstruction (V : Space (P.E s) n ε)
    {I Y Γ : Type} [Fintype I] [Fintype Y] [Fintype Γ]
    (C : CMLattice P.d) (b : ℂ) (w : I → P.E s) (x : I × n → ℕ × ℕ × ℕ)
    (reps : Y → n → P.E s) (periods : Γ → n → P.E s) (N : ℕ)
    (q : InfinitePlace (P.E s) × n → ℂ) : 𝒮 V :=
  V.thetaFourierReconstruction reps periods N
    (∏ i : I × n, C.monomialSection (x i) ∘ resolutionLinearForm (b / P.areaScale) w i) q

/-- From the two representative systems, the Fourier reconstruction `F` is the resolution
product of the monomial sections `C.monomialSection (x i)` at scale `a / conj (δ : ℂ)`.
Its finite values satisfy `‖ιₚ (F (finVec y))‖ ≤ 1` at every p-adic place, and `entireTheta F`
satisfies the theta law for the lattice `δ̄ • idealLattice (P.E s) n`. -/
lemma resolutionProductReconstruction_spec (V : Space (P.E s) n ε) [hV : V.IsStd] {M N : ℕ}
    {I : Type} [Fintype I] {w : I → P.E s} {m : I → ℕ} (δ : 𝓞 P.K) (hN_ne : N ≠ 0)
    (hN : δ * conj (δ : ℂ) = N) (hw : IsTightFrame w m M) (x : I × n → ℕ × ℕ × ℕ)
    (hx : ∀ i : I × n, CMLattice.monomialDeg (x i) = m i.1)
    ⦃C : CMLattice P.d⦄ ⦃a : ℂ⦄ (ha : a ∈ C.Λ) (h_area : C.area = ‖a‖ ^ 2 / N * M * √P.d / 2)
    {Y Γ : Type} [Fintype Y] [Fintype Γ] {reps : Y → n → P.E s} {periods : Γ → n → P.E s}
    (h_reps : IsRepresentativeSystem reps ((algebraMap P.K (P.E s) δ)⁻¹ • idealLattice (P.E s) n)
      (idealLattice (P.E s) n))
    (h_periods : IsRepresentativeSystem periods (idealLattice (P.E s) n)
      (star (algebraMap P.K (P.E s) δ) • idealLattice (P.E s) n))
    {q : InfinitePlace (P.E s) × n → ℂ} (hq : entireTheta V.vacElem q ≠ 0) :
    let F := resolutionProductReconstruction V C (a / conj (δ : ℂ)) w x reps periods N q
    IsResolutionProduct V C (a / conj (δ : ℂ)) w m (fun i : I × n ↦ C.monomialSection (x i)) F ∧
    (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (y : n → 𝔸f (P.E s)), ‖ιₚ (F (finVec y))‖ ≤ 1) ∧
    IsThetaFunction (star (algebraMap P.K (P.E s) δ) • idealLattice (P.E s) n)
      (entireTheta F) := by
  -- The product `S` of the monomial sections, pulled back along the linear forms `A i`, is fixed
  -- by the signed translations along `δ̄ 𝔞₀ⁿ`, so by Fourier inversion it is `entireTheta F` for a
  -- vector `F`. Values of `F` are products of torsion values of monomials, which are integral.
  generalize hb : a / conj (δ : ℂ) = b
  have hδ : conj (δ : ℂ) ≠ 0 := right_ne_zero_of_mul (hN.trans_ne (Nat.cast_ne_zero.2 hN_ne))
  obtain rfl : a = b * conj (δ : ℂ) := (div_eq_iff hδ).1 hb
  obtain rfl : ε = 1 := hV.signs_eq_one
  let A (i : I × n) : (InfinitePlace (P.E s) × n → ℂ) →L[ℂ] ℂ :=
    resolutionLinearForm (b / P.areaScale) w i
  let B : RealComplexForm (InfinitePlace (P.E s) × n → ℂ) :=
    ∑ i, pullForm (A i) (m i.1 • C.hermitianForm)
  -- Isometry: the frame is tight of length `M`, and the area of `C` fixes the scale.
  have hB (u v : InfinitePlace (P.E s) × n → ℂ) : B u v = star u ⬝ᵥ v := by
    have h_norm : ‖(δ : ℂ)‖ ^ 2 = N := by exact_mod_cast (mul_conj' (δ : ℂ)).symm.trans hN
    refine sum_pullForm_resolutionLinearForm_apply hw ?_ u v
    rw [h_area, norm_mul, norm_conj, mul_pow, h_norm, mul_div_cancel_right₀ _ (mod_cast hN_ne)]
  let S : (InfinitePlace (P.E s) × n → ℂ) → ℂ := ∏ i, C.monomialSection (x i) ∘ A i
  have h_shift (i : I × n) (l : ℂ) (hl : l ∈ C.Λ) :
      C.twistedTranslate (m i.1) l (C.monomialSection (x i)) =
        C.multiplier l ^ m i.1 • C.monomialSection (x i) := by
    rw [← hx]
    exact thetaShift_of_mem (C.monomialSection_mem (x i)) hl
  have hS_diff : Differentiable ℂ S := by
    have hS : S = fun z ↦ ∏ i, C.monomialSection (x i) (A i z) := by
      ext z
      simp [S]
    rw [hS]
    fun_prop
  -- The forms `A i` take the real image of `δ̄ 𝔞₀ⁿ` to periods.
  have h_period (γ : n → P.E s) (hγ : γ ∈ idealLattice (P.E s) n) (i : I × n) :
      A i (realImage (star (algebraMap P.K (P.E s) δ) • γ)) ∈ C.Λ := by
    simpa [A, resolutionLinearForm_realImage, mul_assoc, ← mul_sum] using
      mul_sum_mul_conj_mem_lattice ha (hγ i.2) (hw.finiteImage_mem i.1)
  have hS_theta :
      IsThetaFunction (star (algebraMap P.K (P.E s) δ) • idealLattice (P.E s) n) S := by
    have h_form : fockForm (InfinitePlace (P.E s) × n) = B :=
      ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ (hB u v).symm
    refine ⟨hS_diff, ?_⟩
    rintro - ⟨γ, hγ, rfl⟩
    have h_traceOne (v : P.Φ s) : Φ v (WeilData.traceOne : P.E s) = quadGen P.d := by
      rw [P.traceOne_eq_betaKInE]
      exact P.phi_algebraMap s v _
    rw [← normalizedShift_realImage (b := conj (quadGen P.d) • 1) (by simp [h_traceOne]), h_form]
    exact normalizedShift_prod_comp_of_mem_lattice h_shift A (h_period γ hγ)
  have hN_E : algebraMap P.K (P.E s) δ * star (algebraMap P.K (P.E s) δ) = N :=
    (Φ 1).injective (by simpa using hN)
  have hδ_int := coe_mem_Ô (algebraMap (NumberField.RingOfIntegers P.K)
    (NumberField.RingOfIntegers (P.E s)) δ)
  let F := V.thetaFourierReconstruction reps periods N S q
  obtain ⟨hF, hΘ⟩ := V.thetaFourierReconstruction_spec h_reps h_periods hδ_int hN_ne hN_E hS_theta hq
  -- Translation by the finite image of `γ` shifts the factor `i` of `entireTheta F` by
  -- `-A i (realImage γ)`.
  have h_prod : IsResolutionProduct V C b w m (fun i ↦ C.monomialSection (x i)) F := by
    refine ⟨hF, fun i ↦ C.differentiable_monomialSection (x i), fun γ z ↦ ?_⟩
    rw [entireTheta_translate_finiteImage γ V hB, hΘ, thetaShift_prod]
    simp [A, resolutionLinearForm_realImage, resolutionShift]
  have h_int (p : ℕ) [Fact p.Prime] [PadicPlace p] (y : n → 𝔸f (P.E s)) :
      ‖ιₚ (F (finVec y))‖ ≤ 1 :=
    h_prod.norm_iota_apply_le_one hN_ne hN hw.finiteImage_mem hx ha y
  have h_Ftheta : IsThetaFunction (star (algebraMap P.K (P.E s) δ) • idealLattice (P.E s) n)
      (entireTheta F) := by
    rwa [hΘ]
  exact ⟨h_prod, h_int, h_Ftheta⟩

end CyclotomicTower.Parameters
namespace ThetaFunction
end ThetaFunction

end
