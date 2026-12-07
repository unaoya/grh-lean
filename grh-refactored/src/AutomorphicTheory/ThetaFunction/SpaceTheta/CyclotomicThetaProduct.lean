module

public import AutomorphicTheory.ThetaFunction.CM.FiniteLattices
public import AutomorphicTheory.Weil.ThetaFunctionals.CanonicalTheta
public import AutomorphicTheory.ThetaFunction.NumberTheory.Field.CyclotomicFrames
public import AutomorphicTheory.ThetaFunction.CMConstants.VacuumCMConstants
public import AutomorphicTheory.ThetaFunction.SpaceTheta.ResolutionProducts

/-!
# Cyclotomic theta products

A repeated frame of powers of `ζ` gives a theta product from Fourier representatives.
Its values and Taylor series are products of one-variable theta functions, and a nonzero
Fourier coefficient gives a finite expansion of a multiple of the vacuum.

## Relation to the literature

Source: undetermined.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section


noncomputable section

namespace ThetaFunction
end ThetaFunction
namespace CyclotomicTower.Parameters
open ThetaFunction

open Real NeZero Space CMLattice Finset Submodule MvPowerSeries Fintype Set Notation Pointwise

/-- With a theta value of one, some Fourier coefficient is nonzero. The signed average at each
supplied representative is the corresponding coefficient times the vacuum, with the number of
periods equal to `N` raised to the number of infinite-place and coordinate pairs. -/
lemma weilFourierCoefficient_vacuumExpansion {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
    [DecidableEq n] {ε : n → ℤˣ} {V : Space E n ε} [V.IsStd] {δ : E} {N : ℕ}
    (hδ : ↑δ ∈ Ô E) (hN_ne : N ≠ 0) (hN : δ * star δ = N) {F : 𝒮 V}
    (hF : IsThetaFunction (star δ • idealLattice E n) (entireTheta F)) (hθ : V.θ F = 1)
    {Y Γ : Type} [Finite Y] [Fintype Γ] {y : Y → n → E} {γ : Γ → n → E}
    (hy : IsRepresentativeSystem y (δ⁻¹ • idealLattice E n) (idealLattice E n))
    (hγ : IsRepresentativeSystem γ (idealLattice E n) (star δ • idealLattice E n)) :
    (∃ i : Y, V.weilFourierCoefficient γ F (y i) ≠ 0) ∧
    card Γ = N ^ card (NumberField.InfinitePlace E × n) ∧
    ∀ i : Y, V.weilFourierCoefficient γ F (y i) • V.vacElem =
      ∑ j : Γ, V.finHeisenbergOp (finiteImage (γ j))
        (V.ϱ (finVec (finiteImage (-y i))) F) := by
  classical
  let : Fintype Y := Fintype.ofFinite Y
  let c (i : Y) := V.weilFourierCoefficient γ F (y i)
  have h_card := (card_representatives_idealLattice hy hγ hδ hN_ne hN).2
  obtain ⟨h_average, h_inversion⟩ := V.weilFourierCoefficient_spec hy hγ hδ hN_ne hN hF
  -- `h_average`: each `c i • vacElem` is a sum of translates of `F`; `h_inversion`: `F` times a
  -- power of `N` is the combination of translates of the vacuum with the coefficients `c i`.
  -- As `θ F = 1`, some Fourier coefficient is nonzero.
  have h_c : ∃ i : Y, c i ≠ 0 := by
    by_contra! h_zero
    have h_zero' (i : Y) : V.weilFourierCoefficient γ F (y i) = 0 := h_zero i
    simpa [h_zero', hθ, hN_ne] using (congrArg V.θ h_inversion).symm
  exact ⟨h_c, h_card, h_average⟩

/-- Let `E` be a CM field with Weil data (the element `ȷ`, the idele `α` and the splitting character
that define the Weil representation), let `V` be standard and let `δ` be integral (in the finite
adelic integers `Ô E`) with `δ δ̄ = N ≠ 0`. Suppose that the theta functional `V.θ` takes the value
`1` at `F` and that `entireTheta F` is a theta function for `δ̄ 𝔞₀ⁿ`, that is, an entire function
fixed by the signed translations along `δ̄ 𝔞₀ⁿ`. Here `idealLattice E n = 𝔞₀ⁿ` is the lattice of
the rational vectors `γ` with `α⁻¹ γ` integral at all finite places. Then a nonzero multiple of the
vacuum is a sum of `N ^ (f n)` translates `finHeisenbergOp (a j) (ϱ(finVec b) F)`. Here `f` is the
number of infinite places, `n` the rank, `ϱ` the action of adelic vectors, and `finHeisenbergOp x`
is `ϱ(finVec x)` times the scalar `stdLattice.semichar x`. -/
lemma exists_smul_vac_eq_sum {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
    [DecidableEq n] {ε : n → ℤˣ} {V : Space E n ε} [V.IsStd] {δ : E} {N : ℕ}
    (hδ : ↑δ ∈ Ô E) (hN_ne : N ≠ 0) (hN : δ * star δ = N) {F : 𝒮 V}
    (hF : IsThetaFunction (star δ • idealLattice E n) (entireTheta F)) (hθ : V.θ F = 1) :
    ∃ c ≠ (0 : ℂ), ∃ (Γ : Type) (_ : Fintype Γ) (a : Γ → n → 𝔸f E) (b : n → 𝔸f E),
      card Γ = N ^ card (NumberField.InfinitePlace E × n) ∧
      c • V.vacElem = ∑ j : Γ, V.finHeisenbergOp (a j) (V.ϱ (finVec b) F) := by
  obtain ⟨Y, _, y, hy⟩ := exists_isRepresentativeSystem_inv_smul (n := n) hδ hN_ne hN
  obtain ⟨Γ, _, γ, hγ⟩ := exists_isRepresentativeSystem_star_smul (n := n) hδ hN_ne hN
  obtain ⟨⟨i, hi⟩, h_card, h_average⟩ := weilFourierCoefficient_vacuumExpansion hδ hN_ne hN hF hθ hy hγ
  exact ⟨_, hi, Γ, inferInstance, _, _, h_card, h_average i⟩

/-- The coordinate `-u† y ∈ K` of `y ∈ E` along the vector `u = ζᵏ / q₁` of the frame of powers of
`ζ`, that is minus the trace from `E` to `K` of `y * star ζᵏ`, divided by `q₁`. -/
noncomputable def zetaCoord (P : Parameters) (s : ℕ) (k : Fin (P.q₁ s)) (y : P.E s) : K P :=
  -Algebra.trace P.K (P.E s) (y * star (P.ζ s ^ k.val)) / P.q₁ s

/-- The coordinate along a vector of the frame commutes with multiplication by elements of `K`. -/
lemma zetaCoord_smul {P : Parameters} {s : ℕ} (k : Fin (P.q₁ s)) (a : K P) (y : P.E s) :
    P.zetaCoord s k (a • y) = a * P.zetaCoord s k y := by
  simp [zetaCoord, mul_div_assoc']

section ThetaProduct

variable {P : Parameters} {s : ℕ} {n : Type} [Fintype n] {ε : n → ℤˣ}

/-- The twisted translate of the theta function of the CM lattice `C` by `Ω` times the coordinate
of `y ∈ E` along the vector `ζᵏ / q₁` of the frame of powers of `ζ`. -/
def zetaCoordThetaTranslate (C : CMLattice P.d) (Ω : ℂˣ) (k : Fin (P.q₁ s)) (y : P.E s) : ℂ → ℂ :=
  C.twistedTranslate 1 (P.zetaCoord s k y * Ω) C.θ

/-- The linear form along the frame vector `ζᵏ / q₁` in the coordinate `j`, for the period `Ω` and
the scale `c`: the power series `Ω / q₁ / areaScale * c * ∑ w, conj (Φ w ζᵏ) * z (w, j)` in
variables `z` indexed by infinite places of `E` and coordinates. Here `areaScale = √(2π / √d)`,
`Φ w` is the complex embedding chosen at the place `w`, and `linearSeries a` is `∑ y, a y * z y`. -/
def zetaLinearSeries [DecidableEq n] (Ω : ℂˣ) (c : ℂ) (k : Fin (P.q₁ s)) (j : n) :
    MvPowerSeries (NumberField.InfinitePlace (P.E s) × n) ℂ :=
  linearSeries fun y : NumberField.InfinitePlace (P.E s) × n ↦ if y.2 = j then
    Ω.val / P.q₁ s / P.areaScale * c * starRingEnd ℂ (Φ y.1 (P.ζ s ^ k.val)) else 0

/-- The vector `F` is the product of copies of the theta function of `C` along the frame of the
`ζᵏ / q₁`, each taken `q₁` times, in every coordinate. The period `Ω` scales the coordinates along
the frame to complex numbers, and the level `e` gives the lattice `q₁ e 𝔞₀ⁿ` of periods, where
`𝔞₀ⁿ = idealLattice E n` consists of the rational vectors `γ` with `α⁻¹ γ` integral, `α` being the
idele of the Weil data and `q₁` the order of `ζ`. -/
structure IsThetaProduct [DecidableEq n] (V : Space (P.E s) n ε) (C : CMLattice P.d) (Ω : ℂˣ)
    (e : ℕ+) (F : 𝒮 V) : Prop where
  /-- The vector lies in the finite part, the span of the translates of the vacuum by the operators
  `finHeisenbergOp`. -/
  mem_finitePart : F ∈ V.finitePart
  /-- The theta value of the translate by a rational vector `γ` is a product of values at `0` of
  twisted translates of the theta function of `C`. Here `finiteImage γ` is the finite adelic vector
  `α⁻¹ γ`, with `α` the idele of the Weil data. -/
  theta_translate (γ : n → P.E s) : V.θ (V.ϱ (finVec (finiteImage γ)) F) =
    ∏ k : Fin (P.q₁ s), ∏ j : n, zetaCoordThetaTranslate C Ω k (γ j) 0 ^ P.q₁ s
  /-- The series of jets `jetSeries c` of that translate (for a standard space, the Taylor series at
  `0` of its theta function at the scale `c`) is a product of Taylor series `taylorAtZero` at `0` of
  functions of one variable, each composed with a linear form. -/
  jetSeries_translate (γ : n → P.E s) (c : ℂ) :
    V.jetSeries c (V.ϱ (finVec (finiteImage γ)) F) = ∏ k : Fin (P.q₁ s), ∏ j : n,
      (taylorAtZero (zetaCoordThetaTranslate C Ω k (γ j))).subst (zetaLinearSeries Ω c k j) ^ P.q₁ s
  /-- The values at finite points are integral at every prime `p`, for every `p`-adic place of `ℂ`
  (a ring homomorphism `ιₚ` from `ℂ` to `ℂ_[p]`). -/
  norm_le_one (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : n → 𝔸f (P.E s)) : ‖ιₚ (F (finVec x))‖ ≤ 1
  /-- The theta function of the vector is a theta function for `q₁ e 𝔞₀ⁿ`. -/
  isThetaFunction :
    IsThetaFunction (star (P.q₁ s * e : P.E s) • idealLattice (P.E s) n) (entireTheta F)

/-- The theta functional takes the value `1` at a theta product. -/
lemma IsThetaProduct.theta_eq_one [DecidableEq n] {V : Space (P.E s) n ε} {C : CMLattice P.d}
    {Ω : ℂˣ} {e : ℕ+} {F : 𝒮 V} (hF : IsThetaProduct V C Ω e F) : V.θ F = 1 := by
  simpa [zetaCoordThetaTranslate, zetaCoord] using hF.theta_translate 0

/-- The resolution product along the repeated powers of `ζ`, with integral values and the
specified period lattice, is a theta product at level `e`. -/
lemma IsThetaProduct.of_isResolutionProduct [DecidableEq n] {V : Space (P.E s) n ε} [V.IsStd]
    {C : CMLattice P.d} {Ω : ℂˣ} {e : ℕ+} {F : 𝒮 V}
    (hF : IsResolutionProduct V C (Ω.val / P.q₁ s)
      (fun i : (Σ _ : Fin (P.q₁ s), Fin (P.q₁ s)) ↦ P.ζ s ^ i.1.val)
      1 (fun _ ↦ (C.θ : ℂ → ℂ)) F)
    (h_int : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : n → 𝔸f (P.E s)),
      ‖ιₚ (F (finVec x))‖ ≤ 1)
    (h_periods : IsThetaFunction (star (P.q₁ s * e : P.E s) • idealLattice (P.E s) n)
      (entireTheta F)) :
    IsThetaProduct V C Ω e F := by
  have h_coord (k : Fin (P.q₁ s)) (y : P.E s) :
      Ω.val / P.q₁ s * -∑ τ, Φ τ y * starRingEnd ℂ (Φ τ (P.ζ s ^ k.val)) =
        P.zetaCoord s k y * Ω := by
    simp [zetaCoord, coe_trace_eq_sum, starRingEnd_apply, ← map_star_complex, field]
  refine ⟨hF.mem_finitePart, fun γ ↦ ?_, fun γ c ↦ ?_, h_int, h_periods⟩
  · rw [hF.theta_translate]
    simp [← h_coord, resolutionShift, Fintype.prod_prod_type, Fintype.prod_sigma,
      Finset.prod_pow, zetaCoordThetaTranslate]
  · rw [hF.jetSeries_translate]
    simp +unfoldPartialApp [← h_coord, resolutionShift, resolutionFormCoeff, Fintype.prod_prod_type,
      Fintype.prod_sigma, Finset.prod_pow, zetaCoordThetaTranslate, zetaLinearSeries]

/-- The repeated powers of `ζ` reconstruct the theta product from the given Fourier
representatives and any point where the vacuum theta function is nonzero. -/
lemma isThetaProduct_of_fourierRepresentatives [DecidableEq n]
    (V : Space (P.E s) n ε) [V.IsStd] {C : CMLattice P.d}
    {Ω : ℂˣ} {e : ℕ+} (he : Ω.val * e ∈ C.Λ) (h_area : C.area = ‖Ω.val‖ ^ 2 * √P.d / 2)
    {Y Γ : Type} [Fintype Y] [Fintype Γ] {points : Y → n → P.E s} {periods : Γ → n → P.E s}
    (hy : IsRepresentativeSystem points (((P.q₁ s * (e : ℕ) : P.E s))⁻¹ • idealLattice (P.E s) n)
      (idealLattice (P.E s) n))
    (hγ : IsRepresentativeSystem periods (idealLattice (P.E s) n)
      (star (P.q₁ s * (e : ℕ) : P.E s) • idealLattice (P.E s) n))
    {q : NumberField.InfinitePlace (P.E s) × n → ℂ} (hq : entireTheta V.vacElem q ≠ 0) :
    let δ : NumberField.RingOfIntegers P.K := P.q₁ s * e
    let w (i : Σ _ : Fin (P.q₁ s), Fin (P.q₁ s)) := P.ζ s ^ i.1.val
    IsThetaProduct V C Ω e
      (resolutionProductReconstruction V C (Ω.val * e / starRingEnd ℂ δ)
        w (fun _ ↦ (1, 0, 0)) points periods ((P.q₁ s * e) ^ 2) q) := by
  intro δ w
  let F := resolutionProductReconstruction V C (Ω.val * e / starRingEnd ℂ δ)
    w (fun _ ↦ (1, 0, 0)) points periods ((P.q₁ s * (e : ℕ)) ^ 2) q
  change IsThetaProduct V C Ω e F
  obtain ⟨hF, h_int, h_periods⟩ := resolutionProductReconstruction_spec V
    (N := (P.q₁ s * (e : ℕ)) ^ 2) (M := P.q₁ s * P.q₁ s) (w := w) δ
    (ne ((P.q₁ s * e) ^ 2)) (by simp [δ, sq]) (P.isTightFrame_zeta_pow s (P.q₁ s)).repeat_vectors
    (fun _ ↦ (1, 0, 0)) (by simp) he (by simp [h_area, field, ne])
    (reps := points) (periods := periods) (by simpa [δ] using hy) (by simpa [δ] using hγ) hq
  have h_scale : Ω.val * e / starRingEnd ℂ δ = Ω.val / P.q₁ s := by simp [δ, field]
  change IsResolutionProduct V C (Ω.val * e / starRingEnd ℂ δ) w 1
    (fun _ ↦ C.monomialSection (1, 0, 0)) F at hF
  refine IsThetaProduct.of_isResolutionProduct (F := F) (Ω := Ω) (e := e) ?_ h_int ?_
  · rw [← h_scale]
    change IsResolutionProduct V C (Ω.val * e / starRingEnd ℂ δ) w 1 (fun _ ↦ C.θ) F
    simpa only [monomialSection, pow_zero, pow_one, mul_one] using hF
  · have hδ_E : algebraMap P.K (P.E s) δ = (P.q₁ s * (e : ℕ) : P.E s) := by simp [δ]
    rw [← hδ_E]
    exact h_periods

/-- Let `V` be standard and let `C` be a CM lattice of area `|Ω|² √d / 2` that contains a multiple
`Ω e`. Then `V` has a theta product for `C`, `Ω` and `e`. -/
lemma exists_isThetaProduct [DecidableEq n] (V : Space (P.E s) n ε) [V.IsStd] {C : CMLattice P.d}
    {Ω : ℂˣ} {e : ℕ+} (he : Ω.val * e ∈ C.Λ) (h_area : C.area = ‖Ω.val‖ ^ 2 * √P.d / 2) :
    ∃ F : 𝒮 V, IsThetaProduct V C Ω e F := by
  let δ : P.E s := P.q₁ s * (e : ℕ)
  have hδ : (δ : 𝔸f (P.E s)) ∈ Ô (P.E s) := by simp [δ, mul_mem]
  have hN_ne := ne ((P.q₁ s * e) ^ 2)
  have hN : δ * star δ = ((P.q₁ s * e) ^ 2 : ℕ) := by simp [δ, sq]
  obtain ⟨Y, _, points, hy⟩ := exists_isRepresentativeSystem_inv_smul (n := n) hδ hN_ne hN
  obtain ⟨Γ, _, periods, hγ⟩ := exists_isRepresentativeSystem_star_smul (n := n) hδ hN_ne hN
  obtain ⟨q, hq⟩ := Function.ne_iff.1 V.entireTheta_vacElem_ne_zero
  exact ⟨_, isThetaProduct_of_fourierRepresentatives V he h_area hy hγ hq⟩

/-- A standard space has a theta product of level one for the lattice `cmPeriod 𝓞_K` of
`cmCurve`. -/
lemma exists_isThetaProduct_cmCurve [DecidableEq n] (V : Space (P.E s) n ε) [V.IsStd] :
    ∃ F : 𝒮 V, IsThetaProduct V P.cmCurve P.cmPeriod 1 F :=
  exists_isThetaProduct V (by simpa using cmPeriod_mem_cmCurve_lattice)
    (by simp [QuadField.area_eq_of_eq_scaledIdeal latticeModule_cmCurve])

/-- A theta product of level one for `C` and `Ω` is a vector `F` of the finite part whose theta
values and jets at rational translates are those of products of the theta function of `C` along the
vectors `ζᵏ / q₁`, with `q₁` the order of `ζ`, and whose theta function is a theta function for
`q₁ 𝔞₀ⁿ`. In a standard space of rank `n`, a nonzero multiple of the vacuum is then a sum of
`(q₁ ^ 2) ^ (f n)` vectors `finHeisenbergOp (a j) (ϱ(finVec b) F)`, with `f` the number of infinite
places: each is `F` translated by the common finite vector `b`, then by `a j`, and multiplied by the
scalar `stdLattice.semichar (a j)`. -/
lemma IsThetaProduct.exists_smul_vacElem_eq_sum [DecidableEq n] {V : Space (P.E s) n ε} [V.IsStd]
    {C : CMLattice P.d} {Ω : ℂˣ} {F : 𝒮 V} (hF : IsThetaProduct V C Ω 1 F) :
    ∃ c ≠ (0 : ℂ), ∃ (Γ : Type) (_ : Fintype Γ) (a : Γ → n → 𝔸f (P.E s)) (b : n → 𝔸f (P.E s)),
      card Γ = (P.q₁ s ^ 2) ^ card (NumberField.InfinitePlace (P.E s) × n) ∧
      c • V.vacElem = ∑ j : Γ, V.finHeisenbergOp (a j) (V.ϱ (finVec b) F) :=
  exists_smul_vac_eq_sum (δ := (P.q₁ s * (1 : ℕ+) : P.E s)) (by simp [mul_mem])
    (ne (P.q₁ s ^ 2)) (by simp [sq]) hF.isThetaFunction hF.theta_eq_one

/-- A level-one CM theta product together with its expansion of a nonzero multiple of the vacuum. -/
lemma exists_isThetaProduct_cmCurve_and_vacuumExpansion [DecidableEq n]
    (V : Space (P.E s) n ε) [V.IsStd] :
    ∃ F : 𝒮 V, IsThetaProduct V P.cmCurve P.cmPeriod 1 F ∧
      ∃ c ≠ (0 : ℂ), ∃ (Γ : Type) (_ : Fintype Γ) (a : Γ → n → 𝔸f (P.E s)) (b : n → 𝔸f (P.E s)),
        card Γ = (P.q₁ s ^ 2) ^ card (NumberField.InfinitePlace (P.E s) × n) ∧
        c • V.vacElem = ∑ j : Γ, V.finHeisenbergOp (a j) (V.ϱ (finVec b) F) := by
  obtain ⟨F, hF⟩ := exists_isThetaProduct_cmCurve V
  exact ⟨F, hF, hF.exists_smul_vacElem_eq_sum⟩

end ThetaProduct

end CyclotomicTower.Parameters
namespace ThetaFunction
end ThetaFunction

end
