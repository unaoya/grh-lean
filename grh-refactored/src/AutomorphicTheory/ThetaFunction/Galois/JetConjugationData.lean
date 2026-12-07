module

public import AutomorphicTheory.ThetaFunction.Galois.ConjugateTranslates
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.SplitTameCharacters
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs
public import AutomorphicTheory.ThetaFunction.Weil.DualPair.GaloisLaw
public import AutomorphicTheory.ThetaFunction.CMConstants.ConstantBound
public import AutomorphicTheory.ThetaFunction.SpaceTheta.VacuumData
public import AutomorphicTheory.ThetaFunction.NumberTheory.Field.CyclotomicFrames
public import Representations.UnitaryGroups.Adelic.Reduction.FirstMinimumBounds
public import Representations.UnitaryGroups.Adelic.Reduction.LatticeTransference

/-!
# Galois conjugation of jets as a semilinear map

`UnitaryGroups.Space.IsJetConjugate σ π t t' f f'` says that `σ` applied to the Taylor series of `f` at scale
`t` is that of `f'` at scale `t'`, with places renamed by `π⁻¹`. `UnitaryGroups.Space.finitePart` is spanned
by the finite Heisenberg translates of the vacuum `vacElem`. `V.ϱ` and `V.ω` are the Heisenberg and
Weil representations, and `finVec x` is the adelic vector with finite part `α x` and zero
archimedean part, for the idele `α` of the Weil data.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section


section ConjugatesOfJets

open Real Fintype MvPowerSeries UnitaryGroups.Space Weil.stdLattice LinearMap Function Subtype NeZero
  Weil.WeilData

/-- `L` conjugates jets by `σ`, an automorphism of `ℂ` over `K`, at a scale `t` with `|t|² = 1/Ω`:
it is a `σ`-semilinear map on `𝒮 V` that on the finite part scales finite translations by the
finite adele `b`, `σ` acts on the character `selfDualAddChar` as multiplication by `b b̄` does, and
for `f` in the finite part the jets of `L f` at the scale `t` are the conjugates of the jets of `f`.
Here `V` is a space over `E P s = K(ζ)`, with `ζ` a root of unity of order `P.q₁ s`; `𝒮 V` is the
Banach space of functions on adelic vectors on which the Heisenberg and Weil representations act;
and `placePerm s σ` is the permutation of the infinite places of `E P s` induced by `σ`.
The law for the Weil operators is `UnitaryGroups.Space.ScalesTranslations.map_omega`. -/
structure CyclotomicTower.Parameters.IsJetConjugation {P : Parameters} {s : ℕ} {n : Type} [Fintype n]
    [DecidableEq n] {ε : n → ℤˣ} (V : Space (E P s) n ε) (σ : Gal(ℂ/K P))
    (t : ℂ) (b : 𝔸f (E P s)) (L : 𝒮 V →ₛₗ[(σ : ℂ →+* ℂ)] 𝒮 V) : Prop where
  /-- The scale `t` has `|t|² = 1/Ω`. -/
  norm_scale_sq : ‖t‖ ^ 2 = (P.bigOmega s)⁻¹
  /-- `L` keeps `V.finitePart` and turns the translation by a finite `x` into that by `b x` there,
  and `σ (selfDualAddChar z) = selfDualAddChar (b b̄ z)`. -/
  scalesTranslations : V.ScalesTranslations σ b L
  /-- For `f ∈ V.finitePart`, the jets of `L f` at scale `t` are the conjugates by `σ` of the
  jets of `f` at scale `P.jetScale s`. -/
  isJetConjugate : ∀ f ∈ V.finitePart, IsJetConjugate σ (placePerm s σ) (P.jetScale s) t f (L f)

/-- The Galois law of the additive character `selfDualAddChar` of the finite adeles, from the
standard space `V = stdSpace E Unit` of rank one. The translate of `F` by a finite adele `x` is
`V.ϱ (finVec x) F`.

Let `F` and `F'` lie in `V.finitePart`, with `F ≠ 0` and `t ≠ 0`. Suppose that for all `x` the ring
homomorphism `σ` takes the jets at scale `t` of the translate of `F` by `x` to the jets at scale
`t'` of the translate of `F'` by `b • x`, up to the permutation `e` of the infinite places. Then `σ`
takes `selfDualAddChar z` to `selfDualAddChar (b * star b * z)`. -/
lemma UnitaryGroups.Space.map_selfDualAddChar_of_isJetConjugate {E : Type} [Field E] [CMType E] [WeilData E]
    {σ : ℂ →+* ℂ} {e : Equiv.Perm (NumberField.InfinitePlace E)} {t t' : ℂ} {b : 𝔸f E}
    {F F' : 𝒮 (stdSpace E Unit)} (hF : F ∈ (stdSpace E Unit).finitePart)
    (hF' : F' ∈ (stdSpace E Unit).finitePart) (hF_ne : F ≠ 0) (ht : t ≠ 0)
    (h_conj : ∀ x : Unit → 𝔸f E, IsJetConjugate σ e t t'
      ((stdSpace E Unit).ϱ (finVec x) F) ((stdSpace E Unit).ϱ (finVec (b • x)) F'))
    (z : 𝔸f E) : σ (selfDualAddChar E z) = selfDualAddChar E (b * star b * z) := by
  -- Take `N ≠ 0` such that translation by `N` fixes `F` and translation by `N • b` fixes `F'`,
  -- write `z = N * x`, and compare the jets at `2x` and at `2x + N` by the Heisenberg relation.
  let V : Space E Unit 1 := stdSpace E Unit
  have h_lc : IsLocallyConstant fun x : Unit → 𝔸f E ↦ (V.ϱ (finVec x) F, V.ϱ (finVec x) F') :=
    (isLocallyConstant_rho_finVec hF).prodMk (isLocallyConstant_rho_finVec hF')
  have h_compact : IsCompact ({1, b • 1} : Set (Unit → 𝔸f E)) :=
    (Set.toFinite _).isCompact
  let N := minimumCompactMultiplier E h_compact (h_lc.eventually_eq 0)
  obtain ⟨hN, h_fix⟩ := minimumCompactMultiplier_spec E h_compact (h_lc.eventually_eq 0)
  change N ≠ 0 at hN
  change ∀ z ∈ ({1, b • 1} : Set (Unit → 𝔸f E)), (N : 𝔸f E) • z ∈ _ at h_fix
  have h_fixF : V.ϱ (finVec ((N : 𝔸f E) • 1)) F = F := by
    simpa using congrArg Prod.fst (h_fix 1 (.inl rfl))
  have h_fixF' : V.ϱ (finVec ((N : 𝔸f E) • b • 1)) F' = F' := by
    simpa using congrArg Prod.snd (h_fix (b • 1) (.inr rfl))
  obtain ⟨x, rfl⟩ : (N : 𝔸f E) ∣ z := (isUnit_natCast_finAdele hN).dvd
  have h_jet : IsJetConjugate σ e t t' (V.ϱ (finVec (x • 2)) (V.ϱ (finVec ((N : 𝔸f E) • 1)) F))
      (V.ϱ (finVec (b • x • 2)) (V.ϱ (finVec ((N : 𝔸f E) • b • 1)) F')) := by
    simpa only [h_fixF, h_fixF'] using h_conj (x • 2)
  -- The jets of a translate of `F` do not vanish, so they cancel in the comparison.
  have h_jet_ne : V.jetSeries t (V.ϱ (finVec (x • 2 + (N : 𝔸f E) • 1)) F) ≠ 0 :=
    fun h_zero ↦ hF_ne <| by
      rw [← norm_eq_zero, ← V.heisenbergRep.norm_map,
        eq_zero_of_jetSeries_eq_zero (rho_finVec_mem_finitePart _ hF) ht h_zero, norm_zero]
  have h_cmp : σ (selfDualAddChar E (half * (x * ((N : 𝔸f E) * 2)))) =
      selfDualAddChar E (half * (b * (x * (star b * ((N : 𝔸f E) * 2))))) := by
    -- By the Heisenberg relation both sides are scalars times jets at `x • 2 + N`, which cancel.
    have h_sum := h_conj (x • 2 + (N : 𝔸f E) • 1)
    rw [rho_finVec_rho_finVec, rho_finVec_rho_finVec, smul_comm _ b, ← smul_add] at h_jet
    simpa [V, IsJetConjugate, smul_eq_C_mul, -smul_add, ← h_sum, h_jet_ne] using h_jet
  have h_left : half * (x * ((N : 𝔸f E) * 2)) = (N : 𝔸f E) * x := by
    linear_combination (N : 𝔸f E) * x * two_mul_half (E := E)
  have h_right : half * (b * (x * (star b * ((N : 𝔸f E) * 2)))) =
      b * star b * ((N : 𝔸f E) * x) := by
    linear_combination b * star b * ((N : 𝔸f E) * x) * two_mul_half (E := E)
  rwa [h_left, h_right] at h_cmp

/-- For an automorphism `σ` of `ℂ` over `K` and a finite unitary matrix `g`, the number
`multiplierRatio σ g = σ (Δ g) / Δ g` has modulus `1`. Here `Δ = Weil.finMultiplier` is the finite
part of the multiplier of the Weil representation. -/
lemma CyclotomicTower.Parameters.norm_multiplierRatio {P : Parameters} {s : ℕ} {n : Type} [Fintype n]
    [DecidableEq n] (σ : Gal(ℂ/K P)) (g : Gf (E P s) n) : ‖multiplierRatio σ g‖ = 1 := by
  -- Its square is a quotient of two numbers of modulus `1`.
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, ← norm_pow, multiplierRatio_sq]
  simp [upsilonU1_hasWeight.norm_map_eq_one, funext_iff, Circle.norm_coe]

namespace ThetaFunction
end ThetaFunction
namespace CyclotomicTower.Parameters
open ThetaFunction
namespace IsJetConjugation

/-- On a standard space `V` (all signs `+1`, the point the identity matrix), a map `L` that
conjugates jets is injective on `V.finitePart`, the span of the finite translates of the vacuum. -/
lemma eq_zero_of_map_eq_zero {P : Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    {ε : n → ℤˣ} {V : Space (E P s) n ε} {σ : Gal(ℂ/K P)} {t : ℂ} {b : 𝔸f (E P s)}
    {L : 𝒮 V →ₛₗ[(σ : ℂ →+* ℂ)] 𝒮 V} (hL : IsJetConjugation V σ t b L) [hV : V.IsStd] {f : 𝒮 V}
    (hf : f ∈ V.finitePart) (h_zero : L f = 0) : f = 0 := by
  -- The conjugates of the jets of `f` vanish, and the jets determine `f`.
  obtain rfl : ε = 1 := hV.signs_eq_one
  have h_series : V.jetSeries (P.jetScale s) f = 0 := MvPowerSeries.ext fun m ↦ by
    simpa [h_zero] using congrArg (coeff m) (hL.isJetConjugate f hf)
  exact eq_zero_of_jetSeries_eq_zero hf jetScale_ne_zero h_series

/-- Let `V` be a hermitian space over `E P s`, a cyclotomic extension of `K P = ℚ(√-d)`, and let
`𝒮 V` be the Banach space of functions on adelic vectors on which the Heisenberg group acts. Let the
`σ`-semilinear map `L` on `𝒮 V` conjugate jets by the automorphism `σ` of `ℂ` over `K P` at the
scale `t`, scaling finite translations by the finite adele `b`. Let `f` lie in `V.finitePart`, the
span of the finite Heisenberg translates of the vacuum. Then `σ` takes the value of the theta
function of `f` at `finVec x` to that of `L f` at `finVec (b • x)`. Here `finVec x` is the adelic
vector with archimedean part zero and finite part `α x`, for the idele `α` of the Weil data. -/
lemma map_apply_finVec {P : Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    {ε : n → ℤˣ} {V : Space (E P s) n ε} {σ : Gal(ℂ/K P)} {t : ℂ} {b : 𝔸f (E P s)}
    {L : 𝒮 V →ₛₗ[(σ : ℂ →+* ℂ)] 𝒮 V} (hL : IsJetConjugation V σ t b L) {f : 𝒮 V}
    (hf : f ∈ V.finitePart) (x : n → 𝔸f (E P s)) :
    σ (f (finVec x)) = L f (finVec (b • x)) := by
  -- These values are the constant terms of the jets of `ϱ(x) f` and of `L (ϱ(x) f) = ϱ(b x) (L f)`.
  have h_jet : IsJetConjugate σ (placePerm s σ) (P.jetScale s) t (V.ϱ (finVec x) f)
      (V.ϱ (finVec (b • x)) (L f)) := by
    rw [← hL.scalesTranslations.map_rho hf]
    exact hL.isJetConjugate _ (rho_finVec_mem_finitePart x hf)
  simpa [constantCoeff_jetSeries, rho_finVec_mem_finitePart, hf,
    hL.scalesTranslations.map_mem hf] using congrArg constantCoeff h_jet

/-- Let `V` be a standard hermitian space over `E P s`, a cyclotomic extension of `K P = ℚ(√-d)`.
Let the `σ`-semilinear map `L` conjugate jets on the space `𝒮 V` of the Weil representation `V.ω`,
and let `R` be a set of finite places (`FinPlace`) of `E P s` disjoint from its complex conjugate.
There are a number `c ≠ 0` and a finite adele `u` with `u ū = 1` such that
`L vacElem = c ω(u) vacElem` and `L (Ψ ⊗ vacElem) = c ω(u) ((σ ∘ Ψ) ⊗ vacElem)` for all `Ψ`
Schwartz–Bruhat above `R`. Here `ω(u)` is `V.ω` at the point with archimedean part `1` and finite
part the scalar matrix `scalarFin n u`, `vacElem` is the vacuum, and `Ψ ⊗` is `V.schrodingerOp R Ψ`,
the combination of finite translations attached to `Ψ`. -/
theorem exists_map_schrodingerOp {P : Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    {ε : n → ℤˣ} {V : Space (E P s) n ε} {σ : Gal(ℂ/K P)} {t : ℂ} {b : 𝔸f (E P s)}
    {L : 𝒮 V →ₛₗ[(σ : ℂ →+* ℂ)] 𝒮 V} (hL : IsJetConjugation V σ t b L) [V.IsStd]
    {R : Set (FinPlace (E P s))} (hR : R.IsConjDisjoint) :
    ∃ c ≠ (0 : ℂ), ∃ u : unitary (𝔸f (E P s)),
      L V.vacElem = c • V.ω (1, scalarFin n u) V.vacElem ∧
      ∀ Ψ : (n → 𝔸f (E P s)) → ℂ, IsSchwartzBruhat R Ψ →
        L (V.schrodingerOp R Ψ V.vacElem) = c • V.ω (1, scalarFin n u)
          (V.schrodingerOp R (σ ∘ Ψ) V.vacElem) := by
  obtain ⟨u, a, rfl, ha⟩ := hL.scalesTranslations.exists_eq_unitary_mul_unit hR
  let c := UnitaryGroups.Space.ScalesTranslations.schrodingerVacuumCoeff L u
  obtain ⟨h_vac, h_schrodinger⟩ := hL.scalesTranslations.map_schrodingerOp_of_factors hR ha
  change L V.vacElem = c • V.ω (1, scalarFin n u) V.vacElem at h_vac
  refine ⟨c, fun hc ↦ ?_, u, h_vac, h_schrodinger⟩
  -- `L` is injective on the finite part, and the vacuum is a unit vector.
  have h_zero : V.vacElem = 0 :=
    hL.eq_zero_of_map_eq_zero vacElem_mem_finitePart (by rw [h_vac, hc, zero_smul])
  simpa [h_zero] using V.dataInner_vacElem_vacElem

end IsJetConjugation
end CyclotomicTower.Parameters
namespace ThetaFunction
end ThetaFunction

/-!
### Bounds for the values of the vacuum and of its conjugates

These bounds are uniform in the lattice. They enter Cauchy's estimate for the jets below.
-/

/-- At `W.vecAtPoint γ`, the coordinates of a rational vector `γ` at the point of a definite space,
the vacuum function `vacuumFn` (a Gaussian times a phase supported on a lattice) is bounded by
`exp (-π ‖γ‖² / √d)`. Here `‖γ‖ = ‖W.archCoords γ‖` is the length of the archimedean
coordinates. -/
lemma CyclotomicTower.Parameters.norm_vacuumFn_vecAtPoint_le {P : Parameters} {s : ℕ} {n : Type} [Fintype n]
    [DecidableEq n] (W : Space (E P s) n 1) (γ : n → P.E s) :
    ‖vacuumFn (W.vecAtPoint γ)‖ ≤ exp (-(π / √P.d * ‖W.archCoords γ‖ ^ 2)) := by
  have h_exponent : ∑ i : n, ∑ w : P.Φ s, π * (Φ w j).im * ‖(W.vecAtPoint γ i).1 w‖ ^ 2 =
      π / √P.d * ‖W.archCoords γ‖ ^ 2 := by
    have h_im (w : P.Φ s) : (Φ w j).im = 1 / √P.d := by simp [j, sqrt_div_self]
    rw [EuclideanSpace.norm_sq_eq, sum_prod_type_right, Finset.mul_sum]
    simp [h_im, Finset.mul_sum, archCoords, div_eq_mul_inv π]
  rw [vacuumFn, h_exponent, norm_mul, Complex.norm_real, norm_of_nonneg (exp_nonneg _)]
  exact mul_le_of_le_one_right (exp_nonneg _) (by split_ifs <;> simp [Circle.norm_coe])

/-- Let `W` be a definite hermitian space over `E` (all signs `+1`), given by a matrix `J` over `E`
and a point `x ∈ GL_n(𝔸)` with `xᴴ J x = 1`. For `γ ∈ E^n`, `W.vecAtPoint γ = x⁻¹ γ`, and
`W.archCoords γ` is the vector of its components at all infinite places, in a Euclidean space.
Suppose that the finite parts of the coordinates of `x⁻¹ γ`, divided by the idele `α`, lie in the
ring `Ô` of finite adeles integral at every finite place. Then the squared length of
`W.archCoords γ` is an integer. Here `α = P.α s` is the inverse of a generator of the different of
`E / K` at the places dividing `(1 + √-d) / 2`, and `1` at the other finite places. -/
lemma CyclotomicTower.Parameters.archSquaredLength_spec {P : Parameters} {s : ℕ} {n : Type}
    [Fintype n] [DecidableEq n] (W : Space (E P s) n 1) {γ : n → P.E s}
    (hγ : ∀ i : n, finCoord (W.vecAtPoint γ) i ∈ Ô (P.E s)) :
    ∃ m : ℤ, (m : ℝ) = ‖W.archCoords γ‖ ^ 2 := by
  -- The squared length is the trace to `K` of the value `h` of the hermitian form. This value lies
  -- in the ideal of `α ᾱ`, which is the inverse different of `E / K` (`relDifferentGen` generates
  -- the different). So the trace is an integer of `K`, and it is real.
  let h : P.E s := star γ ⬝ᵥ W.J.mulVec γ
  have h_fin : (toAdele h).2 = ∑ i : n, star (W.vecAtPoint γ i).2 * (W.vecAtPoint γ i).2 := by
    rw [← W.stdForm_vecAtPoint]
    simp [dotProduct, stdForm, Matrix.mulVec_diagonal, Prod.snd_sum]
  have h_gen : (P.α s).val * star (P.α s).val * (P.relDifferentGen s).val ∈ Ô (P.E s) :=
    mem_Ô.2 fun w ↦ (v_alpha_mul_star_mul_relDifferentGen w).le
  have h_factor (x : 𝔸f (P.E s)) : star x * x * (P.relDifferentGen s).val =
      (P.α s).val * star (P.α s).val * (P.relDifferentGen s).val *
        (star ((P.α s)⁻¹.val * x) * ((P.α s)⁻¹.val * x)) := by
    have h_star : star (P.α s).val * star (P.α s)⁻¹.val = 1 := by simp [← star_mul']
    grind [star_mul', Units.mul_inv]
  have h_int : IsIntegral ℤ (h * (P.relDifferentGen s).val) := by
    rw [← algebraMap_mem_Ô, map_mul, ← toAdele_apply_snd h, h_fin, Finset.sum_mul]
    refine sum_mem fun i _ ↦ ?_
    rw [h_factor]
    exact mul_mem h_gen (mul_mem (star_mem_Ô (hγ i)) (hγ i))
  let c := integralRelativeTrace h_int
  have hc : (c : P.K) = Algebra.trace P.K (P.E s) h := rfl
  have h_trace : ((c : P.K) : ℂ) = (‖W.archCoords γ‖ ^ 2 : ℝ) := by
    have h_place (w : P.Φ s) : Φ w h = ∑ i : n, (‖(W.vecAtPoint γ i).1 w‖ ^ 2 : ℝ) := by
      rw [← toAdele_apply_fst, ← W.stdForm_vecAtPoint]
      simp [dotProduct, stdForm, Matrix.mulVec_diagonal, Prod.fst_sum, Complex.conj_mul']
    rw [hc, coe_trace_eq_sum, EuclideanSpace.norm_sq_eq, sum_prod_type]
    simp [h_place, archCoords]
  have hm := realIntegerCoord_spec ⟨c, h_trace⟩ (Complex.conj_ofReal _)
  exact ⟨_, by simpa only [Complex.ofReal_re, Complex.intCast_re] using congrArg Complex.re hm.symm⟩

/-- Let `W` be a definite hermitian space (all signs `+1`) over `E = P.E s`, a cyclotomic extension
of `ℚ(√-d)`, given by a matrix `J` over `E` and a point `x ∈ GL_n(𝔸)` with `xᴴ J x = 1`. Let
`γ ≠ δ`, and let the finite parts of the coordinates of `x⁻¹ γ` and `x⁻¹ δ` become integral (lie in
`Ô`) after division by the idele `α` of the Weil data. Then `W.archCoords γ` and `W.archCoords δ`
have distance at least `1`. -/
lemma CyclotomicTower.Parameters.one_le_norm_archCoords_sub {P : Parameters} {s : ℕ} {n : Type}
    [Fintype n] [DecidableEq n] (W : Space (E P s) n 1) {γ δ : n → P.E s}
    (hγ : ∀ i : n, finCoord (W.vecAtPoint γ) i ∈ Ô (P.E s))
    (hδ : ∀ i : n, finCoord (W.vecAtPoint δ) i ∈ Ô (P.E s)) (h_ne : γ ≠ δ) :
    1 ≤ ‖W.archCoords γ - W.archCoords δ‖ := by
  -- The squared distance is a positive integer.
  obtain ⟨m, hm⟩ := archSquaredLength_spec W (γ := γ - δ) fun i ↦ by
      simpa [finCoord, mul_sub] using sub_mem (hγ i) (hδ i)
  have h_pos : 0 < ‖W.archCoords (γ - δ)‖ := by
    obtain ⟨w⟩ : Nonempty (P.Φ s) := inferInstance
    exact norm_pos_iff.2 fun h_zero ↦ sub_ne_zero.2 h_ne <|
      W.eq_zero_of_vecAtPoint_fst_eq_zero (w := w)
      (funext fun i ↦ congrArg (fun z : EuclideanSpace ℂ _ ↦ z (w, i)) h_zero)
  rw [← map_sub, ← one_le_sq_iff₀ h_pos.le, ← hm]
  exact_mod_cast (pow_pos h_pos 2).trans_eq hm.symm

/-- Completing the square: `t D ≤ π t² / a + a D²` for `a > 0`, in exponential form. -/
lemma ThetaFunction.exp_neg_pi_div_mul_sq_le {a : ℝ} (ha : 0 < a) (t D : ℝ) :
    exp (-(π / a * t ^ 2)) ≤ exp (a * D ^ 2) * exp t ^ (-D) := by
  rw [← exp_mul, ← exp_add, exp_le_exp, ← sub_nonneg]
  have h_pi : 0 ≤ π - 1 / 4 := by linarith [two_le_pi]
  calc 0 ≤ ((π - 1 / 4) * t ^ 2 + (t / 2 - a * D) ^ 2) / a := by positivity
    _ = a * D ^ 2 + t * -D - -(π / a * t ^ 2) := by field

/-- If `δ ≤ 2 M`, then `√d (δ + 1)² + 3 δ ≤ 2 (2 d + 6) (M + 1)²`: the comparison of exponents in
`CyclotomicTower.Parameters.omegaVacuumPackingExponent_le`. -/
lemma ThetaFunction.sqrt_mul_sq_add_le_of_le {d M δ : ℕ} (hδ : δ ≤ 2 * M) :
    √d * (δ + 1) ^ 2 + (δ * 2 + δ) ≤ (2 : ℕ) * ((2 * d + 6) * (M + 1) ^ 2) := by
  have h_sqrt : √d ≤ (d : ℝ) :=
    sqrt_le_iff.2 ⟨d.cast_nonneg, mod_cast Nat.le_self_pow two_ne_zero d⟩
  -- The difference expands to nonnegative terms.
  grw [hδ, h_sqrt, ← sub_nonneg]
  push_cast
  ring_nf
  positivity

/-- The exponent obtained by packing separated vectors in the real dimension of the definite
space. Here the dimension is twice the rank times the number of infinite places of `P.E s`. -/
noncomputable def CyclotomicTower.Parameters.omegaVacuumPackingExponent (P : Parameters) (s rank : ℕ) : ℝ :=
  let dim : ℝ := 2 * (Core.numInfPlaces (P.E s) * rank)
  (√P.d * (dim + 1) ^ 2 + (log 3 + 1) * dim) / 2

/-- The packing estimate is bounded by the exponent using the order of the root of unity. -/
lemma CyclotomicTower.Parameters.omegaVacuumPackingExponent_le (P : Parameters) (s rank : ℕ) :
    P.omegaVacuumPackingExponent s rank ≤ (2 * P.d + 6) * (P.q₁ s * rank + 1) ^ 2 := by
  let dim : ℕ := 2 * (Core.numInfPlaces (P.E s) * rank)
  have h_dim : dim ≤ 2 * (P.q₁ s * rank) := by
    dsimp [dim]
    grw [numInfPlaces_E, Nat.totient_le, mul_comm (towerDeg s)]
  have h_log : log (3 : ℝ) ≤ 2 :=
    (log_le_iff_le_exp (by norm_num)).2 (by
      have h_exp := add_one_le_exp (2 : ℝ)
      norm_num at h_exp
      exact h_exp)
  have h_linear : (log 3 + 1) * (dim : ℝ) ≤ dim * 2 + dim := by
    calc (log 3 + 1) * (dim : ℝ) ≤ (2 + 1) * (dim : ℝ) :=
          mul_le_mul_of_nonneg_right (add_le_add_left h_log 1) (Nat.cast_nonneg dim)
      _ = _ := by ring
  have h := (add_le_add_right h_linear (√P.d * (dim + 1) ^ 2)).trans
    (sqrt_mul_sq_add_le_of_le (d := P.d) h_dim)
  unfold omegaVacuumPackingExponent
  dsimp [dim] at h
  push_cast at h ⊢
  linarith

/-- Bound a translate of the vacuum using the packing estimate in its real dimension. -/
lemma CyclotomicTower.Parameters.norm_omega_vac_le_packing {P : Parameters} {s : ℕ} {n : Type} [Fintype n]
    [DecidableEq n] (V : Space (E P s) n 1) (g : G (P.E s) (1 : n → ℤˣ)) (y : n → 𝔸 (P.E s)) :
    ‖V.ω g V.vacElem y‖ ≤ exp (P.omegaVacuumPackingExponent s (card n)) := by
  -- The squared modulus of the value is a theta series of matrix coefficients of the vacuum. These
  -- are Gaussians supported on a lattice of rational vectors whose squared lengths are integers,
  -- so a packing bound estimates the series.
  let W : Space (E P s) n 1 := V.move g
  let supp : Set (n → P.E s) := {γ | ∀ i : n, finCoord (W.vecAtPoint γ) i ∈ Ô (P.E s)}
  let dim : ℕ := Module.finrank ℝ (EuclideanSpace ℂ (P.Φ s × n))
  let D : ℝ := dim + 1
  have h_sep : Pairwise fun γ δ : supp ↦ 1 ≤ ‖W.archCoords γ - W.archCoords δ‖ :=
    fun γ δ h_ne ↦ one_le_norm_archCoords_sub W γ.2 δ.2 (coe_injective.ne h_ne)
  -- The packing bound in real dimension `dim`, with exponent `dim + 1`.
  obtain ⟨h_summable, h_pack⟩ : Summable (fun γ : supp ↦ exp ‖W.archCoords γ‖ ^ (-D)) ∧
      ∑' γ : supp, exp ‖W.archCoords γ‖ ^ (-D) ≤ (1 + 2 * 1 / 1) ^ dim * exp dim :=
    tsum_le_of_separated one_pos zero_le_one h_sep (fun _ ↦ one_le_exp (norm_nonneg _))
      (fun γ ↦ by linarith [add_one_le_exp ‖W.archCoords γ‖]) (lt_add_one _)
      (by simpa [D, dim] using add_one_le_exp _)
  -- The value at `y` is `θ f`. The matrix coefficients of `f` have the moduli of values of the
  -- vacuum.
  let f : 𝒮 V := V.ϱ y (V.ω g V.vacElem)
  have h_coeff (γ : n → P.E s) : ‖V.dataInner f (V.ϱ (V.vecAtPoint γ) f)‖ ≤
      extend val (fun γ : supp ↦ exp (√P.d * D ^ 2) * exp ‖W.archCoords γ‖ ^ (-D)) 0 γ := by
    have h_move : ‖V.dataInner f (V.ϱ (V.vecAtPoint γ) f)‖ = ‖vacuumFn (W.vecAtPoint γ)‖ := by
      -- The right side is a coefficient of `ω g vacElem`; translation by `y` only gives a phase.
      rw [vecAtPoint_move, ← V.dataInner_omega_vacElem_rho]
      simp [f, rho_swap _ _ y, Heisenberg.norm_eq_one]
    by_cases hγ : γ ∈ supp
    · grw [h_move, extend_val_apply hγ, norm_vacuumFn_vecAtPoint_le,
        exp_neg_pi_div_mul_sq_le (sqrt_pos.2 (Nat.cast_pos.2 (pos P.d))) _ D]
    · rw [h_move, extend_val_apply' hγ, Pi.zero_apply, norm_le_zero_iff, vacuumFn]
      exact mul_eq_zero_of_right _ (ite_eq_right hγ)
  have h_series : HasSum (fun γ : n → P.E s ↦ V.dataInner f (V.ϱ (V.vecAtPoint γ) f))
      (V.θ f * starRingEnd ℂ (V.θ f)) := hasSum_dataInner ..
  have h_theta : ‖V.θ f‖ ^ 2 ≤ exp (√P.d * D ^ 2) * ((3 : ℝ) ^ dim * exp dim) :=
    calc ‖V.θ f‖ ^ 2 = ‖V.θ f * starRingEnd ℂ (V.θ f)‖ := by simp [sq]
      _ ≤ exp (√P.d * D ^ 2) * ∑' γ : supp, exp ‖W.archCoords γ‖ ^ (-D) :=
        h_series.norm_le_of_bounded
          ((hasSum_extend_zero val_injective).2 (h_summable.hasSum.mul_left _)) h_coeff
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (exp_nonneg _)
        norm_num at h_pack
        exact h_pack
  have h_dim : dim = 2 * (Core.numInfPlaces (P.E s) * card n) := by
    simp [dim, finrank_real_of_complex, finrank_euclideanSpace, card_prod, Core.numInfPlaces]
  have h_three_pow : (3 : ℝ) ^ dim = exp ((dim : ℝ) * log 3) := by
    rw [exp_nat_mul, exp_log (by norm_num)]
  rw [show V.ω g V.vacElem y = V.θ f from (theta_rho ..).symm]
  refine le_of_sq_le_sq (h_theta.trans_eq ?_) (exp_nonneg _)
  rw [h_three_pow, ← exp_add, ← exp_add, ← exp_nat_mul]
  congr 1
  simp only [D, h_dim, omegaVacuumPackingExponent]
  push_cast
  ring

/-- The exponent in the uniform archimedean bound for conjugates of the integral vacuum. -/
noncomputable def CyclotomicTower.Parameters.vacuumConjugateExponent (P : Parameters) (s rank : ℕ) : ℝ :=
  P.constantBound * (P.q₁ s * rank + 1) ^ 2

end ConjugatesOfJets
