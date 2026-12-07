module

public import GaloisRepresentations.Existence.Shimura.AbelianScheme.Basic
public import GaloisRepresentations.Existence.Shimura.ThetaModuli.FlatClosure
public import GaloisRepresentations.Existence.Shimura.ThetaNormality.NormalGeneration
public import GaloisRepresentations.Existence.Shimura.Uniformisation.AdelicFrames
public import GaloisRepresentations.Existence.Shimura.ThetaModuli.TorsionLattices
public import GaloisRepresentations.Existence.Shimura.ThetaModuli.PELPeriodData

/-!
# Bicharacters and theta coordinates on PEL tori

Construct theta coordinates from the bicharacter and give their transformation rules.

## Relation to the literature

Source: variant of known. G. Shimura, *On analytic families of polarized abelian varieties and automorphic functions* (1963). The PEL objects here are described by their complex uniformisations.
-/

open Analysis Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

namespace Existence.ThetaTori
end Existence.ThetaTori

@[expose] public section

noncomputable section

namespace Existence

open AddSubgroup Submodule Variety Complex Function NumberField AddChar Set thetaSpace
  IsAppellHumbert PEL

variable {E n : Type} [Field E] [CMBase E] [Fintype n] [DecidableEq n] (D : PEL E)

namespace ThetaTori
open ThetaFunction.ThetaTori

variable {D : PEL E} {g : GL D.Index (𝔸f E)} {ℓ : Matrix D.Index D.Index ℂ} {y z : D.Index → E}
  {V : Type} [FinComplexSpace V] (x : PeriodMap D g ℓ V) (s t : D.dualTorsion) {u : V}
  {S S' : AddSubgroup (AdelicTorsion E D.Index)}
namespace PeriodMap

/-! ### The bicharacter on `T` and the theta coordinates -/

/-- Let `u` and `x.periodPoint y` lie in `x.latticeOver D.dualTorsion`, the image in V under the
period map of the vectors of Eⁿ whose class `frameTorsionClass g` in `(𝔸f / Ô)ⁿ` lies in T, and let
`frameTorsionClass g z = frameTorsionClass g y`. Then e(β₁u, y) and e(z, ⌊|T|/2⌋u) differ by an
integer, so their phases `x.automorphyForm.riemannPhase` agree. Here e is the Riemann form of B,
β₁ = |T|β − ⌊|T|/2⌋ acts on V through `x.intAction`, and y and z stand for their points
`x.periodPoint` in V. -/
lemma riemannPhase_rescaledBeta_eq (hu : u ∈ x.latticeOver D.dualTorsion)
    (hy : x.periodPoint y ∈ x.latticeOver D.dualTorsion)
    (hzy : frameTorsionClass g z = frameTorsionClass g y) :
    x.automorphyForm.riemannPhase (x.intAction D.rescaledBeta u) (x.periodPoint y) =
      x.automorphyForm.riemannPhase (x.periodPoint z) ((Nat.card D.dualTorsion / 2) • u) := by
  -- Write `rescaledBeta = #T • β - ⌊#T / 2⌋`. The term in `#T • β` is integral, as `#T • u` lies in
  -- `x.periodLattice`; in the other term `y` may be replaced by `z`, as the two differ by a vector
  -- of `x.periodLattice`.
  obtain ⟨m₁, hm₁⟩ :
      ∃ m : ℤ, x.automorphyForm.riemannForm (x.periodPoint y)
        (x.intAction D.β (Nat.card D.dualTorsion • u)) = m :=
    x.dualLattice_periodLattice.ge hy _
      (x.intAction_mem_periodLattice D.β _ (x.card_nsmul_mem_periodLattice hu))
  obtain ⟨m₂, hm₂⟩ : ∃ m : ℤ, x.automorphyForm.riemannForm u (x.periodPoint z - x.periodPoint y) =
    m :=
    x.dualLattice_periodLattice.ge hu _ (x.sub_mem_periodLattice_iff.mpr hzy)
  set k : ℕ := Nat.card D.dualTorsion / 2 with hk
  have h_rescaled : x.intAction D.rescaledBeta u =
      x.intAction D.β (Nat.card D.dualTorsion • u) - k • u := by simp [rescaledBeta, hk]
  -- The two Riemann forms differ by the integer `-m₁ + k m₂`, where `k = ⌊#T / 2⌋`.
  have h_diff : x.automorphyForm.riemannForm (x.intAction D.rescaledBeta u) (x.periodPoint y) =
      x.automorphyForm.riemannForm (x.periodPoint z) (k • u) + ((-m₁ + k * m₂ : ℤ) : ℝ) := by
    have h_beta_eq :
        x.automorphyForm.riemannForm (x.intAction D.β (Nat.card D.dualTorsion • u))
          (x.periodPoint y) = -m₁ := by
      rw [riemannForm_swap, hm₁]
    rw [map_sub] at hm₂
    rw [h_rescaled, map_sub, LinearMap.sub_apply, h_beta_eq, map_nsmul, LinearMap.smul_apply,
      map_nsmul, riemannForm_swap u (x.periodPoint z), nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    linear_combination (k : ℝ) * hm₂
  have h_int_phase : Real.fourierChar (((-m₁ + k * m₂ : ℤ) : ℝ)) = 1 :=
    fourierChar_eq_one_iff.mpr ⟨_, rfl⟩
  simp only [RealComplexForm.riemannPhase, h_diff, map_add_eq_mul, h_int_phase, mul_one]

/-- For u in the lattice over T, the additive character t ↦ exp(2πi·e(β₁u, a_t)) of T, with e
the Riemann form of B and a_t the chosen lift of t. -/
def bicharacter (h : u ∈ x.latticeOver D.dualTorsion) : AddChar D.dualTorsion ℂ where
  toFun s := x.automorphyForm.riemannPhase (x.intAction D.rescaledBeta u) (x.torsionLift s)
  map_zero_eq_one' := by simp
  -- By `riemannPhase_rescaledBeta_eq` the value depends only on the class of the representative,
  -- and `ratLift g s + ratLift g t` represents `s + t`.
  map_add_eq_mul' s t := by
    simp [riemannPhase_rescaledBeta_eq (z := ratLift g s + ratLift g t),
      riemannPhase_rescaledBeta_eq _ h _ rfl, add_mem, h, RealComplexForm.riemannPhase, torsionLift,
      periodPoint, map_add_eq_mul]

/-- Let `c_s` be the character `x.bicharacter` of `T` attached to the chosen lift of `s`. Then
`c_s(-t) = c_t(s)`. -/
lemma bicharacter_neg_eq_swap :
    x.bicharacter (x.torsionLift_mem_latticeOver s) (-t) = x.bicharacter
      (x.torsionLift_mem_latticeOver t) s := by
  simp [bicharacter, x.riemannPhase_rescaledBeta_eq _ _ rfl,
    riemannForm_swap (x.periodPoint (ratLift g t)), RealComplexForm.riemannPhase, torsionLift,
    map_neg_eq_inv]

/-- If the character `x.bicharacter` of `T` attached to the chosen lift `x.torsionLift s` of `s` has
square `1` on the Lagrangian subgroup `D.lagrangian` (as a subgroup of `T`), then `s` lies in
`D.lagrangian`. -/
lemma mem_lagrangian_of_bicharacter_sq
    (h_sq : ∀ l : D.lagrangian.addSubgroupOf D.dualTorsion,
      x.bicharacter (x.torsionLift_mem_latticeOver s) l ^ 2 = 1) :
    ↑s ∈ D.lagrangian := by
  -- Since `D.lagrangian` is its own annihilator, it suffices that `riemannForm (x.torsionLift s) l`
  -- is integral on `x.latticeOver D.lagrangian`.
  suffices h_dual : x.torsionLift s ∈ x.automorphyForm.dualLattice (L := x.latticeOver D.lagrangian)
    by
    have h_top : x.torsionLift s ∈ x.latticeOver ⊤ := by simp [torsionLift]
    have h_mem : x.torsionLift s ∈ x.latticeOver D.lagrangian :=
      (x.dualLattice_inf_latticeOver_top D.mem_lagrangian).le ⟨h_dual, h_top⟩
    simpa [torsionLift] using h_mem
  intro l ⟨y, hyL, hyl⟩
  have hyT : frameTorsionClass g y ∈ D.dualTorsion := D.lagrangian_le_dualTorsion hyL
  -- With `#T = 2 τ + 1`, both `(2 τ + 1) * riemannForm l (x.torsionLift s)` and, by the hypothesis
  -- and `riemannPhase_rescaledBeta_eq`, `2 τ * riemannForm l (x.torsionLift s)` are integers;
  -- subtract.
  obtain ⟨τ, hτ⟩ : ∃ τ : ℕ, Nat.card D.dualTorsion = 2 * τ + 1 := D.odd_card
  obtain ⟨m, hm⟩ : ∃ m : ℤ, x.automorphyForm.riemannForm l
    (Nat.card D.dualTorsion • x.torsionLift s) = m :=
    x.dualLattice_periodLattice.ge ⟨y, hyT, hyl⟩ _
      (x.card_nsmul_mem_periodLattice (x.torsionLift_mem_latticeOver s))
  -- The hypothesis at the class of `y`, moved to `l` by `riemannPhase_rescaledBeta_eq`.
  have h_phase : x.bicharacter (x.torsionLift_mem_latticeOver s) ⟨frameTorsionClass g y, hyT⟩ =
      x.automorphyForm.riemannPhase l (τ • x.torsionLift s) := by
    rw [show τ = Nat.card D.dualTorsion / 2 by omega, ← hyl]
    exact x.riemannPhase_rescaledBeta_eq (x.torsionLift_mem_latticeOver s)
      (x.torsionLift_mem_latticeOver _)
      (frameTorsionClass_ratLift _).symm
  have h_sq_phase : x.automorphyForm.riemannPhase l (τ • x.torsionLift s) ^ 2 = 1 := by
    rw [← h_phase]
    exact h_sq ⟨⟨frameTorsionClass g y, hyT⟩, hyL⟩
  obtain ⟨n, hn⟩ : ∃ n : ℤ, 2 * τ * x.automorphyForm.riemannForm l (x.torsionLift s) = n := by
    refine fourierChar_eq_one_iff.mp (Circle.coe_eq_one.mp ?_)
    calc (Real.fourierChar (2 * τ * x.automorphyForm.riemannForm l (x.torsionLift s)) : ℂ)
        = x.automorphyForm.riemannPhase l (τ • x.torsionLift s) ^ 2 := by
          simp [RealComplexForm.riemannPhase, ← Complex.exp_nat_mul, mul_assoc, mul_left_comm]
      _ = 1 := h_sq_phase
  -- `(2 τ + 1) r = m` and `2 τ r = n` for `r = riemannForm l (x.torsionLift s)`; subtract.
  have h_odd : (2 * τ + 1) * x.automorphyForm.riemannForm l (x.torsionLift s) = m := by
    simpa [hτ] using hm
  refine ⟨n - m, ?_⟩
  rw [riemannForm_swap]
  push_cast
  linarith

/-- The theta functions for the lattice over the Lagrangian subgroup form a line: there is a
nonzero one of which all are complex multiples. -/
lemma exists_generator_thetaSpace :
    ∃ θ : x.automorphyForm.thetaSpace (L := x.latticeOver D.lagrangian) x.multiplier,
      θ ≠ 0 ∧ ∀ f : x.automorphyForm.thetaSpace (L := x.latticeOver D.lagrangian) x.multiplier,
        ∃ c : ℂ, c • θ = f := by
  -- The lattice is its own dual, and the square of the dimension is its index in the dual.
  have h_self_dual :
      x.automorphyForm.dualLattice (L := x.latticeOver D.lagrangian) = x.latticeOver D.lagrangian :=
    (inf_of_le_left x.dualLattice_le_latticeOver_top).symm.trans
      (x.dualLattice_inf_latticeOver_top D.mem_lagrangian)
  have h_finrank :
      Module.finrank ℂ (x.automorphyForm.thetaSpace (L := x.latticeOver D.lagrangian) x.multiplier)
        = 1 := by
    simpa [h_self_dual] using x.isAppellHumbert_latticeOver_lagrangian.finrank_thetaSpace_sq
  exact finrank_eq_one_iff'.1 h_finrank

/-- A chosen generator of the line of theta functions for the lattice over the Lagrangian
subgroup. -/
def lagrangianTheta : V → ℂ :=
  x.exists_generator_thetaSpace.choose

lemma lagrangianTheta_mem_thetaSpace_lagrangian :
    x.lagrangianTheta ∈ x.automorphyForm.thetaSpace (L := x.latticeOver D.lagrangian)
      x.multiplier :=
  x.exists_generator_thetaSpace.choose.prop

lemma lagrangianTheta_ne_zero : x.lagrangianTheta ≠ 0 := by
  obtain ⟨h_ne, -⟩ := x.exists_generator_thetaSpace.choose_spec
  exact fun h_zero ↦ h_ne (Subtype.ext h_zero)

/-- Every theta function for the lattice over the Lagrangian subgroup is a complex multiple of
`x.lagrangianTheta`. -/
lemma exists_smul_lagrangianTheta_eq {f : V → ℂ}
    (hf : f ∈ x.automorphyForm.thetaSpace (L := x.latticeOver D.lagrangian) x.multiplier) :
    ∃ c : ℂ, c • x.lagrangianTheta = f := by
  obtain ⟨-, h_span⟩ := x.exists_generator_thetaSpace.choose_spec
  obtain ⟨c, hc⟩ := h_span ⟨f, hf⟩
  exact ⟨c, congrArg Subtype.val hc⟩

/-- The theta coordinate at `t`: the normalised translate of `x.lagrangianTheta` by the chosen
lift of `t`. -/
def thetaCoord : V → ℂ :=
  normalizedShift x.automorphyForm (x.intAction D.rescaledBeta) (x.torsionLift t) x.lagrangianTheta

/-- The theta coordinate `θ_t` is a theta function of type `(B, χ)` for the period lattice. -/
@[simp] lemma thetaCoord_mem_thetaSpace :
    x.thetaCoord t ∈ x.automorphyForm.thetaSpace x.multiplier := by
  -- `x.lagrangianTheta` is a theta function for the larger lattice `x.latticeOver D.lagrangian`,
  -- and `x.torsionLift t` lies in the dual of `x.periodLattice`.
  obtain ⟨h_diff, h_eq⟩ := x.lagrangianTheta_mem_thetaSpace_lagrangian
  have h_gen : x.lagrangianTheta ∈ x.automorphyForm.thetaSpace x.multiplier :=
    ⟨h_diff, fun l hl ↦ h_eq l (x.latticeOver_mono bot_le hl)⟩
  have h_dual : x.torsionLift t ∈ x.automorphyForm.dualLattice := by
    simp [dualLattice_periodLattice, torsionLift]
  exact smul_mem _ _ (thetaShift_mem_of_mem_dualLattice h_dual h_gen)

/-- `θ_t` is a theta function for the lattice over `L`, with the multiplier twisted by
l ↦ exp(2πi·e(l, a_t)), where e is the Riemann form of B and a_t = `x.torsionLift t` is the chosen
lift of t. -/
lemma thetaCoord_mem_thetaSpace_lagrangian :
    x.thetaCoord t ∈ x.automorphyForm.thetaSpace (L := x.latticeOver D.lagrangian)
      fun l : V ↦ x.multiplier l * x.automorphyForm.riemannPhase l (x.torsionLift t) :=
  smul_mem _ _ (thetaShift_mem x.lagrangianTheta_mem_thetaSpace_lagrangian (x.torsionLift t))

lemma thetaCoord_ne_zero : x.thetaCoord t ≠ 0 := by
  -- Translating back by `-x.torsionLift t` gives a nonzero multiple of `x.lagrangianTheta`.
  refine ne_of_apply_ne (x.automorphyForm.thetaShift (-x.torsionLift t)) ?_
  simp [thetaCoord, normalizedShift, x.isAppellHumbert_periodLattice.thetaShift_thetaShift,
    x.lagrangianTheta_ne_zero, canonicalMultiplier]

/-- For `s` in the Lagrangian subgroup, `θ_s = θ_0`. -/
lemma thetaCoord_eq_of_mem_lagrangian (h_mem : ↑s ∈ D.lagrangian) :
    x.thetaCoord s = x.thetaCoord 0 := by
  -- `x.lagrangianTheta` is fixed by the normalised translations along its lattice.
  have h_fixed : ∀ l ∈ x.latticeOver D.lagrangian,
      normalizedShift x.automorphyForm (x.intAction D.rescaledBeta) l x.lagrangianTheta =
        x.lagrangianTheta :=
    (mem_thetaSpace_iff_normalizedShift.mp x.lagrangianTheta_mem_thetaSpace_lagrangian).right
  simp [thetaCoord, h_fixed, h_mem, torsionLift]

end PeriodMap

end ThetaTori

namespace ThetaTori
open ThetaFunction.ThetaTori

variable {E : Type} [Field E] [CMBase E] {D : PEL E} {g : GL D.Index (𝔸f E)}
  {ℓ : Matrix D.Index D.Index ℂ} {y z : D.Index → E} {V : Type} [FinComplexSpace V]
  (x : PeriodMap D g ℓ V) {s t : D.dualTorsion} {u : V} {S : AddSubgroup (AdelicTorsion E D.Index)}
  {S' : AddSubgroup (AdelicTorsion E D.Index)}

namespace PeriodMap

/-- The theta coordinate at `t` may be computed with any rational vector `y` that represents
`t`. -/
lemma thetaCoord_eq_normalizedShift (y : D.Index → E) (hy : frameTorsionClass g y = t) :
    x.thetaCoord t =
      normalizedShift x.automorphyForm (x.intAction D.rescaledBeta) (x.periodPoint y)
        x.lagrangianTheta := by
  -- `x.thetaCoord t` is invariant under the normalised translation by the lattice vector `l`. By
  -- the Heisenberg law `normalizedShift_normalizedShift`, whose cocycle is trivial here, composing
  -- it with the translation by `x.torsionLift t` gives the translation by `x.periodPoint y`.
  set l : V := x.periodPoint y - x.torsionLift t with hl_def
  have hl : l ∈ x.periodLattice := x.sub_mem_periodLattice_iff.mpr (by simp [hy])
  obtain ⟨m, hm⟩ :
      ∃ m : ℤ, x.automorphyForm.riemannForm (x.torsionLift t) (x.intAction D.rescaledBeta l) = m :=
    x.dualLattice_periodLattice.ge (x.torsionLift_mem_latticeOver t) _
      (x.intAction_rescaledBeta_mem_latticeOver bot_le hl)
  have h_cocycle : x.automorphyForm.riemannPhase (x.intAction D.rescaledBeta l) (x.torsionLift t) =
    1 :=
    Circle.coe_eq_one.mpr (fourierChar_eq_one_iff.mpr
      ⟨-m, by rw [riemannForm_swap, hm, Int.cast_neg]⟩)
  calc x.thetaCoord t
      = normalizedShift x.automorphyForm (x.intAction D.rescaledBeta) l (x.thetaCoord t) :=
      ((mem_thetaSpace_iff_normalizedShift.mp (x.thetaCoord_mem_thetaSpace t)).right l hl).symm
    _ = x.automorphyForm.riemannPhase (x.intAction D.rescaledBeta l) (x.torsionLift t) •
          normalizedShift x.automorphyForm (x.intAction D.rescaledBeta) (l + x.torsionLift t)
            x.lagrangianTheta :=
      x.isAppellHumbert_periodLattice.normalizedShift_normalizedShift
        x.riemannForm_intAction_rescaledBeta
    _ = normalizedShift x.automorphyForm (x.intAction D.rescaledBeta) (x.periodPoint y)
      x.lagrangianTheta := by
      rw [h_cocycle, one_smul, hl_def, sub_add_cancel]

/-- If the rational vector `y` represents `s ∈ T`, its image in `V` lies in the lattice over `T`. -/
lemma periodPoint_mem_latticeOver_of_frameTorsionClass_eq (hy : frameTorsionClass g y = s) :
    x.periodPoint y ∈ x.latticeOver D.dualTorsion := by
  simp [hy]

/-- The theta law. If the rational vector `y` represents `s ∈ T` and `u` is its image in `V`, the
twisted translation `MatrixAlgebra.RealComplexForm.thetaShift` by `u` sends `θ_t` to `χ(u) c_u(t) θ_{s+t}`,
where χ is `x.multiplier` and `c_u` is the character `Existence.ThetaTori.PeriodMap.bicharacter` attached
to `u`: c_u(t) = exp(2πi·e(β₁u, a_t)), with e the Riemann form of B and a_t the chosen lift of t. -/
lemma thetaShift_thetaCoord (hy : frameTorsionClass g y = s) (t : D.dualTorsion) :
    x.automorphyForm.thetaShift (x.periodPoint y) (x.thetaCoord t) =
      (x.multiplier (x.periodPoint y) *
          x.bicharacter (x.periodPoint_mem_latticeOver_of_frameTorsionClass_eq hy) t) •
        x.thetaCoord (s + t) := by
  -- The twisted translation `thetaShift` by `u = x.periodPoint y` is `χ(u)` times the normalised
  -- one. By the Heisenberg law, the normalised translation by `u` of `θ_t` is `c_u(t)` times the
  -- normalised translation of `x.lagrangianTheta` by `u + a_t`, the image of `y + ratLift g t`,
  -- which represents `s + t`.
  have h_shift_eq : x.automorphyForm.thetaShift (x.periodPoint y) (x.thetaCoord t) =
      x.multiplier (x.periodPoint y) •
        normalizedShift x.automorphyForm (x.intAction D.rescaledBeta) (x.periodPoint y)
          (x.thetaCoord t) := by
    simp [normalizedShift, canonicalMultiplier, smul_smul]
  have h_law :
      normalizedShift x.automorphyForm (x.intAction D.rescaledBeta) (x.periodPoint y)
        (x.thetaCoord t) =
        x.automorphyForm.riemannPhase (x.intAction D.rescaledBeta (x.periodPoint y))
          (x.torsionLift t) •
          normalizedShift x.automorphyForm (x.intAction D.rescaledBeta)
            (x.periodPoint y + x.torsionLift t)
            x.lagrangianTheta :=
    x.isAppellHumbert_periodLattice.normalizedShift_normalizedShift
      x.riemannForm_intAction_rescaledBeta
  have h_phase : x.automorphyForm.riemannPhase (x.intAction D.rescaledBeta (x.periodPoint y))
    (x.torsionLift t) =
      x.bicharacter (x.periodPoint_mem_latticeOver_of_frameTorsionClass_eq hy) t := rfl
  have h_sum : x.periodPoint y + x.torsionLift t = x.periodPoint (y + ratLift g t) := by
    simp [torsionLift, periodPoint]
  rw [h_shift_eq, h_law, h_phase, h_sum,
    ← x.thetaCoord_eq_normalizedShift (t := s + t) (y + ratLift g t) (by simp [hy]), mul_smul]

/-- For a unit `m = ±1` of ℤ, there is a constant `ε`, independent of `z` and `t`, with
`θ_t(m z) = ε · θ_{m t}(z)` for all `z ∈ V` and `t ∈ T`. So up to a single scalar, `-1` permutes the
theta coordinates by `t ↦ -t`. -/
lemma exists_thetaCoord_sign_smul (m : ℤˣ) :
    ∃ ε : ℂ, ∀ (z : V) (t : D.dualTorsion),
      x.thetaCoord t (m.val • z) = ε * x.thetaCoord (m.val • t) z := by
  rcases Int.units_eq_one_or m with rfl | rfl
  · exact ⟨1, by simp⟩
  · -- `z ↦ x.lagrangianTheta (-z)` is again a theta function for `x.latticeOver D.lagrangian`, so a
    -- multiple of `x.lagrangianTheta`.
    obtain ⟨h_diff, h_eq⟩ := x.lagrangianTheta_mem_thetaSpace_lagrangian
    have h_neg : (fun z : V ↦ x.lagrangianTheta (-z)) ∈
        x.automorphyForm.thetaSpace (L := x.latticeOver D.lagrangian) x.multiplier := by
      refine ⟨h_diff.comp differentiable_fun_id.neg, fun l hl z ↦ ?_⟩
      -- The functional equation at `-l` and `-z`; the multiplier is even in `l`, and the exponent
      -- is unchanged when `l` and `z` are both negated.
      have h_at : x.lagrangianTheta (-z + -l) =
          x.multiplier (-l) * cexp (x.automorphyForm (-l) (-z) + x.automorphyForm (-l) (-l) / 2) *
            x.lagrangianTheta (-z) :=
        h_eq (-l) (neg_mem hl) (-z)
      simp only [neg_add, h_at]
      simp [canonicalMultiplier]
    obtain ⟨ε, hε⟩ := x.exists_smul_lagrangianTheta_eq h_neg
    refine ⟨ε, fun z t ↦ ?_⟩
    -- Compute `x.thetaCoord (-t)` with the representative `-ratLift g t` of `-t`.
    have h_coord_neg : x.thetaCoord (-t) = normalizedShift x.automorphyForm
      (x.intAction D.rescaledBeta)
        (-x.torsionLift t) x.lagrangianTheta := by
      simpa [torsionLift, periodPoint] using
        x.thetaCoord_eq_normalizedShift (t := -t) (-ratLift g t) (by simp)
    have h_reflect : x.lagrangianTheta (-z + x.torsionLift t) =
        ε * x.lagrangianTheta (z + -x.torsionLift t) := by
      simpa [add_comm] using (congrFun hε (z + -x.torsionLift t)).symm
    rw [Units.val_neg, Units.val_one, neg_one_smul, neg_one_smul, h_coord_neg]
    -- With `a = x.torsionLift t`, both sides unfold to `χ(a)⁻¹ exp(-B(a, a) / 2 - B(a, -z))` times
    -- `θ(-z + a)` (the right side by `h_reflect`, `χ(-a) = χ(a)` and `B(-a, z) = B(a, -z)`).
    simp only [thetaCoord, normalizedShift, LinearMap.smul_apply, Pi.smul_apply, thetaShift_apply,
      smul_eq_mul, h_reflect]
    simp [canonicalMultiplier, field]

attribute [irreducible] thetaCoord bicharacter

end PeriodMap
end ThetaTori
end Existence
