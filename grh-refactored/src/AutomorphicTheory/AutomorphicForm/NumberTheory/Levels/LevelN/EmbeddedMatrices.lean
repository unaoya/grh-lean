module

public import GaloisRepresentations.Selmer.GaloisRep.LocalGlobal.HeckeBaseChange
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.MatrixReduction
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import Representations.UnitaryGroups.Adelic.UnitaryArithmetic.ComponentsAndBlockSums

/-!
# Matrices supported at split places and determinant characters
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction UnitaryGroups Weil

@[expose] public section


open Exchange

noncomputable section

namespace AutomorphicForm

open Matrix GeneralLinearGroup Fintype WeilData Exchange Finset Gf stdLattice Space
  SemilocalField

variable {E n n' : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] {P S : Finset (FinPlace E)} {N : ℕ} [Fact N.Prime]
  {m : Type} [Fintype m] [DecidableEq m]

namespace IsSplitLevel

/-- The character `g ↦ χ (det g) |det g| ^ (-k / 2)` of `GL n` over `LocProd P`, the product of the
completions of `E` at the places of `P`. -/
def detCharAt (χ : HeckeChar E) (k : ℕ) : GL n (LocProd P) →* ℂˣ :=
  (localChar P χ (-k)).toUnitHom.comp det

variable [h : IsSplitLevel P N]

/-- The element of the finite adelic unitary group that is supported above `N` and has the given
components at `P`. -/
def embedGL : GL n (LocProd P) →* Gf E n :=
  (ofSplitPlaces h.star_notMem).comp (.pi fun w ↦ map (Pi.evalRingHom _ w))

omit [WeilData E] [Fact N.Prime] in
/-- Reading the components of `embedGL g` at the places of `P` recovers `g`. -/
@[simp] lemma atPlaces_embedGL (g : GL n (LocProd P)) : atPlaces P (embedGL g) = g := by
  ext i j w : 3
  have h_at : (embedGL g).atPlace w = GeneralLinearGroup.map (Pi.evalRingHom _ w) g :=
    atPlace_ofSplitPlaces star_notMem _ w
  exact congrArg (fun k : GL n (LocField w.1) ↦ k i j) h_at

open scoped Classical in
omit [WeilData E] in
/-- At a place `w` of `P`, the component `atPlace w` of `embedGL (h.diagN n S)` is
`diag (1, …, 1, N)` if `w` is in `S`, and `1` otherwise. -/
lemma atPlace_embedGL_diagN (w : P) : (embedGL (h.diagN n S)).atPlace w =
    diagGL fun i : n ⊕ Unit ↦
      if i.isLeft then 1 else if ↑w ∈ S then .mk0 (N : LocField w.1) NeZero.out else 1 :=
  (atPlace_ofSplitPlaces star_notMem _ w).trans (by simp [diagN, Units.ext_iff])

omit [WeilData E] [Fact N.Prime] in
/-- The component of `embedGL g` is the identity outside `P` and its conjugate. -/
lemma embedGL_mem_supportedOn (g : GL n (LocProd P)) : embedGL g ∈ supportedOn n P :=
  ofSplitPlaces_mem_supportedOn star_notMem _

include h

section

omit [WeilData E] [Fact N.Prime]

/-- Let `P` hold one place of each conjugate pair above the prime `N` (`IsSplitLevel P N`). An
element `g` of the finite adelic unitary group whose component at `P` is an integral invertible
matrix `a` (through `inclGL`) is integral at all places above `N`, that is,
`g ∈ integralAbove n N`. -/
lemma mem_integralAbove_of_inclGL_eq {g : Gf E n} {a : GL n (O (F := LocProd P))}
    (ha : inclGL a = atPlaces P g) : g ∈ integralAbove n N := by
  intro w hw
  have h_at (u : FinPlace E) (hu : u ∈ P) : g.atPlace u ∈ localIntGL n u :=
    let ⟨h_int, h_inv⟩ := mem_intGL.1 (⟨a, ha⟩ : atPlaces P g ∈ intGL n O)
    mem_intGL.2 ⟨fun i j ↦ h_int i j ⟨u, hu⟩ ⟨⟩, fun i j ↦ h_inv i j ⟨u, hu⟩ ⟨⟩⟩
  -- A place above `N` or its conjugate lies in `P`, and integrality passes to the conjugate.
  exact ((h.natCast_mem_iff w).1 hw).elim (h_at w) (atPlace_star_mem_iff.1 <| h_at _ ·)

end

section

omit [WeilData E]

/-- The unit of the product of the local integer rings at `P` with value `evalPlaces P ν.1` and
inverse `evalPlaces P (star ν.1)`, for an integral finite adele `ν` of norm one. -/
noncomputable def splitScalarUnit (P : Finset (FinPlace E)) {ν : unitary (𝔸f E)} (h_int : ν.1 ∈ Ô E) :
    (O (F := LocProd P))ˣ :=
  have h_inv : evalPlaces P ν.1 * evalPlaces P (star ν.1) = 1 := by
    rw [← map_mul, ν.property.right, map_one]
  .mkOfMulEqOne ⟨_, evalPlaces_mem_O _ h_int⟩ ⟨_, evalPlaces_mem_O _ (star_mem_Ô h_int)⟩
      (Subtype.ext h_inv)

/-- For a scaling `ν` supported at `w` and its conjugate, the integral scalar unit `x` reduces to
`1`
away from `w` in `P` and satisfies `embedGL (inclGL (scalar n x)) = scalarFin n ν`. -/
lemma splitScalarUnit_spec {ν : unitary (𝔸f E)} (w : P)
    (h_int : ν.1 ∈ Ô E) (h_supp : ∀ v : FinPlace E, v ≠ w.1 → star v ≠ w.1 → ν.1 v = 1) :
    let x := splitScalarUnit P h_int
    (∀ v : P, v ≠ w → h.reduction x v = 1) ∧
      h.embedGL (inclGL (scalar n x)) = scalarFin n ν := by
  -- `x` is the component of `ν` at `P`; its inverse is the component of `star ν`.
  have h_inv : evalPlaces P ν.1 * evalPlaces P (star ν.1) = 1 := by
    rw [← map_mul, ν.property.right, map_one]
  let x : (O (F := LocProd P))ˣ :=
    .mkOfMulEqOne ⟨_, evalPlaces_mem_O _ h_int⟩ ⟨_, evalPlaces_mem_O _ (star_mem_Ô h_int)⟩
      (Subtype.ext h_inv)
  change (∀ v : P, v ≠ w → h.reduction x v = 1) ∧
      h.embedGL (inclGL (scalar n x)) = scalarFin n ν
  refine ⟨fun v hv ↦ ?_, eq_of_supportedOn (embedGL_mem_supportedOn _) ?_ ?_⟩
  · -- `P` contains no pair of conjugate places, so `v` is neither `w` nor its conjugate.
    have h_one : ν.1 v = 1 := h_supp v (by grind) (by grind [star_notMem])
    have h_residue : residueAt v (x : O (F := LocProd P)) = 1 :=
      (congrArg (IsLocalRing.residue (LocInt v.1)) (Subtype.ext h_one)).trans (map_one _)
    exact (residueEquiv v).map_eq_one_iff.2 h_residue
  · simp +contextual (disch := grind) [Units.ext_iff, h_supp]
  · intro v hv
    simp [x, embedGL, Units.ext_iff, atPlace_ofSplitPlaces _ _ ⟨v, hv⟩]

end

omit h [Fact N.Prime] in
/-- Let `P` hold one place of each conjugate pair above `N`, all unramified of degree one
(`IsSplitLevel P N`), and let the base change of `a` be unramified at every place of `P`. Let
`χ = a.spaceChar i` be this base change divided by the `i`-th power of the splitting character `υ`.
The character `detCharAt χ k: x ↦ χ (det x) |det x| ^ (-k / 2)` of the invertible matrices at `P` is
trivial on those that are invertible over the integers, which `inclGL` includes. -/
lemma detCharAt_inclGL [_h : IsSplitLevel P N] (a : AutChar E)
    (h_unr : ∀ w ∈ P, CharUnramifiedAt a.baseChange.finPart w) (i k : ℕ)
    (g : GL n (O (F := LocProd P))) : detCharAt (a.spaceChar i) k (inclGL g) = 1 := by
  -- The determinant is a unit at each place of `P`, where both characters in `spaceChar` are
  -- unramified.
  have h_unit : ∀ w : P, Valued.v ((g.val.det : LocProd P) w) = 1 :=
    isIntegralUnit_iff_v_eq_one.1 (isIntegralUnit_iff_isUnit.2 g.det.isUnit)
  have h_space (w : P) (u : (LocField w.1)ˣ) (hu : Valued.v u.val = 1) :
      (a.spaceChar i).finPart (locIdele w.1 u) = 1 := by
    simp [AutChar.spaceChar, h_unr w w.property u hu, charUnramifiedAt_upsilon w.1 u hu]
  ext
  simp [detCharAt, localChar, g.map_det, norm_locField_eq_q_zpow, h_unit, h_space]

section

omit [WeilData E]

omit h in
/-- Let `P` hold one place of each conjugate pair above the prime `N`, all unramified of degree one
(`IsSplitLevel P N`). The character `detCharAt χ k` is `g ↦ χ (det g) |det g| ^ (-k / 2)` over the
completions at `P`, and `h.diagN n S` is `diag (1, …, 1, N)` at `P ∩ S` and `1` at `P \ S`. For an
embedding `ι` of `ℂ` into `ℂ_[N]` and `k ≤ k'`, the `N`-adic size of `detCharAt χ k'` at this matrix
is at most that of `detCharAt χ k`, whatever the sizes of the two matrices. -/
lemma norm_detCharAt_diagN_anti [h : IsSplitLevel P N] {ι : ℂ →+* ℂ_[N]} {χ : HeckeChar E}
    {k k' : ℕ} (hk : k ≤ k') :
    ‖ι (detCharAt χ k' (h.diagN n S))‖ ≤ ‖ι (detCharAt χ k (h.diagN n' S))‖ := by
  classical
  -- The local determinant `d w` is `N` or `1`, of norm `N⁻¹` or `1`; the square root of this norm
  -- has `N`-adic size at least `1`, and it occurs with the exponent `-k`.
  let d (w : P) : (LocField w.1)ˣ := if ↑w ∈ S then .mk0 N NeZero.out else 1
  have hd_one_le (w : P) : 1 ≤ ‖ι √‖(d w).1‖‖ := by
    rw [← one_le_sq_iff₀ (by simp), ← norm_pow, ← map_pow]
    norm_cast
    by_cases hw : ↑w ∈ S
    · simp [d, hw, norm_locField_eq_q_zpow, h.q_eq, h.v_natCast, norm_p_eq_inv, NeZero.one_le,
        NeZero.ne]
    · simp [d, hw]
  -- In every rank the value is a product over `P` of local factors at the determinants `d w`.
  have h_norm {r : Type} [Fintype r] [DecidableEq r] (l : ℕ) :
      ‖ι (detCharAt χ l (h.diagN r S))‖ = ∏ w : P,
        ‖ι (χ.finPart (locIdele w.1 (d w)) : ℂ)‖ * (‖ι √‖(d w).1‖‖ ^ l)⁻¹ := by
    have h_det : (detCharAt χ l (h.diagN r S) : ℂ) =
        localChar P χ (-l) (MulEquiv.piUnits.symm d : (LocProd P)ˣ) := by
      simp [diagN, detCharAt, d]
    have h_component (w : P) : Units.map (Pi.evalMonoidHom (fun v : P ↦ LocField v.1) w)
        (MulEquiv.piUnits.symm d) = d w := rfl
    simp [h_det, localChar, h_component]
  rw [h_norm, h_norm]
  gcongr with w
  · simp
  · exact hd_one_le w

open scoped Classical in
/-- The matrix `diag (1, …, 1, N)` at all of `P` is the product of those at `P \ S` and at `S`. -/
lemma diagN_eq_sdiff_mul (S : Finset (FinPlace E)) : h.diagN n P = diagN n (P \ S) * diagN n S := by
  simp +contextual [diagN, ← map_mul, Pi.mul_def]

end

end IsSplitLevel

end AutomorphicForm

end
