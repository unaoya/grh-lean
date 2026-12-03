module

public import New.AutomorphicForm.FormSpaces.PrincipalHeckeActions
public import AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.LevelAlgebra
public import New.NumberTheory.Twists.TwistConductorPlaces
public import New.NumberTheory.Levels.LevelM.ChosenIdeles
public import New.YoungDiagram.Grids.TargetParameter
public import New.AutomorphicForm.Levels.TwistLevels
public import New.AutomorphicForm.Spaces.GradedLiftSpaces
public import New.AutomorphicForm.FormSpaces.PrincipalForms
public import AutomorphicTheory.ThetaLift.Weil.Seesaw
public import New.YoungDiagram.Indices.RowIndices
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.Residues
public import New.YoungDiagram.Indices.LiftRanks
public import New.AutomorphicForm.Levels.SourceLevel
public import New.AutomorphicForm.Levels.SourceForms
public import GaloisRepresentations.Selmer.GaloisRep.LocalGlobal.HeckeBaseChange
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import Representations.SchurModule.GLn.Branching.IntegralMap
public import AutomorphicTheory.Weil.DualPair.LevelModulus
public import New.AutomorphicForm.Levels.ChosenLevel
public import New.NumberTheory.Levels.LevelM.ChosenResidueGroupOrders
public import New.Setting.Sizes.ResidueCharacterOrder
public import New.NumberTheory.Levels.LevelN.SplitPrimeValuations
public import Foundations.LinearAlgebra.General.LinearAlgebra.BlockEmbeddings
public import GaloisRepresentations.Existence.Shimura.HeckeTower.HeckeData
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs
public import New.NumberTheory.Sizes.ArithmeticScaleBounds
public import New.Setting.Sizes.ScaleAndTowerBounds
public import New.NumberTheory.Twists.TameCharacters
public import New.NumberTheory.Levels.LevelM.ChosenPlaceFamily
public import Representations.FiniteGL.Shintani.LabelCharacters
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.SplitTameCharacters
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.MatrixReduction
public import Foundations.LinearAlgebra.General.LinearAlgebra.TensorChains
public import New.YoungDiagram.Weights.Weights
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.SquarefreeIdeles
public import AutomorphicTheory.AutomorphicForm.Spaces.GradedLattices
public import Representations.UnitaryGroups.Weil.Periods.Grading
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import Foundations.LinearAlgebra.Adelic.Unitary.NegativeSignCounts
public import NumberTheory.ClassField.HeckeCharacter.AlgebraicValues
public import AutomorphicTheory.Weil.DualPair.WeilAction
public import New.YoungDiagram.Grids.Parameters

/-!
# Simultaneous Hecke eigenspaces

An eigensystem assigns a scalar to each split Hecke operator away from the level. The eigenspaces
are independent and span the principal forms in finite dimension. A product indexed by separating
coordinates acts by an explicit scalar on each eigenspace.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace New

open Submodule MonoidAlgebra Representation Gf Module ComplexOrder

open scoped Classical in
/-- A finite list of coordinates separates one function from the other functions in the finite
set. The product of normalized differences is its indicator on this set. -/
lemma exists_separatingCoordinateProduct {I K : Type*} [Field K]
    (q : I → K) (F : Finset (I → K)) :
    ∃ coordinates : List ((I → K) × I), ∀ d ∈ insert q F,
      (coordinates.map (fun (e, x) ↦ (q x - e x)⁻¹ * (d x - e x))).prod =
        if d = q then 1 else 0 := by
  have h_list (F : Finset (I → K)) :
      ∃ coordinates : List ((I → K) × I),
        (∀ e x, (e, x) ∈ coordinates → q x ≠ e x) ∧
        ∀ e ∈ F, e ≠ q → ∃ x, (e, x) ∈ coordinates := by
    induction F using Finset.induction with
    | empty => exact ⟨[], by simp⟩
    | insert e F _ ih =>
      obtain ⟨coordinates, h_ne, h_cover⟩ := ih
      by_cases he : e = q
      · exact ⟨coordinates, h_ne, fun d hd hdq ↦ h_cover d
          ((Finset.mem_insert.mp hd).resolve_left (fun h ↦ hdq (h.trans he))) hdq⟩
      obtain ⟨x, hx⟩ := Function.ne_iff.1 (Ne.symm he)
      refine ⟨(e, x) :: coordinates, ?_, ?_⟩
      · intro d t ht
        rcases List.mem_cons.mp ht with h | h
        · cases h
          exact hx
        · exact h_ne d t h
      · intro d hd hdq
        rcases Finset.mem_insert.mp hd with rfl | hd
        · exact ⟨x, List.mem_cons_self ..⟩
        · obtain ⟨t, ht⟩ := h_cover d hd hdq
          exact ⟨t, List.mem_cons_of_mem _ ht⟩
  obtain ⟨coordinates, h_ne, h_cover⟩ := h_list F
  refine ⟨coordinates, fun d hd ↦ ?_⟩
  split_ifs with hdq
  · subst d
    have h_one : (coordinates.map (fun (e, x) ↦ (q x - e x)⁻¹ * (q x - e x))).prod = 1 := by
      apply List.prod_eq_one
      rintro _ h
      obtain ⟨⟨e, x⟩, hx, rfl⟩ := List.mem_map.mp h
      exact inv_mul_cancel₀ (sub_ne_zero.2 (h_ne e x hx))
    exact h_one
  · obtain ⟨x, hx⟩ := h_cover d ((Finset.mem_insert.mp hd).resolve_left hdq) hdq
    have h_zero : (0 : K) ∈
        coordinates.map (fun (e, t) ↦ (q t - e t)⁻¹ * (d t - e t)) :=
      List.mem_map.mpr ⟨(d, x), hx, by simp⟩
    exact List.prod_eq_zero h_zero

namespace Data

variable {P : Parameters} (D : Data P) {s : D.RowIndex → ℤˣ} (V : Space D.E D.RowIndex s)

/-- The part of the forms of principal level on `V` for the eigensystem `p`: the forms on which
each `D.heckeOperator (w, i)` acts by the scalar `p (w, i)`. -/
def eigenPart (p : FinPlace D.E × ℕ → ℂ) : Submodule ℂ (D.PrincipalForm V) :=
  ⨅ x : FinPlace D.E × ℕ, ((D.heckeOperator x).val V).eigenspace (p x)

/-- A principal form lies in `eigenPart V p` exactly when each Hecke operator at `x` acts on it
by the scalar `p x`. -/
lemma mem_eigenPart {p : FinPlace D.E × ℕ → ℂ} {y : D.PrincipalForm V} :
    y ∈ D.eigenPart V p ↔ ∀ x : FinPlace D.E × ℕ, (D.heckeOperator x).val V y = p x • y := by
  simp only [eigenPart, mem_iInf, End.mem_eigenspace_iff]

/-- Let `w` be a split place such that neither it nor its conjugate is a chosen place above the
level `M`, let `q` be the norm of `w` and `r` the number of elements of `D.RowIndex`, the rank of
`V`. A form `y` of principal level with Hecke eigensystem `p` is spherical at `w`, and for each
complex `X` the operator `∑_{i ≤ r} (-X)^i q^{i(i-1)/2} T_{w,i}`, the Hecke polynomial at `X`,
multiplies it by `∑_{i ≤ r} (-X)^i q^{i(i-1)/2} p (w, i)`. -/
lemma hasHeckePolynomial_of_mem_eigenPart {p : FinPlace D.E × ℕ → ℂ} {y : D.PrincipalForm V}
    {w : FinPlace D.E} (hy : y ∈ D.eigenPart V p) (hw : D.IsSplitOffLevel w) :
    HasHeckePolynomial (V.formRep (FormKernel.ofHC D.paramW s)) hw.isSplit
      (heckePolyEval D.RowIndex w fun i : ℕ ↦ p (w, i)) y.val :=
  hasHeckePolynomial_of_heckeSplit (D.principalForm_le_sphericalAt V hw y.prop) fun i ↦ by
    rw [← D.coe_heckeOperator_apply V hw, (D.mem_eigenPart V).1 hy, coe_smul]

/-- Let `T` be in the Hecke algebra, `T_x = D.heckeOperator x` for a pair `x = (w, i)`, and `a, b`
complex numbers. On a form `y` of principal level with eigensystem `d`, the operator
`a (T T_x - b T)` acts as `a (d x - b) T`. -/
lemma smul_mul_heckeOperator_sub_smul_apply {d : FinPlace D.E × ℕ → ℂ} {y : D.PrincipalForm V}
    (hy : y ∈ D.eigenPart V d) (T : D.heckeAlgebra) (x : FinPlace D.E × ℕ) (a b : ℂ) :
    (a • (T * D.heckeOperator x - b • T)).val V y = (a * (d x - b)) • T.val V y := by
  simp [(D.mem_eigenPart V).1 hy x, ← sub_smul, ← mul_smul]

/-- Multiply the normalized Hecke factors for a list of pairs of competing eigensystems and
coordinates. The former name `heckeProjection` referred to the projection onto `q` obtained
when the listed coordinates distinguish `q` from all competing eigensystems under
consideration. -/
noncomputable def heckeSeparatingProduct (q : FinPlace D.E × ℕ → ℂ)
    (coordinates : List ((FinPlace D.E × ℕ → ℂ) × (FinPlace D.E × ℕ))) : D.heckeAlgebra :=
  coordinates.foldr (fun (e, x) T ↦ (q x - e x)⁻¹ • (T * D.heckeOperator x - e x • T)) 1

/-- Prepending a coordinate multiplies the previous operator by its normalized factor. -/
lemma heckeSeparatingProduct_cons (q e : FinPlace D.E × ℕ → ℂ) (x : FinPlace D.E × ℕ)
    (coordinates : List ((FinPlace D.E × ℕ → ℂ) × (FinPlace D.E × ℕ))) :
    D.heckeSeparatingProduct q ((e, x) :: coordinates) =
      (q x - e x)⁻¹ • (D.heckeSeparatingProduct q coordinates * D.heckeOperator x -
        e x • D.heckeSeparatingProduct q coordinates) :=
  rfl

/-- On an eigenvector with system `d`, an arbitrary list of separating factors acts by the
product of their scalars `(q x - e x)⁻¹ * (d x - e x)`. -/
lemma heckeSeparatingProduct_apply_eigenPart {d : FinPlace D.E × ℕ → ℂ} {y : D.PrincipalForm V}
    (hy : y ∈ D.eigenPart V d) (q : FinPlace D.E × ℕ → ℂ)
    (coordinates : List ((FinPlace D.E × ℕ → ℂ) × (FinPlace D.E × ℕ))) :
    (D.heckeSeparatingProduct q coordinates).val V y =
      (coordinates.map (fun (e, x) ↦ (q x - e x)⁻¹ * (d x - e x))).prod • y := by
  induction coordinates with
  | nil => simp [heckeSeparatingProduct]
  | cons hx coordinates ih =>
    obtain ⟨e, x⟩ := hx
    rw [heckeSeparatingProduct_cons, D.smul_mul_heckeOperator_sub_smul_apply V hy, ih]
    simp only [List.map_cons, List.prod_cons, smul_smul]

open scoped Classical in
/-- For an eigensystem `q` and a finite set `F` of eigensystems, a list of separating coordinates
gives a Hecke operator that acts as the identity on the `q`-part of every `V` and as zero on the
`d`-part for every `d ∈ F` other than `q`. -/
lemma exists_heckeSeparatingProduct_coordinates (q : FinPlace D.E × ℕ → ℂ)
    (F : Finset (FinPlace D.E × ℕ → ℂ)) :
    ∃ coordinates : List ((FinPlace D.E × ℕ → ℂ) × (FinPlace D.E × ℕ)), ∀ d ∈ insert q F,
      ∀ {s : D.RowIndex → ℤˣ} {V : Space D.E D.RowIndex s}, ∀ y ∈ D.eigenPart V d,
        (D.heckeSeparatingProduct q coordinates).val V y = if d = q then y else 0 := by
  obtain ⟨coordinates, h_coordinates⟩ := exists_separatingCoordinateProduct q F
  refine ⟨coordinates, fun d hd s V y hy ↦ ?_⟩
  rw [D.heckeSeparatingProduct_apply_eigenPart V hy, h_coordinates d hd]
  split_ifs <;> simp

/-- The forms of principal level with eigensystem `p` are stable under the group algebra of
`D.chosenGL`. -/
lemma principalRep_mem_eigenPart {p : FinPlace D.E × ℕ → ℂ} {y : D.PrincipalForm V}
    (hy : y ∈ D.eigenPart V p) (x : ℂ[D.chosenGL]) :
    (D.principalRep V).asAlgebraHom x y ∈ D.eigenPart V p := by
  refine (D.mem_eigenPart V).2 fun z ↦ ?_
  rw [← End.mul_apply, (D.commute_heckeAlgebra_principalRep V _ x).eq, End.mul_apply,
    (D.mem_eigenPart V).1 hy z, map_smul]

/-- The simultaneous eigenspaces for distinct Hecke eigensystems are linearly independent. -/
lemma iSupIndep_eigenPart : iSupIndep (D.eigenPart V) :=
  iSupIndep.iInf _ fun x ↦ End.eigenspaces_iSupIndep ((D.heckeOperator x).val V)

/-- If the forms of principal level on `V` are finite-dimensional, only finitely many Hecke
eigensystems occur in a subspace `N`. -/
lemma finite_setOf_inf_eigenPart_ne_bot [Module.Finite ℂ (D.PrincipalForm V)]
    (N : Submodule ℂ (D.PrincipalForm V)) :
    {p : FinPlace D.E × ℕ → ℂ | N ⊓ D.eigenPart V p ≠ ⊥}.Finite :=
  finite_ne_bot_of_iSupIndep ((D.iSupIndep_eigenPart V).mono fun _ ↦ inf_le_right)

/-- The Rayleigh quotient `⟨y, T_x y⟩ / ⟨y, y⟩` of the Hecke operator `T_x`, with value
`0` for `y = 0`. The former name `heckeEigenvalue` referred to the value of this quotient
on a nonzero eigenvector. -/
noncomputable def heckeRayleighQuotient (y : D.PrincipalForm V) (x : FinPlace D.E × ℕ) : ℂ :=
  inner ℂ y ((D.heckeOperator x).val V y) / inner ℂ y y

/-- Let `y` be a form of principal level on `V` that is an eigenvector of the Hecke operator
`T_{w,i}` for every `i` and every split place `w` away from the level `M`. Then `y` lies in
`D.eigenPart V p` for the eigensystem given by the Hecke pairings. -/
lemma heckeRayleighQuotient_spec {y : D.PrincipalForm V}
    (hy : ∀ (w : FinPlace D.E) (hw : D.IsSplitOffLevel w) (i : ℕ), ∃ c : ℂ,
      heckeSplit (V.formRep (FormKernel.ofHC D.paramW s)) hw.isSplit i y = c • y.val) :
    y ∈ D.eigenPart V (D.heckeRayleighQuotient V y) := by
  have h_eigen (x : FinPlace D.E × ℕ) : ∃ c : ℂ, (D.heckeOperator x).val V y = c • y := by
    obtain ⟨w, i⟩ := x
    by_cases hw : D.IsSplitOffLevel w
    · obtain ⟨c, hc⟩ := hy w hw i
      exact ⟨c, Subtype.ext (by rw [D.coe_heckeOperator_apply V hw, hc, coe_smul])⟩
    · exact ⟨0, by simp [D.heckeOperator_eq_zero_of_not_splitOffLevel (w, i) hw]⟩
  refine (D.mem_eigenPart V).2 fun x ↦ ?_
  by_cases h_zero : y = 0
  · simp [h_zero]
  · obtain ⟨c, hc⟩ := h_eigen x
    have h_value : D.heckeRayleighQuotient V y x = c := by
      rw [heckeRayleighQuotient, hc, inner_smul_right,
        mul_div_cancel_right₀ _ (inner_self_ne_zero.2 h_zero)]
    rwa [h_value]

/-- Let `D` be admissible data with CM field `E = D.E`, and `V` a hermitian space over `E` with
signs `s` at the infinite places. An eigensystem `p` assigns a complex number `p (w, i)` to each
finite place `w` of `E` and natural number `i`, and `D.eigenPart V p` consists of the forms of
principal level on `V` on which each `D.heckeOperator (w, i)` acts by `p (w, i)`. If the forms of
principal level on `V` are finite-dimensional, they are the sum of these parts over all `p`. -/
lemma iSup_eigenPart_eq_top (D : Data P) {s : D.RowIndex → ℤˣ} (V : Space D.E D.RowIndex s)
    [Module.Finite ℂ (D.PrincipalForm V)] :
    ⨆ p : FinPlace D.E × ℕ → ℂ, D.eigenPart V p = ⊤ := by
  -- By the spectral theorem for the commuting normal operators `T_{w,i}`, the forms of principal
  -- level lie in the span of their joint eigenvectors.
  let ρ := V.formRep (typeKernel D.paramW s)
  let I : Type := {w : FinPlace D.E // D.IsSplitOffLevel w} × ℕ
  have h_unitary : IsUnitary ρ (innerₛₗ ℂ) := ⟨fun z hz ↦ by simp [hz], V.inner_formRep⟩
  have h_span : D.PrincipalForm V ≤ span ℂ {z | z ∈ D.PrincipalForm V ∧
      ∃ c : I → ℂ, ∀ x : I, heckeSplit ρ x.1.prop.isSplit x.2 z = c x • z} :=
    h_unitary.le_span_hecke_eigenvectors (fun w hw ↦ ⟨hw.isSplit, hw.star⟩)
      (fun w hw ↦ D.principalForm_le_sphericalAt V hw)
      fun w hw i z hz ↦ D.heckeSplit_mem_principalForm V hw i hz
  rw [eq_top_iff, ← map_le_map_iff_of_injective (D.PrincipalForm V).injective_subtype,
    map_subtype_top]
  refine h_span.trans (span_le.2 ?_)
  -- Each joint eigenvector `z` lies in the part of some eigensystem.
  rintro z ⟨hz, c, hc⟩
  have hp := D.heckeRayleighQuotient_spec V (y := ⟨z, hz⟩)
    fun w hw i ↦ ⟨c (⟨w, hw⟩, i), hc (⟨w, hw⟩, i)⟩
  exact mem_map_of_mem (mem_iSup_of_mem _ hp)

end Data

end New

end
