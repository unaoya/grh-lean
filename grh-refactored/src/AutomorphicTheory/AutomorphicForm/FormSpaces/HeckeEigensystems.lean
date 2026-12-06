module

public import AutomorphicTheory.AutomorphicForm.General.ChosenPlaceLevel
public import AutomorphicTheory.AutomorphicForm.General.SphericalHeckeAtSplitPlace
public import AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.LevelAlgebra
public import AutomorphicTheory.ThetaLift.Weil.Seesaw
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.LevelGenerator
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ResidueTranslations
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import Representations.SchurModule.GLn.Branching.IntegralMap
public import AutomorphicTheory.Weil.DualPair.LevelModulus
public import Foundations.LinearAlgebra.General.LinearAlgebra.BlockEmbeddings
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs
public import Representations.FiniteGL.Shintani.LabelCharacters
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.SplitTameCharacters
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.MatrixReduction
public import Foundations.LinearAlgebra.General.LinearAlgebra.TensorChains
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.SquarefreeIdeles
public import AutomorphicTheory.AutomorphicForm.Spaces.GradedLattices
public import Representations.UnitaryGroups.Weil.Periods.Grading
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import Foundations.LinearAlgebra.Adelic.Unitary.NegativeSignCounts
public import NumberTheory.ClassField.HeckeCharacter.AlgebraicValues
public import AutomorphicTheory.Weil.DualPair.WeilAction

/-!
# Simultaneous Hecke eigenspaces

An eigensystem assigns a scalar to each split Hecke operator away from the level. The eigenspaces
are independent and span the principal forms in finite dimension. A product indexed by separating
coordinates acts by an explicit scalar on each eigenspace.

| Notation | Meaning |
|---|---|
| `u` | Family of chosen finite places |
| `l` | Archimedean weight |
| `V` | Hermitian space carrying the principal forms |
| `p` | Eigenvalue at each pair of a place and a Hecke index |
| `ρ₀` | Action of the product of residue groups at the chosen places |
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section


noncomputable section

namespace AutomorphicForm

open Submodule Module ComplexOrder

/-- A simultaneous eigenvector at the split places away from the level has
the Rayleigh quotients as its eigenvalues for the operators at the chosen level. -/
private lemma heckeOperatorAtChosenLevel_apply_eq_rayleigh_smul
    {E n J : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {s : n → ℤˣ} (u : J → FinPlace E) (l : NumberField.InfinitePlace E → n → ℤ)
    (V : Space E n s) (y : V.levelFormSubmodule (typeKernel l s) (levelOf u ⊥) 1)
    (hy : ∀ (w : FinPlace E) (hw : IsSplitOffLevel (Set.range u) w) (i : ℕ), ∃ c : ℂ,
      heckeSplit (V.formRep (typeKernel l s)) hw.isSplit i y = c • y.val)
    (x : FinPlace E × ℕ) :
    (heckeOperatorAtChosenLevel u l x).val V y =
      (inner ℂ y ((heckeOperatorAtChosenLevel u l x).val V y) / inner ℂ y y) • y := by
  by_cases h_zero : y = 0
  · simp [h_zero]
  obtain ⟨w, i⟩ := x
  by_cases hw : IsSplitOffLevel (Set.range u) w
  · obtain ⟨c, hc⟩ := hy w hw i
    have h_eigen : (heckeOperatorAtChosenLevel u l (w, i)).val V y = c • y :=
      Subtype.ext (by rw [coe_heckeOperatorAtChosenLevel_apply u l V hw, hc, coe_smul])
    rw [h_eigen, inner_smul_right, mul_div_cancel_right₀ _ (inner_self_ne_zero.2 h_zero)]
  · simp [heckeOperatorAtChosenLevel_eq_zero_of_not_splitOffLevel u l (w, i) hw]

/-- The principal level space is spanned by the simultaneous eigenspaces
of the Hecke operators at the chosen level. -/
theorem iSup_iInf_eigenspace_heckeOperatorAtChosenLevel_eq_top
    {E n J : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {s : n → ℤˣ} (u : J → FinPlace E) (l : NumberField.InfinitePlace E → n → ℤ) (V : Space E n s)
    [h_dim : Module.Finite ℂ (V.levelFormSubmodule (typeKernel l s) (levelOf u ⊥) 1)] :
    ⨆ q : FinPlace E × ℕ → ℂ,
        (⨅ x : FinPlace E × ℕ, ((heckeOperatorAtChosenLevel u l x).val V).eigenspace (q x)) = ⊤ := by
  let W := V.levelFormSubmodule (typeKernel l s) (levelOf u ⊥) 1
  let ρ := V.formRep (typeKernel l s)
  let I : Type := {w : FinPlace E // IsSplitOffLevel (Set.range u) w} × ℕ
  have h_unitary : IsUnitary ρ (innerₛₗ ℂ) := ⟨fun z hz ↦ by simp [hz], V.inner_formRep⟩
  have h_span : W ≤ span ℂ {z | z ∈ W ∧
      ∃ c : I → ℂ, ∀ x : I, heckeSplit ρ x.1.prop.isSplit x.2 z = c x • z} :=
    h_unitary.le_span_hecke_eigenvectors (fun w hw ↦ ⟨hw.isSplit, hw.star⟩)
      (fun w hw ↦ levelSpace_anti (maxCompactAt_le_levelOf hw.notMem_conjClosure))
      fun w hw i z hz ↦
        heckeSplit_mem_levelSpace hw.isSplit i
          (levelSpace_anti (maxCompactAt_le_levelOf hw.notMem_conjClosure) hz)
          levelOf_le_stdLevel hz
  rw [eq_top_iff, ← map_le_map_iff_of_injective W.injective_subtype, map_subtype_top]
  refine h_span.trans (span_le.2 ?_)
  rintro z ⟨hz, c, hc⟩
  let y : W := ⟨z, hz⟩
  let q x := inner ℂ y ((heckeOperatorAtChosenLevel u l x).val V y) / inner ℂ y y
  let eigenSpace (d : FinPlace E × ℕ → ℂ) :=
    ⨅ x : FinPlace E × ℕ, ((heckeOperatorAtChosenLevel u l x).val V).eigenspace (d x)
  have hq : y ∈ eigenSpace q := by
    refine (mem_iInf _).2 fun x ↦ End.mem_eigenspace_iff.2 ?_
    exact heckeOperatorAtChosenLevel_apply_eq_rayleigh_smul u l V y
      (fun w hw i ↦ ⟨c (⟨w, hw⟩, i), hc (⟨w, hw⟩, i)⟩) x
  exact mem_map_of_mem (mem_iSup_of_mem (p := eigenSpace) q hq)

/-- A simultaneous eigenvector for the Hecke operators at principal level
evaluates the Hecke polynomial at each split place away from the level. -/
lemma hasHeckePolynomial_of_mem_iInf_eigenspace_heckeOperatorAtChosenLevel
    {E n J : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {s : n → ℤˣ} (u : J → FinPlace E) (l : NumberField.InfinitePlace E → n → ℤ)
    (V : Space E n s) {p : FinPlace E × ℕ → ℂ}
    {y : V.levelFormSubmodule (typeKernel l s) (levelOf u ⊥) 1} {w : FinPlace E}
    (hy : y ∈ ⨅ x : FinPlace E × ℕ, ((heckeOperatorAtChosenLevel u l x).val V).eigenspace (p x))
    (hw : IsSplitOffLevel (Set.range u) w) :
    HasHeckePolynomial (V.formRep (typeKernel l s)) hw.isSplit
      (heckePolyEval n w fun i : ℕ ↦ p (w, i)) y.val := by
  refine hasHeckePolynomial_of_heckeSplit
    (levelSpace_anti (maxCompactAt_le_levelOf hw.notMem_conjClosure) y.prop) fun i ↦ ?_
  have h_eigen := End.mem_eigenspace_iff.1 ((mem_iInf _).1 hy (w, i))
  rw [← coe_heckeOperatorAtChosenLevel_apply u l V hw, h_eigen, coe_smul]

/-- Multiplying a Hecke operator by an affine factor of one of the chosen
operators acts on a simultaneous eigenvector by the corresponding scalar factor. -/
private lemma smul_mul_heckeOperatorAtChosenLevel_sub_smul_apply_of_mem_iInf_eigenspace
    {E n J : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {s : n → ℤˣ} (u : J → FinPlace E) (l : NumberField.InfinitePlace E → n → ℤ)
    (V : Space E n s) {d : FinPlace E × ℕ → ℂ}
    {y : V.levelFormSubmodule (typeKernel l s) (levelOf u ⊥) 1}
    (hy : y ∈ ⨅ x : FinPlace E × ℕ, ((heckeOperatorAtChosenLevel u l x).val V).eigenspace (d x))
    (T : (sphericalHeckeActionOnForms (Gf.trivialOn n (Set.range u)) (levelOf u ⊥) l).range)
    (x : FinPlace E × ℕ) (a b : ℂ) :
    let Tₓ := heckeOperatorAtChosenLevel u l x
    (a • (T * Tₓ - b • T)).val V y = (a * (d x - b)) • T.val V y := by
  intro Tₓ
  have h_eigen : Tₓ.val V y = d x • y := End.mem_eigenspace_iff.1 ((mem_iInf _).1 hy x)
  simp [h_eigen, ← sub_smul, ← mul_smul]

/-- Only finitely many simultaneous eigenspaces meet a given submodule
nontrivially in a finite-dimensional space. -/
lemma finite_setOf_inf_iInf_eigenspace_ne_bot {K I M : Type*} [Field K]
    [AddCommGroup M] [Module K M] [Module.Finite K M]
    (T : I → End K M) (N : Submodule K M) :
    {d : I → K | N ⊓ (⨅ x : I, (T x).eigenspace (d x)) ≠ ⊥}.Finite := by
  have h_indep : iSupIndep (fun d : I → K ↦ ⨅ x : I, (T x).eigenspace (d x)) :=
    iSupIndep.iInf _ fun x ↦ (T x).eigenspaces_iSupIndep
  exact finite_ne_bot_of_iSupIndep (h_indep.mono fun _ ↦ inf_le_right)

/-- A list of normalized separating factors acts on a simultaneous eigenvector
by the product of the corresponding scalar factors. -/
private lemma heckeSeparatingProduct_apply_of_mem_iInf_eigenspace
    {E n J : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {s : n → ℤˣ} (u : J → FinPlace E) (l : NumberField.InfinitePlace E → n → ℤ)
    (V : Space E n s) {d : FinPlace E × ℕ → ℂ}
    {y : V.levelFormSubmodule (typeKernel l s) (levelOf u ⊥) 1}
    (hy : y ∈ ⨅ x : FinPlace E × ℕ, ((heckeOperatorAtChosenLevel u l x).val V).eigenspace (d x))
    (q : FinPlace E × ℕ → ℂ) (coordinates : List ((FinPlace E × ℕ → ℂ) × (FinPlace E × ℕ))) :
    let T := coordinates.foldr (fun (e, x) T ↦
      (q x - e x)⁻¹ • (T * heckeOperatorAtChosenLevel u l x - e x • T)) 1
    T.val V y = (coordinates.map (fun (e, x) ↦ (q x - e x)⁻¹ * (d x - e x))).prod • y := by
  induction coordinates with
  | nil => simp
  | cons ex coordinates ih =>
    obtain ⟨e, x⟩ := ex
    simp only [List.foldr_cons]
    rw [smul_mul_heckeOperatorAtChosenLevel_sub_smul_apply_of_mem_iInf_eigenspace u l V hy, ih]
    simp only [List.map_cons, List.prod_cons, smul_smul]

end AutomorphicForm

namespace AutomorphicForm

open Submodule MonoidAlgebra Representation Gf Module ComplexOrder

open scoped Classical in
/-- A finite list of coordinates separates one function from the other functions in the finite
set. The product of normalized differences is its indicator on this set. -/
private lemma exists_separatingCoordinateProduct {I K : Type*} [Field K]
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

end AutomorphicForm

namespace AutomorphicForm

open Module Submodule

open scoped Classical in
/-- A finite set of eigensystems admits a common separating Hecke product
for every signature and hermitian space at the chosen level. -/
lemma exists_heckeSeparatingProduct_coordinates_atChosenLevel
    {E n J : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    (u : J → FinPlace E) (l : NumberField.InfinitePlace E → n → ℤ)
    (q : FinPlace E × ℕ → ℂ) (F : Finset (FinPlace E × ℕ → ℂ)) :
    ∃ coordinates : List ((FinPlace E × ℕ → ℂ) × (FinPlace E × ℕ)),
      let T := coordinates.foldr (fun (e, x) T ↦
        (q x - e x)⁻¹ • (T * heckeOperatorAtChosenLevel u l x - e x • T)) 1
      ∀ d ∈ insert q F, ∀ {s : n → ℤˣ} {V : Space E n s},
        ∀ y : V.levelFormSubmodule (typeKernel l s) (levelOf u ⊥) 1,
          y ∈ (⨅ x : FinPlace E × ℕ, ((heckeOperatorAtChosenLevel u l x).val V).eigenspace (d x)) →
          T.val V y = if d = q then y else 0 := by
  obtain ⟨coordinates, h_coordinates⟩ := AutomorphicForm.exists_separatingCoordinateProduct q F
  refine ⟨coordinates, ?_⟩
  intro T d hd s V y hy
  rw [heckeSeparatingProduct_apply_of_mem_iInf_eigenspace u l V hy q coordinates, h_coordinates d hd]
  split_ifs <;> simp

open MonoidAlgebra Representation Gf in
/-- `ρ₀.asAlgebraHom x y ∈ ⨅ z, (T z).eigenspace (p z)` for a simultaneous
eigenform `y`, where `ρ₀` acts by the chosen-place residue groups and `T z` is the Hecke operator. -/
lemma levelRep_bot_apply_mem_iInf_eigenspace_heckeOperatorAtChosenLevel
    {E n J : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Finite J]
    {s : n → ℤˣ} (u : J → FinPlace E) [IsConjApart u]
    (l : NumberField.InfinitePlace E → n → ℤ) (V : Space E n s)
    {p : FinPlace E × ℕ → ℂ} {y : V.levelFormSubmodule (typeKernel l s) (levelOf u ⊥) 1}
    (hy : y ∈ ⨅ z, ((heckeOperatorAtChosenLevel u l z).val V).eigenspace (p z))
    (x : ℂ[∀ j : J, GL n (ResField (u j))]) :
    let ρ₀ := levelRep (V.formRep (typeKernel l s))
      (1 : (⊥ : Subgroup (∀ j : J, GL n (ResField (u j)))) →* ℂ)
      (MonoidHom.id (∀ j : J, GL n (ResField (u j)))) (by simp)
    ρ₀.asAlgebraHom x y ∈ ⨅ z, ((heckeOperatorAtChosenLevel u l z).val V).eigenspace (p z) := by
  intro ρ₀
  refine (mem_iInf _).2 fun z ↦ ?_
  have h_comm := commute_sphericalHeckeActionOnForms_levelRep_bot
    u l (heckeOperatorAtChosenLevel u l z) V x
  exact End.mapsTo_genEigenspace_of_comm h_comm (p z) 1 ((mem_iInf _).1 hy z)

end AutomorphicForm

end
