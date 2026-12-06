module

public import KeyTheorems.ChainVolume.ChainDeterminants.RestrictedRallisOperators
public import AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.LineStabiliser
public import AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.DoubleCosetLevelAction
public import AutomorphicTheory.Weil.YoungDiagram.Grids.DescentCentres
public import MainProof.Data.GridCentres
public import New.LowerBound.NormalizedChainVolume.IndexCounts
public import MainProof.Data.PrincipalForms
public import MainProof.Data.TwistLevelPlaces
public import New.AutomorphicForm.Spaces.GradedLiftSpaces
public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair
public import AutomorphicTheory.ThetaLift.SingleLifts.SignedBlockDescentPair
public import AutomorphicTheory.ThetaLift.SingleLifts.DescentPairOfData
public import Representations.SchurModule.YoungDiagram.Weights.Weights
public import AutomorphicTheory.AutomorphicForm.General.TraceTupleIdempotent
public import Foundations.LinearAlgebra.TraceEigenspaceProjection
public import AutomorphicTheory.AutomorphicForm.General.ChosenPlaceLevel
public import AutomorphicTheory.AutomorphicForm.General.SphericalHeckeAction
public import AutomorphicTheory.AutomorphicForm.General.SphericalHeckeAtSplitPlace
public import AutomorphicTheory.AutomorphicForm.FormSpaces.PrincipalHeckeActions
public import AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.LevelAlgebra
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenIdeles
public import NumberTheory.NumberFields.Adelic.Adeles.Modulus
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceIdeal
public import MainProof.Data.ChosenResidueGroupOrders
public import AutomorphicTheory.ThetaLift.Kernels.ArithmeticScaleBounds
public import MainProof.Data.Size
public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceFamily
public import New.NumberTheory.Levels.LevelM.ChosenPlaces
public import MainProof.Data.TargetParameter
public import AutomorphicTheory.ThetaLift.Weil.Seesaw
public import MainProof.Data.RowIndices
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.Residues
public import MainProof.Data.LiftRanks
public import MainProof.Data.SourceLevel
public import MainProof.Data.SourceFormSpace
public import GaloisRepresentations.Selmer.GaloisRep.LocalGlobal.HeckeBaseChange
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import Representations.SchurModule.GLn.Branching.IntegralMap
public import AutomorphicTheory.Weil.DualPair.LevelModulus
public import MainProof.Data.ChosenLevel
public import New.Setting.Sizes.ResidueCharacterOrder
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.SplitPrimeValuations
public import NumberTheory.CyclotomicTower.NumberTheory.Field.SplitPrimePlaces
public import Foundations.LinearAlgebra.General.LinearAlgebra.BlockEmbeddings
public import GaloisRepresentations.Existence.Shimura.HeckeTower.HeckeData
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs
public import New.Setting.Sizes.ScaleAndTowerBounds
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
public import New.LowerBound.SpanningAuxiliaryForms.Parameters
public import AutomorphicTheory.AutomorphicForm.FormSpaces.HeckeEigensystems
public import AutomorphicTheory.AutomorphicForm.FormSpaces.GoodFormMultiplicities
public import AutomorphicTheory.ThetaLift.SingleLifts.AdjointThetaLift
public import AutomorphicTheory.ThetaLift.Chains.LiftChains
public import AutomorphicTheory.ThetaLift.Chains.AdmissibleTranslateCombinations
public import Foundations.LinearAlgebra.General.LinearAlgebra.EndomorphismSeries

/-!
# Equality of Hecke multiplicities

The determinant comparison identifies multiplicities on the source and the target of the lift.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open PoincareMap

namespace UnitaryGroups.Gf

/-- The standard level inside the off-level group. Formerly
`New.Data.pairingLevel`. -/
noncomputable def pairingLevel
    {E n : Type*} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    (S : Set (FinPlace E)) : Subgroup (Gf.trivialOn n S) :=
  (stdLevel E n).subgroupOf (Gf.trivialOn n S)

/-- The stabilizer in the standard off-level group of the right coset
translated by `g`. Formerly `New.Data.pairingStabilizer`. -/
noncomputable def pairingStabilizer
    {E n : Type*} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {S : Set (FinPlace E)} (g : Gf.trivialOn n S) : Subgroup (pairingLevel (n := n) S) :=
  ((pairingLevel (n := n) S).comap (MulAut.conj g⁻¹).toMonoidHom).subgroupOf (pairingLevel (n := n) S)

/-- The standard level inside the subgroup of finite points trivial at `S` is compact. Formerly
`New.Data.isCompact_stdLevel_subgroupOf_trivialOn`. -/
private lemma isCompact_stdLevel_subgroupOf_trivialOn
    {E n : Type*} [Field E] [CMType E] [Fintype n] [DecidableEq n] (S : Set (FinPlace E)) :
    IsCompact ((stdLevel E n).subgroupOf (trivialOn n S) : Set (trivialOn n S)) := by
  have h_eq : (trivialOn n S : Set (Gf E n)) =
      ⋂ w ∈ S, {k | k.atPlace w = 1} := Set.ext fun k ↦ by
        simp [mem_trivialOn]
  have h_closed : IsClosed (trivialOn n S : Set (Gf E n)) := by
    rw [h_eq]
    exact isClosed_biInter fun w _ ↦ isClosed_eq (continuous_atPlace w) continuous_const
  exact h_closed.isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_stdLevel

/-- The finite cosets in the average of translates. Formerly
`New.Data.pairingCosetFintype`. -/
@[instance_reducible] noncomputable def pairingCosetFintype
    {E n : Type*} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {S : Set (FinPlace E)} (g : Gf.trivialOn n S) :
    Fintype (pairingLevel (n := n) S ⧸ pairingStabilizer g) :=
  let offLevel := Gf.trivialOn n S
  let K := pairingLevel (n := n) S
  have h_compact : IsCompact (K : Set offLevel) := by
    exact isCompact_stdLevel_subgroupOf_trivialOn S
  have h_open : IsOpen (K.comap (MulAut.conj g⁻¹).toMonoidHom : Set offLevel) :=
    (IsTopologicalGroup.continuous_conj g⁻¹).isOpen_preimage _
      (isOpen_stdLevel.preimage continuous_subtype_val)
  (pairingStabilizer g).fintypeOfIndexNeZero (h_compact.relIndex_ne_zero h_open)

end UnitaryGroups.Gf

namespace AutomorphicForm

open Module Submodule LinearMap Gf MonoidAlgebra Representation

/-- The Hecke operator averaging the translates over the finite cosets
of the stabilizer in the standard off-level group. Formerly
`New.Data.translatePairingOperator`. -/
noncomputable def translatePairingOperator
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {S : Set (FinPlace E)} (J : Subgroup (Gf E n)) (l : NumberField.InfinitePlace E → n → ℤ)
    (h_J : J ≤ stdLevel E n) (h_fixedLevel : stdLevel E n ⊓ Gf.trivialOn n S ≤ J)
    {γ : Gf E n} (hγ : γ ∈ Gf.trivialOn n S) :
    (sphericalHeckeActionOnForms (Gf.trivialOn n S) J l).range :=
  let offLevel := Gf.trivialOn n S
  let g : offLevel := ⟨γ, hγ⟩
  let K := Gf.pairingLevel (n := n) S
  letI := Gf.pairingCosetFintype g
  (Fintype.card (K ⧸ Gf.pairingStabilizer g) : ℂ)⁻¹ •
    (sphericalHeckeActionOnForms offLevel J l).rangeRestrict
      ⟨doubleCosetSum K g,
        mapDomain_mem_universalLevelAlgebra h_J h_fixedLevel
          (doubleCosetSum_mem_universalLevelAlgebra K
            (by exact Gf.isCompact_stdLevel_subgroupOf_trivialOn S)
            (isOpen_stdLevel.preimage continuous_subtype_val) g)⟩

/-- The matrix coefficient of the average is the matrix coefficient of
the translate. Formerly `New.Data.translatePairingOperator_spec`. -/
private lemma translatePairingOperator_spec
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {S : Set (FinPlace E)} (J : Subgroup (Gf E n)) (l : NumberField.InfinitePlace E → n → ℤ)
    (h_J : J ≤ stdLevel E n) (h_fixedLevel : stdLevel E n ⊓ Gf.trivialOn n S ≤ J)
    {γ : Gf E n} (hγ : γ ∈ Gf.trivialOn n S) :
    let p := translatePairingOperator J l h_J h_fixedLevel hγ
    ∀ {s : n → ℤˣ} (W : Space E n s) (z y : W.levelFormSubmodule (typeKernel l s) J 1),
      inner ℂ z (p.val W y) = inner ℂ z.val (W.formRep (typeKernel l s) γ y) := by
  -- The operator is the mean of the translations by `k γ` over the cosets `k H` in
  -- `K = K₀ ∩ G^M`. The group `H = K ∩ γ K γ⁻¹` is open in the compact group `K`.
  let offLevel := Gf.trivialOn n S
  let g : offLevel := ⟨γ, hγ⟩
  let K := Gf.pairingLevel (n := n) S
  let H := Gf.pairingStabilizer g
  let h_fin := Gf.pairingCosetFintype g
  let a := doubleCosetSum K g
  have hK_compact : IsCompact (K : Set offLevel) :=
    Gf.isCompact_stdLevel_subgroupOf_trivialOn S
  have hK_open : IsOpen (K : Set offLevel) := isOpen_stdLevel.preimage continuous_subtype_val
  have ha : a ∈ sphericalAlgebraAtLevel offLevel J :=
    mapDomain_mem_universalLevelAlgebra h_J h_fixedLevel
      (doubleCosetSum_mem_universalLevelAlgebra K hK_compact hK_open g)
  let p :=
    (sphericalHeckeActionOnForms offLevel J l).rangeRestrict ⟨a, ha⟩
  have hp {s : n → ℤˣ} (V : Space E n s) (y : V.levelFormSubmodule (typeKernel l s) J 1) :
      (p.val V y).val =
        (V.formRep (typeKernel l s)).asAlgebraHom (mapDomain offLevel.subtype a) y :=
    AutomorphicForm.coe_sphericalHeckeActionOnForms_apply
      offLevel J l ⟨a, ha⟩ V y
  dsimp only
  refine fun {s} W z y ↦ ?_
  let π := W.formRep (typeKernel l s)
  let ambientLevel : Subgroup (Gf E n) := stdLevel E n ⊓ offLevel
  let r (q : K ⧸ H) : Gf E n := q.out.val.val * γ
  have h_mem (q : K ⧸ H) (_ : q ∈ Finset.univ) : r q ∈ DoubleCoset.doubleCoset γ ambientLevel ambientLevel :=
    DoubleCoset.mem_doubleCoset.2 ⟨q.out.val.val, ⟨q.out.prop, q.out.val.prop⟩, 1, ambientLevel.one_mem, by simp [r]⟩
  have h_fixed (x : W.levelFormSubmodule (typeKernel l s) J 1) : x.val ∈ levelSpace π ambientLevel :=
    mem_levelSpace_iff_forall_apply_eq.2 fun k hk ↦
      mem_levelSpace_iff_forall_apply_eq.1 x.prop k (h_fixedLevel hk)
  have h_act : Representation.asAlgebraHom (π.comp offLevel.subtype) a y.val =
      ∑ q : K ⧸ H, π (r q) y.val := by
    let ρ := π.comp offLevel.subtype
    let rep (q : K ⧸ H) : offLevel := q.out.val * g
    have hy : y.val ∈ levelSpace ρ K := mem_levelSpace_iff_forall_apply_eq.2 fun k hk ↦
      mem_levelSpace_iff_forall_apply_eq.1 (h_fixed y) k.val ⟨hk, k.prop⟩
    have h_rep_mem (q : K ⧸ H) (_ : q ∈ Finset.univ) : rep q ∈ DoubleCoset.doubleCoset g K K :=
      DoubleCoset.mem_doubleCoset.2 ⟨q.out.val, q.out.prop, 1, K.one_mem, by simp [rep]⟩
    have h_rep_inj (q : K ⧸ H) (_ : q ∈ Finset.univ) (q' : K ⧸ H) (_ : q' ∈ Finset.univ)
        (h : (rep q)⁻¹ * rep q' ∈ K) : q = q' := by
      rw [← q.out_eq', ← q'.out_eq']
      refine QuotientGroup.eq.2 ?_
      simpa [rep, H, Gf.pairingStabilizer, Subgroup.mem_subgroupOf, mul_assoc] using h
    have h_rep_cover (k : offLevel) (hk : k ∈ K) :
        ∃ q ∈ (Finset.univ : Finset (K ⧸ H)), (rep q)⁻¹ * (k * g) ∈ K := by
      let l : K := ⟨k, hk⟩
      let q : K ⧸ H := l
      refine ⟨q, Finset.mem_univ _, ?_⟩
      have h : q.out⁻¹ * l ∈ H := QuotientGroup.eq.1 q.out_eq'
      simpa [rep, H, Gf.pairingStabilizer, Subgroup.mem_subgroupOf, l, mul_assoc] using h
    let : CompactSpace K := isCompact_iff_compactSpace.1 hK_compact
    have h_hecke := NumberFields.isHeckeFunction_doubleCoset (A := ℂ) (K := K) hK_open g
    calc
      _ = heckeCoset ρ K g y.val :=
        LinearMap.congr_fun (asAlgebraHom_doubleCosetSum (ρ := ρ) h_hecke.1) y.val
      _ = ∑ q : K ⧸ H, ρ (rep q) y.val :=
        heckeCoset_eq_sum (s := Finset.univ) (r := rep) hy h_rep_mem h_rep_inj h_rep_cover
      _ = _ := rfl
  have h_pair := AutomorphicForm.inner_sum_of_mem_doubleCoset
    (fun k x y ↦ W.inner_formRep k x y) (h_fixed y) (h_fixed z) h_mem
  have h_sum : inner ℂ z (p.val W y) = h_fin.card * inner ℂ z.val (π γ y) := by
    rw [coe_inner, hp, asAlgebraHom_mapDomain, h_act]
    simpa [r, g, π, K, H, h_fin, inner_sum, inner_conj_symm, nsmul_eq_mul] using
      congrArg (starRingEnd ℂ) h_pair
  change inner ℂ z ((h_fin.card : ℂ)⁻¹ • (p.val W y)) = inner ℂ z.val (π γ y)
  rw [inner_smul_right, h_sum, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

end AutomorphicForm

namespace ThetaLift.SiegelWeil

open AutomorphicForm NumberField Module LinearMap Gf

/-- The number of residue matrices between the two factors. Formerly
`New.Data.rallisResidueMatrixCount`. -/
noncomputable def rallisResidueMatrixCount {E : Type} [Field E] [CMType E]
    (m n : Type) [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (modulus : Modulus E) : ℕ :=
  Fintype.card (m × n → modulus.ResidueRing)

/-- The vacuum coefficient divided by the number of residue matrices.
Formerly `New.Data.rallisTermCoefficient`. -/
noncomputable def rallisTermCoefficient
    {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
    (m : Type) [Fintype m] [DecidableEq m] (modulus : Modulus E) (χ : AutChar E)
    (i : Gf E n ⧸ localLevel n modulus.places.conjClosureᶜ) : ℂ :=
  vacuumCoeff (Fintype.card m) χ (cosetRep i : Gf E n) / rallisResidueMatrixCount m n modulus

/-- The chosen Rallis representative is trivial at any set of places
contained in the support of its modulus. Formerly `New.Data.rallisCosetRep_mem`. -/
private lemma rallisCosetRep_mem
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    (modulus : Modulus E) {S : Set (FinPlace E)} (hS : S ⊆ modulus.places)
    (i : Gf E n ⧸ localLevel n modulus.places.conjClosureᶜ) :
    (SiegelWeil.cosetRep i : Gf E n) ∈ Gf.trivialOn n S := by
  exact mem_trivialOn.2 fun w hw ↦ by
    simp [mem_supportedOn.1 (cosetRep i).prop, hS hw]

/-- The translate weighted by the normalized vacuum coefficient. Formerly
`New.Data.rallisTermOperator`. -/
noncomputable def rallisTermOperator
    {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
    (m : Type) [Fintype m] [DecidableEq m] (modulus : Modulus E) (χ : AutChar E)
    {S : Set (FinPlace E)} (hS : S ⊆ modulus.places)
    (J : Subgroup (Gf E n)) (l : InfinitePlace E → n → ℤ)
    (h_J : J ≤ stdLevel E n) (h_fixedLevel : stdLevel E n ⊓ Gf.trivialOn n S ≤ J)
    (i : Gf E n ⧸ localLevel n modulus.places.conjClosureᶜ) :
    (sphericalHeckeActionOnForms (Gf.trivialOn n S) J l).range :=
  rallisTermCoefficient m modulus χ i •
    AutomorphicForm.translatePairingOperator J l h_J h_fixedLevel
      (γ := (SiegelWeil.cosetRep i : Gf E n)) (by exact rallisCosetRep_mem modulus hS i)

/-- The matrix coefficient of each weighted translate is the normalized
Rallis term. Formerly `New.Data.rallisTermOperator_spec`. -/
private lemma rallisTermOperator_spec
    {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
    (m : Type) [Fintype m] [DecidableEq m] (modulus : Modulus E) (χ : AutChar E)
    {S : Set (FinPlace E)} (hS : S ⊆ modulus.places)
    (J : Subgroup (Gf E n)) (l : InfinitePlace E → n → ℤ)
    (h_J : J ≤ stdLevel E n) (h_fixedLevel : stdLevel E n ⊓ Gf.trivialOn n S ≤ J)
    (i : Gf E n ⧸ localLevel n modulus.places.conjClosureᶜ)
    {s : n → ℤˣ} (W : Space E n s) (z y : W.levelFormSubmodule (typeKernel l s) J 1) :
    SiegelWeil.cosetTerm (Fintype.card m) χ modulus.places.conjClosureᶜ z.val y.val i /
      rallisResidueMatrixCount m n modulus =
      inner ℂ z ((rallisTermOperator m modulus χ hS J l h_J h_fixedLevel i).val W y) := by
  let γ : Gf E n := cosetRep i
  let p := AutomorphicForm.translatePairingOperator J l h_J h_fixedLevel (rallisCosetRep_mem modulus hS i)
  have hp := AutomorphicForm.translatePairingOperator_spec J l h_J h_fixedLevel (rallisCosetRep_mem modulus hS i) W z y
  let coeff := rallisTermCoefficient m modulus χ i
  calc
    _ = coeff * inner ℂ z.val (W.formRep (typeKernel l s) γ y) := by
      rw [cosetTerm, mul_div_right_comm]
      rfl
    _ = inner ℂ z (coeff • p.val W y) := by rw [← hp, inner_smul_right]
    _ = _ := rfl

/-- The Hecke term in the Rallis series, with the original vacuum coefficient. -/
noncomputable def rallisSeriesHeckeTerm
    {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
    (m : Type) [Fintype m] [DecidableEq m] (modulus : Modulus E) (χ : AutChar E)
    {S : Set (FinPlace E)} (hS : S ⊆ modulus.places)
    (J : Subgroup (Gf E n)) (l : InfinitePlace E → n → ℤ)
    (h_J : J ≤ stdLevel E n) (h_fixedLevel : stdLevel E n ⊓ Gf.trivialOn n S ≤ J)
    (i : Gf E n ⧸ localLevel n modulus.places.conjClosureᶜ) :
    (sphericalHeckeActionOnForms (Gf.trivialOn n S) J l).range :=
  (rallisResidueMatrixCount m n modulus : ℂ) •
    rallisTermOperator m modulus χ hS J l h_J h_fixedLevel i

/-- Rescaling the weighted translates recovers the Rallis series with its
original vacuum coefficients. Formerly `New.Data.hasSum_rescaled_rallisTerm`. -/
lemma hasSum_rescaled_rallisTerm
    {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
    (m : Type) [Fintype m] [DecidableEq m] (modulus : Modulus E) (χ : AutChar E)
    {S : Set (FinPlace E)} (hS : S ⊆ modulus.places)
    (J : Subgroup (Gf E n)) (l : InfinitePlace E → n → ℤ)
    (h_J : J ≤ stdLevel E n) (h_fixedLevel : stdLevel E n ⊓ Gf.trivialOn n S ≤ J)
    {s : n → ℤˣ} (W : Space E n s) (z y : W.levelFormSubmodule (typeKernel l s) J 1)
    {value : ℂ}
    (h_sum : HasSum (cosetTerm (Fintype.card m) χ modulus.places.conjClosureᶜ z.val y.val) value) :
    HasSum (fun i ↦ inner ℂ z ((rallisSeriesHeckeTerm m modulus χ hS J l h_J h_fixedLevel i).val W y))
      value := by
  refine h_sum.congr_fun fun i ↦ ?_
  simp only [rallisSeriesHeckeTerm, Subalgebra.coe_smul, Pi.smul_apply, LinearMap.smul_apply,
    inner_smul_right]
  rw [← rallisTermOperator_spec m modulus χ hS J l h_J h_fixedLevel i W z y]
  unfold rallisResidueMatrixCount
  exact mul_div_cancel₀ _ NeZero.out

end ThetaLift.SiegelWeil
