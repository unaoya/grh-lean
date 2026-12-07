module

public import AutomorphicTheory.ThetaLift.LowerRow.RowLiftData
public import AutomorphicTheory.ThetaLift.Chains.BlockParabolicLevelLifts
public import AutomorphicTheory.ThetaLift.Chains.BlockParabolicEquivariance
public import AutomorphicTheory.ThetaLift.Chains.ScaledLiftPairing
public import AutomorphicTheory.ThetaLift.Chains.LiftChains
public import Representations.DiscreteSeries.YoungDiagram.General.BlockIndex

/-!
# Theta lifts along a chain of row spaces

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm ClassField DiscreteSeries MatrixAlgebra NumberFields SchurModule UnitaryGroups Weil

@[expose] public section


open Exchange

noncomputable section

namespace ThetaLift

open Space LevelPlaces Matrix NumberField

variable {E n n' : Type} [Field E] [CMType E] [WeilData E]
  [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {t : n' → ℤˣ} (S : Space E n s) (T : Space E n' t)
  (L : LevelPlaces E) (incl : n ↪ n')

local notation "inclusionKernel" χ => pairThetaKer S T (rankTwist χ n) (rankTwist χ n')
local notation "integratedInclusion" v =>
  Space.integrated (S.hom T) v (inclusionPointDatum S T (L.levelModulus 1) incl : 𝒮 (S.hom T))

/-- If the level residues of two integral finite points intertwine the inclusion, right
translation on the lift defined by the inclusion datum transfers to right translation on the
source, multiplied by the ratio of the tame determinant characters. -/
theorem formRep_formLift_inclusionPointDatum_eq_residueDetCharRatio_smul
    {χ : AutChar E} {e : InfinitePlace E → ℤ} {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (hχ : χ.HasWeight e ψ) (h_tame : ∀ w ∉ Set.range L.placeAt, ψ w = 1)
    (v : PairFock E s t) {ε : GInf E s → ℂ} {ε' : GInf E t → ℂ} :
    IsArrow (inclusionKernel χ) ε ε' (integratedInclusion v) →
    ∀ {k : stdLevel E n} {k' : stdLevel E n'},
      (∀ i : L.ChosenIndex ⊕ L.TwistIndex,
        (stdLevel.reduceAt (L.placeAt i) k').val * inclMatrix (ResField (L.placeAt i)) incl =
          inclMatrix (ResField (L.placeAt i)) incl * (stdLevel.reduceAt (L.placeAt i) k).val) →
      ∀ z : S.Form ε,
        T.formRep ε' k'.val (formLift (inclusionKernel χ) ε ε' (integratedInclusion v) z) =
          L.residueDetCharRatio (fun i ↦ ψ (L.placeAt i))
            (stdLevel.reduceFamily L.placeAt k) (stdLevel.reduceFamily L.placeAt k') •
            formLift (inclusionKernel χ) ε ε' (integratedInclusion v) (S.formRep ε k.val z) := by
  intro h_arr k k' h_incl z
  let c := L.residueDetCharRatio (fun i ↦ ψ (L.placeAt i))
    (stdLevel.reduceFamily L.placeAt k) (stdLevel.reduceFamily L.placeAt k')
  let K := pairThetaKer S T (rankTwist χ n) (rankTwist χ n')
  let f := inclusionPointDatum S T (L.levelModulus 1) incl
  have h_finite : pairWeil S T (rankTwist χ n) (rankTwist χ n') ((1, k.val), 1, k'.val) f.val =
      c • f.val :=
    pairWeil_inclusionPointDatum_eq_residueDetCharRatio_smul S T L incl hχ h_tame h_incl
  have h_ω : K.ω ((1, k.val), 1, k'.val) ((S.hom T).integrated v f.val) =
      c • (S.hom T).integrated v f.val := by
    simp only [K, pairWeil_integrated_fin, h_finite, map_smul]
  exact h_arr.formRep_formLift_of_eq_smul h_ω z

/-- The inclusion datum's translation law also holds for a scalar multiple of its lift.
The product with the inclusion matrix is the submatrix of columns in the inclusion. -/
theorem formRep_smul_formLift_inclusionPointDatum_eq_residueDetCharRatio_smul
    {χ : AutChar E} {e : InfinitePlace E → ℤ} {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (hχ : χ.HasWeight e ψ) (h_tame : ∀ w ∉ Set.range L.placeAt, ψ w = 1)
    (v : PairFock E s t) (a : ℂ) {ε : GInf E s → ℂ} {ε' : GInf E t → ℂ} :
    IsArrow (inclusionKernel χ) ε ε' (integratedInclusion v) →
    ∀ {k : stdLevel E n} {k' : stdLevel E n'},
      (∀ i : L.ChosenIndex ⊕ L.TwistIndex,
        (stdLevel.reduceAt (L.placeAt i) k').val.submatrix id incl =
          inclMatrix (ResField (L.placeAt i)) incl * (stdLevel.reduceAt (L.placeAt i) k).val) →
      ∀ z : S.Form ε,
        T.formRep ε' k'.val ((a • formLift (inclusionKernel χ) ε ε' (integratedInclusion v)) z) =
          L.residueDetCharRatio (fun i ↦ ψ (L.placeAt i))
            (stdLevel.reduceFamily L.placeAt k) (stdLevel.reduceFamily L.placeAt k') •
            (a • formLift (inclusionKernel χ) ε ε' (integratedInclusion v)) (S.formRep ε k.val z) := by
  intro h_arrow k k' h_incl z
  have h_transfer := formRep_formLift_inclusionPointDatum_eq_residueDetCharRatio_smul S T L incl hχ h_tame v h_arrow
    (k := k) (k' := k') (fun i ↦ by simpa only [mul_inclMatrix] using h_incl i) z
  simpa only [LinearMap.smul_apply, map_smul, smul_comm a] using
    congrArg (fun f ↦ a • f) h_transfer

alias formRep_smul_formLift_inclusionPointDatum :=
  formRep_smul_formLift_inclusionPointDatum_eq_residueDetCharRatio_smul

/-- If the finite datum is fixed by a level on the first space, the scaled transposed lift
with any archimedean vector is of that level. -/
theorem hasLevel_smul_formLift_swap_of_fin_invariant
    (a b : AutChar E) (J : Subgroup (Gf E n)) (v : PairFock E s t) (f : 𝒮 (S.hom T))
    (h_fin : ∀ u ∈ J, pairWeil S T a b ((1, u), 1, 1) f = f)
    {ε : GInf E s → ℂ} {ε' : GInf E t → ℂ} (c : ℂ) :
    IsArrow (pairThetaKer S T a b).swap ε' ε ((S.hom T).integrated v f) →
      ∀ z : T.Form ε', HasLevel
        ((c • formLift (pairThetaKer S T a b).swap ε' ε ((S.hom T).integrated v f)) z) J := by
  let Φ := (S.hom T).integrated v f
  let K := (pairThetaKer S T a b).swap
  intro h_arr z u hu g
  have h_datum : pairWeil S T a b ((1, u), 1, 1) Φ = Φ := by
    simpa only [Φ, ← pairWeil_integrated_fin] using
      congrArg ((S.hom T).integrated v) (h_fin u hu)
  have h_apply (x : UnitaryGroups.G E s) :
      ((c • formLift K ε' ε Φ) z) x = c * lift K Φ z x :=
    congrArg (fun w : ℂ ↦ c * w) (congrFun (h_arr.coe_formLift z) x)
  rw [h_apply, h_apply, lift_mul_right]
  exact congrArg (fun w ↦ c * lift K w z g) h_datum

/-- The transposed lift `formLift K.swap (star e') (star e) φ` multiplied by the index of
`J` in the standard level on the source of `K`. -/
def transposedFormLiftWithLevelIndex
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {S : Space E n s} {T : Space E n' t} (K : ThetaKernel X S T)
    (e : GInf E s → ℂ) (e' : GInf E t → ℂ) (J : Subgroup (Gf E n)) (φ : X) :
    T.Form (star e') →ₗ[ℂ] S.Form (star e) :=
  (stdLevelIndex J : ℂ) • formLift K.swap (star e') (star e) φ

section BlockParabolic

open Fin

variable {E R T : Type} [Field E] [CMType E] [Fintype R] [DecidableEq R] [Fintype T] [DecidableEq T]
  {s : ∀ j, BlockIndex R T j → ℤˣ}
  (V : ∀ j, Space E (BlockIndex R T j) (s j))
  (l : ∀ j, InfinitePlace E → BlockIndex R T j → ℤ)

local notation "Forms" j => Space.Form (V j) (typeKernel (l j) (s j))

/-- The chain of lifts `compUpTo L m` applied after `i₀`, with its terminal value
read as an algebraic form by `toAlgForm (V m) hw`. -/
def algebraicChainLift {X : Type*} [AddCommGroup X] [Module ℂ X]
    (m : ℕ) [(V m).IsStd] {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
    (hw : IsHCParam κ e (l m)) (i₀ : X →ₗ[ℂ] (Forms 0))
    (L : ∀ j, (Forms j) →ₗ[ℂ] (Forms (j + 1))) : X →ₗ[ℂ] AlgForm (BlockIndex R T m) κ e :=
  (toAlgForm (V m) hw).toLinearMap ∘ₗ (compUpTo L m ∘ₗ i₀)

/-- The first-block action and the single-lift residue laws give the block-parabolic law for
the composite lift after reading its terminal value as an algebraic form. -/
theorem hasBlockParabolicLiftLaw_toAlgForm_compUpTo
    {X : Type*} [AddCommGroup X] [Module ℂ X] (S : LevelPlaces E) (m : ℕ) [(V m).IsStd]
    {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ} (hw : IsHCParam κ e (l m))
    (ρ₀ : Representation ℂ (S.ChosenGL R) X) (i₀ : X →ₗ[ℂ] (Forms 0))
    (L : ∀ j, (Forms j) →ₗ[ℂ] (Forms (j + 1)))
    (ψ : ∀ (_ : ℕ) (x : S.ChosenIndex ⊕ S.TwistIndex), MulChar (ResField (S.placeAt x)) ℂ)
    (h₀ : ∀ (k : stdLevel E R) (y : X), (V 0).formRep (typeKernel (l 0) (s 0)) k.val (i₀ y) =
      i₀ (ρ₀ (stdLevel.reduceFamily S.chosenPlace k) y))
    (h_succ : ∀ {j}, j < m → ∀ {k : stdLevel E (BlockIndex R T (j + 1))}
        {k' : stdLevel E (BlockIndex R T j)}
        {g : S.ResidueGL (BlockIndex R T (j + 1))} {g' : S.ResidueGL (BlockIndex R T j)},
      stdLevel.reduceFamily S.placeAt k = g → stdLevel.reduceFamily S.placeAt k' = g' →
      (∀ x : S.ChosenIndex ⊕ S.TwistIndex, (g x).val.submatrix id Sum.inl =
        inclMatrix (ResField (S.placeAt x)) Function.Embedding.inl * (g' x).val) →
      ∀ z : (Forms j), (V (j + 1)).formRep (typeKernel (l (j + 1)) (s (j + 1))) k.val (L j z) =
        (∏ x : S.ChosenIndex ⊕ S.TwistIndex, ψ j x (g x).val.det / ψ j x (g' x).val.det) •
          L j ((V j).formRep (typeKernel (l j) (s j)) k'.val z)) :
    HasBlockParabolicLiftLaw S m ρ₀ (algebraicChainLift V l m hw i₀ L) (fun x j ↦ ψ j x) := by
  intro a y k g hk h_tri h_first
  let toAlg := toAlgForm (V m) hw
  let z := compUpTo L m (i₀ y)
  have h_chain := compUpTo_apply_of_blockParabolic S (fun j ↦ (V j).formRep (typeKernel (l j) (s j)))
    ρ₀ i₀ L ψ m h₀ h_succ le_rfl a y k g hk h_tri h_first
  exact (toAlgForm_formRep hw k.val z).symm.trans
    ((congrArg toAlg h_chain).trans (map_smul toAlg _ _))

end BlockParabolic

end ThetaLift

end
