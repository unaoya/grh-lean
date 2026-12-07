module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.DefiniteDeltaForms
public import AutomorphicTheory.AutomorphicForm.GLn.Dual
public import Representations.DiscreteSeries.HarishChandra.Parameters

/-!
# Delta form evaluation and the period transfer relation

On a standard space `V`, the integral against the automorphic delta form at `x`
reads the algebraic value `φ.val.val x` paired with `v`. The normalization is the
product of `stdLevelIndex K` and `card (WeylIndex n κ)`.
A separate scalar identity relates period functions `first` and `last` at each `x`,
using the factor `β` and the nonzero value `scalar (twist x)`.

## Relation to the literature

Source: undetermined.
-/

open Analysis AutomorphicForm ClassField DiscreteSeries MatrixAlgebra NumberFields SchurModule
  UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace UnitaryGroups.Space

open NumberField Rows Fintype Matrix

-- Keep the analytic type kernel sealed while comparing the two form models.
seal HCParam.dsKernel in
/-- Multiply the delta-form integral by `stdLevelIndex K` to obtain the
pairing of `v` with `φ.val.val x` through `dualPairingMatrix hl hl'`,
divided by `card (WeylIndex n κ)`. -/
lemma stdLevelIndex_mul_integral_automorphicDeltaForm_mul_ofAlgForm
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Nonempty n]
    {κ κ' : InfinitePlace E → ℕ → ℕ} {e e' : InfinitePlace E → ℤ}
    {l : InfinitePlace E → n → ℤ} {s : n → ℤˣ}
    (V : Space E n s) [V.IsStd] (hl : IsHCParam κ e l) (hl' : IsHCParam κ' e' (-l))
    (K : Subgroup (Gf E n)) [IsLevel K] [HasFiniteType (stdEmbFin (E := E) (n := n)).range K]
    (x : Gf E n) (v : WeylIndex n κ' → ℂ) (φ : levelSpace (algFormRep κ e) K) :
    stdLevelIndex K *
        ∫ g : G E s, (V.automorphicDeltaForm hl' K x v).val g * ofAlgForm l s φ.val g ∂V.quotMeasure =
      (v ⬝ᵥ (dualPairingMatrix hl hl').map (↑) *ᵥ φ.val.val x) / card (WeylIndex n κ) := by
  let pair := (dualPairingMatrix hl hl').map (Int.cast : ℤ → ℂ)
  have h_pair := dualPairingMatrix_spec hl hl'
  let L (g : Gf E n) : (WeylIndex n κ' → ℂ) →+ ℂ :=
    .mk' (fun w ↦ w ⬝ᵥ pair *ᵥ φ.val.val g) fun w w' ↦ add_dotProduct w w' _
  let δ₀ := deltaForm (K := K) stdEmbFin ((stdSpace E n).weightRep κ' e') 1 x v
  let δ := δ₀.val
  let form := V.automorphicDeltaForm hl' K x v
  let f (g : Gf E n) : ℂ := L g (δ.val g)
  have h_integral : ∫ g : G E s, form.val g * ofAlgForm l s φ.val g ∂V.quotMeasure =
      (card (WeylIndex n κ) * stdLevelIndex K : ℂ)⁻¹ * NumberFields.classIntegral stdRatPoints K f := by
    let B (g : Gf E n) :=
      (dotProductBilin ℂ ℂ).compl₂ pair.mulVecLin (δ.val g)
    have h_readback : V.toAlgForm hl' form = δ := V.toAlgForm_automorphicDeltaForm hl' K x v
    have h_delta : ofAlgForm (-l) s δ = form.val :=
      (congrArg (ofAlgForm (-l) s) h_readback).symm.trans (ofAlgForm_toAlgForm hl' form)
    have h_auto : V.IsAutomorphic (ofAlgForm (-l) s δ) :=
      isAutomorphic_algFormCoeff (L := gramForm (highestVector κ' (-l))) δ
    have h_class := integral_mul_eq_classIntegral (V := V) (φ := φ.val)
      hl K h_auto B (h_pair.ofAlgForm_eq_bilin s δ)
    exact (congrArg (fun a : G E s → ℂ ↦ ∫ g, a g * ofAlgForm l s φ.val g ∂V.quotMeasure)
      h_delta).symm.trans h_class
  have h_fix (k : Gf E n) (hk : k ∈ K) : algFormRep κ e k φ.val = φ.val :=
    by simpa using φ.property ⟨k, hk⟩
  have h_sum : NumberFields.classSum stdRatPoints K f = L x v := by
    refine classSum_deltaForm L fun γ k ↦ ?_
    have h_right : φ.val.val (stdEmbFin γ * x * k.val) = φ.val.val (stdEmbFin γ * x) :=
      congrFun (congrArg Subtype.val (h_fix k.val k.prop)) _
    have h_value : φ.val.val (stdEmbFin γ * x * k.val) =
        (stdSpace E n).weightRep κ e γ (φ.val.val x) :=
      h_right.trans (φ.val.property.2 γ x)
    simpa [L, pair, h_value] using! h_pair.invariant ..
  erw [h_integral, NumberFields.classIntegral_eq_classSum, h_sum]
  · simp [L, pair, field, -Fintype.card_pi]
  · intro k hk g
    have h_left : δ.val (g * k) = δ.val g := by
      simpa [δ] using! congrFun (congrArg Subtype.val (δ₀.2 ⟨k, hk⟩)) g
    have h_right : φ.val.val (g * k) = φ.val.val g :=
      congrFun (congrArg Subtype.val (h_fix k hk)) g
    simp only [f, L, AddMonoidHom.mk'_apply, h_left, h_right]

end UnitaryGroups.Space

namespace ThetaLift

/-- The scalar identity `first x = β * (last x / scalar (twist x))`
holds for every `x` in the common parameter space `X`. -/
def IsFirstPathPeriodTransfer {T X : Type*}
    (first last : X → ℂ) (twist : X → T) (scalar : T → ℂˣ) (β : ℂ) : Prop :=
  ∀ x, first x = β * (last x / scalar (twist x))

end ThetaLift

end
