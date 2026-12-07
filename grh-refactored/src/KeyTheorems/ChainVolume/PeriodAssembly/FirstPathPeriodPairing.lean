module

public import KeyTheorems.Exchange.Squares.NormalizedLiftCharacterRatios
public import AutomorphicTheory.ThetaLift.Chains.PeriodLiftSpanning
public import AutomorphicTheory.ThetaLift.DescentPair.LevelResidues
public import AutomorphicTheory.ThetaLift.PathPeriods.PeriodFactors
public import KeyTheorems.ChainVolume.PeriodAssembly.LowerChainPairings
public import KeyTheorems.ChainVolume.PeriodAssembly.OffDiagonalPeriodTransfer
public import NumberTheory.ClassField.NumberTheory.Twists.TrivialTwist

/-!
# First-path periods and dual pairings

The normalized first-path scalar has a norm given by the product of the turn ratios.
The first-path integral and the transfer to a terminal period determine the dual
pairings of the lifted forms.
-/

open AutomorphicForm ClassField DiscreteSeries NumberFields SchurModule UnitaryGroups Weil

@[expose] public section

namespace ThetaLift


open NumberField Matrix Space in
/-- Read the value of an algebraic form against a dual vector by an automorphic delta
form, transfer its first-path period, and normalize the resulting last-path period. -/
private lemma dualPairing_automorphicDeltaForm_eq_of_firstPathPeriodTransfer
    {E n T X : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Nonempty n]
    {κ κ' : InfinitePlace E → ℕ → ℕ} {e e' : InfinitePlace E → ℤ}
    {l : InfinitePlace E → n → ℤ} {s : n → ℤˣ}
    (V : Space E n s) [V.IsStd] (hl : IsHCParam κ e l) (hl' : IsHCParam κ' e' (-l))
    (K : Subgroup (Gf E n)) [IsLevel K] [HasFiniteType (stdEmbFin (E := E) (n := n)).range K]
    (x : Gf E n) (v : WeylIndex n κ' → ℂ) (φ : levelSpace (algFormRep κ e) K)
    (θ₀ : T) {scalar : T → ℂˣ} {first last : X → ℂ} {twist : X → T} {β : ℂ}
    (h_transfer : IsFirstPathPeriodTransfer first last twist scalar β)
    (y : X) (levelFactor period : ℂ)
    (h_first : ∫ g : G E s, (V.automorphicDeltaForm hl' K x v).val g *
        ofAlgForm l s φ.val g ∂V.quotMeasure = levelFactor * first y)
    (h_last : last y = period / stdLevelIndex K) :
    v ⬝ᵥ (dualPairingMatrix hl hl').map (↑) *ᵥ
        (((scalar (twist y) : ℂ) / (scalar θ₀ : ℂ)) • φ.val.val x) =
      lowerChainPairingFactor n κ (levelFactor * β) (scalar θ₀) * period := by
  have h_delta := V.stdLevelIndex_mul_integral_automorphicDeltaForm_mul_ofAlgForm hl hl' K x v φ
  rw [h_first, h_transfer y, h_last] at h_delta
  let dim : ℂ := Fintype.card (WeylIndex n κ)
  let index : ℂ := stdLevelIndex K
  let current : ℂ := scalar (twist y)
  let base : ℂ := scalar θ₀
  let value := v ⬝ᵥ (dualPairingMatrix hl hl').map (Int.cast : ℤ → ℂ) *ᵥ φ.val.val x
  have h_dim : dim ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h_index : index ≠ 0 := Nat.cast_ne_zero.2
    (isCompact_stdLevel.relIndex_ne_zero (inferInstance : IsLevel K).isOpen)
  have h_current : current ≠ 0 := (scalar (twist y)).ne_zero
  have h_base : base ≠ 0 := (scalar θ₀).ne_zero
  have h_value : value = dim * levelFactor * β * period / current := by
    calc
      value = dim * (value / dim) := by field_simp [h_dim]
      _ = _ := by
        rw [← h_delta]
        field_simp [h_index, h_current]
        rfl
  rw [Matrix.mulVec_smul, dotProduct_smul]
  calc
    _ = (current / base) * value := rfl
    _ = (dim * (levelFactor * β) / base) * period := by
      rw [h_value]
      field_simp [h_base, h_current]
    _ = _ := rfl

open NumberField Matrix Space in
/-- A first-path integral and its transfer to a normalized last period determine the
dual pairings of a family of level forms. -/
theorem isLiftPeriodPairing_of_firstPathPeriodTransfer
    {E n T X U : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Nonempty n]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup U] [Module ℂ U]
    {κ κ' : InfinitePlace E → ℕ → ℕ} {e e' : InfinitePlace E → ℤ}
    {l : InfinitePlace E → n → ℤ} {s : n → ℤˣ}
    (V : Space E n s) [instStd : V.IsStd] (hl : IsHCParam κ e l) (hl' : IsHCParam κ' e' (-l))
    {S : T → LevelPlaces E}
    {H : (θ : T) → Subgroup (∀ i : (S θ).ChosenIndex ⊕ (S θ).TwistIndex,
      GL n (ResField ((S θ).placeAt i)))}
    {χ : (θ : T) → H θ →* ℂ}
    {r : X →ₗ[ℂ] U} {L : (θ : T) → U →ₗ[ℂ] (S θ).LevelForm (H θ) (χ θ) κ e}
    (θ₀ : T) {scalar : T → ℂˣ} {β levelFactor : ℂ}
    {first : T × X × Gf E n × (WeylIndex n κ' → ℂ) → ℂ}
    {period : T → X → Gf E n → (WeylIndex n κ' → ℂ) → ℂ}
    (h_transfer : IsFirstPathPeriodTransfer first
      (fun y ↦ period y.1 y.2.1 y.2.2.1 y.2.2.2 /
        Fintype.card (GL n ((S y.1).levelModulus 1).ResidueRing)) Prod.fst scalar β)
    (h_first : ∀ θ φ x v,
      ∫ g : G E s, (V.automorphicDeltaForm hl' (levelOf (S θ).placeAt ⊥) x v).val g *
          ofAlgForm l s (L θ (r φ)).val g ∂V.quotMeasure =
        levelFactor * first (θ, φ, x, v)) :
    IsLiftPeriodPairing r L (dualPairingMatrix hl hl')
      (fun θ ↦ (scalar θ : ℂ) / (scalar θ₀ : ℂ))
      (lowerChainPairingFactor n κ (levelFactor * β) (scalar θ₀)) period := by
  intro θ φ x v
  let terminal : levelSpace (algFormRep κ e) (levelOf (S θ).placeAt ⊥) :=
    ⟨(L θ (r φ)).val, fun k ↦ by
      simpa using (L θ (r φ)).algFormRep_eq_self_of_mem k.prop⟩
  apply dualPairing_automorphicDeltaForm_eq_of_firstPathPeriodTransfer V hl hl'
    (levelOf (S θ).placeAt ⊥) x v terminal θ₀ h_transfer (θ, φ, x, v) levelFactor
    (period θ φ x v) (h_first θ φ x v)
  rw [LevelPlaces.card_GL_levelModulus]

/-- The residue-level factor of the first path depends only on the ranks in the first column. -/
lemma firstPathLevelFactor_eq_of_card_eq
    {E : Type} [Field E] [CMType E] (triangle grid : Modulus E) (m : ℕ)
    {ι ι' : ℕ → Type} [∀ i, Fintype (ι i)] [∀ i, Fintype (ι' i)]
    (h_card : ∀ i, Fintype.card (ι i) = Fintype.card (ι' i)) :
    firstPathLevelFactor triangle grid m ι = firstPathLevelFactor triangle grid m ι' := by
  simp only [firstPathLevelFactor, triangleLevelFactor, h_card]

end ThetaLift

end
