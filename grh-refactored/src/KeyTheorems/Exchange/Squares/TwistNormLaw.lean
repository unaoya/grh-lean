module

public import AutomorphicTheory.Weil.DualPair.TwistLevelModulus
public import KeyTheorems.ChainVolume.AuxiliaryForms.TurnNormRatios
public import KeyTheorems.Exchange.Squares
public import KeyTheorems.Exchange.Squares.LiftCharacterRatios

/-!
# Square laws with Hecke-value norm ratios

The four edge families determine two composite lifts and a square law.
The critical pair of the two lift characters determines the norm of its denominator.
-/

open AutomorphicForm ClassField DiscreteSeries Fintype Matrix NumberField NumberFields SchurModule
  ThetaLift UnitaryGroups Weil
open NumberFields.Exchange ThetaLift.Exchange Weil.Rows

@[expose] public section

namespace Exchange

variable {E n n' n₁ n₂ : Type} [Field E] [CMType E] [WeilData E]
  [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
  {s : n → ℤˣ} {s' : n' → ℤˣ} {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ}

/-- For four edge families around two composite lifts, the exchanged square law
has a denominator whose absolute value is the product of the Hecke-value ratios
for the two lift characters, up to a constant and a power of the twisting norm. -/
theorem exists_squareLaw_hasAbsUpToNormPower_of_isEdgeFamily
    (V' : Space E n s) (V : Space E n' s') (U₁ : Space E n₁ s₁) (U₂ : Space E n₂ s₂)
    {I : Type} [Fintype I] [Nonempty I]
    {levelModulus m t halfGap e : ℕ} [NeZero e]
    (p q : Set.Icc 1 m)
    {χ₀ χ : AutChar E} {weight : InfinitePlace E → ℕ}
    {ω : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (chosen : I → FinPlace E)
    (apart : ∀ ϑ : MFoldTwist E levelModulus m,
      IsConjApart (Sum.elim chosen (Subtype.val : ϑ.Q → FinPlace E)))
    (B : ℝ)
    (h₀ : χ₀.HasWeight (fun v ↦ -(liftWeightAt (weight v) halfGap 0 : ℤ)) 1)
    (h_level : HasWeightZeroAndPowerTameSupport χ ω (Set.range chosen)
      {((p : ℕ) + (q : ℕ) : ℤ)})
    (ht : 0 < t) (h_half : t ≤ halfGap)
    (h_weight_p : ∀ v, (liftWeightAt (weight v) halfGap p : ℝ) ≤ 2 * B)
    (h_weight_q : ∀ v, (liftWeightAt (weight v) halfGap q : ℝ) ≤ 2 * B)
    (σ : n ⊕ n' ≃ n₁ ⊕ n₂)
    (h_signs : negCount (Sum.elim s₁ s₂) = negCount s' + negCount s)
    (h_rank : card n' = card n + 2 * t)
    (h_few_neg : 2 * negCount (Sum.elim s₁ s₂) + 2 ≤ card (n₁ ⊕ n₂))
    (h_card₁ : card n₁ ≤ 2 * halfGap) (h_card₂ : card n₂ ≤ 2 * halfGap)
    {k' : Bool → GInf E s → ℂ} {k : Bool → GInf E s' → ℂ}
    {k₁ : Bool → GInf E s₁ → ℂ} {k₂ : Bool → GInf E s₂ → ℂ}
    {Φ₁ : MvPolynomial (InfinitePlace E × n' × n₁) ℂ}
    {Φ₂ : MvPolynomial (InfinitePlace E × n' × n₂) ℂ}
    {Φ₁' : MvPolynomial (InfinitePlace E × n₁ × n) ℂ}
    {Φ₂' : MvPolynomial (InfinitePlace E × n₂ × n) ℂ}
    (A A' : MFoldTwist E levelModulus m → ∀ (r : Type) [Fintype r], AutChar E)
    (h₂ : IsEdgeFamily A' k₂ k false Φ₂) (h₁ : IsEdgeFamily A k₁ k true Φ₁)
    (h₂' : IsEdgeFamily A k' k₂ true Φ₂') (h₁' : IsEdgeFamily A' k' k₁ false Φ₁')
    (h_chars : ∀ (ϑ : MFoldTwist E levelModulus m) {r r' : Type} [Fintype r] [Fintype r'],
      card r + card r' = card n₁ + card n₂ →
        A ϑ r * A' ϑ r' = rankTwist
          (untwistedLiftChar χ₀ χ (2 * halfGap) q * untwistedLiftChar χ₀ χ (2 * halfGap) p *
            ϑ.toAutChar ^ (p : ℕ)) (n₁ ⊕ n₂)) :
    ∃ (κ : ℂ) (c : MFoldTwist E levelModulus m → ℂˣ),
      HasAbsUpToSomeNormPower (fun ϑ ↦ ϑ.normQ) (fun ϑ ↦ c ϑ)
        (liftCharacterNormRatioProd χ₀ χ (2 * halfGap) (Set.range chosen) t q p) ∧
      ∀ (ϑ : MFoldTwist E levelModulus m) (f : U₁.Form (k₁ true))
        (l : U₂.Form (k₂ true) →ₗ[ℂ] ℂ),
        SquareLaw ((twistLevelModulus chosen ϑ.Q (apart ϑ) e).charOfTamePart
          (ω ^ ((p : ℕ) + (q : ℕ) : ℤ) * ϑ.tamePart ^ (p : ℕ)))⁻¹ σ (κ / c ϑ)
          (fun x : Matrix n' (n₁ ⊕ n₂) (twistLevelModulus chosen ϑ.Q (apart ϑ) e).ResidueRing ↦
            l (modTransposedLift U₂ V (A' ϑ) Φ₂ (Pi.single x.toCols₂ 1) (k true) (k₂ true)
              (modLift U₁ V (A ϑ) Φ₁ (Pi.single x.toCols₁ 1) (k₁ true) (k true) f)))
          (fun y : Matrix (n₁ ⊕ n₂) n (twistLevelModulus chosen ϑ.Q (apart ϑ) e).ResidueRing ↦
            l (modLift V' U₂ (A ϑ) Φ₂' (Pi.single y.toRows₂ 1) (k' true) (k₂ true)
              (modTransposedLift V' U₁ (A' ϑ) Φ₁' (Pi.single y.toRows₁ 1) (k₁ true) (k' true) f))) := by
  let S (ϑ : MFoldTwist E levelModulus m) := LevelPlaces.ofFamilyAndFinset chosen ϑ.Q (apart ϑ)
  let M (ϑ : MFoldTwist E levelModulus m) := twistLevelModulus chosen ϑ.Q (apart ϑ) e
  let (ϑ : MFoldTwist E levelModulus m) : Nonempty (S ϑ).ChosenIndex :=
    inferInstanceAs (Nonempty I)
  let pair := liftCharacterCriticalPair halfGap t q p (Set.range chosen) (4 * B)
    h₀ h_level.hasWeight h_level.eq_one_off ht h_half (fun v ↦ by
      push_cast
      linarith [h_weight_p v, h_weight_q v])
  have h_tamePart : pair.tamePart = ω ^ ((p : ℕ) + (q : ℕ) : ℤ) := by
    change ω ^ ((q : ℕ) + (p : ℕ) : ℤ) = _
    rw [add_comm]
  have h_pair_ram : pair.IsRamified := by
    intro w
    rw [h_tamePart]
    exact h_level.pow_ne_one_iff _ (by simp) w
  have hμ (v : InfinitePlace E) :
      card (n₁ ⊕ n₂) ≤ 2 * pair.negWeight v + 2 * negCount (Sum.elim s₁ s₂) := by
    have hp := halfGap_le_liftWeightAt (weight v) halfGap p
    have hq := halfGap_le_liftWeightAt (weight v) halfGap q
    simp only [card_sum, pair, liftCharacterCriticalPair]
    omega
  have h_chars' (ϑ : MFoldTwist E levelModulus m) {r r' : Type}
      [Fintype r] [Fintype r'] (hr : card r + card r' = card n₁ + card n₂) :
      A ϑ r * A' ϑ r' =
        rankTwist ((pair.character * ϑ.toAutChar ^ p.val)⁻¹)⁻¹ (n₁ ⊕ n₂) := by
    simpa only [inv_inv, pair, liftCharacterCriticalPair] using h_chars ϑ (r := r) (r' := r') hr
  obtain ⟨C, κ, h_square⟩ := one_square_identity_of_isEdgeFamily V' V U₁ U₂
    h₂ h₁ h₂' h₁' σ h_signs t h_rank h_few_neg
    (μ := fun v ↦ pair.negWeight v)
    (fun v ↦ by exact_mod_cast hμ v)
    (fun ϑ ↦ ClassField.CriticalPair.isTameFor_inv_mul_pow pair h_pair_ram
      (S ϑ) rfl e p ϑ Subtype.range_coe)
    h_chars'
  choose c hc_ne hc_norm h_law using h_square
  refine ⟨κ, fun ϑ ↦ Units.mk0 (c ϑ) (hc_ne ϑ), ?_, fun ϑ f l ↦ ?_⟩
  · have h_places (ϑ : MFoldTwist E levelModulus m) :
        (M ϑ).places = Set.range chosen ∪ (ϑ.Q : Set (FinPlace E)) := by
      change ((S ϑ).levelModulus e).places = _
      rw [Weil.Rows.places_levelModulus]
      ext w
      constructor
      · rintro ⟨i | i, rfl⟩
        · exact Or.inl ⟨i, rfl⟩
        · exact Or.inr i.property
      · rintro (⟨i, rfl⟩ | hw)
        · exact ⟨.inl i, rfl⟩
        · exact ⟨.inr ⟨w, hw⟩, rfl⟩
    have h_disjoint (ϑ : MFoldTwist E levelModulus m) :
        Disjoint (Set.range chosen) (ϑ.Q : Set (FinPlace E)) := by
      refine Set.disjoint_left.2 ?_
      rintro w ⟨i, rfl⟩ hw
      have h_eq : (Sum.inl i : I ⊕ ↥ϑ.Q) = Sum.inr ⟨chosen i, hw⟩ :=
        (apart ϑ).injective rfl
      cases h_eq
    have h_ratio : (fun ϑ : MFoldTwist E levelModulus m ↦
        let ξ := ϑ.pow (p : ℕ)
        pair.character.lValueNormRatioProd ξ.toAutChar (Set.range chosen) ξ.Q pair.z) =
        liftCharacterNormRatioProd χ₀ χ (2 * halfGap) (Set.range chosen) t q p := rfl
    simpa only [h_ratio, Units.val_mk0] using
      (Exists.intro _ (ClassField.CriticalPair.hasAbsUpToNormPower_of_norm_sq_eq_lValueProd
        pair p M h_places (Set.finite_range chosen) h_disjoint (c := c) (C := C) hc_norm) :
        HasAbsUpToSomeNormPower (fun ϑ : MFoldTwist E levelModulus m ↦ ϑ.normQ) _ _)
  · rw [h_tamePart] at h_law
    exact h_law ϑ f l

end Exchange

end
