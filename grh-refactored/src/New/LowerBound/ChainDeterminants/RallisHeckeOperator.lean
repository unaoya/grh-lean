module

public import AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.LineStabiliser
public import AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.DoubleCosetLevelAction
public import New.ThetaLift.SingleLifts.DescentPairOfData
public import New.AutomorphicForm.FormSpaces.GoodFormMultiplicities
public import New.AutomorphicForm.FormSpaces.HeckeEigensystems
public import New.ThetaLift.SingleLifts.AdjointThetaLift
public import Foundations.LinearAlgebra.General.LinearAlgebra.EndomorphismSeries

/-!
# Equality of Hecke multiplicities

The determinant comparison identifies multiplicities on the source and the target of the lift.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open PoincareMap

namespace New

namespace Data

open Module Submodule LinearMap Gf MonoidAlgebra Representation

variable {P : Parameters} (D : Data P) {s s' : D.RowIndex → ℤˣ}

/-- The principal level inside the off-level group used in the translate pairing. -/
noncomputable def pairingLevel : Subgroup D.offLevelGroup :=
  (stdLevel D.E D.RowIndex).subgroupOf D.offLevelGroup

/-- The stabilizer inside the level of the right coset translated by `g`. -/
noncomputable def pairingStabilizer (g : D.offLevelGroup) : Subgroup D.pairingLevel :=
  (D.pairingLevel.comap (MulAut.conj g⁻¹).toMonoidHom).subgroupOf D.pairingLevel

/-- The standard level inside the subgroup of finite points trivial at `S` is compact. -/
lemma isCompact_stdLevel_subgroupOf_trivialOn
    {E n : Type*} [Field E] [CMType E] [Fintype n] [DecidableEq n] (S : Set (FinPlace E)) :
    IsCompact ((stdLevel E n).subgroupOf (trivialOn n S) : Set (trivialOn n S)) := by
  have h_eq : (trivialOn n S : Set (Gf E n)) =
      ⋂ w ∈ S, {k | k.atPlace w = 1} := Set.ext fun k ↦ by
        simp [mem_trivialOn]
  have h_closed : IsClosed (trivialOn n S : Set (Gf E n)) := by
    rw [h_eq]
    exact isClosed_biInter fun w _ ↦ isClosed_eq (continuous_atPlace w) continuous_const
  exact h_closed.isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_stdLevel

/-- The finite cosets used to define the translate pairing operator. -/
@[instance_reducible] noncomputable def pairingCosetFintype (g : D.offLevelGroup) :
    Fintype (D.pairingLevel ⧸ D.pairingStabilizer g) :=
  let K := D.pairingLevel
  have h_compact : IsCompact (K : Set D.offLevelGroup) :=
    isCompact_stdLevel_subgroupOf_trivialOn (Set.range D.chosenPlace)
  have h_open : IsOpen (K.comap (MulAut.conj g⁻¹).toMonoidHom : Set D.offLevelGroup) :=
    (IsTopologicalGroup.continuous_conj g⁻¹).isOpen_preimage _
      (isOpen_stdLevel.preimage continuous_subtype_val)
  (D.pairingStabilizer g).fintypeOfIndexNeZero (h_compact.relIndex_ne_zero h_open)

/-- Average the translates by `k γ` over the right cosets `k H` of the stabilizer
`H = K ∩ γ K γ⁻¹` in the standard level inside the off-level group. -/
noncomputable def translatePairingOperator {γ : Gf D.E D.RowIndex}
    (hγ : γ ∈ D.offLevelGroup) : D.heckeAlgebra :=
  let g : D.offLevelGroup := ⟨γ, hγ⟩
  letI := D.pairingCosetFintype g
  (Fintype.card (D.pairingLevel ⧸ D.pairingStabilizer g) : ℂ)⁻¹ •
    D.sphericalHeckeOperator (D.mem_sphericalAlgebra_of_mem_universalLevelAlgebra
      (doubleCosetSum_mem_universalLevelAlgebra D.pairingLevel
        (isCompact_stdLevel_subgroupOf_trivialOn (Set.range D.chosenPlace))
        (isOpen_stdLevel.preimage continuous_subtype_val) g))

/-- The translate pairing operator gives the inner product with the translated form. -/
lemma translatePairingOperator_spec {γ : Gf D.E D.RowIndex}
    (hγ : γ ∈ D.offLevelGroup) :
    let p := D.translatePairingOperator hγ
    ∀ {s : D.RowIndex → ℤˣ} (W : Space D.E D.RowIndex s)
      (z y : D.PrincipalForm W),
      inner ℂ z (p.val W y) = inner ℂ z.val (W.formRep (FormKernel.ofHC D.paramW s) γ y) := by
  -- The operator is the mean of the translations by `k γ` over the cosets `k H` in
  -- `K = K₀ ∩ G^M`. The group `H = K ∩ γ K γ⁻¹` is open in the compact group `K`.
  let g : D.offLevelGroup := ⟨γ, hγ⟩
  let K := D.pairingLevel
  let H := D.pairingStabilizer g
  let h_fin := D.pairingCosetFintype g
  let a := doubleCosetSum K g
  have hK_compact : IsCompact (K : Set D.offLevelGroup) :=
    isCompact_stdLevel_subgroupOf_trivialOn (Set.range D.chosenPlace)
  have hK_open : IsOpen (K : Set D.offLevelGroup) := isOpen_stdLevel.preimage continuous_subtype_val
  have ha : a ∈ D.sphericalAlgebra := D.mem_sphericalAlgebra_of_mem_universalLevelAlgebra
    (doubleCosetSum_mem_universalLevelAlgebra K hK_compact hK_open g)
  let p := D.sphericalHeckeOperator ha
  have hp {s : D.RowIndex → ℤˣ} (V : Space D.E D.RowIndex s) (y : D.PrincipalForm V) :=
    D.sphericalHeckeOperator_spec ha V y
  dsimp only
  refine fun {s} W z y ↦ ?_
  let π := W.formRep (typeKernel D.paramW s)
  let J : Subgroup (Gf D.E D.RowIndex) := stdLevel D.E D.RowIndex ⊓ D.offLevelGroup
  let r (q : K ⧸ H) : Gf D.E D.RowIndex := q.out.val.val * γ
  have h_mem (q : K ⧸ H) (_ : q ∈ Finset.univ) : r q ∈ DoubleCoset.doubleCoset γ J J :=
    DoubleCoset.mem_doubleCoset.2 ⟨q.out.val.val, ⟨q.out.prop, q.out.val.prop⟩, 1, J.one_mem, by simp [r]⟩
  have h_fixed (x : D.PrincipalForm W) : x.val ∈ levelSpace π J :=
    mem_levelSpace_iff_forall_apply_eq.2 fun k hk ↦
      mem_levelSpace_iff_forall_apply_eq.1 x.prop k (inf_trivialOn_le_levelOf hk)
  have h_act : Representation.asAlgebraHom (π.comp D.offLevelGroup.subtype) a y.val =
      ∑ q : K ⧸ H, π (r q) y.val := by
    let ρ := π.comp D.offLevelGroup.subtype
    let rep (q : K ⧸ H) : D.offLevelGroup := q.out.val * g
    have hy : y.val ∈ levelSpace ρ K := mem_levelSpace_iff_forall_apply_eq.2 fun k hk ↦
      mem_levelSpace_iff_forall_apply_eq.1 (h_fixed y) k.val ⟨hk, k.prop⟩
    have h_rep_mem (q : K ⧸ H) (_ : q ∈ Finset.univ) : rep q ∈ DoubleCoset.doubleCoset g K K :=
      DoubleCoset.mem_doubleCoset.2 ⟨q.out.val, q.out.prop, 1, K.one_mem, by simp [rep]⟩
    have h_rep_inj (q : K ⧸ H) (_ : q ∈ Finset.univ) (q' : K ⧸ H) (_ : q' ∈ Finset.univ)
        (h : (rep q)⁻¹ * rep q' ∈ K) : q = q' := by
      rw [← q.out_eq', ← q'.out_eq']
      refine QuotientGroup.eq.2 ?_
      simpa [rep, H, pairingStabilizer, Subgroup.mem_subgroupOf, mul_assoc] using h
    have h_rep_cover (k : D.offLevelGroup) (hk : k ∈ K) :
        ∃ q ∈ (Finset.univ : Finset (K ⧸ H)), (rep q)⁻¹ * (k * g) ∈ K := by
      let l : K := ⟨k, hk⟩
      let q : K ⧸ H := l
      refine ⟨q, Finset.mem_univ _, ?_⟩
      have h : q.out⁻¹ * l ∈ H := QuotientGroup.eq.1 q.out_eq'
      simpa [rep, H, pairingStabilizer, Subgroup.mem_subgroupOf, l, mul_assoc] using h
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

/-- The number of matrices modulo the twist level between the two spaces used in the Rallis
sum. This is the denominator of its finite vacuum coefficient. -/
noncomputable def rallisResidueMatrixCount (ϑ : D.TameChar) : ℕ :=
  Fintype.card (D.Y 1 × D.RowIndex → (D.twistModulus ϑ 1).ResidueRing)

/-- Multiply the translated matrix coefficient by the vacuum coefficient divided by
`rallisResidueMatrixCount` to obtain a term of the Rallis sum. -/
noncomputable def rallisTermCoefficient (ϑ : D.TameChar) (j : ℕ)
    (i : Gf D.E D.RowIndex ⧸ localLevel D.RowIndex (D.twistModulus ϑ 1).places.conjClosureᶜ) : ℂ :=
  SiegelWeil.vacuumCoeff (Fintype.card (D.Y 1)) (D.descentPair ϑ j).charV (SiegelWeil.cosetRep i : Gf D.E D.RowIndex) /
    D.rallisResidueMatrixCount ϑ

/-- The Rallis coset representative is trivial at the prescribed level places. -/
lemma rallisCosetRep_mem (ϑ : D.TameChar)
    (i : Gf D.E D.RowIndex ⧸ localLevel D.RowIndex (D.twistModulus ϑ 1).places.conjClosureᶜ) :
    (SiegelWeil.cosetRep i : Gf D.E D.RowIndex) ∈ D.offLevelGroup :=
  mem_trivialOn.2 fun w ⟨x, hx⟩ ↦ by
    have hw : w ∈ (D.twistModulus ϑ 1).places := (Rows.places_levelModulus ..).ge ⟨.inl x, hx⟩
    simp [mem_supportedOn.1 (SiegelWeil.cosetRep i).prop, hw]

/-- The weighted translation operator for a term of the Rallis sum. -/
noncomputable def rallisTermOperator (ϑ : D.TameChar) (j : ℕ)
    (i : Gf D.E D.RowIndex ⧸ localLevel D.RowIndex (D.twistModulus ϑ 1).places.conjClosureᶜ) : D.heckeAlgebra :=
  D.rallisTermCoefficient ϑ j i • D.translatePairingOperator (D.rallisCosetRep_mem ϑ i)

/-- The matrix coefficient of the weighted translate is the corresponding term of the Rallis sum. -/
lemma rallisTermOperator_spec (ϑ : D.TameChar) (j : ℕ)
    (i : Gf D.E D.RowIndex ⧸ localLevel D.RowIndex (D.twistModulus ϑ 1).places.conjClosureᶜ)
    {s : D.RowIndex → ℤˣ} (W : Space D.E D.RowIndex s) (z y : D.PrincipalForm W) :
    D.rallisTerm ϑ j W z y i = inner ℂ z ((D.rallisTermOperator ϑ j i).val W y) := by
  let γ : Gf D.E D.RowIndex := SiegelWeil.cosetRep i
  let p := D.translatePairingOperator (D.rallisCosetRep_mem ϑ i)
  have hp := D.translatePairingOperator_spec (D.rallisCosetRep_mem ϑ i) W z y
  let coeff := D.rallisTermCoefficient ϑ j i
  calc D.rallisTerm ϑ j W z y i
      = coeff * inner ℂ z.val (W.formRep (typeKernel D.paramW s) γ y) := by
        rw [rallisTerm, SiegelWeil.cosetTerm, mul_div_right_comm]
        rfl
    _ = inner ℂ z (coeff • p.val W y) := by rw [← hp, inner_smul_right]

variable (V : Space D.E D.RowIndex s) (V' : Space D.E D.RowIndex s')

/-- The residue-matrix normalization gives the Rallis series as matrix coefficients of the
same scaled Hecke terms acting in each space of principal forms. -/
lemma hasSum_rescaled_rallisTerm [_hs : ∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap]
    (ϑ : D.TameChar) (j : ℕ) (z y : D.PrincipalForm V) :
    HasSum (fun i ↦ inner ℂ z (((D.rallisResidueMatrixCount ϑ : ℂ) •
      D.rallisTermOperator ϑ j i).val V y)) (inner ℂ z (D.rallisOperator ϑ j V y)) := by
  have h : HasSum (fun i ↦ (D.rallisResidueMatrixCount ϑ : ℂ) * D.rallisTerm ϑ j V z y i)
      (inner ℂ z (D.rallisOperator ϑ j V y)) :=
    (D.hasSum_inner_rallisOperator ϑ j V z y).congr_fun fun _ ↦ by
      unfold rallisResidueMatrixCount
      exact mul_div_cancel₀ _ NeZero.out
  simpa only [D.rallisTermOperator_spec, Subalgebra.coe_smul, Pi.smul_apply, LinearMap.smul_apply,
    ← inner_smul_right] using h

/-- Let the parameter `D.paramW` have gap `D.gap` for the signs of `V`. The series of Rallis'
formula (`New.Data.rallisOperator`) preserves the good forms of `V`, as it acts as a spherical Hecke
operator. This is its restriction to the good forms. -/
noncomputable def rallisOnGood [hs : ∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap]
    (ϑ : D.TameChar) (j : ℕ) : End ℂ (D.GoodForm V) :=
  (D.rallisOperator ϑ j V).restrict fun y hy ↦ by
    let ρ := (Pi.evalAlgHom ℂ _ V).comp ((Pi.evalAlgHom ℂ _ s).comp D.heckeAlgebra.val)
    obtain ⟨p, hp, -⟩ := ρ.exists_eq_actions_of_hasSum_inner ρ
      (fun i ↦ (D.rallisResidueMatrixCount ϑ : ℂ) • D.rallisTermOperator ϑ j i)
      (D.rallisOperator ϑ j V) (D.rallisOperator ϑ j V)
      (D.hasSum_rescaled_rallisTerm V ϑ j) (D.hasSum_rescaled_rallisTerm V ϑ j)
    rw [← hp]
    exact (D.heckeOnGood V p ⟨y, hy⟩).prop

lemma coe_rallisOnGood_apply [hs : ∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap]
    (ϑ : D.TameChar) (j : ℕ) (y : D.GoodForm V) :
    (D.rallisOnGood V ϑ j y : D.PrincipalForm V) = D.rallisOperator ϑ j V y :=
  rfl

/-- Let `V`, `V'` be hermitian spaces with signs `s`, `s'`, and let the parameter `D.paramW` have
gap `D.gap` for both. Let `D.rallisOnGood V ϑ j` be the series of Rallis' formula for the tame
character `ϑ` and the descent pair `D.descentPair ϑ j`, restricted to the good forms of `V`. It has
the same determinant as the corresponding operator on the good forms of `V'`. -/
theorem det_rallisOnGood_eq [hs : ∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap]
    [hs' : ∀ v : D.Φ, (toHCParam s' (D.paramW v)).HasGap D.gap] (ϑ : D.TameChar) (j : ℕ) :
    (D.rallisOnGood V ϑ j).det = (D.rallisOnGood V' ϑ j).det := by
  let ρ := (Pi.evalAlgHom ℂ _ V).comp ((Pi.evalAlgHom ℂ _ s).comp D.heckeAlgebra.val)
  let ρ' := (Pi.evalAlgHom ℂ _ V').comp ((Pi.evalAlgHom ℂ _ s').comp D.heckeAlgebra.val)
  obtain ⟨p, hp, hp'⟩ := ρ.exists_eq_actions_of_hasSum_inner ρ'
    (fun i ↦ (D.rallisResidueMatrixCount ϑ : ℂ) • D.rallisTermOperator ϑ j i)
    (D.rallisOperator ϑ j V) (D.rallisOperator ϑ j V')
    (D.hasSum_rescaled_rallisTerm V ϑ j) (D.hasSum_rescaled_rallisTerm V' ϑ j)
  have h_good {t : D.RowIndex → ℤˣ} (W : Space D.E D.RowIndex t)
      [ht : ∀ v : D.Φ, (toHCParam t (D.paramW v)).HasGap D.gap]
      (hW : p.val W = D.rallisOperator ϑ j W) : D.rallisOnGood W ϑ j = D.heckeOnGood W p := by
    ext y : 2
    rw [coe_rallisOnGood_apply, coe_heckeOnGood_apply, hW]
  rw [h_good V hp, h_good V' hp', D.det_heckeOnGood_eq V V']

end Data

end New
