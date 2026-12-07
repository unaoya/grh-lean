module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import AutomorphicTheory.AutomorphicForm.General.LastRowCongruence
public import AutomorphicTheory.AutomorphicForm.General.UpOperator
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.DiagonalPoints
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.EmbeddedMatrices
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ResidueTranslations
public import AutomorphicTheory.AutomorphicForm.SourceForms.ScalingPrimitives

/-! # Source-form gauge and mirabolic containment at a split level prime -/

open AutomorphicForm ClassField MatrixAlgebra NumberFields UnitaryGroups Weil

@[expose] public section


noncomputable section

open Matrix Finset Valued WithZero IsSplitLevel Gf

namespace AutomorphicForm.IsSplitLevel

/-- `directDatum M ≠ 0` iff the matrices at the level places are integral and
their last columns reduce to that of the identity. -/
private lemma directDatum_ne_zero_iff_atPlaces {E I : Type} [Field E] [CMType E]
    [Fintype I] [DecidableEq I] {N : ℕ} [Fact N.Prime]
    {places : Finset (FinPlace E)} [IsSplitLevel places N]
    (M : Matrix (I ⊕ Unit) (I ⊕ Unit) (LocProd places)) :
    directDatum M ≠ 0 ↔ ∀ w : places,
      (∀ b c : I ⊕ Unit, v (M b c w) ≤ 1) ∧
      ∀ b : I ⊕ Unit, v (M b (.inr ()) w - if b.isLeft then 0 else 1) ≤ exp (-1) := by
  simp only [directDatum_apply, ite_ne_right_iff]
  constructor
  · rintro ⟨⟨h_int, h_left, h_last⟩, -⟩ w
    refine ⟨fun b c ↦ h_int b c w, ?_⟩
    rintro (b | ⟨⟩)
    · simpa using h_left b w
    · simpa using h_last w
  · intro h
    exact ⟨⟨fun b c w ↦ (h w).1 b c, fun b w ↦ by simpa using (h w).2 (.inl b),
      fun w ↦ by simpa using (h w).2 (.inr ())⟩, one_ne_zero⟩

/-- `directDatum (atPlaces places (δ⁻¹ * k * δ)).val ≠ 0` iff `k` has integral entries
and the last row reduces to that of the identity at the chosen places, with the same
last-row condition on the inverse at their conjugates. Here `δ` is the level diagonal point. -/
private lemma directDatum_conj_levelDiagonalPoint_ne_zero_iff {E I : Type} [Field E] [CMType E]
    [Fintype I] [DecidableEq I] {N : ℕ} [Fact N.Prime]
    {places chosen : Finset (FinPlace E)} [h_level : IsSplitLevel places N]
    (h_chosen : IsSplitLevel chosen N) (k : Gf E (I ⊕ Unit)) :
    directDatum (atPlaces places
      ((levelDiagonalPoint places I chosen)⁻¹ * k * levelDiagonalPoint places I chosen)).val ≠ 0 ↔
      ∀ w ∈ places,
        (∀ b c : I ⊕ Unit, v (k.atPlace w b c) ≤ 1) ∧
        (star w ∈ chosen → ∀ b : I ⊕ Unit,
          v (((k⁻¹.atPlace (star w)).val - 1) (.inr ()) b) ≤ exp (-1)) ∧
        (w ∈ chosen → ∀ b : I ⊕ Unit, v (((k.atPlace w).val - 1) (.inr ()) b) ≤ exp (-1)) := by
  classical
  rw [directDatum_ne_zero_iff_atPlaces, Subtype.forall']
  refine forall_congr' fun w ↦ ?_
  -- Conjugation multiplies the last column by `t` and divides the last row by `t`, where `t = N`
  -- at `w ∣ π` and `t = 1` otherwise.
  let t (i : (I ⊕ Unit)) : LocField w.val :=
    if i.isLeft then 1 else if w.val ∈ chosen then N else 1
  have h_conj (b c : (I ⊕ Unit)) :
      (atPlaces places ((levelDiagonalPoint places I chosen)⁻¹ * k * levelDiagonalPoint places I chosen)).val b c w =
        (t b)⁻¹ * k.atPlace w b c * t c := by
    have h_entry : atPlaces places k b c w = k.atPlace w b c := rfl
    cases b <;> cases c <;> simp [t, ← map_inv, diagN, h_entry, apply_ite Units.val]
  -- The last row of `k⁻¹` at `w̄` is the conjugate of the last column of `k` at `w`.
  have h_star (b : (I ⊕ Unit)) : v (((k⁻¹.atPlace (star w.val)).val - 1) (.inr ()) b) =
      v (k.atPlace w b (.inr ()) - if b.isLeft then 0 else 1) := by
    rw [← v_conjLoc rfl (k.atPlace w b (.inr ()) - _)]
    cases b <;> simp [k⁻¹.atPlace_star rfl, ← map_inv]
  simp only [h_conj, h_star]
  by_cases hw : w.val ∈ chosen
  · -- Integrality of the conjugate is the congruence on the last row off the corner entry; the
    -- congruence on its last column covers the corner entry and otherwise says that the last
    -- column of `k` is integral.
    have hN : v (N : LocField w.val) = exp (-1) :=
      h_level.v_natCast w w.prop
    have h_exp : exp (-1 : ℤ) ≤ 1 := exp_le_exp.2 (by norm_num : (-1 : ℤ) ≤ 0)
    let M : Matrix (I ⊕ Unit) (I ⊕ Unit) (LocField w.val) := k.atPlace w
    -- Both sides entry by entry: upper block, last row, last column, corner, then the congruences.
    suffices h_entries : (∀ a a', v (M (.inl a) (.inl a')) ≤ 1) ∧
          (∀ a, v (M (.inr ()) (.inl a)) ≤ exp (-1)) ∧
          (∀ a, exp (-1) * v (M (.inl a) (.inr ())) ≤ 1) ∧ v (M (.inr ()) (.inr ())) ≤ 1 ∧
          (∀ a, v (M (.inl a) (.inr ())) ≤ 1) ∧ v (M (.inr ()) (.inr ()) - 1) ≤ exp (-1) ↔
        (∀ a a', v (M (.inl a) (.inl a')) ≤ 1) ∧ (∀ a, v (M (.inr ()) (.inl a)) ≤ 1) ∧
          (∀ a, v (M (.inl a) (.inr ())) ≤ 1) ∧ v (M (.inr ()) (.inr ())) ≤ 1 ∧
          (∀ a, v (M (.inr ()) (.inl a)) ≤ exp (-1)) ∧ v (M (.inr ()) (.inr ()) - 1) ≤ exp (-1) by
      simpa [M, t, hw, hN, h_chosen.star_notMem _ hw, inv_mul_le_one₀,
        mul_right_comm, Unique.forall_iff, inv_mul_cancel_of_invertible, forall_and, and_assoc,
        -WithZero.inv_exp] using h_entries
    constructor
    · rintro ⟨h_block, h_row, -, h_corner, h_col, h_cong⟩
      exact ⟨h_block, fun a ↦ (h_row a).trans h_exp, h_col, h_corner, h_row, h_cong⟩
    · rintro ⟨h_block, -, h_col, h_corner, h_row, h_cong⟩
      exact ⟨h_block, h_row, fun a ↦ mul_le_one' h_exp (h_col a), h_corner, h_col, h_cong⟩
  · -- Both sides ask for integrality and the congruence on the last column.
    have h_star_mem : star w.val ∈ chosen :=
      ((h_chosen.natCast_mem_iff _).1 (natCast_level_mem _ w.prop)).resolve_left hw
    simp [t, hw, h_star_mem]

/-- If the local mirabolic is the part of a level supported above the split prime, the
Up operator preserves vectors of that level. -/
lemma upOperator_mem_levelSpace_of_conjugatedMirabolic
    {E I W : Type} [Field E] [CMType E] [WeilData E] [Fintype I] [DecidableEq I]
    [AddCommGroup W] [Module ℂ W] {N : ℕ} [Fact N.Prime]
    (places : Finset (FinPlace E)) [IsSplitLevel places N]
    (K : Subgroup (Gf E (I ⊕ Unit))) (δ : Gf E (I ⊕ Unit))
    (h_δ : δ ∈ supportedOn (I ⊕ Unit) places)
    (h_mir : ∀ k : K, atPlaces places (δ⁻¹ * k.val * δ) ∈ mirabolic)
    (h_level : K ⊓ supportedOn (I ⊕ Unit) places =
      mirabolic.map (conjugatedLevelEmbedding places δ))
    (ρ : Representation ℂ (Gf E (I ⊕ Unit)) W)
    {φ : W} (hφ : φ ∈ levelSpace ρ K 1) :
    let π := Rep.of (X := W) (ρ.comp (conjugatedLevelEmbedding places δ))
    upOperator π φ ∈ levelSpace ρ K 1 := by
  intro π k
  let embed := conjugatedLevelEmbedding places δ
  let a := atPlaces places (δ⁻¹ * k.val * δ)
  have ha : a ∈ mirabolic := h_mir k
  have h_above {z : GL (I ⊕ Unit) (LocProd places)} (hz : z ∈ mirabolic) : embed z ∈ K := by
    have h : embed z ∈ K ⊓ supportedOn (I ⊕ Unit) places := by
      rw [h_level]
      exact ⟨z, hz, rfl⟩
    exact h.1
  let b : Gf E (I ⊕ Unit) := (embed a)⁻¹ * k.val
  have hb_away : b ∈ trivialOn (I ⊕ Unit) places := by
    have h_one : atPlaces places b = 1 := by
      simp [a, b, embed, conjugatedLevelEmbedding, mul_assoc]
    refine mem_trivialOn.2 fun w hw ↦ Units.ext (Matrix.ext fun i j ↦ ?_)
    have h_at : b.atPlace w i j = atPlaces places b i j ⟨w, hw⟩ := rfl
    rw [h_at, h_one]
    by_cases hij : i = j <;> simp [hij]
  have h_fix {g : Gf E (I ⊕ Unit)} (hg : g ∈ K) : ρ g φ = φ := by simpa using hφ ⟨g, hg⟩
  have h_commute : Commute (ρ b) (upOperator π) :=
    commute_upOperator (π := π) fun g ↦
      have h_supp : embed g ∈ supportedOn (I ⊕ Unit) places :=
        mul_mem (mul_mem h_δ (embedGL_mem_supportedOn g)) (inv_mem h_δ)
      (commute_supportedOn_trivialOn h_supp hb_away).symm.map ρ
  have hb_fix : ρ b (upOperator π φ) = upOperator π φ :=
    (LinearMap.congr_fun h_commute.eq φ).trans
      (congrArg (upOperator π) (h_fix (mul_mem (inv_mem (h_above ha)) k.prop)))
  -- The part above the prime fixes the output by the local mirabolic invariance.
  have hk : k.val = embed a * b := (mul_inv_cancel_left _ _).symm
  rw [hk, map_mul, Module.End.mul_apply, hb_fix, MonoidHom.one_apply, one_smul]
  exact mirabolic_fix_upOperator (π := π) (fun _ hg ↦ h_fix (h_above hg)) ha

/-- The local component of a last-row congruence element, in the diagonal basis,
lies in the mirabolic subgroup. -/
lemma atPlaces_conj_levelDiagonalPoint_mem_mirabolic
    {E I : Type} [Field E] [CMType E] [Fintype I] [DecidableEq I]
    {N : ℕ} [Fact N.Prime] {places chosen : Finset (FinPlace E)} [IsSplitLevel places N]
    (h_chosen : IsSplitLevel chosen N) {a : NumberField.RingOfIntegers E} {J : Subgroup (Gf E (I ⊕ Unit))}
    (hJ : J ≤ stdLevel E (I ⊕ Unit))
    (h_places : ∀ w, w ∈ chosen ↔ a ∈ w.asIdeal)
    (h_val : ∀ w ∈ chosen, w.intValuation a = exp (-1))
    (k : lastRowCongruenceLevel J a) :
    let δ := levelDiagonalPoint places I chosen
    atPlaces places (δ⁻¹ * k.val * δ) ∈ mirabolic := by
  intro δ
  have h_ne (g : lastRowCongruenceLevel J a) : directDatum
      (atPlaces places (δ⁻¹ * g.val * δ)).val ≠ 0 := by
    obtain ⟨h_level, h_row⟩ := (mem_lastRowCongruenceLevel_iff_localValuation hJ).1 g.prop
    obtain ⟨-, h_row_inv⟩ := (mem_lastRowCongruenceLevel_iff_localValuation hJ).1 g⁻¹.prop
    refine (directDatum_conj_levelDiagonalPoint_ne_zero_iff h_chosen g.val).2 fun w _ ↦
      ⟨(mem_stdLevel_iff.1 (hJ h_level) w).isIntMatrix, ?_, ?_⟩
    · intro hw i
      simpa only [Subgroup.coe_inv, h_val (star w) hw] using
        h_row_inv (star w) ((h_places (star w)).1 hw) i
    · intro hw i
      simpa only [h_val w hw] using h_row w ((h_places w).1 hw) i
  have h_ne_inv : directDatum (atPlaces places (δ⁻¹ * k.val * δ))⁻¹.val ≠ 0 := by
    simpa [mul_assoc] using h_ne k⁻¹
  let M := integralMatrixLift (mem_intGL_of_liftFn_ne (h_ne k) h_ne_inv)
  obtain ⟨h_col, hM⟩ := integralMatrixLift_spec (h_ne k) h_ne_inv
  have h_last : (reductionGL M).valᵀ (.inr ()) = lastBasisVector := (ite_ne_right_iff.1 h_col).1
  exact ⟨M, (mulVec_single_one ..).trans h_last, hM⟩

/-- The part of a last-row congruence level supported at the split level prime is
the mirabolic subgroup in the diagonal basis. -/
lemma lastRowCongruenceLevel_inf_supportedOn_eq_map_mirabolic
    {E I : Type} [Field E] [CMType E] [Fintype I] [DecidableEq I]
    {N : ℕ} [Fact N.Prime] {places chosen : Finset (FinPlace E)} [IsSplitLevel places N]
    (h_chosen : IsSplitLevel chosen N) {a : NumberField.RingOfIntegers E} {J : Subgroup (Gf E (I ⊕ Unit))}
    (hJ : J ≤ stdLevel E (I ⊕ Unit))
    (h_supported : stdLevel E (I ⊕ Unit) ⊓ supportedOn (I ⊕ Unit) places ≤ J)
    (h_places : ∀ w, w ∈ chosen ↔ a ∈ w.asIdeal)
    (h_val : ∀ w ∈ chosen, w.intValuation a = exp (-1)) :
    lastRowCongruenceLevel J a ⊓ supportedOn (I ⊕ Unit) places =
      mirabolic.map (conjugatedLevelEmbedding places (levelDiagonalPoint places I chosen)) := by
  let δ := levelDiagonalPoint places I chosen
  let embed := conjugatedLevelEmbedding places δ
  have h_embed (M : GL (I ⊕ Unit) (LocProd places)) :
      embed M ∈ supportedOn (I ⊕ Unit) places :=
    mul_mem (mul_mem (embedGL_mem_supportedOn _) (embedGL_mem_supportedOn M))
      (inv_mem (embedGL_mem_supportedOn _))
  ext g
  constructor
  · rintro ⟨h_level, h_supp⟩
    let M := atPlaces places (δ⁻¹ * g * δ)
    have h_mir : M ∈ mirabolic :=
      atPlaces_conj_levelDiagonalPoint_mem_mirabolic h_chosen hJ h_places h_val ⟨g, h_level⟩
    refine ⟨M, h_mir, ?_⟩
    have h_places_eq : atPlaces places (embed M) = atPlaces places g := by
      simp [M, embed, conjugatedLevelEmbedding, mul_assoc]
    refine eq_of_supportedOn (h_embed M) h_supp fun w hw ↦ ?_
    exact Units.ext <| Matrix.ext fun i j ↦
      congrArg (fun A : GL (I ⊕ Unit) (LocProd places) ↦ A i j ⟨w, hw⟩) h_places_eq
  · rintro ⟨M, hM, rfl⟩
    let g := embed M
    have h_supp := h_embed M
    have h_mir : atPlaces places (δ⁻¹ * g * δ) ∈ mirabolic := by
      simpa [g, embed, conjugatedLevelEmbedding, mul_assoc] using hM
    refine ⟨?_, h_supp⟩
    have h_local := (directDatum_conj_levelDiagonalPoint_ne_zero_iff h_chosen g).1
      (directDatum_ne_zero_of_mem_mirabolic h_mir)
    have h_mir_inv : atPlaces places (δ⁻¹ * g⁻¹ * δ) ∈ mirabolic := by
      simpa [mul_assoc] using inv_mem h_mir
    have h_inv := (directDatum_conj_levelDiagonalPoint_ne_zero_iff h_chosen g⁻¹).1
      (directDatum_ne_zero_of_mem_mirabolic h_mir_inv)
    have h_std : g ∈ stdLevel E (I ⊕ Unit) :=
      (mem_stdLevel_iff_of_supportedOn h_supp).2 fun w hw ↦ mem_intGL.2 ⟨(h_local w hw).1, (h_inv w hw).1⟩
    refine (mem_lastRowCongruenceLevel_iff_localValuation hJ).2
      ⟨h_supported ⟨h_std, h_supp⟩, fun w ha ↦ ?_⟩
    have hw := (h_places w).2 ha
    rw [h_val w hw]
    obtain hw_mem | hw_star : w ∈ places ∨ star w ∈ places :=
      (natCast_mem_iff (P := places) (N := N) w).1 (h_chosen.natCast_level_mem w hw)
    · exact (h_local w hw_mem).2.2 hw
    · have h_row_inv := (h_inv (star w) hw_star).2.1
      rw [star_star, inv_inv] at h_row_inv
      exact h_row_inv hw

/-- Cyclic mean-zero for a norm-one scaling at each chosen place gives local
scalar difference vectors in the conjugated action. -/
lemma mem_scalarDifferenceVectors_of_cyclicMeanZero
    {E I : Type} [Field E] [CMType E] [Fintype I] [DecidableEq I]
    {N : ℕ} [Fact N.Prime] {places chosen : Finset (FinPlace E)} [IsSplitLevel places N]
    (h_chosen : IsSplitLevel chosen N) (δ : Gf E (I ⊕ Unit))
    {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e : NumberField.InfinitePlace E → ℤ}
    {J : Subgroup (Gf E (I ⊕ Unit))} {χ : J →* ℂ}
    (z : chosen → unitary (𝔸f E)) {r : ℕ} (hr : (r : ℂ) ≠ 0)
    (h_int : ∀ u, (z u).val ∈ Ô E)
    (h_support : ∀ u, ∀ w : FinPlace E, w ≠ u.val → star w ≠ u.val → (z u).val w = 1)
    (φ : levelSpace (algFormRep κ e) J χ)
    (h_period : ∀ u, (algFormCentralRep (κ := κ) (e := e) (J := J) (χ := χ) (z u)) ^ r = 1)
    (h_sum : ∀ u, (∑ j ∈ range r, (algFormCentralRep (z u)) ^ j) φ = 0) :
    let π := Rep.of (X := AlgForm (E := E) (I ⊕ Unit) κ e)
      ((algFormRep κ e).comp (conjugatedLevelEmbedding places δ))
    φ.val ∈ scalarDifferenceVectors π := by
  intro π w
  obtain ⟨u, hu⟩ : ∃ u : chosen, w.val = u ∨ star w.val = u := by
    simpa [and_or_left, exists_or] using
      (h_chosen.natCast_mem_iff _).1 (natCast_level_mem _ w.prop)
  have h_supp_w : ∀ w' ≠ w.val, star w' ≠ w → (z u).val w' = 1 := by
    intro w' h_ne h_star_ne
    rcases hu with hu | hu
    · exact h_support u w' (by rwa [← hu]) (by rwa [← hu])
    · have h_ne' : w' ≠ ↑u := by
        intro h
        apply h_star_ne
        rw [h, ← hu, star_star]
      have h_star_ne' : star w' ≠ ↑u := by
        intro h
        exact h_ne (by simpa only [← hu, star_star] using congrArg star h)
      exact h_support u w' h_ne' h_star_ne'
  let x := splitScalarUnit places (h_int u)
  obtain ⟨hx_one, hx⟩ := splitScalarUnit_spec (n := I ⊕ Unit) w (h_int u) h_supp_w
  have hx_scalar : embedGL (inclGL (GeneralLinearGroup.scalar (I ⊕ Unit) x)) =
      scalarFin (I ⊕ Unit) (z u) := hx
  have h_conj : conjugatedLevelEmbedding places δ (inclGL (GeneralLinearGroup.scalar (I ⊕ Unit) x)) =
      scalarFin (I ⊕ Unit) (z u) := by
    rw [conjugatedLevelEmbedding_apply, hx_scalar, ← (Seesaw.commute_scalarFin δ).eq,
      mul_assoc, mul_inv_cancel, mul_one]
  let ψ := orbitPrimitive (algFormCentralRep (z u)) r φ
  have hψ : φ.val = ψ.val - algFormRep κ e (scalarFin (I ⊕ Unit) (z u)) ψ :=
    coe_orbitPrimitive_algFormCentralRep (z u) r φ hr (h_period u) (h_sum u)
  have hψ_conj := congrArg (fun g : Gf E (I ⊕ Unit) ↦ ψ.val - algFormRep κ e g ψ) h_conj
  exact ⟨x, hx_one, ψ, hψ_conj.trans hψ.symm⟩

end AutomorphicForm.IsSplitLevel

namespace AutomorphicForm

/-- The preimage of an integral lattice under the given power of an operator. -/
def integralFormPreimageOfPow {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (L : Submodule embValRing V) (U : Module.End ℂ V) (steps : ℕ) :
    Submodule embValRing V :=
  L.comap ((U ^ steps).restrictScalars embValRing)

end AutomorphicForm

end
