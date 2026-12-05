module

public import New.AutomorphicForm.SourceForms.RamificationProjection
public import New.AutomorphicForm.SourceForms.ScalingPrimitives
public import New.NumberTheory.Twists.LevelPrimeCharacters
public import AutomorphicTheory.AutomorphicForm.General.UpOperator

/-!
# Source forms and the Up operator at the level prime

The lattices `L_j` identify the local levels with mirabolic subgroups. The Up operator preserves
the source forms, and `UpIntegralForm` consists of forms sent by `Up ^ (ϱ + 1)` to source
forms integral for `L_0`.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

local instance {P : Parameters} (D : Data P) [PadicPlace D.N] :
    IsSplitLevel (P.conjugateInducedPlaces D.towerExp D.N) D.N :=
  P.isSplitLevel_conjugateInducedPlaces D.towerExp D.N (Parameters.modEq_one_of_q₂_sq (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq)

section PlacesAtLevel

open Matrix Finset Valued WithZero New IsSplitLevel Gf

namespace AutomorphicForm.IsSplitLevel

/-- The direct datum is nonzero exactly on integral matrices whose last column
reduces to that of the identity at the level places. Rewritten from
`New.Data.directDatum_ne_zero_iff`. -/
lemma directDatum_ne_zero_iff_atPlaces {E I : Type} [Field E] [CMType E]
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

/-- Conjugating by the diagonal point replaces the last-column congruence
by the last-row congruence at chosen places and the last-row congruence of the
inverse at their conjugates. Rewritten from `New.Data.directDatum_conj_ne_zero_iff`. -/
lemma directDatum_conj_levelDiagonalPoint_ne_zero_iff {E I : Type} [Field E] [CMType E]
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
Up operator preserves vectors of that level.
Rewritten from `New.Data.upOperator_mem_sourceForm`. -/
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
lies in the mirabolic subgroup. Rewritten from `New.Data.atPlaces_conj_mem_mirabolic`. -/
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
the mirabolic subgroup in the diagonal basis.
Rewritten from `New.Data.levelX_inf_supportedOn_eq_map_mirabolic`. -/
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
scalar difference vectors in the conjugated action.
Rewritten from `New.Data.mem_scalarDifferenceVectors_of_mem_ramifiedSourceForm`. -/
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
    have h_supp := h_support u
    aesop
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
  exact ⟨x, hx_one, ψ, by simp [π, h_conj, hψ]⟩

end AutomorphicForm.IsSplitLevel

/-! ## Standard data -/

namespace New.Data

variable {P : Parameters} (D : Data P) [PadicPlace D.N]

/-- Forms on `X_j` as a representation of `GL` at `Σ_N`, in a basis of `L_j`. -/
abbrev formRepAtN (j : ℕ) : Rep ℂ (GL (D.X j) (LocProd (P.conjugateInducedPlaces D.towerExp D.N))) :=
  Rep.of (X := D.FormX j)
    ((algFormRep (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a))
      (D.lastEntry j)).comp (D.conjEmbedGL j))

/-- Specialize the direct-datum criterion to the induced level places. -/
lemma directDatum_ne_zero_iff {j : ℕ} (M : Matrix (D.X j) (D.X j) (LocProd (P.conjugateInducedPlaces D.towerExp D.N))) :
    directDatum M ≠ 0 ↔ ∀ w : (P.conjugateInducedPlaces D.towerExp D.N),
      (∀ b c : D.X j, v (M b c w) ≤ 1) ∧
      ∀ b : D.X j, v (M b (.inr ()) w - if b.isLeft then 0 else 1) ≤ exp (-1) :=
  IsSplitLevel.directDatum_ne_zero_iff_atPlaces M

/-- The direct-datum criterion for conjugation by the standard level point. -/
lemma directDatum_conj_ne_zero_iff {j : ℕ} (k : Gf D.E (D.X j)) :
    directDatum (atPlaces (P.conjugateInducedPlaces D.towerExp D.N) ((D.diagPointN j)⁻¹ * k * D.diagPointN j)).val ≠ 0 ↔
      ∀ w ∈ (P.conjugateInducedPlaces D.towerExp D.N),
        (∀ b c : D.X j, v (k.atPlace w b c) ≤ 1) ∧
        (star w ∈ D.piNPlaces → ∀ b : D.X j,
          v (((k⁻¹.atPlace (star w)).val - 1) (.inr ()) b) ≤ exp (-1)) ∧
        (w ∈ D.piNPlaces → ∀ b : D.X j, v (((k.atPlace w).val - 1) (.inr ()) b) ≤ exp (-1)) :=
  IsSplitLevel.directDatum_conj_levelDiagonalPoint_ne_zero_iff
    (isSplitLevel_placesDividingLevelGenerator (Parameters.modEq_one_of_q₂_sq (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq)
      D.piN_mul_star) k

/-- Let `Σ_N = (P.conjugateInducedPlaces D.towerExp D.N)` be the conjugates of the places of `E` above `N = D.N` induced by
the embedding `ιₚ` of `[PadicPlace D.N]`, and let `δ_j = D.diagPointN j` be the point supported
above `N` that is `diag (1, …, 1, N)` at the places of `Σ_N` dividing `π = D.piN` (where `π π̄ = N`)
and `1` at the other places of `Σ_N`. Let `k` lie in `D.levelX j`, the group of finite adelic points
of the unitary group of the hermitian space `X_j` (basis `D.X j`) that lie in the integral subgroup
`D.chosenLevel` and have last row that of `1` modulo `π`. Then the components of `δ_j⁻¹ k δ_j` at
`Σ_N` lie in `mirabolic`, the group of integral invertible matrices whose last column is that of
`1` modulo `N`. -/
lemma atPlaces_conj_mem_mirabolic {j : ℕ} (k : D.levelX j) :
    atPlaces (P.conjugateInducedPlaces D.towerExp D.N) ((D.diagPointN j)⁻¹ * k.val * D.diagPointN j) ∈ mirabolic := by
  have h_mod := Parameters.modEq_one_of_q₂_sq (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq
  exact atPlaces_conj_levelDiagonalPoint_mem_mirabolic
    (I := D.InitIndex j) (N := D.N) (places := P.conjugateInducedPlaces D.towerExp D.N)
    (chosen := D.piNPlaces) (a := D.piN) (J := D.chosenLevel)
    (isSplitLevel_placesDividingLevelGenerator h_mod D.piN_mul_star)
    levelOf_le_stdLevel (fun _ ↦ mem_placesDividingLevelGenerator)
    (fun w hw ↦ Parameters.intValuation_eq_exp_neg_one_of_mul_star_eq_natCast h_mod D.piN_mul_star
      (mem_placesDividingLevelGenerator.1 hw)) k

/-- The representation `ρ = D.formRepAtN 0` is the action of matrices at `Σ_N` on algebraic
automorphic forms for the unitary group of the hermitian space `X_0`, by right translation after
conjugation by `D.diagPointN 0`. Let `φ` be a source form, one fixed by the level subgroup
`D.levelX 0`, and let it be ramified: at each prime `u` dividing `π = D.piN` (where `π π̄ = N`), its
mean over the powers of the scaling `D.scalingGenerator u` is `0`. Then `φ` is a ramified vector of
`ρ`: for each `w` in `Σ_N` it has the form `ψ - ρ x ψ`, with `x` an integral unit scalar matrix that
is `1` modulo `N` at the other places of `Σ_N`.
The name `mem_ramified_of_mem_ramifiedSourceForm` referred to the scalar difference conclusion. -/
lemma mem_scalarDifferenceVectors_of_mem_ramifiedSourceForm {φ : D.SourceForm}
    (hφ : φ ∈ D.RamifiedSourceForm) :
    φ.val ∈ scalarDifferenceVectors (D.formRepAtN 0) := by
  have h_mod := Parameters.modEq_one_of_q₂_sq (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq
  exact mem_scalarDifferenceVectors_of_cyclicMeanZero
    (isSplitLevel_placesDividingLevelGenerator h_mod D.piN_mul_star) (D.diagPointN 0)
    D.scalingGenerator D.cast_N_sub_one_ne_zero
    (fun u ↦ (D.isScalingAt_scalingGenerator u).1)
    (fun u ↦ (D.isScalingAt_scalingGenerator u).2)
    φ D.centralRep_scalingGenerator_pow_eq_one
    ((Submodule.mem_iInf _).1 (D.ramifiedSourceForm_eq_iInf_ker ▸ hφ))

/-- The part of the level of `X_j` supported above `N` is the stabiliser of the last basis
vector modulo `N`, embedded in a basis of `L_j`. -/
lemma levelX_inf_supportedOn_eq_map_mirabolic (j : ℕ) :
    D.levelX j ⊓ supportedOn (D.X j) (P.conjugateInducedPlaces D.towerExp D.N) =
      mirabolic.map (D.conjEmbedGL j) := by
  have h_mod := Parameters.modEq_one_of_q₂_sq (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq
  exact lastRowCongruenceLevel_inf_supportedOn_eq_map_mirabolic
    (I := D.InitIndex j) (N := D.N) (places := P.conjugateInducedPlaces D.towerExp D.N)
    (chosen := D.piNPlaces) (a := D.piN) (J := D.chosenLevel)
    (isSplitLevel_placesDividingLevelGenerator h_mod D.piN_mul_star)
    levelOf_le_stdLevel (D.inf_supportedOn_le_chosenLevel natCast_level_mem)
    (fun _ ↦ mem_placesDividingLevelGenerator)
    (fun w hw ↦ Parameters.intValuation_eq_exp_neg_one_of_mul_star_eq_natCast h_mod D.piN_mul_star
      (mem_placesDividingLevelGenerator.1 hw))

/-- The operator `Up = upOperator (D.formRepAtN 0)` acts on `D.FormX 0`, the algebraic automorphic
forms for the unitary group of the hermitian space `X_0`, and preserves `D.SourceForm`, the forms
fixed by the level subgroup `D.levelX 0`. -/
lemma upOperator_mem_sourceForm {φ : D.FormX 0} (hφ : φ ∈ D.SourceForm) :
    upOperator (D.formRepAtN 0) φ ∈ D.SourceForm :=
  upOperator_mem_levelSpace_of_conjugatedMirabolic
    (P.conjugateInducedPlaces D.towerExp D.N) (D.levelX 0) (D.diagPointN 0)
    (embedGL_mem_supportedOn _) (D.atPlaces_conj_mem_mirabolic (j := 0))
    (D.levelX_inf_supportedOn_eq_map_mirabolic 0)
    (algFormRep (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a))
      (D.lastEntry 0)) hφ

/-- The module `𝒜'` of the forms `φ` on `X_0` such that `Up ^ (ϱ + 1) φ` is a source form with
values integral for `L_0`, over the ring `embValRing` of complex numbers that `ιₚ` sends to `N`-adic
integers. Here `Up` is the operator `upOperator` at `Σ_N` (see `upOperator_mem_sourceForm`), and
`ϱ = D.ϱ` with `ϱ + 1 = m / 2`. The module does not depend on the twist. -/
abbrev UpIntegralForm : Submodule embValRing (D.FormX 0) :=
  let U : Module.End ℂ (D.FormX 0) := upOperator (D.formRepAtN 0)
  (IntegralFormAt D.SourceForm (D.diagPointN 0)).comap
    ((U ^ (D.ϱ + 1)).restrictScalars embValRing)

end New.Data

end PlacesAtLevel

end
