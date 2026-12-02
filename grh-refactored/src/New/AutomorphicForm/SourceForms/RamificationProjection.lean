module

public import New.AutomorphicForm.General.CentralTranslation
public import New.AutomorphicForm.General.CyclicAverages
public import New.AutomorphicForm.General.LocalScalingUnits
public import Lib.Adelic.AutomorphicForms.HeckeEigenforms
public import New.NumberTheory.Fields.FieldSizes.ArithmeticScaleBounds
public import New.Setting.ScaleAndTowerBounds
public import New.NumberTheory.Fields.LiftWeightsLevelsAndTwists
public import New.AutomorphicForm.Levels.SourceForms
public import New.NumberTheory.Fields.SplitLevel.ScalarFinAtPlace
public import New.AutomorphicForm.Levels.SourceLevelMembership
public import New.NumberTheory.Fields.ChosenPlaces.ChosenPlaceIdeal

/-!
# The ramified subspace of source forms

The central scalar actions at the primes of the level define the ramifying operator. The complementary cyclic averages give an idempotent projection onto the ramified subspace.
-/

@[expose] public section

noncomputable section

namespace New

open NumberField Matrix Finset Fintype Submodule Space

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}

namespace Data

open Representation Module Valued Subgroup

/-- Let `S` be a set of places above `N`, and take the finite adelic unitary group of the space
`X_j` of stage `j`. An integral element (`stdLevel`) with component `1` off `S` and its conjugates
lies in the principal congruence subgroup `D.chosenLevel`. -/
lemma inf_supportedOn_le_chosenLevel {P : Parameters} (D : Data P) {j : ℕ}
    {S : Set (FinPlace D.E)} (hS : ∀ w ∈ S, ↑D.N ∈ w.asIdeal) :
    stdLevel D.E (D.X j) ⊓ Gf.supportedOn (D.X j) S ≤ D.chosenLevel :=
  (inf_supportedOn_le_principalLevel fun w hw ↦ D.not_isChosen_of_N_mem (hS w hw)).trans
    (D.principalLevel_le_chosenLevel dvd_rfl)

/-- The scalings at a prime `w` dividing `π = D.piN`: the integral ideles of norm one that are `1`
off `w` and its conjugate. -/
def IsScalingAt {P : Parameters} (D : Data P) (w : D.piNPlaces) (z : unitary (𝔸f D.E)) : Prop :=
  z.val ∈ Ô D.E ∧ ∀ u : FinPlace D.E, u ≠ w.val → star u ≠ w.val → z.val u = 1

open scoped Classical in
/-- The least natural representative modulo `D.N` with full multiplicative order at `w`. -/
noncomputable def scalingResidue {P : Parameters} (D : Data P) (w : D.piNPlaces) : ℕ :=
  letI : Fintype (ResField w.val) := Fintype.ofFinite _
  have h_card : Fintype.card (ResField w.val) = D.N := by
    rw [Fintype.card_eq_nat_card, card_ResField, D.isSplitLevel_piNPlaces.q_eq w w.property]
  Nat.find (exists_natCast_orderOf_eq_natCard_units D.N_prime h_card)

open scoped Classical in
/-- The fixed residue is less than `D.N`, is nonzero at `w`, and generates the residue-field
unit group. -/
lemma scalingResidue_spec {P : Parameters} (D : Data P) (w : D.piNPlaces) :
    D.scalingResidue w < D.N ∧ (D.scalingResidue w : ResField w.val) ≠ 0 ∧
      orderOf (D.scalingResidue w : ResField w.val) = Nat.card (ResField w.val)ˣ := by
  let _ : Fintype (ResField w.val) := Fintype.ofFinite _
  have h_card : Fintype.card (ResField w.val) = D.N := by
    rw [Fintype.card_eq_nat_card, card_ResField, D.isSplitLevel_piNPlaces.q_eq w w.property]
  exact Nat.find_spec (exists_natCast_orderOf_eq_natCard_units D.N_prime h_card)

/-- The norm-one idele from the local unit given by the least residue of full order at `w`.
Its values off `w` and its conjugate are one. -/
def scalingGenerator {P : Parameters} (D : Data P) (w : D.piNPlaces) : unitary (𝔸f D.E) :=
  divStar (locIdele w (localUnitOfNatResidueNeZero w.val (D.scalingResidue w)
    (D.scalingResidue_spec w).2.1))

/-- The scaling is integral and supported at the indicated conjugate pair. -/
lemma isScalingAt_scalingGenerator {P : Parameters} (D : Data P) (w : D.piNPlaces) :
    D.IsScalingAt w (D.scalingGenerator w) :=
  divStar_locIdele_mem_Ô_and_eq_one w.val _

/-- The `i`-th power of the component at `w` is congruent to one modulo `w`
if and only if `D.N - 1` divides `i`. -/
lemma valuation_scalingGenerator_pow_sub_one_lt_one_iff {P : Parameters} (D : Data P)
    (w : D.piNPlaces) (i : ℕ) :
    v ((D.scalingGenerator w).val w ^ i - 1) < 1 ↔ D.N - 1 ∣ i := by
  have h_split : star w.val ≠ w.val :=
    (ne_of_mem_of_not_mem w.property (D.isSplitLevel_piNPlaces.star_notMem w w.property)).symm
  rw [scalingGenerator, valuation_divStar_locIdele_pow_sub_one_lt_one_iff _ _ h_split,
    orderOf_localUnitOfNatResidueNeZero, (D.scalingResidue_spec w).2.2, Nat.card_units,
    card_ResField, D.isSplitLevel_piNPlaces.q_eq w w.property]

/-- The scalar matrix of a scaling `z` at `w` (integral, and `1` off `w` and its conjugate) lies in
the maximal compact subgroup at `w`. -/
lemma scalarFin_mem_maxCompactAt_of_isScalingAt {P : Parameters} (D : Data P) (w : D.piNPlaces)
    (ι : Type) [Fintype ι] [DecidableEq ι] {z : unitary (𝔸f D.E)} (hz : D.IsScalingAt w z) :
    scalarFin ι z ∈ maxCompactAt ι w := by
  obtain ⟨h_int, h_supp⟩ := hz
  refine ⟨mem_stdLevel.2 fun i j ↦ ?_, Gf.mem_supportedOn.2 fun u hu hu_star ↦ Units.ext ?_⟩
  · simp [scalarFin, diagonal_apply, ite_mem, h_int]
  · rw [scalarFin_atPlace, h_supp u hu hu_star]
    exact diagonal_one

/-- The scalar matrix of the chosen scaling `z_w = D.scalingGenerator w` lies in the maximal compact
subgroup at `w`. -/
lemma scalarFin_scalingGenerator_mem_maxCompactAt {P : Parameters} (D : Data P) (w : D.piNPlaces)
    (ι : Type) [Fintype ι] [DecidableEq ι] :
    scalarFin ι (D.scalingGenerator w) ∈ maxCompactAt ι w :=
  D.scalarFin_mem_maxCompactAt_of_isScalingAt w ι (D.isScalingAt_scalingGenerator w)

/-- The scalar matrix, of size `D.X j`, of the chosen scaling `z_w = D.scalingGenerator w` lies in
the principal congruence subgroup `D.chosenLevel`. -/
lemma scalarFin_scalingGenerator_mem_chosenLevel {P : Parameters} (D : Data P) {j : ℕ}
    (w : D.piNPlaces) :
    scalarFin (D.X j) (D.scalingGenerator w) ∈ D.chosenLevel :=
  D.inf_supportedOn_le_chosenLevel (by simp [D.isSplitLevel_piNPlaces.natCast_level_mem])
    (D.scalarFin_scalingGenerator_mem_maxCompactAt w _)

/-- Let `D` be admissible data (`New.Data`), with CM field `E = D.E`, prime `N = D.N` and integer
`π = D.piN` of `E` with `π π̄ = N`, and let `w` be a prime dividing `π`. The chosen scaling
`z_w = D.scalingGenerator w` is an integral finite idele with `z_w z̄_w = 1` that is `1` off `w` and
its conjugate and has order `N - 1` modulo `w`; `scalarFin (D.X j) z_w` is its scalar matrix with
rows indexed by `D.X j`. The `i`-th power of this matrix lies in the level `D.levelX j` if and only
if `N - 1` divides `i`. -/
lemma scalarFin_scalingGenerator_pow_mem_levelX_iff {P : Parameters} (D : Data P) {j : ℕ}
    (w : D.piNPlaces) (i : ℕ) :
    scalarFin (D.X j) (D.scalingGenerator w) ^ i ∈ D.levelX j ↔ D.N - 1 ∣ i := by
  rw [← D.valuation_scalingGenerator_pow_sub_one_lt_one_iff w i, mem_levelX,
    and_iff_right (pow_mem (D.scalarFin_scalingGenerator_mem_chosenLevel w) i)]
  have h_lt (x : WithZero (Multiplicative ℤ)) : x < 1 ↔ x ≤ .exp (-1) := by
    simp [← WithZero.lt_mul_exp_iff_le, ← WithZero.exp_add]
  -- At a place `u` the matrix `z_w ^ i - 1` is the scalar `(z_w u) ^ i - 1`.
  have h_entry (u : FinPlace D.E) :
      ((scalarFin (D.X j) (D.scalingGenerator w) ^ i).atPlace u).val - 1 =
        Matrix.diagonal fun _ ↦ (D.scalingGenerator w).val u ^ i - 1 := by
    simp [← map_pow, scalarFin_atPlace, ← diagonal_one, diagonal_sub]
  simp only [h_entry, h_lt]
  -- The congruence at `w` is the condition on the right; at the other `u ∣ π` the scaling is `1`.
  refine ⟨fun h_cong ↦ ?_, fun h_cong u hu b ↦ ?_⟩
  · simpa only [diagonal_apply_eq] using h_cong w w.property (.inr ())
  obtain rfl | hne := eq_or_ne u w
  · cases b <;> simp [h_cong]
  · have h_star : star u ≠ w := fun h_eq ↦
      D.isSplitLevel_piNPlaces.star_notMem u hu (by simpa only [h_eq] using w.property)
    simp [(D.isScalingAt_scalingGenerator w).2 u hne h_star]

/-- The representation of the norm-one finite adeles U(1)(𝔸_f) on source forms, by right translation
by scalar matrices. -/
def centralRep {P : Parameters} (D : Data P) : Representation ℂ (unitary (𝔸f D.E)) D.SourceForm :=
  algFormCentralRep

/-- On the underlying forms, `z` acts by right translation by its scalar matrix. -/
lemma coe_centralRep_apply {P : Parameters} (D : Data P) (z : unitary (𝔸f D.E)) (φ : D.SourceForm) :
    (D.centralRep z φ).val = algFormRep D.columnCount (D.lastEntry 0) (scalarFin (D.X 0) z) φ.val :=
  rfl

/-- Let `D` be admissible data for the parameters `P`, with CM field `E = D.E`, prime `N = D.N` and
integer `π = D.piN` of `E` with `π π̄ = N`, and let `w` be a prime dividing `π`. The finite adelic
unitary group of `X_j` acts by right translation (`algFormRep`) on the algebraic forms whose weight
at each infinite place `τ` has `D.columnCount τ h` columns of height `h` and last entry
`D.lastEntry j τ`; `levelSpace` is the subspace fixed by the level `D.levelX j`. On it a finite
idele `z` with `z z̄ = 1` acts by translation by its scalar matrix (`algFormCentralRep`). For
`z = D.scalingGenerator w`, which is `1` off `w` and its conjugate and has order `N - 1` modulo `w`,
the `(N - 1)`-th power of this operator is the identity. -/
lemma algFormCentralRep_scalingGenerator_pow {P : Parameters} (D : Data P) {j : ℕ}
    (w : D.piNPlaces) :
    (algFormCentralRep (D.scalingGenerator w) :
      End ℂ (D.LevelFormX j)) ^ (D.N - 1) =
        1 := by
  refine LinearMap.ext fun φ ↦ Subtype.ext ?_
  have h_mem : scalarFin (D.X j) (D.scalingGenerator w) ^ (D.N - 1) ∈ D.levelX j :=
    (D.scalarFin_scalingGenerator_pow_mem_levelX_iff w (D.N - 1)).2 dvd_rfl
  rw [← map_pow] at h_mem ⊢
  rw [coe_algFormCentralRep_apply]
  simpa using mem_levelSpace.1 φ.property ⟨_, h_mem⟩

lemma centralRep_scalingGenerator_pow_eq_one {P : Parameters} (D : Data P) (w : D.piNPlaces) :
    D.centralRep (D.scalingGenerator w) ^ (D.N - 1) = 1 :=
  D.algFormCentralRep_scalingGenerator_pow w

lemma cast_N_sub_one_ne_zero {P : Parameters} (D : Data P) : (↑(D.N - 1) : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.2 (Nat.sub_ne_zero_of_lt D.N_prime.one_lt)

/-- The projection `∏ w, (1 - q_w)` on source forms, with `q_w` the average of the first
`N - 1` powers of the central action of `D.scalingGenerator w`. The factors commute because
they are images of elements of the commutative group algebra. -/
def ramifiedSourceProjection {P : Parameters} (D : Data P) : Module.End ℂ D.SourceForm :=
  D.centralRep.asAlgebraHom (∏ w : D.piNPlaces,
    (1 - cyclicAverage (.of ℂ _ (D.scalingGenerator w)) (D.N - 1)))

/-- The product `∏ w, (1 - q_w)` projects onto the common kernel of the cyclic sums. -/
private lemma ramifiedSourceProjection_isProj {P : Parameters} (D : Data P) :
    LinearMap.IsProj (⨅ w : D.piNPlaces, LinearMap.ker (∑ i ∈ range (D.N - 1),
      D.centralRep (D.scalingGenerator w) ^ i)) D.ramifiedSourceProjection := by
  classical
  let ρ := D.centralRep.asAlgebraHom
  let factor (w : D.piNPlaces) : MonoidAlgebra ℂ (unitary (𝔸f D.E)) :=
    1 - cyclicAverage (.of ℂ _ (D.scalingGenerator w)) (D.N - 1)
  let q (w : D.piNPlaces) := cyclicAverage (D.centralRep (D.scalingGenerator w)) (D.N - 1)
  have h_factor (w : D.piNPlaces) : ρ (factor w) = 1 - q w := by
    simp only [factor, q, ρ, map_sub, map_one, map_cyclicAverage,
      Representation.asAlgebraHom_of]
  have h_ker (w : D.piNPlaces) (φ : D.SourceForm) :
      q w φ = 0 ↔ (∑ i ∈ range (D.N - 1), D.centralRep (D.scalingGenerator w) ^ i) φ = 0 := by
    simp only [q, cyclicAverage, LinearMap.smul_apply, smul_eq_zero,
      inv_ne_zero D.cast_N_sub_one_ne_zero, false_or]
  constructor
  · intro ψ
    refine (Submodule.mem_iInf _).2 fun w ↦ LinearMap.mem_ker.mpr ((h_ker w _).1 ?_)
    have hq : IsIdempotentElem (q w) :=
      cyclicAverage_isIdempotentElem D.cast_N_sub_one_ne_zero
        (D.centralRep_scalingGenerator_pow_eq_one w)
    rw [ramifiedSourceProjection, prod_eq_mul_prod_compl w, map_mul, h_factor,
      ← Module.End.mul_apply, ← mul_assoc, hq.mul_one_sub_self, zero_mul, LinearMap.zero_apply]
  · intro φ hφ
    have h_fixed (s : Finset D.piNPlaces) : ρ (∏ w ∈ s, factor w) φ = φ := by
      induction s using cons_induction with
      | empty => simp only [Finset.prod_empty, map_one, Module.End.one_apply]
      | cons w s hw ih =>
        have h_zero : q w φ = 0 := (h_ker w φ).2 ((Submodule.mem_iInf _).1 hφ w)
        simp only [prod_cons, map_mul, Module.End.mul_apply, ih, h_factor,
          LinearMap.sub_apply, Module.End.one_apply, h_zero, sub_zero]
    exact h_fixed univ

/-- Reapplying the ramified source projection does not change its image vectors. -/
lemma ramifiedSourceProjection_isIdempotentElem {P : Parameters} (D : Data P) :
    IsIdempotentElem D.ramifiedSourceProjection :=
  (ramifiedSourceProjection_isProj D).isIdempotentElem

/-- The ramified source forms, cut out in the level `D.levelX 0` by the projection
`∏ w, (1 - q_w)` that kills the cyclic mean at each prime `w ∣ π`. -/
def RamifiedSourceForm {P : Parameters} (D : Data P) : Submodule ℂ D.SourceForm :=
  projectedLevelSpace (algFormRep D.columnCount (D.lastEntry 0)) (D.levelX 0) 1
    D.ramifiedSourceProjection D.ramifiedSourceProjection_isIdempotentElem

/-- The ramified source forms are exactly the vectors killed by every cyclic sum at `w ∣ π`. -/
lemma ramifiedSourceForm_eq_iInf_ker {P : Parameters} (D : Data P) :
    D.RamifiedSourceForm =
      ⨅ w : D.piNPlaces, LinearMap.ker (∑ i ∈ range (D.N - 1),
        D.centralRep (D.scalingGenerator w) ^ i) :=
  (ramifiedSourceProjection_isProj D).range

/-- The product over `w ∈ s` of the operators `1 - z_w` on source forms, where
`z_w = D.scalingGenerator w` acts through `D.centralRep`. -/
def ramifyingOp {P : Parameters} (D : Data P) (s : Finset D.piNPlaces) :
    Module.End ℂ D.SourceForm :=
  D.centralRep.asAlgebraHom (∏ w ∈ s, (1 - .of ℂ _ (D.scalingGenerator w)))

/-- For admissible data `D`, let `π = D.piN` be the integer of `E` with `π π̄ = N`, the prime `D.N`.
For each prime `w` dividing `π` the chosen scaling `z_w = D.scalingGenerator w` acts on source forms
by right translation by its scalar matrix. The ramified source forms, those whose translates by
`z_w ^ i`, `0 ≤ i < N - 1`, have sum `0` for each `w`, are the image of `D.ramifyingOp univ`, the
product of the operators `1 - z_w` over all `w` dividing `π`. -/
lemma ramifiedSourceForm_eq_range {P : Parameters} (D : Data P) :
    D.RamifiedSourceForm = (D.ramifyingOp univ).range :=
  D.ramifiedSourceForm_eq_iInf_ker.trans
    (iInf_ker_sum_pow_eq_range D.centralRep D.scalingGenerator D.cast_N_sub_one_ne_zero
      D.centralRep_scalingGenerator_pow_eq_one)

/-- If a level `K` contains the scalar matrix of the chosen scaling `z_w = D.scalingGenerator w`,
then the index in `K` of its intersection with the level `D.levelX 0` is at least `N - 1`. -/
lemma N_sub_one_le_relIndex_levelX {P : Parameters} (D : Data P) (w : D.piNPlaces)
    {K : Subgroup (Gf D.E (D.X 0))} [hK : IsLevel K]
    (h_mem : scalarFin (D.X 0) (D.scalingGenerator w) ∈ K) :
    D.N - 1 ≤ (D.levelX 0).relIndex K := by
  -- Some power `z_w ^ i` with `0 < i ≤ index` lies in `levelX 0`, and then `N - 1 ∣ i`.
  obtain ⟨i, hi_pos, hi_le, hi_mem, -⟩ := exists_pow_mem_of_relIndex_ne_zero
    (hK.isCompact.relIndex_ne_zero D.isLevel_levelX.isOpen) h_mem
  exact (Nat.le_of_dvd hi_pos
    ((D.scalarFin_scalingGenerator_pow_mem_levelX_iff w i).1 hi_mem)).trans hi_le

/-- For admissible data `D`, a source form `φ` fixed by the norm-one finite idele `z` under
`D.centralRep` is fixed by right translation by the group generated by `D.levelX 0` and the scalar
matrix `scalarFin (D.X 0) z`. -/
lemma coe_mem_levelSpace_sup_zpowers {P : Parameters} (D : Data P) {z : unitary (𝔸f D.E)}
    {φ : D.SourceForm} (hφ : D.centralRep z φ = φ) :
    φ.val ∈ levelSpace (algFormRep D.columnCount (D.lastEntry 0))
      (D.levelX 0 ⊔ zpowers (scalarFin (D.X 0) z)) := by
  exact mem_levelSpace_sup_zpowers_iff.2
    ⟨φ.prop, (coe_centralRep_apply D z φ).symm.trans (congrArg Subtype.val hφ)⟩

/-- The level generated by the source level and the scalar at the selected place. -/
def scalingLevel {P : Parameters} (D : Data P) (w : D.piNPlaces) : Subgroup (Gf D.E (D.X 0)) :=
  D.levelX 0 ⊔ zpowers (scalarFin (D.X 0) (D.scalingGenerator w))

/-- Both the source level and the selected scalar are contained in the chosen level. -/
lemma scalingLevel_le_chosenLevel {P : Parameters} (D : Data P) (w : D.piNPlaces) :
    D.scalingLevel w ≤ D.chosenLevel :=
  sup_le inf_le_left (zpowers_le.2 (D.scalarFin_scalingGenerator_mem_chosenLevel w))

instance isLevel_scalingLevel {P : Parameters} (D : Data P) (w : D.piNPlaces) :
    IsLevel (D.scalingLevel w) :=
  ⟨(D.scalingLevel_le_chosenLevel w).trans levelOf_le_stdLevel,
    isOpen_mono le_sup_left D.isLevel_levelX.isOpen⟩

/-- The relative index of the original source level in the level enlarged by the selected scalar. -/
def scalingRelIndex {P : Parameters} (D : Data P) (w : D.piNPlaces) : ℕ :=
  (D.levelX 0).relIndex (D.scalingLevel w)

/-- The relative index is at least the order of the selected scalar modulo the source level. -/
lemma N_sub_one_le_scalingRelIndex {P : Parameters} (D : Data P) (w : D.piNPlaces) :
    D.N - 1 ≤ D.scalingRelIndex w :=
  D.N_sub_one_le_relIndex_levelX w (K := D.scalingLevel w) (zpowers_le.1 le_sup_right)

/-- Replacing the relative index by `N - 1` increases its reciprocal. -/
lemma inv_scalingRelIndex_le_inv_N_sub_one {P : Parameters} (D : Data P) (w : D.piNPlaces) :
    (D.scalingRelIndex w : ℝ)⁻¹ ≤ (D.N - 1 : ℝ)⁻¹ := by
  have hN : (0 : ℝ) < D.N - 1 := sub_pos.2 (Nat.one_lt_cast.2 D.N_prime.one_lt)
  have h_index : (D.N - 1 : ℝ) ≤ D.scalingRelIndex w :=
    (Nat.cast_pred D.N_prime.pos).symm.trans_le (Nat.cast_le.2 (D.N_sub_one_le_scalingRelIndex w))
  exact (inv_le_inv₀ (hN.trans_le h_index) hN).2 h_index

/-- The source forms fixed by the selected scalar have dimension equal to the original dimension
divided by the index of the source level in the level generated with that scalar. -/
lemma finrank_ker_one_sub_scalingGenerator_eq {P : Parameters} (D : Data P) (w : D.piNPlaces) :
    (finrank ℂ (1 - D.centralRep (D.scalingGenerator w)).ker : ℝ) =
      (D.scalingRelIndex w : ℝ)⁻¹ * finrank ℂ D.SourceForm := by
  have h_rank : Fintype.card (D.X 0) ≤ 2 * D.n D.m := by
    rw [card_X]
    exact (D.n_mono D.m.zero_le).trans (Nat.le_mul_of_pos_left _ two_pos)
  have h_free : ∀ g : Gf D.E (D.X 0), classAut stdRatPoints (D.scalingLevel w) g = ⊥ :=
    D.classAut_eq_bot_of_le_chosenLevel (D.scalingLevel_le_chosenLevel w) h_rank
  let : IsLevel (D.levelX 0 ⊔ zpowers (scalarFin (D.X 0) (D.scalingGenerator w))) :=
    D.isLevel_scalingLevel w
  have h_dim : (D.scalingRelIndex w : ℝ) *
      finrank ℂ (1 - D.centralRep (D.scalingGenerator w)).ker =
      finrank ℂ D.SourceForm :=
    finrank_ker_one_sub_algFormCentralRep_mul_relIndex
      (κ := D.columnCount) (e := D.lastEntry 0) (J := D.levelX 0)
      (D.scalingGenerator w) D.classAut_levelX_zero_eq_bot h_free
  have h_index : 0 < D.scalingRelIndex w :=
    (Nat.sub_pos_of_lt D.N_prime.one_lt).trans_le (D.N_sub_one_le_scalingRelIndex w)
  rw [← div_eq_inv_mul, eq_div_iff (Nat.cast_ne_zero.mpr h_index.ne'), mul_comm]
  exact h_dim

/-- For admissible data `D`, let `w` be a prime of `E` dividing `π = D.piN`, where `π π̄ = N` is the
prime `D.N`. The chosen scaling `z_w = D.scalingGenerator w` acts on the space `D.SourceForm` of
source forms through `D.centralRep`, by right translation by its scalar matrix. The source forms
fixed by `z_w` form a subspace of dimension at most `1 / (N - 1)` times the dimension of all source
forms. -/
lemma finrank_ker_one_sub_scalingGenerator_le {P : Parameters} (D : Data P) (w : D.piNPlaces) :
    finrank ℂ (1 - D.centralRep (D.scalingGenerator w)).ker ≤
      (D.N - 1 : ℝ)⁻¹ * finrank ℂ D.SourceForm := by
  rw [D.finrank_ker_one_sub_scalingGenerator_eq w]
  exact mul_le_mul_of_nonneg_right (D.inv_scalingRelIndex_le_inv_N_sub_one w) (Nat.cast_nonneg _)

lemma ramifyingOp_empty {P : Parameters} (D : Data P) : D.ramifyingOp ∅ = 1 := by
  simp [ramifyingOp]

/-- Adding a prime `w ∉ s` to `s` multiplies `D.ramifyingOp s` on the left by `1 - z_w`, where
`z_w = D.scalingGenerator w` acts on source forms through `D.centralRep`. -/
lemma ramifyingOp_cons {P : Parameters} (D : Data P) (w : D.piNPlaces) {s : Finset D.piNPlaces}
    (hw : w ∉ s) :
    D.ramifyingOp (cons w s hw) = (1 - D.centralRep (D.scalingGenerator w)) * D.ramifyingOp s := by
  simp [ramifyingOp]

/-- The kernel of the ramifying operator loses at most the sum of the proportions fixed by the
individual scalar actions. -/
lemma finrank_ker_ramifyingOp_le_sum {P : Parameters} (D : Data P) (s : Finset D.piNPlaces) :
    finrank ℂ (D.ramifyingOp s).ker ≤
      (∑ w ∈ s, (D.scalingRelIndex w : ℝ)⁻¹) * finrank ℂ D.SourceForm := by
  induction s using cons_induction with
  | empty => simp [ramifyingOp_empty, End.one_eq_id]
  | cons w s hw ih =>
    have h_ker : finrank ℂ (D.ramifyingOp (cons w s hw)).ker ≤
        finrank ℂ (1 - D.centralRep (D.scalingGenerator w)).ker +
          finrank ℂ (D.ramifyingOp s).ker := by
      rw [D.ramifyingOp_cons w hw]
      exact finrank_ker_mul_le _ _
    calc (finrank ℂ (D.ramifyingOp (cons w s hw)).ker : ℝ)
        ≤ finrank ℂ (1 - D.centralRep (D.scalingGenerator w)).ker +
            finrank ℂ (D.ramifyingOp s).ker := by exact_mod_cast h_ker
      _ ≤ (D.scalingRelIndex w : ℝ)⁻¹ * finrank ℂ D.SourceForm +
            (∑ u ∈ s, (D.scalingRelIndex u : ℝ)⁻¹) * finrank ℂ D.SourceForm :=
          add_le_add (D.finrank_ker_one_sub_scalingGenerator_eq w).le ih
      _ = _ := by rw [sum_cons, add_mul]

/-- The kernel of the ramifying operator loses at most `#s / (N - 1)` of the source dimension. -/
lemma finrank_ker_ramifyingOp_le {P : Parameters} (D : Data P) (s : Finset D.piNPlaces) :
    finrank ℂ (D.ramifyingOp s).ker ≤ #s * ((D.N - 1 : ℝ)⁻¹ * finrank ℂ D.SourceForm) := by
  calc
    _ ≤ (∑ w ∈ s, (D.scalingRelIndex w : ℝ)⁻¹) * finrank ℂ D.SourceForm :=
      D.finrank_ker_ramifyingOp_le_sum s
    _ ≤ (∑ _w ∈ s, (D.N - 1 : ℝ)⁻¹) * finrank ℂ D.SourceForm :=
      mul_le_mul_of_nonneg_right
        (sum_le_sum fun w _ ↦ D.inv_scalingRelIndex_le_inv_N_sub_one w) (Nat.cast_nonneg _)
    _ = _ := by simp [sum_const, nsmul_eq_mul, mul_assoc]

end Data

end New

end
