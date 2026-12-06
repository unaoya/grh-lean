module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.DefiniteDeltaForms
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.AlgebraicLevelFamilies
public import AutomorphicTheory.AutomorphicForm.General.ShortForms
public import AutomorphicTheory.AutomorphicForm.General.ShortLevelForms
public import AutomorphicTheory.AutomorphicForm.General.ChosenPlaceLevel
public import KeyTheorems.ChainVolume.ComparisonOperators.GluingData

/-!
# Initial algebraic forms for the last path

The lower delta form and the upper level form give the initial algebraic forms.
The chosen residue fields control class stabilizers and the spanning by short
upper forms. The levels, local gauges and conjugate Weyl norms are compatible
with the initial forms used in the period.

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm DiscreteSeries NumberFields PadicHodge SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

open ChainVolume

open ThetaLift

open Exchange

open ThetaLift.Rows Rows ThetaLift.Rows

open Fintype NumberField in
/-- A level inside a principal level has trivial class stabilizers if the principal
generator is divisible by an integer in a family of distinct places of common
residue cardinality exceeding the square of the doubled rank. -/
lemma AutomorphicForm.classAut_eq_bot_of_le_principalLevel_of_sq_lt_common_residueCard
    {E n I : Type} [Field E] [CMType E] [Nontrivial (InfinitePlace E)]
    [Fintype n] [DecidableEq n] [Fintype I] {w : I → FinPlace E}
    (hw : w.Injective) (h_card : card I = Core.numInfPlaces E) {q : ℕ}
    (h_q : ∀ i, (w i).q = q) (h_rank : (2 * card n) ^ 2 < q)
    {a gen : RingOfIntegers E} (h_mem : ∀ i, gen ∈ (w i).asIdeal) (h_dvd : gen ∣ a)
    {K : Subgroup (Gf E n)} (h_level : K ≤ principalLevel n a) (g : Gf E n) :
    classAut stdRatPoints K g = ⊥ :=
  classAut_eq_bot_of_sq_lt_common_residueCard hw h_card h_q h_rank
    (h_level.trans (principalLevel_le_levelOf_of_dvd h_mem h_dvd)) g

open NumberField Fintype in
/-- When the chosen residue fields are large enough for the rank, short integral
forms span the principal-level space. -/
lemma UnitaryGroups.Space.span_isIntegralAndWeylNormSqLe_principalLevel_of_chosenPlaces
    {E n I : Type} [Field E] [CMType E] [Nontrivial (InfinitePlace E)]
    [Fintype n] [DecidableEq n] [Nonempty n] [Fintype I]
    {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
    {l : InfinitePlace E → n → ℤ} {s : n → ℤˣ}
    (V : Space E n s) [V.IsStd] (h : IsHCParam (n := n) κ e l)
    {gen : RingOfIntegers E} [Fact (gen ≠ 0)] (depth : ℕ) [NeZero depth]
    (w : I → FinPlace E) (h_injective : w.Injective) (h_mem : ∀ i, gen ∈ (w i).asIdeal)
    (h_card : card I = Core.numInfPlaces E) {q : ℕ}
    (h_q : ∀ i, (w i).q = q) (h_size : (2 * card n) ^ 2 < q)
    {N M : ℕ} [NeZero N] (hN : ↑N ∈ differentIdeal ℤ (RingOfIntegers E))
    (hM : card n * card (InfinitePlace E) + boxes κ (card n) ≤ M)
    {B : ℝ} (hB : (shortBasisConst E n N : ℝ) ^ (6 * M) ≤ B) :
    Submodule.span ℂ {y : levelSpace (V.formRep (FormKernel.ofWeight V κ e h))
        (principalLevel n (gen ^ depth)) |
      IsIntegralAndWeylNormSqLe B ((V.algFormEquiv h (principalLevel n (gen ^ depth))).symm y).1} = ⊤ := by
  have : Fact (gen ^ depth ≠ 0) := ⟨pow_ne_zero _ Fact.out⟩
  exact V.span_isIntegralAndWeylNormSqLe_levelSpace h
    (AutomorphicForm.classAut_eq_bot_of_le_principalLevel_of_sq_lt_common_residueCard
      h_injective h_card h_q h_size h_mem (dvd_pow_self gen (NeZero.ne depth)) le_rfl)
    hN hM hB

namespace UnitaryGroups.Space

open NumberField Rows

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
  {l : InfinitePlace E → n → ℤ} {s : n → ℤˣ}

/-- The algebraic delta form is fixed by any subgroup of the level used to construct it. -/
lemma toAlgForm_automorphicDeltaForm_mem_levelSpace
    (V : Space E n s) [V.IsStd] (h : IsHCParam κ e l) (K : Subgroup (Gf E n))
    [HasFiniteType (stdEmbFin (E := E) (n := n)).range K]
    (x : Gf E n) (v : WeylIndex n κ → ℂ) {K' : Subgroup (Gf E n)} (hK : K' ≤ K) :
    V.toAlgForm h (V.automorphicDeltaForm h K x v) ∈ levelSpace (algFormRep κ e) K' := by
  let δ := deltaForm (K := K) stdEmbFin ((stdSpace E n).weightRep κ e) 1 x v
  erw [V.toAlgForm_automorphicDeltaForm h K x v]
  exact levelSpace_anti hK δ.2

/-- For an integral point and an integer vector the delta form has local gauge at most one. -/
lemma weylGauge_toAlgForm_automorphicDeltaForm_le_one
    (V : Space E n s) [V.IsStd] (h : IsHCParam κ e l) (K : Subgroup (Gf E n))
    [IsLevel K] [HasFiniteType (stdEmbFin (E := E) (n := n)).range K]
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (x : Gf E n) (hx : x ∈ integralAbove n p)
    (v : WeylIndex n κ → ℤ) (g : Gf E n) :
    weylGauge κ e g ((V.toAlgForm h (V.automorphicDeltaForm h K x (fun i ↦ v i))).val g) ≤ 1 := by
  erw [V.toAlgForm_automorphicDeltaForm h K x (fun i ↦ v i)]
  refine (weylGauge_deltaForm_le (n := n) (by simp)).trans ?_
  simp [IsUltrametricDist.norm_intCast_le_one, weylGauge_le_one_iff, hx]

/-- At a class with trivial stabilizer the delta form has conjugate norm at most that of its vector. -/
private lemma weylNormSq_toAlgForm_automorphicDeltaForm_le
    (V : Space E n s) [V.IsStd] (h : IsHCParam κ e l) (K : Subgroup (Gf E n))
    [HasFiniteType (stdEmbFin (E := E) (n := n)).range K]
    (x : Gf E n) (h_free : classAut stdRatPoints K x = ⊥)
    (v : WeylIndex n κ → ℂ) (σ : ℂ ≃+* ℂ) (g : Gf E n) :
    weylNormSq (σ ∘ (V.toAlgForm h (V.automorphicDeltaForm h K x v)).val g) ≤ weylNormSq (σ ∘ v) := by
  erw [V.toAlgForm_automorphicDeltaForm h K x v]
  refine (weylNormSq_deltaForm_le (n := n) (by simp) σ x v g).trans ?_
  simp [h_free]

/-- The delta form has conjugate Weyl norm bounded by that of its vector when
the level has sufficiently large residue fields at a subfamily of chosen places. -/
lemma weylNormSq_toAlgForm_automorphicDeltaForm_le_of_chosenPlaces
    {E n I : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    [Fintype I] [Nontrivial (InfinitePlace E)]
    {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
    {l : InfinitePlace E → n → ℤ} {s : n → ℤˣ}
    (V : Space E n s) [V.IsStd] (h : IsHCParam κ e l)
    (S : LevelPlaces E) (f : I → S.ChosenIndex)
    (h_inj : (S.chosenPlace ∘ f).Injective)
    (h_card : Fintype.card I = Core.numInfPlaces E) {q : ℕ}
    (h_q : ∀ i, (S.chosenPlace (f i)).q = q) (h_size : (2 * Fintype.card n) ^ 2 < q)
    (x : Gf E n) (v : WeylIndex n κ → ℂ) (σ : ℂ ≃+* ℂ) (g : Gf E n) :
    weylNormSq (σ ∘ (V.toAlgForm h (V.automorphicDeltaForm h
      (levelOf (n := n) S.placeAt ⊥) x v)).val g) ≤ weylNormSq (σ ∘ v) := by
  have h_family : AutomorphicForm.IsCommonResidueCardSubfamily S.placeAt (Sum.inl ∘ f) q :=
    ⟨h_inj, h_card, h_q⟩
  exact V.weylNormSq_toAlgForm_automorphicDeltaForm_le h _ x
    (AutomorphicForm.classAut_eq_bot_of_sq_lt_residueCard_on_subfamily h_family h_size le_rfl x) v σ g

end UnitaryGroups.Space

namespace ThetaLift

open NumberField Space in
/-- The delta form at the lower node and an automorphic form at the upper node
give a family of algebraic forms at the respective sublevels. -/
lemma hasAlgebraicLevels_automorphicDeltaForm_and_levelForm
    {E : Type} [Field E] [CMType E] {n : Bool → Type}
    [∀ z, Fintype (n z)] [∀ z, DecidableEq (n z)] {s : ∀ z, n z → ℤˣ}
    {κ : Bool → InfinitePlace E → ℕ → ℕ} {e : Bool → InfinitePlace E → ℤ}
    {l : ∀ z, InfinitePlace E → n z → ℤ}
    (V : ∀ z, Space E (n z) (s z)) [∀ z, (V z).IsStd]
    (hl : ∀ z, IsHCParam (κ z) (e z) (l z)) (level : ∀ z, Subgroup (Gf E (n z)))
    (K₀ : Subgroup (Gf E (n false)))
    [HasFiniteType (stdEmbFin (E := E) (n := n false)).range K₀]
    {K₁ : Subgroup (Gf E (n true))}
    (h_left : level false ≤ K₀) (h_right : level true ≤ K₁)
    (x : Gf E (n false)) (v : WeylIndex (n false) (κ false) → ℂ)
    (φ : levelSpace ((V true).formRep (FormKernel.ofWeight (V true) (κ true) (e true) (hl true))) K₁) :
    HasAlgebraicLevels V hl level
      (fun z ↦ z.rec ((V false).automorphicDeltaForm (hl false) K₀ x v) φ.val) := by
  rw [hasAlgebraicLevels_iff]
  refine Bool.forall_bool.2 ⟨(V false).toAlgForm_automorphicDeltaForm_mem_levelSpace
    (hl false) K₀ x v h_left, ?_⟩
  exact levelSpace_anti h_right (((V true).algFormEquiv (hl true) K₁).symm φ).prop

section InitialAlgebraicForms

open NumberField Space

variable {E : Type} [Field E] [CMType E] {n : Bool → Type}
    [∀ z, Fintype (n z)] [∀ z, DecidableEq (n z)] {s : ∀ z, n z → ℤˣ}
    {κ : Bool → InfinitePlace E → ℕ → ℕ} {e : Bool → InfinitePlace E → ℤ}
    {l : ∀ z, InfinitePlace E → n z → ℤ}
    (V : ∀ z, Space E (n z) (s z)) [∀ z, (V z).IsStd]
    (hl : ∀ z, IsHCParam (κ z) (e z) (l z))

/-- In a pair of standard spaces, take the algebraic forms of a lower delta form
and an upper automorphic form. -/
noncomputable abbrev algebraicDeltaAndForm
    (K : Subgroup (Gf E (n false)))
    [HasFiniteType (stdEmbFin (E := E) (n := n false)).range K]
    (x : Gf E (n false)) (v : WeylIndex (n false) (κ false) → ℂ)
    (φ : (V true).Form (FormKernel.ofWeight (V true) (κ true) (e true) (hl true)))
    (z : Bool) : AlgForm (n z) (κ z) (e z) :=
  (V z).toAlgForm (hl z) (z.rec ((V false).automorphicDeltaForm (hl false) K x v) φ)

/-- At integral input, the lower delta form and the upper integral form both
have local Weyl gauge at most one. -/
lemma weylGauge_automorphicDeltaForm_and_levelForm_le_one
    (K : Subgroup (Gf E (n false))) [level : IsLevel K]
    [finiteLevel : HasFiniteType (stdEmbFin (E := E) (n := n false)).range K]
    (φ : (V true).Form (FormKernel.ofWeight (V true) (κ true) (e true) (hl true)))
    {B : ℝ} (hφ : IsIntegralAndWeylNormSqLe B ((V true).toAlgForm (hl true) φ))
    {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (x : Gf E (n false)) (hx : x ∈ integralAbove (n false) p) (v : WeylIndex (n false) (κ false) → ℤ) :
    ∀ z (g : Gf E (n z)), weylGauge (κ z) (e z) g
      ((algebraicDeltaAndForm V hl K x (Int.cast ∘ v) φ z).val g) ≤ 1 :=
  Bool.forall_bool.2
    ⟨(V false).weylGauge_toAlgForm_automorphicDeltaForm_le_one (hl false) K x hx v,
      fun g ↦ by simpa only [mul_one] using (hφ.1 p g)⟩

/-- If the chosen residue fields are large enough, the initial lower delta
form is bounded by its test vector, and the upper form keeps its norm bound. -/
lemma weylNormSq_automorphicDeltaForm_and_levelForm_le_of_chosenPlaces
    {I : Type} [Nontrivial (InfinitePlace E)] [Fintype I]
    (φ : (V true).Form (FormKernel.ofWeight (V true) (κ true) (e true) (hl true)))
    {B : ℝ} (hφ : IsIntegralAndWeylNormSqLe B ((V true).toAlgForm (hl true) φ))
    (S : LevelPlaces E) (f : I → S.ChosenIndex) (h_inj : (S.chosenPlace ∘ f).Injective)
    (h_card : Fintype.card I = Core.numInfPlaces E) {q : ℕ}
    (h_q : ∀ i, (S.chosenPlace (f i)).q = q) (h_size : (2 * Fintype.card (n false)) ^ 2 < q)
    (x : Gf E (n false))
    (v : WeylIndex (n false) (κ false) → ℂ) (σ : ℂ ≃+* ℂ) :
    ∀ z (g : Gf E (n z)), weylNormSq (σ ∘
      (algebraicDeltaAndForm V hl (levelOf (n := n false) S.placeAt ⊥) x v φ z).val g) ≤
        if z then B else weylNormSq (σ ∘ v) :=
  Bool.forall_bool.2
    ⟨(V false).weylNormSq_toAlgForm_automorphicDeltaForm_le_of_chosenPlaces
      (hl false) S f h_inj h_card h_q h_size x v σ, hφ.2 σ⟩

end InitialAlgebraicForms

end ThetaLift
