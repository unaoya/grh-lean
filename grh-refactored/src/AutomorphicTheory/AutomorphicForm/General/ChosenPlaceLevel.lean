module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.LevelForms
public import AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.LevelAlgebra
public import AutomorphicTheory.AutomorphicForm.General.SphericalHeckeAction
public import Representations.UnitaryGroups.Adelic.UnitaryArithmetic.ClassStabilisers
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import Mathlib.NumberTheory.MulChar.Basic

/-!
# Containment in the chosen-place level

If a residual subgroup is trivial at the chosen places, its level is contained in the
level imposing trivial reduction at those places.

## Relation to the literature

Source: undetermined.
-/

open Matrix MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section


namespace AutomorphicForm

/-- The integral adelic group normalizes the kernel of reduction at the given places. -/
lemma stdLevel_le_normalizer_levelOf_bot {E n I : Type} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] (w : I → FinPlace E) :
    stdLevel E n ≤ Subgroup.normalizer (levelOf (n := n) w ⊥ : Set (Gf E n)) := by
  intro g hg
  let R := stdLevel.reduceFamily (n := n) w
  have h_ker : (⊥ : Subgroup _).comap R = R.ker := rfl
  rw [levelOf, h_ker]
  exact Subgroup.le_normalizer_map (stdLevel E n).subtype
    (Subgroup.mem_map.2 ⟨⟨g, hg⟩, by simp [Subgroup.normalizer_eq_top], rfl⟩)


section

open MonoidAlgebra Representation

variable {E n : Type} [Field E] [NumberField E] [NumberField.IsCMField E]
  [Fintype n] [DecidableEq n]

/-- If every chosen place contains `m` and `m ∣ a`, the principal level of `a` is
contained in the level imposing trivial reduction at the chosen places. -/
lemma principalLevel_le_levelOf_of_dvd {ι : Type*} {w : ι → FinPlace E}
    {a m : NumberField.RingOfIntegers E} (hm : ∀ i, m ∈ (w i).asIdeal) (ha : m ∣ a) :
    principalLevel n a ≤ levelOf w ⊥ :=
  principalLevel_le_levelOf fun i ↦ Ideal.mem_of_dvd (w i).asIdeal ha (hm i)

/-- On the space fixed by the kernel of reduction, the group-ring action of the residue
groups is the ambient action obtained by lifting each residue matrix. -/
lemma coe_levelRep_bot_asAlgebraHom_apply {ι W : Type*} [Finite ι]
    {w : ι → FinPlace E} [IsConjApart w] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (Gf E n) W)
    (x : ℂ[∀ i : ι, GL n (ResField (w i))])
    (y : levelSpace ρ (levelOf w (⊥ : Subgroup (∀ i : ι, GL n (ResField (w i)))))) :
    ((levelRep ρ (1 : (⊥ : Subgroup (∀ i : ι, GL n (ResField (w i)))) →* ℂ)
      (MonoidHom.id (∀ i : ι, GL n (ResField (w i)))) (by simp)).asAlgebraHom x y).val =
      ρ.asAlgebraHom (mapDomain (fun g ↦ (liftResidue g).val) x) y := by
  induction x using induction_linear with
  | zero => simp
  | add x x' hx hx' => simp [mapDomain_add, hx, hx']
  | single g c => simp [levelRep]

/-- Lifting a group-ring element of the residue groups gives an element that preserves
the vectors fixed by the kernel of reduction in every representation. -/
lemma mapDomain_liftResidue_mem_universalLevelAlgebra {ι : Type*} [Finite ι]
    {w : ι → FinPlace E} [IsConjApart w]
    (x : ℂ[∀ i : ι, GL n (ResField (w i))]) :
    mapDomain (fun g ↦ (liftResidue g).val) x ∈ universalLevelAlgebra (levelOf w ⊥) := by
  induction x using induction_linear with
  | zero => simp
  | add x x' hx hx' => simpa only [mapDomain_add] using add_mem hx hx'
  | single g c =>
    refine mem_universalLevelAlgebra.2 fun M _ _ ρ ↦ mem_levelAlgebra.2 fun y hy ↦ ?_
    have h_lift : ρ (liftResidue g).val y ∈ levelSpace ρ (levelOf w ⊥) :=
      map_liftResidue_mem_levelSpace
        (χ := (1 : (⊥ : Subgroup (∀ i : ι, GL n (ResField (w i)))) →* ℂ)) (by simp) hy
    simpa using Submodule.smul_mem _ c h_lift

/-- On a vector fixed by the kernel of reduction, a group-ring element acts in the same way through
any section of reduction as through the fixed lift `liftResidue`. The section is only a function. -/
lemma asAlgebraHom_mapDomain_liftResidue_eq {ι W : Type*} [Finite ι]
    {w : ι → FinPlace E} [IsConjApart w] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (Gf E n) W}
    (r : (∀ i : ι, GL n (ResField (w i))) → stdLevel E n)
    (hr : Function.RightInverse r (stdLevel.reduceFamily w))
    (x : ℂ[∀ i : ι, GL n (ResField (w i))])
    (y : levelSpace ρ (levelOf w (⊥ : Subgroup (∀ i : ι, GL n (ResField (w i)))))) :
    ρ.asAlgebraHom (mapDomain (fun g ↦ (liftResidue g).val) x) y =
      ρ.asAlgebraHom (mapDomain (fun g ↦ (r g).val) x) y := by
  induction x using induction_linear with
  | zero => simp
  | add x x' hx hx' => simp [mapDomain_add, hx, hx']
  | single g c =>
    have h := apply_liftResidue_eq
      (χ := (1 : (⊥ : Subgroup (∀ i : ι, GL n (ResField (w i)))) →* ℂ)) y (r g) (hr g)
    simpa using congrArg (c • ·) h

end

open Gf MonoidAlgebra Representation Module in
/-- A spherical Hecke operator away from the chosen places commutes with the group-ring
action of the residue groups at those places. -/
lemma commute_sphericalHeckeActionOnForms_levelRep_bot
    {E n ι : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Finite ι]
    (u : ι → FinPlace E) [IsConjApart u] (l : NumberField.InfinitePlace E → n → ℤ)
    (T : (sphericalHeckeActionOnForms (trivialOn n (Set.range u)) (levelOf u ⊥) l).range)
    {s : n → ℤˣ} (V : Space E n s) (x : ℂ[∀ i : ι, GL n (ResField (u i))]) :
    let ρ₀ := levelRep (V.formRep (typeKernel l s))
      (1 : (⊥ : Subgroup (∀ i : ι, GL n (ResField (u i)))) →* ℂ)
      (MonoidHom.id (∀ i : ι, GL n (ResField (u i)))) (by simp)
    Commute (T.val V) (ρ₀.asAlgebraHom x) := by
  intro ρ₀
  obtain ⟨a, -, ha⟩ :=
    (mem_range_sphericalHeckeActionOnForms (trivialOn n (Set.range u))
      (levelOf u ⊥) l (T := T.val)).1 T.prop
  refine commute_asAlgebraHom (fun g ↦ ?_) x
  let ρ := V.formRep (typeKernel l s)
  let A : End ℂ (V.Form (typeKernel l s)) :=
    ρ.asAlgebraHom (mapDomain (trivialOn n (Set.range u)).subtype a)
  have h_comm : Commute (ρ (liftResidue g).val) A :=
    commute_asAlgebraHom_mapDomain_trivialOn ρ (liftResidue_mem_supportedOn g) a
  have h_rep (v : V.levelFormSubmodule (typeKernel l s) (levelOf u ⊥) 1) :
      (ρ₀ g v).val = ρ (liftResidue g).val v := rfl
  ext y : 2
  calc ((T.val V * ρ₀ g) y).val = A (ρ (liftResidue g).val y) := by
        rw [End.mul_apply, ha, h_rep]
    _ = ρ (liftResidue g).val (A y) := by rw [← End.mul_apply, ← h_comm.eq, End.mul_apply]
    _ = ((ρ₀ g * T.val V) y).val := by
        rw [End.mul_apply, h_rep, ha]


open NumberField Fintype Module in
/-- If the chosen places have the same residue cardinality and their number is the number
of infinite places, the square rank bound implies triviality of the class stabilisers. -/
lemma classAut_eq_bot_of_sq_lt_common_residueCard
    {E n ι : Type} [Field E] [CMType E] [Nontrivial (InfinitePlace E)]
    [Fintype n] [DecidableEq n] [Fintype ι]
    {w : ι → FinPlace E} (hw : w.Injective)
    (h_card : card ι = Core.numInfPlaces E) {q : ℕ}
    (h_q : ∀ i, (w i).q = q) (h_size : (2 * card n) ^ 2 < q)
    {K : Subgroup (Gf E n)} (hK : K ≤ levelOf w ⊥) (g : Gf E n) :
    classAut stdRatPoints K g = ⊥ := by
  have h_pos : 0 < card ι := by
    rw [h_card]
    exact Fintype.card_pos
  refine Variety.classAut_eq_bot hw ?_ hK g
  rw [finrank_eq_two_mul_card_infinitePlace, pow_mul, ← h_card]
  calc ((2 * card n) ^ 2) ^ card ι < q ^ card ι :=
      Nat.pow_lt_pow_left h_size (by omega)
    _ = ∏ i : ι, (w i).q := by simp [h_q]


end AutomorphicForm

namespace AutomorphicForm.LevelPlaces

open Subgroup

section

variable {E : Type} [Field E] [CMType E]

/-- The product of the general linear groups over the residue fields of the chosen and twisting
places. Reducing an integral finite adelic point at these places gives an element of this group. -/
abbrev ResidueGL (S : LevelPlaces E) (n : Type) [Fintype n] [DecidableEq n] : Type :=
  ∀ i : S.ChosenIndex ⊕ S.TwistIndex, GL n (ResField (S.placeAt i))


/-- The product of the ratios of the indicated determinant characters on two residue
matrix families. The numerator is evaluated on the second family. -/
noncomputable def residueDetCharRatio (S : LevelPlaces E) {n n' : Type}
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    (ψ : ∀ x : S.ChosenIndex ⊕ S.TwistIndex, MulChar (ResField (S.placeAt x)) ℂ)
    (g : S.ResidueGL n) (g' : S.ResidueGL n') : ℂ :=
  ∏ x, ψ x (g' x).val.det / ψ x (g x).val.det

end

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]

/-- If every reduction in `H` is the identity at the chosen places of `S`, then its
level lies in the level of elements trivial at those places. -/
lemma levelOf_le_chosen_of_eq_one (S : LevelPlaces E)
    {H : Subgroup (∀ i, GL n (ResField (S.placeAt i)))}
    (h_one : ∀ g ∈ H, ∀ i, g (.inl i) = 1) :
    levelOf S.placeAt H ≤ levelOf S.chosenPlace ⊥ := by
  intro k hk
  obtain ⟨h_int, h_red⟩ := mem_levelOf.1 hk
  exact mem_levelOf.2 ⟨h_int, mem_bot.2 (funext fun i ↦ h_one _ h_red i)⟩

/-- An element with trivial reduction at the chosen places and trivial components at the twist
places has trivial reduction at all level places. -/
lemma levelOf_chosen_inf_trivialOn_twist_le (S : LevelPlaces E) :
    levelOf (n := n) S.chosenPlace ⊥ ⊓ Gf.trivialOn n (Set.range S.twistPlace) ≤
      levelOf (n := n) S.placeAt ⊥ := by
  rintro g ⟨hg_chosen, hg_twist⟩
  obtain ⟨hg_integral, h_red⟩ := mem_levelOf.1 hg_chosen
  refine mem_levelOf.2 ⟨hg_integral, mem_bot.2 ?_⟩
  ext1 (i | i)
  · exact congrFun (mem_bot.1 h_red) i
  · exact stdLevel.reduceAt_eq_one_of_atPlace (Gf.mem_trivialOn.1 hg_twist _ ⟨i, rfl⟩)

/-- The tame character is trivial at the chosen places when its support is the family
of twist places. -/
lemma tamePart_eq_one_of_mem_range_chosenPlace
    (S : LevelPlaces E) {a : ℕ} (ϑ : ClassField.TameChar E a)
    (hQ : Set.range S.twistPlace = (ϑ.Q : Set (FinPlace E))) {w : FinPlace E}
    (hw : w ∈ Set.range S.chosenPlace) : ϑ.tamePart w = 1 := by
  obtain ⟨i, rfl⟩ := hw
  refine ϑ.tamePart_eq_one _ fun h ↦ ?_
  have h_mem : S.chosenPlace i ∈ Set.range S.twistPlace := by rwa [hQ]
  obtain ⟨j, hj⟩ := h_mem
  have h_eq : S.placeAt (.inr j) = S.placeAt (.inl i) := hj
  exact Sum.inl_ne_inr (S.apart.injective h_eq).symm

end AutomorphicForm.LevelPlaces

end
