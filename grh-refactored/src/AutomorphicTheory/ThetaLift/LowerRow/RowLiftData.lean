module

public import AutomorphicTheory.AutomorphicForm.General.ChosenPlaceLevel
public import AutomorphicTheory.ThetaLift.Weil.InclusionPointDatum
public import AutomorphicTheory.ThetaLift.Chains.AdmissibleTranslateCombinations
public import AutomorphicTheory.Weil.DualPair.TwistLevelNorm
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus
public import AutomorphicTheory.ThetaLift.Chains.LiftCharacters
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import NumberTheory.NumberFields.General.NumberTheory.LevelGeneratorPlaces

/-!
# Inclusion point data for successive row spaces

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm ClassField MatrixAlgebra NumberFields UnitaryGroups Weil

@[expose] public section


open Exchange

noncomputable section

namespace ThetaLift

open Matrix NumberField Space stdLevel Weil.Seesaw ThetaLift.Seesaw stdLattice

variable {E n n' : Type} [Field E] [CMType E] [WeilData E]
  [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {t : n' → ℤˣ}
  (S : Space E n s) (T : Space E n' t) (L : LevelPlaces E) (incl : n ↪ n')

/-- The action on the inclusion datum of a pair whose residues intertwine the inclusion is the
ratio of the tame determinant characters. -/
lemma pairWeil_inclusionPointDatum_eq_residueDetCharRatio_smul
    {χ : AutChar E} {e : InfinitePlace E → ℤ} {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (hχ : χ.HasWeight e ψ) (h_tame : ∀ w ∉ Set.range L.placeAt, ψ w = 1)
    {k : stdLevel E n} {k' : stdLevel E n'}
    (h_incl : ∀ i : L.ChosenIndex ⊕ L.TwistIndex,
      (stdLevel.reduceAt (L.placeAt i) k').val * inclMatrix (ResField (L.placeAt i)) incl =
        inclMatrix (ResField (L.placeAt i)) incl * (stdLevel.reduceAt (L.placeAt i) k).val) :
    pairWeil S T (rankTwist χ n) (rankTwist χ n') ((1, k.val), 1, k'.val)
        (inclusionPointDatum S T (L.levelModulus 1) incl) =
      L.residueDetCharRatio (fun i ↦ ψ (L.placeAt i))
        (reduceFamily L.placeAt k) (reduceFamily L.placeAt k') •
          (inclusionPointDatum S T (L.levelModulus 1) incl : 𝒮 (S.hom T)) := by
  have h_char : pairChar (s := s) (s' := t) (rankTwist χ n) (rankTwist χ n')
      ((1, k.val), 1, k'.val) =
      L.residueDetCharRatio (fun i ↦ ψ (L.placeAt i))
        (reduceFamily L.placeAt k) (reduceFamily L.placeAt k') := by
    rw [LevelPlaces.residueDetCharRatio, Finset.prod_div_distrib]
    simp [hχ.hasWeight_rankTwist.apply_det_eq_prod L.apart.injective h_tame,
      reduceFamily, div_eq_mul_inv]
  rw [← h_char]
  exact pairWeil_inclusionPointDatum_eq_smul S T (L.levelModulus 1) incl L.apart.injective
    L.ideal_levelModulus_one h_incl

/-- The inclusion datum at the combined level is a combination of Heisenberg translates of the
vacuum. If `π` lies in the product of the chosen primes, the support and the coefficient
denominator are measured using `π`, away from the product of the norms of the twist places.
The sum of the absolute values of the conjugates of the coefficients is at most one. -/
lemma isAdmissibleCombination_inclusionPointDatum_at_twistNorm
    {π : 𝓞 E} (hπ : π ∈ ∏ i : L.ChosenIndex, (L.chosenPlace i).asIdeal) (p : Prop) :
    IsAdmissibleCombination
      (fun x : n' × n → 𝔸f E ↦ (S.hom T).finHeisenbergOp x (S.hom T).vacElem)
      (translations (n' × n) L.twistNorm (star (algebraMap (𝓞 E) (Ô E) π : 𝔸f E))) L.twistNorm
      (Ideal.absNorm (Ideal.span {π}) ^ Fintype.card (n' × n)) p 1
      (inclusionPointDatum S T (L.levelModulus 1) incl : 𝒮 (S.hom T)) := by
  let 𝔪 := L.levelModulus 1
  let M : Matrix n' n 𝔪.ResidueRing := inclMatrix _ incl
  let Ψ : (n' × n → 𝔪.ResidueRing) → ℂ := Pi.single M 1 ∘ vecToMatrix
  have hΨ_zero (x : n' × n → 𝔪.ResidueRing) (hx : x ≠ matrixToVec M) : Ψ x = 0 :=
    Pi.single_eq_of_ne (fun h : vecToMatrix x = M ↦ hx (congrArg matrixToVec h)) 1
  have hΨ_size (σ : ℂ ≃+* ℂ) : ∑ x, ‖σ (Ψ x)‖ ≤ 1 := by
    rw [Fintype.sum_eq_single (matrixToVec M) fun x hx ↦ by simp [hΨ_zero x hx]]
    simp [Ψ]
  have h_datum : (inclusionPointDatum S T (L.levelModulus 1) incl : 𝒮 (S.hom T)) =
      (S.hom T).schrodingerOp 𝔪.places (𝔪.liftFn Ψ) (S.hom T).vacElem := rfl
  rw [h_datum, L.twistNorm_eq_prod]
  exact isAdmissibleCombination_schrodingerOp _ _ (L.mul_twistNorm_mem_levelModulus hπ)
    (fun x ↦ by simp [Ψ, Pi.single_apply, ite_mem]) (fun _ ↦ hΨ_size)
    (UnitaryGroups.Space.projOn_vacElem (S.hom T))

/-- Moving an inclusion datum by finite points that are integral away from the twist places
preserves its admissible expansion in translates of the vacuum. The coefficient bound is required
only under `p`, which implies that the product of the twist norms is one. -/
lemma isAdmissibleCombination_liftWeilFin_inclusionPointDatum_at_twistNorm
    {χ : AutChar E} {e : InfinitePlace E → ℤ} {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (hχ : χ.HasWeight e ψ) {π : 𝓞 E} (hπ : π ∈ ∏ i : L.ChosenIndex, (L.chosenPlace i).asIdeal)
    {p : Prop} {x : Gf E n} {y : Gf E n'} :
    (p → L.twistNorm = 1) →
    x ∈ localLevel n {w : FinPlace E | ↑L.twistNorm ∉ w.asIdeal} →
    y ∈ localLevel n' {w : FinPlace E | ↑L.twistNorm ∉ w.asIdeal} →
    IsAdmissibleCombination
      (fun z : n' × n → 𝔸f E ↦ (S.hom T).finHeisenbergOp z (S.hom T).vacElem)
      (translations (n' × n) L.twistNorm (star (algebraMap (𝓞 E) (Ô E) π : 𝔸f E))) L.twistNorm
      (Ideal.absNorm (Ideal.span {π}) ^ Fintype.card (n' × n)) p 1
      (liftWeilFin χ (x, y) (inclusionPointDatum S T (L.levelModulus 1) incl) : 𝒮 (S.hom T)) := by
  intro hq hx hy
  let V := S.hom T
  let pair : UnitaryGroups.G E s × UnitaryGroups.G E t := ((1, x), (1, y))
  let g : Gf E (n' × n) := (G.onHom pair).2
  let c : ℂ := pairChar (rankTwist χ n) (rankTwist χ n') pair
  let datum := inclusionPointDatum S T (L.levelModulus 1) incl
  -- The action is the determinant character times the Weil action on the space of maps.
  have h_act : (liftWeilFin χ (x, y) datum : 𝒮 V) = c • V.ω (1, g) datum := by
    rw [← G.onHom_fin]
    rfl
  have hg : g ∈ localLevel _ {w : FinPlace E | ↑L.twistNorm ∉ w.asIdeal} :=
    fun w hw ↦ G.onHom_atPlace_mem (hx w hw) (hy w hw)
  have hc_int : c ∈ integralAway L.twistNorm := fun l _ hl ι ↦ by
    simp [c, pair, hχ.hasWeight_rankTwist.norm_apply_detFin_eq_one,
      localLevel_le_integralAbove_of_coprime hl hx, localLevel_le_integralAbove_of_coprime hl hy]
  have hc_size (σ : ℂ ≃+* ℂ) : ‖σ c‖ ≤ 1 := by
    simp [c, pair, hχ.hasWeight_rankTwist.norm_map_eq_one, funext_iff]
  let A := translations (n' × n) L.twistNorm (star (algebraMap (𝓞 E) (Ô E) π : 𝔸f E))
  have h_term (z : n' × n → 𝔸f E) (hz : z ∈ A) :
      IsAdmissibleCombination (fun u ↦ V.finHeisenbergOp u V.vacElem) A L.twistNorm 1 p 1
        (V.ω (1, g) (V.finHeisenbergOp z V.vacElem)) :=
    isAdmissibleCombination_weil_of_mem_localLevel V hg (star_mem_Ô (coe_mem_Ô _)) hz
      fun hp ↦ by simp [hq hp]
  have h_expansion := isAdmissibleCombination_inclusionPointDatum_at_twistNorm S T L incl hπ p
  have h_moved : IsAdmissibleCombination (fun u ↦ V.finHeisenbergOp u V.vacElem) A L.twistNorm
      (Ideal.absNorm (Ideal.span {π}) ^ Fintype.card (n' × n)) p 1 (V.ω (1, g) datum) :=
    (h_expansion.map (V.ω (1, g)).toLinearMap).bind 1 1 h_term
      (mul_one _).dvd fun _ ↦ by simp
  rw [h_act]
  exact h_moved.smul hc_int fun _ ↦ hc_size

/-- The translated inclusion datum admits the vacuum expansion with the twist-place product
written as a product of residue field sizes. -/
lemma isAdmissibleCombination_liftWeilFin_inclusionPointDatum
    {χ : AutChar E} {e : InfinitePlace E → ℤ} {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (hχ : χ.HasWeight e ψ) {π : 𝓞 E} (hπ : π ∈ ∏ i : L.ChosenIndex, (L.chosenPlace i).asIdeal)
    {p : Prop} {x : Gf E n} {y : Gf E n'} :
    let q := ∏ i : L.TwistIndex, (L.twistPlace i).q
    (p → q = 1) →
    x ∈ localLevel n {w : FinPlace E | ↑q ∉ w.asIdeal} →
    y ∈ localLevel n' {w : FinPlace E | ↑q ∉ w.asIdeal} →
    IsAdmissibleCombination
      (fun z : n' × n → 𝔸f E ↦ (S.hom T).finHeisenbergOp z (S.hom T).vacElem)
      (translations (n' × n) q (star (algebraMap (𝓞 E) (Ô E) π : 𝔸f E))) q
      (Ideal.absNorm (Ideal.span {π}) ^ Fintype.card (n' × n)) p 1
      (liftWeilFin χ (x, y) (inclusionPointDatum S T (L.levelModulus 1) incl) : 𝒮 (S.hom T)) := by
  simpa only [L.twistNorm_eq_prod] using
    (isAdmissibleCombination_liftWeilFin_inclusionPointDatum_at_twistNorm
      S T L incl hχ hπ (p := p) (x := x) (y := y))

/-- The principal level at the places of the inclusion datum fixes that datum in the
finite Weil representation for a character with the prescribed unramified tame part. -/
lemma liftWeilFin_inclusionPointDatum_of_mem_principalLevel
    {χ : AutChar E} {e : InfinitePlace E → ℤ} {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (hχ : χ.HasWeight e ψ) (h_tame : ∀ w ∉ Set.range L.placeAt, ψ w = 1)
    {u : Gf E n} {u' : Gf E n'}
    (hu : u ∈ levelOf L.placeAt ⊥) (hu' : u' ∈ levelOf L.placeAt ⊥) :
    liftWeilFin χ (u, u') (inclusionPointDatum S T (L.levelModulus 1) incl) =
      inclusionPointDatum S T (L.levelModulus 1) incl := by
  obtain ⟨hu_int, hu_red⟩ := mem_levelOf.1 hu
  obtain ⟨hu'_int, hu'_red⟩ := mem_levelOf.1 hu'
  have hu_one : stdLevel.reduceFamily L.placeAt ⟨u, hu_int⟩ = 1 := Subgroup.mem_bot.mp hu_red
  have hu'_one : stdLevel.reduceFamily L.placeAt ⟨u', hu'_int⟩ = 1 := Subgroup.mem_bot.mp hu'_red
  have h_finite := pairWeil_inclusionPointDatum_eq_residueDetCharRatio_smul S T L incl hχ h_tame
    (k := ⟨u, hu_int⟩) (k' := ⟨u', hu'_int⟩) (fun i ↦ by
      have h_source : stdLevel.reduceAt (L.placeAt i) ⟨u, hu_int⟩ = 1 := congrFun hu_one i
      have h_target : stdLevel.reduceAt (L.placeAt i) ⟨u', hu'_int⟩ = 1 := congrFun hu'_one i
      rw [h_source, h_target]
      simp)
  rw [hu_one, hu'_one] at h_finite
  ext1
  simpa [LevelPlaces.residueDetCharRatio] using! h_finite

/-- Multiples of the modulus by an integral vector fix the inclusion datum under
finite Heisenberg translation. -/
lemma finHeisenbergOp_generator_smul_inclusionPointDatum
    (𝔪 : Modulus E) {x : n' × n → 𝔸f E} (hx : x ∈ stdLattice E (n' × n)) :
    (S.hom T).finHeisenbergOp (𝔪.generator.val • x) (inclusionPointDatum S T 𝔪 incl).val =
      (inclusionPointDatum S T 𝔪 incl).val := by
  let V := S.hom T
  obtain ⟨c, hc, h_sum⟩ : IsAdmissibleCombination
      (fun t : n' × n → 𝔸f E ↦ V.finHeisenbergOp t V.vacElem)
      (translations (n' × n) 1 (star 𝔪.generator.val)) 1 _ _ 0
      (inclusionPointDatum S T 𝔪 incl).val :=
    isAdmissibleCombination_schrodingerOp_of_reduction _ _ (g := 0) (hg := by simp)
      (hΨ_int := by simp [ite_mem, Pi.single_apply]) (hΨ_size := id) (huv := projOn_vacElem _)
      (d := ⟨𝔪.generator.val, 𝔪.generator_mem⟩)
      (hd := by simp [Modulus.reduction_eq_zero_iff_generator_inv_mul_mem])
  rw [h_sum, map_finsuppSum]
  refine Finsupp.sum_congr fun t ht ↦ ?_
  have h_int : star 𝔪.generator.val • t ∈ stdLattice E (n' × n) := fun i ↦
    mem_Ô.mpr (hc.support_subset t ht i · (mod_cast Ideal.one_notMem _))
  have h_comm : stdLattice.selfDualAddChar E (𝔪.generator.val * star t ⬝ᵥ x) = 1 := by
    simpa using mem_stdLattice_iff_selfDualAddChar.mp hx (star 𝔪.generator.val • t) h_int
  simp [V, finHeisenbergOp_comm _ (_ • x), h_comm,
    finHeisenbergOp_vacElem (smul_mem_stdLattice 𝔪.generator_mem hx)]

/-- At every place of the twist conductor, the lifted residue character is nontrivial
if the original level character is supported at the places dividing the level generator. -/
lemma liftTamePart_ne_one_of_mem_Q
    {E : Type} [Field E] [CMType E] {M N : ℕ}
    (ω : (w : FinPlace E) → MulChar (ResField w) ℂ)
    (ϑ : ClassField.Twist E (M * N)) (j : ℕ)
    (π : 𝓞 E) (hπ : π * star π = (M : 𝓞 E))
    (hω : ∀ w, ¬FinPlace.Divides w π → ω w = 1) (w : ϑ.Q) :
    ThetaLift.liftTamePart ω ϑ.toTameChar j w ≠ 1 := by
  have h_not_dvd : ¬FinPlace.Divides w.val π :=
    (ClassField.TameChar.normQ_mem_and_notMem_level_factors ϑ.toTameChar π hπ (.inl w.prop)).2.1
  simpa [hω w h_not_dvd] using ϑ.tamePart_ne_one w.val w.prop

end ThetaLift

end
