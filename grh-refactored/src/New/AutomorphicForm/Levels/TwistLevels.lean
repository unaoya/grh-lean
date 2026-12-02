module

public import New.ThetaLift.Characters.LiftCharacters
public import New.NumberTheory.Levels.LevelN.Residues
public import Lib.Weil.DualPair.LevelModulus
public import New.NumberTheory.Twists.TwistConductorPlaces
public import New.AutomorphicForm.Levels.ChosenLevel
public import New.NumberTheory.Levels.LevelM.ChosenResidueGroupOrders
public import New.Setting.Sizes.ResidueCharacterOrder
public import New.NumberTheory.Levels.LevelN.SplitPrimeValuations
public import Lib.General.LinearAlgebra.BlockEmbeddings
public import Lib.Shimura.HeckeTower.HeckeData
public import Lib.Weil.CompactLift.ThetaKernelDefs
public import New.NumberTheory.Sizes.ArithmeticScaleBounds
public import New.Setting.Sizes.ScaleAndTowerBounds
public import New.NumberTheory.Twists.TameCharacters
public import New.NumberTheory.Levels.LevelM.ChosenPlaceFamily
public import New.YoungDiagram.Indices.RowIndices
public import Lib.General.FiniteGL.Shintani.LabelCharacters
public import Lib.Weil.ExchangeCharacters.SplitTameCharacters
public import New.NumberTheory.Levels.LevelN.MatrixReduction
public import Lib.General.LinearAlgebra.TensorChains
public import New.NumberTheory.Levels.LevelM.ChosenIdeles
public import New.NumberTheory.Levels.LevelM.ChosenPlaceIdeal

/-!
# Levels at the chosen and twisting places

The place datum for a twist combines the chosen places with its support. The levels obtained by imposing those reductions are subgroups of the chosen level.
-/

@[expose] public section

noncomputable section

namespace New.Data

open Ideal Seesaw

variable {P : Parameters} (D : Data P) (ϑ : D.TameChar) (j : ℕ) {s : D.RowIndex → ℤˣ}
  (V : Space D.E D.RowIndex s) {w : FinPlace D.E}

/-- The system of places (`New.LevelPlaces`) formed by the chosen places above p₀, p₁ and the places
of the modulus Q of ϑ. -/
def levelPlaces : LevelPlaces D.E where
  ChosenIndex := (i : Fin 2) × D.ChosenPlace i
  TwistIndex := ϑ.Q
  chosenPlace := D.chosenPlace
  twistPlace := (↑)
  -- A chosen place contains `D.piM`; by `normQ_mem_and_notMem_of_mem_Q` a place of `ϑ.Q` or
  -- its conjugate does not.
  apart :=
    { injective := by
        have h_ne (x : Σ i : Fin 2, D.ChosenPlace i) (u : ϑ.Q) : D.chosenPlace x ≠ u := by
          grind [→ normQ_mem_and_notMem_of_mem_Q, Data.chosenPlace]
        exact D.isConjApart_chosenPlace.injective.sumElim Subtype.val_injective h_ne
      star_ne := by
        grind [D.isConjApart_chosenPlace.star_ne, → normQ_mem_and_notMem_of_mem_Q, Data.chosenPlace,
          ϑ.star_notMem, star_star] }

/-- The tame part of the character of lift `j` is trivial outside the level places. -/
lemma liftTamePart_eq_one_of_notMem_levelPlaces (hw : w ∉ (D.levelPlaces ϑ).places) :
    D.liftTamePart ϑ j w = 1 := by
  refine D.liftTamePart_eq_one ϑ j (fun h ↦ ?_) (fun h ↦ hw ⟨.inr ⟨w, h⟩, rfl⟩)
  have hw' : w ∈ Set.range D.chosenPlace := by
    simpa only [D.range_chosenPlace, Set.mem_ofPred_eq] using h
  obtain ⟨x, rfl⟩ := hw'
  exact hw ⟨.inl x, rfl⟩

/-- The modulus `ϖ^c Q` if `b` is `true` (the default) and `ϖ^c` if `b` is `false`. Here `ϖ` is the
product of the chosen places above p₀, p₁, and `Q` is the product of the places of the modulus of
`ϑ` (`New.LevelPlaces.levelModulus`). -/
abbrev twistModulus (c : ℕ) (b : Bool := true) : Modulus D.E := (D.levelPlaces ϑ).levelModulus c b

/-- For `c ≠ 0` some place divides the modulus `D.twistModulus ϑ c b`, which is `ϖ^c Q` or `ϖ^c`
with `ϖ` the product of the chosen places. -/
lemma nonempty_modulus_places {D : Data P} {ϑ : D.TameChar} {c : ℕ} {b : Bool} [NeZero c] :
    Nonempty (D.twistModulus ϑ c b).places := by
  -- Any chosen place `x` above `D.levelPrime 0` divides the product of the chosen places.
  let x : Σ i : Fin 2, D.ChosenPlace i := ⟨0, chosenEquiv 0 1⟩
  refine ⟨D.chosenPlace x, ?_⟩
  calc
    (D.twistModulus ϑ c b).ideal ≤ (∏ i, (D.chosenPlace i).asIdeal) ^ c := mul_le_left
    _ ≤ ∏ i, (D.chosenPlace i).asIdeal := pow_le_self NeZero.out
    _ ≤ (D.chosenPlace x).asIdeal := Rows.prod_places_le_iff.2 ⟨x, rfl⟩

end New.Data

namespace New.Data

section ChainData

open stdLevel

variable {P : Parameters} {D : Data P} (ϑ : D.TameChar) (j : ℕ)

/-- The level of `Y_j` is `levelOf (D.levelPlaces ϑ).placeAt ⊥`: the elements reducing to
`1` at each chosen place and at each place in the tame support `ϑ.Q`. -/
abbrev levelY : Subgroup (Gf D.E (D.Y j)) := levelOf (n := D.Y j) (D.levelPlaces ϑ).placeAt ⊥

/-- The group `levelY ϑ j` is contained in `D.chosenLevel`, that is, its elements reduce to 1 at the
chosen places. -/
lemma levelY_le_chosenLevel : levelY ϑ j ≤ D.chosenLevel :=
  Subgroup.map_mono fun _ hk ↦ funext fun i ↦ congrFun hk (.inl i)

end ChainData

end New.Data

end

@[expose] public section

noncomputable section

namespace New.Data

open NumberField Finset Ideal Modulus

variable {P : Parameters} (D : Data P)

/-- Let `ϑ` be a tame character of `U(1)(𝔸)`, with tame part supported on the finite set of places
`ϑ.Q`. The modulus `D.twistModulus ϑ 1`, the product of the chosen places and of the places of
`ϑ.Q`, divides `D.piM` times the product `ϑ.normQ` of the norms of the places of `ϑ.Q`. -/
lemma piM_mul_normQ_mem_ideal (ϑ : D.TameChar) :
    D.piM * (ϑ.normQ : 𝓞 D.E) ∈ (D.twistModulus ϑ 1).ideal := by
  have h_twist : (ϑ.normQ : 𝓞 D.E) ∈ ∏ w : ϑ.Q, (w : FinPlace D.E).asIdeal := by
    rw [Nat.cast_prod, prod_coe_sort ϑ.Q fun w ↦ w.asIdeal]
    exact prod_mem_prod fun w _ ↦ absNorm_mem w.asIdeal
  have h_ideal : (D.twistModulus ϑ 1).ideal =
      (∏ i : (i : Fin 2) × D.ChosenPlace i, (D.chosenPlace i).asIdeal) ^ 1 *
        ∏ w : ϑ.Q, (w : FinPlace D.E).asIdeal := rfl
  rw [h_ideal, pow_one, ← Rows.span_piM D]
  exact mul_mem_mul (mem_span_singleton_self _) h_twist

end New.Data

end

@[expose] public section

noncomputable section

namespace New.Data

open Rows Gf Seesaw IsTopologicalGroup Finset UniqueFactorizationMonoid Multiset IsDedekindDomain.HeightOneSpectrum Modulus

variable {P : Parameters} {D : Data P} (ϑ : D.TameChar)

/-- Some local congruence level at all places of `Q` stays integral after conjugation. -/
lemma exists_conj_localCongruence_le {j : ℕ} (x : Gf D.E (D.Y j)) :
    ∃ n : ℕ, ∀ w ∈ ϑ.Q, ∀ g ∈ localCongruence (D.Y j) w n,
      x.atPlace w * g * (x.atPlace w)⁻¹ ∈ localIntGL (D.Y j) w :=
  (ϑ.Q.eventually_all.2 fun w _ ↦ eventually_localCongruence_subset
    (((isOpen_localIntGL w).preimage (continuous_conj (x.atPlace w))).mem_nhds (by simp))).exists

open scoped Classical in
/-- A local congruence level at all places of `Q` that stays integral after conjugation. -/
def conjCongruenceExponent {j : ℕ} (x : Gf D.E (D.Y j)) : ℕ :=
  (exists_conj_localCongruence_le ϑ x).choose

open scoped Classical in
/-- If `x` is integral outside `Q ∪ Q̄`, the specified power of a conjugate of an element in
`levelY ϑ j` lies in the lattice stabiliser. -/
lemma conjPow_mem_stdLevel {j : ℕ} {x : Gf D.E (D.Y j)}
    (hx : ∀ w : FinPlace D.E, ¬(w ∈ ϑ.Q ∨ star w ∈ ϑ.Q) → x.atPlace w ∈ localIntGL (D.Y j) w) :
    ∀ u ∈ levelY ϑ j, (x * u * x⁻¹) ^ ϑ.normQ ^ conjCongruenceExponent ϑ x ∈
      stdLevel D.E (D.Y j) := by
  let n := conjCongruenceExponent ϑ x
  have hn : ∀ w ∈ ϑ.Q, ∀ g ∈ localCongruence (D.Y j) w n,
      x.atPlace w * g * (x.atPlace w)⁻¹ ∈ localIntGL (D.Y j) w :=
    (exists_conj_localCongruence_le ϑ x).choose_spec
  refine fun u hu ↦ mem_stdLevel_iff.2 fun w ↦ ?_
  have hu_int := mem_stdLevel_iff.1 (levelOf_le_stdLevel hu)
  have h_onQ (w : FinPlace D.E) (hw : w ∈ ϑ.Q) :
      ((x * u * x⁻¹) ^ ϑ.normQ ^ n).atPlace w ∈ localIntGL (D.Y j) w := by
    -- `u` reduces to `1` at every place of `D.levelPlaces ϑ`, and `w` is the place `.inr ⟨w, hw⟩`.
    have hu_near : u.atPlace w ∈ localCongruence (D.Y j) w 0 :=
      mem_localCongruence_zero.2 ⟨hu_int w, congrFun (mem_levelOf.1 hu).2 (.inr ⟨w, hw⟩)⟩
    have hu_pow : u.atPlace w ^ ϑ.normQ ^ n ∈ localCongruence (D.Y j) w n := by
      simpa using pow_pow_mem_localCongruence
        (D.normQ_mem_and_notMem_of_mem_Q ϑ (.inl hw)).1 hu_near n
    simpa using hn w hw _ hu_pow
  by_cases hw : w ∈ ϑ.Q ∨ star w ∈ ϑ.Q
  · exact hw.elim (h_onQ w) fun hw ↦ atPlace_star_mem_iff.1 (h_onQ (star w) hw)
  · simp [hx w hw, mul_mem, pow_mem (hu_int w)]

/-- An idele that generates the ideal `Q`: the generator of `π_M Q` divided by that of `π_M`. -/
noncomputable def twistIdele : (𝔸f D.E)ˣ := (D.twistModulus ϑ 1).generator / D.chosenIdele

open scoped Classical in
/-- At the places of `ϑ.Q` the idele `twistIdele ϑ` has the valuation of a uniformiser, and at all
other places it is a unit. -/
lemma valued_twistIdele (w : FinPlace D.E) :
    Valued.v ((twistIdele ϑ).val w) = if w ∈ ϑ.Q then WithZero.exp (-1) else 1 := by
  -- The modulus is `D.piM` times the product of the distinct primes of `ϑ.Q`.
  let 𝔪 : Modulus D.E := D.twistModulus ϑ 1
  have h_mult : multiplicity w.asIdeal 𝔪.ideal =
      multiplicity w.asIdeal (Ideal.span {D.piM}) + if w ∈ ϑ.Q then 1 else 0 := by
    have h_Q : multiplicity w.asIdeal (∏ v ∈ ϑ.Q, v.asIdeal) = if w ∈ ϑ.Q then 1 else 0 := by
      rw [← count_normalizedFactors_eq_multiplicity
        (Finset.prod_ne_zero_iff.2 fun v _ ↦ v.prime.ne_zero), Finset.prod,
        normalizedFactors_prod_of_prime (by simp [prime])]
      -- the places of `ϑ.Q` are distinct, so `w` occurs in their product at most once
      simp [count_map_eq_count', asIdeal_injective, count_eq_of_nodup ϑ.Q.nodup]
    erw [multiplicity_mul w.prime (.of_prime_left w.prime 𝔪.ne_bot), ← span_piM,
      ϑ.Q.prod_coe_sort]
    simp [h_Q]
  have h_mul : (twistIdele ϑ).val * D.chosenIdele.val = 𝔪.generator.val := by
    rw [← Units.val_mul, twistIdele, div_mul_cancel]
  have h_val : Valued.v ((twistIdele ϑ).val w) * Valued.v (D.chosenIdele.val w) =
      Valued.v (𝔪.generator.val w) := by
    rw [← h_mul, ← map_mul]
    rfl
  rw [valued_chosenIdele, valued_generator, h_mult, Nat.cast_add, neg_add, WithZero.exp_add,
    mul_comm, mul_right_inj' WithZero.exp_ne_zero] at h_val
  split_ifs at h_val ⊢ with hw <;> simp [h_val]

end New.Data

end

@[expose] public section

noncomputable section

namespace New.Data

variable {P : Parameters} {D : Data P}

/-- A place `w` with `w` or its conjugate `star w` in `D.piNPlaces` (the places dividing `D.piN`) is
not among the places `ϑ.Q` of the tame character `ϑ`. -/
lemma notMem_Q_of_mem_piNPlaces (ϑ : D.TameChar) {w : FinPlace D.E}
    (hw : w ∈ D.piNPlaces ∨ star w ∈ D.piNPlaces) : w ∉ ϑ.Q := by
  intro hQ
  obtain ⟨-, -, hN⟩ := D.normQ_mem_and_notMem_of_mem_Q ϑ (.inl hQ)
  exact hN ((D.isSplitLevel_piNPlaces.natCast_mem_iff w).2 hw)

end New.Data

end
