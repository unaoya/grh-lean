module

public import New.NumberTheory.Twists.LiftCharacters
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.Residues
public import AutomorphicTheory.Weil.DualPair.LevelModulus
public import New.NumberTheory.Twists.TwistConductorPlaces
public import New.AutomorphicForm.Levels.ChosenLevel
public import AutomorphicTheory.AutomorphicForm.General.ChosenPlaceLevel
public import AutomorphicTheory.AutomorphicForm.General.ModulusQuotientValuation
public import AutomorphicTheory.AutomorphicForm.General.LocalCongruenceConjugation
public import New.NumberTheory.Levels.LevelM.ChosenResidueGroupOrders
public import New.Setting.Sizes.ResidueCharacterOrder
public import New.NumberTheory.Levels.LevelN.SplitPrimeValuations
public import Foundations.LinearAlgebra.General.LinearAlgebra.BlockEmbeddings
public import GaloisRepresentations.Existence.Shimura.HeckeTower.HeckeData
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs
public import New.NumberTheory.Sizes.ArithmeticScaleBounds
public import New.Setting.Sizes.ScaleAndTowerBounds
public import New.NumberTheory.Twists.TameCharacters
public import New.NumberTheory.Levels.LevelM.ChosenPlaceFamily
public import New.YoungDiagram.Indices.RowIndices
public import Representations.FiniteGL.Shintani.LabelCharacters
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.SplitTameCharacters
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.MatrixReduction
public import Foundations.LinearAlgebra.General.LinearAlgebra.TensorChains
public import New.NumberTheory.Levels.LevelM.ChosenIdeles
public import New.NumberTheory.Levels.LevelM.ChosenPlaceIdeal

/-!
# Levels at the chosen and twisting places

The place datum for a twist combines the chosen places with its support. The levels obtained by imposing those reductions are subgroups of the chosen level.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace AutomorphicForm.LevelPlaces

/-- A conjugate-separated family of divisors of the level generator stays separated
after adjoining the tame conductor. Coprimality of the conductor with the level
excludes both a conductor place and its conjugate from the chosen family. This
is the separation used in `New.Data.levelPlaces`. -/
lemma isConjApart_chosenAndTameSupport {E : Type} [Field E] [CMType E]
    {M N : ℕ} {I : Type*} (ϑ : ClassField.TameChar E (M * N))
    (a : NumberField.RingOfIntegers E) (h_norm : a * star a = (M : NumberField.RingOfIntegers E))
    {chosen : I → FinPlace E} (h_divides : ∀ i, a ∈ (chosen i).asIdeal)
    (h_apart : IsConjApart chosen) :
    IsConjApart (Sum.elim chosen (Subtype.val : ϑ.Q → FinPlace E)) := by
  have h_not {w : FinPlace E} (hw : w ∈ ϑ.Q ∨ star w ∈ ϑ.Q) : a ∉ w.asIdeal :=
    (ϑ.normQ_mem_and_notMem_level_factors a h_norm hw).2.1
  refine ⟨h_apart.injective.sumElim Subtype.val_injective (fun i w h ↦ ?_), ?_⟩
  · exact h_not (.inl w.prop) (h ▸ h_divides i)
  rintro (i | u) (j | v) h
  · exact h_apart.star_ne i j h
  · have h_eq : star (chosen i) = (v : FinPlace E) := h
    exact h_not (.inr (h_eq.symm ▸ v.prop)) (h_divides i)
  · have h_eq : star (u : FinPlace E) = chosen j := h
    have hu : star (chosen j) ∈ ϑ.Q := by rw [← h_eq, star_star]; exact u.prop
    exact h_not (.inr hu) (h_divides j)
  · have h_eq : star (u : FinPlace E) = (v : FinPlace E) := h
    exact (ϑ.star_notMem u u.prop) (h_eq.symm ▸ v.prop)

open scoped Classical in
/-- The quotient of the generator of the level modulus by the chosen-place
generator has order one on the tame support and zero elsewhere. The chosen
product is the principal ideal of the generator because its order is one
at each of the chosen places. Rewritten from `New.Data.valued_twistIdele`. -/
lemma valued_generatorDivChosen {E I : Type} [Field E] [CMType E] [Fintype I]
    (chosen : I → FinPlace E) (Q : Finset (FinPlace E))
    (h_apart : IsConjApart (Sum.elim chosen (Subtype.val : Q → FinPlace E)))
    {a : NumberField.RingOfIntegers E} (ha : a ≠ 0)
    (h_range : Set.range chosen = {w : FinPlace E | a ∈ w.asIdeal})
    (h_order : ∀ {w : FinPlace E}, a ∈ w.asIdeal → w.intValuation a = WithZero.exp (-1))
    (h_star : ∀ w : FinPlace E, a ∈ w.asIdeal → a ∉ (star w).asIdeal) (w : FinPlace E) :
    Valued.v ((((LevelPlaces.ofFamilyAndFinset chosen Q h_apart).levelModulus 1).generator /
      NumberFields.generatorIdele a ha h_star).val w) = if w ∈ Q then WithZero.exp (-1) else 1 := by
  have h_injective : Function.Injective chosen := by
    intro i j hij
    have h_eq : Sum.elim chosen (Subtype.val : Q → FinPlace E) (.inl i) =
        Sum.elim chosen (Subtype.val : Q → FinPlace E) (.inl j) := hij
    exact Sum.inl.inj (h_apart.injective h_eq)
  let 𝔪 := (LevelPlaces.ofFamilyAndFinset chosen Q h_apart).levelModulus 1
  have h_product : 𝔪.ideal = (∏ i : I, (chosen i).asIdeal) ^ 1 *
      ∏ v : Q, (v : FinPlace E).asIdeal := rfl
  have h_ideal : 𝔪.ideal = Ideal.span {a} * ∏ v ∈ Q, v.asIdeal := by
    rw [h_product, pow_one,
      ← NumberFields.span_singleton_eq_prod_asIdeal chosen ha h_range h_injective h_order,
      Q.prod_coe_sort]
  exact 𝔪.valued_generator_div_of_ideal_eq_mul_prod h_ideal w
    (NumberFields.valued_generatorIdele a ha h_star w)

/-- A split first prime supplies a chosen place for the conjugate of a
quadratic generator whose norm is the product of the two level primes. -/
lemma nonempty_sigma_abovePrimeDividing_of_norm_eq
    {P : CyclotomicTower.Parameters} {s : ℕ} {a : NumberField.RingOfIntegers P.K}
    {p : Fin 2 → ℕ} (h_prime : ∀ i, (p i).Prime) (h_distinct : Function.Injective p)
    (h_split : p 0 ≡ 1 [MOD P.q₁ s * P.d])
    (h_norm : a * star a = (p 0 : NumberField.RingOfIntegers P.K) * p 1) :
    Nonempty (Σ i : Fin 2, FinPlace.AbovePrimeDividing
      (star (algebraMap (NumberField.RingOfIntegers P.K) (NumberField.RingOfIntegers (P.E s)) a)) (p i)) := by
  let g := star (algebraMap (NumberField.RingOfIntegers P.K) (NumberField.RingOfIntegers (P.E s)) a)
  have h_normE : g * star g = ((p 0 * p 1 : ℕ) : NumberField.RingOfIntegers (P.E s)) := by
    simpa only [g, star_star] using
      NumberFields.star_algebraMap_mul_algebraMap_eq_natCast
        (E := P.E s) (N := p 0 * p 1) (by simpa only [Nat.cast_mul] using h_norm)
  have h_base := NumberFields.mul_star_eq_prime_mul_coprime h_normE h_prime h_distinct 0
  let : Fact (p 0).Prime := ⟨h_prime 0⟩
  obtain ⟨e⟩ := CyclotomicTower.Parameters.nonempty_infinitePlace_equiv_finPlace
    h_split h_base.1 h_base.2
  exact ⟨⟨0, e 1⟩⟩

end AutomorphicForm.LevelPlaces

/-! ## Standard data -/

namespace New.Data

open Ideal Seesaw

variable {P : Parameters} (D : Data P) (ϑ : (ClassField.TameChar D.E (D.M * D.N))) (j : ℕ) {s : D.RowIndex → ℤˣ}
  (V : Space D.E D.RowIndex s) {w : FinPlace D.E}

/-- The system of places (`AutomorphicForm.LevelPlaces`) formed by the chosen places above p₀, p₁ and the places
of the modulus Q of ϑ. -/
def levelPlaces : LevelPlaces D.E :=
  let chosen := FinPlace.ofAbovePrimeDividing D.piM D.levelPrime
  have h_norm := NumberFields.mul_star_eq_prime_mul_coprime D.piM_mul_star
    D.levelPrime_prime D.levelPrime_injective
  have h_apart := Parameters.isConjApart_ofAbovePrimeDividing D.levelPrime_modEq_one
    h_norm D.levelPrime_injective
  LevelPlaces.ofFamilyAndFinset chosen ϑ.Q
    (LevelPlaces.isConjApart_chosenAndTameSupport ϑ D.piM D.piM_mul_star
      (fun ⟨_, _, hw, _⟩ ↦ hw) h_apart)

instance levelPlacesChosenIndexNonempty : Nonempty (D.levelPlaces ϑ).ChosenIndex :=
  LevelPlaces.nonempty_sigma_abovePrimeDividing_of_norm_eq (a := D.piMBar)
    D.levelPrime_prime D.levelPrime_injective (D.levelPrime_modEq_one 0) D.piMBar_mul_star

/-- The tame part of the character of lift `j` is trivial outside the level places. -/
lemma liftTamePart_eq_one_of_notMem_levelPlaces (hw : w ∉ (D.levelPlaces ϑ).places) :
    D.liftTamePart ϑ j w = 1 := by
  refine ThetaLift.liftTamePart_eq_one D.chiMLocal ϑ j (D.chiMLocal_eq_one_of_not_isChosen ?_)
    (fun h ↦ hw ⟨.inr ⟨w, h⟩, rfl⟩)
  intro h
  have hw' : w ∈ Set.range (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) := by
    simpa only [FinPlace.range_ofAbovePrimeDividing D.piM_mul_star, Set.mem_ofPred_eq] using h
  obtain ⟨x, rfl⟩ := hw'
  exact hw ⟨.inl x, rfl⟩

/-- The modulus `ϖ^c Q` if `b` is `true` (the default) and `ϖ^c` if `b` is `false`. Here `ϖ` is the
product of the chosen places above p₀, p₁, and `Q` is the product of the places of the modulus of
`ϑ` (`AutomorphicForm.LevelPlaces.levelModulus`). -/
abbrev twistModulus (c : ℕ) (b : Bool := true) : Modulus D.E := (D.levelPlaces ϑ).levelModulus c b

end New.Data

namespace New.Data

section ChainData

open stdLevel

variable {P : Parameters} {D : Data P} (ϑ : (ClassField.TameChar D.E (D.M * D.N))) (j : ℕ)

/-- The level of `Y_j` is `levelOf (D.levelPlaces ϑ).placeAt ⊥`: the elements reducing to
`1` at each chosen place and at each place in the tame support `ϑ.Q`. -/
abbrev levelY : Subgroup (Gf D.E (D.Y j)) := levelOf (n := D.Y j) (D.levelPlaces ϑ).placeAt ⊥

end ChainData

end New.Data

end

@[expose] public section

noncomputable section

namespace New.Data

open Rows Gf Seesaw IsTopologicalGroup Finset UniqueFactorizationMonoid Multiset IsDedekindDomain.HeightOneSpectrum Modulus

variable {P : Parameters} {D : Data P} (ϑ : (ClassField.TameChar D.E (D.M * D.N)))

open scoped Classical in
/-- A local congruence level at all places of `Q` that stays integral after conjugation. -/
def conjCongruenceExponent {j : ℕ} (x : Gf D.E (D.Y j)) : ℕ :=
  (eventually_conj_localCongruence_le ϑ.Q x).exists.choose

open scoped Classical in
/-- If `x` is integral outside `Q ∪ Q̄`, the specified power of a conjugate of an element in
`levelY ϑ j` lies in the lattice stabiliser. -/
lemma conjPow_mem_stdLevel {j : ℕ} {x : Gf D.E (D.Y j)}
    (hx : ∀ w : FinPlace D.E, ¬(w ∈ ϑ.Q ∨ star w ∈ ϑ.Q) → x.atPlace w ∈ localIntGL (D.Y j) w) :
    ∀ u ∈ levelY ϑ j, (x * u * x⁻¹) ^ ϑ.normQ ^ conjCongruenceExponent ϑ x ∈
      stdLevel D.E (D.Y j) := by
  intro u hu
  have hu_int := levelOf_le_stdLevel hu
  refine conjPow_mem_stdLevel_of_localCongruence hx hu_int
    (fun w hw ↦ (ClassField.TameChar.normQ_mem_and_notMem_level_factors ϑ D.piM D.piM_mul_star (.inl hw)).1) ?_
    (eventually_conj_localCongruence_le ϑ.Q x).exists.choose_spec
  intro w hw
  exact mem_localCongruence_zero.2
    ⟨mem_stdLevel_iff.1 hu_int w, congrFun (mem_levelOf.1 hu).2 (.inr ⟨w, hw⟩)⟩

/-- An idele that generates the ideal `Q`: the generator of `π_M Q` divided by that of `π_M`. -/
noncomputable def twistIdele : (𝔸f D.E)ˣ :=
  let h_norm := NumberFields.mul_star_eq_prime_mul_coprime D.piM_mul_star
    D.levelPrime_prime D.levelPrime_injective
  (D.twistModulus ϑ 1).generator / NumberFields.generatorIdele D.piM D.piM_ne_zero
    (fun _ h ↦ Parameters.not_mem_star_of_mem D.levelPrime_modEq_one h_norm h)

open scoped Classical in
/-- The quotient has order one on the conductor and zero outside it. -/
lemma valued_twistIdele (w : FinPlace D.E) :
    Valued.v ((twistIdele ϑ).val w) = if w ∈ ϑ.Q then WithZero.exp (-1) else 1 :=
  LevelPlaces.valued_generatorDivChosen (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) ϑ.Q
    (D.levelPlaces ϑ).apart D.piM_ne_zero D.range_chosenPlace D.intValuation_piM
    (fun _ h ↦ New.Data.IsChosen.not_star (D := D) h) w

end New.Data

end

@[expose] public section

noncomputable section

namespace New.Data

variable {P : Parameters} {D : Data P}

end New.Data

end
