module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import Foundations.LinearAlgebra.General.LinearAlgebra.BlockEmbeddings
public import Representations.UnitaryGroups.Adelic.Unitary.ResidueData
public import AutomorphicTheory.Weil.DualPair.KernelDecay
public import AutomorphicTheory.Weil.DualPair.KernelLaws
public import NumberTheory.NumberFields.General.NumberTheory.NumberFieldEmbeddings
public import Foundations.LinearAlgebra.General.Groups.CongruenceSubgroups
public import Foundations.Analysis.General.ComplexGaussians.GaussianIntegral

/-!
# Level moduli and residue data as Schwartz–Bruhat functions

This file treats the modulus `M ^ c Q`, where `M` and `Q` are the products of two families of places
(the chosen places and the twist places) and `c` is a natural number. For a principal modulus
`(star g)` and a vector `x` with `g x` integral, it writes the translate of the vacuum by `x` as a
combination of the data `Weil.modDatum` of indicator functions of classes.

## Main definitions and results

* `Weil.Rows.places_levelModulus`: for `c ≠ 0` the places dividing `M ^ c Q` are the places of `M`
  and of `Q`.
* `Weil.isSchwartzBruhat_residueDatum`: the function `UnitaryGroups.residueDatum w f` (`f` of the reductions
  at the places `w i` on matrices integral there, `0` elsewhere) is Schwartz–Bruhat
  (`Weil.IsSchwartzBruhat`) if no `w i` is conjugate to a `w j`.
* `Weil.Rows.liftFn_eq_residueDatum`, `Weil.exists_modulus_places_eq`: it is the lift of a function
  modulo a modulus `NumberFields.Modulus`, an ideal prime to its conjugate, with the same set of places;
  such a modulus exists if no `w i` is conjugate to a `w j`.
* `Weil.finVecModDatumPhase_spec`: if `𝔪 = (star g)` and `g x` is integral, the
  translate of the vacuum by `x` is a combination of the data `Weil.modDatum` of the indicator
  functions of classes modulo `𝔪`, with coefficients obtained by applying
  `Weil.stdLattice.selfDualAddChar` to `Weil.finVecModDatumPhase` for a section of reduction.

Notions from other files:
* `NumberFields.Modulus.liftFn`: A function Ψ of vectors mod 𝔪, read on finite adelic vectors: Ψ of the
  reduction if the vector is integral at the places of 𝔪 (`NumberFields.Modulus.places`), and 0 otherwise.

## Relation to the literature

Known; see `AutomorphicTheory.Weil.MixedModel.ZeroTerm` for sources.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

namespace AutomorphicForm.LevelPlaces
end AutomorphicForm.LevelPlaces
namespace NumberFields.Modulus
end NumberFields.Modulus

@[expose] public section


namespace Weil

/-!
## The level modulus of a set of chosen places and its places

For chosen places `S` (`AutomorphicForm.LevelPlaces`: two finite families, with products `M` and `Q`, no place
conjugate to itself or to another), `AutomorphicForm.LevelPlaces.levelModulus S c b` is the modulus `M ^ c Q` or
`M ^ c`, according to `b`.
-/

section LevelModulus

open Matrix NumberField Ideal IsPrime Set Finset Rows

variable {E : Type} [Field E] [NumberField E] {ι : Type*} [Fintype ι] {u : ι → FinPlace E}

open AutomorphicForm.Rows MatrixAlgebra.Rows UnitaryGroups.Rows in
/-- The product of finitely many places `u i` of `E` is contained in the prime of a place `w` if and
only if `w` is one of the `u i`. -/
lemma Rows.prod_places_le_iff {w : FinPlace E} :
    ∏ i : ι, (u i).asIdeal ≤ w.asIdeal ↔ ∃ i : ι, u i = w := by
  simp [prod_le, IsMaximal.eq_iff_le, ne_top, (u _).ext_iff]

variable [IsCMField E] (S : LevelPlaces E)

open AutomorphicForm.LevelPlaces in
/-- The modulus M^c·Q if b is true and M^c otherwise, with M and Q the products of the places
`AutomorphicForm.LevelPlaces.chosenPlace` and `AutomorphicForm.LevelPlaces.twistPlace` of S. -/
noncomputable def _root_.AutomorphicForm.LevelPlaces.levelModulus (c : ℕ) (b := true) : Modulus E where
  ideal :=
    (∏ i : S.ChosenIndex, (S.chosenPlace i).1) ^ c *
      if b then ∏ i : S.TwistIndex, (S.twistPlace i).1 else 1
  ne_bot := by simp [← absNorm_eq_zero_iff, prod_eq_zero_iff, ite_eq_iff]
  not_le_star := by
    -- A place that divides the modulus is a chosen place or a twist place, and none of these is
    -- conjugate to itself or to another.
    obtain ⟨-, h_conj⟩ := S.apart
    have h_place : ∀ w : FinPlace E,
        (∏ i : S.ChosenIndex, (S.chosenPlace i).1) ^ c *
          (if b then ∏ i : S.TwistIndex, (S.twistPlace i).1 else 1) ≤ w.asIdeal →
          ∃ i : S.ChosenIndex ⊕ S.TwistIndex, (S.chosenPlace ⊕ᵥ S.twistPlace) i = w := fun w hw ↦ by
      rw [Sum.exists]
      exact (w.isPrime.mul_le.1 hw).imp (fun h ↦ prod_places_le_iff.1 (w.isPrime.le_of_pow_le h))
        fun h ↦ prod_places_le_iff.1 (by cases b <;> simp_all [w.isPrime.ne_top])
    intro w hw hw'
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := And.intro (h_place w hw) (h_place (star w) hw')
    exact h_conj i j (by rw [hi, hj])

/-- A positive power of a nonempty chosen level contributes a place to the modulus. -/
lemma _root_.AutomorphicForm.LevelPlaces.nonempty_levelModulus_places
    [Nonempty S.ChosenIndex] (c : ℕ) [NeZero c] (b : Bool) :
    Nonempty (S.levelModulus c b).places := by
  obtain ⟨i⟩ := ‹Nonempty S.ChosenIndex›
  refine ⟨S.chosenPlace i, ?_⟩
  calc
    (S.levelModulus c b).ideal ≤ (∏ j, (S.chosenPlace j).asIdeal) ^ c := mul_le_left
    _ ≤ ∏ j, (S.chosenPlace j).asIdeal := pow_le_self NeZero.out
    _ ≤ (S.chosenPlace i).asIdeal := Rows.prod_places_le_iff.2 ⟨i, rfl⟩

open AutomorphicForm.LevelPlaces in
/-- The modulus M·Q is the product of the chosen places and the twist places of S. -/
lemma _root_.AutomorphicForm.LevelPlaces.ideal_levelModulus_one :
    (S.levelModulus 1).ideal =
      ∏ i : S.ChosenIndex ⊕ S.TwistIndex, ((S.chosenPlace ⊕ᵥ S.twistPlace) i).asIdeal := by
  simp [LevelPlaces.levelModulus]

open AutomorphicForm.LevelPlaces in
/-- The modulus M is the product of the chosen places of S. -/
lemma _root_.AutomorphicForm.LevelPlaces.ideal_levelModulus_one_false :
    (S.levelModulus 1 false).ideal = ∏ i : S.ChosenIndex, (S.chosenPlace i).asIdeal := by
  simp [LevelPlaces.levelModulus]

open AutomorphicForm.LevelPlaces in
/-- Multiplying an element of the chosen-place ideal by the product of the norms of the
twist places gives an element of the ideal of the combined level modulus. -/
lemma _root_.AutomorphicForm.LevelPlaces.mul_twistNorm_mem_levelModulus {a : 𝓞 E}
    (ha : a ∈ ∏ i : S.ChosenIndex, (S.chosenPlace i).asIdeal) :
    a * (↑(∏ i : S.TwistIndex, (S.twistPlace i).q) : 𝓞 E) ∈ (S.levelModulus 1).ideal := by
  have h_twist : (↑(∏ i : S.TwistIndex, (S.twistPlace i).q) : 𝓞 E) ∈
      ∏ i : S.TwistIndex, (S.twistPlace i).asIdeal := by
    rw [Nat.cast_prod]
    exact prod_mem_prod fun i _ ↦ absNorm_mem (S.twistPlace i).asIdeal
  simpa only [levelModulus, pow_one, ite_true] using Ideal.mul_mem_mul ha h_twist

variable {S}

open AutomorphicForm.Rows MatrixAlgebra.Rows UnitaryGroups.Rows in
/-- Let `S` be a choice of chosen places and twist places of `E`, with products `M` and `Q`. For
`c ≠ 0` (the instance `NeZero c`), the places that divide the modulus `S.levelModulus c = M ^ c Q`
are the chosen places and the twist places. -/
lemma Rows.places_levelModulus {c : ℕ} [NeZero c] :
    (S.levelModulus c).places = Set.range (S.chosenPlace ⊕ᵥ S.twistPlace) := by
  ext w
  -- A prime contains `M ^ c Q` iff it contains `M` or `Q`, iff it is one of their factors.
  change (∏ i : S.ChosenIndex, (S.chosenPlace i).asIdeal) ^ c *
    ∏ i : S.TwistIndex, (S.twistPlace i).asIdeal ≤ w.asIdeal ↔ _
  rw [w.isPrime.mul_le, pow_le_iff (NeZero.ne c), prod_places_le_iff, prod_places_le_iff]
  simp

open AutomorphicForm.Rows MatrixAlgebra.Rows UnitaryGroups.Rows in
/-- For c ≠ 0 and a place dividing M or Q, the reduction from the residue ring modulo M^c·Q to the
residue field at that place. -/
noncomputable abbrev Rows.levelResidueAt {c : ℕ} [NeZero c] (i : S.ChosenIndex ⊕ S.TwistIndex) :
    (S.levelModulus c).ResidueRing →+* ResField ((S.chosenPlace ⊕ᵥ S.twistPlace) i) :=
  modulusResidue (S.levelModulus c) (places_levelModulus.ge ⟨i, rfl⟩)

open NumberFields.Modulus in
/-- If the ideal of 𝔪 is the product of the primes u i, then every u i divides 𝔪. -/
lemma _root_.NumberFields.Modulus.mem_places_of_ideal_eq_prod {𝔪 : Modulus E}
    (h𝔪 : 𝔪.ideal = ∏ i : ι, (u i).asIdeal) (i : ι) : u i ∈ 𝔪.places :=
  h𝔪.trans_le (prod_places_le_iff.2 ⟨i, rfl⟩)

open NumberFields.Modulus in
/-- The injectivity in the Chinese remainder theorem: if the ideal of 𝔪 is the product of the
distinct primes u i, two matrices over O_E/𝔪 are equal if and only if their reductions at every
u i are equal. -/
lemma _root_.NumberFields.Modulus.matrix_eq_iff_map_modulusResidue_eq {𝔪 : Modulus E} (hu : u.Injective)
    (h𝔪 : 𝔪.ideal = ∏ i : ι, (u i).asIdeal) {a b : Type*} {x y : Matrix a b 𝔪.ResidueRing} :
    x = y ↔
      ∀ i : ι,
        x.map (modulusResidue 𝔪 (mem_places_of_ideal_eq_prod h𝔪 i)) =
          y.map (modulusResidue 𝔪 (mem_places_of_ideal_eq_prod h𝔪 i)) := by
  -- Reduce to one pair of entries, with representatives `c`, `d` in the ring of integers.
  simp only [← ext_iff, Matrix.map_apply, forall_comm (α := ι)]
  refine forall₂_congr fun i j ↦ ?_
  obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ :=
    And.intro (Ideal.Quotient.mk_surjective (x i j)) (Ideal.Quotient.mk_surjective (y i j))
  have h_red (k : ι) (hk : u k ∈ 𝔪.places) (e : 𝓞 E) :
      modulusResidue 𝔪 hk (Ideal.Quotient.mk 𝔪.ideal e) = algebraMap (𝓞 E) (ResField (u k)) e :=
    rfl
  -- `c - d` lies in the product of the distinct primes `u k` iff it lies in each of them.
  simp_rw [← hc, ← hd, h_red, Ideal.Quotient.eq, h𝔪, mem_prod_finPlace_iff hu,
    ← algebraMap_ResField_eq_zero, map_sub, sub_eq_zero]

end LevelModulus

/-! ## Residue data and translates of the vacuum -/

section ResidueDataApi

open Matrix Set Valued Rows Modulus NumberField

section

variable {n n' E : Type} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] {w : ι → FinPlace E}
  (f : ((i : ι) → Matrix n' n (ResField (w i))) → ℂ) [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] {x : n' × n → 𝔸f E} {𝔪 : Modulus E}

open AutomorphicForm.Rows MatrixAlgebra.Rows UnitaryGroups.Rows in
/-- For a place `w` dividing the modulus `𝔪` and an element `k` of the integral finite adelic
unitary group `stdLevel E n`, reducing `k` modulo `𝔪` (`reductionGL`) and then modulo `w`
(`modulusResidue`) is the reduction `stdLevel.reduceAt w k` of `k` at `w`. -/
@[simp]
lemma Rows.reductionGL_map_modulusResidue (𝔪 : Modulus E) {w : FinPlace E} (h : w ∈ 𝔪.places)
    (k : stdLevel E n) :
    (reductionGL 𝔪 k).val.map (modulusResidue 𝔪 h) = (stdLevel.reduceAt w k).val := by
  ext i j
  exact modulusResidue_reduction 𝔪 h _

open AutomorphicForm.Rows MatrixAlgebra.Rows UnitaryGroups.Rows in
omit [Fintype ι] [Fintype n] [Fintype n'] [DecidableEq n] [DecidableEq n'] in
/-- If the places of `𝔪` are the `w i`, then `UnitaryGroups.residueDatum w f` (`f` of the reductions at the
`w i` on matrices integral there, `0` elsewhere) is the lift `NumberFields.Modulus.liftFn` to adelic vectors
of the function that sends a matrix `T` modulo `𝔪` to `f` of the reductions `modulusResidue` of `T`
at the `w i`; `vecToMatrix` reads a vector indexed by `n' × n` as a matrix. -/
lemma Rows.liftFn_eq_residueDatum {𝔪 : Modulus E} (h_places : places 𝔪 = range w)
    (f : ((i : ι) → Matrix n' n (ResField (w i))) → ℂ) :
    𝔪.liftFn
        ((fun T : Matrix n' n 𝔪.ResidueRing ↦
            f fun i : ι ↦ T.map (modulusResidue 𝔪 (h_places.ge ⟨i, rfl⟩))) ∘
          vecToMatrix (m := n) (m' := n')) =
      residueDatum w f := by
  classical
  ext x
  -- Both sides test whether the entries of `x` are integral at the places `w i`.
  have h_int : (∀ p : n' × n, idem 𝔪.places * x p ∈ Ô E) ↔
      ∀ (i : ι) (p : n' × n), x p (w i) ∈ LocInt (w i) := by
    simp only [idem_mul_mem_Ô, h_places, forall_mem_range]
    exact forall_comm
  -- Reducing modulo `𝔪` and then modulo `w i` gives the residue of the component at `w i`.
  have h_res (i : ι) (hi : w i ∈ 𝔪.places) (z : 𝔸f E) (hz : idem 𝔪.places * z ∈ Ô E) :
      modulusResidue 𝔪 hi (𝔪.reduction ⟨idem 𝔪.places * z, hz⟩) = residueOrZero (z (w i)) := by
    simp [reduceAt, ← residueOrZero_coe, RingHom.codRestrict, hi]
  simp only [liftFn_apply, residueDatum, h_int]
  split_ifs <;> simp [h_res, map]

open Space stdLattice Ideal

/-- If no `w i` is conjugate to a `w j`, there is a modulus whose places are the `w i` and which
contains the intersection of these primes. -/
lemma exists_modulus_places_eq (hw : ∀ i j : ι, star (w i) ≠ w j) :
    ∃ 𝔪 : Modulus E,
      places 𝔪 = range w ∧ (Finset.univ.inf fun i : ι ↦ (w i).asIdeal) ≤ 𝔪.ideal := by
  -- Take the intersection of the `w i`; a prime contains it exactly if it is one of them.
  let I : Ideal (𝓞 E) := Finset.univ.inf fun i : ι ↦ (w i).asIdeal
  have h_le (u : FinPlace E) : I ≤ u.asIdeal ↔ ∃ i : ι, w i = u := by
    rw [u.isPrime.inf_le', ← prod_places_le_iff, u.isPrime.prod_le]
  have h_ne : I ≠ ⊥ := fun h_bot ↦
    let ⟨i, _, hi⟩ := Ideal.isPrime_bot.inf_le'.1 h_bot.le; (w i).ne_bot (le_bot_iff.1 hi)
  -- By `hw`, a prime and its conjugate do not both contain `I`.
  refine ⟨⟨I, h_ne, fun u hu hu' ↦ ?_⟩, Set.ext h_le, le_rfl⟩
  obtain ⟨i, rfl⟩ := (h_le u).1 hu
  obtain ⟨j, hj⟩ := (h_le _).1 hu'
  exact hw i j hj.symm

end

open Space stdLattice Ideal

variable {n n' E : Type} [Field E] [CMType E] {ι : Type*} [Fintype ι] {w : ι → FinPlace E}
  (f : ((i : ι) → Matrix n' n (ResField (w i))) → ℂ) [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] {x : n' × n → 𝔸f E} {𝔪 : Modulus E} [WeilData E] {s : n → ℤˣ} {s' : n' → ℤˣ}
  (V : Space E n s) (V' : Space E n' s')

omit [Fintype ι] [Fintype n] [Fintype n'] [DecidableEq n] [DecidableEq n'] [WeilData E] in
/-- If no `w i` is conjugate to a `w j`, then `UnitaryGroups.residueDatum w f` (`f` of the reductions at the
`w i` on matrices integral there, `0` elsewhere) is Schwartz–Bruhat at the places `w i`: it depends
only on the components there and, as a function of these, is locally constant of compact support. -/
lemma isSchwartzBruhat_residueDatum [Finite ι] [Finite n] [Finite n'] (hw : ∀ i j : ι, star (w i) ≠ w j) :
    IsSchwartzBruhat (range w) (residueDatum w f) := by
  let : Fintype ι := Fintype.ofFinite ι
  obtain ⟨𝔪, h𝔪, -⟩ := exists_modulus_places_eq hw
  rw [← h𝔪, ← liftFn_eq_residueDatum h𝔪 f]
  exact isSchwartzBruhat_liftFn 𝔪 _

/-- The datum `Weil.modDatum` of a function `Ψ` on matrices modulo `𝔪` with the Gaussian
`Fock.vacVector` as real part is what the operator `schrodingerOp` of the lift of `Ψ` (`vecToMatrix`
reads vectors as matrices) makes of the vacuum `vacElem` of `V.hom V' = Hom(V, V')`. Here
`V : Space E n s` and `V' : Space E n' s'` have signs `s`, `s'` (units ±1), and `E` carries a CM
type (`CMType E`) and Weil data (`WeilData E`). For a function `Φ` on finite adelic vectors,
`UnitaryGroups.Space.schrodingerOp W P Φ` is the operator on `𝒮 W` (the space on which `W.ϱ` acts, which
contains the vacuum `vacElem`) that realizes `Φ` at the places `P`: the combination of Heisenberg
translations whose counterpart in the Schrödinger model at `P` carries the indicator of the integral
vectors to `Φ`, if there is one. -/
@[simp↓]
lemma modDatum_vacVector (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ) :
    modDatum V V' 𝔪 Ψ Fock.vacVector =
      schrodingerOp (V.hom V') 𝔪.places (𝔪.liftFn (Ψ ∘ vecToMatrix))
        (Space.vacElem (V.hom V')) := by
  -- The operator of the real part commutes with `schrodingerOp` and, for the Gaussian, fixes the
  -- vacuum.
  simp [modDatum, integrated_schrodingerOp]

omit [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [WeilData E] in
private lemma modDatum_mul_star_mem {g : 𝓞 E} (h_ideal : 𝔪.ideal = span {star g})
    (hx : ∀ i : n' × n, algebraMap E (𝔸f E) g * x i ∈ Ô E)
    (q : n' × n) (a : Ô E) (ha : 𝔪.reduction a = 0) : ↑a * star (x q) ∈ Ô E := by
  obtain ⟨c, rfl⟩ : ∃ c : Ô E, c * algebraMap (𝓞 E) (Ô E) (star g) = a := by
    simpa [𝔪.reduction_eq_zero_iff, h_ideal, map_span, mem_span_singleton'] using ha
  simpa [mul_assoc] using mul_mem c.2 (star_mem_Ô (hx q))

/-- The integral vector used to evaluate the residues of the phase. -/
noncomputable def modDatumIntegralVector (𝔪 : Modulus E) (x : n' × n → 𝔸f E)
    {g : 𝓞 E} (h_ideal : 𝔪.ideal = span {star g})
    (hx : ∀ i : n' × n, algebraMap E (𝔸f E) g * x i ∈ Ô E) : n' × n → Ô E :=
  fun q ↦ ⟨𝔪.generator * star (x q), by
    exact modDatum_mul_star_mem h_ideal hx q ⟨𝔪.generator, 𝔪.generator_spec.1⟩
      (by simp [generator_spec])⟩

/-- The adelic phase of the translated vacuum, given a lift of residues. -/
noncomputable def finVecModDatumPhase (𝔪 : Modulus E) (x : n' × n → 𝔸f E)
    {g : 𝓞 E} (h_ideal : 𝔪.ideal = span {star g})
    (hx : ∀ i : n' × n, algebraMap E (𝔸f E) g * x i ∈ Ô E)
    (lift : 𝔪.ResidueRing → Ô E) (T : Matrix n' n 𝔪.ResidueRing) : 𝔸f E :=
  let y := star (idem 𝔪.places) • x - x
  let u := modDatumIntegralVector 𝔪 x h_ideal hx
  traceOneAdele * half * star y ⬝ᵥ y +
    (half * star y ⬝ᵥ x + 𝔪.generator⁻¹.val * (lift (matrixToVec T ⬝ᵥ 𝔪.reduction ∘ u)).val)

/-- The explicit phases are the coefficients of the residue data of the translated vacuum. -/
lemma finVecModDatumPhase_spec {g : 𝓞 E} (h_ideal : 𝔪.ideal = span {star g})
    (hx : ∀ i : n' × n, algebraMap E (𝔸f E) g * x i ∈ Ô E)
    (lift : 𝔪.ResidueRing → Ô E) (h_section : Function.RightInverse lift 𝔪.reduction) :
    (V.hom V').ϱ (finVec x) (Space.vacElem (V.hom V')) =
      ∑ T : Matrix n' n 𝔪.ResidueRing,
        selfDualAddChar E (finVecModDatumPhase 𝔪 x h_ideal hx lift T) •
          modDatum V V' 𝔪 (Pi.single T 1) Fock.vacVector := by
  -- `x` differs by a lattice vector `y` from its part above the conjugates of the places of `𝔪`.
  -- The operator `finHeisenbergOp y` fixes the vacuum, and the translate of the vacuum by that part
  -- is the datum of an additive character modulo `𝔪` (`schrodingerOp_char_eq_translate_projOn`).
  let y : n' × n → 𝔸f E := star (idem 𝔪.places) • x - x
  have hy : y ∈ stdLattice E (n' × n) := fun q ↦ by
    have h_red : 𝔪.reduction (⟨idem 𝔪.places, idem_mem_Ô _⟩ - 1) = 0 := by
      simpa [sub_eq_zero] using 𝔪.reduction_idem_mul 1
    simpa [y, sub_mul] using star_mem_Ô (modDatum_mul_star_mem h_ideal hx q _ h_red)
  -- The character is `r ↦ 𝔪.primAddChar (r ⬝ᵥ 𝔪.reduction ∘ u)` for the integral vector
  -- `u = 𝔪.generator * conj x`.
  let u := modDatumIntegralVector 𝔪 x h_ideal hx
  have h_part : x + y = star (idem 𝔪.places • 𝔪.generator⁻¹.val • Subtype.val ∘ u) := by
    ext; simp [y, u, modDatumIntegralVector]
  -- The translate is a multiple of the operator of that character applied to the vacuum.
  let W := V.hom V'
  have h_translate : W.ϱ (finVec x) W.vacElem =
      semichar y • selfDualAddChar E (half * star y ⬝ᵥ x) •
        schrodingerOp W 𝔪.places (𝔪.liftFn fun r ↦ 𝔪.primAddChar (r ⬝ᵥ 𝔪.reduction ∘ u))
          W.vacElem := calc
    _ = semichar y • W.ϱ (finVec x) (W.ϱ (finVec y) W.vacElem) := by
      conv_lhs => rw [← finHeisenbergOp_vacElem hy]
      simp [W, finHeisenbergOp]
    _ = semichar y • selfDualAddChar E (half * star y ⬝ᵥ x) • W.ϱ (finVec (x + y)) W.vacElem := by
      rw [rho_finVec_rho_finVec]
    _ = _ := by rw [schrodingerOp_char_eq_translate_projOn, projOn_vacElem, h_part]
  have h_lift : (fun r : n' × n → 𝔪.ResidueRing ↦ 𝔪.primAddChar (r ⬝ᵥ 𝔪.reduction ∘ u)) =
    (fun T ↦ 𝔪.primAddChar (matrixToVec T ⬝ᵥ 𝔪.reduction ∘ u)) ∘ vecToMatrix := rfl
  rw [h_translate, h_lift, ← modDatum_vacVector, modDatum_eq_sum]
  have ha (r : 𝔪.ResidueRing) :
      𝔪.primAddChar r = selfDualAddChar E (𝔪.generator⁻¹.val * (lift r).val) := by
    conv_lhs => rw [← h_section r]
    exact 𝔪.primAddChar_reduction (lift r)
  simp only [finVecModDatumPhase, ha, Finset.smul_sum, smul_smul, semichar,
    ← AddChar.map_add_eq_mul]
  rfl

end ResidueDataApi

end Weil
