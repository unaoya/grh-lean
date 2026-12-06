module

public import NumberTheory.NumberFields.Adelic.Adeles.AdelicPairSplit
public import Foundations.LinearAlgebra.General.LinearAlgebra.BlockEmbeddings
public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair
public import AutomorphicTheory.Weil.DualPair.LevelModulus
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus

/-!
# Residues at the chosen places of a descent pair

The reduction from the level modulo `ϖ² Q` to the level modulo `ϖ²` and its
specialisation to the residue fields of the chosen places. Here `ϖ` generates
the product of the chosen places and `Q` is the product of the twist places.

## Relation to the literature

Source: undetermined. The local residue comparisons use the Chinese remainder theorem.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

namespace AutomorphicForm.LevelPlaces
end AutomorphicForm.LevelPlaces
namespace ThetaLift.DescentPair
end ThetaLift.DescentPair

@[expose] public section


open Exchange

noncomputable section

namespace ThetaLift.Rows
open AutomorphicForm.Rows MatrixAlgebra.Rows UnitaryGroups.Rows Weil.Rows

section DividedSplitting

open Matrix NumberField Ideal Modulus Set Gf Sum LevelPlaces Quotient

section

variable {E r n N m a : Type} [Field E] [NumberField E] [IsCMField E] [Fintype r] [DecidableEq r]
  [Fintype n] [DecidableEq n] [Fintype N] [Fintype m] {S : LevelPlaces E}

open AutomorphicForm.LevelPlaces in
/-- The modulus `ϖ²`, the square of the product of the chosen places of `S`. -/
abbrev _root_.AutomorphicForm.LevelPlaces.chosenModulusSq (S : LevelPlaces E) : Modulus E :=
  S.levelModulus 2 false

/-- The ideal `ϖ² Q` is contained in `ϖ²`, where `ϖ` generates the product of the chosen places
and `Q` is the product of the twist places of `S`. -/
lemma levelModulus_ideal_le : (S.levelModulus 2).ideal ≤ S.chosenModulusSq.ideal :=
  mul_mono_right (by simp)

/-- For `c ≠ 0`, the places dividing the `c`-th power of the product of the chosen places of `S`
are the chosen places. -/
lemma places_levelModulus_false {c : ℕ} [NeZero c] :
    (S.levelModulus c false).places = range S.chosenPlace := by
  ext w
  simp [Modulus.places, levelModulus, IsPrime.pow_le_iff, NeZero.ne, prod_places_le_iff]

/-- The reduction homomorphism from the residue ring modulo `ϖ² Q` to that modulo `ϖ²`. -/
abbrev reduceToChosenModulusSq : (S.levelModulus 2).ResidueRing →+* S.chosenModulusSq.ResidueRing :=
  factor levelModulus_ideal_le

/-- The chosen lift `liftMod B` to G_f of an invertible matrix `B` modulo `ϖ²` is supported at the
chosen places of `S`, whose product `ϖ` generates. -/
lemma liftMod_mem_supportedOn (B : GL n S.chosenModulusSq.ResidueRing) :
    ↑(liftMod B) ∈ supportedOn n (range S.chosenPlace) := by
  grind [places_levelModulus_false, liftMod]

end

variable {E r n : Type} (N m a : Type) [Field E] [CMType E] [Fintype r] [DecidableEq r] [Fintype n]
  [Fintype N] [Fintype m] {S : LevelPlaces E} (O : DescentPair E r n)

/-- A point `k` of G_f supported at the chosen places of `S` is `1` at every twist place of `S`. -/
lemma atPlace_twistPlace_eq_one [DecidableEq n]
    {k : Gf E n} (hk : k ∈ supportedOn n (range S.chosenPlace))
    (i : S.TwistIndex) : k.atPlace (S.twistPlace i) = 1 := by
  obtain ⟨h_inj, h_conj⟩ := S.apart
  -- Neither `S.twistPlace i` nor its conjugate is one of the places `S.chosenPlace j`.
  have h_ne (j : S.ChosenIndex) :
      S.chosenPlace j ≠ S.twistPlace i ∧ S.chosenPlace j ≠ star (S.twistPlace i) :=
    ⟨fun h ↦ Sum.inl_ne_inr (h_inj (a₁ := inl j) (a₂ := inr i) h),
      (h_conj (inr i) (inl j)).symm⟩
  simp_all

open ThetaLift.DescentPair in
/-- The integral idele `ϖ` that generates the product of the chosen places of `O`. It equals `1` at
all other places. -/
def _root_.ThetaLift.DescentPair.genIdele : (𝔸f E)ˣ := (O.levelModulus 1 false).generator

open ThetaLift.DescentPair in
/-- The idele `ϖ = O.genIdele` as an element of the ring `Ô E` of integral finite adeles. -/
abbrev _root_.ThetaLift.DescentPair.genIntAdele : Ô E :=
  ⟨O.genIdele, (generator_spec (O.levelModulus 1 false)).1⟩

/-- The class modulo `ϖ²` of the idele `ϖ = O.genIdele` that generates the product of the
chosen places of `O`. Formerly `ThetaLift.Rows.DividedSplitting.genResidue`. -/
def _root_.ThetaLift.DescentPair.genResidue : O.chosenModulusSq.ResidueRing :=
  O.chosenModulusSq.reduction O.genIntAdele

variable {O}

lemma genIdele_apply_of_notMem {w : FinPlace E} (hw : w ∉ range O.chosenPlace) :
    O.genIdele.val w = 1 := by
  obtain ⟨-, h_one, -⟩ := generator_spec (O.levelModulus 1 false)
  exact h_one w (by rwa [places_levelModulus_false])

/-- An integral finite adele `x` is `0` modulo the `c`-th power of the product of the chosen places
(the modulus `O.levelModulus c false`, where `false` leaves out the twist places) if and only if
`ϖ⁻¹ ^ c * x` is integral, where `ϖ = O.genIdele` generates that product. -/
lemma reduction_levelModulus_eq_zero_iff {c : ℕ} {x : Ô E} :
    (O.levelModulus c false).reduction x = 0 ↔ O.genIdele⁻¹.val ^ c * x ∈ Ô E := by
  obtain ⟨-, -, h_reduction⟩ := generator_spec (O.levelModulus c false)
  -- The product `I` of the chosen places is not `0`, as `I Q ≠ 0`. So the multiplicity of a prime
  -- in `I ^ c` is `c` times that in `I`.
  have h_val (w : FinPlace E) : Valued.v ((O.levelModulus c false).generator⁻¹.val w) =
      Valued.v (O.genIdele⁻¹.val w) ^ c := by
    have h_mult : multiplicity w.asIdeal (O.levelModulus c false).ideal =
        c * multiplicity w.asIdeal (O.levelModulus 1 false).ideal := by
      have := (O.levelModulus 1).ne_bot
      simp_all [levelModulus, FiniteMultiplicity.multiplicity_pow,
        FiniteMultiplicity.of_prime_left, w.prime]
    simp [DescentPair.genIdele, idele_inv_apply_and_ne_zero, valued_generator, h_mult]
  simp [h_reduction, mem_Ô, h_val]

/-- Let `T` be a matrix modulo `ϖ² Q = O.levelModulus 2`, with `Q` the product of the twist places,
and let `inclMatrix _ u` be the matrix whose `j`-th column is the basis vector `u j`. Then `ϖ T` and
`ϖ • inclMatrix _ u` agree modulo `ϖ²` if and only if `T` reduces to that inclusion matrix in the
residue field of every chosen place, the place of index `inl i` among the chosen and the twist
places. Formerly `ThetaLift.Rows.DividedSplitting.genResidue_smul_eq_inclMatrix_iff`. -/
lemma _root_.ThetaLift.DescentPair.genResidue_smul_eq_inclMatrix_iff (O : DescentPair E r n)
    {k c : Type} [DecidableEq k] (T : Matrix k c (O.levelModulus 2).ResidueRing) (u : c → k) :
    O.genResidue • T.map reduceToChosenModulusSq =
        O.genResidue • inclMatrix O.chosenModulusSq.ResidueRing u ↔
      ∀ i : O.ChosenIndex,
        T.map (levelResidueAt (inl i)) =
          inclMatrix (ResField ((O.chosenPlace ⊕ᵥ O.twistPlace) (inl i))) u := by
  have h_entry (a : k) (b : c) :
      (O.genResidue * reduceToChosenModulusSq (T a b) =
          O.genResidue * inclMatrix O.chosenModulusSq.ResidueRing u a b) ↔
        ∀ i : O.ChosenIndex, levelResidueAt (inl i) (T a b) =
          inclMatrix (ResField ((O.chosenPlace ⊕ᵥ O.twistPlace) (inl i))) u a b := by
    obtain ⟨x, hx⟩ : ∃ x : Ô E,
        inclMatrix (O.levelModulus 2).ResidueRing u a b + (O.levelModulus 2).reduction x = T a b :=
      ((add_left_surjective _).comp (reduction_surjective _)) (T a b)
    -- The CRT compares the reduction of the single integral entry with its local residues.
    have h_crt : (O.levelModulus 1 false).reduction x = 0 ↔
        ∀ i : O.ChosenIndex, Valued.v (x.val (O.chosenPlace i)) < 1 := by
      simpa [← ext_iff] using matrix_eq_iff_map_modulusResidue_eq O.isConjApart_chosenPlace.injective
        O.ideal_levelModulus_one_false
        (x := (of fun (_ _ : Unit) ↦ x).map (O.levelModulus 1 false).reduction) (y := 0)
    have h_smul : O.genResidue * reduceToChosenModulusSq (T a b) =
        O.genResidue * inclMatrix O.chosenModulusSq.ResidueRing u a b ↔
        (O.levelModulus 1 false).reduction x = 0 := by
      simp [DescentPair.genResidue, apply_ite reduceToChosenModulusSq, ← hx, ← map_mul,
        reduction_levelModulus_eq_zero_iff, sq, mul_add, mul_assoc, Matrix.one_apply]
    have h_residue (i : O.ChosenIndex) :
        levelResidueAt (inl i) (T a b) =
            inclMatrix (ResField ((O.chosenPlace ⊕ᵥ O.twistPlace) (inl i))) u a b ↔
          Valued.v (x.val (O.chosenPlace i)) < 1 := by
      simp [apply_ite (levelResidueAt (inl i)), ← hx, Matrix.one_apply, -elim_inl]
      rfl
    exact h_smul.trans (h_crt.trans (forall_congr' fun i ↦ (h_residue i).symm))
  constructor
  · intro h i
    exact Matrix.ext fun a b ↦ (h_entry a b).1 (congrFun₂ h a b) i
  · intro h
    exact Matrix.ext fun a b ↦ (h_entry a b).2 (fun i ↦ congrFun₂ (h i) a b)

end DividedSplitting

end ThetaLift.Rows

end
