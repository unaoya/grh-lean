module

public import AutomorphicTheory.ThetaLift.DescentPair.CharacterPairLift
public import AutomorphicTheory.ThetaLift.DescentPair.ThetaLift
public import Foundations.LinearAlgebra.General.LinearAlgebra.TensorChains
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.SplitTameCharacters

/-!
# Local factors in the norm of the character pair lift

The finite parabolic and stabiliser indices, the finite block mass and the archimedean
Fock norm are evaluated separately from the inner product formula.

## Relation to the literature

Source: undetermined.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Weil


open Exchange


noncomputable section

namespace ThetaLift

open Matrix Fintype ComplexConjugate MeasureTheory Fock Complex SiegelWeil Rows Finset MulAction
  Space Subgroup

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] (X : LValueData E n)

/-- Let `F` be the residue field at `w` and `i : n` the index given by the embedding
`X.descentPair.incl : Unit ↪ n`. The subgroup `rangeParabolic` of `GL n F`, the stabiliser of the
hyperplane spanned by the basis vectors other than the `i`-th, has index
`1 + q + ⋯ + q ^ (card n - 1)`, where `q = #F`. -/
lemma LValueData.index_rangeParabolic_incl (w : FinPlace E) :
    (rangeParabolic (R := ResField w) X.descentPair.incl).index =
      ∑ j ∈ range (card n), Nat.card (ResField w) ^ j := by
  -- The inverse transpose takes it to the block triangular group, the stabiliser of a line.
  rw [index_rangeParabolic]
  refine index_stabilizer_line (X.descentPair.incl ()) fun g ↦ forall_congr' fun j ↦ ?_
  -- `False < True` in `Prop`, so the block condition concerns the entries in column `incl ()`.
  have h_lt (k : n) : (k ∉ Set.range X.descentPair.incl) < (j ∉ Set.range X.descentPair.incl) ↔
      k = X.descentPair.incl () ∧ j ≠ X.descentPair.incl () := by
    simp only [Set.mem_range, lt_iff_le_not_ge, le_Prop_eq]
    grind
  simp only [h_lt, and_imp, forall_eq]

/-- Let `F` be the residue field at `w`. The matrix `inclMatrix F X.descentPair.incl` has one
column, a standard basis vector of `F ^ n`. The index of its stabiliser in `GL n F` is the number
`#F ^ card n - 1` of non-zero vectors. -/
lemma LValueData.index_stabilizer_inclMatrix_col (w : FinPlace E) :
    (stabilizer (GL n (ResField w)) (inclMatrix (ResField w) X.descentPair.incl).col).index =
      Nat.card (ResField w) ^ Fintype.card n - 1 := by
  set A : Matrix n Unit (ResField w) := inclMatrix (ResField w) X.descentPair.incl
  have h_stab : stabilizer (GL n (ResField w)) A.col = stabilizer (GL n (ResField w)) (A.col ()) :=
    ext fun _ ↦ funext_iff.trans Unique.forall_iff
  rw [h_stab, index_stabilizer_GL_vector (by simp [A, funext_iff, Matrix.one_apply])]

/-- The pairing `fockPairing ℂ P Q = P(∂) Q (0)` of two polynomials is unchanged when the variables
are renamed along an injective map. -/
lemma fockPairing_rename_rename {σ τ : Type} (e : σ ↪ τ) (P Q : MvPolynomial σ ℂ) :
    fockPairing ℂ (P.rename e) (Q.rename e) = fockPairing ℂ P Q := by
  change jet ℂ (P.rename e) (Q.rename e : MvPolynomial τ ℂ) = jet ℂ P Q
  rw [← MvPowerSeries.rename_coe, jet_rename e rfl]

/-- Let `X` be lift data and `κ = X.descentPair.columnCount` the weight with one row of length
`X.rowLength τ` at each infinite place `τ`. Let `η` be its highest weight vector, for the order of
the basis given by `paramV`, the doubled Harish-Chandra parameter of this weight, and let
`P = fockPoly η` be the polynomial in the coordinates of `Hom(W, V)` at the infinite places that
corresponds to `η`, with `W`, `V` the definite spaces of ranks `1` and `card n`. Then the squared
Fock norm `⟨P̄, P⟩` is the hook number, where `⟨P, Q⟩ = fockPairing ℂ P Q = P(∂) Q (0)`. -/
lemma LValueData.fockPairing_fockPoly_highestVector :
    fockPairing ℂ ((X.descentPair.fockPoly
      (highestVector X.descentPair.columnCount X.descentPair.paramV)).map conj)
        (X.descentPair.fockPoly (highestVector X.descentPair.columnCount X.descentPair.paramV)) =
      hookNumber X.descentPair.columnCount (rankAt fun _ : NumberField.InfinitePlace E ↦ n) := by
  -- The pairing of the polynomials `toPoly` is the hook number times the Gram form, which is `1`
  -- on the highest vector; `toPoly` is the harmonic polynomial with its variables renamed.
  let η : WeylIndex n X.descentPair.columnCount → ℂ :=
    highestVector X.descentPair.columnCount X.descentPair.paramV
  have h_unit : gramForm η η = 1 :=
    gramForm_highestVector_self fun w ↦ (X.descentPair.isHCParam_paramV w).1
  have h_gram :
      fockPairing ℂ (toPoly (fun _ ↦ n) X.descentPair.columnCount (conj ∘ η))
        (toPoly (fun _ ↦ n) X.descentPair.columnCount η) =
        hookNumber X.descentPair.columnCount (rankAt fun _ ↦ n) * gramForm η η :=
    fockPairing_toPoly_toPoly ..
  let e : NumberField.InfinitePlace E × n × Unit ↪ (Σ _ : NumberField.InfinitePlace E, n) × ℕ :=
    ⟨fun c ↦ (⟨c.1, c.2.1⟩, 0), by simp_intro _ [Prod.ext_iff]⟩
  have h_rename : toPoly (fun _ ↦ n) X.descentPair.columnCount η = (X.descentPair.fockPoly η).rename
    e :=
    X.toPoly_eq_rename_fockPoly η
  rwa [h_unit, mul_one, ← map_toPoly, h_rename, MvPolynomial.map_rename,
    fockPairing_rename_rename] at h_gram
/-- The group `GL Unit (ResField w)` of invertible 1×1 matrices over the residue field `ResField w`
at `w` has as many elements as the unit group `(ResField w)ˣ` of this field. -/
lemma natCard_GL_unit_resField (w : FinPlace E) :
    Nat.card (GL Unit (ResField w)) = Nat.card (ResField w)ˣ :=
  Nat.card_congr (Units.mapEquiv uniqueRingEquiv.toMulEquiv).toEquiv

omit [DecidableEq n] in
/-- The index of the level `X.chosenLevel` in the integral points of `U(1)` is the product of the
numbers `q - 1` of units of the residue fields at the places `X.chosenPlace`. -/
lemma LValueData.stdLevelIndex_chosenLevel :
    (stdLevelIndex X.chosenLevel : ℂ) = ∏ i : X.ChosenIndex, (((X.chosenPlace i).q : ℂ) - 1) := by
  simp [stdLevelIndex, relIndex_levelOf, natCard_GL_unit_resField,
    Nat.card_units, Nat.card_pi, card_ResField]

/-- For lift data `X` let `i` be the index that the embedding `X.descentPair.incl : Unit ↪ n` picks.
The group `descentResidueLevel` consists of the families in the `GL n k_w`, over the places `w` of
the data (`toLevelPlaces`), that fix the `i`-th basis vector at each `X.chosenPlace` and preserve
the span of the other basis vectors at each `X.twistPlace`. Its preimage `levelOf` under reduction
is the level of the forms on `U(n)`. Its index (`relIndex`) in the group `stdLevel E n` of integral
points has a factor `q ^ N - 1` at each place `X.chosenPlace`, where a vector is fixed, and
`1 + q + ⋯ + q ^ (N - 1)` at each place `X.twistPlace`, where a hyperplane is preserved. Here
`N = card n` and `q` is the norm of the place. -/
lemma LValueData.relIndex_descentResidueLevel :
    ((levelOf X.descentPair.placeAt (descentResidueLevel X.descentPair.toLevelPlaces
      X.descentPair.incl)).relIndex
        (stdLevel E n) : ℂ) =
      (∏ i : X.ChosenIndex, (((X.chosenPlace i).q : ℂ) ^ card n - 1)) *
        ∏ i : X.TwistIndex, ∑ j ∈ range (card n), ((X.twistPlace i).q : ℂ) ^ j := by
  simp +instances [descentResidueLevel, ↓relIndex_levelOf, Seesaw.index_pi_univ,
    X.index_rangeParabolic_incl,
    X.index_stabilizer_inclMatrix_col, card_ResField]

/-- The mean of `|Ψ|²` for the block datum `Ψ = X.descentPair.blockFn`, that is the proportion of
the columns in its support, written as an explicit product (see `blockMass_eq_blockMeanSquare_div`):
a factor `q ^ (-card n)` at each place `X.chosenPlace` and `(q - 1) / q` at each place
`X.twistPlace`, where `q` is the norm of the place. -/
def LValueData.blockMeanSquare : ℂ :=
  (∏ i : X.ChosenIndex, (((X.chosenPlace i).q : ℂ) ^ Fintype.card n)⁻¹) *
    ∏ i : X.TwistIndex, (((X.twistPlace i).q : ℂ) - 1) / (X.twistPlace i).q

/-- For lift data `X` the block datum `Ψ = X.descentPair.blockFn` is a function of the columns `x`
of length `card n` modulo the places of `X`: it is zero unless `x` reduces at each `X.chosenPlace`
to one fixed basis vector, and then it is the product over the `X.twistPlace` of the tame characters
at one fixed entry of `x`. The mass `X.descentPair.blockMass` is defined as the sum of `|Ψ x|²` over
these columns, divided by the number of columns and by the order of the product of the groups
`GL Unit k_w` at the places `X.chosenPlace`. It equals the product `X.blockMeanSquare` of `q ^ (-N)`
over the chosen places and `(q - 1) / q` over the twist places (`q` the norm of the place,
`N = card n`), divided by the index of `X.chosenLevel` in the integral points of `U(1)`. -/
lemma LValueData.blockMass_eq_blockMeanSquare_div :
    X.descentPair.blockMass = X.blockMeanSquare / stdLevelIndex X.chosenLevel := by
  have h_twist (w : FinPlace E) :
      ((w.q : ℂ) - 1) / w.q = (w.q - 1) * w.q ^ (card n - 1) / w.q ^ card n := by
    rw [← pow_sub_one_mul X.one_lt_card.ne_bot (w.q : ℂ)]
    field_simp
  calc X.descentPair.blockMass
      = (∏ i, (((X.twistPlace i).q : ℂ) - 1) * ((X.twistPlace i).q : ℂ) ^ (card n - 1)) /
          ((∏ i, ((X.chosenPlace i).q : ℂ) ^ card n) * ∏ i, ((X.twistPlace i).q : ℂ) ^ card n) /
          ∏ i, (((X.chosenPlace i).q : ℂ) - 1) := by
        -- `Nat.card` is kept, so that `Nat.card_pi` splits the products of groups.
        simp +instances [DescentPair.blockMass, X.card_levelModulus_residueRing, Nat.card_pi,
          natCard_GL_unit_resField, Nat.card_units, mul_pow, prod_mul_distrib, prod_pow,
          card_ResField, DescentPair.rankDiff, -Nat.card_eq_fintype_card]
    _ = X.blockMeanSquare / stdLevelIndex X.chosenLevel := by
        simp only [X.stdLevelIndex_chosenLevel, blockMeanSquare, h_twist, prod_div_distrib,
          prod_inv_distrib]
        ring

/-- Let `F = X.descentPair.blockDatum` be the finite datum given by the function
`X.descentPair.blockFn` of columns modulo the places of `X` and by the vacuum at the other finite
places. Let `S₀` be the set of the places of `X` and their conjugates, and `J = X.chosenLevel`. Then
`F` is sharp for the action `ω` of `U(1)` with character `X.descentPair.charV`: it is a vacuum off
`S₀`, and at the finite points `g` integral off `S₀` the coefficient `⟨F, ω(g) F⟩` is `⟨F, F⟩ ≠ 0`
for `g ∈ J` and `0` otherwise. Its mass, `⟨F, F⟩` over the index of `J`, is the mean square
`X.blockMeanSquare` of the block datum over this index. -/
lemma LValueData.isSharp_blockDatum [WeilData E] :
    IsSharp X.descentPair.charV X.places.conjClosure X.descentPair.blockDatum.val X.chosenLevel
      (X.blockMeanSquare / stdLevelIndex X.chosenLevel) := by
  have h_places : (X.descentPair.levelModulus 1).places = X.places := places_levelModulus
  rw [← X.blockMass_eq_blockMeanSquare_div, ← h_places]
  exact X.descentPair.isSharp_blockDatum (.inl fun _ _ ↦ rfl)

/-- A place of the lift data `X` of norm `q` enters the norm of the lift, besides the index of
`X.chosenLevel` at a chosen place, through three factors:
* its factor in `blockMeanSquare`, the mean square of the block datum: `q ^ (-N)` at a place
`X.chosenPlace` and `(q - 1) / q` at a place `X.twistPlace`, where `N = card n`;
* its factor in the index (`relIndex`) of the level of the forms on `U(n)` in the integral points
`stdLevel E n`.
* the factor `(1 - q ^ (-N))⁻¹` of `ζ_F(N)`, with `F` the real subfield.

So the product over all places of `X` is `N(Q) ^ (N - 1)`, with `N(Q)` the product of the norms of
the twist places.
The name `blockMeanSquare_mul_relIndex_mul_prod_eq_pow` listed the three factors. -/
lemma LValueData.levelEulerCorrection_eq_twistNorm_pow :
    X.blockMeanSquare *
        (levelOf X.descentPair.placeAt (descentResidueLevel X.descentPair.toLevelPlaces
          X.descentPair.incl)).relIndex
          (stdLevel E n) *
        ∏ i : X.ChosenIndex ⊕ X.TwistIndex, (1 - (((X.placeAt i).q : ℂ) ^ Fintype.card n)⁻¹)⁻¹ =
      (∏ i : X.TwistIndex, (X.twistPlace i).q : ℕ) ^ (Fintype.card n - 1) := by
  have h_card : card n ≠ 0 := X.one_lt_card.ne_bot
  have h_ne (w : FinPlace E) : (w.q : ℂ) ^ card n - 1 ≠ 0 :=
    sub_ne_zero.2 (mod_cast (one_lt_pow₀ w.one_lt_q h_card).ne')
  have h_chosen (w : FinPlace E) :
      ((w.q : ℂ) ^ card n)⁻¹ * (w.q ^ card n - 1) * (1 - ((w.q : ℂ) ^ card n)⁻¹)⁻¹ = 1 := by
    field_simp [h_ne w]
  have h_twist (w : FinPlace E) : ((w.q : ℂ) - 1) / w.q * (∑ j ∈ range (card n), (w.q : ℂ) ^ j) *
      (1 - ((w.q : ℂ) ^ card n)⁻¹)⁻¹ = w.q ^ (card n - 1) := by
    rw [div_mul_eq_mul_div, mul_geom_sum]
    field_simp [h_ne w]
    rw [mul_pow_sub_one h_card]
  calc _ = (∏ i, ((X.chosenPlace i).q ^ card n : ℂ)⁻¹ * ((X.chosenPlace i).q ^ card n - 1) *
          (1 - ((X.chosenPlace i).q ^ card n : ℂ)⁻¹)⁻¹) *
        ∏ i, (((X.twistPlace i).q : ℂ) - 1) / (X.twistPlace i).q *
          (∑ j ∈ range (card n), ((X.twistPlace i).q : ℂ) ^ j) *
          (1 - ((X.twistPlace i).q ^ card n : ℂ)⁻¹)⁻¹ := by
        simp only [blockMeanSquare, X.relIndex_descentResidueLevel, prod_sum_type, prod_mul_distrib,
          Sum.elim_inl, Sum.elim_inr]
        ring
    _ = _ := by simp [h_chosen, h_twist, prod_pow]

/-- For lift data `X` let `v` be the Fock vector (`polyVector`) of the polynomial `fockPoly η` of
the highest weight vector `η` of the weight `X.descentPair.columnCount`, which has one row of length
`X.rowLength τ` at each infinite place `τ`; the basis is ordered by `paramV`, the doubled
Harish-Chandra parameter of this weight. Both hermitian spaces, `W` of rank `1` and that of rank
`card n`, are definite, so the signs `realSigns E (homSigns 1 1)` of the coordinates of the Fock
space are all `1`, and the real points `GInf E X.descentPair.signs` of `U(1)` are one circle for
each infinite place. Let `ω` be the real Weil representation `realPairWeil γ γ'` of `U(1) × U(n)`,
in which `(x, y)` acts by the Fock operator times `∏ τ, det (y τ) ^ γ τ * det (x τ) ^ (-γ' τ)`. Here
`γ = X.descentPair.detExp` is the power of the determinant in the weight of the forms on `U(n)`, and
`γ' τ = -X.rowLength τ`, so that `ω(x, 1)` fixes `v`. Then the integral over the real points `x` of
`U(1)` of `⟨v, ω(x, 1) v⟩` times the Petersson product `⟨1, 1⟩` on `W` is the hook number times the
volume of the adelic quotient `[U(1)]`, the total mass of `quotMeasure` of `stdSpace E Unit`. -/
lemma LValueData.integral_fockInner_realPairWeil :
    ∫ x : GInf E X.descentPair.signs,
        fockInner (polyVector (realSigns E (homSigns 1 1))
            (X.descentPair.fockPoly (highestVector X.descentPair.columnCount X.descentPair.paramV)))
          (realPairWeil X.descentPair.detExp
            (fun τ : NumberField.InfinitePlace E ↦ -(X.rowLength τ : ℤ)) (x, 1)
            (polyVector (realSigns E (homSigns 1 1))
              (X.descentPair.fockPoly (highestVector X.descentPair.columnCount
                X.descentPair.paramV)))) *
          X.descentPair.W.petersson 1 1 =
      hookNumber X.descentPair.columnCount (rankAt fun _ : NumberField.InfinitePlace E ↦ n) *
        ((stdSpace E Unit).quotMeasure.real .univ : ℂ) := by
  -- The real points of `U(1)` fix `v`, so `⟨v, ω(x, 1) v⟩` is the squared norm of `v`.
  set v := polyVector (realSigns E (homSigns (1 : Unit → ℤˣ) (1 : n → ℤˣ)))
    (X.descentPair.fockPoly (highestVector X.descentPair.columnCount X.descentPair.paramV))
  have h_norm (x : GInf E X.descentPair.signs) :
      fockInner v (realPairWeil X.descentPair.detExp (fun τ ↦ -(X.rowLength τ : ℤ)) (x, 1) v) =
        hookNumber X.descentPair.columnCount (rankAt fun _ : NumberField.InfinitePlace E ↦ n) := by
    simp +instances [← X.fockPairing_fockPoly_highestVector, v, fockInner_polyVector,
      fockPoly_eq_schurCoeffPoly, realPairWeil_schurCoeffPoly X.isLiftWeight]
  simp [h_norm, petersson]

end ThetaLift

end
