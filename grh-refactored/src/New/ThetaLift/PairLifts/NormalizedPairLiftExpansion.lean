module

public import New.ThetaLift.PairLifts.CharacterLiftNorm
public import New.AutomorphicForm.FormSpaces.ClassNumberBounds
public import AutomorphicTheory.AutomorphicForm.General.ClassCount
public import New.NumberTheory.Levels.LevelM.ArchimedeanGeneratorNorm
public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair
public import AutomorphicTheory.Weil.DualPair.KernelLaws

/-! # Expansion of the normalized pair lift in kernel values -/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Exchange

noncomputable section

namespace New.Data

open Matrix Fintype LValueData LevelPlaces Parameters Complex Circle Finset Exchange Rows

variable {P : Parameters} {D : Data P} {pair : CriticalPair (P := P) D} {n : Type} [Fintype n]
  [DecidableEq n] (H : pair.HasLiftRank n) (ϑ : D.TameChar)

namespace CriticalPair

/-- For a critical pair `pair = (ν, z)`, a bound `D.t ≤ exp l` on the number `D.t`, which bounds `z`,
is also the bound `z ≤ exp l`. -/
instance {l : ℝ} [D.HasLogUpper D.t l] : D.HasLogUpper pair.z l := D.hasLogUpper_of_le pair.z_mem.2

/-! ### The lift as a sum of kernel values, and its integrality -/

/-- The point datum of the pair `pair` at the modulus `Q` of `ϑ`, a Schwartz function on the finite
adelic points of `Hom(E, E^n)`. It is the vacuum off the chosen places (the places of the two level
primes of `D`) and the places of `Q`; at these places it is the indicator `identityBlockIndicator`,
taken modulo `levelModulus 1` (the product of all of them), of the columns that reduce to one fixed
basis vector at the chosen places and have the entry `1` in that position at the places of `Q`. The
factor `P.vacuumScale D.towerExp ^ card n` makes the vacuum integral; here `lValueData H ϑ` is the
lift data of `pair` twisted by `ϑ`. -/
def pointDatum : ((stdSpace D.E Unit).hom (stdSpace D.E n)).finitePart :=
  P.vacuumScale D.towerExp ^ Fintype.card (n × Unit) •
    vacuumDatum (stdSpace D.E Unit) (stdSpace D.E n) ((lValueData H ϑ).descentPair.levelModulus 1)
      (lValueData H ϑ).descentPair.identityBlockIndicator

/-- The kernel of the pair `pair` twisted by `ϑ`: for finite points `g` of `U(1)` and `h` of `U(2 z)`,
the vector of derivatives at zero (jet) of the theta function of `pointDatum H ϑ` at `(g, h)`, in
the weight `κ` of the lift, with one coordinate for each index in the basis `WeylIndexFamily` of
that weight. The variables are scaled by `star D.piMBar * P.jetScale D.towerExp`: the period scale
of the Taylor series at the exponent `D.towerExp` that picks the field `D.E` in its tower, times the
conjugate of `D.piMBar`, an integer of `P.K` of norm the product of the two level primes. -/
abbrev pointKernel :
    Gf D.E Unit → Gf D.E n → WeylIndexFamily (fun _ ↦ n) (lValueData H ϑ).descentPair.columnCount →
      ℂ :=
  (lValueData H ϑ).kernelValue (star ↑D.piMBar * P.jetScale D.towerExp) (pointDatum H ϑ)

/-- Let `pair = (ν, z)` be a critical pair with `z ≥ 2`, let `n` have `2 z` elements (hypothesis `H`),
let `ϑ` be a tame character, and let `g`, `h` be finite adelic points of `U(1)` and `U(n)` over
`D.E`. For `X = lValueData H ϑ`, the lift data of `ν ϑ`, the form `X.kernelForm g` on `U(n)` is the
theta kernel at `g` of the block datum `X.descentPair.blockDatum`, with unscaled derivatives. Its
value at `h`, times the normalising factor, is the sum of the values of the scaled theta kernel
`pointKernel H ϑ` at `(g * twistResidueLift A, h)`. Here `A` runs over the families of units of the
residue fields at the modulus of `ϑ`, and `twistResidueLift A` is an integral lift of `A⁻¹`.

The factor is `a ^ card n * b ^ pair.rowLengthSum`. The number `a = P.vacuumScale D.towerExp` makes the
vacuum Schwartz function of rank one integral. The number `b` scales the variables of the Taylor
series: it is the period scale `P.jetScale D.towerExp` times the conjugate of `D.piMBar`, an integer
of `P.K` of norm `D.M`. -/
lemma smul_kernelForm_apply (H : pair.HasLiftRank n) (ϑ : D.TameChar) (g : Gf D.E Unit)
    (h : Gf D.E n) :
    (P.vacuumScale D.towerExp ^ card n * (star (D.piMBar : ℂ) * P.jetScale D.towerExp) ^
      pair.rowLengthSum) •
        (lValueData H ϑ).kernelForm g h =
      ∑ A : TwistGL (D.levelPlaces ϑ) Unit,
        pointKernel H ϑ (g * (D.levelPlaces ϑ).twistResidueLift A) h := by
  let X : LValueData D.E n := lValueData H ϑ
  have boxes_eq : boxes X.descentPair.columnCount (card n) = pair.rowLengthSum := by
    simp [X, boxes, DescentPair.columnCount, mixedWeight, (lValueData H ϑ).one_lt_card,
      Pi.single_apply]
  have form_eq : X.kernelForm g h = ∑ A : TwistGL (D.levelPlaces ϑ) Unit, X.kernelValue 1
      (vacuumDatum (stdSpace D.E Unit) (stdSpace D.E n) (X.descentPair.levelModulus 1)
        X.descentPair.identityBlockIndicator) (g * (D.levelPlaces ϑ).twistResidueLift A) h := by
    simp [X, vacuumDatum, kernelForm_apply, kernelValue, DescentPair.blockDatum_eq_sum_modDatum,
      sum_mulVec, rep_apply_apply]
  -- the two scales of `pointKernel` come out of the datum and of the jets as powers
  simp [X, form_eq, smul_sum, kernelValue, pointDatum, boxes_eq, smul_smul, smul_mulVec,
    schurJet_jetSeries_eq_smul (isLiftWeight _) (_ * _)]

/-- Let `pair = (ν, z)` be a critical pair with `z ≥ 2`, let `n` have `2 z` elements (hypothesis `H`),
and let `ϑ` be a tame character. The form `normalizedPairLift H ϑ` is the normalised theta lift of `ν ϑ`
from `U(1)` to `U(n)`; the character is part of the Weil action, so that the function lifted is the
constant `1`. Its value at a finite adelic point `h` of `U(n)` is the sum of the values of the theta
kernel `pointKernel H ϑ` at `(c.1.out * twistResidueLift c.2, h)`. Here `c.1` runs over the double
cosets of the finite adelic `U(1)` by its rational points and `D.chosenLevel`, `c.1.out` is a
representative, `c.2` runs over the families of units of the residue fields at the modulus of `ϑ`,
and `twistResidueLift c.2` is an integral lift of the inverse family. -/
lemma normalizedPairLift_apply (H : pair.HasLiftRank n) (ϑ : D.TameChar) (h : Gf D.E n) :
    normalizedPairLift H ϑ h =
      ∑ c : StdClasses (n := Unit) D.chosenLevel × TwistGL (D.levelPlaces ϑ) Unit,
        pointKernel H ϑ (c.1.out * (D.levelPlaces ϑ).twistResidueLift c.2) h := by
  -- the classes of `U(1)` at this level have no automorphisms, so the class sum is a plain sum
  have classAut_eq (g : Gf D.E Unit) : classAut (stdSpace D.E Unit).Γf D.chosenLevel g = ⊥ :=
    D.classAut_eq_bot_of_le_chosenLevel le_rfl (by simpa using D.nat_le_of_hasLogBound) g
  have lift_eq : (lValueData H ϑ).pairLift =
      ∑ c : StdClasses (n := Unit) D.chosenLevel, (lValueData H ϑ).kernelForm c.out := by
    change classSum (stdSpace D.E Unit).Γf D.chosenLevel (lValueData H ϑ).kernelForm = _
    rw [classSum, ← finsum_eq_sum_of_fintype]
    exact finsum_congr fun c ↦ by simp [classAut_eq]
  rw [sum_prod_type, normalizedPairLift, lift_eq]
  simp only [← smul_kernelForm_apply, apply_eq_evalForm, map_smul, map_sum, smul_sum]

/-! ## Dependence on the twist -/

/-- The index set of the sum in `normalizedPairLift_apply`: pairs of a class of `U(1)` at the principal
level at the chosen places and a family of units of the residue fields at the modulus of `ϑ`. -/
abbrev NormalizedPairLiftIndex : Type :=
  StdClasses (n := Unit) D.chosenLevel × TwistGL (D.levelPlaces ϑ) Unit

/-- The finite point of `U(1)` attached to an index: the representative of the class times
`twistResidueLift` of the family of units, a lift of the inverse family. -/
abbrev liftPoint (a : NormalizedPairLiftIndex ϑ) : Gf D.E Unit :=
  a.1.out * (D.levelPlaces ϑ).twistResidueLift a.2

/-- Let `pair = (ν, z)` be a pair with `z ≥ 2`, let `n` have `2 z` elements, and let `ϑ`, `ϑ'` be tame
characters with the same modulus. The value of the lift of `ν ϑ'` at a finite point `h` of `U(n)` is
the sum over `a` of `ϑ'(det (1, g))⁻¹` times the value at `(g, h)` of the theta kernel of `pair`
twisted by `ϑ.pow 0`, the trivial character regarded as tame of modulus `ϑ.Q`. Here `a` is a class
of `U(1)` at the principal level at the chosen places with a family of units of the residue fields
at the modulus, `g = liftPoint ϑ a` is the finite point of `U(1)` attached to `a`, and `(1, g)` is
the adelic point with component `1` at the infinite places and finite part `g`. -/
lemma normalizedPairLift_apply_eq_sum_smul (H : pair.HasLiftRank n) (ϑ : D.TameChar) {ϑ' : D.TameChar}
    (hQ : ϑ'.Q = ϑ.Q) (h : Gf D.E n) :
    normalizedPairLift H ϑ' h = ∑ a : NormalizedPairLiftIndex ϑ,
      (ϑ'.toAutChar.1 (G.det (s := 1) (1, liftPoint ϑ a)) : ℂ)⁻¹ •
        pointKernel H (ϑ.pow 0) (liftPoint ϑ a) h := by
  obtain ⟨χ, Q, ψ, hasWeight, ψ_eq_one, star_notMem, coprime⟩ := ϑ'
  obtain rfl : Q = ϑ.Q := hQ
  -- the character is a scalar factor of the Weil action (`pairWeil_apply`); the point datum and
  -- the points `liftPoint` depend on the modulus only
  simp [normalizedPairLift_apply, TameChar.pow, kernelValue, pairWeil_apply, rankTwist, smul_smul,
    smul_mulVec]
  -- the scalar factors of the two sides agree up to their order
  ac_rfl

/-- The class sum over `U(2 z)`, at the level of the lift, of the Gram pairing of the values at
`liftPoint ϑ b` and `liftPoint ϑ a` of the kernel of the trivial character of modulus `ϑ.Q`. A
single term of the lift need not have this level; the sum is taken at fixed representatives of the
classes. -/
def kernelPairing (a b : NormalizedPairLiftIndex ϑ) : ℂ :=
  classSum stdRatPoints (lValueData H ϑ).descentPair.levelGroup fun k : Gf D.E n ↦
    gramForm (pointKernel H (ϑ.pow 0) (liftPoint ϑ b) k) (pointKernel H (ϑ.pow 0) (liftPoint ϑ a) k)

/-- Let `pair = (ν, z)` be a critical pair with `z ≥ 2`, let `n` have `2 z` elements (hypothesis `H`),
and let `ϑ`, `ϑ'` be tame characters with the same modulus. The squared norm of the theta lift
`normalizedPairLift H ϑ'` of `ν ϑ'` to `U(n)` (the class sum, at the level of the lift, of the Gram
pairings of its values with themselves) is the sum of the numbers
`ϑ'(det (g b / g a)) * kernelPairing H ϑ a b`, where `g a` is the adelic point of `U(1)` with
component `1` at the infinite places and finite part `liftPoint ϑ a`. Here `a`, `b` run over
`NormalizedPairLiftIndex ϑ`, and `kernelPairing H ϑ a b` is the same class sum for the kernels of `pair`
twisted by the trivial character of that modulus, taken at `g b` and `g a`. -/
lemma norm_sq_normalizedPairLift_eq_sum (H : pair.HasLiftRank n) (ϑ : D.TameChar) {ϑ' : D.TameChar}
    (hQ : ϑ'.Q = ϑ.Q) :
    (‖normalizedPairLift H ϑ'‖ : ℂ) ^ 2 =
      ∑ a : NormalizedPairLiftIndex ϑ, ∑ b : NormalizedPairLiftIndex ϑ,
        ϑ'.toAutChar.1 (G.det (s := 1) ((1, liftPoint ϑ b) / (1, liftPoint ϑ a))) *
          kernelPairing H ϑ a b := by
  -- the level depends on the modulus only
  have levelGroup_eq : (lValueData H ϑ').descentPair.levelGroup =
      (lValueData H ϑ).descentPair.levelGroup := by
    obtain ⟨⟩ := ϑ'
    cases hQ
    rfl
  let c (a : NormalizedPairLiftIndex ϑ) : Circle := ϑ'.toAutChar.1 (G.det (s := 1) (1, liftPoint ϑ a))
  calc (‖normalizedPairLift H ϑ'‖ : ℂ) ^ 2
      = classSum stdRatPoints (lValueData H ϑ).descentPair.levelGroup fun k : Gf D.E n ↦
          gramForm (normalizedPairLift H ϑ' k) (normalizedPairLift H ϑ' k) := by
        simp [← coe_algebraMap, ← inner_self_eq_norm_sq_to_K, inner, levelGroup_eq,
          LevelForm.innerAt_eq_stdClassSum]
    -- expand both arguments of the sesquilinear form; `conj (c b)⁻¹ = c b`
    _ = ∑ a : NormalizedPairLiftIndex ϑ, ∑ b : NormalizedPairLiftIndex ϑ,
          (c a : ℂ)⁻¹ * (c b * kernelPairing H ϑ a b) := by
        simp [c, normalizedPairLift_apply_eq_sum_smul H ϑ hQ, mul_sum, classSum_sum, ← coe_inv_eq_conj,
          ← mul_classSum, kernelPairing]
    _ = _ := by simp_rw [c, map_div, Circle.coe_div, div_eq_inv_mul, mul_assoc]

end CriticalPair

end New.Data

end
