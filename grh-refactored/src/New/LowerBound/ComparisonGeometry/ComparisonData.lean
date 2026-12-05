module

public import KeyTheorems.Exchange.DefiniteSpace.CarrierIndices
public import Representations.DiscreteSeries.HarishChandra.BasisOrder
public import AutomorphicTheory.ThetaLift.DiscreteSeries.Holomorphic.KernelSeparationBounds
public import KeyTheorems.Exchange.DefiniteSpace.CarrierCharacters
public import New.ThetaLift.SingleLifts.DescentPairOfData
public import AutomorphicTheory.ThetaLift.Weil.HolomorphicTheta.HolomorphicData
public import New.YoungDiagram.Indices.LabelsAndIndexTypes
public import New.AutomorphicForm.Levels.ExchangeModuli
public import New.NumberTheory.Twists.TwistConductorPlaces
public import New.NumberTheory.Levels.LevelM.ChosenIdeles
public import New.YoungDiagram.Grids.TargetParameter
public import New.AutomorphicForm.Levels.TwistLevels
public import New.AutomorphicForm.Spaces.GradedLiftSpaces
public import New.AutomorphicForm.FormSpaces.PrincipalForms
public import New.ThetaLift.LowerRow.RowLiftData
public import AutomorphicTheory.ThetaLift.Weil.Seesaw
public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair
public import AutomorphicTheory.ThetaFunction.SpaceTheta.VacuumData
public import New.YoungDiagram.Indices.RowIndices
public import AutomorphicTheory.ThetaLift.Chains.LiftLawsModuloN
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.Residues
public import New.YoungDiagram.Indices.LiftRanks
public import New.AutomorphicForm.Levels.SourceLevel
public import New.AutomorphicForm.Levels.SourceForms
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import New.ThetaLift.UpperRow.ColumnLiftData
public import GaloisRepresentations.Selmer.GaloisRep.LocalGlobal.HeckeBaseChange
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus
public import Representations.SchurModule.GLn.Branching.IntegralMap
public import AutomorphicTheory.Weil.DualPair.LevelModulus
public import New.AutomorphicForm.Levels.ChosenLevel
public import New.NumberTheory.Levels.LevelM.ChosenResidueGroupOrders
public import New.Setting.Sizes.ResidueCharacterOrder
public import New.NumberTheory.Levels.LevelN.SplitPrimeValuations
public import AutomorphicTheory.ThetaLift.Chains.LiftChains
public import Foundations.LinearAlgebra.General.LinearAlgebra.BlockEmbeddings
public import GaloisRepresentations.Existence.Shimura.HeckeTower.HeckeData
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs
public import New.NumberTheory.Sizes.ArithmeticScaleBounds
public import New.Setting.Sizes.ScaleAndTowerBounds
public import New.NumberTheory.Twists.TameCharacters
public import New.NumberTheory.Levels.LevelM.ChosenPlaceFamily
public import Representations.FiniteGL.Shintani.LabelCharacters
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.SplitTameCharacters
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.MatrixReduction
public import Foundations.LinearAlgebra.General.LinearAlgebra.TensorChains
public import New.YoungDiagram.Weights.Weights
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.SquarefreeIdeles
public import AutomorphicTheory.AutomorphicForm.Spaces.GradedLattices
public import AutomorphicTheory.ThetaLift.Chains.AdmissibleTranslateCombinations
public import Representations.UnitaryGroups.Weil.Periods.Grading
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import Foundations.LinearAlgebra.Adelic.Unitary.NegativeSignCounts
public import NumberTheory.ClassField.HeckeCharacter.AlgebraicValues
public import AutomorphicTheory.Weil.DualPair.WeilAction
public import New.YoungDiagram.Grids.Parameters

/-!
# Data for the comparison operator

Index choices, carrier forms, and character data used in the lower-bound comparison.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Exchange

noncomputable section

/-! ## Stacked determinants, the trivial modulus, the carrier φ° and the coefficients 𝖺 -/

namespace New.Rows
open AutomorphicForm.Rows MatrixAlgebra.Rows ThetaLift.Rows UnitaryGroups.Rows Weil.Rows

open Matrix MvPolynomial WeilData NumberField

variable {Φ l n n' : Type} [Fintype l] [DecidableEq l] [Fintype n'] [DecidableEq n']

variable (E : Type) [Field E] [CMType E] [WeilData E] (m : ℕ)

/-- The modulus of E whose ideal is the whole ring of integers. -/
abbrev unitModulus (E : Type) [Field E] [NumberField E] [IsCMField E] : Modulus E where
  ideal := ⊤
  ne_bot := top_ne_bot
  not_le_star w := by simp [w.isPrime.ne_top']

/-- The carrier φ°: the theta lift of the constant function 1 from the unitary group of the negative
definite space I_m⁻ to that of the space S with signs +1 on `Fin (2 * m)` and −1 on `Fin m`. The
theta kernel is taken with trivial modulus, function 1 and the polynomial ∏_τ det(y⁻_τ)^{2m}, where
y⁻_τ is the m × m block of variables in the rows of sign −1. Its characters are υ^m and 1, so it is
υ(det g′)^m times the kernel with standard characters, for g′ in the group of I_m⁻. -/
def carrierForm : G E ((1 : Fin ((2 : ℕ) * m) → ℤˣ) ⊕ᵥ (-1 : Fin m → ℤˣ)) → ℂ :=
  Space.lift
    (pairThetaKer (stdSpace E (Fin m)).neg (signedSpace E (1 ⊕ᵥ -1 : Fin (2 * m) ⊕ Fin m → ℤˣ))
      (upsilonU1 ^ m) 1)
    (modDatum (stdSpace E (Fin m)).neg (signedSpace E (1 ⊕ᵥ -1)) (unitModulus E) 1
      (Fock.polyVector (realSigns E (homSigns (-1) (1 ⊕ᵥ -1)))
        (∏ τ : InfinitePlace E, variableMinor τ Sum.inr id ^ (2 * m)))) fun _ ↦ 1

variable {E}

/-- The function `𝖺(h) c(det h)` on the finite adelic points of `U(I_{n'})`: the class sum over
`U(I_m)` at the level `UnitaryGroups.stdLevel` of the theta kernel with characters `c` and `1`, trivial
modulus, constant finite datum and polynomial `1`, taken at archimedean component `1` on both
groups. The coefficient `𝖺(h)` is the value for `c = 1`. -/
def carrierCoeff (c : AutChar E) (h : Gf E n') : ℂ :=
  stdClassSum (stdLevel E (Fin m))
    (modKernelStdSpace (n' := n') (stdSpace E (Fin m)) c 1 (unitModulus E) 1 1 ⟨1, ·⟩ h)

end New.Rows

/-!
## Moduli, index sets, polynomial and functions of the third exchange

The objects of the third exchange for admissible data `D` (`New.Data`), a tame character `ϑ`
(`New.Data.TameChar`) and an index `j`. The spaces `V″` and `V°` are the standard definite spaces
(all signs `+1`) on the index sets `Exchange.FirstFactorIndex` and `New.Data.SecondFactorIndex`.
-/

namespace UnitaryGroups.Space

open Ideal Matrix Fintype NumberField

/-- The columns of each basis belong to the lattice of its class and its
entries at all complex embeddings obey the short-basis bound. Formerly
`New.Data.ShortRowBases.IsShort`. -/
def IsShortBasisFamily
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {K : Subgroup (Gf E n)} (N : ℕ) (B : StdClasses K → GL n E) : Prop :=
  ∀ c : StdClasses K,
    IsIntMatrix (Ô E)
      (((c.out⁻¹).val.val : Matrix n n (𝔸f E)) * (B c).val.map (algebraMap E (𝔸f E))) ∧
    ∀ (φ : E →+* ℂ) (i j : n), ‖φ (B c i j)‖ ≤ shortBasisConst E n N

/-- Construct a short basis for every class in a finite family using the
short-basis theorem for each class. Formerly `New.Data.exists_shortRowBases`. -/
lemma exists_shortBasisFamily
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    (K : Subgroup (Gf E n)) [Finite (StdClasses K)]
    {N : ℕ} [NeZero N] (h_diff : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) :
    ∃ B : StdClasses K → GL n E, IsShortBasisFamily N B := by
  classical
  let C := StdClasses K
  let _ : Fintype C := Fintype.ofFinite C
  have h_fin (t : Finset C) : ∃ B : (StdClasses K → GL n E), ∀ c ∈ t,
      IsIntMatrix (Ô E)
        (((c.out⁻¹).val.val : Matrix n n (𝔸f E)) *
          (B c).val.map (algebraMap E (𝔸f E))) ∧
      ∀ (φ : E →+* ℂ) (i j : n),
        ‖φ (B c i j)‖ ≤ Space.shortBasisConst E n N := by
    induction t using Finset.induction_on with
    | empty =>
      exact ⟨fun _ ↦ 1, by simp⟩
    | @insert c t hct ih =>
      obtain ⟨B, hB⟩ := ih
      obtain ⟨Y, hY⟩ := exists_short_basis_stdSpace h_diff c.out
      refine ⟨Function.update B c Y, fun q hq ↦ ?_⟩
      rcases Finset.mem_insert.1 hq with rfl | hq
      · simpa using hY
      · have h_ne : q ≠ c := fun he ↦ hct (he ▸ hq)
        simpa [Function.update_of_ne h_ne] using hB q hq
  obtain ⟨B, hB⟩ := h_fin Finset.univ
  exact ⟨B, fun c ↦ hB c (Finset.mem_univ c)⟩

/-- The basis for the class `c`, written as rows. Formerly `New.Data.shortRows`. -/
def classBasisRows
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {K : Subgroup (Gf E n)} (bases : StdClasses K → GL n E) (c : StdClasses K) :
    Matrix n n E :=
  (bases c).valᵀ

end UnitaryGroups.Space

namespace ClassField.AutChar

/-- The product of a power of a character and a tame character. Formerly
`New.Data.twistedChiMPow`. -/
def twistedPower {E : Type} [Field E] [CMType E] {level : ℕ}
    (χ : AutChar E) (j : ℕ) (ϑ : TameChar E level) : AutChar E :=
  χ ^ j * ϑ.toAutChar

/-- A power of a weight-zero character times a weight-zero tame twist still
has weight zero. Formerly `New.Data.twistedChiMPow_hasWeight`. -/
lemma twistedPower_hasWeight {E : Type} [Field E] [CMType E] {level : ℕ}
    {χ : AutChar E} {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (hχ : χ.HasWeight 0 ψ) (j : ℕ) (ϑ : TameChar E level) :
    (χ.twistedPower j ϑ).HasWeight 0 (ThetaLift.liftTamePart ψ ϑ j) := by
  simpa [twistedPower, ThetaLift.liftTamePart_eq] using (hχ.zpow (j : ℤ)).mul ϑ.hasWeight

end ClassField.AutChar

namespace Exchange

open Matrix MvPolynomial Sum NumberField Rows WeilData

/-- The product of the minors on the padded space, with one negative minor
per place and positive minors indexed by the column heights. The row maps
and the exponents specify the two families. Formerly `New.Data.paddedMinorProd`. -/
def paddedMinorProd
    {Φ n a b h : Type} [Fintype Φ] [Fintype h]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (negativeRows : b → n) (positiveRows : h → a → n)
    (negativeExponent : Φ → ℕ) (positiveExponent : Φ → h → ℕ) :
    MvPolynomial (Φ × n × (a ⊕ b)) ℂ :=
  ∏ τ : Φ,
    MatrixAlgebra.Rows.variableMinor τ negativeRows inr ^ negativeExponent τ *
      ∏ k : h, MatrixAlgebra.Rows.variableMinor τ (positiveRows k) inl ^ positiveExponent τ k

/-- The paired determinants for the selected rows of the basis matrix, using
the positive columns of the carrier space. Formerly
`New.Data.carrierClassMinorProduct`. -/
def carrierClassMinorProduct
    {E n : Type} [Field E] [CMType E] [Fintype n] {m r : ℕ}
    (rows : NumberField.InfinitePlace E → Fin r → Fin (2 * m) → n) (Y : Matrix n n E) :
    MvPolynomial (NumberField.InfinitePlace E × n × CarrierIndex m) ℂ :=
  pairedDetProd (fun τ r c ↦ X ⟨τ, r, inl c⟩) fun w k ↦
    (Y.map (Φ w)).submatrix (rows w k) id

/-- The product of the two polynomials after including their rows in separate
blocks. Formerly `New.Data.carrierTracePolynomial`. -/
def carrierTracePolynomial {Φ n n' a : Type}
    (padded : MvPolynomial (Φ × n × a) ℂ) (paired : MvPolynomial (Φ × n' × a) ℂ) :
    MvPolynomial (Φ × (n ⊕ n') × a) ℂ :=
  renameRowsCols inl id padded * renameRowsCols inr id paired

/-- The indices of the second factor: the original rows and the remaining
padding after the first factor. Formerly `New.Data.SecondFactorIndex`. -/
abbrev SecondFactorIndex (R : Type) (m t r : ℕ) : Type :=
  R ⊕ Fin (t - 9 * m - 1 - r)

/-- The second factor has rank at most the available rank when the original row rank is at
most both the rank used to calculate the padding and the available rank. -/
lemma card_secondFactorIndex_le {R : Type} [Fintype R] {m t r : ℕ}
    (h_rows : Fintype.card R ≤ r) (h_available : Fintype.card R ≤ t) :
    Fintype.card (SecondFactorIndex R m t r) ≤ t := by
  simp only [SecondFactorIndex, Fintype.card_sum, Fintype.card_fin]
  omega

/-- The classes of the second factor at principal level `π ^ 2`.
Formerly `New.Data.SecondFactorClasses`. -/
abbrev SecondFactorClasses
    {E : Type} [Field E] [CMType E] (R : Type) [Fintype R] [DecidableEq R]
    (m t r : ℕ) (π : 𝓞 E) : Type :=
  StdClasses (UnitaryGroups.principalLevel (SecondFactorIndex R m t r) (π ^ 2))

/-- A class at principal level `π ^ 2` and, at each infinite place, `extra`
lists of `2 * m` rows in the definite space `FlatIndex m`. Formerly
`New.Data.RowChoice`. -/
abbrev RowChoice {E : Type} [Field E] [CMType E] (m extra : ℕ) (π : 𝓞 E) : Type :=
  StdClasses (UnitaryGroups.principalLevel (FlatIndex m) (π ^ 2)) ×
    (InfinitePlace E → Fin extra → Fin (2 * m) → FlatIndex m)

/-- A rational basis for each class of the definite space `FlatIndex m`
at principal level `π ^ 2`. Formerly `New.Data.ShortRowBases`. -/
abbrev ShortRowBases {E : Type} [Field E] [CMType E] (m : ℕ) (π : 𝓞 E) : Type :=
  StdClasses (UnitaryGroups.principalLevel (FlatIndex m) (π ^ 2)) → GL (FlatIndex m) E

/-- A residue matrix together with a class and a selection of rows. Formerly
`New.Data.ChoiceIndex`. -/
abbrev ChoiceIndex {E : Type} [Field E] [CMType E] (R : Type)
    (m j extra : ℕ) (π : 𝓞 E) (modulus : Modulus E) : Type :=
  Matrix (CarrierIndex m) (FirstFactorIndex R m j) modulus.ResidueRing × RowChoice m extra π

/-- The first factor consists of the original rows, `3 * m` padding
indices and `6 * m + 1` definite indices. Formerly
`New.Data.card_firstFactorIndex`. -/
lemma card_firstFactorIndex {R : Type} [Fintype R] {m j : ℕ} (hj : j ≤ m) :
    Fintype.card (FirstFactorIndex R m j) = Fintype.card R + 9 * m + 1 := by
  simp only [FirstFactorIndex, PadIndex, FlatIndex, Fintype.card_sum, Fintype.card_fin]
  omega

/-- Multiplication by the splitting character shifts the weight of the
carrier by its prescribed exponent and leaves the tame part trivial.
Formerly `New.Data.carrierChar_hasWeight`. -/
lemma carrierChar_hasWeight
    {E : Type} [Field E] [CMType E] [WeilData E] {base : AutChar E}
    {w₀ w : NumberField.InfinitePlace E → ℕ} (m t k gap j : ℕ)
    (h_base : base.HasWeight (fun τ ↦ -(w₀ τ : ℤ)) 1)
    (h_weight : ∀ τ, w τ = w₀ τ + j * gap) :
    (carrierChar base m t k gap j).HasWeight
      (fun τ ↦ ↑(m + firstFactorCharExp t k j) - w τ) 1 := by
  let e : ℤ := ↑(m + firstFactorCharExp t k j) - j * gap
  have h_mul : (carrierChar base m t k gap j).HasWeight
      ((fun τ : NumberField.InfinitePlace E ↦ -(w₀ τ : ℤ)) + fun _ ↦ e) (1 * 1) :=
    h_base.mul (hasWeight_upsilonU1_zpow e)
  simpa only [h_weight, Nat.cast_add, Nat.cast_mul, e, Pi.add_def, one_mul,
    ← sub_sub, neg_add_eq_sub, sub_right_comm] using h_mul

/-- One determinant for each column of every height below `rank`, followed
by the determinants at the extra columns of height `rank`. Formerly
`New.Data.DetIndex`. -/
abbrev DetIndex {rank : ℕ} (columnCount : Fin rank → ℕ) (extra : ℕ) : Type :=
  (Σ h : Fin rank, Fin (columnCount h)) ⊕ Fin extra

/-- A twist of a weight-zero power is tame at a modulus whose support is the
disjoint union of the two residue-character supports. Formerly
`New.Data.isTameFor_twistedChiMPow`. -/
lemma isTameFor_twistedPower {E : Type} [Field E] [CMType E] {level : ℕ}
    {χ : AutChar E} {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}
    {allowed : Set (FinPlace E)} (j : ℕ) (ϑ : Twist E level) (modulus : Modulus E)
    (hχ : χ.HasWeight 0 ψ)
    (h_places : modulus.places = allowed ∪ (ϑ.Q : Set (FinPlace E)))
    (h_nonempty : Nonempty ↑modulus.places)
    (h_support : ∀ w, (ψ ^ (j : ℤ)) w ≠ 1 ↔ w ∈ allowed)
    (h_disjoint : Disjoint allowed (ϑ.Q : Set (FinPlace E))) :
    IsTameFor modulus (χ.twistedPower j ϑ.toTameChar) 0
      (modulus.charOfTamePart (ThetaLift.liftTamePart ψ ϑ.toTameChar j)) := by
  refine ⟨h_nonempty, _, AutChar.twistedPower_hasWeight hχ j ϑ.toTameChar, fun w ↦ ?_, rfl⟩
  have h_twist : ϑ.tamePart w ≠ 1 ↔ w ∈ ϑ.Q :=
    ⟨fun hn ↦ not_not.mp fun hw ↦ hn (ϑ.tamePart_eq_one w hw), ϑ.tamePart_ne_one w⟩
  have h_fixed (hn : (ψ ^ (j : ℤ)) w ≠ 1) : ϑ.tamePart w = 1 :=
    ϑ.tamePart_eq_one w (fun hw ↦ Set.disjoint_left.1 h_disjoint ((h_support w).1 hn) hw)
  rw [ThetaLift.liftTamePart_eq, Pi.mul_apply, h_places, Set.mem_union,
    ← h_support w, Finset.mem_coe, ← h_twist]
  by_cases hw : (ψ ^ (j : ℤ)) w = 1
  · simp [hw]
  · simp [h_fixed hw]

/-- The lift character is weighted by the stage and gap. Multiplying by the
splitting character adds the first-factor exponent and has trivial tame part. -/
lemma firstFactorChar_liftChar_hasWeight
    {E : Type} [Field E] [CMType E] [WeilData E] {levelModulus : ℕ}
    {χ₀ χ : AutChar E} {κ₀ : NumberField.InfinitePlace E → ℕ}
    {ω : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (h₀ : χ₀.HasWeight (fun v ↦ -(κ₀ v : ℤ)) 1) (hχ : χ.HasWeight 0 ω)
    (gap t k j : ℕ) (ϑ : TameChar E levelModulus) :
    (firstFactorChar (ThetaLift.liftChar χ₀ χ gap ϑ j) t k j).HasWeight
      (fun v ↦ (firstFactorCharExp t k j : ℤ) + -((κ₀ v + j * gap : ℕ) : ℤ))
      (ThetaLift.liftTamePart ω ϑ j) :=
  (ThetaLift.liftChar_hasWeight h₀ hχ gap ϑ j).mul_upsilonU1_pow _

end Exchange

namespace New.Data

open Ideal Matrix Rows WeilData Fintype Sum LevelPlaces NumberField

variable {P : Parameters} (D : Data P)

instance : NeZero D.m := .of_gt D.ten_thousand_le_m

/-! ### Index sets and the numbering of the basis -/

/-! ### Choices of classes and rows -/

variable {D} (ϑ : (ClassField.TameChar D.E (D.M * D.N))) (j : D.LiftIndex)

/-! ### Characters, padding, the polynomial and the functions `𝖥_i` -/

/-- The j-th descent pair `New.Data.descentPair` at the trivial character: the data of the lift from
W_j to I_{r+t}, with a `numbering` of the basis vectors of W_j and the numbers `colsPlus τ h`,
`colsMinus τ h` of columns of height h of two partitions μ⁺, μ⁻ at each infinite place τ. -/
abbrev untwistedDescentPair : DescentPair D.E D.RowIndex (D.RowIndex ⊕ Fin D.t) :=
  D.descentPair ClassField.TameChar.one j

/-- The splitting character contributes `firstFactorCharExp` to the weight and has trivial tame
part, so the tame part of the first-factor character is that of the lift. -/
instance firstFactorChar_hasWeight :
    (firstFactorChar (D.liftChar ϑ j) D.t D.k j).HasWeight (fun τ : D.Φ ↦ firstFactorCharExp D.t D.k j + -D.liftWeight j τ)
      (D.liftTamePart ϑ j) := by
  simpa only [← D.liftWeight_add 0, Nat.zero_add] using
    Exchange.firstFactorChar_liftChar_hasWeight D.chiZero_hasWeight D.chiM_hasWeight D.gap D.t D.k j ϑ

/-- The function `𝖥_i(g)` on `U(W_j)`, for a choice `i`: a matrix `Λ = i.1` modulo `ϖ²`, and a class
and rows `i.2`. It is the integral, for the measure `UnitaryGroups.Space.quotMeasure` on the unitary group
of the space `S` of signature `(2m, m)` modulo its rational points, of the carrier
`New.Rows.carrierForm` times the theta kernel of `S` and `W′ = W_j ⊕ padding ⊕ W♭`, taken at
`(g, 1, h♭)` with `h♭` the representative of the class. The characters are `υ^m` and
`carrierChar D.chiZero D.m D.t D.k D.gap j = ν♭ υ^m`, so the kernel is that with standard characters divided by `ν♭` on `U(S)`.
The finite datum is the additive character `traceChar Λ` of the matrices modulo `ϖ²`. The
polynomial is `P = New.Data.paddedMinorProd` on the padded `W_j` times the product of determinants
`P♭ = SchurModule.pairedDetProd` on `W♭`, which pairs the chosen rows of `UnitaryGroups.Space.classBasisRows` with the
variables in the positive columns.
Formerly `choiceFn`. -/
def traceDatumCarrierPeriod (bases : (Exchange.ShortRowBases D.m D.piM)) (i : (Exchange.ChoiceIndex D.RowIndex D.m j D.reducedHalfGap D.piM (D.untwistedModulus 2))) (g : UnitaryGroups.G D.E (D.signsW j)) : ℂ :=
  ∫ x : UnitaryGroups.G D.E (1 ⊕ᵥ -1), carrierForm D.E D.m x *
    modKernel (signedSpace D.E (1 ⊕ᵥ -1))
      -- the second space, with index set `(FirstFactorIndex D.RowIndex D.m j)`
      (((D.spaceW j).sum
          ((stdSpace D.E (Fin j)).neg.sum (stdSpace D.E (Fin (2 * D.m + (D.m - j)))))).sum
        (stdSpace D.E (FlatIndex D.m)))
      (upsilonU1 ^ D.m) (carrierChar D.chiZero D.m D.t D.k D.gap j) (D.untwistedModulus 2) (traceChar i.1)
      (carrierTracePolynomial
        (paddedMinorProd ((paddedNegativeRow D.m j D.k (indexOfNumber D.basisNumber (D.k_pos.trans_le D.k_le_r)))) (fun h : Fin (D.posRank j) ↦ (paddedPositiveRow D.m j (D.posRank j) (indexOfNumber D.basisNumber (D.k_pos.trans_le D.k_le_r))) h)
          (fun τ ↦ card (Exchange.DetIndex (fun h : Fin (D.posRank j) ↦ (untwistedDescentPair j).colsPlus τ h) D.reducedHalfGap) + card (FirstFactorIndex D.RowIndex D.m j) + D.m)
          (fun τ h ↦ (untwistedDescentPair j).colsPlus τ h))
        (carrierClassMinorProduct (m := D.m) i.2.2 (UnitaryGroups.Space.classBasisRows bases i.2.1)))
      x (G.sum (G.sum (g, 1), i.2.1.out)) ∂(signedSpace D.E (1 ⊕ᵥ -1)).quotMeasure

end New.Data

/-! ## Determinant count and character exponent at each infinite place -/

open Finset in
/-- The determinant count for the consecutive differences of a decreasing
parameter telescopes above the cutoff. -/
lemma Exchange.card_detIndex_eq_shiftedParameter_sub
    (rank extra : ℕ) (entries : ℕ → ℤ) (cut : ℤ)
    (h_entries : StrictAnti entries) (h_cut : ∀ i < rank, cut ≤ entries i) :
    (Fintype.card (DetIndex (fun i : Fin rank ↦
      (entries (i - 1) - (entries i ⊔ cut) - 1).toNat) extra) : ℤ) =
      (entries 0 + 1) - (entries (rank - 1) + (max rank 1 : ℕ)) + extra := by
  let shifted (h : ℕ) : ℤ := entries (h - 1) + (max h 1 : ℕ)
  let columns (h : ℕ) := (entries (h - 1) - (entries h ⊔ cut) - 1).toNat
  change (Fintype.card (DetIndex (fun i : Fin rank ↦ columns i) extra) : ℤ) =
    shifted 0 - shifted rank + extra
  have h_diff (i : ℕ) (hi : i ∈ range rank) :
      (columns i : ℤ) = shifted i - shifted (i + 1) := by
    simp only [columns, shifted, max_eq_left (h_cut i (mem_range.1 hi)), Nat.add_sub_cancel]
    by_cases h_zero : i = 0
    · simp [h_zero]
    · have h_prev : i - 1 < i := by omega
      have := h_entries h_prev
      omega
  have h_card : Fintype.card (DetIndex (fun i : Fin rank ↦ columns i) extra) =
      ∑ i ∈ range rank, columns i + extra := by
    simp [Finset.sum_range]
  simp only [h_card, Nat.cast_add, Nat.cast_sum]
  rw [sum_congr rfl h_diff, sum_range_sub']

/-- The telescoped target parameter gives the number of determinants and the
complementary exponent in the first-factor character. -/
lemma Exchange.card_detIndex_add_firstFactorCharExp_eq_liftWeightAt
    {k t gap j weight : ℕ} (hk : 0 < k) (hj : 0 < j) (h_even : Even k)
    (h_gap : k + t + 1 ≤ gap) :
    let p := positiveRankAt k j
    let cols (h : ℕ) := (targetParameterAt k weight gap (h - 1) -
      (targetParameterAt k weight gap h ⊔ ((t : ℤ) / 2 - liftWeightAt weight gap j)) - 1).toNat
    Fintype.card (DetIndex (fun h : Fin p ↦ cols h) (gap - (t + 1) / 2)) +
      firstFactorCharExp t k j = liftWeightAt weight gap j := by
  intro p cols
  obtain ⟨u, hu⟩ := h_even
  let shifted (l : ℕ) : ℤ := targetParameterAt k weight gap (l - 1) + (max l 1 : ℕ)
  have h_first : shifted 0 = (k : ℤ) / 2 := by
    have hk' : 1 < k := by omega
    simp [shifted, targetParameterAt_eq, hk']
  have hp : p = k + j - 1 := rfl
  have h_last : shifted p = (k : ℤ) + j - 1 + gap - liftWeightAt weight gap j := by
    have h_pos : 1 ≤ p := by omega
    have h_tail : ¬(p - 1 + 1 < k) := by omega
    have h_index : p - 1 + 2 - k = j := by omega
    simp only [shifted, max_eq_left h_pos, targetParameterAt_eq, ite_eq_right h_tail, h_index]
    omega
  have h_two_gap : 2 * gap ≤ liftWeightAt weight gap j := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    exact two_mul_halfGap_le_liftWeightAt_succ weight gap i
  have h_card :
      (Fintype.card (DetIndex (fun h : Fin p ↦ cols h) (gap - (t + 1) / 2)) : ℤ) =
        shifted 0 - shifted p + (gap - (t + 1) / 2 : ℕ) := by
    refine Exchange.card_detIndex_eq_shiftedParameter_sub p (gap - (t + 1) / 2)
      (targetParameterAt k weight gap) ((t : ℤ) / 2 - liftWeightAt weight gap j)
      (strictAnti_targetParameterAt k weight gap (by omega)) ?_
    intro h hh
    have h_above := halfGap_le_targetParameterAt_add_liftWeightAt (k := k) (by omega) h_two_gap hh
    omega
  have h_half : (t + k - 1) / 2 = (t + 1) / 2 + k / 2 - 1 := by omega
  zify
  rw [h_card, h_first, h_last]
  simp only [firstFactorCharExp_eq, Nat.cast_add, h_half]
  omega

/-- Bound the number of determinants by the lift weight at an upper weight and stage. -/
lemma Exchange.card_detIndex_le_of_weight_le {k t halfGap j m weight upper : ℕ}
    (hk : 0 < k) (hj : 0 < j) (h_even : Even k) (h_gap : k + t + 1 ≤ halfGap)
    (hjm : j ≤ m) (h_weight : weight ≤ upper) :
    let p := positiveRankAt k j
    let cols (h : ℕ) := (targetParameterAt k weight halfGap (h - 1) -
      (targetParameterAt k weight halfGap h ⊔ ((t : ℤ) / 2 - liftWeightAt weight halfGap j)) - 1).toNat
    Fintype.card (DetIndex (fun h : Fin p ↦ cols h) (halfGap - (t + 1) / 2)) ≤
      liftWeightAt upper halfGap m := by
  intro p cols
  have h_count :
      Fintype.card (DetIndex (fun h : Fin p ↦ cols h) (halfGap - (t + 1) / 2)) +
        firstFactorCharExp t k j = liftWeightAt weight halfGap j :=
    Exchange.card_detIndex_add_firstFactorCharExp_eq_liftWeightAt hk hj h_even h_gap
  calc
    _ ≤ liftWeightAt weight halfGap j := h_count ▸ Nat.le_add_right _ _
    _ ≤ liftWeightAt upper halfGap m :=
      Nat.add_le_add h_weight (Nat.mul_le_mul_right halfGap (by omega))

/-- A rank bound for the first factor leaves room for its rank and the chain length
in the lift weight after counting the determinant factors. -/
lemma Exchange.card_detIndex_add_firstFactorIndex_add_le_liftWeightAt
    (R : Type) [Fintype R] {k t gap j m weight : ℕ}
    (hk : 0 < k) (hj : 0 < j) (hjm : j ≤ m) (h_even : Even k)
    (h_gap : k + t + 1 ≤ gap)
    (h_rank : 2 * (Fintype.card R + 10 * m + 1 - j) + 1 ≤ t + k) :
    let p := positiveRankAt k j
    let cols (h : ℕ) := (targetParameterAt k weight gap (h - 1) -
      (targetParameterAt k weight gap h ⊔ ((t : ℤ) / 2 - liftWeightAt weight gap j)) - 1).toNat
    Fintype.card (DetIndex (fun h : Fin p ↦ cols h) (gap - (t + 1) / 2)) +
      Fintype.card (FirstFactorIndex R m j) + m ≤ liftWeightAt weight gap j := by
  intro p cols
  have h_index : Fintype.card (FirstFactorIndex R m j) + m ≤ firstFactorCharExp t k j := by
    rw [card_firstFactorIndex hjm, firstFactorCharExp_eq]
    omega
  have h_weight :
      Fintype.card (DetIndex (fun h : Fin p ↦ cols h) (gap - (t + 1) / 2)) +
        firstFactorCharExp t k j = liftWeightAt weight gap j :=
    card_detIndex_add_firstFactorCharExp_eq_liftWeightAt hk hj h_even h_gap
  omega

/-- Let `D` be admissible data, `1 ≤ j ≤ m` and `τ` an infinite place. The `j`-th lift goes from the
unitary group of `W_j`, of rank `r`, to the definite unitary group of rank `r + t`; its character
has weight `-κ_j` at `τ`, with `κ_j = D.liftWeight j τ`. The set `DetIndex j τ` has one element for
each column of the partition `μ⁺` that belongs to the plus signs of `W_j` at `τ`, so its cardinality
is the largest part `μ₁⁺`. Then `μ₁⁺ + firstFactorCharExp D.t D.k j = κ_j`, where
`firstFactorCharExp D.t D.k j = j + ⌊(t + k - 1) / 2⌋` with `t = D.t = 5 r` and `k = D.k = r + 1 - m`. -/
lemma New.Data.card_detIndex_add_firstFactorCharExp {P : Parameters} {D : Data P} (j : D.LiftIndex)
    (τ : D.Φ) : Fintype.card (Exchange.DetIndex (fun h : Fin (D.posRank j) ↦ (untwistedDescentPair j).colsPlus τ h) D.reducedHalfGap) + firstFactorCharExp D.t D.k j = D.liftWeight j τ := by
  exact Exchange.card_detIndex_add_firstFactorCharExp_eq_liftWeightAt
    (weight := D.weight τ) D.k_pos j.property.1 D.k_even D.k_add_t_add_one_le_halfGap

/-- The first-factor splitting exponent minus the lift weight is the negative determinant count. -/
lemma Exchange.firstFactorCharExp_sub_liftWeightAt_eq_neg_card_detIndex
    {k t halfGap j weight : ℕ} (hk : 0 < k) (hj : 0 < j) (h_even : Even k)
    (h_gap : k + t + 1 ≤ halfGap) :
    let p := positiveRankAt k j
    let cols (h : ℕ) := (targetParameterAt k weight halfGap (h - 1) -
      (targetParameterAt k weight halfGap h ⊔ ((t : ℤ) / 2 - liftWeightAt weight halfGap j)) - 1).toNat
    (firstFactorCharExp t k j : ℤ) - liftWeightAt weight halfGap j =
      -(Fintype.card (DetIndex (fun h : Fin p ↦ cols h) (halfGap - (t + 1) / 2)) : ℤ) := by
  intro p cols
  have h_count :
      Fintype.card (DetIndex (fun h : Fin p ↦ cols h) (halfGap - (t + 1) / 2)) +
        firstFactorCharExp t k j = liftWeightAt weight halfGap j :=
    Exchange.card_detIndex_add_firstFactorCharExp_eq_liftWeightAt hk hj h_even h_gap
  omega

/-- At each infinite place, the first-factor character has weight minus the number of
determinant factors contributed by the positive columns. -/
lemma New.Data.firstFactorChar_weight_eq_neg_card_detIndex {P : Parameters} {D : Data P}
    (j : D.LiftIndex) (τ : D.Φ) :
    (firstFactorCharExp D.t D.k j : ℤ) - D.liftWeight j τ = -(Fintype.card (Exchange.DetIndex (fun h : Fin (D.posRank j) ↦ (untwistedDescentPair j).colsPlus τ h) D.reducedHalfGap) : ℤ) := by
  exact Exchange.firstFactorCharExp_sub_liftWeightAt_eq_neg_card_detIndex
    (weight := D.weight τ) D.k_pos j.property.1 D.k_even D.k_add_t_add_one_le_halfGap

/-- The chosen cut gives a lower bound on the number of negative columns at the cut height. -/
lemma Exchange.lowerBound_negativeColumns_at_targetCut
    {k r t m j weight halfGap bound : ℕ}
    (hk : 0 < k) (hj : 0 < j) (hjm : j ≤ m) (hr : r + 1 = k + m)
    (ht : 0 < t) (h_gap : bound + t ≤ halfGap) :
    bound ≤
      (targetParameterAt k weight halfGap (r - (m - j) - 1) ⊓
          (-(liftWeightAt weight halfGap j : ℤ) - (t : ℤ) / 2) -
        targetParameterAt k weight halfGap (r - (m - j)) - 1).toNat := by
  let i := r - (m - j)
  change bound ≤ (targetParameterAt k weight halfGap (i - 1) ⊓
    (-(liftWeightAt weight halfGap j : ℤ) - (t : ℤ) / 2) -
      targetParameterAt k weight halfGap i - 1).toNat
  have hi : i + 1 - k = j := by dsimp [i]; omega
  have h_prev : i - 1 + 1 - k = j - 1 := by dsimp [i]; omega
  have h_cut : ¬ i + 1 < k := by dsimp [i]; omega
  have h_prev_cut : ¬ i - 1 + 1 < k := by dsimp [i]; omega
  simp only [targetParameterAt, ite_eq_right h_cut, ite_eq_right h_prev_cut, hi, h_prev, liftWeightAt, shiftedWeightAt]
  have h_prev_mul : (2 * (j - 1) + 1 + 1) * halfGap = (2 * j) * halfGap := by
    congr 1
    omega
  have h_mul : (2 * j + 1 + 1) * halfGap = (2 * j) * halfGap + 2 * halfGap := by ring
  have h_lift_mul : (2 * j + 1) * halfGap = (2 * j) * halfGap + halfGap := by ring
  rw [h_prev_mul, h_mul, h_lift_mul]
  push_cast
  have h_gap_int : (bound : ℤ) + t ≤ halfGap := by exact_mod_cast h_gap
  omega

open Fintype Finset in
/-- Each negative staircase sum includes the column count at the negative rank. -/
lemma ThetaLift.DescentPair.FitsParams.colsMinus_negCount_le_sum
    {E r n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {O : DescentPair E r n} {l : NumberField.InfinitePlace E → r → ℤ}
    (h_fit : O.FitsParams l) (τ : NumberField.InfinitePlace E)
    {c : r} (hc : O.signs c = -1) {upper : ℕ} (h_upper : negCount O.signs < upper) :
    O.colsMinus τ (negCount O.signs) ≤
      ∑ i ∈ Finset.Ioo (O.numbering c) upper, O.colsMinus τ i := by
  classical
  have h_number : O.numbering c < negCount O.signs := by
    rw [h_fit.numbering_eq τ c, negCount, Fintype.card_subtype]
    let S := (Finset.univ : Finset r).filter (fun a ↦ O.signs a = -1)
    let T := (Finset.univ : Finset r).filter
      (fun a ↦ O.signs a = O.signs c ∧ O.signs c * l τ c < O.signs c * l τ a)
    change T.card < S.card
    have hc_mem : c ∈ S := by simp [S, hc]
    have h_subset : T ⊆ S.erase c := by
      intro a ha
      simp only [T, mem_filter, mem_univ, true_and] at ha
      refine mem_erase.2 ⟨?_, by simp [S, ha.1.trans hc]⟩
      rintro rfl
      exact (lt_irrefl _ ha.2)
    have h_card := Finset.card_le_card h_subset
    rw [Finset.card_erase_of_mem hc_mem] at h_card
    have h_pos : 0 < S.card := Finset.card_pos.2 ⟨c, hc_mem⟩
    omega
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Ioo.2 ⟨h_number, h_upper⟩)

open Finset in
/-- A bound on the number of negative columns at the cut also bounds each
negative row's staircase sum. -/
lemma ThetaLift.DescentPair.FitsParams.lowerBound_sum_colsMinus_of_targetCut
    {E I n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype I] [DecidableEq I] [Fintype n] [DecidableEq n]
    {O : DescentPair E I n} {l : NumberField.InfinitePlace E → I → ℤ}
    (h_fit : O.FitsParams l) (τ : NumberField.InfinitePlace E)
    {k r t m j weight halfGap bound upper : ℕ}
    (hk : 0 < k) (hj : 0 < j) (hjm : j ≤ m) (hr : r + 1 = k + m)
    (ht : 0 < t) (h_gap : bound + t ≤ halfGap)
    (number : I ≃ Fin r) (h_signs : O.signs = signsWAt number k j)
    (h_cols : O.colsMinus τ (m - j) =
      (targetParameterAt k weight halfGap (r - (m - j) - 1) ⊓
          (-(liftWeightAt weight halfGap j : ℤ) - (t : ℤ) / 2) -
        targetParameterAt k weight halfGap (r - (m - j)) - 1).toNat)
    (h_upper : m - j < upper) {i : I} (hi : O.signs i = -1) :
    bound ≤ ∑ a ∈ Finset.Ioo (O.numbering i) upper, O.colsMinus τ a := by
  have h_count : negCount O.signs = m - j := by
    rw [h_signs]
    exact DiscreteSeries.negCount_signsWAt_of_rank_add_one number hr hj hjm
  have h_cut := Exchange.lowerBound_negativeColumns_at_targetCut (weight := weight) hk hj hjm hr ht h_gap
  have h_sum := h_fit.colsMinus_negCount_le_sum τ hi (upper := upper) (by rwa [h_count])
  rw [h_count, h_cols] at h_sum
  exact h_cut.trans h_sum

/-- Every doubled target parameter entry is bounded by twice the last lift weight. -/
lemma DiscreteSeries.abs_paramWAt_le_two_mul_liftWeightAt
    {I : Type*} {r k m weight halfGap : ℕ} (number : I ≃ Fin r)
    (h_rank : r + 1 = k + m) (h_k : k ≤ halfGap) (x : I) :
    |paramWAt number (targetParameterAt k weight halfGap) x| ≤
      (2 * liftWeightAt weight halfGap m : ℕ) := by
  have h_number := (number x).isLt
  have h_top := halfGap_le_liftWeightAt weight halfGap m
  rw [paramWAt, targetParameterAt_eq, abs_le]
  split_ifs with h_initial
  · omega
  · have h_stage : (number x : ℕ) + 2 - k ≤ m := by omega
    have h_weight : liftWeightAt weight halfGap ((number x : ℕ) + 2 - k) ≤
        liftWeightAt weight halfGap m := by
      simp only [liftWeightAt, shiftedWeightAt]
      gcongr
    have h_tail := halfGap_le_liftWeightAt weight halfGap ((number x : ℕ) + 2 - k)
    omega

/-- The lowest K-type vector is bounded by the parameter entries and the
two root counts. The bound also applies when the parameter has no specified gap. -/
lemma DiscreteSeries.abs_lowestKType_le_of_abs_param_le
    {I : Type} [Fintype I] {sign : I → ℤˣ} {l : HCParam sign} {L : ℕ}
    (hL : ∀ a : I, |l a| ≤ (L : ℤ)) (x : I) :
    |l.lowestKType x| ≤ (L + 2 * Fintype.card I : ℕ) := by
  have hp := abs_le.1 (hL x)
  have h_all := abs_le.1 (abs_twoRho_le ⊤ x l)
  have h_compact := abs_le.1 (abs_twoRho_le (fun a b : I ↦ sign a = sign b) x l)
  rw [HCParam.lowestKType, paramAddRho, abs_le]
  push_cast
  omega

/-- Bound the lowest K-type for the negated target parameter from its last lift weight. -/
lemma DiscreteSeries.abs_lowestKType_neg_paramWAt_le
    {I : Type} [Fintype I] {r k m weight halfGap : ℕ} {sign : I → ℤˣ}
    (number : I ≃ Fin r) (h_rank : r + 1 = k + m) (h_k : k ≤ halfGap) (x : I) :
    |(toHCParam sign (-(paramWAt number (targetParameterAt k weight halfGap)))).lowestKType x| ≤
      (2 * liftWeightAt weight halfGap m + 2 * r : ℕ) := by
  have h_card : Fintype.card I = r := by
    simpa only [Fintype.card_fin] using Fintype.card_congr number
  simpa only [h_card] using abs_lowestKType_le_of_abs_param_le
    (l := toHCParam sign (-(paramWAt number (targetParameterAt k weight halfGap))))
    (L := 2 * liftWeightAt weight halfGap m)
    (fun a ↦ by simpa only [Pi.neg_apply, abs_neg] using
      abs_paramWAt_le_two_mul_liftWeightAt number h_rank h_k a) x

open Finset in
/-- The numbering is strictly reversed relative to signed parameters within one sign. -/
lemma ThetaLift.DescentPair.FitsParams.numbering_lt_iff_signed_param_gt
    {E r n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {O : DescentPair E r n} {l : NumberField.InfinitePlace E → r → ℤ}
    (h_fit : O.FitsParams l) (τ : NumberField.InfinitePlace E)
    {a b : r} (h_sign : O.signs a = O.signs b) :
    O.numbering a < O.numbering b ↔
      (O.signs b : ℤ) * l τ b < (O.signs a : ℤ) * l τ a := by
  classical
  rw [h_fit.numbering_eq τ a, h_fit.numbering_eq τ b, h_sign]
  let val (c : r) := (O.signs b : ℤ) * l τ c
  let above (c : r) := (Finset.univ : Finset r).filter
    (fun i ↦ O.signs i = O.signs b ∧ val c < val i)
  change (above a).card < (above b).card ↔ val b < val a
  constructor
  · intro h
    by_contra! hab
    have h_subset : above b ⊆ above a := by
      intro i hi
      simp only [above, mem_filter, mem_univ, true_and] at hi ⊢
      exact ⟨hi.1, hab.trans_lt hi.2⟩
    exact (not_lt_of_ge (Finset.card_le_card h_subset)) h
  · intro hba
    have ha_mem : a ∈ above b := by simp [above, h_sign, hba]
    have h_subset : above a ⊆ (above b).erase a := by
      intro i hi
      simp only [above, mem_filter, mem_univ, true_and] at hi
      refine mem_erase.2 ⟨?_, by simp [above, hi.1, hba.trans hi.2]⟩
      rintro rfl
      exact lt_irrefl _ hi.2
    have h_card := Finset.card_le_card h_subset
    rw [Finset.card_erase_of_mem ha_mem] at h_card
    have h_pos : 0 < (above b).card := Finset.card_pos.2 ⟨a, ha_mem⟩
    omega

/-- The fitted parameter separates rows of the same sign, so its numbering gives
a positive-first order without any extra ordering data. -/
lemma ThetaLift.DescentPair.FitsParams.isPosFirstOrder_positiveFirstOrder
    {E r n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {O : DescentPair E r n} {l : NumberField.InfinitePlace E → r → ℤ}
    (h_fit : O.FitsParams l) (τ : NumberField.InfinitePlace E) :
    IsPosFirstOrder O.signs (positiveFirstOrder O.signs O.numbering) := by
  refine DiscreteSeries.isPosFirstOrder_positiveFirstOrder _ _ fun a b h_sign h_number ↦ ?_
  have h_signed : (O.signs a : ℤ) * l τ a = (O.signs b : ℤ) * l τ b := by
    apply le_antisymm
    · apply le_of_not_gt
      rw [← h_fit.numbering_lt_iff_signed_param_gt τ h_sign, h_number]
      exact lt_irrefl _
    · apply le_of_not_gt
      rw [← h_fit.numbering_lt_iff_signed_param_gt τ h_sign.symm, h_number]
      exact lt_irrefl _
  rw [h_sign] at h_signed
  exact (h_fit.paramsCorrespond τ).hasGap_left.injective
    (mul_left_cancel₀ (Units.ne_zero (O.signs b)) h_signed)

/-- Within a sign, the positive-first order increases the parameters. -/
lemma ThetaLift.DescentPair.FitsParams.param_lt_of_positiveFirstOrder_lt
    {E r n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {O : DescentPair E r n} {l : NumberField.InfinitePlace E → r → ℤ}
    (h_fit : O.FitsParams l) (τ : NumberField.InfinitePlace E)
    {a b : r} (h_sign : O.signs a = O.signs b)
    (h_order : positiveFirstOrder O.signs O.numbering a < positiveFirstOrder O.signs O.numbering b) :
    l τ a < l τ b := by
  obtain h_pos | h_neg := Int.units_eq_one_or (O.signs b)
  · have h_num : O.numbering b < O.numbering a := by
      simpa [positiveFirstOrder, h_pos, h_sign.trans h_pos] using h_order
    simpa [h_pos, h_sign.trans h_pos] using
      (h_fit.numbering_lt_iff_signed_param_gt τ h_sign.symm).1 h_num
  · have h_num : O.numbering a < O.numbering b := by
      simpa [positiveFirstOrder, h_neg, h_sign.trans h_neg] using h_order
    simpa [h_neg, h_sign.trans h_neg] using
      (h_fit.numbering_lt_iff_signed_param_gt τ h_sign).1 h_num

/-- Adding weights adds the lower bounds for their gaps between the two signs. -/
lemma DiscreteSeries.HasHolGap.add
    {r : Type} {s : r → ℤˣ} {u v : r → ℤ} {p q : ℕ}
    (hu : HasHolGap s u p) (hv : HasHolGap s v q) :
    HasHolGap s (u + v) (p + q) := by
  intro a b ha hb
  have h₁ := hu a b ha hb
  have h₂ := hv a b ha hb
  simp only [Pi.add_apply, Nat.cast_add]
  omega

namespace New.Data

/-!
## Order, kernel weight and gaps for the separation argument on W_j

Weights and numerical facts for the separation argument on the space `W_j`, whose signs are
`New.Data.signsW` and whose doubled parameter is `New.Data.paramW`; here `1 ≤ j ≤ m`.
-/

section SeparationWeights

open Fintype Int

variable {P : Parameters} (D : Data P)

/-- The staircase weight at a column `c` of sign `s c = 1`. The staircase has `k η i` minors of
size `i` and sign `η`, the number `o c` is the place of `c` among the columns of its sign, and `γ`
is the shift. The weight is `γ` minus the number of minors of sign `+1` and size `i < card n` that
contain `c`, those with `o c < i`. -/
lemma _root_.New.staircaseWeight_of_eq_one {n r : Type} [Fintype n] {s : r → ℤˣ} {o : r → ℕ}
    {k : ℤˣ → ℕ → ℕ} {γ : ℤ} {c : r} (hc : s c = 1) :
    staircaseWeight n s o k γ c = γ - ∑ i ∈ .Ioo (o c) (card n), (k 1 i : ℤ) := by
  simp [hc, staircaseWeight, vacuumWeight]

/-- The staircase weight at a column `c` of sign `s c = -1`. The staircase has `k η i` minors of
size `i` and sign `η`, the number `o c` is the place of `c` among the columns of its sign, and `γ`
is the shift. The weight is `γ + card n` plus the number of minors of sign `-1` and size
`i < card n` that contain `c`, those with `o c < i`. -/
lemma _root_.New.staircaseWeight_of_eq_neg_one {n r : Type} [Fintype n] {s : r → ℤˣ} {o : r → ℕ}
    {k : ℤˣ → ℕ → ℕ} {γ : ℤ} {c : r} (hc : s c = -1) :
    staircaseWeight n s o k γ c = γ + card n + ∑ i ∈ .Ioo (o c) (card n), (k (-1) i : ℤ) := by
  simp [hc, staircaseWeight, vacuumWeight]

/-- A staircase weight is weakly decreasing within each sign in positive-first order. -/
lemma _root_.ThetaLift.isKDominant_staircaseWeight
    {n r : Type} [Fintype n] (s : r → ℤˣ) (o : r → ℕ) (k : ℤˣ → ℕ → ℕ) (γ : ℤ) :
    IsKDominant s (positiveFirstOrder s o) (staircaseWeight n s o k γ) := by
  intro a b h_sign h_order
  obtain h_pos | h_neg := units_eq_one_or (s b)
  · have h_numbers : o b < o a := by
      simpa [positiveFirstOrder, h_pos, h_sign.trans h_pos] using h_order
    rw [staircaseWeight_of_eq_one h_pos, staircaseWeight_of_eq_one (h_sign.trans h_pos)]
    gcongr
  · have h_numbers : o a < o b := by
      simpa [positiveFirstOrder, h_neg, h_sign.trans h_neg] using h_order
    rw [staircaseWeight_of_eq_neg_one h_neg, staircaseWeight_of_eq_neg_one (h_sign.trans h_neg)]
    gcongr

/-- The sum of two staircase weights for the same numbering is dominant in positive-first order. -/
lemma _root_.ThetaLift.isKDominant_add_staircaseWeight
    {n n' r : Type} [Fintype n] [Fintype n'] (s : r → ℤˣ) (o : r → ℕ)
    (k k' : ℤˣ → ℕ → ℕ) (γ γ' : ℤ) :
    IsKDominant s (positiveFirstOrder s o)
      (staircaseWeight n s o k γ + staircaseWeight n' s o k' γ') := by
  intro a b h_sign h_order
  exact add_le_add (ThetaLift.isKDominant_staircaseWeight (n := n) s o k γ a b h_sign h_order)
    (ThetaLift.isKDominant_staircaseWeight (n := n') s o k' γ' a b h_sign h_order)

/-- The negative staircase sum gives a lower bound for the gap between signs. -/
lemma _root_.ThetaLift.hasHolGap_staircaseWeight_of_neg_columns
    {n r : Type} [Fintype n] (s : r → ℤˣ) (o : r → ℕ) (k : ℤˣ → ℕ → ℕ) (γ : ℤ) (gap : ℕ)
    (h_gap : ∀ b, s b = -1 → gap ≤ ∑ i ∈ Finset.Ioo (o b) (card n), k (-1) i) :
    HasHolGap s (staircaseWeight n s o k γ) gap := by
  intro a b ha hb
  have h_lower : (gap : ℤ) ≤ ∑ i ∈ Finset.Ioo (o b) (card n), (k (-1) i : ℤ) := by
    exact_mod_cast h_gap b hb
  have h_nonneg : 0 ≤ ∑ i ∈ Finset.Ioo (o a) (card n), (k 1 i : ℤ) := by positivity
  rw [staircaseWeight_of_eq_one ha, staircaseWeight_of_eq_neg_one hb]
  omega

/-- The negative columns at the target cut give a gap between the signs of the staircase weight. -/
lemma _root_.ThetaLift.DescentPair.FitsParams.hasHolGap_staircaseWeight_of_targetCut
    {E I n N : Type} [Field E] [CMType E] [WeilData E]
    [Fintype I] [DecidableEq I] [Fintype n] [DecidableEq n] [Fintype N]
    {O : DescentPair E I n} {l : NumberField.InfinitePlace E → I → ℤ}
    (h_fit : O.FitsParams l) (τ : NumberField.InfinitePlace E)
    {k r t m j weight halfGap bound : ℕ} (γ : ℤ)
    (hk : 0 < k) (hj : 0 < j) (hjm : j ≤ m) (hr : r + 1 = k + m)
    (ht : 0 < t) (h_gap : bound + t ≤ halfGap)
    (number : I ≃ Fin r) (h_signs : O.signs = signsWAt number k j)
    (h_cols : O.colsMinus τ (m - j) =
      (targetParameterAt k weight halfGap (r - (m - j) - 1) ⊓
        (-(liftWeightAt weight halfGap j : ℤ) - (t : ℤ) / 2) -
          targetParameterAt k weight halfGap (r - (m - j)) - 1).toNat)
    (h_upper : m - j < Fintype.card N) :
    HasHolGap O.signs
      (staircaseWeight N O.signs O.numbering (Pi.single (-1) (O.colsMinus τ)) γ) bound := by
  refine ThetaLift.hasHolGap_staircaseWeight_of_neg_columns O.signs O.numbering _ γ bound fun b hb ↦ ?_
  simpa only [Pi.single_eq_same] using
    h_fit.lowerBound_sum_colsMinus_of_targetCut τ hk hj hjm hr ht h_gap number h_signs
      h_cols h_upper hb

/-- The staircase weight separates by sign when the columns vanish above
the corresponding ranks and the total rank is their sum. -/
lemma _root_.ThetaLift.staircaseWeight_eq_add_of_bounded_columns
    {r n nPlus nMinus : Type} [Fintype n] [Fintype nPlus] [Fintype nMinus]
    (s : r → ℤˣ) (o : r → ℕ) (plus minus : ℕ → ℕ) (a b : ℤ)
    (h_card : card n = card nPlus + card nMinus)
    (h_plus : ∀ i, card nPlus ≤ i → plus i = 0)
    (h_minus : ∀ i, card nMinus ≤ i → minus i = 0) :
    staircaseWeight n s o (fun η ↦ if η = 1 then plus else minus) (a + b) =
      staircaseWeight nPlus s o (Pi.single 1 plus) a +
        staircaseWeight nMinus s o (Pi.single (-1) minus) b := by
  funext c
  have h_sum (N : ℕ) (k : ℕ → ℕ) (hN : N ≤ card n) (h_zero : ∀ i, N ≤ i → k i = 0) :
      ∑ i ∈ Finset.Ioo (o c) N, (k i : ℤ) =
        ∑ i ∈ Finset.Ioo (o c) (card n), (k i : ℤ) := by
    refine Finset.sum_subset (Finset.Ioo_subset_Ioo_right hN) fun i hi hn ↦ ?_
    have h_lower := (Finset.mem_Ioo.1 hi).1
    have h_i : N ≤ i := by
      exact Nat.le_of_not_gt fun h_lt ↦ hn (Finset.mem_Ioo.2 ⟨h_lower, h_lt⟩)
    simp [h_zero i h_i]
  obtain h_pos | h_neg := units_eq_one_or (s c)
  · have hN : card nPlus ≤ card n := by omega
    simp only [Pi.add_apply, staircaseWeight_of_eq_one h_pos, Pi.single_eq_same,
      Pi.single_eq_of_ne (units_ne_neg_self 1), Pi.zero_apply, Nat.cast_zero, Finset.sum_const_zero,
      sub_zero, ite_true, ← h_sum _ _ hN h_plus]
    ring
  · have hN : card nMinus ≤ card n := by omega
    simp only [Pi.add_apply, staircaseWeight_of_eq_neg_one h_neg, Pi.single_eq_same,
      Pi.single_eq_of_ne (units_ne_neg_self 1).symm, Pi.zero_apply, Nat.cast_zero, Finset.sum_const_zero,
      add_zero, ite_eq_right (units_ne_neg_self 1).symm, ← h_sum _ _ hN h_minus]
    rw [h_card, Nat.cast_add]
    ring

/-- At the two factor ranks the lowest K-type splits into the staircases of
the two signs, provided the corresponding diagrams fit those ranks. -/
lemma _root_.Exchange.lowestKType_eq_add_staircaseWeight_of_factorRanks
    {E R : Type} [Field E] [CMType E] [WeilData E] [Fintype R] [DecidableEq R]
    {m t r k j : ℕ} {O : DescentPair E R (R ⊕ Fin t)}
    {param : NumberField.InfinitePlace E → R → ℤ} (h_fit : O.FitsParams param) (τ : NumberField.InfinitePlace E)
    (hR : card R = r) (hj : j ≤ m) (hm : Even m)
    (h_rank : r + 1 = k + m) (h_size : r + 9 * m + 1 ≤ t)
    (h_plus : ∀ h, r + 9 * m + 1 ≤ h → O.colsPlus τ h = 0)
    (h_minus : ∀ h, t - 9 * m - 1 ≤ h → O.colsMinus τ h = 0) :
    (toHCParam O.signs (-param τ)).lowestKType =
      staircaseWeight (FirstFactorIndex R m j) O.signs O.numbering (Pi.single 1 (O.colsPlus τ))
        (-(firstFactorCharExp t k j + O.weight τ)) +
      staircaseWeight (SecondFactorIndex R m t r) O.signs O.numbering (Pi.single (-1) (O.colsMinus τ))
        (-(m / 2 - j)) := by
  let nPlus := FirstFactorIndex R m j
  let nMinus := SecondFactorIndex R m t r
  let a : ℤ := -(firstFactorCharExp t k j + O.weight τ)
  let b : ℤ := -(m / 2 - j)
  have h_total : card (R ⊕ Fin t) = r + t := by simp [hR]
  have h_first : card nPlus = r + 9 * m + 1 := by
    simpa only [nPlus, hR] using Exchange.card_firstFactorIndex (R := R) hj
  have h_second : card nMinus = t - 9 * m - 1 := by
    simp only [nMinus, SecondFactorIndex, card_sum, card_fin, hR]
    omega
  have h_card : card (R ⊕ Fin t) = card nPlus + card nMinus := by
    rw [h_total, h_first, h_second]
    omega
  have h_shift : -((card (R ⊕ Fin t) / 2 : ℕ) + O.weight τ : ℤ) = a + b := by
    obtain ⟨u, hu⟩ := hm
    simp only [a, b, h_total, firstFactorCharExp_eq]
    omega
  calc
    _ = staircaseWeight (R ⊕ Fin t) O.signs O.numbering
        (fun η ↦ if η = 1 then O.colsPlus τ else O.colsMinus τ) (a + b) := by
      rw [← h_shift]
      exact funext (h_fit.lowestKType_eq_staircaseWeight τ)
    _ = _ := ThetaLift.staircaseWeight_eq_add_of_bounded_columns
      O.signs O.numbering (O.colsPlus τ) (O.colsMinus τ) a b h_card
      (fun h hh ↦ h_plus h (h_first ▸ hh)) (fun h hh ↦ h_minus h (h_second ▸ hh))

/-- At the two factor ranks, the holomorphic gap of the lowest K-type
comes from the negative columns at the target cut. -/
lemma _root_.Exchange.hasHolGap_lowestKType_of_targetCut
    {E R : Type} [Field E] [CMType E] [WeilData E] [Fintype R] [DecidableEq R]
    {m t r k j weight halfGap bound : ℕ} {O : DescentPair E R (R ⊕ Fin t)}
    {param : NumberField.InfinitePlace E → R → ℤ}
    (h_fit : O.FitsParams param) (τ : NumberField.InfinitePlace E)
    (hR : card R = r) (hk : 0 < k) (hj : 0 < j) (hjm : j ≤ m) (hm : Even m)
    (hr : r + 1 = k + m) (ht : 0 < t) (h_size : r + 9 * m + 1 ≤ t)
    (h_gap : bound + t ≤ halfGap)
    (number : R ≃ Fin r) (h_signs : O.signs = signsWAt number k j)
    (h_cols : O.colsMinus τ (m - j) =
      (targetParameterAt k weight halfGap (r - (m - j) - 1) ⊓
        (-(liftWeightAt weight halfGap j : ℤ) - (t : ℤ) / 2) -
          targetParameterAt k weight halfGap (r - (m - j)) - 1).toNat)
    (h_plus : ∀ h, r + 9 * m + 1 ≤ h → O.colsPlus τ h = 0)
    (h_minus : ∀ h, t - 9 * m - 1 ≤ h → O.colsMinus τ h = 0) :
    HasHolGap O.signs (toHCParam O.signs (-param τ)).lowestKType bound := by
  have h_upper : m - j < card (SecondFactorIndex R m t r) := by
    simp only [SecondFactorIndex, card_sum, card_fin, hR]
    omega
  have h_pos := ThetaLift.hasHolGap_staircaseWeight_of_neg_columns
    (n := FirstFactorIndex R m j) O.signs O.numbering (Pi.single 1 (O.colsPlus τ))
    (-(firstFactorCharExp t k j + O.weight τ)) 0 fun _ _ ↦ Nat.zero_le _
  have h_neg := h_fit.hasHolGap_staircaseWeight_of_targetCut τ (N := SecondFactorIndex R m t r)
    (-(m / 2 - j)) hk hj hjm hr ht h_gap number h_signs h_cols h_upper
  rw [Exchange.lowestKType_eq_add_staircaseWeight_of_factorRanks h_fit τ hR hjm hm hr h_size h_plus h_minus]
  simpa only [zero_add] using h_pos.add h_neg

variable {D} (j : D.LiftIndex) (τ : D.Φ)

/-- The integer-valued order on the basis of W_j, for an index 1 ≤ j ≤ m of a lift. Let o(c) be
`(untwistedDescentPair j).numbering c`: the number `D.basisNumber c` for a positive vector c and
r − 1 − `D.basisNumber c` for a negative one. The order is −1 − o(c) on positive and o(c) on
negative vectors. Positive vectors come first, in reversed order. -/
abbrev orderW (c : D.RowIndex) : ℤ :=
  positiveFirstOrder (D.signsW j) (untwistedDescentPair j).numbering c

/-- The weight u of the conjugates of good forms: the highest weight of the lowest K-type
(`DiscreteSeries.HCParam.lowestKType`) of the parameter with the signs of W_j and the negated doubled parameter
−`New.Data.paramW` at τ. -/
abbrev conjHolomorphicWeight : HCParam (D.signsW j) :=
  (toHCParam (D.signsW j) (-D.paramW τ)).lowestKType

/-- The weight u° on W_j of the kernel of the pair (W_j, V°), a `ThetaLift.staircaseWeight`. Its diagram
in the negative letters is μ⁻ = `(untwistedDescentPair j).colsMinus τ`, that of the j-th descent
pair at τ. Its shift is j − ⌊m/2⌋. -/
def kernelWeight : D.RowIndex → ℤ :=
  staircaseWeight (Exchange.SecondFactorIndex D.RowIndex D.m D.t D.r) (D.signsW j) (untwistedDescentPair j).numbering
    (Pi.single (-1) ((untwistedDescentPair j).colsMinus τ)) (-(D.m / 2 - j))

variable (D) in
/-- The number `t = D.t` is five times the rank `r` of `W_j`. -/
lemma t_eq_five_mul_r : D.t = 5 * D.r := rfl

/-- Twice the sum of the number of determinants in the positive columns at `τ` (`DetIndex j τ`), the
rank of `V″` and `m` is at most `5 b`, with `b = D.b` the size parameter of the weights
`D.liftWeight j`. -/
lemma two_mul_card_detIndex_add_le :
    (2 * (card (Exchange.DetIndex (fun h : Fin (D.posRank j) ↦ (untwistedDescentPair j).colsPlus τ h) D.reducedHalfGap) + card (FirstFactorIndex D.RowIndex D.m j) + D.m) : ℕ) ≤ 5 * D.b := by
  have le_liftWeight :
      card (Exchange.DetIndex (fun h : Fin (D.posRank j) ↦ (untwistedDescentPair j).colsPlus τ h) D.reducedHalfGap) + card (FirstFactorIndex D.RowIndex D.m j) + D.m ≤ D.liftWeight j τ := by
    refine Exchange.card_detIndex_add_firstFactorIndex_add_le_liftWeightAt D.RowIndex
      (weight := D.weight τ) D.k_pos j.property.1 j.2.2 D.k_even D.k_add_t_add_one_le_halfGap ?_
    rw [D.card_rowIndex, D.t_eq_five_mul_r]
    have := D.hundred_mul_m_le_k
    have := D.k_le_r
    have := D.k_pos
    omega
  grw [le_liftWeight]
  grind [liftWeight_le_two_mul_b]

/-- Let `D` be admissible data, `1 ≤ j ≤ m`, `τ` an infinite place and `W_j` the hermitian space
with signs `D.signsW j`. The weight `conjHolomorphicWeight j τ` on the basis of `W_j`, the highest
weight of the lowest `K`-type for the parameter `-D.paramW τ`, is the sum of two staircase weights.
Here `staircaseWeight n s o k γ` takes at a vector `c` the value `γ - N` if `s c = 1` and
`γ + card n + N` if `s c = -1`, with `N` the sum of `k (s c) i` over `o c < i < card n`. In both
weights `o` is the `numbering` of the vectors within each sign by `untwistedDescentPair j`, the data
of the lift from `W_j` to the definite space of rank `r + t`. The first has `n = (FirstFactorIndex D.RowIndex D.m j)`
of cardinality `r + 9 m + 1`, the column counts `colsPlus τ` in sign `+1`, none in sign `-1`, and
`γ = D.liftWeight j τ - firstFactorCharExp D.t D.k j`. The second, `kernelWeight j τ`, has
`n = D.SecondFactorIndex`, the column counts `colsMinus τ` in sign `-1` and `γ = j - ⌊m / 2⌋`. -/
lemma conjHolomorphicWeight_eq_add_kernelWeight {P : Parameters} {D : Data P} (j : D.LiftIndex)
    (τ : D.Φ) :
    conjHolomorphicWeight j τ =
      staircaseWeight (FirstFactorIndex D.RowIndex D.m j) (D.signsW j) (untwistedDescentPair j).numbering
          (Pi.single 1 ((untwistedDescentPair j).colsPlus τ))
          (-(firstFactorCharExp D.t D.k j + -D.liftWeight j τ)) +
        kernelWeight j τ := by
  have h_size : D.r + 9 * D.m + 1 ≤ D.t := by
    have h_k : 100 * D.m + 9 < D.k := D.nat_lt_of_hasLogBound
    have := D.k_le_r
    have := D.t_eq_five_mul_r
    omega
  refine Exchange.lowestKType_eq_add_staircaseWeight_of_factorRanks
    (D.fitsParams_descentPair .one j) τ D.card_rowIndex j.2.2 D.m_even D.r_add_one h_size ?_ ?_
  · intro h hh
    grind [descentPair]
  · intro h hh
    grind [descentPair]

/-- The entries of the weight `conjHolomorphicWeight j τ` are at most `5 b` in modulus, with
`b = D.b`. -/
lemma abs_conjHolomorphicWeight_le (c : D.RowIndex) :
    |(conjHolomorphicWeight j τ c : ℝ)| ≤ 5 * D.b := by
  have h_weight : D.liftWeight D.m τ ≤ 2 * D.b :=
    D.liftWeight_le_two_mul_b (by omega) τ
  have h_param := DiscreteSeries.abs_lowestKType_neg_paramWAt_le (sign := D.signsW j)
    (weight := D.weight τ) (halfGap := D.halfGap) D.basisNumber D.r_add_one
    (by have := D.k_add_t_add_one_le_halfGap; omega) c
  have h_parameter : D.paramW τ = paramWAt D.basisNumber (targetParameterAt D.k (D.weight τ) D.halfGap) := rfl
  have h_bound : |conjHolomorphicWeight j τ c| ≤ (2 * D.liftWeight D.m τ + 2 * D.r : ℕ) := by
    simpa only [conjHolomorphicWeight, h_parameter, liftWeight] using h_param
  grw [← cast_abs, h_bound]
  push_cast
  linarith [(D.le_of_hasLogBound : (2 * D.r : ℝ) ≤ D.b)]

/-- For `1 ≤ j ≤ m` and an infinite place `τ`, the weight `kernelWeight j τ` on the basis of `W_j`
is `K`-dominant for the order `orderW j`. That is, on basis vectors of one sign `D.signsW j`, it
decreases weakly along this order. -/
lemma isKDominant_kernelWeight : IsKDominant (D.signsW j) (orderW j) (kernelWeight j τ) := by
  exact ThetaLift.isKDominant_staircaseWeight (n := Exchange.SecondFactorIndex D.RowIndex D.m D.t D.r)
    (D.signsW j) (untwistedDescentPair j).numbering _ _

/-- Let `1 ≤ j ≤ m`, let `τ` be an infinite place and `D.signsW j` the signs of the basis vectors of
the hermitian space `W_j`. The weight `conjHolomorphicWeight j τ` is `K`-dominant for the order
`orderW j`, which lists the basis vectors by decreasing `D.basisNumber` within each sign: it
decreases weakly along this order on vectors of one sign. -/
lemma isKDominant_conjHolomorphicWeight {P : Parameters} {D : Data P} (j : D.LiftIndex) (τ : D.Φ) :
    IsKDominant (D.signsW j) (orderW j) (conjHolomorphicWeight j τ) := by
  rw [conjHolomorphicWeight_eq_add_kernelWeight]
  exact ThetaLift.isKDominant_add_staircaseWeight (n := FirstFactorIndex D.RowIndex D.m j)
    (n' := Exchange.SecondFactorIndex D.RowIndex D.m D.t D.r)
    (D.signsW j) (untwistedDescentPair j).numbering _ _ _ _

/-- Every entry of the weight `kernelWeight j τ` at an index of sign `-1` in `D.signsW j` exceeds
every entry at an index of sign `+1` by at least `300 * kernelSeparationExponent D.f D.t`. -/
lemma hasHolGap_kernelWeight : HasHolGap (D.signsW j) (kernelWeight j τ) (holomorphicKernelGap D.f D.t) := by
  have h_gap : holomorphicKernelGap D.f D.t + D.t ≤ D.halfGap := by
    rw [holomorphicKernelGap, kernelSeparationExponent_eq]
    exact D.nat_le_of_hasLogBound
  refine (D.fitsParams_descentPair .one j).hasHolGap_staircaseWeight_of_targetCut τ
    (N := Exchange.SecondFactorIndex D.RowIndex D.m D.t D.r) (weight := D.weight τ) _ D.k_pos j.2.1 j.2.2 D.r_add_one D.t_odd.pos
    h_gap D.basisNumber rfl rfl ?_
  rw [card_sum, Fintype.card_fin, D.card_rowIndex]
  have h_base : D.m - (j : ℕ) < D.r := by
    have h_rank := D.r_add_one
    have h_k := D.k_pos
    have h_j : 0 < (j : ℕ) := j.2.1
    have h_jm : (j : ℕ) ≤ D.m := j.2.2
    omega
  exact h_base.trans_le (Nat.le_add_right _ _)

/-- Every entry of the weight `conjHolomorphicWeight j τ` at a vector of sign `-1` exceeds every
entry at a vector of sign `+1` by at least `300 n_*`. Here `n_* = kernelSeparationExponent D.f D.t = 2 f t ^ 3`, with
`f = D.f` the number of infinite places of `D.E` and `t = D.t = 5 r` for the rank `r` of `W_j`. -/
lemma hasHolGap_conjHolomorphicWeight {P : Parameters} {D : Data P} (j : D.LiftIndex) (τ : D.Φ) :
    HasHolGap (D.signsW j) (conjHolomorphicWeight j τ) (holomorphicKernelGap D.f D.t) := by
  have h_size : D.r + 9 * D.m + 1 ≤ D.t := by
    have h_k : 100 * D.m + 9 < D.k := D.nat_lt_of_hasLogBound
    have := D.k_le_r
    have := D.t_eq_five_mul_r
    omega
  have h_gap : holomorphicKernelGap D.f D.t + D.t ≤ D.halfGap := by
    rw [holomorphicKernelGap, kernelSeparationExponent_eq]
    exact D.nat_le_of_hasLogBound
  refine Exchange.hasHolGap_lowestKType_of_targetCut
    (D.fitsParams_descentPair .one j) τ (weight := D.weight τ) D.card_rowIndex D.k_pos j.2.1 j.2.2
    D.m_even D.r_add_one D.t_odd.pos h_size h_gap D.basisNumber rfl rfl ?_ ?_
  · intro h hh
    grind [descentPair]
  · intro h hh
    grind [descentPair]


variable {j}

/-- The order `orderW j` on the basis of `W_j` has distinct values and puts every vector of sign
`+1` before every vector of sign `−1` (`IsPosFirstOrder`). -/
lemma isPosFirstOrder_orderW : IsPosFirstOrder (D.signsW j) (orderW j) := by
  exact (D.fitsParams_descentPair .one j).isPosFirstOrder_positiveFirstOrder 1

/-- If two basis vectors of W_j have the same sign under `New.Data.signsW` and the first comes
before the second in `New.Data.orderW`, then the doubled row parameter `New.Data.paramW` at τ is
smaller at the first. -/
lemma paramW_lt_of_orderW_lt (a b : D.RowIndex) (h_sign : D.signsW j a = D.signsW j b)
    (h_order : orderW j a < orderW j b) : D.paramW τ a < D.paramW τ b := by
  exact (D.fitsParams_descentPair .one j).param_lt_of_positiveFirstOrder_lt τ h_sign h_order

end SeparationWeights

end New.Data

end
