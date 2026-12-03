module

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
public import New.ThetaLift.UpperRow.LiftLawsModuloN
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
(all signs `+1`) on the index sets `New.Data.FirstFactorIndex` and `New.Data.SecondFactorIndex`.
-/

namespace New.Data

open Ideal Matrix Rows WeilData Fintype Sum LevelPlaces NumberField

variable {P : Parameters} (D : Data P)

instance : NeZero D.m := .of_gt D.ten_thousand_le_m

/-! ### Index sets and the numbering of the basis -/

/-- The index set with 2m + m elements, in two blocks, of the space S of signature (2m, m). -/
abbrev CarrierIndex : Type := Fin (2 * D.m) ⊕ Fin D.m

/-- The index set, with 6m + 1 elements, of the definite space W♭ = I_{6m+1}. -/
abbrev FlatIndex : Type := Fin (6 * D.m + 1)

/-- The indices of `V°` are `D.RowIndex ⊕ Fin (D.t - 9 * D.m - 1 - D.r)`.
The subtractions in the size of the second block are in `ℕ`. -/
abbrev SecondFactorIndex : Type := D.RowIndex ⊕ Fin (D.t - 9 * D.m - 1 - D.r)

/-- The set of classes of U(V°) at principal level ϖ²: double cosets of U(V°)(𝔸_f) by the
rational points and the congruence subgroup modulo ϖ². -/
abbrev SecondFactorClasses : Type := StdClasses (principalLevel D.SecondFactorIndex (D.piM ^ 2))

/-! ### Choices of classes and rows -/

/-- The part of a choice that lives on W♭ = I_{6m+1}: a class of U(W♭) at principal level ϖ² and,
for each infinite place, Δ′ lists of 2m row indices among 6m + 1. Here
Δ′ = `D.reducedHalfGap` = r⁸ − (t + 1)/2 is the size of the second block of `New.Data.DetIndex`:
the number of columns of the partition μ⁺ of the greatest height k + j − 1. -/
abbrev RowChoice : Type :=
  StdClasses (principalLevel D.FlatIndex (D.piM ^ 2)) ×
    (D.Φ → Fin D.reducedHalfGap → Fin (2 * D.m) → D.FlatIndex)

/-- Rational bases indexed by the classes of the standard definite space on `D.FlatIndex` at
principal level `D.piM ^ 2`. -/
abbrev ShortRowBases :=
  StdClasses (principalLevel D.FlatIndex (D.piM ^ 2)) → GL D.FlatIndex D.E

variable {D} in
/-- The columns of every basis belong to the lattice of its class, and all their complex
embeddings obey the short-basis bound. -/
def ShortRowBases.IsShort (B : D.ShortRowBases) : Prop :=
  ∀ c : StdClasses (principalLevel D.FlatIndex (D.piM ^ 2)), IsIntMatrix (Ô D.E)
        (((c.out⁻¹).val.val : Matrix D.FlatIndex D.FlatIndex (𝔸f D.E)) *
          (B c).val.map (algebraMap D.E (𝔸f D.E))) ∧
      ∀ (φ : D.E →+* ℂ) (i j : D.FlatIndex),
        ‖φ (B c i j)‖ ≤ Space.shortBasisConst D.E D.FlatIndex (P.q₁ D.towerExp * P.d)

/-- Construct the finite family of short bases by extending the assignment by one class at a
time, using the short-basis theorem for that class. -/
lemma exists_shortRowBases : ∃ B : D.ShortRowBases, B.IsShort := by
  classical
  let C := StdClasses (principalLevel D.FlatIndex (D.piM ^ 2))
  let _ : Fintype C := Fintype.ofFinite C
  have h_fin (t : Finset C) : ∃ B : D.ShortRowBases, ∀ c ∈ t,
      IsIntMatrix (Ô D.E)
        (((c.out⁻¹).val.val : Matrix D.FlatIndex D.FlatIndex (𝔸f D.E)) *
          (B c).val.map (algebraMap D.E (𝔸f D.E))) ∧
      ∀ (φ : D.E →+* ℂ) (i j : D.FlatIndex),
        ‖φ (B c i j)‖ ≤ Space.shortBasisConst D.E D.FlatIndex (P.q₁ D.towerExp * P.d) := by
    induction t using Finset.induction_on with
    | empty =>
      exact ⟨fun _ ↦ 1, by simp⟩
    | @insert c t hct ih =>
      obtain ⟨B, hB⟩ := ih
      obtain ⟨Y, hY⟩ := Space.exists_short_basis_stdSpace P.conductor_mem_differentIdeal c.out
      refine ⟨Function.update B c Y, fun q hq ↦ ?_⟩
      rcases Finset.mem_insert.1 hq with rfl | hq
      · simpa using hY
      · have h_ne : q ≠ c := fun he ↦ hct (he ▸ hq)
        simpa [Function.update_of_ne h_ne] using hB q hq
  obtain ⟨B, hB⟩ := h_fin Finset.univ
  exact ⟨B, fun c ↦ hB c (Finset.mem_univ c)⟩

/-- Write the basis of the class of `i` as rows. -/
def shortRows (bases : D.ShortRowBases) (i : D.RowChoice) : Matrix D.FlatIndex D.FlatIndex D.E :=
  (bases i.1).valᵀ

variable {D} (ϑ : D.TameChar) (j : D.LiftIndex)

/-! ### Characters, padding, the polynomial and the functions `𝖥_i` -/

/-- The character χ′ = χ^j·ϑ of [U(1)], for the fixed weight-zero character χ of tame part ω and
a tame character ϑ. -/
def twistedChiMPow : AutChar D.E := D.chiM ^ j.val * ϑ.toAutChar

/-- The character `twistedChiMPow ϑ j = D.chiM ^ j * ϑ` has weight `0` at every infinite place. Its
tame part is `D.liftTamePart ϑ j = D.chiMLocal ^ j * ϑ.tamePart`, where `D.chiMLocal` is the tame
part of `D.chiM`. -/
lemma twistedChiMPow_hasWeight : (twistedChiMPow ϑ j).HasWeight 0 (D.liftTamePart ϑ j) := by
  simpa [twistedChiMPow, liftTamePart] using (D.chiM_hasWeight.zpow j).mul ϑ.hasWeight

/-- The padding indices of `W_j` are `Fin j ⊕ Fin (2 * D.m + (D.m - j))`.
The first block has sign `-1` and the second has sign `+1`. The difference `D.m - j` is in `ℕ`. -/
abbrev PadIndex : Type := Fin j ⊕ Fin (2 * D.m + (D.m - j))

/-- The index set of V″ and of W′: the r indices of W_j, the padding `New.Data.PadIndex` and the
indices of W♭. -/
abbrev FirstFactorIndex : Type := (D.RowIndex ⊕ PadIndex j) ⊕ D.FlatIndex

/-- The signs of the padded space W_j ⊕ I_j⁻ ⊕ I_{3m−j}: those of W_j, then −1 on j indices and +1
on 2m + (m − j) indices. -/
abbrev padSigns : D.RowIndex ⊕ PadIndex j → ℤˣ := D.signsW j ⊕ᵥ (-1 ⊕ᵥ 1)

/-- The original signs followed by the negative and positive padding. -/
lemma padSigns_eq_sum : padSigns j = D.signsW j ⊕ᵥ (-1 ⊕ᵥ 1) :=
  rfl

/-- An original row keeps its sign. -/
lemma padSigns_inl (a : D.RowIndex) : padSigns j (.inl a) = D.signsW j a :=
  rfl

/-- The first padding block has sign `-1`. -/
lemma padSigns_inr_inl (a : Fin j) : padSigns j (.inr (.inl a)) = -1 :=
  rfl

/-- The second padding block has sign `1`. -/
lemma padSigns_inr_inr (a : Fin (2 * D.m + (D.m - j))) :
    padSigns j (.inr (.inr a)) = 1 :=
  rfl

/-- The m chosen negative rows of the padded W_j: i < m goes to the i-th index of the padding block
of size j if i < j, and to `New.Data.rowIndexOfNumber`(k + i − 1) otherwise. -/
def negIndex (i : Fin D.m) : D.RowIndex ⊕ PadIndex j :=
  if hi : i.1 < j then inr (inl ⟨i, hi⟩) else inl (D.rowIndexOfNumber (D.posRank i))

/-- The 2m constant rows for a column of height h < r₊ = k + j − 1, all basis vectors: i < 2m goes
to the basis vector number h + i of W_j if h + i < r₊, and otherwise to index i of the positive
padding block. -/
def posRowIndex (h : ℕ) (i : Fin (2 * D.m)) : D.RowIndex ⊕ PadIndex j :=
  if h + i.1 < D.posRank j then inl (D.rowIndexOfNumber (h + ↑i)) else inr
    (inr (i.castAdd (D.m - j)))

/-- The j-th descent pair `New.Data.descentPair` at the trivial character: the data of the lift from
W_j to I_{r+t}, with a `numbering` of the basis vectors of W_j and the numbers `colsPlus τ h`,
`colsMinus τ h` of columns of height h of two partitions μ⁺, μ⁻ at each infinite place τ. -/
abbrev untwistedDescentPair : DescentPair D.E D.RowIndex (D.RowIndex ⊕ Fin D.t) :=
  D.descentPair TameChar.one j

/-- The index set of the determinants at the place τ, one for each column of the partition μ⁺.
Let r₊ = `D.posRank j` = k + j − 1, with k = r + 1 − m, be the number of plus signs of W_j. For each
height h < r₊ there are `(untwistedDescentPair j).colsPlus τ h` indices, the number of columns of
height h that the data of the j-th lift assign to μ⁺; for the height r₊ there are
Δ′ = `D.reducedHalfGap` indices. -/
abbrev DetIndex (τ : InfinitePlace D.E) : Type :=
  (Σ h : Fin (D.posRank j), Fin ((untwistedDescentPair j).colsPlus τ h)) ⊕ Fin D.reducedHalfGap

/-- The fixed polynomial P = ∏_τ det(y⁻_τ)^{e′(τ)} ∏_{h<k+j−1} det(y_{τ,h})^{k⁺(τ,h)}, with
e′(τ) = #`New.Data.DetIndex`(τ) + #`New.Data.FirstFactorIndex` + m and k⁺ the column counts
`colsPlus` of `New.Data.untwistedDescentPair`. Here y⁻_τ is the m × m block of variables in the rows
`New.Data.negIndex` and the negative columns, and y_{τ,h} the 2m × 2m block in the rows
`New.Data.posRowIndex` for h and the positive columns. -/
def paddedMinorProd :
    MvPolynomial (InfinitePlace D.E × (D.RowIndex ⊕ PadIndex j) × (Fin (2 * D.m) ⊕ Fin D.m)) ℂ :=
  ∏ τ : InfinitePlace D.E,
    variableMinor τ (negIndex j) inr ^ (card (DetIndex j τ) + card (FirstFactorIndex j) + D.m) *
      ∏ h : Fin (D.posRank j),
        variableMinor τ (posRowIndex j h) inl ^ (untwistedDescentPair j).colsPlus τ h

/-- The natural number j + ⌊(t + k − 1)/2⌋, the exponent of υ in `New.Data.firstFactorChar`. -/
def firstFactorCharExp : ℕ := j + (D.t + D.k - 1) / 2

/-- The exponent is the lift index plus the natural-number half of `t + k - 1`. -/
lemma firstFactorCharExp_eq : firstFactorCharExp j = j + (D.t + D.k - 1) / 2 :=
  rfl

/-- The character μ♭·υ^{m + j + ⌊(t+k−1)/2⌋ − jΔ} of [U(1)]. Here μ♭ = `D.chiZero` is a fixed
character of weight −κ_0 = `-D.liftWeight 0` and trivial tame part, υ = `upsilonU1` has weight 1,
and Δ = `D.gap` = 2r⁸ is the difference κ_{j+1} − κ_j. It is ν♭·υ^m, where ν♭ = ν″/χ′ is the
quotient of `New.Data.firstFactorChar` by `New.Data.twistedChiMPow`, which is free of the twist. -/
def carrierChar : AutChar D.E := D.chiZero * upsilonU1 ^
  (↑(D.m + firstFactorCharExp j) - j * D.gap : ℤ)

/-- Let `j` with `1 ≤ j ≤ m` be the index of a lift. The character `carrierChar j` of `U(1)(𝔸)` has
weight `m + firstFactorCharExp j - κ_j` and trivial tame part, where `κ_j = D.liftWeight j`. -/
lemma carrierChar_hasWeight :
    (carrierChar j).HasWeight
      (fun σ : InfinitePlace D.E ↦ ↑(D.m + firstFactorCharExp j) - D.liftWeight j σ) 1 := by
  let upsilonExp : ℤ := ↑(D.m + firstFactorCharExp j) - j * D.gap
  have h_mul : (carrierChar j).HasWeight
      ((fun σ : D.Φ ↦ (-D.liftWeight 0 σ : ℤ)) + fun _ ↦ upsilonExp) (1 * 1) :=
    D.chiZero_hasWeight.mul (hasWeight_upsilonU1_zpow upsilonExp)
  -- the weights agree because `κ_j = κ_0 + j Δ`
  have liftWeight_eq (σ : D.Φ) : (D.liftWeight j σ : ℤ) = D.liftWeight 0 σ + j * D.gap := by grind
  simpa only [liftWeight_eq, upsilonExp, Pi.add_def, one_mul, ← sub_sub, neg_add_eq_sub,
    sub_right_comm] using h_mul

/-- The character ν″ = μ_j⁰ϑ·υ^{j + ⌊(t+k−1)/2⌋} of [U(1)], with μ_j⁰ϑ = `New.Data.liftChar` the
character of the j-th lift. -/
def firstFactorChar : AutChar D.E := D.liftChar ϑ j * upsilonU1 ^ firstFactorCharExp j

/-- The first-factor character is the lift character times the indicated power of the
splitting character. -/
lemma firstFactorChar_eq : firstFactorChar ϑ j = D.liftChar ϑ j * upsilonU1 ^ firstFactorCharExp j :=
  rfl

/-- The splitting character contributes `firstFactorCharExp` to the weight and has trivial tame
part, so the tame part of the first-factor character is that of the lift. -/
instance firstFactorChar_hasWeight :
    (firstFactorChar ϑ j).HasWeight (fun τ : D.Φ ↦ firstFactorCharExp j + -D.liftWeight j τ)
      (D.liftTamePart ϑ j) :=
  D.hasWeight_liftChar.mul_upsilonU1_pow _

/-- The choices: pairs of a 3m × rk V″ matrix Λ modulo ϖ² and an element of `New.Data.RowChoice`,
which is a class at level ϖ² of U(W♭) with selections of rows. -/
abbrev ChoiceIndex : Type :=
  Matrix D.CarrierIndex (FirstFactorIndex j) (D.untwistedModulus 2).ResidueRing × D.RowChoice

/-- The paired determinants of the selected rows of `Y`, using the positive columns of the carrier
space. -/
def carrierClassMinorProduct (rows : D.RowChoice) (Y : Matrix D.FlatIndex D.FlatIndex D.E) :
    MvPolynomial (D.Φ × D.FlatIndex × D.CarrierIndex) ℂ :=
  pairedDetProd (fun τ r c ↦ MvPolynomial.X ⟨τ, r, inl c⟩) fun w k ↦
    (Y.map (Φ w)).submatrix (rows.2 w k) id

/-- The product of the minors on the padded space and the paired determinants of the selected rows
of `Y`, each included in its own row block. -/
def carrierTracePolynomial (rows : D.RowChoice) (Y : Matrix D.FlatIndex D.FlatIndex D.E) :
    MvPolynomial (D.Φ × FirstFactorIndex j × D.CarrierIndex) ℂ :=
  renameRowsCols inl id (paddedMinorProd j) *
    renameRowsCols inr id (carrierClassMinorProduct rows Y)

/-- The function `𝖥_i(g)` on `U(W_j)`, for a choice `i`: a matrix `Λ = i.1` modulo `ϖ²`, and a class
and rows `i.2`. It is the integral, for the measure `UnitaryGroups.Space.quotMeasure` on the unitary group
of the space `S` of signature `(2m, m)` modulo its rational points, of the carrier
`New.Rows.carrierForm` times the theta kernel of `S` and `W′ = W_j ⊕ padding ⊕ W♭`, taken at
`(g, 1, h♭)` with `h♭` the representative of the class. The characters are `υ^m` and
`carrierChar j = ν♭ υ^m`, so the kernel is that with standard characters divided by `ν♭` on `U(S)`.
The finite datum is the additive character `traceChar Λ` of the matrices modulo `ϖ²`. The
polynomial is `P = New.Data.paddedMinorProd` on the padded `W_j` times the product of determinants
`P♭ = SchurModule.pairedDetProd` on `W♭`, which pairs the chosen rows of `New.Data.shortRows` with the
variables in the positive columns.
Formerly `choiceFn`. -/
def traceDatumCarrierPeriod (bases : D.ShortRowBases) (i : ChoiceIndex j) (g : UnitaryGroups.G D.E (D.signsW j)) : ℂ :=
  ∫ x : UnitaryGroups.G D.E (1 ⊕ᵥ -1), carrierForm D.E D.m x *
    modKernel (signedSpace D.E (1 ⊕ᵥ -1))
      -- the second space, with index set `FirstFactorIndex j`
      (((D.spaceW j).sum
          ((stdSpace D.E (Fin j)).neg.sum (stdSpace D.E (Fin (2 * D.m + (D.m - j)))))).sum
        (stdSpace D.E D.FlatIndex))
      (upsilonU1 ^ D.m) (carrierChar j) (D.untwistedModulus 2) (traceChar i.1)
      (carrierTracePolynomial j i.2 (D.shortRows (bases := bases) i.2))
      x (G.sum (G.sum (g, 1), i.2.1.out)) ∂(signedSpace D.E (1 ⊕ᵥ -1)).quotMeasure

end New.Data

/-! ## Determinant count and character exponent at each infinite place -/

/-- Let `D` be admissible data, `1 ≤ j ≤ m` and `τ` an infinite place. The `j`-th lift goes from the
unitary group of `W_j`, of rank `r`, to the definite unitary group of rank `r + t`; its character
has weight `-κ_j` at `τ`, with `κ_j = D.liftWeight j τ`. The set `DetIndex j τ` has one element for
each column of the partition `μ⁺` that belongs to the plus signs of `W_j` at `τ`, so its cardinality
is the largest part `μ₁⁺`. Then `μ₁⁺ + firstFactorCharExp j = κ_j`, where
`firstFactorCharExp j = j + ⌊(t + k - 1) / 2⌋` with `t = D.t = 5 r` and `k = D.k = r + 1 - m`. -/
lemma New.Data.card_detIndex_add_firstFactorCharExp {P : Parameters} {D : Data P} (j : D.LiftIndex)
    (τ : D.Φ) : Fintype.card (DetIndex j τ) + firstFactorCharExp j = D.liftWeight j τ := by
  -- For `h < D.posRank j` the number of columns is `targetParameter τ (h - 1) - targetParameter τ h
  -- - 1` if `h ≠ 0` and `0` if `h = 0`; these are the successive differences of `shiftedParam`, so
  -- their sum telescopes.
  let shiftedParam (l : ℕ) : ℤ := D.targetParameter τ (l - 1) + (l ⊔ 1 : ℕ)
  have h_first : shiftedParam 0 = D.k / 2 := by grind [targetParameter_eq]
  have h_last : shiftedParam (D.posRank j) = D.k + j - 1 + D.halfGap - D.liftWeight j τ := by
    grind [targetParameter_eq]
  have h_diff (h : ℕ) (h_mem : h ∈ Finset.range (D.posRank j)) :
      ((untwistedDescentPair j).colsPlus τ h : ℤ) = shiftedParam h - shiftedParam (h + 1) := by
    grind [targetParameter_eq, descentPair]
  have h_card : Fintype.card (DetIndex j τ) =
      ∑ h ∈ Finset.range (D.posRank j), (untwistedDescentPair j).colsPlus τ h +
        D.reducedHalfGap := by
    simp [Finset.sum_range]
  -- `k` is even and positive
  have h_half : (D.t + D.k - 1) / 2 = (D.t + 1) / 2 + D.k / 2 - 1 := by grind
  zify [h_card]
  rw [Finset.sum_congr rfl h_diff, Finset.sum_range_sub', h_first, h_last]
  grind [reducedHalfGap, firstFactorCharExp_eq]

/-- At each infinite place, the first-factor character has weight minus the number of
determinant factors contributed by the positive columns. -/
lemma New.Data.firstFactorChar_weight_eq_neg_card_detIndex {P : Parameters} {D : Data P}
    (j : D.LiftIndex) (τ : D.Φ) :
    (firstFactorCharExp j : ℤ) - D.liftWeight j τ = -(Fintype.card (DetIndex j τ) : ℤ) := by
  have h := card_detIndex_add_firstFactorCharExp j τ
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

/-- The exponent parameter is `n_* = 2 * D.f * D.t ^ 3`, where `D.f` counts the infinite places of
`D.E` and `D.t = 5 * D.r`. -/
def nStar : ℕ := D.f * (2 * D.t ^ 3)

/-- The separation exponent is twice the cube of the rank bound for each infinite place. -/
lemma nStar_eq : nStar D = D.f * (2 * D.t ^ 3) :=
  rfl

/-- The gap `300 * nStar D` separating the positive and negative blocks of holomorphic weights
in the kernel separation argument. -/
abbrev holomorphicKernelGap : ℕ := 300 * nStar D

/-- Twice the rank `r` of `W_j` is at most the real number `b = D.b`, the size parameter of the
weights `D.liftWeight j`. -/
lemma two_mul_r_le_b : 2 * D.r ≤ D.b := D.le_of_hasLogBound

/-- The column bound `D.t` and the required separation `D.holomorphicKernelGap` fit inside
`D.halfGap = D.r ^ 8`. The same inequality supplies the gap for the two carrier kernel weights. -/
lemma mul_nStar_add_t_le_halfGap : D.holomorphicKernelGap + D.t ≤ D.halfGap := by
  rw [holomorphicKernelGap, nStar_eq]
  exact D.nat_le_of_hasLogBound

/-- The separation exponent is positive. -/
lemma nStar_pos : 0 < nStar D := by
  rw [nStar_eq]
  exact D.nat_le_of_hasLogBound

/-- The gap between the two sign blocks is at least one. -/
lemma one_le_holomorphicKernelGap : 1 ≤ D.holomorphicKernelGap :=
  Nat.mul_pos (by decide) D.nStar_pos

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

variable {D} (j : D.LiftIndex) (τ : D.Φ)

/-- The integer-valued order on the basis of W_j, for an index 1 ≤ j ≤ m of a lift. Let o(c) be
`(untwistedDescentPair j).numbering c`: the number `D.basisNumber c` for a positive vector c and
r − 1 − `D.basisNumber c` for a negative one. The order is −1 − o(c) on positive and o(c) on
negative vectors. Positive vectors come first, in reversed order. -/
def orderW (c : D.RowIndex) : ℤ :=
  if D.signsW j c = 1 then -1 - (untwistedDescentPair j).numbering c
  else (untwistedDescentPair j).numbering c

/-- The weight u of the conjugates of good forms: the highest weight of the lowest K-type
(`DiscreteSeries.HCParam.lowestKType`) of the parameter with the signs of W_j and the negated doubled parameter
−`New.Data.paramW` at τ. -/
abbrev conjHolomorphicWeight : HCParam (D.signsW j) :=
  (toHCParam (D.signsW j) (-D.paramW τ)).lowestKType

/-- The weight u° on W_j of the kernel of the pair (W_j, V°), a `ThetaLift.staircaseWeight`. Its diagram
in the negative letters is μ⁻ = `(untwistedDescentPair j).colsMinus τ`, that of the j-th descent
pair at τ. Its shift is j − ⌊m/2⌋. -/
def kernelWeight : D.RowIndex → ℤ :=
  staircaseWeight D.SecondFactorIndex (D.signsW j) (untwistedDescentPair j).numbering
    (Pi.single (-1) ((untwistedDescentPair j).colsMinus τ)) (-(D.m / 2 - j))

lemma kernelWeight_of_eq_one {c : D.RowIndex} (hc : D.signsW j c = 1) :
    kernelWeight j τ c = j - D.m / 2 := by
  simp [kernelWeight, staircaseWeight_of_eq_one hc]

/-- The kernel weight `kernelWeight j τ c` at a basis vector `c` of `W_j` with `D.signsW j c = -1`
is the sum of three terms. The first is the shift `j - D.m / 2`. The second is the rank
`card D.SecondFactorIndex` of `V°`. The third is the number of columns of μ⁻ of height `x` with
`numbering c < x < card D.SecondFactorIndex`. -/
lemma kernelWeight_of_eq_neg_one {c : D.RowIndex} (hc : D.signsW j c = -1) :
    kernelWeight j τ c = j - D.m / 2 + card D.SecondFactorIndex +
      ∑ x ∈ .Ioo ((untwistedDescentPair j).numbering c) (card D.SecondFactorIndex),
        ((untwistedDescentPair j).colsMinus τ x : ℤ) := by
  rw [kernelWeight, staircaseWeight_of_eq_neg_one hc, Pi.single_eq_same, neg_sub]

variable (D) in
/-- Six times the rank `r` of `W_j` is at most the largest rank `n_m = D.n m`. -/
lemma six_mul_r_le_n : 6 * D.r ≤ D.n D.m := D.nat_le_of_hasLogBound

variable (D) in
/-- The size assumptions give `100 * D.m + 9 < D.k`. Together with `D.r + 1 = D.k + D.m`,
this bounds the ranks of the padded factors and verifies their indexing in `hasColumnsBelow_colsPlus`. -/
lemma hundred_mul_m_add_nine_lt_k : 100 * D.m + 9 < D.k := D.nat_lt_of_hasLogBound

variable (D) in
/-- The number `t = D.t` is five times the rank `r` of `W_j`. -/
lemma t_eq_five_mul_r : D.t = 5 * D.r := rfl

/-- The index set of `V″` has `r + 9 m + 1` elements: `r` for `W_j`, `3 m` for the padding and
`6 m + 1` for `W♭`. -/
lemma card_firstFactorIndex : card (FirstFactorIndex j) = D.r + 9 * D.m + 1 := by
  grind [card_sum, card_rowIndex, card_fin, j.2.2]

/-- Twice the sum of the number of determinants in the positive columns at `τ` (`DetIndex j τ`), the
rank of `V″` and `m` is at most `5 b`, with `b = D.b` the size parameter of the weights
`D.liftWeight j`. -/
lemma two_mul_card_detIndex_add_le :
    (2 * (card (DetIndex j τ) + card (FirstFactorIndex j) + D.m) : ℕ) ≤ 5 * D.b := by
  have le_liftWeight :
      card (DetIndex j τ) + card (FirstFactorIndex j) + D.m ≤ D.liftWeight j τ := by
    rw [← card_detIndex_add_firstFactorCharExp j τ, card_firstFactorIndex]
    grind [firstFactorCharExp_eq]
  grw [le_liftWeight]
  grind [liftWeight_le_two_mul_b]

/-- Let `D` be admissible data, `1 ≤ j ≤ m`, `τ` an infinite place and `W_j` the hermitian space
with signs `D.signsW j`. The weight `conjHolomorphicWeight j τ` on the basis of `W_j`, the highest
weight of the lowest `K`-type for the parameter `-D.paramW τ`, is the sum of two staircase weights.
Here `staircaseWeight n s o k γ` takes at a vector `c` the value `γ - N` if `s c = 1` and
`γ + card n + N` if `s c = -1`, with `N` the sum of `k (s c) i` over `o c < i < card n`. In both
weights `o` is the `numbering` of the vectors within each sign by `untwistedDescentPair j`, the data
of the lift from `W_j` to the definite space of rank `r + t`. The first has `n = FirstFactorIndex j`
of cardinality `r + 9 m + 1`, the column counts `colsPlus τ` in sign `+1`, none in sign `-1`, and
`γ = D.liftWeight j τ - firstFactorCharExp j`. The second, `kernelWeight j τ`, has
`n = D.SecondFactorIndex`, the column counts `colsMinus τ` in sign `-1` and `γ = j - ⌊m / 2⌋`. -/
lemma conjHolomorphicWeight_eq_add_kernelWeight {P : Parameters} {D : Data P} (j : D.LiftIndex)
    (τ : D.Φ) :
    conjHolomorphicWeight j τ =
      staircaseWeight (FirstFactorIndex j) (D.signsW j) (untwistedDescentPair j).numbering
          (Pi.single 1 ((untwistedDescentPair j).colsPlus τ))
          (-(firstFactorCharExp j + -D.liftWeight j τ)) +
        kernelWeight j τ := by
  -- By `lowestKType_eq_staircaseWeight` the left side is one staircase weight for
  -- `V_j = I_{r + t}`, whose sum runs up to the rank `r + t = 6 r`. The sums on the right stop at
  -- the ranks of `V″` and `V°`; the missing terms vanish.
  ext c
  set O : DescentPair D.E D.RowIndex (D.RowIndex ⊕ Fin D.t) := untwistedDescentPair j with hO
  have card_eq : card (D.RowIndex ⊕ Fin D.t) = 6 * D.r := by
    grind [card_rowIndex_sum_fin, t_eq_five_mul_r]
  have eq_staircaseWeight : conjHolomorphicWeight j τ c =
      staircaseWeight (D.RowIndex ⊕ Fin D.t) (D.signsW j) O.numbering
        (fun η : ℤˣ ↦ if η = 1 then O.colsPlus τ else O.colsMinus τ)
        (-((card (D.RowIndex ⊕ Fin D.t) / 2 : ℕ) + -D.liftWeight j τ)) c :=
    (D.fitsParams_descentPair .one j).lowestKType_eq_staircaseWeight τ c
  rw [eq_staircaseWeight, Pi.add_apply]
  obtain pos | neg := units_eq_one_or (D.signsW j c)
  · have cols_zero (x : ℕ) (hx : card (FirstFactorIndex j) ≤ x) : O.colsPlus τ x = 0 := by
      grind [descentPair, card_firstFactorIndex j]
    have h_sum : ∑ x ∈ .Ioo (O.numbering c) (card (FirstFactorIndex j)), (O.colsPlus τ x : ℤ) =
        ∑ x ∈ .Ioo (O.numbering c) (6 * D.r), (O.colsPlus τ x : ℤ) :=
      Finset.sum_subset (Finset.Ioo_subset_Ioo_right (by grind [card_firstFactorIndex j]))
        (by grind)
    simp only [staircaseWeight_of_eq_one pos, kernelWeight_of_eq_one j τ pos,
      Pi.single_eq_same, ite_true, h_sum, card_eq]
    grind [firstFactorCharExp_eq]
  · have card_small : card D.SecondFactorIndex = D.t - 9 * D.m - 1 := by
      grind [card_sum, card_fin, card_rowIndex]
    have cols_zero (x : ℕ) (hx : card D.SecondFactorIndex ≤ x) : O.colsMinus τ x = 0 := by
      grind [descentPair]
    have h_sum : ∑ x ∈ .Ioo (O.numbering c) (card D.SecondFactorIndex), (O.colsMinus τ x : ℤ) =
        ∑ x ∈ .Ioo (O.numbering c) (6 * D.r), (O.colsMinus τ x : ℤ) :=
      Finset.sum_subset (Finset.Ioo_subset_Ioo_right (by grind)) (by grind)
    simp only [staircaseWeight_of_eq_neg_one neg, kernelWeight_of_eq_neg_one j τ neg, ← hO, h_sum,
      Pi.single_eq_of_ne (units_ne_neg_self 1).symm, ite_eq_right (units_ne_neg_self 1).symm,
      card_eq, Pi.zero_apply, Finset.sum_const]
    grind [card_firstFactorIndex j, firstFactorCharExp_eq]

/-- At a basis vector `c` of `W_j` of sign `+1`, the weight `conjHolomorphicWeight j τ` is the
integer `κ_j - firstFactorCharExp j + j - ⌊m / 2⌋` minus the number of columns of the partition `μ⁺`
whose height `x` lies strictly between the number of `c` and the cardinality `r + 9 m + 1` of
`FirstFactorIndex j`. Here `(untwistedDescentPair j).colsPlus τ x` counts the columns of `μ⁺` of
height `x`, `κ_j = D.liftWeight j τ`, and all subtractions are in `ℤ`. -/
lemma conjHolomorphicWeight_of_eq_one {c : D.RowIndex} (hc : D.signsW j c = 1) :
    conjHolomorphicWeight j τ c = D.liftWeight j τ - firstFactorCharExp j + (j - D.m / 2) -
      ∑ x ∈ .Ioo ((untwistedDescentPair j).numbering c) (card (FirstFactorIndex j)),
        ((untwistedDescentPair j).colsPlus τ x : ℤ) := by
  rw [conjHolomorphicWeight_eq_add_kernelWeight, Pi.add_apply, staircaseWeight_of_eq_one hc,
    kernelWeight_of_eq_one j τ hc, Pi.single_eq_same]
  ring

/-- At a basis vector `c` of `W_j` of sign `−1`, the weight `conjHolomorphicWeight j τ c` equals
`kernelWeight j τ c` plus `D.liftWeight j τ - firstFactorCharExp j + card (FirstFactorIndex j)`, an
amount that does not depend on `c`. -/
lemma conjHolomorphicWeight_of_eq_neg_one {c : D.RowIndex} (hc : D.signsW j c = -1) :
    conjHolomorphicWeight j τ c =
      D.liftWeight j τ - firstFactorCharExp j + card (FirstFactorIndex j) + kernelWeight j τ c := by
  rw [conjHolomorphicWeight_eq_add_kernelWeight, Pi.add_apply, staircaseWeight_of_eq_neg_one hc]
  simp [sub_eq_add_neg, add_comm]

/-- At a basis vector `c` of `W_j` of sign `−1` in `D.signsW j`, consider the sum of
`(untwistedDescentPair j).colsMinus τ x`, the number of columns of height `x` of `μ⁻`. The sum runs
over `x` strictly between `(untwistedDescentPair j).numbering c` and the cardinality of
`SecondFactorIndex`. It is at least `300 * nStar D`. -/
lemma mul_nStar_le_sum_colsMinus {c : D.RowIndex} (hc : D.signsW j c = -1) :
    D.holomorphicKernelGap ≤ ∑ x ∈ .Ioo ((untwistedDescentPair j).numbering c) (card D.SecondFactorIndex),
      (untwistedDescentPair j).colsMinus τ x := by
  calc D.holomorphicKernelGap ≤ (untwistedDescentPair j).colsMinus τ (D.m - j) := by
        grind [descentPair, D.mul_nStar_add_t_le_halfGap]
    _ ≤ _ := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) <| by
        grind [descentPair, signsW, units_ne_neg_self, card_sum, card_fin]

/-- The entries of the weight `conjHolomorphicWeight j τ` are at most `5 b` in modulus, with
`b = D.b`. -/
lemma abs_conjHolomorphicWeight_le (c : D.RowIndex) :
    |(conjHolomorphicWeight j τ c : ℝ)| ≤ 5 * D.b := by
  -- The weight exceeds a bound for the parameter by at most the rank `r`.
  have param_le (a : D.RowIndex) : |(-D.paramW τ) a| ≤ (2 * D.liftWeight (D.m + 1) τ : ℕ) := by
    grind [Pi.neg_apply, paramW, targetParameter_eq]
  have liftWeight_le : D.liftWeight (D.m + 1) τ ≤ 2 * D.b :=
    D.liftWeight_le_two_mul_b (by grind) τ
  grw [← cast_abs, abs_lowestKType_le (D.hasGap_paramW _ τ).neg param_le, card_rowIndex]
  push_cast
  linarith [D.two_mul_r_le_b]

/-- For `1 ≤ j ≤ m` and an infinite place `τ`, the weight `kernelWeight j τ` on the basis of `W_j`
is `K`-dominant for the order `orderW j`. That is, on basis vectors of one sign `D.signsW j`, it
decreases weakly along this order. -/
lemma isKDominant_kernelWeight : IsKDominant (D.signsW j) (orderW j) (kernelWeight j τ) := by
  -- The weight is constant on positive vectors. On negative vectors it is a constant plus a
  -- staircase sum, which decreases as its starting point grows.
  intro a b h_sign h_order
  obtain pos | neg := units_eq_one_or (D.signsW j b)
  · rw [kernelWeight_of_eq_one j τ pos, kernelWeight_of_eq_one j τ (h_sign.trans pos)]
  · have numbering_lt :
        (untwistedDescentPair j).numbering a < (untwistedDescentPair j).numbering b := by
      simpa [orderW, neg, h_sign.trans neg] using h_order
    rw [kernelWeight_of_eq_neg_one j τ neg, kernelWeight_of_eq_neg_one j τ (h_sign.trans neg)]
    gcongr

/-- Let `1 ≤ j ≤ m`, let `τ` be an infinite place and `D.signsW j` the signs of the basis vectors of
the hermitian space `W_j`. The weight `conjHolomorphicWeight j τ` is `K`-dominant for the order
`orderW j`, which lists the basis vectors by decreasing `D.basisNumber` within each sign: it
decreases weakly along this order on vectors of one sign. -/
lemma isKDominant_conjHolomorphicWeight {P : Parameters} {D : Data P} (j : D.LiftIndex) (τ : D.Φ) :
    IsKDominant (D.signsW j) (orderW j) (conjHolomorphicWeight j τ) := by
  -- On positive vectors the weight is a constant minus a staircase sum; on negative vectors it is
  -- a constant plus the kernel weight.
  intro a b h_sign h_order
  show conjHolomorphicWeight j τ b ≤ conjHolomorphicWeight j τ a
  obtain pos | neg := units_eq_one_or (D.signsW j b)
  · have numbering_lt :
        (untwistedDescentPair j).numbering b < (untwistedDescentPair j).numbering a := by
      simpa [orderW, pos, h_sign.trans pos] using h_order
    rw [conjHolomorphicWeight_of_eq_one j τ pos,
      conjHolomorphicWeight_of_eq_one j τ (h_sign.trans pos)]
    gcongr
  · rw [conjHolomorphicWeight_of_eq_neg_one j τ neg,
      conjHolomorphicWeight_of_eq_neg_one j τ (h_sign.trans neg)]
    gcongr
    exact isKDominant_kernelWeight j τ a b h_sign h_order

/-- Every entry of the weight `kernelWeight j τ` at an index of sign `-1` in `D.signsW j` exceeds
every entry at an index of sign `+1` by at least `300 * nStar D`. -/
lemma hasHolGap_kernelWeight : HasHolGap (D.signsW j) (kernelWeight j τ) D.holomorphicKernelGap := by
  intro a b pos neg
  have sum_ge : (D.holomorphicKernelGap : ℤ) ≤ ∑ x ∈ .Ioo ((untwistedDescentPair j).numbering b)
      (card D.SecondFactorIndex), ((untwistedDescentPair j).colsMinus τ x : ℤ) :=
    mod_cast mul_nStar_le_sum_colsMinus j τ neg
  rw [kernelWeight_of_eq_one j τ pos, kernelWeight_of_eq_neg_one j τ neg]
  omega

/-- Every entry of the weight `conjHolomorphicWeight j τ` at a vector of sign `-1` exceeds every
entry at a vector of sign `+1` by at least `300 n_*`. Here `n_* = nStar D = 2 f t ^ 3`, with
`f = D.f` the number of infinite places of `D.E` and `t = D.t = 5 r` for the rank `r` of `W_j`. -/
lemma hasHolGap_conjHolomorphicWeight {P : Parameters} {D : Data P} (j : D.LiftIndex) (τ : D.Φ) :
    HasHolGap (D.signsW j) (conjHolomorphicWeight j τ) D.holomorphicKernelGap := by
  -- `conjHolomorphicWeight - kernelWeight` is larger at negative than at positive vectors.
  intro a b pos neg
  have kernel_gap : kernelWeight j τ a + D.holomorphicKernelGap ≤ kernelWeight j τ b :=
    hasHolGap_kernelWeight j τ a b pos neg
  have sum_nonneg : 0 ≤ ∑ x ∈ .Ioo ((untwistedDescentPair j).numbering a)
      (card (FirstFactorIndex j)), ((untwistedDescentPair j).colsPlus τ x : ℤ) := by positivity
  rw [conjHolomorphicWeight_of_eq_one j τ pos, conjHolomorphicWeight_of_eq_neg_one j τ neg]
  rw [kernelWeight_of_eq_one j τ pos] at kernel_gap
  omega

variable {j}

/-- The order `orderW j` on the basis of `W_j` has distinct values and puts every vector of sign
`+1` before every vector of sign `−1` (`IsPosFirstOrder`). -/
lemma isPosFirstOrder_orderW : IsPosFirstOrder (D.signsW j) (orderW j) := by
  grind [IsPosFirstOrder, Function.Injective, D.basisNumber.injective, orderW, descentPair,
    units_ne_neg_self]

/-- If two basis vectors of W_j have the same sign under `New.Data.signsW` and the first comes
before the second in `New.Data.orderW`, then the doubled row parameter `New.Data.paramW` at τ is
smaller at the first. -/
lemma paramW_lt_of_orderW_lt (a b : D.RowIndex) (h_sign : D.signsW j a = D.signsW j b)
    (h_order : orderW j a < orderW j b) : D.paramW τ a < D.paramW τ b := by
  -- The parameter decreases strictly in `D.basisNumber`, and so does `orderW` on vectors of one
  -- sign.
  have number_lt : D.basisNumber b < D.basisNumber a := by grind [orderW, descentPair]
  rwa [paramW_lt_iff]

end SeparationWeights

/-!
## Places of the modulus of a twist and tameness of twisted characters

For a twist `ϑ` and `c ≠ 0`, the modulus `D.twistModulus ϑ c` is the `c`-th power of the product of
the chosen places (`New.Data.IsChosen`) times the product of the places in `ϑ.Q`.
-/

section TwistTameness

variable {P : Parameters} {D : Data P}

/-- Let `j : D.LiftIndex`, that is `1 ≤ j ≤ m`, let `c ≠ 0` and let `ϑ` be a twist, ramified exactly
on the set of places `ϑ.Q`. The modulus `D.twistModulus ϑ c` is the `c`-th power of the product of
the chosen places times the product of the places in `ϑ.Q`. The character `twistedChiMPow ϑ j` =
χ^j·ϑ, with χ = `D.chiM` of tame part ω = `D.chiMLocal`, has weight 0 and ramifies exactly at the
places dividing this modulus, with the character ∏_w ω_w^j ϑ_w of the residue ring. -/
lemma isTameFor_twistedChiMPow {c : ℕ} [NeZero c] (j : D.LiftIndex) (ϑ : D.Twist) :
    Exchange.IsTameFor (D.twistModulus ϑ c) (twistedChiMPow ϑ j) 0
      (Modulus.charOfTamePart (D.twistModulus ϑ c) (D.liftTamePart ϑ j)) := by
  -- the tame part is `D.chiMLocal ^ j * ϑ.tamePart`, and `D.chiMLocal ^ j` is non-trivial exactly
  -- at the chosen places
  have h_weight := twistedChiMPow_hasWeight ϑ j
  unfold liftTamePart at h_weight ⊢
  exact isTameFor_of_hasWeight ϑ h_weight
    (chiMLocal_zpow_ne_one_iff_isChosen j (by grind) (by grind))

end TwistTameness

end New.Data

end
