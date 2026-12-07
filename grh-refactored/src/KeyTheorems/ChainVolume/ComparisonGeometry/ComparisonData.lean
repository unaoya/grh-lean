module

public import KeyTheorems.Exchange.DefiniteSpace.CarrierIndices
public import Representations.DiscreteSeries.HarishChandra.BasisOrder
public import AutomorphicTheory.ThetaLift.DiscreteSeries.Holomorphic.KernelSeparationBounds
public import KeyTheorems.Exchange.DefiniteSpace.CarrierCharacters
public import AutomorphicTheory.ThetaLift.Weil.HolomorphicTheta.HolomorphicData
public import Representations.DiscreteSeries.YoungDiagram.Indices.LabelsAndIndexTypes
public import AutomorphicTheory.ThetaLift.Weil.Seesaw
public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair
public import AutomorphicTheory.ThetaFunction.SpaceTheta.VacuumData
public import AutomorphicTheory.ThetaLift.Chains.LiftLawsModuloN
public import AutomorphicTheory.ThetaLift.Chains.LiftCharacters
public import Representations.SchurModule.YoungDiagram.Weights.WeightColumns
public import Representations.DiscreteSeries.YoungDiagram.General.GridParameters
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import GaloisRepresentations.Selmer.GaloisRep.LocalGlobal.HeckeBaseChange
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus
public import Representations.SchurModule.GLn.Branching.IntegralMap
public import AutomorphicTheory.Weil.DualPair.LevelModulus
public import AutomorphicTheory.ThetaLift.Chains.LiftChains
public import Foundations.LinearAlgebra.General.LinearAlgebra.BlockEmbeddings
public import GaloisRepresentations.Existence.Shimura.HeckeTower.HeckeData
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs
public import Representations.FiniteGL.Shintani.LabelCharacters
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.SplitTameCharacters
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.MatrixReduction
public import Foundations.LinearAlgebra.General.LinearAlgebra.TensorChains
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.SquarefreeIdeles
public import AutomorphicTheory.AutomorphicForm.Spaces.GradedLattices
public import AutomorphicTheory.ThetaLift.Chains.AdmissibleTranslateCombinations
public import Representations.UnitaryGroups.Weil.Periods.Grading
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import Foundations.LinearAlgebra.Adelic.Unitary.NegativeSignCounts
public import NumberTheory.ClassField.HeckeCharacter.AlgebraicValues
public import AutomorphicTheory.Weil.DualPair.WeilAction

public import AutomorphicTheory.Weil.YoungDiagram.Grids.GridCentres

/-!
# AdmissibleData for comparison operators

Carrier spaces, determinant counts, and character weights in the comparison constructions.
-/

namespace ChainVolume
open Weil
open ThetaLift
end ChainVolume

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section


open Exchange

open Exchange


open Exchange

noncomputable section

/-! ## Stacked determinants, the trivial modulus, the carrier φ° and the coefficients 𝖺 -/

namespace ThetaLift.Rows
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

end ThetaLift.Rows

/-!
## Moduli, index sets, polynomial and functions of the third exchange

The objects of the third exchange for admissible data `D` (`AdmissibleData`), a tame character `ϑ`
(`AdmissibleData.TameChar`) and an index `j`. The spaces `V″` and `V°` are the standard definite spaces
(all signs `+1`) on the index sets `Exchange.FirstFactorIndex` and `AdmissibleData.SecondFactorIndex`.
-/

namespace UnitaryGroups.Space

open Ideal Matrix Fintype NumberField

/-- The columns of each basis belong to the lattice of its class and its
entries at all complex embeddings obey the short-basis bound. -/
def IsShortBasisFamily
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {K : Subgroup (Gf E n)} (N : ℕ) (B : StdClasses K → GL n E) : Prop :=
  ∀ c : StdClasses K,
    IsIntMatrix (Ô E)
      (((c.out⁻¹).val.val : Matrix n n (𝔸f E)) * (B c).val.map (algebraMap E (𝔸f E))) ∧
    ∀ (φ : E →+* ℂ) (i j : n), ‖φ (B c i j)‖ ≤ shortBasisConst E n N

/-- Construct a short basis for every class in a finite family using the
short-basis theorem for each class. -/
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

/-- The basis for the class `c`, written as rows. -/
def classBasisRows
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {K : Subgroup (Gf E n)} (bases : StdClasses K → GL n E) (c : StdClasses K) :
    Matrix n n E :=
  (bases c).valᵀ

end UnitaryGroups.Space

namespace ClassField.AutChar

/-- `χ.twistedPower j ϑ = χ ^ j * ϑ.toAutChar`. -/
def twistedPower {E : Type} [Field E] [CMType E] {level : ℕ}
    (χ : AutChar E) (j : ℕ) (ϑ : TameChar E level) : AutChar E :=
  χ ^ j * ϑ.toAutChar

/-- A power of a weight-zero character times a weight-zero tame twist still
has weight zero. -/
lemma twistedPower_hasWeight {E : Type} [Field E] [CMType E] {level : ℕ}
    {χ : AutChar E} {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (hχ : χ.HasWeight 0 ψ) (j : ℕ) (ϑ : TameChar E level) :
    (χ.twistedPower j ϑ).HasWeight 0 (ThetaLift.liftTamePart ψ ϑ j) := by
  simpa [twistedPower, ThetaLift.liftTamePart_eq] using (hχ.zpow (j : ℤ)).mul ϑ.hasWeight

end ClassField.AutChar

namespace Exchange

open Matrix MvPolynomial Sum NumberField Rows WeilData

/-- `paddedMinorProd = ∏ τ, (negativeMinor τ ^ negativeExponent τ *
  ∏ k, positiveMinor τ k ^ positiveExponent τ k)` uses padded rows
and the negative and positive columns for the two families of minors. -/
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
the positive columns of the carrier space. -/
def carrierClassMinorProduct
    {E n : Type} [Field E] [CMType E] [Fintype n] {m r : ℕ}
    (rows : NumberField.InfinitePlace E → Fin r → Fin (2 * m) → n) (Y : Matrix n n E) :
    MvPolynomial (NumberField.InfinitePlace E × n × CarrierIndex m) ℂ :=
  pairedDetProd (fun τ r c ↦ X ⟨τ, r, inl c⟩) fun w k ↦
    (Y.map (Φ w)).submatrix (rows w k) id

/-- The product of the two polynomials after including their rows in separate
blocks. -/
def carrierTracePolynomial {Φ n n' a : Type}
    (padded : MvPolynomial (Φ × n × a) ℂ) (paired : MvPolynomial (Φ × n' × a) ℂ) :
    MvPolynomial (Φ × (n ⊕ n') × a) ℂ :=
  renameRowsCols inl id padded * renameRowsCols inr id paired

/-- The indices of the second factor: the original rows and the remaining
padding after the first factor. -/
abbrev SecondFactorIndex (R : Type) (m t r : ℕ) : Type :=
  R ⊕ Fin (t - 9 * m - 1 - r)

/-- The second factor has rank at most the available rank when the original row rank is at
most both the rank used to calculate the padding and the available rank. -/
lemma card_secondFactorIndex_le {R : Type} [Fintype R] {m t r : ℕ}
    (h_rows : Fintype.card R ≤ r) (h_available : Fintype.card R ≤ t) :
    Fintype.card (SecondFactorIndex R m t r) ≤ t := by
  simp only [SecondFactorIndex, Fintype.card_sum, Fintype.card_fin]
  omega

/-- The classes of the second factor at principal level `π ^ 2`. -/
abbrev SecondFactorClasses
    {E : Type} [Field E] [CMType E] (R : Type) [Fintype R] [DecidableEq R]
    (m t r : ℕ) (π : 𝓞 E) : Type :=
  StdClasses (UnitaryGroups.principalLevel (SecondFactorIndex R m t r) (π ^ 2))

/-- A class at principal level `π ^ 2` and, at each infinite place, `extra`
lists of `2 * m` rows in the definite space `FlatIndex m`. -/
abbrev RowChoice {E : Type} [Field E] [CMType E] (m extra : ℕ) (π : 𝓞 E) : Type :=
  StdClasses (UnitaryGroups.principalLevel (FlatIndex m) (π ^ 2)) ×
    (InfinitePlace E → Fin extra → Fin (2 * m) → FlatIndex m)

/-- A rational basis for each class of the definite space `FlatIndex m`
at principal level `π ^ 2`. -/
abbrev ShortRowBases {E : Type} [Field E] [CMType E] (m : ℕ) (π : 𝓞 E) : Type :=
  StdClasses (UnitaryGroups.principalLevel (FlatIndex m) (π ^ 2)) → GL (FlatIndex m) E

/-- A residue matrix together with a class and a selection of rows. -/
abbrev ChoiceIndex {E : Type} [Field E] [CMType E] (R : Type)
    (m j extra : ℕ) (π : 𝓞 E) (modulus : Modulus E) : Type :=
  Matrix (CarrierIndex m) (FirstFactorIndex R m j) modulus.ResidueRing × RowChoice m extra π

/-- The first factor consists of the original rows, `3 * m` padding
indices and `6 * m + 1` definite indices. -/
lemma card_firstFactorIndex {R : Type} [Fintype R] {m j : ℕ} (hj : j ≤ m) :
    Fintype.card (FirstFactorIndex R m j) = Fintype.card R + 9 * m + 1 := by
  simp only [FirstFactorIndex, PadIndex, FlatIndex, Fintype.card_sum, Fintype.card_fin]
  omega

/-- Multiplication by the splitting character shifts the weight of the
carrier by its prescribed exponent and leaves the tame part trivial. -/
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

/-- Column counts of `targetParameterAt k weight halfGap` above the stage cutoff
`(t : ℤ) / 2 - liftWeightAt weight halfGap j`. This abbreviates the corresponding
specialization of `positiveColumnCounts`. -/
abbrev targetPositiveColumnCounts (k t halfGap j weight : ℕ) : ℕ → ℕ :=
  positiveColumnCounts (targetParameterAt k weight halfGap)
    ((t : ℤ) / 2 - liftWeightAt weight halfGap j)

/-- One determinant for each column of every height below `rank`, followed
by the determinants at the extra columns of height `rank`. -/
abbrev DetIndex {rank : ℕ} (columnCount : Fin rank → ℕ) (extra : ℕ) : Type :=
  (Σ h : Fin rank, Fin (columnCount h)) ⊕ Fin extra

/-- The determinant indices for the positive columns at the target parameter.
This abbreviates `DetIndex` at the stage column counts and the extra columns. -/
abbrev targetDetIndex (k t halfGap j weight : ℕ) : Type :=
  DetIndex (fun h : Fin (positiveRankAt k j) ↦ targetPositiveColumnCounts k t halfGap j weight h)
    (halfGap - (t + 1) / 2)

/-- At disjoint level and twist supports, the tame part of the stage lift is
nontrivial exactly in their union. -/
lemma liftTamePart_ne_one_iff_mem_union {E : Type} [Field E] [CMType E] {level : ℕ}
    {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}
    {allowed : Set (FinPlace E)} (j : ℕ) (ϑ : Twist E level)
    (h_support : ∀ w, (ψ ^ (j : ℤ)) w ≠ 1 ↔ w ∈ allowed)
    (h_disjoint : Disjoint allowed (ϑ.Q : Set (FinPlace E))) (w : FinPlace E) :
    ThetaLift.liftTamePart ψ ϑ.toTameChar j w ≠ 1 ↔ w ∈ allowed ∪ (ϑ.Q : Set (FinPlace E)) := by
  have h_twist : ϑ.tamePart w ≠ 1 ↔ w ∈ ϑ.Q :=
    ⟨fun hn ↦ not_not.mp fun hw ↦ hn (ϑ.tamePart_eq_one w hw), ϑ.tamePart_ne_one w⟩
  have h_fixed (hn : (ψ ^ (j : ℤ)) w ≠ 1) : ϑ.tamePart w = 1 :=
    ϑ.tamePart_eq_one w (fun hw ↦ Set.disjoint_left.1 h_disjoint ((h_support w).1 hn) hw)
  rw [ThetaLift.liftTamePart_eq, Pi.mul_apply, Set.mem_union,
    ← h_support w, Finset.mem_coe, ← h_twist]
  by_cases hw : (ψ ^ (j : ℤ)) w = 1
  · simp [hw]
  · simp [h_fixed hw]

/-- A twist of a weight-zero power is tame at a modulus whose support is the
disjoint union of the two residue-character supports. -/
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
  rw [h_places]
  exact liftTamePart_ne_one_iff_mem_union j ϑ h_support h_disjoint w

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

/-- The carrier period of a trace datum against a theta kernel at a target point. -/
def carrierTracePeriod {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] {s : n → ℤˣ}
    (V : Space E n s) (m : ℕ) (b : AutChar E) (M : Modulus E)
    (Ψ : Matrix n (CarrierIndex m) M.ResidueRing → ℂ)
    (P : MvPolynomial (NumberField.InfinitePlace E × n × CarrierIndex m) ℂ)
    (g : G E s) : ℂ :=
  ∫ x : G E (1 ⊕ᵥ -1), ThetaLift.Rows.carrierForm E m x *
    modKernel (signedSpace E (1 ⊕ᵥ -1)) V (WeilData.upsilonU1 ^ m) b M Ψ P x g
      ∂(signedSpace E (1 ⊕ᵥ -1)).quotMeasure

/-- Pad the given hermitian space by `j` negative lines and the remaining
positive lines of the carrier exchange. -/
abbrev padCarrierSpace {E n : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
    [Fintype n] [DecidableEq n]
    {s : n → ℤˣ} (V : Space E n s) (m j : ℕ) :
    Space E (n ⊕ PadIndex m j) (padSigns m j s) :=
  V.sum ((stdSpace E (Fin j)).neg.sum (stdSpace E (Fin (2 * m + (m - j)))))

/-- The trace polynomial of the padded minors and the paired determinants
for the selected class rows. This abbreviation retains their product for the determinant identities. -/
abbrev paddedCarrierTracePolynomial {E R : Type} [Field E] [CMType E]
    [Fintype R] [DecidableEq R] (m j k positive extra : ℕ) (rowAt : ℕ → R)
    (columns : InfinitePlace E → Fin positive → ℕ)
    (rows : InfinitePlace E → Fin extra → Fin (2 * m) → FlatIndex m)
    (Y : Matrix (FlatIndex m) (FlatIndex m) E) :
    MvPolynomial (InfinitePlace E × ((R ⊕ PadIndex m j) ⊕ FlatIndex m) × CarrierIndex m) ℂ :=
  carrierTracePolynomial
    (paddedMinorProd (paddedNegativeRow m j k rowAt)
      (fun h : Fin positive ↦ paddedPositiveRow m j positive rowAt h)
      (fun τ ↦ Fintype.card (DetIndex (columns τ) extra) + Fintype.card (FirstFactorIndex R m j) + m)
      columns)
    (carrierClassMinorProduct (m := m) rows Y)

/-- The trace period at `(g, 1, i.2.1.out)` uses the padded space, the trace of the
residue matrix, and the product of padded minors and paired class determinants. -/
abbrev carrierTracePeriodAtChoice {E R : Type} [Field E] [CMType E] [WeilData E]
    [Fintype R] [DecidableEq R] {s : R → ℤˣ} (V : Space E R s)
    (m j k positive extra : ℕ) (rowAt : ℕ → R) (columns : InfinitePlace E → Fin positive → ℕ)
    (b : AutChar E) (M : Modulus E) {π : 𝓞 E} (bases : ShortRowBases m π)
    (i : ChoiceIndex R m j extra π M) (g : G E s) : ℂ :=
  carrierTracePeriod ((padCarrierSpace V m j).sum (stdSpace E (FlatIndex m))) m b M
    (traceChar i.1)
    (paddedCarrierTracePolynomial m j k positive extra rowAt columns
      i.2.2 (UnitaryGroups.Space.classBasisRows bases i.2.1))
    (G.sum (G.sum (g, 1), i.2.1.out))

end Exchange

/-! ## Determinant count and character exponent at each infinite place -/

open Finset in
/-- The determinant count for the consecutive differences of a decreasing
parameter telescopes above the cutoff. -/
lemma Exchange.card_detIndex_eq_shiftedParameter_sub
    (rank extra : ℕ) (entries : ℕ → ℤ) (cut : ℤ)
    (h_entries : StrictAnti entries) (h_cut : ∀ i < rank, cut ≤ entries i) :
    (Fintype.card (DetIndex (fun i : Fin rank ↦
      (SchurModule.positiveColumnCounts entries cut i)) extra) : ℤ) =
      (entries 0 + 1) - (entries (rank - 1) + (max rank 1 : ℕ)) + extra := by
  let shifted (h : ℕ) : ℤ := entries (h - 1) + (max h 1 : ℕ)
  let columns := SchurModule.positiveColumnCounts entries cut
  have h_diff (i : ℕ) (hi : i ∈ range rank) :
      (columns i : ℤ) = shifted i - shifted (i + 1) := by
    simp only [columns, SchurModule.positiveColumnCounts_apply, shifted, max_eq_left (h_cut i (mem_range.1 hi)), Nat.add_sub_cancel]
    by_cases h_zero : i = 0
    · simp [h_zero]
    · have h_prev : i - 1 < i := by omega
      have := h_entries h_prev
      omega
  have h_card : Fintype.card (DetIndex (fun i : Fin rank ↦ columns i) extra) =
      ∑ i ∈ range rank, columns i + extra := by
    simp [Finset.sum_range]
  have h_telescopes :
      (Fintype.card (DetIndex (fun i : Fin rank ↦ columns i) extra) : ℤ) =
        shifted 0 - shifted rank + extra := by
    simp only [h_card, Nat.cast_add, Nat.cast_sum]
    rw [sum_congr rfl h_diff, sum_range_sub']
  exact h_telescopes

/-- The telescoped target parameter gives the number of determinants and the
complementary exponent in the first-factor character. -/
lemma Exchange.card_detIndex_add_firstFactorCharExp_eq_liftWeightAt
    {k t gap j weight : ℕ} (hk : 0 < k) (hj : 0 < j) (h_even : Even k)
    (h_gap : k + t + 1 ≤ gap) :
    let p := positiveRankAt k j
    let cols (h : ℕ) := (SchurModule.positiveColumnCounts (targetParameterAt k weight gap)
      ((t : ℤ) / 2 - liftWeightAt weight gap j) h)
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
    let cols (h : ℕ) := (SchurModule.positiveColumnCounts (targetParameterAt k weight halfGap)
      ((t : ℤ) / 2 - liftWeightAt weight halfGap j) h)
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
lemma Exchange.card_detIndex_of_positiveColumnCounts_add_firstFactorIndex_add_le_liftWeightAt
    (R : Type) [Fintype R] {k t gap j m weight : ℕ}
    (hk : 0 < k) (hj : 0 < j) (hjm : j ≤ m) (h_even : Even k)
    (h_gap : k + t + 1 ≤ gap)
    (h_rank : 2 * (Fintype.card R + 10 * m + 1 - j) + 1 ≤ t + k) :
    let p := positiveRankAt k j
    let cols (h : ℕ) := (SchurModule.positiveColumnCounts (targetParameterAt k weight gap)
      ((t : ℤ) / 2 - liftWeightAt weight gap j) h)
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

/-- The first-factor splitting exponent minus the lift weight is the negative determinant count. -/
lemma Exchange.firstFactorCharExp_sub_liftWeightAt_eq_neg_card_detIndex
    {k t halfGap j weight : ℕ} (hk : 0 < k) (hj : 0 < j) (h_even : Even k)
    (h_gap : k + t + 1 ≤ halfGap) :
    let p := positiveRankAt k j
    let cols (h : ℕ) := (SchurModule.positiveColumnCounts (targetParameterAt k weight halfGap)
      ((t : ℤ) / 2 - liftWeightAt weight halfGap j) h)
    (firstFactorCharExp t k j : ℤ) - liftWeightAt weight halfGap j =
      -(Fintype.card (DetIndex (fun h : Fin p ↦ cols h) (halfGap - (t + 1) / 2)) : ℤ) := by
  intro p cols
  have h_count :
      Fintype.card (DetIndex (fun h : Fin p ↦ cols h) (halfGap - (t + 1) / 2)) +
        firstFactorCharExp t k j = liftWeightAt weight halfGap j :=
    Exchange.card_detIndex_add_firstFactorCharExp_eq_liftWeightAt hk hj h_even h_gap
  omega

/-- The chosen cut gives a lower bound on the number of negative columns at the cut height. -/
lemma Exchange.lowerBound_negativeColumns_at_targetCut
    {k r t m j weight halfGap bound : ℕ}
    (hk : 0 < k) (hj : 0 < j) (hjm : j ≤ m) (hr : r + 1 = k + m)
    (ht : 0 < t) (h_gap : bound + t ≤ halfGap) :
    bound ≤
      (SchurModule.negativeColumnCounts (targetParameterAt k weight halfGap)
        (-(liftWeightAt weight halfGap j : ℤ) - (t : ℤ) / 2) r (m - j)) := by
  let i := r - (m - j)
  have h_columns :
      SchurModule.negativeColumnCounts (targetParameterAt k weight halfGap)
        (-(liftWeightAt weight halfGap j : ℤ) - (t : ℤ) / 2) r (m - j) =
      ((targetParameterAt k weight halfGap (i - 1) ⊓
        (-(liftWeightAt weight halfGap j : ℤ) - (t : ℤ) / 2)) -
        targetParameterAt k weight halfGap i - 1).toNat :=
    SchurModule.negativeColumnCounts_apply ..
  rw [h_columns]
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
    have hc_mem : c ∈ S := by simp [S, hc]
    have h_subset : T ⊆ S.erase c := by
      intro a ha
      simp only [T, mem_filter, mem_univ, true_and] at ha
      refine mem_erase.2 ⟨?_, by simp [S, ha.1.trans hc]⟩
      rintro rfl
      exact (lt_irrefl _ ha.2)
    have h_card := Finset.card_le_card h_subset
    rw [Finset.card_erase_of_mem hc_mem] at h_card
    have h_strict : T.card < S.card :=
      h_card.trans_lt (Nat.sub_lt (Finset.card_pos.2 ⟨c, hc_mem⟩) Nat.one_pos)
    exact h_strict
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Ioo.2 ⟨h_number, h_upper⟩)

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
  have h_order : (above a).card < (above b).card ↔ val b < val a := by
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
  exact h_order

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

section SeparationWeights

open Fintype Int

/-- The staircase weight at a column `c` of sign `s c = 1`. The staircase has `k η i` minors of
size `i` and sign `η`, the number `o c` is the place of `c` among the columns of its sign, and `γ`
is the shift. The weight is `γ` minus the number of minors of sign `+1` and size `i < card n` that
contain `c`, those with `o c < i`. -/
lemma _root_.ChainVolume.staircaseWeight_of_eq_one {n r : Type} [Fintype n] {s : r → ℤˣ} {o : r → ℕ}
    {k : ℤˣ → ℕ → ℕ} {γ : ℤ} {c : r} (hc : s c = 1) :
    staircaseWeight n s o k γ c = γ - ∑ i ∈ .Ioo (o c) (card n), (k 1 i : ℤ) := by
  simp [hc, staircaseWeight, vacuumWeight]

/-- The staircase weight at a column `c` of sign `s c = -1`. The staircase has `k η i` minors of
size `i` and sign `η`, the number `o c` is the place of `c` among the columns of its sign, and `γ`
is the shift. The weight is `γ + card n` plus the number of minors of sign `-1` and size
`i < card n` that contain `c`, those with `o c < i`. -/
lemma _root_.ChainVolume.staircaseWeight_of_eq_neg_one {n r : Type} [Fintype n] {s : r → ℤˣ} {o : r → ℕ}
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
    rw [ChainVolume.staircaseWeight_of_eq_one h_pos, ChainVolume.staircaseWeight_of_eq_one (h_sign.trans h_pos)]
    gcongr
  · have h_numbers : o a < o b := by
      simpa [positiveFirstOrder, h_neg, h_sign.trans h_neg] using h_order
    rw [ChainVolume.staircaseWeight_of_eq_neg_one h_neg, ChainVolume.staircaseWeight_of_eq_neg_one (h_sign.trans h_neg)]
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
  rw [ChainVolume.staircaseWeight_of_eq_one ha, ChainVolume.staircaseWeight_of_eq_neg_one hb]
  omega

/-- A lower bound for the last negative column count gives the holomorphic gap of its staircase weight. -/
lemma _root_.ThetaLift.DescentPair.FitsParams.hasHolGap_staircaseWeight_of_colsMinus_ge
    {E I n N : Type} [Field E] [CMType E] [WeilData E]
    [Fintype I] [DecidableEq I] [Fintype n] [DecidableEq n] [Fintype N]
    {O : DescentPair E I n} {l : NumberField.InfinitePlace E → I → ℤ}
    (h_fit : O.FitsParams l) (τ : NumberField.InfinitePlace E) (γ : ℤ) {bound : ℕ}
    (h_cols : bound ≤ O.colsMinus τ (negCount O.signs))
    (h_upper : negCount O.signs < Fintype.card N) :
    HasHolGap O.signs
      (staircaseWeight N O.signs O.numbering (Pi.single (-1) (O.colsMinus τ)) γ) bound := by
  refine ThetaLift.hasHolGap_staircaseWeight_of_neg_columns O.signs O.numbering _ γ bound fun b hb ↦ ?_
  simpa only [Pi.single_eq_same] using h_cols.trans (h_fit.colsMinus_negCount_le_sum τ hb h_upper)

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
    simp only [Pi.add_apply, ChainVolume.staircaseWeight_of_eq_one h_pos, Pi.single_eq_same,
      Pi.single_eq_of_ne (units_ne_neg_self 1), Pi.zero_apply, Nat.cast_zero, Finset.sum_const_zero,
      sub_zero, ite_true, ← h_sum _ _ hN h_plus]
    ring
  · have hN : card nMinus ≤ card n := by omega
    simp only [Pi.add_apply, ChainVolume.staircaseWeight_of_eq_neg_one h_neg, Pi.single_eq_same,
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
is at least the lower bound for the last negative column count. -/
lemma _root_.Exchange.hasHolGap_lowestKType_of_colsMinus_ge
    {E R : Type} [Field E] [CMType E] [WeilData E] [Fintype R] [DecidableEq R]
    {m t r k j bound : ℕ} {O : DescentPair E R (R ⊕ Fin t)}
    {param : NumberField.InfinitePlace E → R → ℤ}
    (h_fit : O.FitsParams param) (τ : NumberField.InfinitePlace E)
    (hR : card R = r) (hjm : j ≤ m) (hm : Even m)
    (hr : r + 1 = k + m) (h_size : r + 9 * m + 1 ≤ t)
    (h_upper : negCount O.signs < card (SecondFactorIndex R m t r))
    (h_cols : bound ≤ O.colsMinus τ (negCount O.signs))
    (h_plus : ∀ h, r + 9 * m + 1 ≤ h → O.colsPlus τ h = 0)
    (h_minus : ∀ h, t - 9 * m - 1 ≤ h → O.colsMinus τ h = 0) :
    HasHolGap O.signs (toHCParam O.signs (-param τ)).lowestKType bound := by
  have h_pos := ThetaLift.hasHolGap_staircaseWeight_of_neg_columns
    (n := FirstFactorIndex R m j) O.signs O.numbering (Pi.single 1 (O.colsPlus τ))
    (-(firstFactorCharExp t k j + O.weight τ)) 0 fun _ _ ↦ Nat.zero_le _
  have h_neg := h_fit.hasHolGap_staircaseWeight_of_colsMinus_ge τ (N := SecondFactorIndex R m t r)
    (-(m / 2 - j)) h_cols h_upper
  rw [Exchange.lowestKType_eq_add_staircaseWeight_of_factorRanks (k := k) h_fit τ hR hjm hm hr h_size h_plus h_minus]
  simpa only [zero_add] using h_pos.add h_neg

end SeparationWeights

end
