module

public import Lib.Weil.Seesaw
public import New.ThetaLift.AuxiliaryPair
public import New.YoungDiagram.Parameters
public import New.ThetaFunction.Vacuum.IntegralVacuum
public import New.YoungDiagram.LiftIndicesAndLabels
public import New.ThetaLift.LiftLawsModuloN
public import New.NumberTheory.Fields.SplitLevel.Residues
public import New.YoungDiagram.LiftRanks
public import New.AutomorphicForm.Levels.SourceLevel
public import New.AutomorphicForm.SourceForms
public import New.NumberTheory.Fields.SplitLevel.ScalarFinAtPlace
public import New.ThetaLift.ColumnLiftData
public import Lib.ClassField.Avatar.HeckeBaseChange
public import Lib.ClassField.HeckeCharacter.TameModulus
public import Lib.GLn.Branching.IntegralMap
public import Lib.Weil.DualPair.LevelModulus
public import New.AutomorphicForm.Levels.ChosenLevel
public import New.NumberTheory.Fields.ChosenPlaces.ChosenResidueGroupOrders
public import New.Setting.ResidueCharacterOrder
public import New.NumberTheory.Fields.SplitLevel.SplitPrimeValuations
public import New.ThetaLift.LiftChains
public import Lib.General.LinearAlgebra.BlockEmbeddings
public import Lib.Shimura.HeckeTower.HeckeData
public import Lib.Weil.CompactLift.ThetaKernelDefs
public import New.NumberTheory.Fields.FieldSizes.ArithmeticScaleBounds
public import New.Setting.ScaleAndTowerBounds
public import New.NumberTheory.Fields.LiftWeightsLevelsAndTwists
public import New.NumberTheory.Fields.ChosenPlaces.ChosenPlaceFamily
public import Lib.LocalGL.Shintani.LabelCharacters
public import New.NumberTheory.Fields.SplitLevel.MatrixReduction
public import Lib.ClassField.HeckeCharacter.SplitTameCharacters
public import Lib.General.LinearAlgebra.TensorChains
public import New.YoungDiagram.Weights
public import New.NumberTheory.Fields.SplitLevel.SquarefreeIdeles
public import New.Lattice.GradedLattices
public import New.ThetaLift.AdmissibleTranslateCombinations
public import Lib.Weil.Periods.Grading
public import Lib.Adelic.AutomorphicForms.PAdicGauge
public import Lib.Adelic.Unitary.NegativeSignCounts
public import Lib.ClassField.HeckeCharacter.AlgebraicValues
public import Lib.Weil.DualPair.WeilAction
public import New.AutomorphicForm.Forms -- shake: keep
public import New.AutomorphicForm.Levels.TwistLevels
public import New.NumberTheory.Fields.ChosenPlaces.ChosenPlaceIdeal

/-!
# Row data for chains and descent pairs

The descent pair records the two signs and their columns. The row data define the kernels and translations at each stage of the chain.
-/

@[expose] public section

noncomputable section

namespace New.Data

open Ideal Seesaw

variable {P : Parameters} (D : Data P) (ϑ : D.TameChar) (j : ℕ) {s : D.RowIndex → ℤˣ}
  (V : Space D.E D.RowIndex s) {w : FinPlace D.E}

/-- The j-th descent pair (`New.DescentPair`) for ϑ: W = W_j of rank r, V = I_{r+t}, the character
μ_j⁰ϑ of weight −w_j, and the places `New.Data.levelPlaces`. The basis vectors of sign + are
numbered by `New.Data.basisNumber`, those of sign − in the reverse order. Let ς_τ denote the target
parameter `New.Data.targetParameter`. The column count `colsPlus` at height i (the bound variable
`gap` below) is the positive part of ς_τ(i − 1) − max(ς_τ(i), (t − 1)/2 − w_j(τ)) − 1. The column
count `colsMinus` at height i is the positive part of
min(ς_τ(r − i − 1), −w_j(τ) − (t − 1)/2) − ς_τ(r − i) − 1. -/
def descentPair : DescentPair D.E D.RowIndex (D.RowIndex ⊕ Fin D.t) where
  toLevelPlaces := D.levelPlaces ϑ
  signs := D.signsW j
  W := D.spaceW j
  incl := Function.Embedding.inl
  numbering c := if D.signsW j c = 1 then D.basisNumber c else D.r - 1 - D.basisNumber c
  colsPlus τ gap := (D.targetParameter τ (gap - 1) - D.targetParameter τ gap ⊔
    (D.t / 2 - D.liftWeight j τ) - 1).toNat
  colsMinus τ gap :=
      (D.targetParameter τ (D.r - gap - 1) ⊓ (-D.liftWeight j τ - D.t / 2) - D.targetParameter τ
        (D.r - gap) - 1).toNat
  u1Char := D.liftChar ϑ j
  weight := (-D.liftWeight j ·)
  tamePart := D.liftTamePart ϑ j
  hasWeight := D.hasWeight_liftChar
  -- Off the chosen places and `ϑ.Q` both factors of `D.liftTamePart ϑ j w` are trivial.
  tame_eq_one := by simp_all [liftTamePart, levelPlaces, ϑ.tamePart_eq_one, range_chosenPlace]
  rank_lt := by simp [D.t_odd.pos]

end New.Data

namespace New.Data

section ChainData

open stdLevel

variable {P : Parameters} {D : Data P} (ϑ : D.TameChar) (j : ℕ)

/-- The inclusion of the basis index set of Y_j in that of Y_{j+1} as the first summand. -/
abbrev inclY : D.Y j ↪ D.Y (j + 1) := Function.Embedding.inl

/-- At a place w of the modulus Q of ϑ the character `D.liftTamePart ϑ j w` = ω_w^j ψ_w equals the
tame part ψ_w = `ϑ.tamePart w` of ϑ, since w is not chosen and ω = `D.chiMLocal` is trivial at such
places. -/
lemma liftTamePart_eq_of_mem_Q (w : ϑ.Q) : D.liftTamePart ϑ j w = ϑ.tamePart w := by
  simp [liftTamePart, IsChosen, (D.normQ_mem_and_notMem_of_mem_Q ϑ (.inl w.prop)).right.left]

/-- The group ∏_w GL(Y_j mod w) of families of invertible matrices indexed by the basis of Y_j, one
over the residue field of each level place w: the chosen places (the left summand of the index set)
and the places of the modulus Q of ϑ (the right summand). The reductions of an integral point of
U(Y_j) at the level places form such a family. -/
abbrev LevelReductionsY : Type :=
  ∀ x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex,
    GL (D.Y j) (ResField ((D.levelPlaces ϑ).placeAt x))

/-- The datum `Υ_{j+1}` on `Hom(Y_j, Y_{j+1})`: at the level places (the chosen places and those of
`ϑ.Q`) it is the indicator function of the inclusion matrix modulo their product, and at the other
finite places it is the vacuum (`New.vacuumDatum`). -/
def pointDatumY : ((D.spaceY j).hom (D.spaceY (j + 1))).finitePart :=
  delta% vacuumDatum (D.spaceY j) (D.spaceY (j + 1)) (D.twistModulus ϑ 1)
    (Pi.single (inclMatrix (D.twistModulus ϑ 1).ResidueRing (D.inclY j)) 1)

/-- The Weil representation of U(Y_j) × U(Y_{j+1}) on data on Hom(Y_j, Y_{j+1}), with splitting
characters νυ^⌊n/2⌋ for the two ranks n, ν = μ⁰_{j+1}ϑ^{j+1}. -/
abbrev thetaKernelY :
    ThetaKernel (𝒮 ((D.spaceY j).hom (D.spaceY (j + 1)))) (D.spaceY j) (D.spaceY (j + 1)) :=
  pairThetaKer (D.spaceY j) (D.spaceY (j + 1)) (rankTwist (D.chainChar ϑ (j + 1)) (D.Y j))
    (rankTwist (D.chainChar ϑ (j + 1)) (D.Y (j + 1)))

/-- The tame part of the character μ⁰_{j+1}ϑ^{j+1} of lift j + 1, a family of characters of the
residue fields. -/
abbrev chainTamePart : (w : New.FinPlace D.E) → MulChar (ResField w) ℂ :=
  D.liftTamePart (TameChar.pow ϑ (j + 1)) (j + 1)

/-- Let `k`, `k'` be integral finite points of `U(Y_j)`, `U(Y_{j+1})` with reductions `g`, `g'` at
the level places. Assume `g' ι = ι g` at each of them, where `ι = inclMatrix _ (D.inclY j)` is the
matrix of the inclusion `Y_j → Y_{j+1}`, so that `g' ι` is the submatrix of the columns of `g'`
indexed by `Y_j`. Then in the Weil representation `New.Data.thetaKernelY` the pair `(k, k')`
multiplies the datum `New.Data.pointDatumY` by the product over the level places of
`ψ (det g') / ψ (det g)`, for `ψ` the tame character `New.Data.chainTamePart`. -/
lemma thetaKernelY_omega_pointDatumY_eq_smul {k : stdLevel D.E (D.Y j)}
    {k' : stdLevel D.E (D.Y (j + 1))} {g : LevelReductionsY ϑ j} {g' : LevelReductionsY ϑ (j + 1)}
    (hk : reduceFamily (D.levelPlaces ϑ).placeAt k = g)
    (hk' : reduceFamily (D.levelPlaces ϑ).placeAt k' = g')
    (h_incl : ∀ x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex,
      (g' x).val.submatrix id (D.inclY j) =
        inclMatrix (ResField ((D.levelPlaces ϑ).placeAt x)) (D.inclY j) * (g x).val) :
    (thetaKernelY ϑ j).ω ((1, k), 1, k') (pointDatumY ϑ j) =
      (∏ x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex,
          chainTamePart ϑ j ((D.levelPlaces ϑ).placeAt x) (g' x).val.det /
            chainTamePart ϑ j ((D.levelPlaces ϑ).placeAt x) (g x).val.det) •
        pointDatumY ϑ j := by
  subst hk hk'
  let 𝔪 : Modulus D.E := D.twistModulus ϑ 1
  -- `(k, k')` fixes the inclusion matrix modulo `𝔪`: check it at each place.
  have h_fixes :
      inclMatrix 𝔪.ResidueRing (D.inclY j) =
        (𝔪.reductionGL k')⁻¹.val * inclMatrix 𝔪.ResidueRing (D.inclY j) *
          (𝔪.reductionGL k).val := by
    refine (Modulus.matrix_eq_iff_map_modulusResidue_eq (𝔪 := D.twistModulus ϑ 1)
      (D.levelPlaces ϑ).apart.injective (D.levelPlaces ϑ).ideal_levelModulus_one).2 fun x ↦ ?_
    let w : New.FinPlace D.E := (D.levelPlaces ϑ).placeAt x
    have h_comm :
        inclMatrix (ResField w) (D.inclY j) * (stdLevel.reduceAt w k).val =
          (stdLevel.reduceAt w k').val * inclMatrix (ResField w) (D.inclY j) := by
      rw [mul_inclMatrix]
      exact (h_incl x).symm
    have h_place : inclMatrix (ResField w) (D.inclY j) = (stdLevel.reduceAt w k'⁻¹).val *
        (inclMatrix (ResField w) (D.inclY j) * (stdLevel.reduceAt w k).val) := by
      simp [h_comm]
    simpa [𝔪, ← map_inv, map_inclMatrix, Matrix.mul_assoc] using h_place
  have h_datum :
      (pointDatumY ϑ j : 𝒮 ((D.spaceY j).hom (D.spaceY (j + 1)))) =
        modDatum (D.spaceY j) (D.spaceY (j + 1)) 𝔪
          (Pi.single (inclMatrix 𝔪.ResidueRing (D.inclY j)) 1) Fock.vacVector :=
    (modDatum_vacVector (D.spaceY j) (D.spaceY (j + 1)) _).symm
  -- The tame part of the character is trivial away from the level places, so on integral points
  -- the character of the determinant is the product of the tame parts at the level places.
  have h_tame : ∀ u ∉ Set.range (D.levelPlaces ϑ).placeAt, chainTamePart ϑ j u = 1 :=
    (D.descentPair (TameChar.pow ϑ (j + 1)) (j + 1)).tame_eq_one
  have h_char :
      pairChar (rankTwist (D.chainChar ϑ (j + 1)) (D.Y j))
          (rankTwist (D.chainChar ϑ (j + 1)) (D.Y (j + 1)))
          (((1, k.val), 1, k'.val) : New.G D.E (D.signsY j) × New.G D.E (D.signsY (j + 1))) =
        ∏ x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex,
          chainTamePart ϑ j ((D.levelPlaces ϑ).placeAt x)
              (reduceFamily (D.levelPlaces ϑ).placeAt k' x).val.det /
            chainTamePart ϑ j ((D.levelPlaces ϑ).placeAt x)
              (reduceFamily (D.levelPlaces ϑ).placeAt k x).val.det := by
    rw [Finset.prod_div_distrib]
    simp [D.hasWeight_liftChar.hasWeight_rankTwist.apply_det_eq_prod
      (D.levelPlaces ϑ).apart.injective h_tame, reduceFamily, chainTamePart, div_eq_mul_inv]
  rw [← h_char, h_datum]
  exact Exchange.pairWeil_modDatum_single k k' h_fixes

end ChainData

section Parameters

open Finset Nat Fintype Exchange

variable {P : Parameters} (D : Data P)

attribute [-grind] m_even

/-- For `j ≤ m` the rank of `Y_j` is at most `n_m = k + m (t + 1)`. -/
lemma card_Y_le {j : ℕ} (hj : j ≤ D.m) : Fintype.card (D.Y j) ≤ D.n D.m := by
  have h_card : Fintype.card (D.Y j) = D.r + j * D.t := by simp [← D.card_rowIndex]
  grind [n, D.r_add_one, Nat.mul_le_mul_right D.t hj]

/-- The doubled parameter `D.paramY D.m` of `Y_m` lists, in some order, the entries of twice the
Harish-Chandra parameter λ + ρ of the weight λ with column numbers `D.columnsY` and determinant
exponent `D.lastEntry D.m`. -/
lemma isHCParam_paramY : IsHCParam D.columnsY (D.lastEntry D.m) (D.paramY D.m) := by
  intro τ
  -- The decreasing list `sortedParamY` is twice the Harish-Chandra parameter of the weight.
  have h_sorted (p : ℕ) (hp : p < D.n D.m - 1) :
      D.sortedParamY τ p = hcParameter D.columnsY (D.lastEntry D.m) (D.n D.m - 1) τ p := by
    have h_weight : 2 * D.weightY τ p = D.sortedParamY τ p - twiceBlockEntry (D.n D.m - 1) p :=
      D.two_mul_weightY τ
    rw [D.weightY_eq τ hp, twiceBlockEntry] at h_weight
    rw [hcParameter, diagramWeight_apply]
    linarith
  -- It remains to find every entry of the parameter in the decreasing list.
  suffices h_occurs : ∀ i : D.Y D.m, ∃ p < D.n D.m - 1, D.paramY D.m τ i = D.sortedParamY τ p by
    refine ⟨(D.hasGap_gridParam τ false 0 0 D.m).injective, fun i ↦ ?_⟩
    obtain ⟨p, hp, h_eq⟩ := h_occurs i
    rw [card_Y_m]
    exact ⟨p, hp, h_eq.trans (h_sorted p hp)⟩
  have h_rank (l : ℕ) (hl : l < D.m) : D.n l + (D.t + 1) ≤ D.n D.m :=
    (D.n_succ l).ge.trans (D.n_mono hl)
  have h_even : D.m % 2 = 0 := even_iff.1 D.m_even -- nothing is lowered
  refine (D.gridBlockEquiv (z := false) (i := 0)).forall_congr_left.2 ?_
  rintro ((⟨y, hy⟩ | ⟨⟨-, ⟨⟩⟩, -⟩) | ⟨l, b⟩)
  · -- The entry `y` of the target parameter; the summand indexed by `Fin 0` is empty.
    suffices h_row : ∃ p < D.n D.m - 1, 2 * D.targetParameter τ y = D.sortedParamY τ p by
      simpa [paramY, gridParam, h_even] using h_row
    by_cases h_head : y + 1 < D.k
    · -- An entry of `[k - 1]` keeps its position.
      exact ⟨y, by grind [D.k_le_n D.m], (ite_eq_left h_head).symm⟩
    · -- The entry `halfGap - w_{i + 1}` of the target parameter stands just above block `i + 1`.
      obtain ⟨i, rfl⟩ : ∃ i : ℕ, y = D.k - 1 + i := Nat.exists_eq_add_of_le (by omega)
      have hi : i < D.m := by grind [D.r_add_one]
      exact ⟨D.n i - 1, by grind [D.n_pos i, h_rank i hi], (D.sortedParamY_n_sub_one i τ).symm⟩
  · -- Entry `b` of block `l + 1`.
    refine ⟨D.n l + b, by grind [h_rank l l.isLt], ?_⟩
    have h_entry : D.paramY D.m τ ((D.gridBlockEquiv (z := false) (i := 0) (j := D.m)).symm
        (.inr ⟨l, b⟩)) = twiceBlockEntry D.t b - 2 * D.liftWeight (l + 1) τ := by
      simp [paramY, gridParam, h_even, twiceBlockEntry]
      ring
    rw [h_entry, D.sortedParamY_block l τ b.isLt]

/-- The row index with `D.t` extra positions has `D.r + D.t` elements. -/
lemma card_rowIndex_sum_fin : Fintype.card (D.RowIndex ⊕ Fin D.t) = D.r + D.t := by
  rw [Fintype.card_sum, card_rowIndex, Fintype.card_fin]

/-- If q singles out the basis indices whose number lies in [a, b), and b ≤ r, there are b − a of
them (natural subtraction). -/
lemma card_filter_basisNumber {q : D.RowIndex → Prop} [DecidablePred q] (a b : ℕ)
    (hq : ∀ x : D.RowIndex, q x ↔ ↑(D.basisNumber x) ∈ Ico a b) (hb : b ≤ D.r) :
    #{x : D.RowIndex | q x} = b - a := by
  -- The numbering `D.basisNumber` matches the set with the interval `Ico a b` inside `Fin D.r`.
  have h_lt : ∀ p ∈ Ico a b, p < D.r := fun p hp ↦ (mem_Ico.1 hp).right.trans_le hb
  calc #{x : D.RowIndex | q x}
    _ = #((Ico a b).attachFin h_lt) := card_equiv D.basisNumber (by simp [hq])
    _ = b - a := by rw [card_attachFin, card_Ico]

/-- At `τ`, the doubled parameter 2ς = `D.paramW τ` is strictly decreasing in the basis number:
`D.paramW τ a < D.paramW τ b` exactly when `D.basisNumber b < D.basisNumber a`. -/
lemma paramW_lt_iff (τ : D.Φ) {a b : D.RowIndex} :
    D.paramW τ a < D.paramW τ b ↔ D.basisNumber b < D.basisNumber a := by
  simp [paramW, (D.targetParameter_strictAnti τ).lt_iff_gt]

/-- For 1 ≤ j ≤ m, the space W_j has exactly m − j minus signs. -/
lemma negCount_signsW (j : D.LiftIndex) : negCount (D.signsW j) = D.m - j := by
  have h_neg (x : D.RowIndex) :
      D.signsW j x = -1 ↔ (D.basisNumber x : ℕ) ∈ Ico (D.posRank j) D.r := by
    simp [signsW]
  have h_rank : D.r + 1 = D.k + D.m := D.r_add_one
  have h_j : 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ D.m := j.prop
  rw [negCount, Fintype.card_subtype, D.card_filter_basisNumber _ _ h_neg le_rfl, posRank]
  omega

/-- Let `ϑ` be a tame character, `τ` an infinite place and `1 ≤ j ≤ m`. The weight at `τ` of the
forms on the space `V_j` of the `j`-th descent pair, of rank `r + t = card (D.RowIndex ⊕ Fin D.t)`,
has `columnCount τ i = colsPlus τ i + colsMinus τ (r + t - i)` columns of height `i`. The number of
columns of height `i` with `D.posRank j < i < r + t`, where `D.posRank j = k + j - 1` is the number
of plus signs of `W_j`, is the sum of `colsMinus τ i` over `1 ≤ i < r + t`. -/
lemma sum_Ioo_posRank_columnCount_descentPair (ϑ : D.TameChar) (τ : D.Φ) (j : D.LiftIndex) :
    ∑ i ∈ Ioo (D.posRank j) (card (D.RowIndex ⊕ Fin D.t)), (D.descentPair ϑ j).columnCount τ i =
      ∑ i ∈ Ico 1 (card (D.RowIndex ⊕ Fin D.t)), (D.descentPair ϑ j).colsMinus τ i := by
  have h_card : card (D.RowIndex ⊕ Fin D.t) = D.r + D.t := D.card_rowIndex_sum_fin
  calc ∑ i ∈ Ioo (D.posRank j) (card (D.RowIndex ⊕ Fin D.t)), (D.descentPair ϑ j).columnCount τ i
    _ = ∑ i ∈ Ico 1 (card (D.RowIndex ⊕ Fin D.t)),
          (D.descentPair ϑ j).colsMinus τ (D.r + D.t - i) := by
      refine sum_subset_zero_on_sdiff (by grind) (fun i hi ↦ ?_) fun i hi ↦ ?_
      · -- For `i ≤ D.posRank j` the count `colsMinus` vanishes at height `r + t - i`.
        grind [descentPair]
      · -- For `D.posRank j < i` the count `colsPlus` vanishes at height `i`.
        grind [descentPair]
    _ = ∑ i ∈ Ico 1 (card (D.RowIndex ⊕ Fin D.t)), (D.descentPair ϑ j).colsMinus τ i := by
      rw [sum_Ico_reflect ((D.descentPair ϑ j).colsMinus τ) 1 h_card.le.step, h_card]
      simp

/-- Let `ϑ` be a tame character, `τ` an infinite place, `j` a lift index and `p < r + t`. At `τ`,
entry `p` of twice the Harish-Chandra parameter (`hcParameter`) of the weight of forms on
`V = I_{r+t}` of the `j`-th descent pair `D.descentPair ϑ j` is `r - 2 a + 2 ℓ`. With
`a = D.posRank j`, `ς = D.targetParameter τ` and `w = D.liftWeight j τ`:
* `ℓ = ς_p + w` for `p < a`;
* `ℓ = ⌊t / 2⌋ - (p - a)` for `a ≤ p < a + t`;
* `ℓ = ς_{p - t} + w` for `a + t ≤ p`. -/
lemma hcParameter_descentPair (ϑ : D.TameChar) (τ : D.Φ) (j : D.LiftIndex) {p : ℕ}
    (hp : p < card (D.RowIndex ⊕ Fin D.t)) :
    hcParameter (D.descentPair ϑ j).columnCount (D.descentPair ϑ j).detExp
      (card (D.RowIndex ⊕ Fin D.t)) τ p =
      D.r - 2 * D.posRank j +
        2 * (if p < D.posRank j then D.targetParameter τ p + D.liftWeight j τ
          else if p < D.posRank j + D.t then D.t / 2 - (p - D.posRank j)
          else D.targetParameter τ (p - D.t) + D.liftWeight j τ : ℤ) := by
  have h_card : card (D.RowIndex ⊕ Fin D.t) = D.r + D.t := D.card_rowIndex_sum_fin
  let a : ℕ := D.posRank j
  let ℓ (p : ℕ) : ℤ :=
    if p < a then D.targetParameter τ p + D.liftWeight j τ
    else if p < a + D.t then D.t / 2 - (p - a)
    else D.targetParameter τ (p - D.t) + D.liftWeight j τ
  let L (p : ℕ) : ℤ := D.r - 2 * a + 2 * ℓ p
  have ha : a < card (D.RowIndex ⊕ Fin D.t) := by grind [j.prop, D.t_odd.pos, D.r_add_one]
  -- The columns of `descentPair` are defined as the steps of the list `L`.
  have h_step (p : ℕ) (hp : p + 1 < card (D.RowIndex ⊕ Fin D.t)) :
      L p = L (p + 1) + 2 * (D.descentPair ϑ j).columnCount τ (p + 1) + 2 := by
    -- Entries `ς_q + w` are at least `halfGap` for `q < a` and at most `-halfGap` otherwise, and
    -- `t / 2 < halfGap`. This decides each maximum, minimum and positive part in the column counts.
    have h_far (q : ℕ) : if q < a then D.halfGap ≤ D.targetParameter τ q + D.liftWeight j τ
        else D.targetParameter τ q + D.liftWeight j τ ≤ -D.halfGap :=
      D.targetParameter_add_liftWeight_gap j τ q
    have h_gap : D.k + D.t + 1 ≤ D.halfGap := D.k_add_t_add_one_le_halfGap
    have h_columnCount : (D.descentPair ϑ j).columnCount τ (p + 1) =
        (D.descentPair ϑ j).colsPlus τ (p + 1) +
          (D.descentPair ϑ j).colsMinus τ (D.r + D.t - (p + 1)) := by
      grind
    rw [h_columnCount]
    by_cases h_above : p < a
    · -- Only `colsPlus` counts: the step from `ς_p + w` to `ς_{p+1} + w` or to the string.
      have h_anti : D.targetParameter τ (p + 1) < D.targetParameter τ p :=
        D.targetParameter_strictAnti τ p.lt_add_one
      have h_minus : (D.descentPair ϑ j).colsMinus τ (D.r + D.t - (p + 1)) = 0 := by
        grind [descentPair]
      rw [h_minus]
      grind [descentPair]
    have h_plus : (D.descentPair ϑ j).colsPlus τ (p + 1) = 0 := by grind [descentPair]
    rw [h_plus]
    -- Only `colsMinus` counts: inside the string there are no columns, and below it the step is to
    -- `ς_{p+1-t} + w` from the string or `ς_{p-t} + w`.
    have h_anti : D.targetParameter τ (p - D.t + 1) < D.targetParameter τ (p - D.t) :=
      D.targetParameter_strictAnti τ (p - D.t).lt_add_one
    grind [descentPair]
  have h_agree : L a =
      hcParameter (D.descentPair ϑ j).columnCount (D.descentPair ϑ j).detExp
        (card (D.RowIndex ⊕ Fin D.t)) τ a := by
    -- The columns above height `a` cancel the exponent `detExp`.
    have h_odd : D.t % 2 = 1 := Nat.odd_iff.1 D.t_odd
    have hL : L a = D.r - 2 * a + 2 * (D.t / 2) := by
      simp [L, ℓ, D.t_odd.pos]
    rw [hL, hcParameter, diagramWeight_apply, sum_Ioo_posRank_columnCount_descentPair,
      DescentPair.detExp, h_card]
    omega
  exact hcParameter_eq_of_steps τ L h_step ha h_agree p hp

/-- The system of centres (`New.CentreSystem`) at τ for the j-th descent pair: its stem is the
doubled target parameter {2ς_p : p < r}, and its only centre is the down centre `.inr (j - 1)`, at
−w_j and with a block of length t. -/
def descentCentres (τ : D.Φ) (j : D.LiftIndex) : CentreSystem (ℕ ⊕ ℕ) :=
  { D.gridCentres τ false with centres := {.inr (j - 1)} }

/-- The value of the centre `.inr (j - 1)` of `D.descentCentres τ j` is `-D.liftWeight j τ`, minus
the weight at `τ` of the character of the `j`-th lift. -/
lemma descentCentres_centre (τ : D.Φ) (j : D.LiftIndex) :
    (D.descentCentres τ j).centre (.inr (j - 1)) = -D.liftWeight j τ := by
  simp [descentCentres, gridCentres, Nat.sub_add_cancel j.prop.1]

/-- When the block of the only centre of `New.Data.descentCentres` is present, every entry has the
sign +. -/
lemma sign_descentCentres (τ : D.Φ) (j : D.LiftIndex) (y : ℤ) :
    (D.descentCentres τ j).sign (insert (.inr (j - 1)) ∅) y = 1 := by
  simp [CentreSystem.sign, descentCentres]

/-- The doubled parameter `D.paramW τ` (2ς on W_j), with signs `D.signsW j` and read as a vector by
`toHCParam`, is a parameter of the centre system `D.descentCentres τ j` with no block (∅) and global
sign 1. Its entries are those of the stem {2ς_p : p < r}, and the sign is − exactly at the entries
below −2w_j, with w_j = `D.liftWeight j τ`. -/
lemma isParam_paramW (τ : D.Φ) (j : D.LiftIndex) :
    (D.descentCentres τ j).IsParam ∅ 1 (toHCParam (D.signsW j) (D.paramW τ)) := by
  have h_lowering : (D.descentCentres τ j).lowering ∅ = 0 := by simp [CentreSystem.lowering]
  refine ⟨?_, ?_, fun x ↦ ?_⟩
  · rw [card_rowIndex, CentreSystem.rank, Finset.sum_empty]
    exact (D.card_stem_gridCentres τ false).symm
  · rw [h_lowering]
    ext y
    simp [CentreSystem.entries, descentCentres, gridCentres, paramW,
      D.basisNumber.exists_congr_left, Fin.exists_iff]
  · have h_pos : 0 < D.halfGap := D.nat_le_of_hasLogBound
    have h_counts : (D.descentCentres τ j).CountsFor (.inr (j - 1)) (D.paramW τ x) ↔
        D.posRank j ≤ D.basisNumber x := by
      have h_far : if D.basisNumber x < D.posRank j then
            D.halfGap ≤ D.targetParameter τ (D.basisNumber x) + D.liftWeight j τ
          else D.targetParameter τ (D.basisNumber x) + D.liftWeight j τ ≤ -D.halfGap :=
        D.targetParameter_add_liftWeight_gap j τ (D.basisNumber x)
      rw [CentreSystem.CountsFor, descentCentres_centre,
        ite_eq_right (by simp [descentCentres, gridCentres]), paramW]
      split_ifs at h_far <;> omega
    rw [h_lowering, add_zero, one_mul, signsW,
      CentreSystem.sign_eq_ite_sign_insert (mem_singleton_self _) (notMem_empty _),
        sign_descentCentres]
    exact if_congr h_counts.symm rfl rfl

/-- For p < r + t: entry p of the doubled parameter `hcParameter` of `D.descentPair ϑ j` at τ, in
decreasing order, lowered by 2u − 1 for u = m − j + w_j − (r − 1)/2. With a = `D.posRank j` and
ς = `D.targetParameter τ`, the entries are: first 2ς_p for p < a, then the t entries
2(−w_j) + t − 1 − 2(p − a) (the doubled block of length t centred at −w_j), then 2ς_(p−t). -/
lemma hcParameter_descentPair_sub (ϑ : D.TameChar) (τ : D.Φ) (j : D.LiftIndex) {p : ℕ}
    (hp : p < D.r + D.t) :
    hcParameter (D.descentPair ϑ j).columnCount (D.descentPair ϑ j).detExp
      (card (D.RowIndex ⊕ Fin D.t)) τ p -
        2 * (D.m - j + D.liftWeight j τ - D.r / 2) + 1 =
      if p < D.posRank j then 2 * D.targetParameter τ p
      else if p < D.posRank j + D.t then
        2 * -(D.liftWeight j τ : ℤ) + D.t - 1 - 2 * (p - D.posRank j : ℕ)
      else 2 * D.targetParameter τ (p - D.t) := by
  rw [D.hcParameter_descentPair ϑ τ j (hp.trans_eq D.card_rowIndex_sum_fin.symm)]
  grind [D.r_add_one, D.r_odd, D.t_odd]

/-- Let ϑ be a tame character, τ an infinite place, 1 ≤ j ≤ m, w_j = `D.liftWeight j τ` and
u = m − j + w_j − ⌊r/2⌋. Let l = `paramV τ` − 2u, where `paramV τ` is twice the Harish-Chandra
parameter at τ on the positive definite space V_j of rank r + t of the j-th descent pair. The system
`New.Data.descentCentres` has the stem {2ς_p : p < r}, with ς = `D.targetParameter τ`, and one
centre, with index `.inr (j - 1)`, value −w_j and block {−2w_j + t − 1 − 2b : b < t}. Then l is the
parameter of this system with the block present and common sign 1: the ranks agree, the numbers l
x + 1 are the entries of the stem and of the block, and each of them has the sign +. -/
lemma isParam_paramV (ϑ : D.TameChar) (τ : D.Φ) (j : D.LiftIndex) :
    (D.descentCentres τ j).IsParam (insert (.inr (j - 1)) ∅) 1
      (toHCParam 1 fun x : D.RowIndex ⊕ Fin D.t ↦
        (D.descentPair ϑ j).paramV τ x - 2 * (D.m - j + D.liftWeight j τ - D.r / 2)) := by
  have h_stem : #(D.descentCentres τ j).stem = D.r := D.card_stem_gridCentres τ false
  have h_lowering : (D.descentCentres τ j).lowering (insert (.inr (j - 1)) ∅) = 1 := by
    simp [CentreSystem.lowering, h_stem, D.r_odd]
  refine ⟨?_, ?_, fun x ↦ by rw [sign_descentCentres, one_mul, Pi.one_apply]⟩
  · rw [card_rowIndex_sum_fin, CentreSystem.rank, h_stem]
    simp [descentCentres, gridCentres]
  · have h_posRank : D.posRank j ≤ D.r := by grind [j.prop, D.r_add_one]
    have h_card : card (D.RowIndex ⊕ Fin D.t) = D.r + D.t := D.card_rowIndex_sum_fin
    let shift (y : ℤ) : ℤ := y - 2 * (D.m - j + D.liftWeight j τ - D.r / 2) + 1
    have h_image : univ.image (shift ∘ (D.descentPair ϑ j).paramV τ) =
        (range (card (D.RowIndex ⊕ Fin D.t))).image
          (shift ∘ hcParameter (D.descentPair ϑ j).columnCount
          (D.descentPair ϑ j).detExp (card (D.RowIndex ⊕ Fin D.t)) τ) := by
      rw [← image_image, ← image_image, (D.descentPair ϑ j).isHCParam_paramV.image_eq τ]
    rw [h_lowering, CentreSystem.entries_insert, CentreSystem.block, descentCentres_centre]
    refine h_image.trans (Finset.ext fun y ↦ ?_)
    -- Unfold both sides to entries of the shifted parameter, of the stem and of the block.
    simp only [CentreSystem.entries, biUnion_empty, union_empty, descentCentres, gridCentres,
      mem_union, mem_image, Finset.mem_range, mem_centredBlock, Function.comp_apply, Sum.elim_inr,
      Bool.toNat_false, Nat.sub_zero, Nat.cast_zero, add_zero, shift]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [D.hcParameter_descentPair_sub ϑ τ j (hp.trans_eq h_card)]
      split_ifs
      · exact .inl ⟨p, by omega, rfl⟩
      · exact .inr ⟨p - D.posRank j, by omega, rfl⟩
      · exact .inl ⟨p - D.t, by omega, rfl⟩
    · rintro (⟨p, hp, rfl⟩ | ⟨b, hb, rfl⟩)
      · -- An entry of `ς` keeps its position above the block and moves down by `t` below it.
        by_cases h_above : p < D.posRank j
        · refine ⟨p, by omega, ?_⟩
          rw [D.hcParameter_descentPair_sub ϑ τ j (by omega), ite_eq_left h_above]
        · refine ⟨p + D.t, by omega, ?_⟩
          rw [D.hcParameter_descentPair_sub ϑ τ j (by omega)]
          grind
      · refine ⟨D.posRank j + b, by omega, ?_⟩
        rw [D.hcParameter_descentPair_sub ϑ τ j (by omega)]
        grind

/-- Let `ϑ` be a tame character and 1 ≤ j ≤ m. The doubled parameter 2ς = `D.paramW` on W_j (signs
`D.signsW j`) and the doubled parameter `paramV` of the j-th descent pair `D.descentPair ϑ j` on V_j
(all signs +) correspond: at every infinite place τ they satisfy the block rule `New.IsBlockRule`
for two weights. The first is the number `negCount (D.signsW j)` of minus signs of W_j, which is
m − j (`negCount_signsW`). The second is ⌊(r + t)/2⌋ − w_j(τ). -/
lemma paramsCorrespond_descentPair (ϑ : D.TameChar) (j : D.LiftIndex) :
    ParamsCorrespond (fun _ : D.Φ ↦ negCount (D.signsW j))
      (fun τ : D.Φ ↦ (card (D.RowIndex ⊕ Fin D.t) / 2 : ℕ) + -(D.liftWeight j τ : ℤ))
      D.paramW (D.descentPair ϑ j).paramV (D.signsW j) 1 := by
  intro τ
  obtain ⟨h_one_le, h_le⟩ : 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ D.m := j.prop
  let u : ℤ := D.m - j + D.liftWeight j τ - D.r / 2
  have h_centre : Sum.inr (j - 1 : ℕ) ∈ (D.gridCentres τ false).centres := by
    simpa [gridCentres] using Nat.sub_one_lt_of_le h_one_le h_le
  have h_gap : 500 * (card D.RowIndex + card (D.RowIndex ⊕ Fin D.t)) ^ 3 ≤ D.gap - D.t - 2 := by
    have h_size : 500 * (D.r + (D.r + D.t)) ^ 3 + D.t + 2 ≤ D.gap := D.nat_le_of_hasLogBound
    grind [card_rowIndex_sum_fin, card_rowIndex]
  -- Insert the block of the centre `-w_j`, then raise the first weight by `u`.
  have h_rule : IsBlockRule (-D.liftWeight j τ + card D.RowIndex / 2)
      (-D.liftWeight j τ + card (D.RowIndex ⊕ Fin D.t) / 2) (toHCParam (D.signsW j) (D.paramW τ))
      (toHCParam 1 fun x : D.RowIndex ⊕ Fin D.t ↦ (D.descentPair ϑ j).paramV τ x - 2 * u) := by
    rw [← descentCentres_centre]
    exact (D.isParam_paramW τ j).isBlockRule_insert_of_down (D.isParam_paramV ϑ τ j) rfl
      ((D.isSeparated_gridCentres τ false).subset (singleton_subset_iff.2 h_centre))
      (empty_subset _) (mem_singleton_self _) (notMem_empty _) h_gap rfl
  have h_weight : (negCount (D.signsW j) : ℤ) = -D.liftWeight j τ + card D.RowIndex / 2 + u := by
    grind [negCount_signsW, card_rowIndex]
  rw [h_weight]
  simpa [add_comm] using h_rule.shift u 0

/-- The doubled parameter 2ς = `D.paramW` on W_j fits the j-th descent pair (W_j, V_j), that is:
* it corresponds to the doubled parameter `paramV` on V_j;
* at every infinite place, `numbering c` is the position, counted from 0, of the basis vector c of
  W_j among those of its sign, ordered by decreasing ς for the sign + and increasing ς for −;
* `colsPlus τ i` vanishes if i exceeds the number of basis vectors of sign +, and `colsMinus τ i`
  vanishes if i exceeds the number of basis vectors of sign −.
The count for the rewritten basis numbering uses its interval description directly. -/
lemma fitsParams_descentPair (ϑ : D.TameChar) (j : D.LiftIndex) :
    (D.descentPair ϑ j).FitsParams D.paramW := by
  let a : ℕ := D.posRank j
  refine ⟨D.paramsCorrespond_descentPair ϑ j, fun τ c ↦ ?_, fun τ i hi ↦ ?_, fun τ i hi ↦ ?_⟩
  · -- As ς decreases, the vectors that precede c are those of its sign with a smaller number
    -- (sign 1) or a larger number (sign -1).
    dsimp [descentPair, signsW]
    split
    · have h_count :
          #{x : D.RowIndex | a ≤ D.basisNumber x ∧ D.basisNumber c < D.basisNumber x} =
            D.r - (D.basisNumber c + 1) :=
        D.card_filter_basisNumber _ _ (by grind) le_rfl
      simpa [a, paramW_lt_iff, tsub_tsub, add_comm] using h_count.symm
    · have h_count : #{x : D.RowIndex | D.basisNumber x < a ∧ D.basisNumber x < D.basisNumber c} =
          D.basisNumber c :=
        D.card_filter_basisNumber 0 (D.basisNumber c) (fun x ↦ by
          rename_i hc
          simp only [mem_Ico, Nat.zero_le, true_and, Fin.lt_def]
          exact ⟨And.right, fun hx ↦ ⟨hx.trans (Nat.lt_of_not_ge hc), hx⟩⟩)
          (D.basisNumber c).isLt.le
      simpa [a, paramW_lt_iff, lt_tsub_iff_right] using h_count.symm
  · -- There are `a` vectors of sign 1; above that height `ς_(i-1)` is at most `(t - 1) / 2 - w_j`.
    have h_card : Fintype.card {c : D.RowIndex // D.signsW j c = 1} = a := by
      grind [D.card_filter_basisNumber 0 a, signsW, units_ne_neg_self, Fintype.card_subtype]
    have h_above : a < i := h_card.symm.trans_lt hi
    simp only [descentPair, Int.toNat_eq_zero]
    grind
  · -- There are `m - j` vectors of sign -1; above that height `ς_(r-i)` is at least
    -- `-w_j - (t - 1) / 2`.
    have h_above : D.m - j < i := (D.negCount_signsW j).symm.trans_lt hi
    simp only [descentPair, Int.toNat_eq_zero]
    grind

end Parameters

end New.Data

end

@[expose] public section

noncomputable section

namespace New.Data

open NumberField TensorProduct Seesaw Space Ideal Matrix Finset TensorChain Grading Modulus Weil

variable {P : Parameters} {D : Data P}

/-- For finite adelic points `y k` of the unitary groups, the datum `New.Data.pointDatumY ϑ k` on
Hom(Y_k, Y_{k+1}) moved by `(y k, y (k + 1))` under the finite Weil representation
`New.Seesaw.liftWeilFin` with the character `D.chainChar ϑ (k + 1)` of lift `k + 1`. -/
def translatedPointDatumY (ϑ : D.TameChar) (y : ∀ _ : ℕ, _) (k : ℕ) :=
  liftWeilFin (D.chainChar ϑ (k + 1)) (y k, y (k + 1)) (pointDatumY ϑ k)

end New.Data

end

@[expose] public section

noncomputable section

namespace New.Data

open NumberField TensorProduct Seesaw Space Ideal Matrix Finset TensorChain Grading Modulus Weil stdLattice

variable {P : Parameters} {D : Data P} (ϑ : D.TameChar)

/-- Elements of the levels at `Y_k` and `Y_{k+1}` fix the datum `pointDatumY ϑ k` of lift `k + 1` of
the lower chain. -/
lemma liftWeilFin_pointDatumY (k : ℕ) {u : Gf D.E (D.Y k)} {u' : Gf D.E (D.Y (k + 1))}
    (hu : u ∈ levelY ϑ k) (hu' : u' ∈ levelY ϑ (k + 1)) :
    liftWeilFin (D.chainChar ϑ (k + 1)) (u, u') (pointDatumY ϑ k) = pointDatumY ϑ k := by
  -- `u` and `u'` reduce to 1 at every place of the level, so the factor in the action is 1.
  obtain ⟨hu_int, hu_red⟩ := mem_levelOf.1 hu
  obtain ⟨hu'_int, hu'_red⟩ := mem_levelOf.1 hu'
  ext1
  simpa using! thetaKernelY_omega_pointDatumY_eq_smul ϑ k hu_red hu'_red fun _ ↦
    (Matrix.mul_one _).symm

/-- The modulus `D.twistModulus ϑ 1` is the product of the chosen places and the places of `ϑ.Q`.
The finite datum `pointDatumY ϑ k` on `Hom(Y_k, Y_{k+1})` is the indicator function of the inclusion
matrix modulo it, and the vacuum at the other places. This datum is fixed by the Heisenberg
translation `finHeisenbergOp` by the generator of the modulus times any integral vector `x`. -/
lemma finHeisenbergOp_generator_smul_pointDatumY (k : ℕ) {x : D.Y (k + 1) × D.Y k → 𝔸f D.E}
    (hx : x ∈ stdLattice D.E (D.Y (k + 1) × D.Y k)) :
    finHeisenbergOp ((D.spaceY k).hom (D.spaceY (k + 1))) ((D.twistModulus ϑ 1).generator.val • x)
      (pointDatumY ϑ k).val = (pointDatumY ϑ k).val := by
  set 𝔪 : Modulus D.E := D.twistModulus ϑ 1
  -- The datum is a combination of translates `finHeisenbergOp t vacElem` of the vacuum, with
  -- `star 𝔪.generator • t` integral.
  obtain ⟨c, hc, h_sum⟩ : IsAdmissibleCombination
      (fun t : D.Y (k + 1) × D.Y k → 𝔸f D.E ↦
        finHeisenbergOp ((D.spaceY k).hom (D.spaceY (k + 1))) t
          ((D.spaceY k).hom (D.spaceY (k + 1))).vacElem)
      (translations (D.Y (k + 1) × D.Y k) 1 (star 𝔪.generator.val)) 1 _ _ 0 (pointDatumY ϑ k).val :=
    isAdmissibleCombination_schrodingerOp_of_reduction _ _ (g := 0) (hg := by simp)
      (hΨ_int := by simp [ite_mem, Pi.single_apply]) (hΨ_size := id) (huv := projOn_vacElem _)
      (d := ⟨𝔪.generator.val, 𝔪.generator_mem⟩)
      (hd := by simp [𝔪, reduction_eq_zero_iff_generator_inv_mul_mem])
  rw [h_sum, map_finsuppSum]
  refine Finsupp.sum_congr fun t ht ↦ ?_
  have h_int : star 𝔪.generator.val • t ∈ stdLattice D.E (D.Y (k + 1) × D.Y k) := fun i ↦
    mem_Ô.mpr (hc.support_subset t ht i · (mod_cast Ideal.one_notMem _))
  -- So the translation by `𝔪.generator • x` commutes with the one by `t`, and it fixes the vacuum.
  have h_comm : stdLattice.selfDualAddChar D.E (𝔪.generator.val * star t ⬝ᵥ x) = 1 := by
    simpa using mem_stdLattice_iff_selfDualAddChar.mp hx (star 𝔪.generator.val • t) h_int
  simp [finHeisenbergOp_comm _ (_ • x), h_comm,
    finHeisenbergOp_vacElem (smul_mem_stdLattice 𝔪.generator_mem hx)]

end New.Data

end

@[expose] public section

noncomputable section

namespace New.Data

open NumberField TensorProduct Seesaw Space Ideal Matrix Finset TensorChain Grading Modulus Weil

variable {P : Parameters} (D : Data P)

/-- Let `ϑ` be a tame character of `U(1)(𝔸)`, with tame part supported on the finite set of places
`ϑ.Q`, and let `q = ϑ.normQ` be the product of the norms of these places. Let `Y k = D.spaceY k` be
the hermitian spaces of the chain, with bases `D.Y k ⊆ D.Y (k + 1)`. The datum `pointDatumY ϑ k` on
`Hom(Y k, Y (k + 1))` is the indicator of the matrix of this inclusion modulo the product of the
prime divisors of `D.piM` and the places of `ϑ.Q`, and the vacuum at the other finite places. It is
a finite combination of Heisenberg translates of the vacuum by adelic matrices `x` with
`star D.piM * x` integral away from `q`. The coefficients become integral away from `q` after
multiplication by the number of matrices modulo `D.piM`, and the absolute sum of their images under
any automorphism of `ℂ` is at most `1`, so this bound holds whatever the proposition `p` under which
it is asked for. -/
lemma isAdmissibleCombination_pointDatumY (ϑ : D.TameChar) (k : ℕ) (p : Prop) :
    IsAdmissibleCombination
      (fun x : D.Y (k + 1) × D.Y k → 𝔸f D.E ↦
        ((D.spaceY k).hom (D.spaceY (k + 1))).finHeisenbergOp x
          (vacElem ((D.spaceY k).hom (D.spaceY (k + 1)))))
      (translations (D.Y (k + 1) × D.Y k) ϑ.normQ (star (D.piM : 𝔸f D.E))) ϑ.normQ
      (absNorm (span {D.piM}) ^ Fintype.card (D.Y (k + 1) × D.Y k)) p 1
      (pointDatumY ϑ k : 𝒮 ((D.spaceY k).hom (D.spaceY (k + 1)))) := by
  -- The datum is the Schrödinger operator of the indicator `Ψ` of the class `M` of the inclusion
  -- matrix, applied to the vacuum.
  let R : Type := (D.twistModulus ϑ 1).ResidueRing
  let M : Matrix (D.Y (k + 1)) (D.Y k) R := inclMatrix _ (D.inclY k)
  let Ψ : (D.Y (k + 1) × D.Y k → R) → ℂ := Pi.single M 1 ∘ vecToMatrix
  have hΨ_zero (x : D.Y (k + 1) × D.Y k → R) (hx : x ≠ matrixToVec M) : Ψ x = 0 :=
    Pi.single_eq_of_ne (fun h : vecToMatrix x = M ↦ hx (congrArg matrixToVec h)) 1
  have hΨ_size (σ : ℂ ≃+* ℂ) : ∑ x, ‖σ (Ψ x)‖ ≤ 1 := by
    rw [Fintype.sum_eq_single (matrixToVec M) fun x hx ↦ by simp [hΨ_zero x hx]]
    simp [Ψ]
  have h_datum : (pointDatumY ϑ k : 𝒮 ((D.spaceY k).hom (D.spaceY (k + 1)))) =
      ((D.spaceY k).hom (D.spaceY (k + 1))).schrodingerOp (D.twistModulus ϑ 1).places
        ((D.twistModulus ϑ 1).liftFn Ψ)
        (vacElem _) := rfl
  rw [h_datum]
  exact isAdmissibleCombination_schrodingerOp _ _ (D.piM_mul_normQ_mem_ideal ϑ)
    (fun x ↦ by simp [Ψ, Pi.single_apply, ite_mem]) (fun _ ↦ hΨ_size) (projOn_vacElem _)

/-- Let `ϑ` be a tame character of `U(1)(𝔸)`, with tame part supported on the finite set of places
`ϑ.Q`, and let `q = ϑ.normQ` be the product of the norms of these places. Let every finite adelic
point `y k` of the unitary group of `Y k = D.spaceY k` be integral away from `q`. The datum
`pointDatumY ϑ k` on `Hom(Y k, Y (k + 1))`, moved by `(y k, y (k + 1))` under the Weil
representation, is a finite combination of Heisenberg translates of the vacuum by matrices `x` with
`star D.piM * x` integral away from `q`. The coefficients become integral away from `q` after
multiplication by the number of matrices modulo `D.piM`, and if `ϑ.Q` is empty the absolute sum of
their images under any automorphism of `ℂ` is at most `1`. -/
lemma isAdmissibleCombination_translatedPointDatumY (ϑ : D.TameChar) {y : ∀ k : ℕ, Gf D.E (D.Y k)}
    (hy : ∀ k : ℕ, y k ∈ localLevel (D.Y k) {w : FinPlace D.E | ↑ϑ.normQ ∉ w.asIdeal}) (k : ℕ) :
    IsAdmissibleCombination
      (fun x : D.Y (k + 1) × D.Y k → 𝔸f D.E ↦
        ((D.spaceY k).hom (D.spaceY (k + 1))).finHeisenbergOp x
          (vacElem ((D.spaceY k).hom (D.spaceY (k + 1)))))
      (translations (D.Y (k + 1) × D.Y k) ϑ.normQ (star (D.piM : 𝔸f D.E))) ϑ.normQ
      (absNorm (span {D.piM}) ^ Fintype.card (D.Y (k + 1) × D.Y k)) (ϑ.Q = ∅) 1
      (translatedPointDatumY ϑ y k : 𝒮 ((D.spaceY k).hom (D.spaceY (k + 1)))) := by
  -- The pair `(y k, y (k + 1))` acts as a character value `c` times the Weil action of one element
  -- `g` of the finite unitary group of the space of maps.
  let V : Space D.E (D.Y (k + 1) × D.Y k) (homSigns (D.signsY k) (D.signsY (k + 1))) :=
    (D.spaceY k).hom (D.spaceY (k + 1))
  let pair : New.G D.E (D.signsY k) × New.G D.E (D.signsY (k + 1)) := ((1, y k), (1, y (k + 1)))
  let g : Gf D.E (D.Y (k + 1) × D.Y k) := (G.onHom pair).2
  let c : ℂ := pairChar (rankTwist (D.chainChar ϑ (k + 1)) (D.Y k))
    (rankTwist (D.chainChar ϑ (k + 1)) (D.Y (k + 1))) pair
  have h_act : (translatedPointDatumY ϑ y k : 𝒮 V) = c • V.ω (1, g) (pointDatumY ϑ k) := by
    rw [← G.onHom_fin]
    rfl
  have hg : g ∈ localLevel _ {w : FinPlace D.E | ↑ϑ.normQ ∉ w.asIdeal} :=
    fun w hw ↦ G.onHom_atPlace_mem (hy k w hw) (hy (k + 1) w hw)
  -- The number `c` is a quotient of values, at the determinants of `y (k + 1)` and `y k`, of
  -- characters that have a weight.
  have hc_int : c ∈ integralAway ϑ.normQ := fun l _ hl ι ↦ by
    simp [c, pair, D.hasWeight_liftChar.hasWeight_rankTwist.norm_apply_detFin_eq_one,
      localLevel_le_integralAbove_of_coprime hl (hy _)]
  have hc_size (σ : ℂ ≃+* ℂ) : ‖σ c‖ ≤ 1 := by
    simp [c, pair, D.hasWeight_liftChar.hasWeight_rankTwist.norm_map_eq_one, funext_iff]
  -- Expand the datum in translates of the vacuum and move each translate by `g`.
  let A : AddSubgroup (D.Y (k + 1) × D.Y k → 𝔸f D.E) :=
    translations _ ϑ.normQ (star (D.piM : 𝔸f D.E))
  have h_term (x : D.Y (k + 1) × D.Y k → 𝔸f D.E) (hx : x ∈ A) :
      IsAdmissibleCombination (fun z ↦ V.finHeisenbergOp z V.vacElem) A ϑ.normQ 1 (ϑ.Q = ∅) 1
        (V.ω (1, g) (V.finHeisenbergOp x V.vacElem)) :=
    isAdmissibleCombination_weil_of_mem_localLevel V hg (star_mem_Ô (coe_mem_Ô _)) hx
      fun hQ ↦ by simp [hQ]
  have h_moved : IsAdmissibleCombination (fun z ↦ V.finHeisenbergOp z V.vacElem) A ϑ.normQ
      (absNorm (span {D.piM}) ^ Fintype.card (D.Y (k + 1) × D.Y k)) (ϑ.Q = ∅) 1
      (V.ω (1, g) (pointDatumY ϑ k)) :=
    ((D.isAdmissibleCombination_pointDatumY ϑ k _).map (V.ω (1, g)).toLinearMap).bind 1 1 h_term
      (mul_one _).dvd fun _ ↦ by simp
  rw [h_act]
  exact h_moved.smul hc_int fun _ ↦ hc_size

end New.Data

end
