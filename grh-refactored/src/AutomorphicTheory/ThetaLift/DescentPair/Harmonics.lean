module

public import AutomorphicTheory.ThetaLift.DescentPair.Basic
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.DeterminantTwistedSchur

/-!
## The real datum and its harmonic vectors

This section starts from the real data of a descent pair `O : ThetaLift.DescentPair` (a space `W` of rank
`r` with signs `O.signs`, and `V = I_n` definite of larger rank), whose Fock polynomials are
`ThetaLift.DescentPair.fockPoly`.

Throughout, r₋ = `card {c // O.signs c = -1}` is the number of minus signs of `W`, k⁺ and k⁻ are
`O.colsPlus` and `O.colsMinus`, and P_ξ is `O.fockPoly ξ`.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Weil


open Exchange

open Exchange


noncomputable section

namespace ThetaLift.DescentPair

open Matrix Finset Fintype Fock Space «GL» MvPolynomial Exchange
open NumberField (InfinitePlace)

variable {E r n : Type} [Field E] [CMType E] [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]

section

open WeilData

variable (O : DescentPair E r n) [WeilData E]

/-- The linear map from V_{k⁺} ⊗ V_{k⁻}, seen as functions on pairs of indices of Weyl module bases
(`SchurModule.WeylIndex`: families of standard fillings over the places), to polynomials, sending a ⊗ b to
the product of the polynomials (`AutomorphicForm.letterPoly`) of a in the Fock variables of the basis vectors of
W of sign 1 and of b in those of sign −1. The letter h of a filling stands for the sum of the
variables of the basis vectors of that sign with `O.numbering` equal to h. -/
def tensorPoly : (WeylIndex n O.colsPlus × WeylIndex n O.colsMinus → ℂ) →ₗ[ℂ]
    MvPolynomial (InfinitePlace E × n × r) ℂ :=
  Fintype.linearCombination ℂ fun p : WeylIndex n O.colsPlus × WeylIndex n O.colsMinus ↦
    letterPoly O.signs O.numbering 1 O.colsPlus (Pi.single p.1 1) *
      letterPoly O.signs O.numbering (-1) O.colsMinus (Pi.single p.2 1)

omit [WeilData E] in
/-- The value of `ThetaLift.DescentPair.tensorPoly` at a pure tensor a ⊗ b, the vector with entry a_i b_j
at (i, j) (that is, `(vecMulVec b a).vec`), is the product of the polynomials (`AutomorphicForm.letterPoly`) of
a and b in the variables of the positive, resp. negative, sign. -/
@[simp]
lemma tensorPoly_vecMulVec (a : WeylIndex n O.colsPlus → ℂ) (b : WeylIndex n O.colsMinus → ℂ) :
    O.tensorPoly (vecMulVec b a).vec =
      letterPoly O.signs O.numbering 1 O.colsPlus a * letterPoly O.signs O.numbering (-1)
        O.colsMinus b := by
  -- Both sides are bilinear in `(a, b)`: expand `a` and `b` in the standard bases.
  rw [pi_eq_sum_univ' a, pi_eq_sum_univ' b]
  simp [tensorPoly, linearCombination_apply, sum_prod_type, Fintype.sum_mul_sum, vecMulVec_apply, mul_smul,
    Pi.single_apply]

/-- The Fock polynomial of a vector: the linear map ξ ↦ P_ξ that applies the integer matrix of
`AutomorphicForm.mixedCartan`, a chosen embedding of the module of weight
`mixedWeight n O.colsPlus O.colsMinus` into the tensor product of those of weights k⁺ and k⁻, and
reads the resulting tensor as a polynomial in the Fock variables by `ThetaLift.DescentPair.tensorPoly`. -/
def fockPoly : (WeylIndex n (mixedWeight n O.colsPlus O.colsMinus) → ℂ) →ₗ[ℂ]
    MvPolynomial (InfinitePlace E × n × r) ℂ :=
  O.tensorPoly ∘ₗ ((mixedCartan n O.colsPlus O.colsMinus).matrix.map (↑)).mulVecLin

end

/-- The doubled parameter on `V`: at the place `w`, the entry at `i` is the entry of
`MatrixAlgebra.hcParameter` of the weight `(O.columnCount, O.detExp)` in rank `card n` at the position of `i`
in the numbering of `n`. -/
noncomputable def paramV (O : DescentPair E r n) (w : InfinitePlace E) (i : n) : ℤ :=
  hcParameter O.columnCount O.detExp (Fintype.card n) w (Fintype.equivFin n i)

omit [DecidableEq n] in
/-- `O.paramV` is twice the Harish-Chandra parameter of the weight `(O.columnCount, O.detExp)` of
forms on `V`, in the sense of `DiscreteSeries.IsHCParam`. -/
lemma isHCParam_paramV (O : DescentPair E r n) : IsHCParam O.columnCount O.detExp O.paramV :=
  isHCParam_hcParameter n O.columnCount O.detExp

/-- The class-sum pairing `⟪x, y⟫_ℂ` on `O.FormV` equals the Petersson pairing of the
forms `ofAlgForm O.paramV 1 x.val` and `ofAlgForm O.paramV 1 y.val` on `stdSpace E n`, multiplied
by `[stdLevel E n : O.levelGroup] · card (WeylIndex n O.columnCount)`. -/
lemma inner_formV_eq_mul_petersson (O : DescentPair E r n) (x y : O.FormV) :
    inner ℂ x y = stdLevelIndex O.levelGroup * Fintype.card (WeylIndex n O.columnCount) *
      (stdSpace E n).petersson (ofAlgForm O.paramV 1 x.val) (ofAlgForm O.paramV 1 y.val) :=
  LevelPlaces.LevelForm.inner_eq_petersson (stdSpace E n) O.isHCParam_paramV x y

/-- The doubled parameter l on W fits the descent pair O: it corresponds to l' = `O.paramV` on V
(`ThetaLift.ParamsCorrespond`: at each infinite place the two satisfy the block rule `Weil.IsBlockRule` for
the weights), the numbering `O.numbering` lists the basis vectors of sign ±1 by decreasing ±l, and
k^± have no column higher than the number r_± of signs ±1. -/
structure FitsParams (O : DescentPair E r n) (l : InfinitePlace E → r → ℤ) where
  /-- The parameters `l` on `W` and `O.paramV` on `V` correspond, for the weights r₋ (the number of
  minus signs of `W`) and ⌊n/2⌋ plus `O.weight`, the weight of `O.u1Char`. -/
  paramsCorrespond :
      ParamsCorrespond (fun _ ↦ negCount O.signs) ((Fintype.card n / 2 : ℕ) + O.weight ·) l O.paramV
        O.signs 1
  /-- At every place the basis vectors `c` of each sign are numbered from `0` by decreasing
  `O.signs c * l w c`. -/
  numbering_eq (w : InfinitePlace E) (c : r) :
      O.numbering c = #{c' : r | O.signs c' = O.signs c ∧ O.signs c * l w c < O.signs c * l w c'}
  /-- `O.colsPlus τ i` vanishes when `i` exceeds the number r₊ of plus signs of `W`. -/
  colsPlus_eq_zero (τ : InfinitePlace E) (i : ℕ) :
      Fintype.card {c // O.signs c = 1} < i → O.colsPlus τ i = 0
  /-- `O.colsMinus τ i` vanishes when `i` exceeds the number r₋ of minus signs of `W`. -/
  colsMinus_eq_zero (τ : InfinitePlace E) (i : ℕ) : negCount O.signs < i → O.colsMinus τ i = 0

/-! ### The action of the real points of `U(V)` -/

/-- The substitution of Fock variables by which y in the compact group U(n)(ℝ) acts on the rows: the
variable (τ, i, a) goes to ∑_j (y_τ)_{j i} X(τ, j, a) if the column a has sign s(a) = 1, and to
∑_j (y_τ⁻¹)_{i j} X(τ, j, a) otherwise. -/
noncomputable def _root_.ThetaLift.fockRowSubst (s : r → ℤˣ) (y : GInf E (1 : n → ℤˣ)) :
    MvPolynomial (InfinitePlace E × n × r) ℂ →ₐ[ℂ] MvPolynomial (InfinitePlace E × n × r) ℂ :=
  aeval fun ((τ, i, a) : InfinitePlace E × n × r) ↦
    if s a = 1 then ∑ j : n, (y τ).val.val j i • X (τ, j, a)
    else ∑ j : n, (y τ)⁻¹.val.val i j • X (τ, j, a)

/-- Let the pair be U(diag s) and the compact group U(n)(ℝ), so that the Fock variables have the
signs s (`NumberFields.realSigns` of `Weil.homSigns s 1`). In its real Weil representation `Weil.realPairWeil`
with first weight the number of negative signs of s and any second weight γ', (1, y) acts on the
Fock vector of a polynomial P by the substitution `ThetaLift.fockRowSubst s y`. -/
lemma _root_.ThetaLift.realPairWeil_one_polyVector (s : r → ℤˣ) (γ' : InfinitePlace E → ℤ)
    (y : GInf E (1 : n → ℤˣ)) (P : MvPolynomial (InfinitePlace E × n × r) ℂ) :
    realPairWeil (fun _ ↦ negCount s) γ' (1, y) (polyVector (realSigns E (homSigns s 1)) P) =
      polyVector (realSigns E (homSigns s 1)) (fockRowSubst s y P) := by
  -- The first weight makes the scalar of `realPairWeil_polyVector` trivial.
  simp [realPairWeil_polyVector, fockRowSubst, negCount, eq_comm (a := (1 : ℤˣ)),
    DiscreteSeries.principalMinor_of_forall_not, Matrix.one_apply]

omit [DecidableEq r] [CMType E] in
/-- Let F be a polynomial in an array of variables with rows (τ, i) and columns h ∈ ℕ. Then
`AutomorphicForm.fockLetters s ord c F` replaces the variable (τ, i, h) by the sum of the X(τ, i, a) with
s a = c and ord a = h. On it the substitution `ThetaLift.fockRowSubst s y` is the substitution
(`MatrixAlgebra.rowSubst`) of yᵀ in the variables of F if c = 1, and of y⁻¹ otherwise. -/
lemma _root_.ThetaLift.fockRowSubst_fockLetters (s : r → ℤˣ) (ord : r → ℕ) (y : GInf E (1 : n → ℤˣ))
    (c : ℤˣ) (F : MatrixPoly ((_ : InfinitePlace E) × n) ℂ) :
    fockRowSubst s y (fockLetters s ord c F) =
      fockLetters s ord c
        (rowSubst (fun τ : InfinitePlace E ↦ if c = 1 then (y τ).val.valᵀ else (y τ)⁻¹.val.val)
          F) := by
  -- Both sides are algebra maps in `F`. Compare the images of a variable after exchanging the sum
  -- over the columns `a` of sign `c` with the sum over the rows.
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  refine AlgHom.congr_fun (algHom_ext fun x ↦ ?_) F
  simp only [AlgHom.comp_apply, fockLetters, rowSubst, fockRowSubst, aeval_X, map_sum, map_smul,
    smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a ha ↦ ?_
  obtain ⟨rfl, -⟩ : s a = c ∧ ord a = x.2 := (mem_filter.1 ha).2
  split_ifs <;> rfl

/-- If the first weight is the number of negative signs of s, then (1, y), y in the compact group
U(n)(ℝ), acts on the Fock vector of `AutomorphicForm.fockLetters s ord c F` by substituting yᵀ in the variables
of F if c = 1, and y⁻¹ otherwise. -/
lemma _root_.ThetaLift.realPairWeil_fockLetters
    (s : r → ℤˣ) (ord : r → ℕ) (γ' : InfinitePlace E → ℤ)
    (y : GInf E 1) (c : ℤˣ) (F : MatrixPoly ((_ : InfinitePlace E) × n) ℂ) :
    realPairWeil (n' := n) (s := s) (fun _ ↦ negCount s) γ' (1, y) (fockLetters s ord c F) =
      fockLetters s ord c
        (rowSubst (fun τ : InfinitePlace E ↦ if c = 1 then (y τ).val.valᵀ else (y τ)⁻¹.val.val)
          F) := by
  rw [realPairWeil_one_polyVector, fockRowSubst_fockLetters]

open scoped Kronecker in
/-- Let O be a descent pair with signs `O.signs` and column numbers k⁺ = `O.colsPlus` and
k⁻ = `O.colsMinus`. Let y lie in `GInf E 1`, the compact group U(n)(ℝ). Let v be a tensor in
V_{k⁺} ⊗ V_{k⁻}, given by its coordinates at pairs of indices of the Weyl module bases
(`SchurModule.WeylIndex`). The substitution `ThetaLift.fockRowSubst O.signs y` sends the Fock polynomial
`O.tensorPoly v` of v to the polynomial of (S_{k⁺}(y) ⊗ S_{k⁻}(y⁻ᵀ)) v. Here S_k is the Schur matrix
`SchurModule.schur k`, the action on the Weyl module V_k. -/
lemma fockRowSubst_tensorPoly (O : DescentPair E r n) (y : GInf E (1 : n → ℤˣ))
    (v : WeylIndex n O.colsPlus × WeylIndex n O.colsMinus → ℂ) :
    fockRowSubst O.signs y (O.tensorPoly v) =
      O.tensorPoly (schur O.colsPlus (fun τ : InfinitePlace E ↦ (y τ).val.val) ⊗ₖ
        schur O.colsMinus (fun τ : InfinitePlace E ↦ (y τ)⁻¹.val.valᵀ) *ᵥ v) := by
  -- Both sides are linear in `v`; on a basis tensor `O.tensorPoly` is a product of two
  -- polynomials, one in the letters of each sign.
  rw [pi_eq_sum_univ' v]
  simp [fockRowSubst_fockLetters, mulVec_sum, sum_prod_type, ← vec_single,
    single_eq_single_vecMulVec_single, letterPoly, -mulVec_single, mulVec_smul,
    kronecker_mulVec_vec, mul_vecMulVec, vecMulVec_mul, vecMul_transpose]

/-- In the real Weil representation `realPairWeil` of the descent pair `O`, with weight
`negCount O.signs` at every place and any weight `γ'`, a real point `y` of U(V) sends the Fock
vector of the polynomial `O.fockPoly (star ξ)` to that of `O.fockPoly (star (ρ(y)ξ))`. Here
ρ = `DiscreteSeries.conjWeylRep` is the action through the conjugate matrices, by which algebraic forms
transform, so that conj(ρ(y)ξ) is the image of conj(ξ) under y. -/
lemma realPairWeil_fockPoly (O : DescentPair E r n) {γ' : InfinitePlace E → ℤ} (y : GInf E 1)
    (ξ : WeylIndex n O.columnCount → ℂ) :
    realPairWeil (s := O.signs) (s' := 1) (fun _ ↦ negCount O.signs) γ' (1, y)
        (O.fockPoly (star ξ)) =
      O.fockPoly (star (conjWeylRep O.columnCount O.detExp y ξ)) := by
  have h_conj : star (conjWeylRep O.columnCount O.detExp y ξ) =
      weylRep O.columnCount O.detExp (fun τ ↦ (y τ).val) *ᵥ star ξ := by
    change star (weylRep _ _ (fun τ ↦ GeneralLinearGroup.map (starRingEnd ℂ) (y τ).val) *ᵥ ξ) = _
    simp [star_mulVec, weylRep_map, ← mulVec_transpose, conjTranspose_transpose, Function.comp_def]
  -- `MixedCartanEmbedding.intertwines` turns the action on `ξ` into a Kronecker product of two
  -- Schur matrices.
  rw [realPairWeil_one_polyVector, h_conj]
  simp only [fockPoly, LinearMap.comp_apply, mulVecLin_apply, fockRowSubst_tensorPoly,
    MixedCartanEmbedding.intertwines]
  rfl

/-! ### Joint harmonics and the edge -/

/-- The product of minors at the infinite place w. Order the rows by decreasing η·l', with
l' = `O.paramV w`, and the columns of sign η by `O.numbering`. It is the product over η = ±1 and
p < n of the minor (the determinant of `ThetaLift.staircaseBlock`) on the first p rows and columns for η,
raised to the power k⁺(w, p) = `O.colsPlus w p` for η = 1 and k⁻(w, p) = `O.colsMinus w p` for
η = −1. -/
noncomputable def productOfMinors (O : DescentPair E r n) (w : InfinitePlace E) :
    MvPolynomial (n × r) ℂ :=
  ∏ η : ℤˣ, ∏ p : Fin (Fintype.card n),
    (staircaseBlock O.signs O.numbering (O.paramV w) η p).det ^
      (if η = 1 then O.colsPlus w else O.colsMinus w) p

omit [DecidableEq n] in
/-- For each place `w` and index `a`, the position `decreasingPosition` of `a` in `O.paramV w` (the
number of entries larger than the one at `a`) is `Fintype.equivFin n a`. Its position in
`-O.paramV w` is the reversed index `(Fintype.equivFin n a).rev`. -/
lemma decreasingPosition_paramV (O : DescentPair E r n) (w : InfinitePlace E) (a : n) :
    decreasingPosition (O.paramV w) a = Fintype.equivFin n a ∧
      decreasingPosition (-O.paramV w) a = (Fintype.equivFin n a).rev := by
  have hf := decreasingPositionEquiv_spec (O.isHCParam_paramV w).1 a
  -- `hcParameter` is strictly decreasing and takes the value `O.paramV w a` at both numbers.
  have h_eq : (Fintype.equivFin n a : ℕ) = decreasingPosition (O.paramV w) a :=
    hcParameter_strictAnti.injective (O.isHCParam_paramV.eq_hcParameter w a)
  simp [Fin.val_rev, h_eq, hf]

/-- The Fock polynomial `O.fockPoly` of `highestVector O.columnCount O.paramV` (the highest vector
of weight `O.columnCount` for the parameter `O.paramV`) is the product over the infinite places w of
the products of minors `O.productOfMinors w`, each in the variables of w. -/
lemma fockPoly_highestVector (O : DescentPair E r n) :
    O.fockPoly (highestVector O.columnCount O.paramV) =
      ∏ w : InfinitePlace E, (O.productOfMinors w).rename (w, ·) := by
  -- An evaluation vector gives a product of powers of minors.
  have h_minors (η : ℤˣ) (k : InfinitePlace E → ℕ → ℕ) (pos : n → ℕ) :
      letterPoly O.signs O.numbering η k (weylEval (fun _ ↦ n) k (permArray fun _ (a : n) ↦ pos a))
        =
        ∏ w : InfinitePlace E, ∏ p : Fin (Fintype.card n),
          rename (w, ·) (of fun i j : Fin p ↦ ∑ a : n, ∑ c : r,
            if pos a = i ∧ O.signs c = η ∧ O.numbering c = j.val then X (a, c) else 0).det ^ k w
              p := by
    simp [letterPoly, weylKernel, highestPoly, permArray, Matrix.map, tableauPoly, minor,
      AlgHom.map_det, rowSubst, ite_and, fockLetters, apply_ite, sum_filter]
  -- `MixedCartanEmbedding.top` sends the highest vector to a tensor of two evaluation vectors.
  simp [productOfMinors, staircaseBlock, decreasingPosition_paramV, fockPoly, highestVector,
    MixedCartanEmbedding.top, prod_mul_distrib, h_minors]

/-- If l fits O, consider the standard Fock dual pair on the variables n × r with signs 1 on the
rows and `O.signs` on the columns and weights r₋ (the number of minus signs) and
−(⌊n/2⌋ + `O.weight w`). For it the product of minors `O.productOfMinors w` is nonzero, harmonic on
both sides, and highest (`IsJointHighest`) for the rows, ordered by `O.paramV w`, of weight the
lowest K-type of this parameter, and for the columns, ordered by −l_w, of weight
`ThetaLift.staircaseWeight`. -/
lemma FitsParams.isJointHighest_productOfMinors {O : DescentPair E r n}
    {l : InfinitePlace E → r → ℤ} (h_fits : O.FitsParams l) (w : InfinitePlace E) :
    (FockDualPair.std 1 O.signs (negCount O.signs)
        (-((Fintype.card n / 2 : ℕ) + O.weight w))).IsJointHighest
      (O.paramV w) (-l w) (O.productOfMinors w) (toHCParam 1 (O.paramV w)).lowestKType
      (staircaseWeight n O.signs O.numbering
        (fun η : ℤˣ ↦ if η = 1 then O.colsPlus w else O.colsMinus w)
        (-((Fintype.card n / 2 : ℕ) + O.weight w))) := by
  refine isJointHighest_prod_det_pow_staircaseWeight
    (h_fits.paramsCorrespond w).hasGap_left.injective
    (O.isHCParam_paramV w).1 (h_fits.numbering_eq w) _ (fun η ↦ ?_) ?_ fun a ↦ ?_
  · -- No minor is larger than the number of columns of its sign.
    fin_cases η
    exacts [fun i hi _ ↦ h_fits.colsPlus_eq_zero w i hi,
      fun i hi _ ↦ h_fits.colsMinus_eq_zero w i hi]
  · -- Minors of opposite signs fit into the rows, as `r₊ + r₋ = card r < card n`.
    have h_signs : card {c // O.signs c = 1} + negCount O.signs = card r := by
      simpa [Fintype.card_subtype, negCount] using card_congr (.sigmaFiberEquiv O.signs)
    have h_rank : card r < card n := O.rank_lt
    intro i j hij
    by_cases hi : card {c // O.signs c = 1} < i
    · exact Or.inl (h_fits.colsPlus_eq_zero w i hi)
    · exact Or.inr (h_fits.colsMinus_eq_zero w j (by omega))
  · -- The weight on the rows is the lowest K-type of `O.paramV w`: unfold both and split the sum
    -- over the minors of sign `-1`, using that the orders of `± O.paramV w` are reverse.
    have h_lt : decreasingPosition (O.paramV w) a < card n := by simp [decreasingPosition_paramV]
    have h_split :
        ∑ i ∈ Ico 1 (card n - decreasingPosition (O.paramV w) a), (O.colsMinus w i : ℤ) +
            ∑ i ∈ Ico (decreasingPosition (-O.paramV w) a + 1) (card n), (O.colsMinus w i : ℤ) =
          ∑ i ∈ Ico 1 (card n), (O.colsMinus w i : ℤ) := by
      have h_rev : decreasingPosition (-O.paramV w) a + 1 = card n - decreasingPosition (O.paramV w)
        a := by
        grind [decreasingPosition_paramV]
      rw [h_rev, sum_Ico_consecutive _ (by omega) (by omega)]
    simp [subtype_card, Int.units_ne_iff_eq_neg, vacuumWeight, detExp, sum_Ico_reflect,
      diagramWeight_apply, ← Ico_succ_left_eq_Ioo, O.isHCParam_paramV.lowestKType_eq,
      sum_add_distrib, negCount, rankAt]
    omega

omit [DecidableEq n] in
/-- Matched rows and columns have the same position in the order for the column sign. -/
private lemma FitsParams.decreasingPosition_eq_numbering_of_isMatchedPair
    {O : DescentPair E r n} {l : InfinitePlace E → r → ℤ} (h_fits : O.FitsParams l)
    (w : InfinitePlace E) {a : n} {c : r}
    (h_pair : (FockDualPair.std 1 O.signs (negCount O.signs)
        (-((card n / 2 : ℕ) + O.weight w))).IsMatchedPair (O.paramV w) (-l w) a c) :
    decreasingPosition ((O.signs c).val • O.paramV w) a = O.numbering c := by
  classical
  let γ : ℤ := (card n / 2 : ℕ) + O.weight w
  let A : n → ℤ := shiftedEntry (negCount O.signs) (card r) (O.paramV w)
  let C : r → ℤ := shiftedEntry γ (card n) (l w)
  have hm := h_fits.paramsCorrespond.isMatch w
  have h_rank : (card r : ℤ) ≤ card n := by exact_mod_cast O.rank_lt.le
  let δ : ℤ := (card n : ℤ) - card r
  have hδ : 0 ≤ δ := sub_nonneg.mpr h_rank
  have h_match (b : n) (d : r) :
      (FockDualPair.std 1 O.signs (negCount O.signs) (-γ)).IsMatchedPair (O.paramV w) (-l w) b d ↔
        A b = C d ∧ δ < (O.signs d : ℤ) * A b := by
    simpa [δ, A, C, abs_of_nonneg hδ] using
      (isMatchedPair_std_iff (t := (1 : n → ℤˣ)) (s := O.signs)
        (γ := (negCount O.signs : ℤ)) (γ' := γ) (l := l w) (l' := O.paramV w) b d)
  have hc := (h_match a c).1 h_pair
  have h_cols (d : r) : ∃ b : n,
      (FockDualPair.std 1 O.signs (negCount O.signs) (-γ)).IsMatchedPair (O.paramV w) (-l w) b d := by
    obtain ⟨b, hb⟩ := hm.exists_row_of_le O.rank_lt.le d
    exact ⟨b, (isMatchedPair_std_iff b d).2 hb⟩
  choose f hf using h_cols
  have hf_eq (d : r) := ((h_match _ _).1 (hf d)).1
  have h_row_order (b : n) :
      ((O.signs c).val • O.paramV w) a < ((O.signs c).val • O.paramV w) b ↔
        (O.signs c : ℤ) * A a < (O.signs c : ℤ) * A b := by
    simp only [A, shiftedEntry, Pi.smul_apply, _root_.smul_eq_mul, mul_add, mul_sub]
    omega
  have h_col_order (d : r) :
      (O.signs c : ℤ) * l w c < (O.signs c : ℤ) * l w d ↔
        (O.signs c : ℤ) * C c < (O.signs c : ℤ) * C d := by
    simp only [C, shiftedEntry, mul_add, mul_sub]
    omega
  rw [decreasingPosition, h_fits.numbering_eq w c, eq_comm]
  refine Finset.card_bij (fun d _ ↦ f d) ?_ ?_ ?_
  · intro d hd
    have hd' := (Finset.mem_filter.1 hd).2.2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [h_row_order (f d), hf_eq, hc.1]
    exact (h_col_order d).1 hd'
  · intro d _ e _ h
    exact hm.col_eq_of_isMatchedPair (hf d) (h.symm ▸ hf e)
  · intro b hb
    have h_outer := (h_row_order b).1 (Finset.mem_filter.1 hb).2
    have h_big : δ < (O.signs c : ℤ) * A b := hc.2.trans h_outer
    have h_not_small : ¬ |A b| < δ := by
      rcases Int.units_eq_one_or (O.signs c) with hs | hs
      · simp [hs] at h_big
        linarith [le_abs_self (A b)]
      · simp [hs] at h_big
        linarith [neg_le_abs (A b)]
    have h_rows := (isMatch_std_iff.1 hm).2.2.1 b
    obtain ⟨d, hd⟩ := h_rows.resolve_right h_not_small
    have hd_pair := (isMatchedPair_std_iff b d).2 hd
    have hd' := (h_match b d).1 hd_pair
    have h_sign : O.signs d = O.signs c := by
      rcases Int.units_eq_one_or (O.signs d) with hd₁ | hd₁ <;>
        rcases Int.units_eq_one_or (O.signs c) with hc₁ | hc₁ <;>
        simp [hd₁, hc₁] at h_big hd' ⊢ <;> linarith
    refine ⟨d, Finset.mem_filter.2 ⟨Finset.mem_univ _, h_sign, (h_col_order d).2 ?_⟩,
      hm.row_eq_of_isMatchedPair (hf d) hd_pair⟩
    rwa [← hc.1, ← hd'.1]

omit [DecidableEq n] in
/-- The staircase product evaluates to one at the matching point. -/
private lemma FitsParams.eval_productOfMinors_matchingPoint {O : DescentPair E r n}
    {l : InfinitePlace E → r → ℤ} (h_fits : O.FitsParams l) (w : InfinitePlace E) :
    eval ((FockDualPair.std 1 O.signs (negCount O.signs)
        (-((card n / 2 : ℕ) + O.weight w))).matchingPoint (O.paramV w) (-l w))
      (O.productOfMinors w) = 1 := by
  classical
  let T : FockDualPair (1 : n → ℤˣ) O.signs (n × r) :=
    FockDualPair.std 1 O.signs (negCount O.signs) (-((card n / 2 : ℕ) + O.weight w))
  let point := T.matchingPoint (O.paramV w) (-l w)
  have hm := h_fits.paramsCorrespond.isMatch w
  change eval point (O.productOfMinors w) = 1
  rw [productOfMinors, map_prod]
  refine Finset.prod_eq_one fun η _ ↦ ?_
  rw [map_prod]
  refine Finset.prod_eq_one fun p _ ↦ ?_
  rw [map_pow]
  by_cases hp : (p : ℕ) ≤ card {c // O.signs c = η}
  · have h_inj := (h_fits.paramsCorrespond w).hasGap_left.injective
    obtain ⟨f, hf⟩ := exists_equiv_fin_eq_card_filter_lt h_inj (h_fits.numbering_eq w) η
    let M := staircaseBlock O.signs O.numbering (O.paramV w) η p
    have h_one : (M.map (eval point)) = 1 := by
      ext i j
      let c₀ := f.symm ⟨j, j.isLt.trans_le hp⟩
      let c : r := c₀.val
      have hc : O.signs c = η := c₀.prop
      have hc_pos : O.numbering c = j := by
        rw [← hf c₀]
        exact congrArg Fin.val (f.apply_symm_apply _)
      have h_col (d : r) : O.signs d = η ∧ O.numbering d = j ↔ d = c := by
        constructor
        · rintro ⟨hd, hd_pos⟩
          exact congrArg Subtype.val (f.injective (Fin.ext ((hf ⟨d, hd⟩).trans (hd_pos.trans (hc_pos.symm.trans (hf c₀).symm)))))
        · rintro rfl
          exact ⟨hc, hc_pos⟩
      obtain ⟨a, ha⟩ := hm.exists_row_of_le O.rank_lt.le c
      have ha_pair : T.IsMatchedPair (O.paramV w) (-l w) a c := (isMatchedPair_std_iff a c).2 ha
      have ha_pos := h_fits.decreasingPosition_eq_numbering_of_isMatchedPair w ha_pair
      rw [hc, hc_pos] at ha_pos
      simp only [M, staircaseBlock, Matrix.map_apply, Matrix.of_apply, map_sum, h_col]
      simp only [ite_and, apply_ite, eval_X, map_zero, sum_ite_irrel, sum_const_zero, Fintype.sum_ite_eq']
      have h_point (b : n) : point (b, c) =
          if T.IsMatchedPair (O.paramV w) (-l w) b c then 1 else 0 := rfl
      rw [Finset.sum_eq_single a]
      · rw [h_point, ite_eq_left ha_pair, ha_pos, Matrix.one_apply]
        by_cases hij : i = j
        · subst j
          simp
        · have hji : (j : ℕ) ≠ (i : ℕ) := fun h ↦ hij (Fin.ext h.symm)
          simp [hij, hji]
      · intro b _ hne
        have h_not : ¬ T.IsMatchedPair (O.paramV w) (-l w) b c :=
          fun hb ↦ hne (hm.row_eq_of_isMatchedPair hb ha_pair)
        simp [h_point, h_not]
      · simp
    rw [RingHom.map_det]
    change (M.map (eval point)).det ^ _ = 1
    rw [h_one, det_one, one_pow]
  · have hp' := Nat.lt_of_not_ge hp
    have h_exp : (if η = 1 then O.colsPlus w else O.colsMinus w) p = 0 := by
      rcases Int.units_eq_one_or η with rfl | rfl
      · simpa using h_fits.colsPlus_eq_zero w p hp'
      · simpa using h_fits.colsMinus_eq_zero w p hp'
    rw [h_exp, pow_zero]

omit [DecidableEq n] in
/-- The ordered staircase minors and the matched layer minors give the same polynomial. -/
private lemma FitsParams.productOfMinors_eq_matchedLayerMinorProd {O : DescentPair E r n}
    {l : InfinitePlace E → r → ℤ} (h_fits : O.FitsParams l) (w : InfinitePlace E) :
    O.productOfMinors w =
      (FockDualPair.std 1 O.signs (negCount O.signs) (-((card n / 2 : ℕ) + O.weight w))).matchedLayerMinorProd (O.paramV w) (-l w) := by
  classical
  have hm := h_fits.paramsCorrespond.isMatch w
  simpa only [matchingScalar, h_fits.eval_productOfMinors_matchingPoint w,
    hm.eval_matchingPoint_matchedLayerMinorProd, div_one, one_smul] using
    hm.eq_smul_matchingScalar
      (h_fits.isJointHighest_productOfMinors w).isPreJointHarmonic
      hm.isJointHarmonic_matchedLayerMinorProd.isJointHighest.isPreJointHarmonic

omit [DecidableEq n] in
/-- If l fits O, the lowest K-type of −l_w on W is `ThetaLift.staircaseWeight`, the column weight of the
staircase, that is, of the product over both signs and all p < n of the leading p × p minors to the
powers k⁺(p) = `O.colsPlus w p` (sign 1) and k⁻(p) = `O.colsMinus w p` (sign −1), for the weight
−(⌊n/2⌋ + `O.weight w`). -/
lemma FitsParams.lowestKType_eq_staircaseWeight {O : DescentPair E r n}
    {l : InfinitePlace E → r → ℤ} (h_fits : O.FitsParams l) (w : InfinitePlace E) (c : r) :
    (toHCParam O.signs (-l w)).lowestKType c =
      staircaseWeight n O.signs O.numbering
        (fun η : ℤˣ ↦ if η = 1 then O.colsPlus w else O.colsMinus w)
        (-((Fintype.card n / 2 : ℕ) + O.weight w)) c := by
  classical
  have h_highest := (h_fits.paramsCorrespond.isMatch w).isJointHarmonic_matchedLayerMinorProd
  rw [← h_fits.productOfMinors_eq_matchedLayerMinorProd w] at h_highest
  have h_ne := h_highest.isJointHighest.ne_zero
  have h_torus := h_highest.isJointHighest.isKHighest_cols.1 c
  have h_staircase := (h_fits.isJointHighest_productOfMinors w).isKHighest_cols.1 c
  exact Int.cast_injective ((smul_left_inj h_ne).1 (h_torus.symm.trans h_staircase))

/-- If l fits O, the product of minors at w is a joint harmonic for (V, W), with weights r₋ (the
number of minus signs of W) and −(⌊n/2⌋ + `O.weight w`) and parameters `O.paramV w` and −l_w. -/
lemma FitsParams.isJointHarmonic_productOfMinors {O : DescentPair E r n}
    {l : InfinitePlace E → r → ℤ} (h_fits : O.FitsParams l) (w : InfinitePlace E) :
    IsJointHarmonic
      (FockDualPair.std 1 O.signs (negCount O.signs) (-((Fintype.card n / 2 : ℕ) + O.weight w)))
      (O.paramV w) (-l w) (O.productOfMinors w) := by
  rw [h_fits.productOfMinors_eq_matchedLayerMinorProd w]
  exact (h_fits.paramsCorrespond.isMatch w).isJointHarmonic_matchedLayerMinorProd

/-- Let the parameter l fit O, let l' = `O.paramV`, let r₋ be the number of minus signs of W and
γ_w = ⌊n/2⌋ + `O.weight w`. There are polynomials Φ_w, one for each infinite place w, such that
Φ_w is a joint harmonic for (V, W) with weights r₋, −γ_w and parameters l'_w, −l_w, and the
polynomial `O.fockPoly` of the highest vector of l' is the product of the Φ_w, each in the variables
of w. Moreover, the lowest K-type of −l_w is `ThetaLift.staircaseWeight`, the column weight of a product
of leading p × p minors of the two signs to the powers k⁺ = `O.colsPlus w` and k⁻ = `O.colsMinus w`.
-/
lemma FitsParams.exists_isJointHarmonic (O : DescentPair E r n) {l : InfinitePlace E → r → ℤ}
    (h_fits : O.FitsParams l) :
    (∃ Φ : InfinitePlace E → MvPolynomial (n × r) ℂ,
      (∀ w : InfinitePlace E, IsJointHarmonic
        (FockDualPair.std 1 O.signs (negCount O.signs) (-((Fintype.card n / 2 : ℕ) + O.weight w)))
        (O.paramV w) (-l w) (Φ w)) ∧
      O.fockPoly (highestVector O.columnCount O.paramV) = ∏ w : InfinitePlace E,
        (Φ w).rename (w, ·)) ∧
    ∀ (w : InfinitePlace E) (c : r), (toHCParam O.signs (-l w)).lowestKType c =
      staircaseWeight n O.signs O.numbering
        (fun η : ℤˣ ↦ if η = 1 then O.colsPlus w else O.colsMinus w)
        (-((Fintype.card n / 2 : ℕ) + O.weight w)) c :=
  ⟨⟨O.productOfMinors, h_fits.isJointHarmonic_productOfMinors, O.fockPoly_highestVector⟩,
    h_fits.lowestKType_eq_staircaseWeight⟩

variable (O : DescentPair E r n) [WeilData E]

/-- Suppose W has positive rank (`Nonempty r`) and l fits the descent pair O (`O.FitsParams l`). Let
v⁺ = `DiscreteSeries.highestVector` for l' = `O.paramV`, and let P_{v⁺} be its polynomial `O.fockPoly`. Then
the Fock vector of P_{v⁺} is an edge from `AutomorphicForm.typeKernel l O.signs` to `AutomorphicForm.typeKernel O.paramV 1`.
Here `AutomorphicForm.typeKernel` is the product over the infinite places of the discrete series kernels, and an
edge (`ThetaLift.IsEdge`) is a half edge in both directions between two such kernels. -/
lemma FitsParams.isEdge [Nonempty r] {l : InfinitePlace E → r → ℤ} (h_fits : O.FitsParams l) :
    IsEdge
      (realPairWeil (fun _ ↦ negCount O.signs)
        fun w : InfinitePlace E ↦ (Fintype.card n / 2 : ℕ) + O.weight w)
      (FormKernel.ofHC l O.signs)
      (FormKernel.ofWeight (s := (1 : n → ℤˣ)) O.columnCount O.detExp O.isHCParam_paramV)
      (O.fockPoly (highestVector O.columnCount O.paramV)) := by
  have : Nonempty n := .map O.incl inferInstance
  rw [O.fockPoly_highestVector]
  exact isEdge_of_isJointHarmonic h_fits.isJointHarmonic_productOfMinors

end ThetaLift.DescentPair

end
