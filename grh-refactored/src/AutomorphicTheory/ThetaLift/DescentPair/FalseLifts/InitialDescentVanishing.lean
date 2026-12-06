module

public import AutomorphicTheory.ThetaLift.DescentPair.FalseLifts.DescentKernelAverages

/-!
# Descent at the bottom of the tower

Local block calculations and the vanishing argument at the bottom of the theta tower.

## Relation to the literature

Source: undetermined. The formulas establish vanishing at the initial descent of the tower.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil Weil

@[expose] public section

open ThetaLift

open Exchange

open PoincareMap

open FiniteGL

noncomputable section

namespace ThetaLift

open Matrix NumberField Finset IsLocalRing Valued Space stdLevel Gf SiegelWeil Fock Rows Filter

end ThetaLift
namespace ThetaLift.DescentPair
open Matrix NumberField Finset IsLocalRing Valued Space stdLevel Gf SiegelWeil Fock Rows Filter

variable {E r n : Type} [Field E] [CMType E] [DecidableEq n] [Fintype n]
  [Fintype r] [DecidableEq r] {O : DescentPair E r n}

variable [WeilData E] (u : (WeylIndex n O.columnCount → ℂ) →ₗ[ℂ] ℂ)
  (P : MvPolynomial (InfinitePlace E × n × r) ℂ) (g : G E O.signs)

variable [DecidableEq O.ChosenIndex]
section

omit [WeilData E]

/-- A descent pair `O` has two families of split places, the chosen places and a set `Q`, residue
characters `χ_w = O.tamePart w`, and a space `O.FormV` of forms on its space `V` of rank `n` with a
fixed weight and level. For a row `λ` over the residue field `k_w` of a chosen place `w`, the
hyperplane sum is `∑ χ_w(det s)⁻¹ s` over the group `hyperplaneGroup λ` of the invertible matrices
`s = 1 + v λ`, with `v` any column. The group `∏_w GL_r(k_w)` acts on these forms by
`O.formAction`: `(s_w)` acts as `∏_w χ_w(det s_w)` times right translation by an element of the
maximal level whose reductions are `diag(s_w, 1)` at the chosen places and `1` at `Q`. Suppose that
the product of the hyperplane sums of rows `λ_w`, not all zero, always kills `y`. Then the
hyperplane sum of `l ≠ 0` at the place of index `i` alone kills `y`. -/
lemma sum_formAction_mulSingle_eq_zero {y : O.FormV} (h_sums : O.HyperplaneSumsAnnihilate y)
    (i : O.ChosenIndex) {l : r → ResField (O.chosenPlace i)} (hl : l ≠ 0) :
    ∑ s : hyperplaneGroup l,
      (O.tamePart (O.chosenPlace i))⁻¹ s.val.val.det • O.formAction (Pi.mulSingle i s.val) y =
        0 := by
  -- Take the row `l` at the place `O.chosenPlace i` and the zero row, whose hyperplane sum is `1`,
  -- at the other chosen places.
  let rows : ∀ j : O.ChosenIndex, r → ResField (O.chosenPlace j) := Pi.single i l
  have h_family : (fun j ↦ hyperplaneSum (O.tamePart (O.chosenPlace j)) (rows j)) =
      Pi.mulSingle i (hyperplaneSum (O.tamePart (O.chosenPlace i)) l) := by
    ext1 j
    obtain rfl | hj := eq_or_ne j i <;> simp [rows, hyperplaneSum_zero, *]
  have h_sum : O.formAction.asAlgebraHom
      (piTensorElem fun j ↦ hyperplaneSum (O.tamePart (O.chosenPlace j)) (rows j)) y = 0 :=
    h_sums i rows (by simpa [rows] using hl)
  rwa [h_family, asAlgebraHom_piTensorElem_mulSingle, asAlgebraHom_hyperplaneSum] at h_sum

/-- For a block `s` at the single place `O.placeAt j` of index `j`, `O.blockAction` sends `y` to
`χ_w(det s)⁻¹` times `O.formAction` of the chosen-place part of `Pi.mulSingle j s` applied to `y`,
where `χ_w = O.tamePart (O.placeAt j)`. -/
lemma blockAction_mulSingle [DecidableEq O.TwistIndex] (j : O.ChosenIndex ⊕ O.TwistIndex)
    (s : GL r (ResField (O.placeAt j))) (y : O.FormV) :
    O.blockAction (Pi.mulSingle j s) y = (O.tamePart (O.placeAt j))⁻¹ s.val.det •
      O.formAction (fun i : O.ChosenIndex ↦
        Pi.mulSingle (M := fun j' : O.ChosenIndex ⊕ O.TwistIndex ↦ GL r (ResField (O.placeAt j')))
          j s (Sum.inl i)) y := by
  rw [blockAction, Fintype.prod_eq_single j fun i hi ↦ by simp [Pi.mulSingle_eq_of_ne hi],
    Pi.mulSingle_eq_same]

/-- Let `w = O.placeAt (.inl i)` be the chosen place of index `i`, and `s` in `GL_r` of its residue
field. Then `O.blockAction` of the block `s` at `w` (and `1` elsewhere) on the form `y` is
`χ_w(det s)⁻¹` times `O.formAction` of `s` at `w` on `y`. -/
lemma blockAction_mulSingle_inl [DecidableEq O.TwistIndex] (i : O.ChosenIndex)
    (s : GL r (ResField (O.placeAt (.inl i)))) (y : O.FormV) :
    O.blockAction (Pi.mulSingle (.inl i) s) y =
      (O.tamePart (O.placeAt (.inl i)))⁻¹ s.val.det • O.formAction (Pi.mulSingle i s) y := by
  -- `Pi.mulSingle` is an update of `1`, and updates commute with restriction along `Sum.inl`.
  have h_part : (fun i' : O.ChosenIndex ↦ Pi.mulSingle
      (M := fun j ↦ GL r (ResField (O.placeAt j))) (.inl i) s (.inl i')) = Pi.mulSingle i s :=
    Function.update_comp_eq_of_injective' (β := fun j ↦ GL r (ResField (O.placeAt j))) 1
      Sum.inl_injective i s
  rw [blockAction_mulSingle, h_part]
  rfl

/-- For a block `s` at the place `O.placeAt (.inr i)` of `Q` and the identity at the other places,
`O.blockAction` sends `y` to `(O.tamePart (O.placeAt (.inr i)))⁻¹ (det s) • y`. -/
lemma blockAction_mulSingle_inr [DecidableEq O.TwistIndex] (i : O.TwistIndex)
    (s : GL r (ResField (O.placeAt (.inr i)))) (y : O.FormV) :
    O.blockAction (Pi.mulSingle (.inr i) s) y = (O.tamePart (O.placeAt (.inr i)))⁻¹ s.val.det •
      y := by
  have h_one : (fun i' : O.ChosenIndex ↦ Pi.mulSingle
      (M := fun j ↦ GL r (ResField (O.placeAt j))) (.inr i) s (.inl i')) = (1 : O.ChosenGL r) :=
    funext fun _ ↦ Pi.mulSingle_eq_of_ne Sum.inl_ne_inr _
  rw [blockAction_mulSingle, h_one, map_one, Module.End.one_apply]

/-- Assume `χ_w ≠ 1` for `w ∈ Q`. Assume also `O.HyperplaneSumsAnnihilate y`: for rows `λ_w` at the
chosen places, not all zero, the product of the sums `∑ χ_w(det s)⁻¹ s` kills `y`, with
`s = 1 + v λ_w` invertible and `v` any column. Then at `w = O.placeAt j` and for a row `l ≠ 0`, the
sum of `O.blockAction s y = χ_w(det s)⁻¹ s̄ y` over `s` in `hyperplaneGroup l` is zero. Here `s̄` is
`s` at a chosen place and `1` at a place of `Q`. -/
lemma sum_blockAction_eq_zero {y : O.FormV} [DecidableEq O.TwistIndex]
    (hQ : ∀ i : O.TwistIndex, O.tamePart (O.twistPlace i) ≠ 1)
    (h_sums : O.HyperplaneSumsAnnihilate y) (j : O.ChosenIndex ⊕ O.TwistIndex)
    {l : r → ResField (O.placeAt j)} (hl : l ≠ 0) :
    ∑ s : hyperplaneGroup l, O.blockAction (Pi.mulSingle j s.val) y = 0 := by
  obtain i | i := j
  · simp_rw [blockAction_mulSingle_inl]
    exact sum_formAction_mulSingle_eq_zero h_sums i hl
  · -- At a place of `Q` a character sum remains.
    have hχ : O.tamePart (O.placeAt (.inr i)) ≠ 1 := hQ i
    simp_rw [blockAction_mulSingle_inr]
    rw [← sum_smul, sum_inv_det_hyperplaneGroup_eq_zero hχ hl, zero_smul]

omit [DecidableEq O.ChosenIndex] in
/-- A row shear lifting an invertible residue matrix is integral and invertible. -/
lemma isUnit_oneAddEmbeddedOuterProduct_of_residue {j : O.ChosenIndex ⊕ O.TwistIndex}
    (v : r → LocInt (O.placeAt j)) (l : n → LocInt (O.placeAt j))
    {s : GL r (ResField (O.placeAt j))}
    (hs : s.val = 1 + vecMulVec (residue _ ∘ v) ((residue _ ∘ l) ∘ O.incl)) :
    IsUnit (oneAddEmbeddedOuterProduct O.incl v l).det := by
  let res : LocInt (O.placeAt j) →+* ResField (O.placeAt j) := residue _
  have h_det : res (oneAddEmbeddedOuterProduct O.incl v l).det = s.val.det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, map_oneAddEmbeddedOuterProduct, det_oneAddEmbeddedOuterProduct, hs]
  exact (isUnit_map_iff (residue _) _).1 (h_det.trans_ne s.det_ne_zero).isUnit

/-- The standard-level element whose component at `j` is the invertible matrix
`oneAddEmbeddedOuterProduct O.incl v l`, with identity at the other specified places.
Formerly `singleShearLevel`, this realizes the local update on a single component. -/
noncomputable def stdLevelAtPlaceOuterProduct [DecidableEq O.TwistIndex] {j : O.ChosenIndex ⊕ O.TwistIndex}
    (v : r → LocInt (O.placeAt j)) (l : n → LocInt (O.placeAt j))
    (h : IsUnit (oneAddEmbeddedOuterProduct O.incl v l).det) : stdLevel E n :=
  O.assembleStdLevel (Pi.mulSingle j (GeneralLinearGroup.mk'' (oneAddEmbeddedOuterProduct O.incl v l) h))

/-- Let `l` be an annihilating row for `z` at the place `w` of index `j`: an integral row with
`l z = 0` at `w` whose part `λ`, the entries indexed by `O.incl`, is not `≡ 0`, and whose other
entries are `≡ 0` if `w ∈ Q`. Let `s = 1 + v λ` be invertible over the residue field, for some
column `v`. Let `h = stdLevelAtPlaceOuterProduct v l ...` in the maximal level `stdLevel E n`.
Then `h z` and `z` have the same components at the places of `O` and right translation of `y` by `h` gives the form
`O.blockAction s y = χ_w(det s)⁻¹ s̄ y` of `s` at `w`. Here `s̄` is `s`, acting by `O.formAction`,
if `w` is a chosen place, and is `1` if `w ∈ Q`. -/
lemma stdLevelAtPlaceOuterProduct_spec [DecidableEq O.TwistIndex] {z : n × r → 𝔸f E}
    {j : O.ChosenIndex ⊕ O.TwistIndex} {l : n → LocInt (O.placeAt j)}
    (hl : IsAnnihilatingRow O.incl j.isLeft (matrixAt (O.placeAt j) z) l)
    {s : GL r (ResField (O.placeAt j))}
    (v : r → LocInt (O.placeAt j))
    (hs : s.val = 1 + vecMulVec (residue _ ∘ v) ((residue _ ∘ l) ∘ O.incl))
    (y : O.FormV) :
    let h := stdLevelAtPlaceOuterProduct v l (isUnit_oneAddEmbeddedOuterProduct_of_residue v l hs)
    idem O.places • leftMul E r n h z = idem O.places • z ∧
      (O.blockAction (Pi.mulSingle j s) y).val = algFormRep O.columnCount O.detExp h y.val := by
  let res : LocInt (O.placeAt j) →+* ResField (O.placeAt j) := residue _
  have h_unit := isUnit_oneAddEmbeddedOuterProduct_of_residue v l hs
  let τ : ∀ i, GL n (LocInt (O.placeAt i)) := Pi.mulSingle j (.mk'' (oneAddEmbeddedOuterProduct O.incl v l) h_unit)
  let h := stdLevelAtPlaceOuterProduct v l h_unit
  have h_at j : h.val.atPlace (O.placeAt j) = _ := assembleStdLevel_spec τ j
  have h_red_self : (stdLevel.reduceAt (O.placeAt j) h).val = oneAddEmbeddedOuterProduct O.incl (res ∘ v)
    (res ∘ l) := by
    simp only [reduceAt_eq_of_atPlace (h_at j), τ, Pi.mulSingle_eq_same]
    exact map_oneAddEmbeddedOuterProduct O.incl res v l
  have h_red_ne {i : O.ChosenIndex ⊕ O.TwistIndex} (hi : i ≠ j) :
      stdLevel.reduceAt (O.placeAt i) h = 1 := by simp [reduceAt_eq_of_atPlace (h_at i), τ, hi]
  refine ⟨idem_smul_eq_of_matrixAt_eq fun i ↦ ?_,
    smul_chosenGLRep_eq_apply_of_triangular y h (Pi.mulSingle j s) (fun i ↦ ?_) fun i ↦ ?_⟩
  · -- The row `l` annihilates the component of `z` at `w`, so the shear fixes it.
    rw [matrixAt_leftMul, h_at]
    obtain rfl | hi := eq_or_ne i j
    · simp only [τ, Pi.mulSingle_eq_same]
      change (oneAddEmbeddedOuterProduct O.incl v l).map (LocInt _).subtype * matrixAt (O.placeAt i) z = _
      rw [map_oneAddEmbeddedOuterProduct]
      exact oneAddEmbeddedOuterProduct_mul_eq_self_of_vecMul_eq_zero O.incl hl.vecMul_eq_zero
    · simp [τ, hi]
  · -- The reduction of the shear is block upper triangular with first block `s`.
    obtain rfl | hi := eq_or_ne (Sum.inl i) j
    · rw [h_red_self, Pi.mulSingle_eq_same, hs, oneAddEmbeddedOuterProduct_mul_inclMatrix]
    · simp only [h_red_ne hi, Pi.mulSingle_eq_of_ne hi, Units.val_one, Matrix.one_mul,
        Matrix.mul_one]
  · -- At a place of `Q` the entries of `l` outside `O.incl` reduce to `0`, so the reduction of the
    -- shear is block lower triangular.
    obtain rfl | hi := eq_or_ne (Sum.inr i) j
    · rw [h_red_self, Pi.mulSingle_eq_same, hs]
      exact transpose_oneAddEmbeddedOuterProduct_mul_inclMatrix _ _ (hl.residue_eq_zero Bool.false_ne_true)
    · simp only [h_red_ne hi, Pi.mulSingle_eq_of_ne hi, Units.val_one, transpose_one,
        Matrix.one_mul, Matrix.mul_one]

end

/-- **Points without an integral block ratio.** Let `O` be a descent pair, with spaces `W` and `V`,
chosen places, a second set `Q` of places and residue characters `χ_w`, with `χ_w ≠ 1` for `w ∈ Q`.
Let the hyperplane sums annihilate the form `y` on `V`: for rows `λ_w` over the residue fields of
the chosen places, not all zero, the product of the sums `∑ χ_w(det s)⁻¹ s` over the invertible
`s = 1 + v λ_w` kills `y`. Suppose that at some place `w` of `O` the component of `z` has no
integral block ratio: it is false that its rows `O.incl` form an invertible block `z'` such that,
for the other rows `z''`, the matrix `z'' z'⁻¹` is integral, and `≡ 0` if `w` is chosen. Then
`B(1_C, y) = 0` for the class `C` of `z` modulo any idele `t` at the places of `O`. Here
`B(Ψ, y) = descentPairing u P g Ψ y` is the value at the adelic point `g` of `U(W)` of the theta
lift, by the datum `v_P ⊗ Ψ ⊗ vac`, of the conjugate of the matrix coefficient of `y` for the linear
functional `u`. -/
lemma descentPairing_eq_zero_of_not_hasIntegralBlockRatio {y : O.FormV}
    (hQ : ∀ i : O.TwistIndex, O.tamePart (O.twistPlace i) ≠ 1)
    (h_sums : O.HyperplaneSumsAnnihilate y) {z : n × r → 𝔸f E} {j : O.ChosenIndex ⊕ O.TwistIndex}
    (hz : ¬HasIntegralBlockRatio O.incl j.isLeft (matrixAt (O.placeAt j) z)) (t : (𝔸f E)ˣ) :
    descentPairing u P g (cosetIndicator O.places t z) y = 0 := by
  classical
  obtain ⟨l, hl⟩ := exists_isAnnihilatingRow_of_not_hasIntegralBlockRatio hz
  let l₀ (b : r) : ResField (O.placeAt j) := residue _ (l (O.incl b))
  let B : O.FormV →ₗ⋆[ℂ] ℂ := descentPairing u P g (cosetIndicator O.places t z)
  -- For each `s = 1 + v λ` some element `h` of the maximal level preserves the class of `z` and
  -- acts on `y` through `s`. So each term of the vanishing sum over `s` pairs as `y` does.
  have h_term (s : hyperplaneGroup l₀) : B (O.blockAction (Pi.mulSingle j s.val) y) = B y := by
    let res : LocInt (O.placeAt j) →+* ResField (O.placeAt j) := residue _
    obtain ⟨v₀, hs⟩ : ∃ v₀, s.val.val = 1 + vecMulVec v₀ ((res ∘ l) ∘ O.incl) := s.prop
    obtain ⟨v, rfl⟩ : ∃ v, res ∘ v = v₀ := residue_surjective.comp_left _
    let h := stdLevelAtPlaceOuterProduct v l (isUnit_oneAddEmbeddedOuterProduct_of_residue v l hs)
    obtain ⟨h_fix, h_act⟩ := stdLevelAtPlaceOuterProduct_spec hl v hs y
    change idem O.places • leftMul E r n h z = idem O.places • z at h_fix
    simpa only [cosetIndicator_leftMul_inv_of_fixed t h_fix] using
      descentPairing_translate u P g h (cosetIndicator O.places t z) h_act
  refine (smul_eq_zero_iff_right (Fintype.card_ne_zero (α := hyperplaneGroup l₀))).1 ?_
  calc Fintype.card (hyperplaneGroup l₀) • B y
      = ∑ s : hyperplaneGroup l₀, B (O.blockAction (Pi.mulSingle j s.val) y) := by simp [h_term]
    _ = 0 := by rw [← map_sum, sum_blockAction_eq_zero hQ h_sums j hl.residue_ne_zero, map_zero]

/-- **The bottom of the tower.** Let `O` be a descent pair: spaces `W = O.W` and `V = stdSpace E n`
of ranks `r` and `n`, two families of split places and residue characters `χ_w = O.tamePart w`. Let
`y` be a form on `V` and `u` a linear functional on its values. Assume that `χ_w` is nontrivial for
`w ∈ Q`, and that the hyperplane sums annihilate `y`: for rows `λ_w` at the chosen places, not all
zero, the product of the sums `∑ χ_w(det s)⁻¹ s` over the invertible `s = 1 + v λ_w`, with `v` any
column, kills `y`. Assume that the descents of the conjugate of the matrix coefficient
`algFormCoeff 1 u y` by the data `v_P ⊗ Ψ_bl ⊗ vac` vanish for all polynomials `P`. Then its
descents, for the character `O.charW` of `U(1)` attached to `W`, vanish for all data that are the
vacuum at the finite places other than the chosen places, the places of `Q` and their conjugates. -/
theorem descentsVanish_of_hyperplaneSumsAnnihilate {y : O.FormV}
    (hQ : ∀ i : O.TwistIndex, O.tamePart (O.twistPlace i) ≠ 1)
    (h_sums : O.HyperplaneSumsAnnihilate y)
    (h_datum : ∀ P : MvPolynomial (InfinitePlace E × n × r) ℂ, BlockDescentVanishes u P y) :
    DescentsVanish O.W (stdSpace E n) O.charW O.places.conjClosureᶜ
      (star (algFormCoeff 1 u y.val)) := by
  -- It suffices to treat the data `v_P ⊗ Ψ ⊗ vac`, and then the small classes around each `z`.
  refine .of_schrodingerOp isConjDisjoint_places (isAutomorphic_star_algFormCoeff u y)
    fun P Ψ hΨ ↦ funext fun g ↦ ?_
  suffices h_small : ∀ z : n × r → 𝔸f E, ∀ᶠ i : ℕ in atTop,
      descentPairing u P g (cosetIndicator O.places (factorialIdele E i) z) y = 0 by
    change descentPairing u P g Ψ y = 0
    exact IsSchwartzBruhat.mem_of_eventually_coset (S := O.places) Ψ
      ((descentPairing u P g).flip y).ker h_small
  intro z
  by_cases! hz : ∀ j, HasIntegralBlockRatio O.incl j.isLeft (matrixAt (O.placeAt j) z)
  · exact eventually_descentPairing_eq_zero_of_hasIntegralBlockRatio u P g (h_datum P) hz
  · obtain ⟨j, hj⟩ := hz
    exact .of_forall fun i ↦ descentPairing_eq_zero_of_not_hasIntegralBlockRatio u P g hQ h_sums hj
      _

end ThetaLift.DescentPair
namespace ThetaLift
open Matrix NumberField Finset IsLocalRing Valued Space stdLevel Gf SiegelWeil Fock Rows Filter

end ThetaLift

end
