module

public import AutomorphicTheory.ThetaLift.DescentPair.Basic

/-!
## The block datum as a sum of translates, and the action of the level on it

In this section `n` indexes the basis of `W` and `n'` that of `V`.

* `ThetaLift.DescentPair.identityBlockIndicator`: the function Ψ¹, which is Ψ_bl with the character of the
  determinant at each place of `Q` replaced by the indicator of the identity block.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Weil


open Exchange

noncomputable section

namespace ThetaLift

section AuxDatumLaw

open Matrix LevelPlaces MulChar Finset Rows stdLevel

variable {E n n' : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] (O : DescentPair E n n')

variable [WeilData E]

/-- The finite datum Ψ_bl ⊗ vac on Hom(W, I_n): the block datum `ThetaLift.DescentPair.residueBlockDatum`
at the places of M and Q and the vacuum at the other finite places. It is the `Weil.vacuumDatum`, an
element of the finite part of the space of data, of the function of matrices modulo M²Q that applies
the block datum to their reductions at these places; reading it modulo MQ gives the same vector. -/
def DescentPair.blockDatum : (O.W.hom (stdSpace E n')).finitePart :=
  delta% vacuumDatum O.W (stdSpace E n') (O.levelModulus 2) fun X ↦
    O.residueBlockDatum fun i ↦ X.map (levelResidueAt i)

open scoped Classical in
/-- The indicator Ψ¹ of the matrices `y` modulo `M Q` that reduce to the inclusion matrix of the
embedding of indices of the pair at the places of `M` and whose rows indexed by that embedding
reduce to the identity at the places of `Q`. -/
def DescentPair.identityBlockIndicator (y : Matrix n' n (O.levelModulus 1).ResidueRing) : ℂ :=
  let X (i : O.ChosenIndex ⊕ O.TwistIndex) :=
    Matrix.map y (levelResidueAt (S := O.toLevelPlaces) (c := 1) i)
  if (∀ i : O.ChosenIndex,
      X (Sum.inl i) = inclMatrix (ResField ((O.chosenPlace ⊕ᵥ O.twistPlace) (Sum.inl i))) O.incl) ∧
    ∀ i : O.TwistIndex, (X (Sum.inr i)).submatrix O.incl id = 1 then 1 else 0

omit [DecidableEq n'] in
/-- For `k` in `stdLevel E n` (integral finite points of U(W)), `O.charV` of `detFin O.signs k` is
the product over the places `O.placeAt i` of M and Q of `O.tamePart` at that place, applied to the
determinant of `stdLevel.reduceAt` of `k` there (k mod w). -/
lemma DescentPair.charV_detFin_eq_prod (k : stdLevel E n) :
    O.charV.val (detFin O.signs k.val) = ∏ i : O.ChosenIndex ⊕ O.TwistIndex,
      O.tamePart (O.placeAt i) (stdLevel.reduceAt (O.placeAt i) k).val.det :=
  O.hasWeight.hasWeight_rankTwist.apply_det_eq_prod O.apart.injective O.tame_eq_one k

omit [WeilData E] in
open scoped Classical in
/-- Here M and Q are the families of places indexed by `O.ChosenIndex` and `O.TwistIndex`, ψ_w is
`O.tamePart w`, and Ψ_bl = `ThetaLift.DescentPair.residueBlockDatum`. The value of Ψ_bl at a family `X` of
residue matrices is a sum over the families `A` of invertible matrices at `Q`. The term of `A` is
`∏ ψ_w (det A_w)` if `X` is the inclusion matrix at `M` and `A` consists of the rows of `X` indexed
by `O.incl`, and `0` if not. -/
lemma DescentPair.residueBlockDatum_eq_sum
    (X : ∀ i : O.ChosenIndex ⊕ O.TwistIndex, Matrix n' n (ResField (O.placeAt i))) :
    O.residueBlockDatum X = ∑ A : O.TwistGL n,
      if (∀ i : O.ChosenIndex, X (.inl i) = inclMatrix (ResField (O.placeAt (.inl i))) O.incl) ∧
          ∀ i : O.TwistIndex, (X (.inr i)).submatrix O.incl id = (A i).val then
        ∏ i : O.TwistIndex, O.tamePart (O.placeAt (.inr i)) (A i).val.det
      else 0 := by
  rw [residueBlockDatum]
  by_cases h_blocks : ∀ i : O.TwistIndex, IsUnit ((X (.inr i)).submatrix O.incl id)
  · -- All blocks are invertible: only the family `A` of these blocks contributes.
    choose A hA using h_blocks
    simp only [← hA, Units.val_inj, ← funext_iff, ite_and, sum_ite_irrel, sum_ite_eq, mem_univ,
      ite_true, sum_const_zero]
  · -- Some block is singular: no `A` matches it, and `ψ` kills its determinant.
    obtain ⟨i, hi⟩ := not_forall.1 h_blocks
    have h_zero : O.tamePart (O.placeAt (.inr i)) ((X (.inr i)).submatrix O.incl id).det = 0 :=
      map_nonunit _ (mt (isUnit_iff_isUnit_det _).2 hi)
    rw [prod_eq_zero (mem_univ i) h_zero, ite_self, sum_eq_zero]
    exact fun A _ ↦ ite_eq_right fun ⟨_, hA⟩ ↦ hi (by simpa only [hA i] using (A i).isUnit)

/-- The finite datum Ψ_bl ⊗ vac of a descent pair (W, V) is the sum, over A in ∏_{w ∈ Q} GL_n(k_w)
(Q indexed by `O.TwistIndex`, n the rank of W), of the datum Ψ¹ ⊗ vac, moved by the element
`AutomorphicForm.LevelPlaces.twistResidueLift` A of U(W), a lift of A⁻¹. Here Ψ¹ =
`ThetaLift.DescentPair.identityBlockIndicator` is the indicator of the matrices modulo MQ that reduce to
the inclusion matrix of `O.incl` at M and whose rows indexed by `O.incl` reduce to 1 at Q, and vac
is the vacuum at the other finite places. -/
lemma DescentPair.blockDatum_eq_sum_modDatum :
    O.blockDatum.val = ∑ A : O.TwistGL n,
      O.pairThetaKernel.ω ((1, (O.twistResidueLift A).val), 1)
        (modDatum O.W (stdSpace E n') (O.levelModulus 1) O.identityBlockIndicator
          Fock.vacVector) := by
  classical
  -- Write both sides as lifts of functions of residue matrices, move the datum of
  -- `identityBlockIndicator` by `pairWeil_modDatum_stdLevel`, and compare the naming functions at a
  -- matrix `x`.
  have h_one : (1 : G E (1 : n' → ℤˣ)) = (1, (1 : stdLevel E n').val) := rfl
  simp_rw [h_one, blockDatum, liftFn_eq_residueDatum places_levelModulus,
    ← liftFn_eq_residueDatum (places_levelModulus (c := 1)), pairWeil_modDatum_stdLevel,
    modDatum_vacVector, places_levelModulus, ← _root_.smul_apply, ← _root_.sum_apply, ← map_smul,
    ← map_sum]
  congr 3 with x
  rw [Function.comp_apply, O.residueBlockDatum_eq_sum, Finset.sum_apply]
  refine sum_congr rfl fun A _ ↦ ?_
  -- As `twistResidueLift A` reduces to `1` at `M` and to `A⁻¹` at `Q`, the conditions on `x` agree,
  -- and the scalar `(O.charV (det (twistResidueLift A)))⁻¹` is `∏ ψ (det (A i))`. The lemmas
  -- `Sum.elim_inl` and `Sum.elim_inr` are removed: they would rewrite the places on which the
  -- residue fields depend.
  simp [charV_detFin_eq_prod, identityBlockIndicator, submatrix_mul (e₂ := id),
    reduceAt_twistResidueLift_inl,
    reduceAt_twistResidueLift_inr, mul_inv_eq_iff_eq_mul_of_invertible, ← inv_apply',
      inv_apply_eq_inv',
    -Sum.elim_inl, -Sum.elim_inr]

omit [WeilData E] in
/-- Here M and Q are the families of places indexed by `O.ChosenIndex` and `O.TwistIndex`, and ψ_w
is `O.tamePart w`. Let `k`, `k'` be families of invertible residue matrices of ranks `n`, `n'` and
`j` an element of `ThetaLift.descentResidueLevel`, such that `k' = diag(k, 1) j` at `M` and `k' = j` at
`Q`. Replacing `X` by `k'⁻¹ X k` multiplies `ThetaLift.DescentPair.residueBlockDatum` by
`ThetaLift.DescentPair.residueLevelChar j`, the product over `Q` of ψ_w⁻¹ of the corner determinant of
`j`, times `∏ ψ_w (det k_w)` over `Q`. -/
lemma DescentPair.residueBlockDatum_inv_mul_mul
    {k : ∀ i : O.ChosenIndex ⊕ O.TwistIndex, GL n (ResField (O.placeAt i))}
    {k' : ∀ i : O.ChosenIndex ⊕ O.TwistIndex, GL n' (ResField (O.placeAt i))}
    {j : descentResidueLevel O.toLevelPlaces O.incl}
    (h_chosen : ∀ i : O.ChosenIndex, k' (.inl i) = extendGL O.incl (k (.inl i)) * j.val (.inl i))
    (h_twist : ∀ i : O.TwistIndex, k' (.inr i) = j.val (.inr i))
    (X : ∀ i : O.ChosenIndex ⊕ O.TwistIndex, Matrix n' n (ResField (O.placeAt i))) :
    O.residueBlockDatum (fun i : O.ChosenIndex ⊕ O.TwistIndex ↦ (k' i)⁻¹.val * X i * (k i).val) =
      O.residueLevelChar j * (∏ i : O.TwistIndex,
        O.tamePart (O.placeAt (.inr i)) (k (.inr i)).val.det) *
        O.residueBlockDatum X := by
  classical
  obtain ⟨h_fix, h_parabolic⟩ := (mem_descentResidueLevel_iff O.toLevelPlaces O.incl).1 j.prop
  -- The supports agree: at `M`, `j` fixes the inclusion matrix, and
  -- `diag(k, 1) * inclMatrix = inclMatrix * k`.
  have h_support (i : O.ChosenIndex) :
      (k' (.inl i))⁻¹.val * X (.inl i) * (k (.inl i)).val = inclMatrix _ O.incl ↔
        X (.inl i) = inclMatrix _ O.incl := by
    simp [h_chosen, h_fix, Matrix.mul_assoc, inv_mul_eq_iff_eq_mul_of_invertible,
      Matrix.mul_left_inj_of_invertible, -Sum.elim_inl]
  -- At `Q` the rows `O.incl` of `j⁻¹ X k` are the corner of `j⁻¹` times those of `X` times `k`.
  have h_block (i : O.TwistIndex) :
      ((k' (.inr i))⁻¹.val * X (.inr i) * (k (.inr i)).val).submatrix O.incl id =
        (j.val (.inr i))⁻¹.val.submatrix O.incl O.incl * (X (.inr i)).submatrix O.incl id *
          (k (.inr i)).val := by
    rw [submatrix_mul (e₂ := id) _ _ _ _ Function.bijective_id, submatrix_id_id, h_twist,
      submatrix_mul_of_mem_rangeParabolic _ (inv_mem (h_parabolic i))]
  have h_char : O.residueLevelChar j = ∏ i : O.TwistIndex,
      O.tamePart (O.placeAt (.inr i)) ((j.val (.inr i))⁻¹.val.submatrix O.incl O.incl).det := by
    rw [← inv_inv j, map_inv, inv_inv]
    simp [residueLevelChar, inv_apply_eq_inv', -Sum.elim_inr]
  rw [residueBlockDatum, residueBlockDatum, mul_ite, mul_zero]
  refine if_congr (forall_congr' h_support) ?_ rfl
  simp only [h_block, h_char, det_mul, map_mul, prod_mul_distrib]
  ring

/-- Here M and Q are the places `O.chosenPlace` and those indexed by `O.TwistIndex`, and ψ_w is
`O.tamePart w`. Let `k`, `k'` lie in `stdLevel`. Suppose the reduction `reduceFamily O.placeAt k'`
is `firstBlockHom` of `reduceFamily O.chosenPlace k` times `j.val`. The element `j` lies in
`ThetaLift.descentResidueLevel`, so it fixes the basis vectors indexed by `O.incl` at `M` and preserves
the span of the others at `Q`. Then the Weil action `O.pairThetaKernel.ω (k, k')` multiplies
Ψ_bl ⊗ vac = `O.blockDatum` by (∏ over `M` of ψ_w (det (k mod w)))⁻¹ times
`ThetaLift.DescentPair.residueLevelChar j`. -/
lemma DescentPair.omega_blockDatum_eq_smul (k : stdLevel E n) (k' : stdLevel E n')
    (j : descentResidueLevel O.toLevelPlaces O.incl)
    (h_reduction : reduceFamily O.placeAt k' =
      firstBlockHom O.toLevelPlaces O.incl (reduceFamily O.chosenPlace k) * j.val) :
    O.pairThetaKernel.ω (k, k') O.blockDatum.val =
      ((∏ i : O.ChosenIndex, O.tamePart (O.chosenPlace i)
        (reduceFamily O.chosenPlace k i).val.det)⁻¹ *
        O.residueLevelChar j) • O.blockDatum := by
  -- The reductions of `k'` at the places of `M` and of `Q`.
  have h_chosen (i : O.ChosenIndex) : reduceFamily O.placeAt k' (.inl i) =
      extendGL O.incl (reduceFamily O.placeAt k (.inl i)) * j.val (.inl i) :=
    congrFun h_reduction (.inl i)
  have h_twist (i : O.TwistIndex) : reduceFamily O.placeAt k' (.inr i) = j.val (.inr i) :=
    (congrFun h_reduction (.inr i)).trans (one_mul _)
  have h_reduce (x : Matrix n' n (O.levelModulus 2).ResidueRing)
    (i : O.ChosenIndex ⊕ O.TwistIndex) :
      (((O.levelModulus 2).reductionGL k')⁻¹.val * x *
          ((O.levelModulus 2).reductionGL k).val).map (levelResidueAt i) =
        (reduceFamily O.placeAt k' i)⁻¹.val * x.map (levelResidueAt i) *
          (reduceFamily O.placeAt k i).val := by
    simp only [← map_inv, Matrix.map_mul, reductionGL_map_modulusResidue]
    rfl
  -- The factors `tamePart (det k)⁻¹` at `Q` in the scalar of `pairWeil_modDatum_stdLevel` cancel
  -- those of `residueBlockDatum_inv_mul_mul`; the character `O.charW ∘ det` is trivial on integral
  -- points.
  have h_scalar : (O.charW.val (detFin 1 k'.val) * (O.charV.val (detFin O.signs k.val))⁻¹).val *
        ∏ i : O.TwistIndex, O.tamePart (O.placeAt (.inr i))
          (reduceFamily O.placeAt k (.inr i)).val.det =
      (∏ i : O.ChosenIndex, O.tamePart (O.chosenPlace i)
        (reduceFamily O.chosenPlace k i).val.det)⁻¹ := by
    rw [mul_comm]
    simp [charV_detFin_eq_prod, reduceFamily, prod_eq_zero_iff, apply_eq_zero_iff,
      GeneralLinearGroup.det_ne_zero, -Sum.elim_inl, -Sum.elim_inr]
    rfl
  -- Move the datum by `pairWeil_modDatum_stdLevel` and compare the naming functions at a matrix
  -- `x`.
  simp_rw [blockDatum, ← modDatum_vacVector, pairWeil_modDatum_stdLevel, modDatum_vacVector,
    ← _root_.smul_apply, ← map_smul]
  congr 3 with x
  simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, h_reduce,
    O.residueBlockDatum_inv_mul_mul h_chosen h_twist, ← h_scalar]
  ring

end AuxDatumLaw

end ThetaLift

end
