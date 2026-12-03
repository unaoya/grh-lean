module

public import GaloisRepresentations.Selmer.GaloisRep.LocalGlobal.HeckeBaseChange
public import AutomorphicTheory.ThetaLift.DescentPair.BlockMass
public import AutomorphicTheory.ThetaLift.DescentPair.LiftPairings -- shake: keep

/-!
# The theta lift and descent of a descent pair

The lift from `W` to the definite space `V` commutes with the action of
the finite group at the chosen places. The normalized descent is its
adjoint for the Petersson inner product on `W` and the class sum on `V`.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open PoincareMap

noncomputable section

namespace ThetaLift

section ThetaLift

open Set MulChar Space stdLevel DescentPair

variable {E r n : Type} [Field E] [CMType E] [WeilData E] [Fintype r] [DecidableEq r] [Fintype n]
  [DecidableEq n] (O : DescentPair E r n)

/-- A pair of integral adelic points scales the Fock datum by the inverse tame character of
its source reduction when the target reduction is the first-block inclusion of that reduction. -/
lemma DescentPair.omega_fockDatum_of_firstBlockReduction (k : stdLevel E r) (k' : stdLevel E n)
    {s : O.ChosenGL r} (hk : reduceFamily O.chosenPlace k = s)
    (hk' : reduceFamily O.placeAt k' = firstBlockHom O.toLevelPlaces O.incl s)
    (ξ : WeylIndex n O.columnCount → ℂ) :
    O.pairThetaKernel.ω ((1, k.val), 1, k'.val) (O.fockDatum ξ) =
      (∏ i : O.ChosenIndex, O.tamePart (O.chosenPlace i) (s i).val.det)⁻¹ • O.fockDatum ξ := by
  have h_fin : pairWeil O.W (stdSpace E n) O.charW O.charV ((1, k.val), 1, k'.val) O.blockDatum.val =
      (∏ i : O.ChosenIndex, O.tamePart (O.chosenPlace i) (s i).val.det)⁻¹ • O.blockDatum.val := by
    simpa only [hk, map_one, mul_one] using
      O.omega_blockDatum_eq_smul k k' 1 (by simpa [hk] using hk')
  calc
    _ = pairWeil O.W (stdSpace E n) O.charW O.charV ((1, k.val), 1, k'.val) (O.fockDatum ξ) := rfl
    _ = _ := by rw [pairWeil_integrated_fin, h_fin, map_smul]

/-- The pair `(k, k')` scales the datum. Let `k` lie in the stabiliser of the standard lattice in
the finite adelic group of `W`, let `s` be its reduction at the chosen places of the pair, and let
`k'` be the lift to the finite adelic group of `V` of the family `diag(s_w, 1)`. The representation
`O.pairThetaKernel.ω` is the Weil representation of `U(W) × U(V)` on the Schwartz space of
`Hom(W, V)`, and `O.fockDatum ξ` is the vector of that space made of the Fock polynomial of `ξ` at
the real places and the block datum at the finite places. Here `ξ` is any vector of the
representation of weight `O.columnCount`, in coordinates indexed by `WeylIndex n O.columnCount`.
Then `(k, k')` multiplies `O.fockDatum ξ` by `χ(s)⁻¹`, where `χ(s) = ∏_w ψ_w(det s_w)` and
`ψ = O.tamePart` is the tame part of the character of the pair. -/
lemma DescentPair.omega_fockDatum_eq_inv_prod_smul (k : stdLevel E r) {s : O.ChosenGL r}
    (hk : reduceFamily O.chosenPlace k = s) (ξ : WeylIndex n O.columnCount → ℂ) :
    O.pairThetaKernel.ω
        ((1, k.val), 1, (liftResidue (firstBlockHom O.toLevelPlaces O.incl s) : stdLevel E n).val)
        (O.fockDatum ξ) =
      (∏ i : O.ChosenIndex, O.tamePart (O.chosenPlace i) (s i).val.det)⁻¹ • O.fockDatum ξ :=
  O.omega_fockDatum_of_firstBlockReduction k (liftResidue (firstBlockHom O.toLevelPlaces O.incl s))
    hk (reduceFamily_liftResidue _) ξ

omit [WeilData E] in
/-- An element `s` of the finite group of the chosen places acts on a form on `V` as
`∏_w ψ_w(det s_w)` times translation by the lift of the family `diag(s_w, 1)`, whose block `s_w`
sits on the rows `O.incl`, the embedding of the indices of `W` into those of `V`. Translation is the
representation `algFormRep` on algebraic forms of weight `O.columnCount`, twisted by the power
`O.detExp` of the determinant. -/
lemma DescentPair.coe_formAction (s : O.ChosenGL r) (Ξ : O.FormV) :
    (O.formAction s Ξ).val =
      (∏ i : O.ChosenIndex, O.tamePart (O.chosenPlace i) (s i).val.det) • algFormRep O.columnCount
        O.detExp
        (liftResidue (firstBlockHom O.toLevelPlaces O.incl s) : stdLevel E n).val Ξ.val :=
  rfl

/-- Equivariance of the descent θ = `O.normalizedDescent`, which maps forms on V to functions on the
adelic group of W. Let k lie in the stabiliser of the standard lattice in the finite adelic group of
W, and let s be its reduction at the chosen places of the pair. Then (θΞ)(gk) = θ(ρ(s)Ξ)(g) for
ρ = `O.formAction`, every form Ξ on V and every adelic point g. -/
lemma DescentPair.normalizedDescent_mul_eq_normalizedDescent_formAction (k : stdLevel E r)
    {s : O.ChosenGL r} (hk : reduceFamily O.chosenPlace k = s) (Ξ : O.FormV) (g : G E O.signs) :
    O.normalizedDescent Ξ (g * (1, k.val)) = O.normalizedDescent (O.formAction s Ξ) g := by
  -- Both sides are multiples of conjugates of transposed lifts. Move `k` into the datum together
  -- with a lift `k'` of `diag(s, 1)`: the pair `(k, k')` scales the datum by `c⁻¹`, while
  -- `O.formAction s` is `c` times translation by `k'`, where `c = ∏ ψ_w(det s_w)`.
  let k' : stdLevel E n := liftResidue (firstBlockHom O.toLevelPlaces O.incl s)
  let c : ℂ := ∏ i : O.ChosenIndex, O.tamePart (O.chosenPlace i) (s i).val.det
  have h_datum : O.pairThetaKernel.swap.ω ((1, k'.val), 1, k.val)
      (O.fockDatum (highestVector O.columnCount O.paramV)) =
        c⁻¹ • O.fockDatum (highestVector O.columnCount O.paramV) :=
    O.omega_fockDatum_eq_inv_prod_smul k hk _
  have h_form : (O.formAction s Ξ).val = c • algFormRep O.columnCount O.detExp k'.val Ξ.val :=
    O.coe_formAction s Ξ
  have h_conj : starRingEnd ℂ c = c⁻¹ := by
    simp [c, ← Finset.prod_inv_distrib, ← inv_apply_eq_inv', ← star_apply']
  simp only [normalizedDescent_eq_smul_star_lift_swap, Pi.smul_apply, Pi.star_apply]
  -- The transposed lift is equivariant under the pair `(k', k)`.
  rw [h_form, O.pairThetaKernel.swap.lift_equivariant
    (isAutomorphic_algFormCoeff Ξ.val).conj _ (1, k'.val), h_datum]
  -- The scalar `c⁻¹` from the datum matches the conjugate of `c` from the conjugated form.
  simp [lift, ← algFormCoeff_algFormRep, h_conj, mul_assoc, mul_left_comm c⁻¹]

/-- If the parameter `l` on `W` fits the pair, the datum of the highest vector is an arrow from `W`
to `V`: the theta lift by it takes forms of parameter `l` to forms of parameter `O.paramV`. -/
lemma DescentPair.FitsParams.isArrow_fockDatum [Nonempty r] {O : DescentPair E r n}
    {l : NumberField.InfinitePlace E → r → ℤ} (hfit : O.FitsParams l) :
    IsArrow O.pairThetaKernel (FormKernel.ofHC l O.signs)
        (FormKernel.ofWeight (stdSpace E n) O.columnCount O.detExp O.isHCParam_paramV)
      (O.fockDatum (highestVector O.columnCount O.paramV)) :=
  (hfit.isEdge.isArrow O.charW O.charV O.blockDatum.property).left

/-- If the parameter `l` on `W` fits the pair, the datum of the highest vector is an arrow from `V`
to `W` between the conjugate types, for the transposed theta kernel. -/
lemma DescentPair.FitsParams.isArrow_swap_fockDatum [Nonempty r] {O : DescentPair E r n}
    {l : NumberField.InfinitePlace E → r → ℤ} (hfit : O.FitsParams l) :
    IsArrow O.pairThetaKernel.swap (star (typeKernel O.paramV 1)) (star (typeKernel l O.signs))
      (O.fockDatum (highestVector O.columnCount O.paramV)) :=
  (hfit.isEdge.isArrow O.charW O.charV O.blockDatum.property).right

/-- The lift `Θ_W` from forms on `W`, of any level and of a parameter `l` that fits the pair, to
algebraic forms on `V`: the theta lift by the datum `O.fockDatum` of the highest vector, read as an
algebraic form. That `l` fits the pair (`ThetaLift.DescentPair.FitsParams`) means that it corresponds to
the parameter `O.paramV` on `V` and to the numbering and column multiplicities of the pair;
`O.signs` are the signs of `W` and `typeKernel l O.signs` is the type of parameter `l` there. -/
noncomputable def DescentPair.thetaLift [Nonempty r] {l : NumberField.InfinitePlace E → r → ℤ}
    (hfit : O.FitsParams l) : O.FormW l →ₗ[ℂ] O.FormV :=
  (((stdSpace E n).toAlgForm O.isHCParam_paramV).toLinearMap ∘ₗ formLift O.pairThetaKernel
    (typeKernel l O.signs) (typeKernel O.paramV 1)
    (O.fockDatum (highestVector O.columnCount O.paramV))).codRestrict _ fun y ↦ by
    -- The level on `V` acts on the datum through the character of `O.FormV`.
    refine mem_levelSpace.2 fun k ↦ ?_
    have h_datum := O.omega_fockDatum_star 1 k (highestVector O.columnCount O.paramV)
    simp only [map_one, Module.End.one_apply, star_highestVector] at h_datum
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, ← toAlgForm_formRep,
      hfit.isArrow_fockDatum.formRep_formLift_of_eq_smul h_datum, map_one, Module.End.one_apply,
      map_smul]

/-- The function on the adelic group of `V` attached to the algebraic form `Θ_W y` is the theta lift
of `y` by the datum of the highest vector. -/
lemma DescentPair.ofAlgForm_thetaLift [Nonempty r] {l : NumberField.InfinitePlace E → r → ℤ}
    (hfit : O.FitsParams l) (y : O.FormW l) :
    ofAlgForm O.paramV 1 (O.thetaLift hfit y).val =
      formLift O.pairThetaKernel (FormKernel.ofHC l O.signs)
        (FormKernel.ofWeight (stdSpace E n) O.columnCount O.detExp O.isHCParam_paramV)
        (O.fockDatum (highestVector O.columnCount O.paramV)) y :=
  ofAlgForm_toAlgForm O.isHCParam_paramV _

/-- The algebraic form underlying `Θ_W y` is the image under `UnitaryGroups.Space.toAlgForm` of the theta
lift of `y` by the datum of the highest vector. -/
lemma DescentPair.coe_thetaLift [Nonempty r] {l : NumberField.InfinitePlace E → r → ℤ}
    (hfit : O.FitsParams l) (y : O.FormW l) :
    (O.thetaLift hfit y).val = (stdSpace E n).toAlgForm O.isHCParam_paramV
      (formLift O.pairThetaKernel (FormKernel.ofHC l O.signs)
        (FormKernel.ofWeight (stdSpace E n) O.columnCount O.detExp O.isHCParam_paramV)
        (O.fockDatum (highestVector O.columnCount O.paramV)) y) :=
  rfl

/-- Let `y` be a form on `W` of a parameter `l` that fits the pair (`O.FitsParams l`). Let `k` lie
in the stabiliser of the standard lattice in the finite adelic group of `W`, with reduction `s` at
the chosen places. Then the lift `Θ_W` of the translate of `y` by `k` is `O.formAction s` applied to
`Θ_W y`. -/
lemma DescentPair.thetaLift_formRep [Nonempty r] {l : NumberField.InfinitePlace E → r → ℤ}
    (hfit : O.FitsParams l) (k : stdLevel E r) {s : O.ChosenGL r}
    (hk : reduceFamily O.chosenPlace k = s) (y : O.FormW l) :
    O.thetaLift hfit (O.W.formRep (FormKernel.ofHC l O.signs) k y) =
      O.formAction s (O.thetaLift hfit y) := by
  -- With `k'` a lift of `diag(s, 1)` and `c = ∏ ψ_w(det s_w)`, the pair `(k, k')` scales the datum
  -- by `c⁻¹`, and `O.formAction s` is `c` times translation by `k'`.
  let k' : stdLevel E n := liftResidue (firstBlockHom O.toLevelPlaces O.incl s)
  let c : ℂ := ∏ i : O.ChosenIndex, O.tamePart (O.chosenPlace i) (s i).val.det
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ ↦
    apply_ne_zero_iff.2 (s i).det_ne_zero.isUnit
  have h_datum : O.pairThetaKernel.ω ((1, k.val), 1, k'.val)
      (O.fockDatum (highestVector O.columnCount O.paramV)) = c⁻¹ • O.fockDatum
        (highestVector O.columnCount O.paramV) :=
    O.omega_fockDatum_eq_inv_prod_smul k hk _
  apply Subtype.ext
  rw [coe_formAction, coe_thetaLift, coe_thetaLift, ← toAlgForm_formRep,
    hfit.isArrow_fockDatum.formRep_formLift_of_eq_smul h_datum, map_smul, smul_inv_smul₀ hc]

/-- Let `w` be a split place such that neither `w` nor `w̄` is a chosen place or a place of the
twist, and let `y` be a form on `W` of a parameter `l` that fits the pair (`O.FitsParams l`). If `y`
is spherical at `w` and the Hecke polynomial at `X` acts on it by `p(X)`, then its lift `Θ_W y` is
spherical at `w` and the Hecke polynomial at `X` acts on it by
`∏_{i<t}(1 − q^i α X) · p(q^t α β⁻¹ X)`. Here `q` is the norm of `w`, `t` is the rank of `V` minus
the rank of `W`, and `α`, `β` are the values `ClassField.AutChar.frobValue` at `w` of the characters
`O.charW` of `W` and `O.charV` of `V`, respectively. -/
lemma DescentPair.hasHeckePolynomial_thetaLift [Nonempty r]
    {l : NumberField.InfinitePlace E → r → ℤ}
    (hfit : O.FitsParams l) {w : FinPlace E} (hw : star w ≠ w)
    (hw_off : w ∉ O.places.conjClosure) {p : ℂ → ℂ} {y : O.FormW l}
    (hy : HasHeckePolynomial (O.W.formRep (FormKernel.ofHC l O.signs)) hw p y) :
    HasHeckePolynomial (rightRegular ℂ (Gf E n) (WeylIndex n O.columnCount → ℂ)) hw
      (fun X : ℂ ↦
        SiegelWeil.qPochhammer w.q O.rankDiff (O.charW.frobValue r w * X) *
          p (w.q ^ O.rankDiff * O.charW.frobValue r w / O.charV.frobValue n w * X))
      ((O.thetaLift hfit y : O.FormV) : Gf E n → WeylIndex n O.columnCount → ℂ) := by
  -- At `w` both characters are unramified and the datum is the vacuum, so
  -- `SiegelWeil.hasHeckePolynomial_formLift` transfers the Hecke polynomial.
  obtain ⟨h_self_off, h_star_off⟩ : w ∉ O.places ∧ star w ∉ O.places := by
    simpa [conjClosure, not_or] using hw_off
  have hW_unram : CharUnramifiedAt O.charW.baseChange.finPart w :=
    AutChar.HasWeight.charUnramifiedAt rfl rfl
  have hV_unram : CharUnramifiedAt O.charV.baseChange.finPart w :=
    AutChar.HasWeight.charUnramifiedAt (O.tame_eq_one w h_self_off)
      (O.tame_eq_one (star w) h_star_off)
  have h_disjoint : Disjoint (O.levelModulus 2).places.conjClosure {w} := by
    simpa [Rows.places_levelModulus] using hw_off
  have h_vac : (O.W.hom (stdSpace E n)).projOn {w}
    (O.fockDatum (highestVector O.columnCount O.paramV)) =
      O.fockDatum (highestVector O.columnCount O.paramV) := by
    simp [blockDatum, projOn_schrodingerOp_vacElem _ h_disjoint]
  exact (hasHeckePolynomial_toAlgForm_iff _ O.isHCParam_paramV).mpr
    (SiegelWeil.hasHeckePolynomial_formLift (Nat.add_sub_cancel' O.rank_lt.le).symm hW_unram
      hV_unram hw h_vac
      hfit.isArrow_fockDatum hy)

end ThetaLift

/-! ## Adjointness of the lift and descent -/

section AdjointOfClassSum

open Matrix Finset Fintype SiegelWeil Rows Space DescentPair LevelPlaces Fin Function Sum AutChar

attribute [local instance low] Fintype.ofFinite

variable {E r n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
  (O : DescentPair E r n)

/-- The descent `O.normalizedDescent` is adjoint to the lift `Θ_W = O.thetaLift hfit`: for a form
`y` on `W` whose parameter fits the pair `O` and a form `Ξ` on `V`, the inner product of `Θ_W y` and
`Ξ` on `V` equals the Petersson product of `y` and `O.normalizedDescent Ξ` on `W`. -/
lemma DescentPair.inner_thetaLift [WeilData E]
    [Nonempty r] {l : NumberField.InfinitePlace E → r → ℤ}
    (hfit : O.FitsParams l) (y : O.FormW l) (Ξ : O.FormV) :
    inner ℂ (O.thetaLift hfit y) Ξ = O.W.petersson y (O.normalizedDescent Ξ) := by
  -- Pass to the Petersson product on `V` (a factor `c` = index · dimension appears), then move the
  -- lift to the other side, where it becomes the conjugate `adjointLift` of the transposed lift.
  let Φ : 𝒮 (O.W.hom (stdSpace E n)) := O.fockDatum (highestVector O.columnCount O.paramV)
  let x : (stdSpace E n).Form (typeKernel O.paramV 1) :=
    ⟨ofAlgForm O.paramV 1 Ξ.val, isForm_ofAlgForm O.isHCParam_paramV Ξ.val⟩
  let c : ℂ := stdLevelIndex O.levelGroup * card (WeylIndex n O.columnCount)
  have h_star : typeKernel l O.signs = star (star (typeKernel l O.signs)) := (star_star _).symm
  let adjointLift : O.FormW l := conjForm h_star
    (formLift O.pairThetaKernel.swap (star (typeKernel O.paramV 1)) (star (typeKernel l O.signs)) Φ
      (conjForm rfl x))
  have h_adjointLift : adjointLift.val = star (lift O.pairThetaKernel.swap Φ (star x.val)) :=
    congrArg star (hfit.isArrow_swap_fockDatum.coe_formLift _)
  have h_descent : c • adjointLift.val = O.normalizedDescent Ξ := by
    rw [h_adjointLift, O.normalizedDescent_eq_smul_star_lift_swap, mul_comm]
  calc inner ℂ (O.thetaLift hfit y) Ξ
      = c * (stdSpace E n).petersson (ofAlgForm O.paramV 1 (O.thetaLift hfit y).val) x :=
        LevelForm.inner_eq_petersson (stdSpace E n) O.isHCParam_paramV _ Ξ
    _ = c * inner ℂ
          (formLift O.pairThetaKernel (typeKernel l O.signs) (typeKernel O.paramV 1) Φ y) x := by
        rw [ofAlgForm_thetaLift, inner_eq_petersson]
    _ = c * inner ℂ y adjointLift := by
        rw [hfit.isArrow_fockDatum.inner_formLift_adjoint hfit.isArrow_swap_fockDatum rfl h_star]
    _ = O.W.petersson y (O.normalizedDescent Ξ) := by
        rw [← inner_smul_right, inner_eq_petersson, ← h_descent]
        rfl

/-- If the parameter `l` on `W` fits the pair (`ThetaLift.DescentPair.FitsParams`), the descent
`O.normalizedDescent Ξ` of a form `Ξ` on `V` is a form of parameter `l` on `W`. -/
lemma DescentPair.isForm_normalizedDescent [WeilData E]
    [Nonempty r] {l : NumberField.InfinitePlace E → r → ℤ} (hfit : O.FitsParams l) (Ξ : O.FormV) :
      O.W.IsForm (FormKernel.ofHC l O.signs) (O.normalizedDescent Ξ) := by
  -- `O.normalizedDescent Ξ` is a multiple of the descent from `V` to `W` of the form of `Ξ`.
  let x : (stdSpace E n).Form (typeKernel O.paramV 1) :=
    ⟨ofAlgForm O.paramV 1 Ξ.val, isForm_ofAlgForm O.isHCParam_paramV Ξ.val⟩
  have h_descent : O.W.IsForm (typeKernel l O.signs) (star
      (lift O.pairThetaKernel.swap (O.fockDatum (highestVector O.columnCount O.paramV))
        (star x.val))) :=
    hfit.isEdge.isForm_star_lift_swap O.charW O.charV O.blockDatum.property x
  simpa [normalizedDescent_eq_smul_star_lift_swap] using
    h_descent.smul_add_smul O.W _ h_descent _ 0

/-- For a form `y` on `W` whose parameter fits the pair, the function `g ↦ y(g) θ_W(g, ·)` with
values in the forms on `V` is integrable on `[U(W)]`. Here `θ_W(g, ·) = O.vectorKernelForm g`. -/
lemma DescentPair.integrable_smul_vectorKernelForm [WeilData E] [Nonempty r]
    {l : NumberField.InfinitePlace E → r → ℤ} (hfit : O.FitsParams l)
    (y : O.FormW l) :
    MeasureTheory.Integrable (fun g : G E O.signs ↦ y g • O.vectorKernelForm g)
      O.W.quotMeasure := by
  -- A coordinate in an orthonormal basis is `y` times the conjugate of a form, and forms are
  -- square integrable.
  let b := stdOrthonormalBasis ℂ O.FormV
  have h_coord (i : Fin _) : MeasureTheory.Integrable
      (fun g : G E O.signs ↦ (y g * starRingEnd ℂ (O.normalizedDescent (b i) g)) • b i)
        O.W.quotMeasure :=
    (y.property.memLp.integrable_mul (O.isForm_normalizedDescent hfit (b i)).memLp.star).smul_const
      (b i)
  refine (MeasureTheory.integrable_finsetSum univ fun i _ ↦ h_coord i).congr
    (.of_forall fun g ↦ ?_)
  simp only [normalizedDescent_eq_inner_vectorKernelForm, inner_conj_symm, ← inner_smul_right,
    b.sum_repr']

/-- For the descent pair `O` and a point `g` of `U(W)(𝔸)`, `O.vectorKernelForm g` = `θ_W(g, ·)` is
an algebraic form on the definite space `V = stdSpace E n`, and `ofAlgForm O.paramV 1` turns it
into a function on `U(V)(𝔸)` (all signs `1`). This function is the theta kernel
`h ↦ θ(ω(g, h) φ_W)` of the pair, with the characters `O.charW` of `W` and `O.charV` of `V`, where
`φ_W` is the datum `O.fockDatum` of the highest weight vector of weight `O.columnCount`. -/
lemma DescentPair.ofAlgForm_vectorKernelForm [WeilData E] (g : G E O.signs) (h : G E (1 : n → ℤˣ)) :
    ofAlgForm O.paramV 1 (O.vectorKernelForm g).val h =
      pairTheta O.W (stdSpace E n) O.charW O.charV
        (O.fockDatum (highestVector O.columnCount O.paramV)) (g, h) := by
  -- The real part `x` of `h` moves the highest vector `ζ`, which is real, on both sides.
  obtain ⟨x, k⟩ := h
  let ζ : WeylIndex n O.columnCount → ℂ := highestVector O.columnCount O.paramV
  have h_move : pairWeil O.W (stdSpace E n) O.charW O.charV (1, x, 1) (O.fockDatum ζ) =
      O.fockDatum (star (conjWeylRep O.columnCount O.detExp x ζ)) := by
    simpa only [ζ, star_highestVector, map_one, one_smul, OneMemClass.coe_one] using
      O.omega_fockDatum_star x 1 ζ
  calc ofAlgForm O.paramV 1 (O.vectorKernelForm g).val (x, k)
      = gramForm ζ (conjWeylRep O.columnCount O.detExp x⁻¹ (O.vectorKernel g k)) := rfl
    _ = gramForm (conjWeylRep O.columnCount O.detExp x ζ) (O.vectorKernel g k) := by
        rw [← gramForm_conjWeylRep x, Representation.self_inv_apply]
    _ = pairTheta O.W (stdSpace E n) O.charW O.charV (O.fockDatum ζ) ((g, 1, k) * (1, x, 1)) := by
        rw [gramForm_vectorKernel, pairTheta_mul, h_move]
    _ = _ := by simp [ζ]

/-- Let the parameter `l` on `W` fit the descent pair `O`, and let `y` be a form on `W` of the type
`typeKernel l O.signs` of parameter `l` at the real places. Then the theta lift
`Θ_W y = O.thetaLift hfit y` is `∫ y(g) θ_W(g, ·) dg` over `[U(W)]`. Here
`θ_W(g, ·) = O.vectorKernelForm g`, the measure is that of the Petersson product, and the integral
has values in the forms on `V`. -/
lemma DescentPair.thetaLift_eq_integral [WeilData E]
    [Nonempty r] {l : NumberField.InfinitePlace E → r → ℤ}
    (hfit : O.FitsParams l) (y : O.FormW l) :
    O.thetaLift hfit y = ∫ g : G E O.signs, y g • O.vectorKernelForm g ∂O.W.quotMeasure := by
  -- Both sides have the same image under the injective map `ofAlgForm`.
  refine Subtype.ext (((stdSpace E n).toAlgForm O.isHCParam_paramV).symm.injective
    (Subtype.ext (funext fun h ↦ ?_)))
  let ev : O.FormV →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    (LinearMap.proj h ∘ₗ ofAlgForm O.paramV 1 ∘ₗ Submodule.subtype _)
  have h_kernel (g : G E O.signs) : ev (O.vectorKernelForm g) =
      pairTheta O.W (stdSpace E n) O.charW O.charV
        (O.fockDatum (highestVector O.columnCount O.paramV)) (g, h) :=
    O.ofAlgForm_vectorKernelForm g h
  change ofAlgForm O.paramV 1 (O.thetaLift hfit y).val h = ev _
  -- Evaluation of the image at `h` is continuous and linear, so it commutes with the integral.
  rw [ofAlgForm_thetaLift, hfit.isArrow_fockDatum.coe_formLift,
    ← ev.integral_comp_comm (O.integrable_smul_vectorKernelForm hfit y)]
  simp only [map_smul, h_kernel, smul_eq_mul, lift, pairTheta, mul_comm (y.val _)]

end AdjointOfClassSum

end ThetaLift

end
