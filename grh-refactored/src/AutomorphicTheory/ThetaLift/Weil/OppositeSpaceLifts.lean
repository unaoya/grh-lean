module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.OppositeSigns
public import AutomorphicTheory.ThetaLift.Weil.Seesaw
public import AutomorphicTheory.Weil.DualPair.Flip
public import AutomorphicTheory.Weil.DualPair.KernelDecay
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.SplitTameCharacters

/-!
# Theta lifts and the opposite hermitian space

Change signs in the source, identify the automorphic forms by an isometry and compare the
ordinary lift against the transposed lift on the opposite space.

## Relation to the literature

Source: undetermined. The adjoint identity uses the negation law for the theta kernel.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

namespace Exchange
end Exchange
namespace ThetaLift.Exchange.IsEdgeFamily
end ThetaLift.Exchange.IsEdgeFamily

@[expose] public section

open Weil


open ThetaLift.Exchange

open Exchange

noncomputable section

section TriangleArrows

open MeasureTheory Matrix Complex ComplexConjugate Fintype LinearMap

namespace ThetaLift

open Exchange WeilData Space Modulus ComplexInnerProductSpace CompactlySupported

variable {E N N' : Type} [Field E] [CMType E] [WeilData E] [Fintype N] [DecidableEq N] [Fintype N']
  [DecidableEq N'] {s : N → ℤˣ} {s' : N' → ℤˣ} (S : Space E N s) (T : Space E N' s') {I : Type*}

/-! ### The opposite space; lifts and transposed lifts as integrals -/

/-- An integral over the automorphic quotient of the opposite space `S.neg` is the integral over
that of `S`, after pull-back along the identification `G.neg` of the two unitary groups. -/
lemma integral_neg_quotMeasure (F : G E (-s) → ℂ) :
    ∫ g : G E (-s), F g ∂S.neg.quotMeasure = ∫ g : G E s, F (G.neg g) ∂S.quotMeasure :=
  (Space.isForm_neg_iff_and_integral_neg S S.neg S.neg_mem_Gamma_iff).right F

/-- The linear isometry from forms of parameter `l` on `S` to forms of parameter `l` on the opposite
space `S.neg`, by the identification `G.neg` of the two unitary groups. -/
def formNegEquiv (l : NumberField.InfinitePlace E → N → ℤ) :
    S.Form (FormKernel.ofHC l s) ≃ₗᵢ[ℂ] S.neg.Form (FormKernel.ofHC l (-s)) :=
  -- the inverse map is the pull-back of functions along `G.neg`
  LinearIsometryEquiv.symm <| LinearEquiv.isometryOfInner
    -- a function is a form on `S.neg` if and only if its pull-back is a form on `S`
    (LinearEquiv.ofEq _ _ (Submodule.ext fun F ↦ by
        exact ((Space.isForm_neg_iff_and_integral_neg S S.neg S.neg_mem_Gamma_iff).left l F).symm)
          ≪≫ₗ
      LinearEquiv.ofSubmodule' (LinearEquiv.funCongrLeft ℂ ℂ G.neg.toEquiv) _)
    -- the integrals defining the two inner products agree under the pull-back
    fun F F' : S.neg.Form (typeKernel l (-s)) ↦
      (integral_neg_quotMeasure S fun g : G E (-s) ↦ conj (F.val g) * F'.val g).symm

lemma formNegEquiv_apply_neg (l : NumberField.InfinitePlace E → N → ℤ)
    (y : S.Form (FormKernel.ofHC l s)) (g : G E s) :
    (formNegEquiv S l y).val (G.neg g) = y.val g := by
  have h_symm (F : S.neg.Form (typeKernel l (-s))) :
      ((formNegEquiv S l).symm F).val g = F.val (G.neg g) := rfl
  rw [← h_symm, LinearIsometryEquiv.symm_apply_apply]

/-- The isometry `formNegEquiv` commutes with right translation by the finite adelic group. -/
lemma formNegEquiv_formRep (l : NumberField.InfinitePlace E → N → ℤ) (k : Gf E N)
    (y : S.Form (FormKernel.ofHC l s)) :
    formNegEquiv S l (S.formRep (FormKernel.ofHC l s) k y) =
      S.neg.formRep (FormKernel.ofHC l (-s)) k (formNegEquiv S l y) :=
  rfl

open Analysis.Exchange DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange ThetaLift.Exchange UnitaryGroups.Exchange Weil.Exchange in
/-- The transposed lift `modTransposedLift S T α Φ Ψ e' e y` is linear in `Ψ`: it is the sum over
matrices `x` of `Ψ x` times the transposed lift for the indicator function `Pi.single x 1` of
`x`. -/
lemma Exchange.modTransposedLift_eq_sum (α : ∀ (M : Type) [Fintype M], AutChar E) {𝔪 : Modulus E}
    (Φ : MvPolynomial (NumberField.InfinitePlace E × N' × N) ℂ) (Ψ : Matrix N' N 𝔪.ResidueRing → ℂ)
    (e' : GInf E s' → ℂ) (e : GInf E s → ℂ) (y : T.Form e') :
    modTransposedLift S T α Φ Ψ e' e y =
      ∑ x : Matrix N' N 𝔪.ResidueRing, Ψ x • modTransposedLift S T α Φ (Pi.single x 1) e' e y := by
  rw [modTransposedLift, modDatum_eq_sum]
  simp

open Analysis.Exchange DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange ThetaLift.Exchange UnitaryGroups.Exchange Weil.Exchange in
/-- The theta lift of a function `y`, with finite datum `Ψ` modulo `𝔪` and polynomial `Φ` at
infinity, is the integral of `y` against the theta kernel `modKernel`. -/
lemma Exchange.lift_modDatum_apply (α β : AutChar E) {𝔪 : Modulus E}
    (Φ : MvPolynomial (NumberField.InfinitePlace E × N' × N) ℂ) (Ψ : Matrix N' N 𝔪.ResidueRing → ℂ)
    (y : G E s → ℂ) (h : G E s') :
    Space.lift (pairThetaKer S T α β)
        (modDatum S T 𝔪 Ψ (Fock.polyVector (realSigns E (homSigns s s')) Φ)) y h =
      ∫ g : G E s, modKernel S T α β 𝔪 Ψ Φ g h * y g ∂S.quotMeasure :=
  rfl

open Analysis.Exchange DiscreteSeries.Exchange MatrixAlgebra.Exchange ThetaLift.Exchange NumberFields.Exchange ThetaLift.Exchange UnitaryGroups.Exchange Weil.Exchange ThetaLift.Exchange.IsEdgeFamily in
/-- Let `Φ` make an edge (`IsEdgeFamily`) with types `k` on `S`, `k'` on `T` and flag `d`. The
transposed lift to `S` of a form `x` on `T` of the conjugate type `k' !d` is the integral of `x`
over the quotient of `T` against the theta kernel `modKernel`. -/
lemma _root_.ThetaLift.Exchange.IsEdgeFamily.modTransposedLift_apply {α : I → ∀ (M : Type) [Fintype M], AutChar E}
    {k : Bool → GInf E s → ℂ} {k' : Bool → GInf E s' → ℂ} {d : Bool}
    {Φ : MvPolynomial (NumberField.InfinitePlace E × N' × N) ℂ} (h_edge : IsEdgeFamily α k k' d Φ)
    (j : I) {𝔪 : Modulus E} (Ψ : Matrix N' N 𝔪.ResidueRing → ℂ) (x : T.Form (k' !d)) (g : G E s) :
    (modTransposedLift S T (α j) Φ Ψ (k' !d) (k !d) x).val g =
      ∫ h : G E s', modKernel S T (α j N) (α j N') 𝔪 Ψ Φ g h * x.val h ∂T.quotMeasure :=
  congrFun ((h_edge.isArrow_swap S T Ψ j).coe_formLift x) g

open Analysis.Exchange DiscreteSeries.Exchange MatrixAlgebra.Exchange ThetaLift.Exchange NumberFields.Exchange ThetaLift.Exchange UnitaryGroups.Exchange Weil.Exchange ThetaLift.Exchange.IsEdgeFamily in
/-- Let the polynomial `Φ` make an edge (`IsEdgeFamily`) for the characters `α j`, `j : I`, and the
pairs `k`, `k'` of conjugate cuspidal types: its Fock vector matches the types `k d` and `k' d` in
the real Weil representation. Fix `j`, a function `Ψ` on matrices modulo `𝔪`, a finite adelic point
`u` of the group of `T` and a form `x` on `T` of type `k' !d`. The transposed lift to `S` of the
right translate (`formRep`) of `x` by `u⁻¹` is the integral of `x` over the automorphic quotient of
`T` against the right translate by `u` of `modKernel`, the theta kernel with characters `α j N`,
`α j N'` of the Schwartz function that is `Φ` at infinity, `Ψ` at `𝔪` and the vacuum elsewhere. -/
lemma _root_.ThetaLift.Exchange.IsEdgeFamily.modTransposedLift_formRep_inv_apply
    {α : I → ∀ (M : Type) [Fintype M], AutChar E}
    {k : Bool → GInf E s → ℂ} {k' : Bool → GInf E s' → ℂ} {d : Bool}
    {Φ : MvPolynomial (NumberField.InfinitePlace E × N' × N) ℂ} (h_edge : IsEdgeFamily α k k' d Φ)
    (j : I) {𝔪 : Modulus E} (Ψ : Matrix N' N 𝔪.ResidueRing → ℂ) (u : Gf E N') (x : T.Form (k' !d))
    (g : G E s) :
    (modTransposedLift S T (α j) Φ Ψ (k' !d) (k !d) (T.formRep (k' !d) u⁻¹ x)).val g =
      ∫ h : G E s', modKernel S T (α j N) (α j N') 𝔪 Ψ Φ g (h * (1, u)) * x.val h
        ∂T.quotMeasure := by
  rw [(h_edge.isArrow_swap S T Ψ j).coe_formLift,
    show (T.formRep (k' !d) u⁻¹ x).val = fun h ↦ x.val (h * (1, u)⁻¹) from
      funext fun h ↦ by simp [formRep_apply],
    ← ThetaKernel.lift_omega_left _ x.prop.toIsAutomorphic (1, u)]
  simp [Space.lift, modKernel, pairTheta, rep_apply_apply]

/-- The pair of central elements `𝔪.flipScalar` of the unitary groups of `S` and `T` acts on a datum
`φ`, in the Weil representation `pairWeil`, by the value of the character `pairChar`. -/
lemma pairWeil_flipScalar (α β : AutChar E) (𝔪 : Modulus E) (φ : 𝒮 (S.hom T)) :
    pairWeil S T α β ((1, 𝔪.flipScalar N), 1, 𝔪.flipScalar N') φ =
      pairChar (s := s) (s' := s') α β ((1, 𝔪.flipScalar N), 1, 𝔪.flipScalar N') • φ := by
  rw [pairWeil_apply, Modulus.flipScalar, Modulus.flipScalar, G.onHom_scalarFin]
  simp [Prod.mk_one_one]

/-- The character `(α M)⁻¹ υⁿ` on a space with index type `M` of cardinality `n`, where
`υ = upsilonU1` is the splitting character of the Weil data, restricted to the norm-one ideles. The
conjugate of a theta kernel with characters `α` is a multiple of a kernel from the opposite space
with these characters (`Weil.conj_modKernel_eq_mul_modKernel_neg`). -/
def oppositeChar (α : ∀ (M : Type) [Fintype M], AutChar E) (M : Type) [Fintype M] : AutChar E :=
  (α M)⁻¹ * upsilonU1 ^ card M

/-- Evaluate the opposite character at an index type of rank `card M`. -/
lemma oppositeChar_eq (α : ∀ (M : Type) [Fintype M], AutChar E) (M : Type) [Fintype M] :
    oppositeChar α M = (α M)⁻¹ * upsilonU1 ^ card M := rfl

/-- The opposite character has the opposite tame part and the rank minus the original weight. -/
instance oppositeChar_hasWeight (α : ∀ (M : Type) [Fintype M], AutChar E)
    (M : Type) [Fintype M] {e ψ} [(α M).HasWeight e ψ] :
    (oppositeChar α M).HasWeight (fun w ↦ (card M : ℤ) + (-e) w) ψ⁻¹ := by
  rw [oppositeChar_eq]
  infer_instance

open Analysis.Exchange DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange ThetaLift.Exchange UnitaryGroups.Exchange Weil.Exchange in
/-- Multiply the conjugate of the finite datum translated by `normNegOne⁻¹`
by the source-sign phase and the Petersson factor of the supplied real convolver. -/
noncomputable def Exchange.adjointThetaDatum (k : GInf E s' → ℂ) (α : C_c(GInf E s', ℂ))
    {𝔪 : Modulus E} (Ψ : Matrix N' N 𝔪.ResidueRing → ℂ) : Matrix N' N 𝔪.ResidueRing → ℂ :=
  thetaNegSourcePhase S T • realConvPeterssonFactor k α • fun x ↦ conj (Ψ (𝔪.normNegOne⁻¹ • x))

open Analysis.Exchange DiscreteSeries.Exchange MatrixAlgebra.Exchange ThetaLift.Exchange NumberFields.Exchange ThetaLift.Exchange UnitaryGroups.Exchange Weil.Exchange ThetaLift.Exchange.IsEdgeFamily in
/-- The transposed lift with `adjointThetaDatum` is adjoint to the original lift after
identifying forms on the opposite space by `formNegEquiv`. The real convolution relation
is supplied for the conjugate polynomial and the polynomial of the opposite edge. -/
theorem _root_.ThetaLift.Exchange.IsEdgeFamily.inner_modLift_eq_inner_modTransposedLift
    {l : NumberField.InfinitePlace E → N → ℤ} {a : I → ∀ (M : Type) [Fintype M], AutChar E}
    {k' : Bool → GInf E s' → ℂ} {Φ Φ' : MvPolynomial (NumberField.InfinitePlace E × N' × N) ℂ}
    (h_edge : IsEdgeFamily a (kernelPair l s) k' false Φ)
    (h_neg_edge : IsEdgeFamily (fun j : I ↦ oppositeChar (a j)) (kernelPair l (-s)) k' true Φ')
    {α : C_c(GInf E s', ℂ)}
    (hα : ∀ (i : I) (S₀ : Space E N (-s)) (T₀ : Space E N' s') (𝔪 : Modulus E)
      (Ξ : Matrix N' N 𝔪.ResidueRing → ℂ) (y : S₀.Form (kernelPair l (-s) true)),
      lift (pairThetaKer S₀ T₀ (oppositeChar (a i) N) (oppositeChar (a i) N'))
          (modDatum S₀ T₀ 𝔪 Ξ (Fock.polyVector (realSigns E (homSigns (-s) s')) (Φ.map conj))) y.val =
        realConv α (modLift S₀ T₀ (oppositeChar (a i)) Φ' Ξ (kernelPair l (-s) true) (k' true) y))
    (j : I) {𝔪 : Modulus E} (Ψ : Matrix N' N 𝔪.ResidueRing → ℂ)
    (y : S.Form (typeKernel l s)) (x : T.Form (k' false)) :
    ⟪x, modLift S T (a j) Φ Ψ (typeKernel l s) (k' false) y⟫ =
      ⟪modTransposedLift S.neg T (oppositeChar (a j)) Φ' (adjointThetaDatum S T (k' true) α Ψ)
        (k' false) (typeKernel l (-s)) x, formNegEquiv S l y⟫ := by
  -- Negating `S` conjugates the theta kernel up to a factor `c`, at the price of replacing `Ψ` by
  -- `Ψ₀` and `Φ` by its conjugate; that polynomial is traded for `Φ'` and a factor `κ`.
  let b : ∀ (M : Type) [Fintype M], AutChar E := oppositeChar (a j)
  let c := thetaNegSourcePhase S T
  have h_neg := (conj_modKernel_eq_mul_modKernel_neg S T).2
  let κ := star (realConvPeterssonFactor (k' true) α)
  have hκ := h_neg_edge.petersson_lift_eq_mul_inner_modTransposedLift_of_realConv (Φ.map conj) hα
  let Ψ₀ (x : Matrix N' N 𝔪.ResidueRing) : ℂ := conj (Ψ (𝔪.normNegOne⁻¹ • x))
  let y' : S.neg.Form (typeKernel l (-s)) := formNegEquiv S l y
  -- `L` is the lift of the conjugate of `y'` from `S.neg`, with `Ψ₀` and the conjugate of `Φ`
  let L : G E s' → ℂ := Space.lift (pairThetaKer S.neg T (b N) (b N'))
    (modDatum S.neg T 𝔪 Ψ₀ (Fock.polyVector (realSigns E (homSigns (-s) s')) (Φ.map conj)))
    (star y'.val)
  have h_conj (g : G E s') :
      conj ((modLift S T (a j) Φ Ψ (typeKernel l s) (k' false) y).val g) = c * L g := by
    have h_kernel : (modLift S T (a j) Φ Ψ (typeKernel l s) (k' false) y).val g =
        ∫ g' : G E s, modKernel S T (a j N) (a j N') 𝔪 Ψ Φ g' g * y.val g' ∂S.quotMeasure :=
      congrFun ((h_edge.isArrow_lift S T Ψ j).coe_formLift y) g
    rw [h_kernel]
    simp [c, L, b, Ψ₀, y', lift_modDatum_apply, integral_neg_quotMeasure, formNegEquiv_apply_neg,
      ← integral_conj, h_neg, oppositeChar_eq, mul_assoc, integral_const_mul]
  have h_trade : T.petersson x.val (star L) =
      κ * ⟪modTransposedLift S.neg T b Φ' Ψ₀ (k' false) (typeKernel l (-s)) x, y'⟫ :=
    hκ j S.neg T 𝔪 Ψ₀ y' x
  calc ⟪x, modLift S T (a j) Φ Ψ (typeKernel l s) (k' false) y⟫
      = conj c * T.petersson x.val (star L) := by
        rw [← inner_conj_symm, ← conj_petersson, ← map_mul]
        simp [inner_eq_petersson, petersson, h_conj, mul_assoc, integral_const_mul]
    _ = ⟪(c * conj κ) • modTransposedLift S.neg T b Φ' Ψ₀ (k' false) (typeKernel l (-s)) x,
      y'⟫ := by
        rw [h_trade, inner_smul_left, map_mul, conj_conj, mul_assoc]
    _ = _ := by
      have κ_conj : conj κ = realConvPeterssonFactor (k' true) α := by
        simp [κ, Complex.star_def]
      simp [adjointThetaDatum, b, c, y', Ψ₀, κ_conj, modTransposedLift, modDatum, Pi.smul_comp, smul_smul]

end ThetaLift

end TriangleArrows

end
