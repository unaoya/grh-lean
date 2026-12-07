module

public import AutomorphicTheory.ThetaLift.Weil.Periods.ConstantTerm -- shake: keep

/-!
# Linear maps and integrals for the Poincaré map

Riesz representation, level traces of automorphic forms and integrability of an
equivariant function against an automorphic function.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section


open MeasureTheory ComplexConjugate
noncomputable section
namespace AutomorphicForm

section Riesz
variable {M F : Type*} [AddCommGroup M] [Module ℂ M] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ F]

/-- A vector represents the conjugate-linear functional given by taking its inner product
with the argument in the first slot. -/
def rieszEquiv : F ≃ₗ[ℂ] (F →ₗ⋆[ℂ] ℂ) := by
  letI : CompleteSpace F := FiniteDimensional.complete ℂ F
  let represent (l : F →ₗ⋆[ℂ] ℂ) : F :=
    (InnerProductSpace.toDual ℂ F).symm
      ((starRingEnd ℂ).toSemilinearMap ∘ₛₗ l).toContinuousLinearMap
  have h_inner (l : F →ₗ⋆[ℂ] ℂ) (y : F) : inner ℂ y (represent l) = l y := by
    have h_dual : inner ℂ (represent l) y = conj (l y) := InnerProductSpace.toDual_symm_apply
    rw [← inner_conj_symm, h_dual, Complex.conj_conj]
  exact {
    toLinearMap := (innerₛₗ ℂ).flip
    invFun := represent
    left_inv := fun z ↦ ext_inner_left ℂ (h_inner ((innerₛₗ ℂ).flip z))
    right_inv := fun l ↦ LinearMap.ext (h_inner l) }

/-- The linear map that sends `x` to the vector representing the conjugate linear form `B x`. -/
def rieszMap (B : M →ₗ[ℂ] F →ₗ⋆[ℂ] ℂ) : M →ₗ[ℂ] F :=
  rieszEquiv.symm.toLinearMap ∘ₗ B

/-- The inner product of `y` with `rieszMap B x` is `B x y`. -/
lemma inner_rieszMap (B : M →ₗ[ℂ] F →ₗ⋆[ℂ] ℂ) (x : M) (y : F) :
    inner ℂ y (rieszMap B x) = B x y := by
  have h_flip : (innerₛₗ ℂ).flip (rieszMap B x) = B x :=
    rieszEquiv.apply_symm_apply (B x)
  rw [← h_flip, LinearMap.flip_apply, innerₛₗ_apply_apply]

end Riesz

end AutomorphicForm
namespace UnitaryGroups.Space
open AutomorphicForm
variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  {V : Space E n s} {e : GInf E s → ℂ}

lemma Form.add_apply (y z : V.Form e) (x : G E s) : (y + z) x = y x + z x := rfl

lemma Form.smul_apply (c : ℂ) (y : V.Form e) (x : G E s) : (c • y) x = c * y x := rfl

/-- The sum of the right translates of a form `z` under the chosen representatives of
`K / (J ∩ K)`, for subgroups `J` and `K` of the finite adelic group. -/
def Form.levelTrace (J K : Subgroup (Gf E n)) [Fintype (K ⧸ J.subgroupOf K)] (z : V.Form e) :
    V.Form e :=
  ∑ q : K ⧸ J.subgroupOf K, V.formRep e q.out z

/-- The value of `z.levelTrace J K` at `x` is the sum, over the cosets `q` in `K ⧸ J.subgroupOf K`,
of `z (x * (1, q.out))`. This is the value of `z` at `x` translated on the right by the chosen
representative of `q`. -/
lemma Form.levelTrace_apply (J K : Subgroup (Gf E n)) [Fintype (K ⧸ J.subgroupOf K)]
    (z : V.Form e) (x : G E s) :
    z.levelTrace J K x = ∑ q : K ⧸ J.subgroupOf K, z (x * (1, (q.out : Gf E n))) := by
  exact (congrFun (Submodule.coe_sum ..) x).trans (Finset.sum_apply ..)

/-- For a form fixed by the level `J`, any choice of representatives of
`K / (J ∩ K)` gives the same sum of right translates. -/
lemma Form.levelTrace_apply_of_representatives
    (J K : Subgroup (Gf E n)) [Fintype (K ⧸ J.subgroupOf K)] {z : V.Form e}
    (hz : HasLevel z J) (r : K ⧸ J.subgroupOf K → K)
    (hr : ∀ q, (QuotientGroup.mk (r q) : K ⧸ J.subgroupOf K) = q) (x : G E s) :
    z.levelTrace J K x = ∑ q : K ⧸ J.subgroupOf K, z (x * (1, (r q : Gf E n))) := by
  rw [levelTrace_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  obtain ⟨⟨j, hj⟩, h_rep⟩ := QuotientGroup.mk_out_eq_mul (J.subgroupOf K) (r q)
  rw [hr q] at h_rep
  have h_out : (q.out : Gf E n) = (r q : Gf E n) * j := congrArg Subtype.val h_rep
  rw [h_out, ← hz j hj (x * (1, (r q : Gf E n)))]
  simp only [mul_assoc, Prod.mk_mul_mk, mul_one]

/-- If a form `z` is right invariant under `J`, then the sum of its translates under
representatives of `K / (J ∩ K)` is right invariant under `K`. -/
lemma Form.hasLevel_levelTrace {J : Subgroup (Gf E n)} (K : Subgroup (Gf E n))
    [Fintype (K ⧸ J.subgroupOf K)] {z : V.Form e} (hz : HasLevel z J) :
    HasLevel (z.levelTrace J K) K := by
  intro k hk x
  let a : K := ⟨k, hk⟩
  let r (q : K ⧸ J.subgroupOf K) : K := a * (a⁻¹ • q).out
  have hr (q : K ⧸ J.subgroupOf K) : (QuotientGroup.mk (r q) : K ⧸ J.subgroupOf K) = q := by
    have h_mk : (QuotientGroup.mk (a * (a⁻¹ • q).out) : K ⧸ J.subgroupOf K) = q := by
      rw [← smul_eq_mul, MulAction.Quotient.mk_smul_out, smul_inv_smul]
    exact h_mk
  calc
    (z.levelTrace J K) (x * (1, k)) =
        ∑ q : K ⧸ J.subgroupOf K, z ((x * (1, k)) * (1, (q.out : Gf E n))) :=
      levelTrace_apply J K z _
    _ = ∑ q : K ⧸ J.subgroupOf K, z (x * (1, (r q : Gf E n))) := by
      refine Fintype.sum_equiv (MulAction.toPerm a) _ _ fun q ↦ ?_
      simp only [MulAction.toPerm_apply, r, inv_smul_smul, Subgroup.coe_mul, a,
        mul_assoc, Prod.mk_mul_mk, mul_one]
    _ = z.levelTrace J K x := (levelTrace_apply_of_representatives J K hz r hr x).symm

/-- Let `y` be a form of level `K` and `z` any form. The integral against `y` of the sum of the
translates of `z` under representatives of `K / (J ∩ K)` is `[K : J ∩ K]` times the integral of
`z · y`, both over the quotient of `G` by its rational points. -/
lemma Form.integral_levelTrace_mul {J : Subgroup (Gf E n)} (K : Subgroup (Gf E n))
    [Fintype (K ⧸ J.subgroupOf K)] {e' : GInf E s → ℂ} (z : V.Form e) {y : V.Form e'}
    (hy : HasLevel y K) :
    ∫ x : G E s, z.levelTrace J K x * y x ∂V.quotMeasure =
      J.relIndex K * ∫ x : G E s, z x * y x ∂V.quotMeasure := by
  have h_aut : V.IsAutomorphic fun x ↦ z x * y x :=
    z.2.toIsAutomorphic.map₂ y.2.toIsAutomorphic (fun a b ↦ a * b) (by fun_prop)
  -- The integral is invariant under right translation, which fixes `y`.
  have h_term (k : K) : ∫ x, z (x * (1, (k : Gf E n))) * y x ∂V.quotMeasure =
      ∫ x, z x * y x ∂V.quotMeasure := by
    rw [← (integral_comp_mul_right (1, (k : Gf E n)) h_aut.rat_mul h_aut.continuous).1]
    simp only [hy k k.2]
  have h_int (k : K) : Integrable (fun x ↦ z (x * (1, (k : Gf E n))) * y x) V.quotMeasure :=
    (z.2.comp_mul_right k).memLp.integrable_mul y.2.memLp
  simp only [levelTrace_apply, Finset.sum_mul]
  rw [integral_finsetSum _ fun q _ ↦ h_int q.out]
  simp [h_term, Subgroup.relIndex, Subgroup.index]

end UnitaryGroups.Space
namespace UnitaryGroups.Grading
open AutomorphicForm
variable {E ι X : Type} [Field E] [CMType E] [WeilData E] [Fintype ι] [DecidableEq ι] [Fintype X]
  [DecidableEq X] {s : ℕ} {ε : ι → ℤˣ} {N : E} {V : Space E ι ε} {Y : Grading V N X s}

omit [Fintype X] in
/-- Let `W` be an equivariant function on `R(𝔸)`: it is continuous and left invariant under `R(F)`,
and `W (u r) = ψ_U (u) W (r)` for `u` in the subgroup `U^{≥2}(𝔸)` of elements for which `u - 1`
raises the grading by at least `2`. Let `y` be an automorphic function on the unitary group `G E ε`
of `V`, and let `x` be a point of `G E ε`. Then `r ↦ W r * y (r * x)` is integrable over
`[R] = R(F) \ R(𝔸)`, because it is continuous on a compact quotient. -/
lemma IsEquivariant.integrable_mul {W : Y.besselGroup → ℂ} (hW : Y.IsEquivariant W)
    {y : G E ε → ℂ} (hy : V.IsAutomorphic y) (x : G E ε) :
    Integrable (fun r : Y.besselGroup ↦ W r * y (r.1 * x)) Y.besselMeasure := by
  let : Fintype X := Fintype.ofInjective (Y.indexEquiv ∘ Sum.inl)
    (Y.indexEquiv.injective.comp Sum.inl_injective)
  refine integrable_of_isCocompact Y.isCocompact_ratBessel
    (hW.continuous.mul (hy.continuous.comp (by fun_prop))) fun γ hγ r ↦ ?_
  have h_rat : γ.1 ∈ V.Γ := (Subgroup.mem_subgroupOf.1 hγ).1
  rw [hW.rat_mul γ h_rat, Subgroup.coe_mul, mul_assoc, hy.rat_mul γ h_rat]


/-- Pair the Bessel coefficient of an algebraic form on the positive block with a form
on the graded space translated by `g` at infinity. The source and target submodules can
impose levels; the underlying period is linear in the source and conjugate linear
in the target. -/
def besselPeriodOn (Y : Grading V N X s) (hs : Odd s)
    {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e : NumberField.InfinitePlace E → ℤ}
    {e' : GInf E ε → ℂ} (A : Submodule ℂ (AlgForm (E := E) X κ e))
    (B : Submodule ℂ (V.Form e')) (g : GInf E ε)
    (t : (WeylIndex X κ → ℂ) →ₗ[ℂ] ℂ) : A →ₗ[ℂ] B →ₗ⋆[ℂ] ℂ :=
  have h_int (φ : A) (y : B) : Integrable
      (fun r : Y.besselGroup ↦ Y.sourceFn t φ.1 r * conj (y.1 (r.1 * (g, 1))))
      Y.besselMeasure :=
    (Y.isEquivariant_sourceFn hs t φ.1).integrable_mul y.1.2.toIsAutomorphic.conj (g, 1)
  LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ)
    (fun φ y ↦ ∫ r : Y.besselGroup, Y.sourceFn t φ.1 r * conj (y.1 (r.1 * (g, 1))) ∂Y.besselMeasure)
    (fun φ ψ y ↦ by simp [Grading.sourceFn_add, add_mul, integral_add (h_int φ y) (h_int ψ y)])
    (fun c φ y ↦ by simp [Grading.sourceFn_smul, mul_assoc, integral_const_mul])
    (fun φ y y' ↦ by simp [Space.Form.add_apply, mul_add, integral_add (h_int φ y) (h_int φ y')])
    (fun c φ y ↦ by simp [Space.Form.smul_apply, mul_left_comm _ (conj c), integral_const_mul])

/-- The form representing the Bessel period in the finite-dimensional target space. -/
def besselRieszMap (Y : Grading V N X s) (hs : Odd s)
    {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e : NumberField.InfinitePlace E → ℤ}
    {e' : GInf E ε → ℂ} (A : Submodule ℂ (AlgForm (E := E) X κ e))
    (B : Submodule ℂ (V.Form e')) [FiniteDimensional ℂ B] (g : GInf E ε)
    (t : (WeylIndex X κ → ℂ) →ₗ[ℂ] ℂ) : A →ₗ[ℂ] B :=
  rieszMap (Y.besselPeriodOn hs A B g t)

end UnitaryGroups.Grading
namespace AutomorphicForm

end AutomorphicForm
