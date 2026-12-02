module

public import Lib.Weil.Periods.ConstantTerm -- shake: keep

/-!
# Linear maps and integrals for the Poincaré map

Riesz representation, level traces of automorphic forms and integrability of an
equivariant function against an automorphic function.
-/

@[expose] public section

open MeasureTheory ComplexConjugate
noncomputable section
namespace New

section Riesz
variable {M F : Type*} [AddCommGroup M] [Module ℂ M] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ F]

/-- On an inner product space `F` of finite dimension, every conjugate linear form is `y ↦ ⟨y, z⟩`
for a unique vector `z` (Riesz). -/
lemma bijective_flip_innerₛₗ : Function.Bijective (innerₛₗ ℂ (E := F)).flip := by
  have : CompleteSpace F := FiniteDimensional.complete ℂ F
  refine ⟨fun z z' h_eq ↦ ext_inner_left ℂ (LinearMap.congr_fun h_eq), fun l ↦ ?_⟩
  -- Apply the Riesz theorem to the linear form `conj ∘ l`.
  let z : F := (InnerProductSpace.toDual ℂ F).symm
    ((starRingEnd ℂ).toSemilinearMap ∘ₛₗ l).toContinuousLinearMap
  have hz (y : F) : inner ℂ z y = conj (l y) := InnerProductSpace.toDual_symm_apply
  refine ⟨z, LinearMap.ext fun y ↦ ?_⟩
  rw [LinearMap.flip_apply, innerₛₗ_apply_apply, ← inner_conj_symm, hz, Complex.conj_conj]

/-- The linear map that sends `x` to the vector representing the conjugate linear form `B x`. -/
def rieszMap (B : M →ₗ[ℂ] F →ₗ⋆[ℂ] ℂ) : M →ₗ[ℂ] F :=
  (LinearEquiv.ofBijective (innerₛₗ ℂ).flip bijective_flip_innerₛₗ).symm.toLinearMap ∘ₗ B

/-- The inner product of `y` with `rieszMap B x` is `B x y`. -/
lemma inner_rieszMap (B : M →ₗ[ℂ] F →ₗ⋆[ℂ] ℂ) (x : M) (y : F) :
    inner ℂ y (rieszMap B x) = B x y := by
  have h_flip : (innerₛₗ ℂ).flip (rieszMap B x) = B x :=
    (LinearEquiv.ofBijective (innerₛₗ ℂ).flip bijective_flip_innerₛₗ).apply_symm_apply (B x)
  rw [← h_flip, LinearMap.flip_apply, innerₛₗ_apply_apply]

end Riesz

namespace Space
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

/-- If a form `z` is right invariant under `J`, then the sum of its translates under
representatives of `K / (J ∩ K)` is right invariant under `K`. -/
lemma Form.hasLevel_levelTrace {J : Subgroup (Gf E n)} (K : Subgroup (Gf E n))
    [Fintype (K ⧸ J.subgroupOf K)] {z : V.Form e} (hz : HasLevel z J) :
    HasLevel (z.levelTrace J K) K := by
  intro k hk x
  rw [levelTrace_apply, levelTrace_apply]
  -- Left multiplication by `k` permutes the cosets.
  refine Fintype.sum_equiv (MulAction.toPerm (⟨k, hk⟩ : K)) _ _ fun q ↦ ?_
  obtain ⟨⟨j, hj_mem⟩, hj⟩ := QuotientGroup.mk_out_eq_mul (J.subgroupOf K) (⟨k, hk⟩ * q.out)
  have h_out : (((⟨k, hk⟩ : K) • q).out : Gf E n) = k * q.out * j := by
    rw [← MulAction.Quotient.mk_smul_out, smul_eq_mul, hj, Subgroup.coe_mul, Subgroup.coe_mul]
  rw [MulAction.toPerm_apply, h_out, ← hz j hj_mem (x * (1, k) * (1, (q.out : Gf E n)))]
  simp only [mul_assoc, Prod.mk_mul_mk, mul_one]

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

end Space

namespace Grading
variable {E ι X : Type} [Field E] [CMType E] [WeilData E] [Fintype ι] [DecidableEq ι] [Fintype X]
  [DecidableEq X] {s : ℕ} {ε : ι → ℤˣ} {N : E} {V : Space E ι ε} {Y : Grading V N X s}

/-- Let `W` be an equivariant function on `R(𝔸)`: it is continuous and left invariant under `R(F)`,
and `W (u r) = ψ_U (u) W (r)` for `u` in the subgroup `U^{≥2}(𝔸)` of elements for which `u - 1`
raises the grading by at least `2`. Let `y` be an automorphic function on the unitary group `G E ε`
of `V`, and let `x` be a point of `G E ε`. Then `r ↦ W r * y (r * x)` is integrable over
`[R] = R(F) \ R(𝔸)`, because it is continuous on a compact quotient. -/
lemma IsEquivariant.integrable_mul {W : Y.besselGroup → ℂ} (hW : Y.IsEquivariant W)
    {y : G E ε → ℂ} (hy : V.IsAutomorphic y) (x : G E ε) :
    Integrable (fun r : Y.besselGroup ↦ W r * y (r.1 * x)) Y.besselMeasure := by
  refine integrable_of_isCocompact Y.isCocompact_ratBessel
    (hW.continuous.mul (hy.continuous.comp (by fun_prop))) fun γ hγ r ↦ ?_
  have h_rat : γ.1 ∈ V.Γ := (Subgroup.mem_subgroupOf.1 hγ).1
  rw [hW.rat_mul γ h_rat, Subgroup.coe_mul, mul_assoc, hy.rat_mul γ h_rat]

end Grading

end New
