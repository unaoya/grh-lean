module

public import NumberTheory.NumberFields.Adelic.Hecke.Basic
public import Foundations.LinearAlgebra.General.LinearAlgebra.IntegralLattices

/-!
# Hecke functions of the integral linear group

The inverse transpose and Smith form over a valuation subring give the adjoint
and the commutativity of the Hecke operators of the integral linear group.
-/

open Analysis MatrixAlgebra NumberFields

namespace NumberFields.IsHeckeFunction
end NumberFields.IsHeckeFunction

@[expose] public section


noncomputable section

namespace AutomorphicForm

open QuotientGroup Matrix Units

variable {n : Type*} [Fintype n] [DecidableEq n]

variable {A W W' F : Type*} [CommSemiring A] [AddCommMonoid W] [Module A W] [AddCommMonoid W']
  [Module A W'] [Field F]
  {O : ValuationSubring F} {π : Representation A (GL n F) W} {π' : Representation A (GL n F) W'}
  {f f' : GL n F → A} {v : W}

/-! ### Gelfand's trick -/

open NumberFields.IsHeckeFunction in
/-- The adjoint of `f` is `g ↦ σ (f g⁻¹)`. Let `O` be a valuation subring of a field `F` and
`K = GL n O` in `GL n F`. Let `π`, `π'` be representations of `GL n F` over a commutative semiring
`A` on `W`, `W'`. For `f : GL n F → A`, `heckeFun π K f` is the operator `∑ f g • π g` over
representatives `g` of the cosets `g K`. Let `f` be left and right `K`-invariant and supported on
finitely many cosets `g K`. Let `B` be a `GL n F`-invariant pairing of `W` with `W'` that is
`σ`-semilinear in the first argument and linear in the second, and let `v`, `v'` be vectors fixed by
`K`. Then (a) `g ↦ σ (f g⁻¹)` is again left and right `K`-invariant and supported on finitely many
cosets, and (b) `B (heckeFun π K f v) v' = B v (heckeFun π' K (g ↦ σ (f g⁻¹)) v')`. -/
lemma _root_.NumberFields.IsHeckeFunction.heckeFun_adjoint (hf : IsHeckeFunction (intGL n O.toSubring) f) {σ : A →+* A}
    {Z : Type*} [AddCommMonoid Z] [Module A Z] (B : W →ₛₗ[σ] W' →ₗ[A] Z) {v' : W'}
    (hv : v ∈ levelSpace (A := A) π (intGL n O.toSubring))
    (hB : ∀ (g : GL n F) (x : W) (y : W'), B (π g x) (π' g y) = B x y)
    (hv' : v' ∈ levelSpace π' (intGL n O.toSubring)) :
    letI K : Subgroup (GL n F) := intGL n O.toSubring
    IsHeckeFunction K (fun g : GL n F ↦ σ (f g⁻¹)) ∧
      B (heckeFun π K f v) v' = B v (heckeFun π' K (fun g : GL n F ↦ σ (f g⁻¹)) v') := by
  -- `invTransposeGL` permutes the cosets `g K` and sends `g` into `K g⁻¹ K`, so the
  -- `invTransposeGL g` serve as representatives in the sum for the adjoint.
  obtain ⟨hf_fin, hf_inv⟩ := hf
  set K : Subgroup (GL n F) := intGL n O.toSubring
  have transpose_term_eq (g : GL n F) :
      f (invTransposeGL g)⁻¹ = f g ∧ B v (π' (invTransposeGL g) v') = B (π g v) v' := by
    obtain ⟨order⟩ := Fintype.truncEquivFin n
    let split := ValuationPairOps.ofValuationSubring O
    let k := transposeSmithFactorOfOrder split order.symm g⁻¹
    have hk : k ∈ K := (transposeSmithFactorOfOrder_spec split order.symm g⁻¹).1
    have hg : invTransposeGL g = invTransposeGL k * g⁻¹ * k := by
      simpa only [inv_inv, k] using (transposeSmithFactorOfOrder_spec split order.symm g⁻¹).2
    have hk' : invTransposeGL k ∈ K := (invTransposeGL_mem_intGL k).2 hk
    -- Move `invTransposeGL k` and `g⁻¹` to the left side of `B`; `k` fixes `v'` and
    -- `(invTransposeGL k)⁻¹` fixes `v`.
    have move (g : GL n F) (x : W) (y : W') : B x (π' g y) = B (π g⁻¹ x) y := by simp [← hB g⁻¹ x]
    have fix_v : π (invTransposeGL k)⁻¹ v = v := by
      simpa using mem_levelSpace.1 hv ⟨_, inv_mem hk'⟩
    have fix_v' : π' k v' = v' := by simpa using mem_levelSpace.1 hv' ⟨k, hk⟩
    exact ⟨by simp [hg, hf_inv, hk, hk'],
      by simp only [hg, map_mul, Module.End.mul_apply, fix_v', move, fix_v, inv_inv]⟩
  obtain ⟨adjoint_finite, sum_eq⟩ : HasFiniteCosets K (fun g : GL n F ↦ σ (f g⁻¹)) ∧
      heckeFun π' K (fun g : GL n F ↦ σ (f g⁻¹)) v' = ∑ q ∈ hf_fin.toFinset,
        σ (f (invTransposeGL q.out)⁻¹) • π' (invTransposeGL q.out) v' :=
    heckeFun_eq_sum_pullback (by simp [hf_inv]) hv' hf_fin.toFinset invTransposeGL
      (fun g _ ↦ ⟨invTransposeGL.symm g, by simp⟩)
      (fun a b ↦ by rw [← map_inv, ← map_mul, invTransposeGL_mem_intGL])
      (by simp +contextual [transpose_term_eq])
  refine ⟨⟨adjoint_finite, fun g k hk ↦ by simp [hf_inv, hk]⟩, ?_⟩
  simp [sum_eq, heckeFun_eq_sum_toFinset hf_fin, transpose_term_eq]

open NumberFields.IsHeckeFunction in
/-- Let `O` be a valuation subring of a field `F`. A function `f` on `GL n F` that is left and right
invariant under `K = GL n O` and supported on finitely many cosets `g K` takes the same value at `g`
and at its transpose `invTransposeGL g⁻¹`. -/
lemma _root_.NumberFields.IsHeckeFunction.apply_invTransposeGL_inv (hf : IsHeckeFunction (intGL n O.toSubring) f)
    (g : GL n F) : f (invTransposeGL g⁻¹) = f g := by
  obtain ⟨order⟩ := Fintype.truncEquivFin n
  let split := ValuationPairOps.ofValuationSubring O
  let k := transposeSmithFactorOfOrder split order.symm g
  have hk : k ∈ intGL n O.toSubring := (transposeSmithFactorOfOrder_spec split order.symm g).1
  have hg : invTransposeGL g⁻¹ = invTransposeGL k * g * k :=
    (transposeSmithFactorOfOrder_spec split order.symm g).2
  obtain ⟨-, hf_inv⟩ := hf
  simp [hg, hf_inv, hk, -map_inv]

open NumberFields.IsHeckeFunction in
/-- Let `K` be a subgroup of `GL n F`, let `f`, `f'` be left and right `K`-invariant and supported
on finitely many cosets `g K`, and let `v` be fixed by `K` in the representation `π`. The operator
of `f'` applied after the operator of `f` acts on `v` as the operator of the convolution
`x ↦ ∑ f' q * f (q⁻¹ * x)`, here written as a sum over representatives `q` of all cosets. -/
lemma _root_.NumberFields.IsHeckeFunction.heckeFun_heckeFun_eq_finsum {K : Subgroup (GL n F)} (hf : IsHeckeFunction K f)
    (hf' : IsHeckeFunction K f') (hv : v ∈ levelSpace π K) :
    heckeFun π K f' (heckeFun π K f v) =
      heckeFun π K (fun x : GL n F ↦ ∑ᶠ q : GL n F ⧸ K, f' q.out * f (q.out⁻¹ * x)) v := by
  obtain ⟨hf'_fin, -⟩ := hf'
  obtain ⟨hf_fin, hf_inv⟩ := hf
  have sum_eq (x : GL n F) : ∑ᶠ q : GL n F ⧸ K, f' q.out * f (q.out⁻¹ * x) =
      ∑ q ∈ hf'_fin.toFinset, f' q.out * f (q.out⁻¹ * x) :=
    finsum_eq_sum_of_support_subset _ fun q hq ↦ by simpa using left_ne_zero_of_mul hq
  simp only [sum_eq]
  exact heckeFun_heckeFun hf_fin (fun g k ↦ by simp [hf_inv]) hv hf'_fin

open NumberFields.IsHeckeFunction in
/-- Gelfand's trick. Let `O` be a valuation subring of a field `F`, `K = GL n O` in `GL n F`, and
`π` a representation of `GL n F` over a commutative semiring `A` on `W`. For `f : GL n F → A`,
`heckeFun π K f` is the operator `∑ f g • π g` over representatives `g` of the cosets `g K`. If `f`
and `f'` are left and right `K`-invariant and each is supported on finitely many cosets `g K`, then
their operators commute on every vector `v` fixed by `K`.

This is the commutativity of the spherical Hecke algebra (Gelfand, Satake) for `GL n` and
`K = GL n O`, stated for its action on `K`-fixed vectors. -/
lemma _root_.NumberFields.IsHeckeFunction.heckeFun_comm (hf : IsHeckeFunction (intGL n O.toSubring) f)
    (hf' : IsHeckeFunction (intGL n O.toSubring) f')
    (hv : v ∈ levelSpace (A := A) π (intGL n O.toSubring)) :
    letI T : (GL n F → A) → Module.End A W := heckeFun π (intGL n O.toSubring)
    T f (T f' v) = T f' (T f v) := by
  set K : Subgroup (GL n F) := intGL n O.toSubring
  -- Both composites are operators of convolutions; compare these at each `x`.
  rw [hf'.heckeFun_heckeFun_eq_finsum hf hv, hf.heckeFun_heckeFun_eq_finsum hf' hv]
  congr with x
  obtain ⟨order⟩ := Fintype.truncEquivFin n
  let split := ValuationPairOps.ofValuationSubring O
  let b := transposeSmithFactorOfOrder split order.symm x
  have hb_mem : b ∈ K := (transposeSmithFactorOfOrder_spec split order.symm x).1
  have hb_eq : invTransposeGL x⁻¹ = invTransposeGL b * x * b :=
    (transposeSmithFactorOfOrder_spec split order.symm x).2
  have hb_mem' : invTransposeGL b ∈ K := (invTransposeGL_mem_intGL b).2 hb_mem
  -- The bijection `e : q ↦ x * b * invTransposeGL q` of the coset space exchanges the two
  -- convolutions term by term.
  let e : GL n F ⧸ K ≃ GL n F ⧸ K :=
    Quotient.congr (invTransposeGL.toEquiv.trans (.mulLeft (x * b))) fun g g' ↦ by
      simp [leftRel_apply, K, ← invTransposeGL_mem_intGL (g⁻¹ * g'), mul_assoc]
  have e_mk (g : GL n F) : e ↑g = ↑(x * b * invTransposeGL g) := rfl
  refine .trans (finsum_congr fun q ↦ ?_) (finsum_comp_equiv e)
  obtain ⟨k, hk⟩ : ∃ k : K, (e q).out = x * b * invTransposeGL q.out * k := by
    simpa [← e_mk] using mk_out_eq_mul K (x * b * invTransposeGL q.out)
  -- By invariance under the transpose the right sides are
  -- `f' (invTransposeGL x⁻¹ * invTransposeGL q.out)` and `f (invTransposeGL q.out)⁻¹`.
  have hf'_eq : f' (x * b * invTransposeGL q.out * k) = f' (q.out⁻¹ * x) := by
    rw [← hf'.apply_invTransposeGL_inv (q.out⁻¹ * x), _root_.mul_inv_rev, map_mul, hb_eq]
    simp [hf'.right, mul_assoc (invTransposeGL b), hb_mem']
  have hf_eq : f ((x * b * invTransposeGL q.out * k)⁻¹ * x) = f q.out := by
    rw [← hf.apply_invTransposeGL_inv q.out]
    simp [mul_assoc, hf.right, hb_mem]
  rw [hk, hf'_eq, hf_eq, mul_comm]

end AutomorphicForm
