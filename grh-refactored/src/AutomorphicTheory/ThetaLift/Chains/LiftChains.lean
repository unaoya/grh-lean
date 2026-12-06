module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.LevelForms
public import Foundations.LinearAlgebra.General.LinearAlgebra.TensorChains
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs

/-!
# Chains of theta lifts and jointly invariant combinations

Chains of theta lifts compose along a tower of finite adelic unitary groups. At levels with
trivial stabilisers, invariant combinations can be written as sums over double cosets.

## Main definitions and results

* `ThetaLift.chain`: the composite of the first `j` lifts. It is equivariant (`ThetaLift.chain_equivariant`),
  and its values are linear in the pure tensor of the data
  (`ThetaLift.tensorChainEvaluation`).
* `ThetaLift.IsJointlyInvariant.sum_chain_mem_nsmul`: at free levels, a jointly invariant combination of
  chains is a sum with one term for each tuple of double cosets, with no denominators.

Notions from other files:
* `MatrixAlgebra.TensorChain`: The complex tensor product S_{j−1} ⊗ ⋯ ⊗ S_0, equal to ℂ for j = 0.
* `NumberFields.classAut`: `classAut Γ K g` is Γ ∩ gKg⁻¹, the stabiliser in Γ of the coset gK; here
  Γ = `stdRatPoints` is the rational unitary group of the standard definite space `UnitaryGroups.stdSpace`,
  inside the finite adelic group.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

namespace MatrixAlgebra.TensorChain
end MatrixAlgebra.TensorChain

@[expose] public section


open Exchange

noncomputable section

/-!
## Chains of theta lifts and jointly invariant combinations

A tower of finite adelic unitary groups `Gf E (n j)` is joined by theta kernels `k j`
(`ThetaLift.Kernel`). Each kernel lifts forms on `Gf E (n j)` to forms on `Gf E (n (j + 1))`
(`ThetaLift.Kernel.lift`). The forms of stage `j` take values in the Weyl module
`WeylIndex (n j) κ → ℂ` of weight `(κ, e j)`. The kernel `k j` has a space of data `S j`, an action
`ω` of the pair of groups on `S j`, and a map `jetMap` that sends a datum to a linear map from the
Weyl module of stage `j` to that of stage `j + 1`.

For a set `A`, `n • A` is the set of sums of `n` elements of `A`.
-/

namespace ThetaLift

open Finset Pointwise TensorProduct TensorChain Kernel

variable {E : Type} {M : Type*} [Field E] [CMType E] [AddCommGroup M] [Module ℚ M]
  [Module ℂ M] {n S : ℕ → Type} [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]
  [∀ j, AddCommGroup (S j)] [∀ j, Module ℂ (S j)] {κ : NumberField.InfinitePlace E → ℕ → ℕ}
  {e : ℕ → NumberField.InfinitePlace E → ℤ} {K : (j : ℕ) → Subgroup (Gf E (n j))}
  (k : ∀ j : ℕ, Kernel (n j) (n (j + 1)) κ (e j) (e (j + 1)) (K j) (S j)) [∀ j, IsLevel (K j)]

/-- The chain of `j` lifts is `L_{j-1} ∘ ⋯ ∘ L₀`, with `L_i = (k i).lift (Φ i)`.
It maps algebraic forms of stage 0 to those of stage `j`. The forms `AlgForm (n j) κ (e j)`
are smooth functions on `Gf E (n j)` that transform under rational points with weight given
by `κ τ h` columns of height `h` and determinant exponent `e j τ` at `τ`. -/
def chain (Φ : (j : ℕ) → S j) : ∀ j : ℕ, AlgForm (n 0) κ (e 0) →ₗ[ℂ] AlgForm (n j) κ (e j) :=
  compUpTo fun j ↦ (k j).lift (Φ j)

/-- The linear map obtained by summing the chains with data `Φ x`, weighted by the
finitely supported coefficients `Ψ x`. -/
abbrev weightedChainSum {X : Type*} (Ψ : X →₀ ℂ) (Φ : X → ∀ i : ℕ, S i) (j : ℕ) :
    AlgForm (n 0) κ (e 0) →ₗ[ℂ] AlgForm (n j) κ (e j) :=
  Ψ.sum fun x c ↦ c • chain k (Φ x) j

/-- The weighted chain restricted to a source subspace and followed by the linear restriction of
the final forms. The name `AdmissibleData.restrictedChain` denoted this map for the translates of the
vacuum and the restriction from the final column space to the final row space. -/
def restrictWeightedChainSum {X : Type*} {r : Type} [Fintype r] [DecidableEq r]
    {κ' : NumberField.InfinitePlace E → ℕ → ℕ} {e' : NumberField.InfinitePlace E → ℤ}
    (Ψ : X →₀ ℂ) (Φ : X → ∀ j : ℕ, S j) (m : ℕ)
    (A : Submodule ℂ (AlgForm (n 0) κ (e 0)))
    (res : AlgForm (n m) κ (e m) →ₗ[ℂ] AlgForm r κ' e') : A →ₗ[ℂ] AlgForm r κ' e' :=
  res ∘ₗ weightedChainSum k Ψ Φ m ∘ₗ A.subtype

open MatrixAlgebra.TensorChain in
/-- Simultaneously moving the input by `a 0` and factor `i` by `ω(a i, a (i + 1))`
moves the output of the chain by `a m`.
For each `j`, `k j` is a theta kernel with data `S j` from
algebraic forms on `Gf E (n j)` of weight `(κ, e j)` to forms on `Gf E (n (j + 1))` of weight
`(κ, e (j + 1))`. Its lift `(k j).lift` sends a datum and a form to the lifted form. Its action
`(k j).ω` is an action of `Gf E (n j) × Gf E (n (j + 1))` on `S j`. The chain `lift` applies the
first `m` lifts in turn to a form `φ`, using the factors of a tensor `t` of data. Let `a j` lie in
`Gf E (n j)` for every `j`, and move each factor `j` of `t` by `(k j).ω (a j, a (j + 1))`. The chain
with the moved data, applied to the right translate of `φ` by `a 0`, is the right translate by `a m`
of the chain with the data `t` applied to `φ`. -/
theorem _root_.MatrixAlgebra.TensorChain.lift_kernelLift_map_omega [WeilData E] (a : ∀ j : ℕ, Gf E (n j))
    (φ : AlgForm (n 0) κ (e 0)) (m : ℕ) (t : TensorChain S m) :
    lift (fun i : ℕ ↦ (k i).lift) (algFormRep κ (e 0) (a 0) φ) m
        (map (fun i : ℕ ↦ (k i).ω (a i, a (i + 1))) m t) =
      algFormRep κ (e m) (a m) (lift (fun i : ℕ ↦ (k i).lift) φ m t) := by
  induction m with
  | zero =>
    -- A tensor of length `0` is a scalar `c`, and both sides are `c` times the translate of `φ`.
    let c : ℂ := t
    have h_map : TensorChain.map (fun i : ℕ ↦ (k i).ω (a i, a (i + 1))) 0 t = t :=
      (mul_one c : c * 1 = c)
    have h_lift (x : AlgForm (n 0) κ (e 0)) :
        TensorChain.lift (fun i : ℕ ↦ (k i).lift) x 0 t = c • x :=
      lift_zero_apply (fun i : ℕ ↦ (k i).lift) x c
    rw [h_map, h_lift, h_lift, map_smul]
  | succ m ih =>
    -- Both sides are linear in `t`; on `s ⊗ r` use the equivariance of the last lift.
    have h_tmul (s : S m) (r : TensorChain S m) :
        (k m).lift ((k m).ω (a m, a (m + 1)) s)
            (lift (fun i : ℕ ↦ (k i).lift) (algFormRep κ (e 0) (a 0) φ) m
              (map (fun i : ℕ ↦ (k i).ω (a i, a (i + 1))) m r)) =
          algFormRep κ (e (m + 1)) (a (m + 1))
            ((k m).lift s (lift (fun i : ℕ ↦ (k i).lift) φ m r)) := by
      rw [ih r, lift_equivariant]
    have h_maps : lift (fun i : ℕ ↦ (k i).lift) (algFormRep κ (e 0) (a 0) φ) (m + 1) ∘ₗ
          map (fun i : ℕ ↦ (k i).ω (a i, a (i + 1))) (m + 1) =
        algFormRep κ (e (m + 1)) (a (m + 1)) ∘ₗ lift (fun i : ℕ ↦ (k i).lift) φ (m + 1) :=
      TensorProduct.ext' (M := S m) (N := TensorChain S m) h_tmul
    exact LinearMap.congr_fun h_maps t

open MatrixAlgebra.TensorChain in
/-- The chain takes the same value on `φ` and on `algFormRep κ (e 0) (z 0) φ`
when the paired actions are trivial and the specified action on factor `j` fixes the tensor.
Let `z i` lie in the group of stage `i`,
with `ω(z i, z (i + 1)) = 1` for every lift, let `t` be any tensor of the data of the first `m`
lifts, and let `j < m`. If `ω(1, z (j + 1))`, acting alone on the factor of the lift from stage
`j` to stage `j + 1`, fixes `t`, then the chain with data `t` has the same value at `φ` and at
the right translate of `φ` by `z 0`. -/
theorem _root_.MatrixAlgebra.TensorChain.lift_algFormRep_of_map_eq [WeilData E] {z : ∀ i : ℕ, Gf E (n i)}
    (hz : ∀ i : ℕ, (k i).ω (z i, z (i + 1)) = 1) {m j : ℕ} (hj : j < m) {t : TensorChain S m}
    (h_fix : map (fun i : ℕ ↦ if i = j then (k i).ω (1, z (i + 1)) else 1) m t = t)
    (φ : AlgForm (n 0) κ (e 0)) :
    lift (fun i : ℕ ↦ (k i).lift) (algFormRep κ (e 0) (z 0) φ) m t =
      lift (fun i : ℕ ↦ (k i).lift) φ m t := by
  -- As every `ω(z i, z (i + 1))` is trivial, `ω(1, z (j + 1))` on factor `j` is the action of the
  -- tuple `a` that is `(z i)⁻¹` up to stage `j` and `1` after it.
  set a : ∀ i : ℕ, Gf E (n i) := fun i ↦ if i ≤ j then (z i)⁻¹ else 1 with ha
  have h_absorb (i : ℕ) (g : Gf E (n i)) (g' : Gf E (n (i + 1))) :
      (k i).ω (g, g') = (k i).ω (g * z i, g' * z (i + 1)) := by
    rw [← Prod.mk_mul_mk, map_mul, hz i, mul_one]
  have h_factors : (fun i : ℕ ↦ (k i).ω (a i, a (i + 1))) =
      fun i : ℕ ↦ if i = j then (k i).ω (1, z (i + 1)) else 1 := by
    funext i
    rcases lt_trichotomy i j with h_lt | rfl | h_gt
    · simpa [ha, h_lt.le, h_lt.ne, Nat.succ_le_of_lt h_lt, Prod.mk_one_one] using
        h_absorb i (a i) (a (i + 1))
    · simpa [ha] using h_absorb i (z i)⁻¹ 1
    · simp [ha, h_gt.not_ge, h_gt.ne', (Nat.lt_succ_of_lt h_gt).not_ge, Prod.mk_one_one]
  have h_equivariant := lift_kernelLift_map_omega k a (algFormRep κ (e 0) (z 0) φ) m t
  rw [h_factors, h_fix] at h_equivariant
  simpa [ha, hj.not_ge] using h_equivariant.symm

/-- Let `φ` be fixed by the level `K 0`, and let each `a j` lie in `K j`. Acting on each datum `Φ i`
by `(a i, a (i + 1))` and applying the chain to `φ` gives the right translate by `a j` of the chain
applied to `φ`. -/
lemma chain_equivariant [WeilData E] {φ : AlgForm (n 0) κ (e 0)}
    (hφ : φ ∈ levelSpace (algFormRep κ (e 0)) (K 0)) (a : ∀ j : ℕ, K j)
    (Φ : (j : ℕ) → S j) (j : ℕ) :
    chain k (fun i : ℕ ↦ (k i).ω (a i, (a (i + 1)).val) (Φ i)) j φ =
      algFormRep κ (e j) (a j).val (chain k Φ j φ) := by
  have h_fix : algFormRep κ (e 0) (a 0).val φ = φ := by simpa using hφ (a 0)
  simpa [chain, h_fix] using lift_kernelLift_map_omega k (fun i : ℕ ↦ (a i).val) φ j (pure Φ j)

/-- The chain of `p` pairs is `B_{p-1} ∘ ⋯ ∘ B₀`, with
`B_i = liftInPairs (fun j ↦ (k j).lift) i (Φ i)`. It maps stage 0 to stage `2 * p`. -/
def doubleLiftChain (Φ : (j : ℕ) → S (2 * j) ⊗[ℂ] S (2 * j + 1)) :
    ∀ p : ℕ, AlgForm (n (2 * 0)) κ (e (2 * 0)) →ₗ[ℂ] AlgForm (n (2 * p)) κ (e (2 * p)) :=
  compUpTo fun i ↦ liftInPairs (fun j ↦ (k j).lift) i (Φ i)

/-- The chain of paired lifts applied to an input form, as a linear map in the tensor of data. -/
abbrev pairedTensorLift (m : ℕ) (φ : AlgForm (n 0) κ (e 0)) :
    TensorChain (fun i ↦ S (2 * i) ⊗[ℂ] S (2 * i + 1)) m →ₗ[ℂ]
      AlgForm (n (2 * m)) κ (e (2 * m)) :=
  TensorChain.lift (TensorChain.liftInPairs fun j ↦ (k j).lift) φ m

/-- Lifting a weighted sum of tensors grouped in pairs gives the corresponding weighted sum of
the chains of single lifts. -/
lemma pairedTensorLift_sum_pure {X : Type*} (m : ℕ) (φ : AlgForm (n 0) κ (e 0))
    (Ψ : X →₀ ℂ) (Φ : X → ∀ j, S j) :
    pairedTensorLift k m φ (Ψ.sum fun x c ↦ c •
      TensorChain.pure (fun i ↦ Φ x (2 * i) ⊗ₜ Φ x (2 * i + 1)) m) =
    weightedChainSum k Ψ Φ (2 * m) φ := by
  simp [pairedTensorLift, chain, Finsupp.sum, compUpTo_liftInPairs_tmul]

/-- For a_j in `Gf E (n j)`, the operator ω(a_{2i}, a_{2i+1}) ⊗ ω(a_{2i+1}, a_{2i+2}) on the space
S_{2i} ⊗ S_{2i+1}. -/
def twoKernelAction (a : ∀ j : ℕ, Gf E (n j)) (i : ℕ) :
    S (2 * i) ⊗[ℂ] S (2 * i + 1) →ₗ[ℂ] S (2 * i) ⊗[ℂ] S (2 * i + 1) :=
  map ((k (2 * i)).ω (a (2 * i), a (2 * i + 1)))
    ((k (2 * i + 1)).ω (a (2 * i + 1), a (2 * i + 1 + 1)))

/-- The levels of a chain fix the tensor of paired data when the terminal component is trivial. -/
def IsPairedTensorInvariant (m : ℕ)
    (t : TensorChain (fun i ↦ S (2 * i) ⊗[ℂ] S (2 * i + 1)) m) : Prop :=
  ∀ b : ∀ j : ℕ, K j, b (2 * m) = 1 →
    TensorChain.map (twoKernelAction k fun j ↦ b j) m t = t

/-- Fix `φ` and `g`. The value at `g` of the chain applied to `φ` is a linear function
`β : TensorChain S j →ₗ[ℂ] (WeylIndex (n j) κ → ℂ)` of the pure tensor `Φ (j - 1) ⊗ ⋯ ⊗ Φ 0` of the
data. -/
noncomputable def tensorChainEvaluation (j : ℕ) (φ : AlgForm (n 0) κ (e 0)) (g : Gf E (n j)) :
    TensorChain S j →ₗ[ℂ] WeylIndex (n j) κ → ℂ :=
  .proj g ∘ₗ Submodule.subtype _ ∘ₗ lift (fun i : ℕ ↦ (k i).lift) φ j

/-- The pure tensor identity of `exists_linearMap_chain_eq_apply_pure` for the evaluation map. -/
lemma tensorChainEvaluation_spec (j : ℕ) (φ : AlgForm (n 0) κ (e 0)) (g : Gf E (n j))
    (Φ : (j : ℕ) → S j) :
    (chain k Φ j φ).val g = tensorChainEvaluation k j φ g (TensorChain.pure Φ j) := by
  simp [tensorChainEvaluation, chain]

/-- Joint invariance: the tensor ∑_{x∈s} L_x ⊗ Φ_{x,m−1} ⊗ ⋯ ⊗ Φ_{x,0} is unchanged by the joint
action of every tuple a with a_j ∈ K_j and a_j = 1 for j ≥ m, as tested against all linear maps β
from S_{m−1} ⊗ ⋯ ⊗ S_0 to the Weyl module `WeylIndex (n m) κ → ℂ` of stage m. Here a acts on Φ_{x,j}
by ω(a_j, a_{j+1}), and the coefficients L_x are linear maps from that Weyl module to `M`. -/
def IsJointlyInvariant {X : Type*} (m : ℕ) (s : Finset X) (L : X → (WeylIndex (n m) κ → ℂ) →ₗ[ℂ] M)
    (Φ : X → ∀ j : ℕ, S j) : Prop :=
  ∀ a : ∀ j : ℕ, K j, (∀ j ≥ m, a j = 1) → ∀ β : TensorChain S m →ₗ[ℂ] WeylIndex (n m) κ → ℂ,
    ∑ x ∈ s, L x (β (TensorChain.pure (fun j : ℕ ↦ (k j).ω (a j, a (j + 1)) (Φ x j)) m)) =
      ∑ x ∈ s, L x (β (TensorChain.pure (Φ x) m))

omit [∀ j, IsLevel (K j)] in
/-- A weighted sum of tensors grouped in pairs is jointly invariant after regrouping into
single factors if every paired kernel action with trivial terminal component fixes the sum. -/
theorem IsJointlyInvariant.of_pairedTensor_sum_fixed {X : Type*}
    (m : ℕ) (Ψ : X →₀ ℂ) (Φ : X → ∀ j : ℕ, S j)
    (h_fix : IsPairedTensorInvariant k m
      (Ψ.sum fun x c ↦ c • TensorChain.pure
        (fun i ↦ Φ x (2 * i) ⊗ₜ Φ x (2 * i + 1)) m)) :
    IsJointlyInvariant k (2 * m) Ψ.support (fun x ↦ Ψ x • LinearMap.id) Φ := by
  let regroup : TensorChain (fun i ↦ S (2 * i) ⊗[ℂ] S (2 * i + 1)) m →ₗ[ℂ]
      TensorChain S (2 * m) :=
    TensorChain.lift (liftInPairs (M := fun j ↦ TensorChain S j) fun j ↦
      TensorProduct.mk ℂ (S j) (TensorChain S j)) (1 : ℂ) m
  have h_regroup (f : ∀ j : ℕ, S j) :
      regroup (pure (fun i : ℕ ↦ f (2 * i) ⊗ₜ f (2 * i + 1)) m) = pure f (2 * m) :=
    (lift_pure ..).trans (compUpTo_liftInPairs_tmul ..)
  intro b hb β
  have h_inv := congrArg (fun z ↦ β (regroup z)) (h_fix b (hb _ le_rfl))
  simpa [twoKernelAction, ← h_regroup, Finsupp.sum] using h_inv

/-- Representatives of the classes `c j` for `j < m`, followed by the points `g j` for `m ≤ j`. -/
def classPoints {m : ℕ} (c : ∀ j : Fin m, StdClasses (K j)) (g : ∀ j : ℕ, Gf E (n j)) (j : ℕ) :
    Gf E (n j) :=
  if h : j < m then (c ⟨j, h⟩).out else g j

omit [∀ j, IsLevel (K j)] in
/-- The class representatives occupy stages below `m`. At stage `j ≥ m` the point is `g j`. -/
lemma classPoints_of_le {m j : ℕ} (c : ∀ j : Fin m, StdClasses (K j)) (g : ∀ j : ℕ, Gf E (n j))
    (h_le : m ≤ j) : classPoints c g j = g j := dite_eq_right h_le.not_gt

/-- The product of the first `m` kernels, applied to the value of `φ` at `g 0`. Factor `j` is the
linear map `jetMap` between the Weyl modules of stages `j` and `j + 1` that belongs to the datum
`Φ j` moved by the action `ω` of the pair of points `(g j, g (j + 1))`. -/
def kernelProduct (Φ : (j : ℕ) → S j) (φ : AlgForm (n 0) κ (e 0)) (g : ∀ j : ℕ, Gf E (n j))
    (m : ℕ) : WeylIndex (n m) κ → ℂ :=
  compUpTo (fun j ↦ (k j).jetMap ((k j).ω (g j, g (j + 1)) (Φ j))) m (φ.val (g 0))

omit [Module ℚ M] [Module ℂ M] in
/-- A sum over tuples of `m + 1` double cosets, sorted by the last one. For a tuple `c` of classes
`c j` in `StdClasses (K j)`, the family `classPoints c g` lists their chosen representatives and
continues with the points `g j`. The sum of `F` over the tuples of length `m + 1` is the sum, over
the last class `r`, of the sums over the tuples of length `m`, where the point `g m` is replaced by
the representative `r.out`. -/
lemma sum_classPoints_succ (m : ℕ) (F : (∀ j : ℕ, Gf E (n j)) → M) (g : ∀ j : ℕ, Gf E (n j)) :
    ∑ c : ∀ j : Fin (m + 1), StdClasses (K j), F (classPoints c g) =
      ∑ r : StdClasses (K m), ∑ c : ∀ j : Fin m, StdClasses (K j),
        F (classPoints c (Function.update g m r.out)) := by
  rw [← Fintype.sum_prod_type']
  -- a tuple of `m + 1` classes is a last class with a tuple of `m` classes
  refine Fintype.sum_equiv (Fin.snocEquiv fun j : Fin (m + 1) ↦ StdClasses (K j)).symm _ _
    fun c ↦ congrArg F (funext fun j ↦ ?_)
  obtain h_lt | rfl | h_gt := lt_trichotomy j m
  · simp [classPoints, h_lt, h_lt.trans m.lt_succ_self, Fin.init]
  · simp [classPoints, Fin.last]
  · simp [classPoints, h_gt.not_gt, Nat.not_lt.2 h_gt, h_gt.ne']

/-- **A chain of lifts is a plain sum.** Let `k j` be theta kernels from stage `j` to stage `j + 1`,
and let `φ : AlgForm (n 0) κ (e 0)` be an algebraic form of stage `0` fixed by the level `K 0`. Let
`∑ x ∈ s, L x ⊗ Φ x` be jointly invariant: it is unchanged when elements `a j ∈ K j`, `j < m`, move
each datum `Φ x j` by `ω(a j, a (j + 1))`, with `a m = 1`. Let the levels `K j`, `j < m`, have
trivial stabilisers `classAut`. Then ∑_x L_x(value at `g m` of the chain with data `Φ x` applied to
`φ`) is the sum, over tuples `c` of double cosets `StdClasses (K j)`, `j < m`, of ∑_x
L_x(`kernelProduct`). -/
theorem IsJointlyInvariant.sum_chain_eq_sum_kernelProduct [WeilData E]
    {X : Type*} {m : ℕ} {s : Finset X}
    {L : X → (WeylIndex (n m) κ → ℂ) →ₗ[ℂ] M} {Φ : X → ∀ j : ℕ, S j}
    (h_inv : IsJointlyInvariant k m s L Φ)
    (h_free : ∀ j < m, ∀ g : Gf E (n j), classAut stdRatPoints (K j) g = ⊥)
    {φ : AlgForm (n 0) κ (e 0)} (hφ : φ ∈ levelSpace (algFormRep κ (e 0)) (K 0))
    (g : ∀ j : ℕ, Gf E (n j)) :
    ∑ x ∈ s, L x ((chain k (Φ x) m φ).val (g m)) =
      ∑ c : ∀ j : Fin m, StdClasses (K j), ∑ x ∈ s,
        L x (kernelProduct k (Φ x) φ (classPoints c g) m) := by
  -- The integral over all points is taken one variable at a time, by induction on the length of
  -- the chain. The last lift is an integral whose integrand is constant on classes, and each class
  -- has volume `1`; each value of the integrand is a shorter chain.
  induction m generalizing g with
  | zero => simp [kernelProduct, classPoints, chain, compUpTo]
  | succ j ih =>
    -- `T a β` applies `β` to the first `j` factors, then the kernel at `(a, g (j + 1))` with the
    -- last one.
    let T (a : Gf E (n j)) (β : TensorChain S j →ₗ[ℂ] WeylIndex (n j) κ → ℂ) :
        TensorChain S (j + 1) →ₗ[ℂ] WeylIndex (n (j + 1)) κ → ℂ :=
      lift ((k j).jetMap.compl₁₂ ((k j).ω (a, g (j + 1))) β)
    have hT (a : Gf E (n j)) (β : TensorChain S j →ₗ[ℂ] WeylIndex (n j) κ → ℂ)
        (f : ∀ i : ℕ, S i) :
        T a β (pure f (j + 1)) = (k j).jetMap ((k j).ω (a, g (j + 1)) (f j)) (β (pure f j)) :=
      lift.tmul _ (pure f j)
    -- `F` is the integrand of the last lift, summed over `x`.
    let integrand (x : X) (a : Gf E (n j)) : WeylIndex (n (j + 1)) κ → ℂ :=
      (k j).jetMap ((k j).ω (a, g (j + 1)) (Φ x j)) ((chain k (Φ x) j φ).val a)
    let F (a : Gf E (n j)) : M := ∑ x ∈ s, L x (integrand x a)
    have h_integral : classIntegral stdRatPoints (K j) F =
        ∑ x ∈ s, L x ((chain k (Φ x) (j + 1) φ).val (g (j + 1))) :=
      classIntegral_sum (f := integrand) s (fun x : X ↦ (L x).toAddMonoidHom) (fun _ ↦ 1)
        (fun x ↦ (k j).integrand_mem_smoothInvariants ..) (by simp [F])
    -- The integrand is right `K j`-invariant: joint invariance for `b` in the slot `j` alone.
    have h_const : K j ≤ rightStabilizer F := fun b hb a ↦ by
      -- `β` is the linear map that gives the value at `a` of the chain of length `j`.
      have hβ := tensorChainEvaluation_spec k j φ a
      set β := tensorChainEvaluation k j φ a
      let u : ∀ i, K i := Pi.mulSingle j ⟨b, hb⟩
      have h_tail (i : ℕ) (hi : j + 1 ≤ i) : u i = 1 :=
        Pi.mulSingle_eq_of_ne (M := fun l ↦ ↥(K l)) (Nat.ne_of_gt (Nat.lt_of_succ_le hi)) ⟨b, hb⟩
      have h_eq := h_inv u h_tail (T a β)
      simp only [hT, ← hβ, chain_equivariant k hφ] at h_eq
      simpa [F, integrand, omega_omega, u] using h_eq
    have h_classes : classIntegral stdRatPoints (K j) F = ∑ r : StdClasses (K j), F r.out := by
      rw [classIntegral_eq_classSum h_const, classSum, finsum_eq_sum_of_fintype]
      exact sum_congr rfl fun r _ ↦ by simp [h_free j]
    rw [← h_integral, h_classes,
      sum_classPoints_succ j fun p ↦ ∑ x ∈ s, L x (kernelProduct k (Φ x) φ p (j + 1))]
    refine sum_congr rfl fun r _ ↦ ?_
    -- The value at `r` is a chain of length `j`, with the kernel absorbed in the coefficients.
    let L' (x : X) : (WeylIndex (n j) κ → ℂ) →ₗ[ℂ] M :=
      L x ∘ₗ (k j).jetMap ((k j).ω (r.out, g (j + 1)) (Φ x j))
    have h_inv' : IsJointlyInvariant k j s L' Φ := fun a ha β ↦ by
      simpa [L', hT, ha, Prod.mk_one_one] using h_inv a (fun i hi ↦ ha i (by omega)) (T r.out β)
    simpa [F, integrand, L', kernelProduct, classPoints, compUpTo] using
      ih h_inv' (fun i hi ↦ h_free i (by omega)) (Function.update g j r.out)

omit [∀ j, IsLevel (K j)] in
/-- Let `P j g v` be a property of a point `g` of the group of stage `j` and a vector `v` of the
Weyl module of stage `j`. If `P` holds for the values of the form `φ`, and each of the first `m`
kernels `k j` with datum `Φ j` takes vectors with `P` at stage `j` to vectors with `P` at stage
`j + 1`, then `P` holds for the product `kernelProduct` of these kernels at any tuple of points. -/
lemma kernelProduct_induction (P : ∀ j : ℕ, Gf E (n j) → (WeylIndex (n j) κ → ℂ) → Prop)
    {Φ : ∀ j : ℕ, S j} {m : ℕ}
    (h_step : ∀ j < m, ∀ (g : Gf E (n j)) (g' : Gf E (n (j + 1))) (v : WeylIndex (n j) κ → ℂ),
      P j g v → P (j + 1) g' ((k j).jetMap ((k j).ω (g, g') (Φ j)) v))
    {φ : AlgForm (n 0) κ (e 0)} (h_base : ∀ g : Gf E (n 0), P 0 g (φ.val g))
    (g : ∀ j : ℕ, Gf E (n j)) :
    P m (g m) (kernelProduct k Φ φ g m) := by
  induction m with
  | zero => exact h_base (g 0)
  | succ j ih => exact h_step j j.lt_succ_self _ _ _ (ih fun i hi ↦ h_step i (by omega))

omit [∀ j, IsLevel (K j)] in
/-- Let `size j g v` be a size of a vector `v` of the Weyl module of stage `j` at a point `g`, and
let `r j ≥ 0` for every `j`. If the kernel `k j` with datum `Φ j` multiplies the size by at most
`r j` for `j < m`, and the values of the form `φ` have size at most `B`, then the product
`kernelProduct` of the first `m` kernels has size at most `(∏ j < m, r j) * B`. -/
lemma apply_kernelProduct_le_prod_mul (size : ∀ j : ℕ, Gf E (n j) → (WeylIndex (n j) κ → ℂ) → ℝ)
    {r : ℕ → ℝ} (hr : ∀ j : ℕ, 0 ≤ r j) {Φ : ∀ j : ℕ, S j} {m : ℕ}
    (h_step : ∀ j < m, ∀ (g : Gf E (n j)) (g' : Gf E (n (j + 1))) (v : WeylIndex (n j) κ → ℂ),
      size (j + 1) g' ((k j).jetMap ((k j).ω (g, g') (Φ j)) v) ≤ r j * size j g v)
    {φ : AlgForm (n 0) κ (e 0)} {B : ℝ} (h_base : ∀ g : Gf E (n 0), size 0 g (φ.val g) ≤ B)
    (g : ∀ j : ℕ, Gf E (n j)) :
    size m (g m) (kernelProduct k Φ φ g m) ≤ (∏ j ∈ range m, r j) * B := by
  refine kernelProduct_induction k (fun j g v ↦ size j g v ≤ (∏ i ∈ range j, r i) * B)
    (fun j hj g g' v hv ↦ ?_) (by simpa using h_base) g
  calc size (j + 1) g' ((k j).jetMap ((k j).ω (g, g') (Φ j)) v)
      ≤ r j * size j g v := h_step j hj g g' v
    _ ≤ r j * ((∏ i ∈ range j, r i) * B) := mul_le_mul_of_nonneg_left hv (hr j)
    _ = (∏ i ∈ range (j + 1), r i) * B := by rw [prod_range_succ_comm, mul_assoc]

/-- Let `φ : AlgForm (n 0) κ (e 0)` be an algebraic form of stage `0` fixed by the level `K 0`. Let
`∑ x ∈ s, L x ⊗ Φ x` be jointly invariant for the theta kernels `k j`: it is unchanged when
`a j ∈ K j`, `j < m`, move each datum `Φ x j` by `ω(a j, a (j + 1))`, with `a m = 1`. Let the levels
`K j`, `j < m`, have trivial stabilisers `classAut`. Let the property `P` hold for the values of
`φ`, and let each kernel preserve `P`. Let `p` be a point of the group of stage `m`, and let
`∑ x ∈ s, L x (v x)` lie in `A` whenever the vectors `v x` have `P` at `p` and are the images of the
pure tensors of the data `Φ x` under one linear map. Then the value at `p` of the combination of the
chains applied to `φ` is a sum of elements of `A`, one for each tuple of double cosets in
`StdClasses (K j)`, `j < m`. -/
lemma IsJointlyInvariant.sum_chain_mem_nsmul [WeilData E] {X : Type*} {m : ℕ} {s : Finset X}
    {L : X → (WeylIndex (n m) κ → ℂ) →ₗ[ℂ] M} {Φ : X → ∀ j : ℕ, S j}
    (h_inv : IsJointlyInvariant k m s L Φ)
    (h_free : ∀ j < m, ∀ g : Gf E (n j), classAut stdRatPoints (K j) g = ⊥)
    {φ : AlgForm (n 0) κ (e 0)} (hφ : φ ∈ levelSpace (algFormRep κ (e 0)) (K 0))
    (P : ∀ j : ℕ, Gf E (n j) → (WeylIndex (n j) κ → ℂ) → Prop)
    (h_step : ∀ x ∈ s, ∀ j < m, ∀ (g : Gf E (n j)) (g' : Gf E (n (j + 1)))
      (v : WeylIndex (n j) κ → ℂ),
      P j g v → P (j + 1) g' ((k j).jetMap ((k j).ω (g, g') (Φ x j)) v))
    (h_base : ∀ g : Gf E (n 0), P 0 g (φ.val g)) {p : Gf E (n m)} {A : Set M}
    (hA : ∀ β : TensorChain S m →ₗ[ℂ] WeylIndex (n m) κ → ℂ,
      let v (x : X) : WeylIndex (n m) κ → ℂ := β (pure (Φ x) m)
      (∀ x ∈ s, P m p (v x)) → ∑ x ∈ s, L x (v x) ∈ A) :
    ∑ x ∈ s, L x ((chain k (Φ x) m φ).val p) ∈
      (∏ j ∈ range m, Nat.card (StdClasses (K j))) • A := by
  obtain ⟨g, rfl⟩ : ∃ g : ∀ j : ℕ, Gf E (n j), g m = p := ⟨Pi.mulSingle m p, by simp⟩
  have h_term (c : ∀ j : Fin m, StdClasses (K j)) :
      ∑ x ∈ s, L x (kernelProduct k (Φ x) φ (classPoints c g) m) ∈ A := by
    let q : ∀ j : ℕ, Gf E (n j) := classPoints c g
    -- The product of the kernels is linear in the tensor of the data.
    let β : TensorChain S m →ₗ[ℂ] WeylIndex (n m) κ → ℂ :=
      lift (fun j : ℕ ↦ (k j).jetMap ∘ₗ (k j).ω (q j, q (j + 1))) (φ.val (q 0)) m
    have hβ (x : X) : β (pure (Φ x) m) = kernelProduct k (Φ x) φ q m := by simp [β, kernelProduct]
    simpa only [hβ] using hA β fun x hx ↦ by
      simpa [hβ, q, classPoints_of_le] using kernelProduct_induction k P (h_step x hx) h_base q
  rw [h_inv.sum_chain_eq_sum_kernelProduct k h_free hφ g]
  simpa [prod_range] using Set.finsetSum_mem_finsetSum univ _ _ fun c _ ↦ h_term c

end ThetaLift

end
