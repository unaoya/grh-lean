module

public import New.AutomorphicForm.SourceForms.Integrality
public import AutomorphicTheory.ThetaLift.Weil.Unramified.HeckeTransfer
public import New.NumberTheory.Twists.TwistConductorPlaces
public import New.NumberTheory.Levels.LevelM.PadicGeneratorNorm
public import New.ThetaLift.UpperRow.ChainValuation
import AutomorphicTheory.ThetaLift.Chains.EndomorphismTransport
import AutomorphicTheory.ThetaLift.Chains.ChainGauge
public import New.AutomorphicForm.SourceForms.MarkedHeckeOperators
public import New.UpperBound.Divisibility.GainComparison
public import AutomorphicTheory.ThetaLift.Kernels.SchurJetGauge
public import AutomorphicTheory.ThetaLift.Kernels.SplitHecke
public import New.ThetaLift.UpperRow.RankTwistSpaceCharacter
public import New.ThetaLift.UpperRow.HeckeTransfer
public import New.UpperBound.Divisibility.NeighborLiftValuation

/-!
# Valuations of lifts at non-split primes

This file concerns a non-split prime `p`, for a p-adic place of ℂ. Fix a marked set `Λ` of primes
of `D.E` above `p` (`New.Data.IsMarked`), and write 𝔯 = `D.ceilLogLifts p`. For a weak chain datum
`Ψ` for a twist `ϑ` of level prime to `p`, this file moves Hecke operators at `Λ` from the source
onto the data of the lifts, where each term is a lift evaluated at a neighbor. It then bounds the
gauge of the restricted chain on the image of powers of the scaled Hecke operators.

## Main definitions and results

* `New.Data.IsMarked.ω_ofSplitPlaces_mem_raises`: the bound for one lift evaluated at a neighbor.
* `New.Data.IsWeakChainDatum.liftTransferCoeff_spec`: at a prime of `Λ` of norm
  `q = z ^ 2`, with t = `D.t`, the operator `z ^ ((t + 1) i) * q ^ i.choose 2 • T_i` passes through
  one lift as an integral combination of the Hecke operators `T_{i'}` with i' ≤ i.
* `New.Data.IsWeakChainDatum.scaledLiftTransferCoeff_spec`: so for i ≤ 𝔯 the same holds
  with the factor `p ^ (f 𝔯 t)`, where f = `D.f`.
* `New.Data.IsWeakChainDatum.chainTransferCoeff_spec`: the iteration of this over
  the lifts of the chain.
* `New.Data.IsWeakChainDatum.datumTransferProduct_spec`: the operators
  `New.Data.IsMarked.scaledHeckeOperator` are moved onto the data of the lifts, with a bound on the
  changed data that involves `New.neighborLiftGaugeExponent`.
* `New.Data.IsWeakChainDatum.gaugeLe_chain_scaledHeckeOperator_pow`: the bound on the gauge of
  the terminal chain on the image of the `m`-th power of the product of the operators
  `New.Data.IsMarked.scaledHeckeOperator`.

Notions from other files:
* `New.Data.N`: The level: a chosen prime N ≡ 1 mod q₂² with log N ∈ [λ, λ + √(log b)], where
  λ = `New.Data.logLevelTarget`.
* `New.Data.liftKernel`: The theta kernel of the lift from forms on X_j (`New.Data.FormX`) to forms
  on X_{j+1}. The finite unitary groups of X_j and X_{j+1} act on its data by ω.
* `ThetaLift.chain`, `ThetaLift.doubleLiftChain`, `MatrixAlgebra.TensorChain.lift`: The chain of theta lifts with data
  Φ_0, Φ_1, …, the same chain taken in pairs with data in S_{2i} ⊗ S_{2i+1}, and the chain with a
  tensor of data.
* `New.Data.IsMarked`: Λ is disjoint from its conjugate, each prime of Λ is induced by an a-place,
  and p is an exceptional non-split prime below the bound x₁.

## Relation to the literature

See `New.UpperBound.Divisibility.LevelPrime.ValuationAtLevel` for related work.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open PoincareMap

namespace New.Data

variable {P : Parameters} {D : Data P} {ϑ : D.TameChar} {Ψ : D.Translations →₀ ℂ} {bound : ℝ}
  {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] {Λ : Finset (FinPlace D.E)}

open Fact Finset Real Polynomial SiegelWeil Gf Parameters Kernel

/-! ## The valuation on the image of the scaled Hecke operators -/

open scoped Classical in
/-- Let `ϑ` be a twist and `Ψ` a weak chain datum for `ϑ`: the coefficients, on tuples `x = (x_j)`
of finite adelic matrices, of a jointly invariant sum of the tensors `⊗_j D.translateDatum x j`. Let
`p` be a prime coprime to the norm of `ϑ.Q`, and let `Λ` be a marked set of primes of `E = D.E`
above `p`. Let `L` be a list of distinct primes of `Λ`, and let `𝔯 = D.ceilLogLifts p`, the least
exponent with `m ≤ p ^ 𝔯` for `m = D.m` the number of lifts. The finite adelic unitary groups of the
definite spaces `X_j` and `X_{j+1}` act by the twisted Weil action `ω` on the data of the theta lift
`D.liftKernel ϑ j` from forms on `X_j` to forms on `X_{j+1}`; below this kernel is `k`, and `C e` is
the composite of the first `e` lifts with data `D.translateDatum x`. The product
`t` of weighted split Hecke operators at the primes in `L` satisfies three identities and bounds on `x` in the support of `Ψ`,
with `newDatum = t (D.translateDatum x j)`.
* At `D.translateDatum x j`, `t` commutes with `ω (a, b)` for `b` in the maximal compact group
  `stdLevel`.
* For a source form `y`, the lift by `newDatum` of `C j y` is `C (j + 1)` of the image of `y` under
  the product over `l ∈ L` of `IsMarked.scaledHeckeOperator`, which is `p ^ heckeScalingExponent l`
  times the Hecke operator of index `𝔯` at `l`.
* If `j < m` and `g` is trivial at the primes of `L` and in the double coset of some
  `diag(ϖ 1_i, 1)`, `i ≤ 𝔯`, at the other primes of `Λ`, then the kernel of `ω (1, g) newDatum`
  multiplies `p`-adic gauges by at most `p ^ β` (`Kernel.raises`), where `β` is the sum of `∑ l ∈ L,
  (D.transferExponent p - heckeScalingExponent l)`, `∑ l ∈ Λ, heckeScalingExponent l` and
  the neighbor lift exponent at stage `j`. -/
lemma IsWeakChainDatum.datumTransferProduct_spec (H : IsWeakChainDatum ϑ Ψ bound)
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] (hQ : p.Coprime ϑ.normQ)
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) (j : ℕ) {L : List Λ} (hL : L.Nodup) :
    let t := (D.liftKernel ϑ j).weightedHeckeSplitListProduct (fun l : Λ ↦ l.val)
      (fun l ↦ hΛ.isSplit l.2) (Iic (D.ceilLogLifts p))
      (fun l i ↦ hΛ.heckeTransferCoeff l.2 ϑ j i *
        ((p : ℂ) ^ heckeScalingExponent l.val / (p : ℂ) ^ D.transferExponent p)) L
    ∀ x ∈ Ψ.support,
      let newDatum : (D.homX j).finitePart := t (D.translateDatum x j)
      let k : Kernel (D.X j) (D.X (j + 1)) D.columnCount (D.lastEntry j) (D.lastEntry (j + 1))
          (D.levelX j) (D.homX j).finitePart := D.liftKernel ϑ j
      let C (e : ℕ) : D.FormX 0 →ₗ[ℂ] D.FormX e := chain (D.liftKernel ϑ) (D.translateDatum x) e
      -- (a) at the datum, `t` commutes with the source group and the maximal compact target group
      (∀ a : Gf D.E (D.X j), ∀ b ∈ stdLevel D.E (D.X (j + 1)),
        k.ω (a, b) newDatum = t (k.ω (a, b) (D.translateDatum x j))) ∧
      -- (b) the lift by the new datum is the chain after the Hecke operators at `L`
      (∀ y : D.SourceForm,
        k.lift newDatum (C j y.val) = C (j + 1) ((L.map hΛ.scaledHeckeOperator).prod y)) ∧
      -- (c) bound on the gauge for the new datum, translated by `g` at the primes off `L`
      ∀ g : (l : Λ) → GL (D.X (j + 1)) (LocField l.val), j < D.m →
        (∀ l : Λ,
          if l ∈ L then
            g l = 1
          else
            ∃ i ≤ D.ceilLogLifts p, g l ∈ basicDoubleCoset (D.X (j + 1)) l.val i) →
        k.ω (1, ofSplitPlaces hΛ.star_notMem g) newDatum ∈
          k.raises 1 1
            (p ^ ((L.map fun l : Λ ↦ (D.transferExponent p - heckeScalingExponent l.val : ℝ)).sum +
                ∑ l ∈ Λ, heckeScalingExponent l + neighborLiftGaugeExponent (E := D.E) P.d p (placesInducing Λ) D.columnCount (P.partner D.towerExp p) (D.n (j + 1)) (D.ceilLogLifts p))) := by
  -- Induction on `L`. The operator for `l :: L` is that for `L` followed by the combination of the
  -- `T_{l,i}` from `heckeTransferCoeff_spec`, acting on the datum through the group of the target.
  dsimp only
  induction L with
  | nil =>
    simp only [weightedHeckeSplitListProduct_nil]
    refine fun x hx ↦ ⟨by simp, fun y ↦ by simp [chain, compUpTo], fun g _ hg ↦ ?_⟩
    obtain ⟨hp_M, hp_N, -⟩ := hΛ.not_dvd_M_mul_N
    have h_standard : (D.translateDatum x j).val ∈ standardData (D.homX j) 1 :=
      H.translateDatum_mem_standardData hQ hp_N hx j (.inr hp_M)
    simpa using hΛ.ω_ofSplitPlaces_mem_raises ϑ h_standard (by simpa using hg)
  | cons l L ih =>
    obtain ⟨hl, hL⟩ : l ∉ L ∧ L.Nodup := List.nodup_cons.1 hL
    let t := (D.liftKernel ϑ j).weightedHeckeSplitListProduct (fun l : Λ ↦ l.val)
      (fun l ↦ hΛ.isSplit l.2) (Iic (D.ceilLogLifts p))
      (fun l i ↦ hΛ.heckeTransferCoeff l.2 ϑ j i *
        ((p : ℂ) ^ heckeScalingExponent l.val / (p : ℂ) ^ D.transferExponent p)) L
    have htail := ih hL
    have ht : (D.liftKernel ϑ j).weightedHeckeSplitListProduct (fun l : Λ ↦ l.val)
        (fun l ↦ hΛ.isSplit l.2) (Iic (D.ceilLogLifts p))
        (fun l i ↦ hΛ.heckeTransferCoeff l.2 ϑ j i *
          ((p : ℂ) ^ heckeScalingExponent l.val / (p : ℂ) ^ D.transferExponent p)) L = t := rfl
    rw [ht] at htail
    have t_comm x hx := (htail x hx).1
    have t_lift x hx := (htail x hx).2.1
    have t_raises x hx := (htail x hx).2.2
    have hl_split : star l.val ≠ l.val := hΛ.isSplit l.2
    let c := hΛ.heckeTransferCoeff l.2 ϑ j
    obtain ⟨hc, h_hecke⟩ := H.heckeTransferCoeff_spec hQ hΛ l.val l.2 j
    let k := D.liftKernel ϑ j
    let ρ : Representation ℂ (Gf D.E (D.X (j + 1))) (D.homX j).finitePart :=
      (D.liftKernel ϑ j).ω.comp (.inr (Gf D.E (D.X j)) (Gf D.E (D.X (j + 1))))
    let s : ℂ := (p : ℂ) ^ heckeScalingExponent l.val / (p : ℂ) ^ D.transferExponent p
    intro x hx
    have h_at : k.weightedHeckeSplit hl_split (Iic (D.ceilLogLifts p)) (fun i ↦ c i * s) =
        ∑ i ≤ D.ceilLogLifts p, (c i * s) • heckeSplit ρ hl_split i := rfl
    rw [weightedHeckeSplitListProduct_cons, ht, h_at]
    let newDatum : (D.homX j).finitePart := t (D.translateDatum x j)
    have h_sph : newDatum ∈ levelSpace ρ (maxCompactAt (D.X (j + 1)) l.val) := by
      simp +contextual [ρ, newDatum, t_comm x hx,
        H.liftKernel_omega_translateDatum_of_mem_maxCompactAt hQ hΛ l.2 hx j]
    refine ⟨fun a b hb ↦ ?_, fun y ↦ ?_, fun g hj hg ↦ ?_⟩
    · -- `T_{l,i}` commutes with the source group, and with `b` as `newDatum` is spherical at `l`.
      have h_comm (i : ℕ) : k.ω (a, b) (heckeSplit ρ hl_split i newDatum) =
          heckeSplit ρ hl_split i (k.ω (a, b) newDatum) :=
        k.omega_heckeSplit_eq hl_split i h_sph a hb
      simp [← t_comm x hx, hb, h_comm, k, newDatum]
    · -- `T_{l,i}` passes from the datum to the lift, and `heckeTransferCoeff_spec` moves it to the
      -- source.
      have h_lift (i : ℕ) (φ : D.FormX j) : k.lift (heckeSplit ρ hl_split i newDatum) φ =
          heckeSplit (algFormRep D.columnCount (D.lastEntry (j + 1))) hl_split i
              (k.lift newDatum φ) :=
        k.lift_heckeSplit_eq hl_split i newDatum φ
      let z : D.SourceForm := s • (L.map hΛ.scaledHeckeOperator).prod y
      have hz : z.val ∈ sphericalAt (algFormRep D.columnCount (D.lastEntry 0)) l.val :=
        levelSpace_anti (hΛ.maxCompactAt_le_levelX l.2) z.2
      simpa [← t_lift x hx, h_lift, k, newDatum, z, smul_smul, s, NeZero.ne,
        mul_div_cancel₀, IsMarked.scaledHeckeOperator] using h_hecke x hx z.val hz
    · -- `T_{l,i}` is a sum over cosets `u`, and each joins `g` as its component at `l`.
      let β : ℝ := (L.map fun l : Λ ↦ (D.transferExponent p - heckeScalingExponent l.val : ℝ)).sum +
        ∑ l ∈ Λ, heckeScalingExponent l + neighborLiftGaugeExponent (E := D.E) P.d p (placesInducing Λ) D.columnCount (P.partner D.towerExp p) (D.n (j + 1)) (D.ceilLogLifts p)
      have h_coset (i : ℕ) (hi : i ≤ D.ceilLogLifts p) :
          k.ω (1, ofSplitPlaces hΛ.star_notMem g) (heckeSplit ρ hl_split i newDatum) ∈
              k.raises 1 1 (p ^ β) := by
        refine k.omega_heckeSplit_mem_raises hl_split i _ fun u hu ↦ ?_
        have h_single : ofSplitPlaces hΛ.star_notMem (Pi.mulSingle l u) =
            ofSplitPlace hl_split u := MonoidHom.noncommPiCoprod_mulSingle ..
        have h_mem := t_raises x hx (g * Pi.mulSingle l u) hj
        rw [← h_single, ← map_mul]
        refine h_mem fun l' ↦ ?_
        obtain rfl | h_ne := eq_or_ne l' l
        · have h_one : g l' = 1 := by simpa using hg l'
          simpa [hl, h_one] using ⟨i, hi, hu⟩
        · simpa [h_ne] using hg l'
      have h_scalar (i : ℕ) :
          ‖ιₚ (c i * s)‖ * p ^ β ≤ p ^ (D.transferExponent p - heckeScalingExponent l.val + β) := by
        have hs : ‖ιₚ s‖ = p ^ (D.transferExponent p - heckeScalingExponent l.val : ℝ) := by
          simp [s, rpow_sub, NeZero.pos, norm_p_eq_inv, div_eq_mul_inv, mul_comm]
        have hc_norm : ‖ιₚ (c i)‖ ≤ 1 := hc hj i
        grw [map_mul, norm_mul, hc_norm, one_mul, hs, ← rpow_add (mod_cast hp.1.pos)]
      simp only [List.map_cons, List.sum_cons, Module.End.mul_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, map_sum, map_smul]
      refine sum_mem fun i hi ↦ smul_mem_raises _ (h_coset i (mem_Iic.1 hi)) ?_
      exact (h_scalar i).trans_eq (by simp [β, add_assoc])

/-- Let `ϑ` be a twist and `Ψ` a weak chain datum for `ϑ`: the coefficients, on tuples `x = (x_j)`
of finite adelic matrices, of a jointly invariant sum of the tensors `⊗_j D.translateDatum x j`. Let
`p` be a prime coprime to the norm of `ϑ.Q`, and let `Λ` be a marked set of primes of `E = D.E`
above `p`. Let `Y` be the product over `l ∈ Λ` of `IsMarked.scaledHeckeOperator`, which is
`p ^ heckeScalingExponent l` times the Hecke operator of index `𝔯 = D.ceilLogLifts p` at `l`, and
let `v` be an integral source form. Apply to `Y ^ m v` the combination `Ψ` of the chains of
`m = D.m` theta lifts with data `D.translateDatum x`. The resulting form on `X_m` has gauge at the base point `1` everywhere at most `p ^ c` (`GaugeLe`), where `c` is the sum over
`j < m` of `#Λ * D.transferExponent p` plus the neighbor lift exponent at stage `j`. -/
theorem IsWeakChainDatum.gaugeLe_chain_scaledHeckeOperator_pow (H : IsWeakChainDatum ϑ Ψ bound)
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] (hQ : p.Coprime ϑ.normQ)
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) {v : D.SourceForm}
    (hv : v ∈ D.IntegralSourceForm) :
    GaugeLe 1 (p ^ ∑ j ∈ range D.m, (#Λ * D.transferExponent p + neighborLiftGaugeExponent (E := D.E) P.d p (placesInducing Λ) D.columnCount (P.partner D.towerExp p) (D.n (j + 1)) (D.ceilLogLifts p)))
      (chainCombination ϑ Ψ D.translateDatum D.m ((hΛ.scaledHeckeOperatorProduct ^ D.m) v).val) := by
  classical
  -- Move one of the `m` copies of `Y` into the datum of each lift, then bound the chain by the
  -- bounds for the new data.
  let Y : Module.End embValRing D.SourceForm := hΛ.scaledHeckeOperatorProduct
  let t (j : ℕ) := (D.liftKernel ϑ j).weightedHeckeSplitListProduct (fun l : Λ ↦ l.val)
    (fun l ↦ hΛ.isSplit l.2) (Iic (D.ceilLogLifts p))
    (fun l i ↦ hΛ.heckeTransferCoeff l.2 ϑ j i *
      ((p : ℂ) ^ heckeScalingExponent l.val / (p : ℂ) ^ D.transferExponent p)) Λ.attach.toList
  have h_move (j : ℕ) : ∀ x ∈ Ψ.support,
      (∀ a : Gf D.E (D.X j), ∀ b ∈ stdLevel D.E (D.X (j + 1)),
        (D.liftKernel ϑ j).ω (a, b) (t j (D.translateDatum x j)) =
          t j ((D.liftKernel ϑ j).ω (a, b) (D.translateDatum x j))) ∧
      (∀ y : D.SourceForm,
        (D.liftKernel ϑ j).lift (t j (D.translateDatum x j))
            (chain (D.liftKernel ϑ) (D.translateDatum x) j y.val) =
          chain (D.liftKernel ϑ) (D.translateDatum x) (j + 1) (Y y)) ∧
      (j < D.m → t j (D.translateDatum x j) ∈
        (D.liftKernel ϑ j).raises 1 1 (p ^ (#Λ * D.transferExponent p + neighborLiftGaugeExponent (E := D.E) P.d p (placesInducing Λ) D.columnCount (P.partner D.towerExp p) (D.n (j + 1)) (D.ceilLogLifts p)))) := by
    have ht := H.datumTransferProduct_spec hQ hΛ j Λ.attach.nodup_toList
    intro x hx
    obtain ⟨ht_comm, ht_lift, ht_raises⟩ := ht x hx
    refine ⟨ht_comm, ht_lift, fun hj ↦ ?_⟩
    simpa [← Nat.cast_sum, sum_attach, -List.map_subtype, Prod.mk_one_one] using ht_raises 1 hj
  have t_comm j x hx := (h_move j x hx).1
  have t_lift j x hx := (h_move j x hx).2.1
  have t_raises j x hx := (h_move j x hx).2.2

  have h_chain (x : D.Translations) (hx : x ∈ Ψ.support) (j : ℕ) :
      chain (D.liftKernel ϑ) (fun j ↦ t j (D.translateDatum x j)) j v =
        chain (D.liftKernel ϑ) (D.translateDatum x) j ((Y ^ j) v) := by
    exact ThetaLift.chain_eq_chain_endPow_of_step (D.liftKernel ϑ) Y D.SourceForm.subtype
      (fun i y ↦ t_lift i x hx y) j v
  have h_comb : chainCombination ϑ Ψ D.translateDatum D.m ((Y ^ D.m) v).val =
      chainCombination ϑ Ψ (fun x j ↦ t j (D.translateDatum x j)) D.m v.val := by
    simp +contextual [Finsupp.sum, h_chain]
  have hv_gauge : GaugeLe 1 1 v.val := hv.2
  rw [h_comb]
  refine ThetaLift.gaugeLe_weightedChainSum (D.liftKernel ϑ) ?_
    (ThetaLift.IsJointlyInvariant.map_commuting (D.liftKernel ϑ) H.isJointlyInvariant t
      (fun j x hx a b ↦ t_comm j x hx a b (D.isLevel_levelX.le b.prop)))
    (fun x _ ↦ by simpa using H.integral x p hQ ιₚ) 1
    (fun x hx j hj ↦ t_raises j x hx hj) v.prop hv_gauge
  intro j hj
  apply D.classAut_eq_bot_of_le_chosenLevel inf_le_left
  rw [card_X]
  have hjm := D.n_mono hj.le
  omega

end New.Data
