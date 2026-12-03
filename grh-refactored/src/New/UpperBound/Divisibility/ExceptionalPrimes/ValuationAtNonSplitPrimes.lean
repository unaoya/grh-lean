module

public import New.AutomorphicForm.SourceForms.Integrality
public import AutomorphicTheory.ThetaLift.Weil.Unramified.HeckeTransfer
public import New.NumberTheory.Twists.TwistConductorPlaces
public import New.NumberTheory.Levels.LevelM.PadicGeneratorNorm
public import New.ThetaLift.UpperRow.ChainValuation
public import New.AutomorphicForm.SourceForms.MarkedHeckeOperators
public import New.UpperBound.Divisibility.GainComparison
public import AutomorphicTheory.ThetaLift.Kernels.SchurJetGauge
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
  changed data that involves `New.Data.neighborLiftGaugeExponent`.
* `New.Data.IsWeakChainDatum.gaugeLe_scaledHeckeOperator_pow`: the bound on the gauge of
  `New.Data.restrictedChain` on the image of the `m`-th power of the product of the operators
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

/-- The action `b ↦ ω (1, b)` of the finite unitary group of `X_{j+1}` on the data of the lift from
`X_j` to `X_{j+1}`. -/
noncomputable abbrev liftTargetRep (ϑ : D.TameChar) (j : ℕ) :
    Representation ℂ (Gf D.E (D.X (j + 1))) (D.homX j).finitePart :=
  (D.liftKernel ϑ j).ω.comp (.inr (Gf D.E (D.X j)) (Gf D.E (D.X (j + 1))))

/-- Let `ω` be the twisted Weil action of the theta lift `D.liftKernel ϑ j`, `a` an element of
the finite adelic unitary group of `X_j`, and `ψ` a datum fixed, under `b ↦ ω (1, b)`, by
`maxCompactAt _ l`, the elements of the maximal compact group
`stdLevel` that are `1` away from the split prime `l` and its conjugate. For `b` in `stdLevel`, the
operator `ω (a, b)` commutes at `ψ` with the Hecke operator of index `i` at `l`. -/
lemma liftKernel_omega_heckeSplit (ϑ : D.TameChar) (j : ℕ) {l : FinPlace D.E}
    (hl_split : star l ≠ l) (i : ℕ) {ψ : (D.homX j).finitePart}
    (hψ_sph : ψ ∈ levelSpace (liftTargetRep ϑ j) (maxCompactAt (D.X (j + 1)) l))
    (a : Gf D.E (D.X j)) {b : Gf D.E (D.X (j + 1))} (hb : b ∈ stdLevel D.E (D.X (j + 1))) :
    (D.liftKernel ϑ j).ω (a, b) (heckeSplit (liftTargetRep ϑ j) hl_split i ψ) =
      heckeSplit (liftTargetRep ϑ j) hl_split i ((D.liftKernel ϑ j).ω (a, b) ψ) := by
  let k := D.liftKernel ϑ j
  let ρ : Representation ℂ (Gf D.E (D.X (j + 1))) (D.homX j).finitePart := liftTargetRep ϑ j
  calc k.ω (a, b) (heckeSplit ρ hl_split i ψ) = k.ω (a, 1) (ρ b (heckeSplit ρ hl_split i ψ)) := by
        simp [k, ρ, Kernel.omega_omega]
    _ = k.ω (a, 1) (heckeSplit ρ hl_split i (ρ b ψ)) := by
        rw [heckeSplit_comm_of_atPlace_mem hl_split i hψ_sph (mem_stdLevel_iff.1 hb l)]
    _ = heckeSplit ρ hl_split i (k.ω (a, 1) (ρ b ψ)) :=
        map_heckeSplit hl_split i _ (by simp [k, ρ, Kernel.omega_omega])
    _ = heckeSplit ρ hl_split i (k.ω (a, b) ψ) := by simp [k, ρ, Kernel.omega_omega]

/-- The lift takes the Hecke operators of the target group on the data to the Hecke operators on
the lifted forms. -/
lemma liftKernel_lift_heckeSplit (ϑ : D.TameChar) (j : ℕ) {l : FinPlace D.E} (hl_split : star l ≠ l)
    (i : ℕ) (ψ : (D.homX j).finitePart) (φ : D.FormX j) :
    (D.liftKernel ϑ j).lift (heckeSplit (liftTargetRep ϑ j) hl_split i ψ) φ =
      heckeSplit (algFormRep D.columnCount (D.lastEntry (j + 1))) hl_split i
        ((D.liftKernel ϑ j).lift ψ φ) :=
  map_heckeSplit hl_split i ((D.liftKernel ϑ j).lift.flip φ) (by simp [← lift_equivariant _ 1])

open scoped Classical in
/-- The translated Hecke datum `ω (1, g) (heckeSplit ρ hl i ψ)` lies in `K.raises 1 1 c`
if each translated datum `ω (1, g * Pi.mulSingle l u) ψ` lies there for `u` in the double coset
of `diag(ϖ 1_i, 1)` at `l`. Here `K = D.liftKernel ϑ j` and `ρ = liftTargetRep ϑ j`.
The tuple `g` is embedded in the group of `X_{j+1}` by `ofSplitPlaces` for the marked set `Λ`.
Membership in `K.raises 1 1 c` bounds the increase in the `p`-adic gauges by `c`. -/
lemma IsMarked.ω_heckeSplit_mem_raises (hΛ : D.IsMarked Λ) (ϑ : D.TameChar) (j : ℕ) (l : Λ)
    (i : ℕ) {ψ : (D.homX j).finitePart}
    {g : (l' : Λ) → GL (D.X (j + 1)) (LocField l'.val)} {c : ℝ}
    (h_raises : ∀ u ∈ basicDoubleCoset (D.X (j + 1)) l.val i,
      (D.liftKernel ϑ j).ω (1, ofSplitPlaces hΛ.star_notMem (g * Pi.mulSingle l u)) ψ ∈
        (D.liftKernel ϑ j).raises 1 1 c) :
    (D.liftKernel ϑ j).ω (1, ofSplitPlaces hΛ.star_notMem g)
        (heckeSplit (liftTargetRep ϑ j) (hΛ.isSplit l.2) i ψ) ∈
      (D.liftKernel ϑ j).raises 1 1 c := by
  let k := D.liftKernel ϑ j
  let ρ : Representation ℂ (Gf D.E (D.X (j + 1))) (D.homX j).finitePart := liftTargetRep ϑ j
  change k.ω (1, ofSplitPlaces hΛ.star_notMem g) (heckeSplit ρ (hΛ.isSplit l.2) i ψ) ∈ k.raises 1 1 c
  rw [heckeSplit, heckeGL, heckeFun_eq_sum_toFinset (by simp), map_sum]
  refine sum_mem fun u hu ↦ ?_
  have hu_mem : u.out ∈ basicDoubleCoset (D.X (j + 1)) l.val i := by simpa using hu
  have h_single : ofSplitPlaces hΛ.star_notMem (Pi.mulSingle l u.out) =
      ofSplitPlace (hΛ.isSplit l.2) u.out :=
    MonoidHom.noncommPiCoprod_mulSingle ..
  have h_join : k.ω (1, ofSplitPlaces hΛ.star_notMem g) (ρ (ofSplitPlace (hΛ.isSplit l.2) u.out) ψ) =
      k.ω (1, ofSplitPlaces hΛ.star_notMem (g * Pi.mulSingle l u.out)) ψ := by
    simp [k, ρ, Kernel.omega_omega, h_single]
  simpa [hu_mem, h_join] using h_raises u.out hu_mem

/-- The factor `p ^ heckeScalingExponent l / p ^ D.transferExponent p` in the transferred
Hecke operator is the original scaling divided by the power that clears the transfer. -/
noncomputable def heckeTransferScale (p : ℕ) (l : FinPlace D.E) : ℂ :=
  p ^ heckeScalingExponent l / p ^ D.transferExponent p

open scoped Classical in
/-- Scaled transfer operator at one marked prime. -/
noncomputable def IsMarked.datumTransferAt {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) (ϑ : D.TameChar) (j : ℕ) (l : Λ) :
    Module.End ℂ (D.homX j).finitePart :=
  let s : ℂ := D.heckeTransferScale p l.val
  ∑ i ≤ D.ceilLogLifts p, (hΛ.heckeTransferCoeff l.2 ϑ j i * s) •
    heckeSplit (liftTargetRep ϑ j) (hΛ.isSplit l.2) i

/-- Product of datum transfer operators in the prescribed order.
The former name `datumTransfer` referred to its use in transferring theta data by Hecke operators. -/
noncomputable def IsMarked.datumTransferProduct {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) (ϑ : D.TameChar) (j : ℕ) (L : List Λ) :
    Module.End ℂ (D.homX j).finitePart :=
  (L.map (hΛ.datumTransferAt ϑ j)).prod

/-- The product of datum transfers over an empty list is the identity. -/
@[simp]
lemma IsMarked.datumTransferProduct_nil {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) (ϑ : D.TameChar) (j : ℕ) :
    hΛ.datumTransferProduct ϑ j [] = 1 := rfl

/-- For a list starting at `l`, the transfer at `l` acts after the transfer of the tail. -/
lemma IsMarked.datumTransferProduct_cons {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) (ϑ : D.TameChar) (j : ℕ) (l : Λ) (L : List Λ) :
    hΛ.datumTransferProduct ϑ j (l :: L) = hΛ.datumTransferAt ϑ j l * hΛ.datumTransferProduct ϑ j L := rfl

open scoped Classical in
/-- Let `ϑ` be a twist and `Ψ` a weak chain datum for `ϑ`: the coefficients, on tuples `x = (x_j)`
of finite adelic matrices, of a jointly invariant sum of the tensors `⊗_j D.translateDatum x j`. Let
`p` be a prime coprime to the norm of `ϑ.Q`, and let `Λ` be a marked set of primes of `E = D.E`
above `p`. Let `L` be a list of distinct primes of `Λ`, and let `𝔯 = D.ceilLogLifts p`, the least
exponent with `m ≤ p ^ 𝔯` for `m = D.m` the number of lifts. The finite adelic unitary groups of the
definite spaces `X_j` and `X_{j+1}` act by the twisted Weil action `ω` on the data of the theta lift
`D.liftKernel ϑ j` from forms on `X_j` to forms on `X_{j+1}`; below this kernel is `k`, and `C e` is
the composite of the first `e` lifts with data `D.translateDatum x`. The product
`t = hΛ.datumTransferProduct ϑ j L` satisfies three identities and bounds on `x` in the support of `Ψ`,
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
  `neighborLiftGaugeExponent Λ j`. -/
lemma IsWeakChainDatum.datumTransferProduct_spec (H : IsWeakChainDatum ϑ Ψ bound)
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] (hQ : p.Coprime ϑ.normQ)
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) (j : ℕ) {L : List Λ} (hL : L.Nodup) :
    let t := hΛ.datumTransferProduct ϑ j L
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
                ∑ l ∈ Λ, heckeScalingExponent l + neighborLiftGaugeExponent Λ j)) := by
  -- Induction on `L`. The operator for `l :: L` is that for `L` followed by the combination of the
  -- `T_{l,i}` from `heckeTransferCoeff_spec`, acting on the datum through the group of the target.
  dsimp only
  induction L with
  | nil =>
    simp only [IsMarked.datumTransferProduct_nil]
    refine fun x hx ↦ ⟨by simp, fun y ↦ by simp [chain, compUpTo], fun g _ hg ↦ ?_⟩
    obtain ⟨hp_M, hp_N, -⟩ := hΛ.not_dvd_M_mul_N
    have h_standard : (D.translateDatum x j).val ∈ standardData (D.homX j) 1 :=
      H.translateDatum_mem_standardData hQ hp_N hx j (.inr hp_M)
    simpa using hΛ.ω_ofSplitPlaces_mem_raises ϑ h_standard (by simpa using hg)
  | cons l L ih =>
    obtain ⟨hl, hL⟩ : l ∉ L ∧ L.Nodup := List.nodup_cons.1 hL
    let t := hΛ.datumTransferProduct ϑ j L
    have htail := ih hL
    have ht : hΛ.datumTransferProduct ϑ j L = t := rfl
    rw [ht] at htail
    have t_comm x hx := (htail x hx).1
    have t_lift x hx := (htail x hx).2.1
    have t_raises x hx := (htail x hx).2.2
    have hl_split : star l.val ≠ l.val := hΛ.isSplit l.2
    let c := hΛ.heckeTransferCoeff l.2 ϑ j
    obtain ⟨hc, h_hecke⟩ := H.heckeTransferCoeff_spec hQ hΛ l.val l.2 j
    let k := D.liftKernel ϑ j
    let ρ : Representation ℂ (Gf D.E (D.X (j + 1))) (D.homX j).finitePart :=
      liftTargetRep ϑ j
    let s : ℂ := D.heckeTransferScale p l.val
    intro x hx
    have h_at : hΛ.datumTransferAt ϑ j l =
        ∑ i ≤ D.ceilLogLifts p, (c i * s) • heckeSplit ρ hl_split i := rfl
    rw [hΛ.datumTransferProduct_cons, ht, h_at]
    let newDatum : (D.homX j).finitePart := t (D.translateDatum x j)
    have h_sph : newDatum ∈ levelSpace ρ (maxCompactAt (D.X (j + 1)) l.val) := by
      simp +contextual [ρ, newDatum, t_comm x hx,
        H.liftKernel_omega_translateDatum_of_mem_maxCompactAt hQ hΛ l.2 hx j]
    refine ⟨fun a b hb ↦ ?_, fun y ↦ ?_, fun g hj hg ↦ ?_⟩
    · -- `T_{l,i}` commutes with the source group, and with `b` as `newDatum` is spherical at `l`.
      have h_comm (i : ℕ) : k.ω (a, b) (heckeSplit ρ hl_split i newDatum) =
          heckeSplit ρ hl_split i (k.ω (a, b) newDatum) :=
        liftKernel_omega_heckeSplit ϑ j hl_split i h_sph a hb
      simp [← t_comm x hx, hb, h_comm, k, newDatum]
    · -- `T_{l,i}` passes from the datum to the lift, and `heckeTransferCoeff_spec` moves it to the
      -- source.
      have h_lift (i : ℕ) (φ : D.FormX j) : k.lift (heckeSplit ρ hl_split i newDatum) φ =
          heckeSplit (algFormRep D.columnCount (D.lastEntry (j + 1))) hl_split i
              (k.lift newDatum φ) :=
        liftKernel_lift_heckeSplit ϑ j hl_split i newDatum φ
      let z : D.SourceForm := s • (L.map hΛ.scaledHeckeOperator).prod y
      have hz : z.val ∈ sphericalAt (algFormRep D.columnCount (D.lastEntry 0)) l.val :=
        levelSpace_anti (hΛ.maxCompactAt_le_levelX l.2) z.2
      simpa [← t_lift x hx, h_lift, k, newDatum, z, smul_smul, s, heckeTransferScale, NeZero.ne,
        mul_div_cancel₀, IsMarked.scaledHeckeOperator] using h_hecke x hx z.val hz
    · -- `T_{l,i}` is a sum over cosets `u`, and each joins `g` as its component at `l`.
      let β : ℝ := (L.map fun l : Λ ↦ (D.transferExponent p - heckeScalingExponent l.val : ℝ)).sum +
        ∑ l ∈ Λ, heckeScalingExponent l + neighborLiftGaugeExponent Λ j
      have h_coset (i : ℕ) (hi : i ≤ D.ceilLogLifts p) :
          k.ω (1, ofSplitPlaces hΛ.star_notMem g) (heckeSplit ρ hl_split i newDatum) ∈
              k.raises 1 1 (p ^ β) := by
        refine hΛ.ω_heckeSplit_mem_raises ϑ j l i fun u hu ↦ ?_
        refine t_raises x hx _ hj fun l' ↦ ?_
        obtain rfl | h_ne := eq_or_ne l' l
        · have h_one : g l' = 1 := by simpa using hg l'
          simpa [hl, h_one] using ⟨i, hi, hu⟩
        · simpa [h_ne] using hg l'
      have h_scalar (i : ℕ) :
          ‖ιₚ (c i * s)‖ * p ^ β ≤ p ^ (D.transferExponent p - heckeScalingExponent l.val + β) := by
        have hs : ‖ιₚ s‖ = p ^ (D.transferExponent p - heckeScalingExponent l.val : ℝ) := by
          simp [s, heckeTransferScale, rpow_sub, NeZero.pos, norm_p_eq_inv, div_eq_mul_inv, mul_comm]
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
`m = D.m` theta lifts with data `D.translateDatum x`, and restrict to the space indexed by `D.Y m`.
Its gauge at the base point `1` is everywhere at most `p ^ c` (`GaugeLe`), where `c` is the sum over
`j < m` of `#Λ * D.transferExponent p + neighborLiftGaugeExponent Λ j`. -/
theorem IsWeakChainDatum.gaugeLe_scaledHeckeOperator_pow (H : IsWeakChainDatum ϑ Ψ bound)
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] (hQ : p.Coprime ϑ.normQ)
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) {v : D.SourceForm}
    (hv : v ∈ D.IntegralSourceForm) :
    GaugeLe 1 (p ^ ∑ j ∈ range D.m, (#Λ * D.transferExponent p + neighborLiftGaugeExponent Λ j))
      (restrictedChain ϑ Ψ ((hΛ.scaledHeckeOperatorProduct ^ D.m) v)) := by
  classical
  -- Move one of the `m` copies of `Y` into the datum of each lift, then bound the chain by the
  -- bounds for the new data.
  let Y : Module.End embValRing D.SourceForm := hΛ.scaledHeckeOperatorProduct
  let t (j : ℕ) := hΛ.datumTransferProduct ϑ j Λ.attach.toList
  have h_move (j : ℕ) : ∀ x ∈ Ψ.support,
      (∀ a : Gf D.E (D.X j), ∀ b ∈ stdLevel D.E (D.X (j + 1)),
        (D.liftKernel ϑ j).ω (a, b) (t j (D.translateDatum x j)) =
          t j ((D.liftKernel ϑ j).ω (a, b) (D.translateDatum x j))) ∧
      (∀ y : D.SourceForm,
        (D.liftKernel ϑ j).lift (t j (D.translateDatum x j))
            (chain (D.liftKernel ϑ) (D.translateDatum x) j y.val) =
          chain (D.liftKernel ϑ) (D.translateDatum x) (j + 1) (Y y)) ∧
      (j < D.m → t j (D.translateDatum x j) ∈
        (D.liftKernel ϑ j).raises 1 1 (p ^ (#Λ * D.transferExponent p + neighborLiftGaugeExponent Λ j))) := by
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
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply, ← t_lift j x hx, ← ih]
      simp [chain, compUpTo]
  have h_comb : restrictedChain ϑ Ψ ((Y ^ D.m) v) =
      D.restrictToY (chainCombination ϑ Ψ (fun x j ↦ t j (D.translateDatum x j)) D.m v) := by
    simp +contextual [restrictedChain, Finsupp.sum, h_chain]
  obtain ⟨-, hp_N, -⟩ := hΛ.not_dvd_M_mul_N
  have hv_gauge : GaugeLe 1 1 v.val := hv.2
  rw [h_comb]
  refine GaugeLe.restrictToY D hp_N ?_
  exact H.gaugeLe_chain hQ t (fun j x hx a b hb ↦ t_comm j x hx a b (D.isLevel_levelX.le hb)) 1
    (fun x hx j hj ↦ t_raises j x hx hj) hv_gauge

end New.Data
