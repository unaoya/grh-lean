module

public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs
public import AutomorphicTheory.ThetaLift.Weil.Unramified.HeckeTransfer
public import NumberTheory.ClassField.HeckeCharacter.AlgebraicValues
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.PadicGeneratorNorm
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import Foundations.LinearAlgebra.General.LinearAlgebra.TensorChains
public import NumberTheory.NumberFields.ClassField.Places.ValuationSubrings

/-! # Hecke transfer for finite lifts -/

open AutomorphicForm ClassField CyclotomicTower DiscreteSeries FormalSeries MatrixAlgebra
  NumberFields SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section


open Exchange

namespace AdmissibleData
end AdmissibleData

namespace ThetaLift
namespace SiegelWeil

open Finset NumberField Gf

variable {E : Type*} [Field E] [NumberField E]

/-- The Hecke polynomial of a finite adelic representation `ρ` at the split place `l`, evaluated
at `s * U`, expands in powers of `U` with the coefficient of degree `i` equal to
`(-s) ^ i * l.q ^ i.choose 2` times the `i`-th Hecke operator. -/
private lemma heckePolyOp_mul_apply [IsCMField E] {n W : Type*} [Fintype n] [DecidableEq n]
    [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ (Gf E n) W} {l : FinPlace E}
    (hl_split : star l ≠ l) (s U : ℂ) (φ : W) :
    heckePolyOp ρ hl_split (s * U) φ =
      ∑ i ∈ range (Fintype.card n + 1), U ^ i • ((-s) ^ i * l.q ^ i.choose 2) •
        heckeSplit ρ hl_split i φ := by
  simp only [heckePolyOp, heckePolyEval, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_smul, ← neg_mul, mul_pow, mul_comm (U ^ _), mul_right_comm]

/-- For `i ≤ r ≤ t` and `2 * h ≤ f`, the local factor with `z = p ^ h` and `q = z ^ 2`
divides the common scalar `p ^ (f * r * t)`. -/
private lemma pow_mul_pow_choose_two_dvd {p f h i r t : ℕ}
    (h_le_f : 2 * h ≤ f) (hi : i ≤ r) (hr : r ≤ t) :
    (p ^ h) ^ ((t + 1) * i) * ((p ^ h) ^ 2) ^ i.choose 2 ∣ p ^ (f * r * t) := by
  have h_choose : i + 2 * i.choose 2 = i * i := by
    induction i <;> grind [Nat.choose_one_right]
  have h_power : (p ^ h) ^ ((t + 1) * i) * ((p ^ h) ^ 2) ^ i.choose 2 =
      p ^ (h * (t * i + i * i)) := by
    rw [← h_choose]
    ring
  rw [h_power]
  refine pow_dvd_pow p ?_
  have h_i_le_t : i ≤ t := hi.trans hr
  calc h * (t * i + i * i) ≤ h * (t * r + t * r) := by gcongr
    _ = 2 * h * r * t := by ring
    _ ≤ f * r * t := by gcongr

/-- The degree-`i` local scalar for the Hecke transfer at the place `l`, with square root
`p ^ h` of its residue norm and a rank increase of `t + 1`. The earlier name
`AdmissibleData.heckeTransferDenominator` reflects its role as the denominator in the integral
normalization of the transfer coefficients. -/
noncomputable def heckeTransferDenominator (p h : ℕ) (l : FinPlace E) (t i : ℕ) : ℕ :=
  (p ^ h) ^ ((t + 1) * i) * l.q ^ i.choose 2

/-- The quotient of the common scalar `p ^ (f * r * t)` by the degree-`i` local scalar at `l`.
The earlier name `AdmissibleData.heckeTransferQuotient` refers to the integer multiplier clearing
the local scalar in the transfer through one lift. -/
noncomputable def heckeTransferQuotient (p h : ℕ) (l : FinPlace E) (f r t i : ℕ) : ℕ :=
  p ^ (f * r * t) / heckeTransferDenominator p h l t i

end SiegelWeil
end ThetaLift

namespace ClassField
namespace AutChar

open Finset Gf NumberField Polynomial Real

/-- The integral polynomial for the extra Hecke factors of a lift of character `ν` at `l`.
The residue norm is `z ^ 2` in the application to marked primes. -/
noncomputable def integralLiftHeckePolynomial {E : Type*} [Field E] [CMType E]
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (ν : AutChar E)
    (l : FinPlace E) (z sourceRank rankIncrease : ℕ)
    (hν : ‖ιₚ (ν.baseChange.atUniformizer l)‖ ≤ 1) : embValRing[X] :=
  let χ : embValRing := ⟨ν.baseChange.atUniformizer l, hν⟩
  ∏ k ∈ range rankIncrease, (1 - C (l.q ^ k * z ^ sourceRank * χ) * .X)

/-- Each factor of the integral lift polynomial has constant term one. -/
private lemma integralLiftHeckePolynomial_coeff_zero {E : Type*} [Field E] [CMType E]
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (ν : AutChar E)
    (l : FinPlace E) (z sourceRank rankIncrease : ℕ)
    (hν : ‖ιₚ (ν.baseChange.atUniformizer l)‖ ≤ 1) :
    (ν.integralLiftHeckePolynomial l z sourceRank rankIncrease hν).coeff 0 = 1 := by
  simp [integralLiftHeckePolynomial, coeff_zero_prod]

open scoped Classical in
/-- The base change of an automorphic character is a p-adic unit at a uniformizer if `p`
itself has valuation one at the place and the two induced sums of the weights are equal. -/
lemma HasWeight.norm_baseChange_atUniformizer_of_balanced
    {E : Type} [Field E] [CMType E] {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {μ : AutChar E} {e : NumberField.InfinitePlace E → ℤ}
    {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ} (hμ : μ.HasWeight e ψ) (l : FinPlace E)
    (h_val : l.valuation E p = WithZero.exp (-1))
    (h_balance : ∑ τ : NumberField.InfinitePlace E,
      ((if placeOfEmb (ιₚ.comp (Φ τ)) = l then (e τ : ℝ) else 0) -
        (if star (placeOfEmb (ιₚ.comp (Φ τ))) = l then (e τ : ℝ) else 0)) = 0) :
    ‖ιₚ (μ.baseChange.atUniformizer l)‖ = 1 := by
  classical
  have hp_pos : (0 : ℝ) < p := mod_cast (Fact.out : p.Prime).pos
  have h_unif (σ : E →+* ℂ_[p]) :
      ‖adeleExtension σ (locIdele l (uniformizer l)).val‖ =
        ‖adeleExtension (F := ℂ_[p]) σ (if placeOfEmb σ = l then p else 1)‖ := by
    split_ifs with h
    · subst h
      simp [↓norm_adeleExtension_eq_iff, ← h_val, ← v_algebraMap_eq_valuation]
    · simp [h, ↓norm_adeleExtension_eq_iff]
  let a : (𝔸f E)ˣ := locIdele l (uniformizer l)
  let u := divStar (finIdeleIncl a)
  have h_eval : μ.baseChange.atUniformizer l = μ.val u := rfl
  have h_arch : (u : 𝔸 E).fst = 1 := (unitary _).one_mem.2
  have h_fin : (u : 𝔸 E).snd = (a : 𝔸f E) * star ((a⁻¹ : (𝔸f E)ˣ) : 𝔸f E) := rfl
  rw [h_eval, hμ.norm_padic_eq_prod ιₚ _ h_arch, ← rpow_zero p, ← h_balance, rpow_sum_of_pos hp_pos]
  refine prod_congr rfl fun τ _ ↦ ?_
  rw [h_fin, map_mul, adeleExtension_star, ← placeOfEmb_comp_star, map_units_inv,
    norm_mul, norm_inv, h_unif, h_unif]
  split_ifs <;> simp_all [norm_p_eq_inv, NeZero.ne]
  all_goals rw [← Int.cast_neg, Real.rpow_intCast, zpow_neg]

end AutChar
end ClassField

namespace ThetaLift
namespace Kernel

open Finset Gf Polynomial Exchange

/-- For an even-rank lift with unramified characters and a vacuum datum at a split place of
residue norm `z²`, the extra Hecke factors are the integral lift polynomial and the source
Hecke argument is multiplied by `z` to the power of the rank increase. -/
private lemma heckePolyOp_lift_of_vacuum
    {E n m : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e e' : NumberField.InfinitePlace E → ℤ}
    {J : Subgroup (Gf E n)} [IsLevel J]
    (k : Kernel n m κ e e' J ((stdSpace E n).hom (stdSpace E m)).finitePart)
    (ν : AutChar E)
    (h_ω : k.ω = pairWeilFinite (stdSpace E n) (stdSpace E m) (rankTwist ν n) (rankTwist ν m))
    {l : FinPlace E} (hl : l.IsSplit) {z b : ℕ} (hq : l.q = z ^ 2)
    (h_rank : Fintype.card m = Fintype.card n + b)
    (h_even_n : Even (Fintype.card n)) (h_even_m : Even (Fintype.card m))
    (h_unram_n : CharUnramifiedAt (rankTwist ν n).baseChange.finPart l)
    (h_unram_m : CharUnramifiedAt (rankTwist ν m).baseChange.finPart l)
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (hν : ‖ιₚ (ν.baseChange.atUniformizer l)‖ ≤ 1)
    (v : ((stdSpace E n).hom (stdSpace E m)).finitePart)
    (h_vacuum : ((stdSpace E n).hom (stdSpace E m)).projOn {l} v.val = v.val)
    {φ : AlgForm n κ e} (hφ : φ ∈ sphericalAt (algFormRep κ e) l) :
    let R := ν.integralLiftHeckePolynomial l z (Fintype.card n) b hν
    k.lift v φ ∈ sphericalAt (algFormRep κ e') l ∧
    ∀ U : ℂ, heckePolyOp (algFormRep κ e') hl U (k.lift v φ) =
      R.aeval U • k.lift v (heckePolyOp (algFormRep κ e) hl (z ^ b * U) φ) := by
  have hz : (z : ℂ) ≠ 0 := fun hz ↦ by simpa [hq, Nat.cast_eq_zero.1 hz] using l.one_lt_q
  let χ : embValRing := ⟨ν.baseChange.atUniformizer l, hν⟩
  obtain ⟨h_sph, h_lift⟩ :=
    ThetaLift.SiegelWeil.hecke_transfer_of_pairing h_rank h_unram_n h_unram_m hl h_vacuum
      k.lift v.property
      (fun g g' a ↦ ⟨k.ω (g, g') v, by rw [h_ω]; rfl, (k.lift_equivariant g g' v a).symm⟩) hφ
  refine ⟨h_sph, fun U ↦ (h_lift U).trans ?_⟩
  have h_frob {r : Type} [Fintype r] (hr : Even (Fintype.card r)) :
      (rankTwist ν r).frobValue r l = z ^ Fintype.card r * χ := by
    simp [hq, AutChar.frobValue, spaceChar_rankTwist hr.two_dvd, χ, mul_comm]
  have hχ : (χ : ℂ) ≠ 0 := by simp [χ]
  have h_scale : (l.q : ℂ) ^ b * (z ^ Fintype.card n * χ) / (z ^ Fintype.card m * χ) = z ^ b := by
    simp only [hq, h_rank, Nat.cast_pow]
    field
  rw [h_frob h_even_n, h_frob h_even_m, h_scale]
  simp [ClassField.AutChar.integralLiftHeckePolynomial, FormalSeries.SiegelWeil.qPochhammer,
    map_prod, mul_assoc, χ]

/-- At a split place, the target maximal compact group fixes a vacuum datum when the
source character is unramified there. -/
lemma omega_eq_self_of_vacuum_of_mem_maxCompactAt
    {E n m : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e e' : NumberField.InfinitePlace E → ℤ}
    {J : Subgroup (Gf E n)}
    (k : Kernel n m κ e e' J ((stdSpace E n).hom (stdSpace E m)).finitePart)
    {a b : AutChar E}
    (h_ω : k.ω = pairWeilFinite (stdSpace E n) (stdSpace E m) a b)
    {l : FinPlace E} (hl : l.IsSplit) (h_unram : CharUnramifiedAt a.baseChange.finPart l)
    (v : ((stdSpace E n).hom (stdSpace E m)).finitePart)
    (h_vacuum : ((stdSpace E n).hom (stdSpace E m)).projOn {l} v.val = v.val)
    {g : Gf E m} (hg : g ∈ maxCompactAt m l) : k.ω (1, g) v = v := by
  refine Subtype.ext ?_
  rw [h_ω]
  refine (pairWeil_eq_smul_of_projOn_eq {l} h_vacuum (one_mem _) hg).trans ?_
  simp [h_unram.det_maxCompactAt_eq_one hl hg, Prod.mk_one_one]

end Kernel
end ThetaLift

namespace ThetaLift
section  -- declarations of `AdmissibleData`
open AdmissibleData
open AdmissibleData

open Polynomial

variable {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]

/-- Coefficient of the inverse Hecke series times a monomial. -/
noncomputable def _root_.AdmissibleData.heckeInverseCoeff (R : embValRing[X]) (i j : ℕ) : embValRing :=
  PowerSeries.coeff i ((R : PowerSeries embValRing).invOfUnit 1 * .X ^ j)

end
end ThetaLift

namespace ThetaLift
namespace SiegelWeil

open Finset NumberField Polynomial Gf

/-- The signed coefficient that transfers the `i`-th Hecke operator to the `j`-th
operator after division by the extra Hecke factor `R`. -/
noncomputable def signedHeckeTransferCoeff {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (R : embValRing[X]) (q i j : ℕ) : embValRing :=
  (-1) ^ i * (AdmissibleData.heckeInverseCoeff R i j * ((-1) ^ j * q ^ j.choose 2))

/-- Multiply the signed Hecke coefficient by the integer quotient clearing its denominator. -/
noncomputable abbrev scaledHeckeTransferCoeff
    {E : Type*} [Field E] [NumberField E]
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (l : FinPlace E) (h f r t : ℕ)
    (R : embValRing[X]) (i j : ℕ) : embValRing :=
  heckeTransferQuotient p h l f r t i * signedHeckeTransferCoeff R l.q i j

/-- A polynomial transfer for a linear lift at a split place gives a transfer of each
Hecke operator up to the source rank, with coefficients from the inverse series of `R`. -/
private lemma heckeSplit_transfer_of_heckePolyOp
    {E : Type*} [Field E] [NumberField E] [IsCMField E]
    {n m V W : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {l : FinPlace E}
    {ρ : Representation ℂ (Gf E n) V} {ρ' : Representation ℂ (Gf E m) W}
    (hl : star l ≠ l) (Θ : V →ₗ[ℂ] W) (φ : V) {s : ℂ} {R : embValRing[X]}
    (hR : R.coeff 0 = 1) (h_rank : Fintype.card n ≤ Fintype.card m)
    (h_transfer : ∀ U : ℂ, heckePolyOp ρ' hl U (Θ φ) =
      R.aeval U • Θ (heckePolyOp ρ hl (s * U) φ))
    (i : ℕ) (hi : i ≤ Fintype.card n) :
    ∑ j ≤ i, (signedHeckeTransferCoeff R l.q i j : ℂ) • heckeSplit ρ' hl j (Θ φ) =
      (s ^ i * l.q ^ i.choose 2 : ℂ) • Θ (heckeSplit ρ hl i φ) := by
  have h_poly (U : ℂ) :
      ∑ j ∈ range (Fintype.card m + 1),
          U ^ j • ((-1) ^ j * l.q ^ j.choose 2 : ℂ) • heckeSplit ρ' hl j (Θ φ) =
        R.aeval U • ∑ j ∈ range (Fintype.card n + 1),
          U ^ j • ((-s) ^ j * l.q ^ j.choose 2 : ℂ) • Θ (heckeSplit ρ hl j φ) := by
    have h_target := heckePolyOp_mul_apply (ρ := ρ') hl 1 U (Θ φ)
    rw [one_mul] at h_target
    have h_at := h_transfer U
    rw [heckePolyOp_mul_apply] at h_at
    simpa only [map_sum, map_smul] using h_target.symm.trans h_at
  have h_coeff :
      ∑ j ∈ range (Fintype.card m + 1), (AdmissibleData.heckeInverseCoeff R i j : ℂ) •
          ((-1) ^ j * l.q ^ j.choose 2 : ℂ) • heckeSplit ρ' hl j (Θ φ) =
        ((-s) ^ i * l.q ^ i.choose 2 : ℂ) • Θ (heckeSplit ρ hl i φ) :=
    sum_coeff_invOfUnit_smul_eq hR (mem_range_succ_iff.2 hi) h_poly
  -- Only the operators of index at most `i` contribute to the coefficient of degree `i`.
  have h_subset : Iic i ⊆ range (Fintype.card m + 1) := fun j hj ↦
    mem_range_succ_iff.2 ((mem_Iic.1 hj).trans (hi.trans h_rank))
  rw [← sum_subset h_subset fun j _ hj ↦ by
    simp [AdmissibleData.heckeInverseCoeff, PowerSeries.coeff_mul_X_pow', mem_Iic.not.1 hj]] at h_coeff
  calc ∑ j ≤ i, (signedHeckeTransferCoeff R l.q i j : ℂ) • heckeSplit ρ' hl j (Θ φ)
      = ((-1) ^ i : ℂ) • ((-s) ^ i * l.q ^ i.choose 2 : ℂ) • Θ (heckeSplit ρ hl i φ) := by
        simp [← h_coeff, signedHeckeTransferCoeff, smul_sum, smul_smul]
    _ = (s ^ i * l.q ^ i.choose 2 : ℂ) • Θ (heckeSplit ρ hl i φ) := by
        rw [smul_smul, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul]

/-- Coefficients of transfer through a chain, obtained by convolving the single-step
coefficients in order, starting with one Hecke operator of index `r`. -/
noncomputable def convolvedHeckeTransferCoeff {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (d : ℕ → ℕ → ℕ → embValRing) (r : ℕ) : ℕ → ℕ → embValRing
  | 0 => Pi.single r 1
  | j + 1 => fun i' ↦ ∑ i ∈ Icc i' r, convolvedHeckeTransferCoeff d r j i * d j i i'

/-- Hecke transfer through a chain of linear lifts preserving spherical vectors. If each
step transfers the Hecke operators up to `r` with factor `s`, the convolved coefficients
transfer the operator of index `r` through `j` lifts with factor `s ^ j`. -/
private lemma heckeSplit_transfer_compUpTo
    {E : Type*} [Field E] [NumberField E] [IsCMField E]
    {n W : ℕ → Type*} [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]
    [∀ j, AddCommGroup (W j)] [∀ j, Module ℂ (W j)]
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {l : FinPlace E}
    (ρ : ∀ j, Representation ℂ (Gf E (n j)) (W j)) (hl : star l ≠ l)
    (Θ : ∀ j, W j →ₗ[ℂ] W (j + 1)) (d : ℕ → ℕ → ℕ → embValRing) (r : ℕ) (s : ℂ)
    (h_step : ∀ j (v : W j), v ∈ sphericalAt (ρ j) l →
      Θ j v ∈ sphericalAt (ρ (j + 1)) l ∧
      ∀ i ≤ r, ∑ i' ≤ i, (d j i i' : ℂ) • heckeSplit (ρ (j + 1)) hl i' (Θ j v) =
        s • Θ j (heckeSplit (ρ j) hl i v))
    {φ : W 0} (hφ : φ ∈ sphericalAt (ρ 0) l) (j : ℕ) :
    compUpTo Θ j φ ∈ sphericalAt (ρ j) l ∧
      ∑ i ≤ r, (convolvedHeckeTransferCoeff d r j i : ℂ) • heckeSplit (ρ j) hl i (compUpTo Θ j φ) =
        s ^ j • compUpTo Θ j (heckeSplit (ρ 0) hl r φ) := by
  let T (j i : ℕ) := heckeSplit (ρ j) hl i
  induction j with
  | zero =>
    exact ⟨hφ, by simp [convolvedHeckeTransferCoeff, compUpTo, Pi.single_apply, apply_ite]⟩
  | succ j ih =>
    obtain ⟨h_sph, h_chain⟩ := ih
    obtain ⟨h_spherical, h_lift⟩ := h_step j (compUpTo Θ j φ) h_sph
    refine ⟨h_spherical, ?_⟩
    let c := convolvedHeckeTransferCoeff d r j
    let F := compUpTo Θ j
    calc ∑ i' ≤ r, ((∑ i ∈ Icc i' r, c i * d j i i' : embValRing) : ℂ) • T (j + 1) i' (Θ j (F φ))
        = ∑ i ≤ r, (c i : ℂ) • ∑ i' ≤ i, (d j i i' : ℂ) • T (j + 1) i' (Θ j (F φ)) := by
          simp only [smul_sum, smul_smul]
          rw [sum_comm' (t' := Iic r) (s' := fun i' ↦ Icc i' r) (by simp; omega)]
          simp [sum_smul]
      _ = s • Θ j (∑ i ≤ r, (c i : ℂ) • T j i (F φ)) := by
          rw [map_sum, smul_sum]
          refine sum_congr rfl fun i hi ↦ ?_
          rw [h_lift i (mem_Iic.1 hi), map_smul, smul_comm]
      _ = s ^ (j + 1) • Θ j (F (T 0 r φ)) := by
          rw [h_chain, map_smul, smul_smul, pow_succ']

/-- Clearing the local factor in a single-lift Hecke transfer gives a common power of `p`
for all operators of index at most `r`. The multiplier on each coefficient is integral. -/
private lemma heckeSplit_transfer_scaled
    {E : Type*} [Field E] [NumberField E] [IsCMField E]
    {n m V W : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {l : FinPlace E}
    {ρ : Representation ℂ (Gf E n) V} {ρ' : Representation ℂ (Gf E m) W}
    (hl : star l ≠ l) (Θ : V →ₗ[ℂ] W) (φ : V)
    (d : ℕ → ℕ → embValRing) {h f r t : ℕ}
    (h_q : l.q = (p ^ h) ^ 2) (h_f : 2 * h ≤ f) (h_t : r ≤ t)
    (h_transfer : ∀ i ≤ r, ∑ j ≤ i, (d i j : ℂ) • heckeSplit ρ' hl j (Θ φ) =
      ((p ^ h : ℕ) ^ ((t + 1) * i) * l.q ^ i.choose 2 : ℂ) • Θ (heckeSplit ρ hl i φ)) :
    ∀ i ≤ r, ∑ j ≤ i, ((heckeTransferQuotient p h l f r t i * d i j : embValRing) : ℂ) •
        heckeSplit ρ' hl j (Θ φ) =
      (p : ℂ) ^ (f * r * t) • Θ (heckeSplit ρ hl i φ) := by
  intro i hi
  let a := heckeTransferQuotient p h l f r t
  have h_nat : p ^ (f * r * t) = a i * heckeTransferDenominator p h l t i := by
    apply (Nat.div_mul_cancel _).symm
    simpa [heckeTransferDenominator, h_q] using
      pow_mul_pow_choose_two_dvd (p := p) h_f hi h_t
  have h_power : (p : ℂ) ^ (f * r * t) =
      a i * ((p ^ h : ℕ) ^ ((t + 1) * i) * l.q ^ i.choose 2) := by
    simp only [heckeTransferDenominator] at h_nat
    exact_mod_cast h_nat
  rw [h_power, mul_smul, ← h_transfer i hi, smul_sum]
  simp [mul_smul, a]

/-- The product of a partial chain's length and the rank increment is bounded by the
final rank. This also bounds the common exponent used for Hecke transfer. -/
lemma chainTransferExponent_le {e m t n r f : ℕ} (he : e ≤ m) (h_rank : m * (t + 1) ≤ n) :
    e * (f * r * t) ≤ r * f * (n + r) := by
  calc
    e * (f * r * t) = r * f * (e * t) := by ac_rfl
    _ ≤ r * f * (n + r) :=
      Nat.mul_le_mul_left _ ((Nat.mul_le_mul he t.le_succ).trans (h_rank.trans le_self_add))

/-- Multiply each integral transfer coefficient by the power of `p` needed to replace the
power `u` from the chain by the common power `total`. -/
noncomputable def normalizedHeckeTransferCoeff {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (u total : ℕ) (d : ℕ → embValRing) (i : ℕ) : ℂ :=
  (p : ℂ) ^ ((total : ℤ) - (u : ℕ)) * d i

/-- If the exponent supplied by the chain does not exceed the common exponent, the
normalized Hecke transfer coefficient is integral. -/
lemma normalizedHeckeTransferCoeff_mem_embValRing {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {u total : ℕ} (h : u ≤ total) (d : ℕ → embValRing) (i : ℕ) :
    normalizedHeckeTransferCoeff u total d i ∈ embValRing := by
  rw [normalizedHeckeTransferCoeff, ← Nat.cast_sub h, zpow_natCast]
  exact mul_mem (pow_mem (natCast_mem _ p) _) (d i).property

/-- The normalized coefficients transfer the Hecke operator with the common factor
`p ^ total`, by multiplying a transfer identity with factor `p ^ u`. -/
private lemma heckeSplit_transfer_normalized
    {E : Type*} [Field E] [NumberField E] [IsCMField E]
    {n m V W : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {l : FinPlace E}
    {ρ : Representation ℂ (Gf E n) V} {ρ' : Representation ℂ (Gf E m) W}
    (hl : star l ≠ l) (Θ : V →ₗ[ℂ] W) (φ : V)
    (d : ℕ → embValRing) (r u total : ℕ)
    (h_transfer : ∑ i ≤ r, (d i : ℂ) • heckeSplit ρ' hl i (Θ φ) =
      (p : ℂ) ^ u • Θ (heckeSplit ρ hl r φ)) :
    ∑ i ≤ r, normalizedHeckeTransferCoeff u total d i • heckeSplit ρ' hl i (Θ φ) =
      (p : ℂ) ^ total • Θ (heckeSplit ρ hl r φ) := by
  have h_power : (p : ℂ) ^ total = p ^ (total - u : ℤ) * p ^ u := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (NeZero.ne _), sub_add_cancel]
  simp [normalizedHeckeTransferCoeff, h_power, mul_smul, ← h_transfer, smul_sum]

/-- Polynomial transfer at every stage determines the common-exponent
Hecke transfer through the composite of the lifts. -/
private lemma heckeSplit_transfer_compUpTo_normalized_of_heckePolyOp
    {E : Type*} [Field E] [NumberField E] [IsCMField E]
    {n W : ℕ → Type*} [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]
    [∀ j, AddCommGroup (W j)] [∀ j, Module ℂ (W j)]
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {l : FinPlace E}
    (ρ : ∀ j, Representation ℂ (Gf E (n j)) (W j)) (hl : star l ≠ l)
    (Θ : ∀ j, W j →ₗ[ℂ] W (j + 1)) (R : ℕ → embValRing[X]) {h f r t : ℕ}
    (total : ℕ) (h_q : l.q = (p ^ h) ^ 2) (h_f : 2 * h ≤ f) (h_t : r ≤ t)
    (hR : ∀ j, (R j).coeff 0 = 1)
    (h_rank : ∀ j, Fintype.card (n j) ≤ Fintype.card (n (j + 1)))
    (h_r : ∀ j, r ≤ Fintype.card (n j))
    (h_step : ∀ j (v : W j), v ∈ sphericalAt (ρ j) l →
      Θ j v ∈ sphericalAt (ρ (j + 1)) l ∧
      ∀ U : ℂ, heckePolyOp (ρ (j + 1)) hl U (Θ j v) =
        (R j).aeval U • Θ j (heckePolyOp (ρ j) hl ((p ^ h : ℕ) ^ (t + 1) * U) v))
    {φ : W 0} (hφ : φ ∈ sphericalAt (ρ 0) l) (j : ℕ) :
    let d k := scaledHeckeTransferCoeff l h f r t (R k)
    let c := normalizedHeckeTransferCoeff (j * (f * r * t)) total (convolvedHeckeTransferCoeff d r j)
    ∑ i ≤ r, c i • heckeSplit (ρ j) hl i (compUpTo Θ j φ) =
      (p : ℂ) ^ total • compUpTo Θ j (heckeSplit (ρ 0) hl r φ) := by
  intro d c
  have h_scaled (k : ℕ) (v : W k) (hv : v ∈ sphericalAt (ρ k) l) :
      Θ k v ∈ sphericalAt (ρ (k + 1)) l ∧
      ∀ i ≤ r, ∑ i' ≤ i, (d k i i' : ℂ) • heckeSplit (ρ (k + 1)) hl i' (Θ k v) =
        (p : ℂ) ^ (f * r * t) • Θ k (heckeSplit (ρ k) hl i v) := by
    obtain ⟨h_spherical, h_polynomial⟩ := h_step k v hv
    refine ⟨h_spherical, heckeSplit_transfer_scaled hl (Θ k) v
      (signedHeckeTransferCoeff (R k) l.q) h_q h_f h_t (fun i hi ↦ ?_)⟩
    simpa only [← pow_mul] using
      heckeSplit_transfer_of_heckePolyOp hl (Θ k) v (hR k) (h_rank k) h_polynomial i
        (hi.trans (h_r k))
  have h_chain :=
    (heckeSplit_transfer_compUpTo ρ hl Θ d r ((p : ℂ) ^ (f * r * t)) h_scaled hφ j).2
  refine heckeSplit_transfer_normalized hl (compUpTo Θ j) φ
    (convolvedHeckeTransferCoeff d r j) r (j * (f * r * t)) total ?_
  simpa only [← pow_mul, Nat.mul_comm j] using h_chain

/-- At a split place of residue norm `(p ^ h) ^ 2`, the integral polynomials of
even-rank vacuum lifts give the coefficients transferring the Hecke operator
through their composite with common factor `p ^ total`. -/
lemma heckeSplit_transfer_compUpTo_normalized_of_vacuum
    {E : Type} [Field E] [CMType E] [WeilData E]
    {n : ℕ → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    {κ : NumberField.InfinitePlace E → ℕ → ℕ}
    {weights : ℕ → NumberField.InfinitePlace E → ℤ}
    {J : ∀ i, Subgroup (Gf E (n i))} [∀ i, IsLevel (J i)]
    (K : ∀ i, Kernel (n i) (n (i + 1)) κ (weights i) (weights (i + 1)) (J i)
      ((stdSpace E (n i)).hom (stdSpace E (n (i + 1)))).finitePart)
    (v : ∀ i, ((stdSpace E (n i)).hom (stdSpace E (n (i + 1)))).finitePart)
    (ν : ℕ → AutChar E)
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {l : FinPlace E}
    (hl : l.IsSplit) {h f r t : ℕ} (total : ℕ)
    (h_q : l.q = (p ^ h) ^ 2) (h_f : 2 * h ≤ f) (h_t : r ≤ t)
    (h_rank : ∀ i, Fintype.card (n (i + 1)) = Fintype.card (n i) + (t + 1))
    (h_even : ∀ i, Even (Fintype.card (n i))) (h_r : ∀ i, r ≤ Fintype.card (n i))
    (h_ω : ∀ i, (K i).ω = pairWeilFinite (stdSpace E (n i)) (stdSpace E (n (i + 1)))
      (rankTwist (ν i) (n i)) (rankTwist (ν i) (n (i + 1))))
    (h_source : ∀ i, CharUnramifiedAt (rankTwist (ν i) (n i)).baseChange.finPart l)
    (h_target : ∀ i, CharUnramifiedAt (rankTwist (ν i) (n (i + 1))).baseChange.finPart l)
    (h_ν : ∀ i, ‖ιₚ ((ν i).baseChange.atUniformizer l)‖ ≤ 1)
    (h_vacuum : ∀ i,
      ((stdSpace E (n i)).hom (stdSpace E (n (i + 1)))).projOn {l} (v i).val = (v i).val)
    {φ : AlgForm (n 0) κ (weights 0)} (hφ : φ ∈ sphericalAt (algFormRep κ (weights 0)) l) (j : ℕ) :
    let ρ (i : ℕ) := algFormRep κ (weights i) (n := n i)
    let Θ (i : ℕ) := (K i).lift (v i)
    let R (i : ℕ) := (ν i).integralLiftHeckePolynomial l (p ^ h) (Fintype.card (n i)) (t + 1) (h_ν i)
    let d k := scaledHeckeTransferCoeff l h f r t (R k)
    let c := normalizedHeckeTransferCoeff (j * (f * r * t)) total (convolvedHeckeTransferCoeff d r j)
    ∑ i ≤ r, c i • heckeSplit (ρ j) hl i (compUpTo Θ j φ) =
      (p : ℂ) ^ total • compUpTo Θ j (heckeSplit (ρ 0) hl r φ) := by
  intro ρ Θ R d c
  refine heckeSplit_transfer_compUpTo_normalized_of_heckePolyOp ρ hl Θ R total
    h_q h_f h_t (fun i ↦ (ν i).integralLiftHeckePolynomial_coeff_zero ..)
    (fun i ↦ by
      rw [h_rank i]
      exact Nat.le_add_right ..) h_r (fun i v₀ hv₀ ↦ ?_) hφ j
  exact (K i).heckePolyOp_lift_of_vacuum (ν i) (h_ω i) hl h_q (h_rank i)
    (h_even i) (h_even (i + 1)) (h_source i) (h_target i) (h_ν i) (v i) (h_vacuum i) hv₀

end SiegelWeil
end ThetaLift
