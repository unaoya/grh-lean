module

public import New.AutomorphicForm.SourceForms.Integrality
public import AutomorphicTheory.ThetaLift.Weil.Unramified.HeckeTransfer
public import New.NumberTheory.Twists.TwistConductorPlaces
public import New.NumberTheory.Levels.LevelM.PadicGeneratorNorm
public import New.ThetaLift.UpperRow.ChainValuation
public import New.AutomorphicForm.SourceForms.MarkedHeckeOperators
public import New.ThetaLift.UpperRow.RankTwistSpaceCharacter

/-!
# Hecke transfer along a chain of lifts
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open PoincareMap

namespace ThetaLift.SiegelWeil

open Finset NumberField Gf

variable {E : Type*} [Field E] [NumberField E]

/-- The Hecke polynomial of a finite adelic representation `ρ` at the split place `l`, evaluated
at `s * U`, expands in powers of `U` with the coefficient of degree `i` equal to
`(-s) ^ i * l.q ^ i.choose 2` times the `i`-th Hecke operator. -/
lemma heckePolyOp_mul_apply [IsCMField E] {n W : Type*} [Fintype n] [DecidableEq n]
    [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ (Gf E n) W} {l : FinPlace E}
    (hl_split : star l ≠ l) (s U : ℂ) (φ : W) :
    heckePolyOp ρ hl_split (s * U) φ =
      ∑ i ∈ range (Fintype.card n + 1), U ^ i • ((-s) ^ i * l.q ^ i.choose 2) •
        heckeSplit ρ hl_split i φ := by
  simp only [heckePolyOp, heckePolyEval, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_smul, ← neg_mul, mul_pow, mul_comm (U ^ _), mul_right_comm]

/-- For `i ≤ r ≤ t` and `2 * h ≤ f`, the local factor with `z = p ^ h` and `q = z ^ 2`
divides the common scalar `p ^ (f * r * t)`. -/
lemma pow_mul_pow_choose_two_dvd {p f h i r t : ℕ}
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
`New.Data.heckeTransferDenominator` reflects its role as the denominator in the integral
normalization of the transfer coefficients. -/
noncomputable def heckeTransferDenominator (p h : ℕ) (l : FinPlace E) (t i : ℕ) : ℕ :=
  (p ^ h) ^ ((t + 1) * i) * l.q ^ i.choose 2

/-- The quotient of the common scalar `p ^ (f * r * t)` by the degree-`i` local scalar at `l`.
The earlier name `New.Data.heckeTransferQuotient` refers to the integer multiplier clearing
the local scalar in the transfer through one lift. -/
noncomputable def heckeTransferQuotient (p h : ℕ) (l : FinPlace E) (f r t i : ℕ) : ℕ :=
  p ^ (f * r * t) / heckeTransferDenominator p h l t i

end ThetaLift.SiegelWeil

namespace ClassField.AutChar

open Finset Gf NumberField Polynomial Real

/-- The integral polynomial for the extra Hecke factors of a lift of character `ν` at `l`.
The residue norm is `z ^ 2` in its application. The earlier name
`New.Data.IsMarked.liftHeckePolynomial` refers to this polynomial at a marked prime. -/
noncomputable def integralLiftHeckePolynomial {E : Type*} [Field E] [CMType E]
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (ν : AutChar E)
    (l : FinPlace E) (z sourceRank rankIncrease : ℕ)
    (hν : ‖ιₚ (ν.baseChange.atUniformizer l)‖ ≤ 1) : embValRing[X] :=
  let χ : embValRing := ⟨ν.baseChange.atUniformizer l, hν⟩
  ∏ k ∈ range rankIncrease, (1 - C (l.q ^ k * z ^ sourceRank * χ) * .X)

/-- Each factor of the integral lift polynomial has constant term one. -/
lemma integralLiftHeckePolynomial_coeff_zero {E : Type*} [Field E] [CMType E]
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

end ClassField.AutChar

namespace ThetaLift.Kernel

open Finset Gf Polynomial Exchange

/-- For an even-rank lift with unramified characters and a vacuum datum at a split place of
residue norm `z²`, the extra Hecke factors are the integral lift polynomial and the source
Hecke argument is multiplied by `z` to the power of the rank increase. -/
lemma heckePolyOp_lift_of_vacuum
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

end ThetaLift.Kernel

namespace New.Data

variable {P : Parameters} {D : Data P} {ϑ : ClassField.TameChar D.E (D.M * D.N)}
  {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] {Λ : Finset (FinPlace D.E)}

open Fact Finset Real Polynomial SiegelWeil Gf Parameters Kernel

/-! ## Hecke transfer along the chain of lifts -/

/-- Let `Λ` be a marked set of primes above a prime `p` coprime to the level of `ϑ`. At `l ∈ Λ` the
base change `x ↦ ν(x/x̄)` of the twist `ν = rankTwist` of the character of each lift of the chain,
by a power of the splitting character fixed by the rank, is unramified. -/
lemma IsMarked.charUnramifiedAt_rankTwist (hQ : p.Coprime ϑ.normQ)
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) {l : FinPlace D.E} (hl : l ∈ Λ) (j k : ℕ) :
    CharUnramifiedAt (rankTwist (ThetaLift.chainChar D.chiZero D.chiM D.gap ϑ j) (D.X k)).baseChange.finPart l := by
  have hl_split : star l ≠ l := hΛ.isSplit hl
  obtain ⟨h_level, h_piM, h_piMBar, h_N⟩ := hΛ.notMem_asIdeal hQ hl
  have h_notMem_Q : l ∉ ϑ.Q ∧ star l ∉ ϑ.Q :=
    not_or.1 fun h_mem ↦ h_level (ClassField.TameChar.normQ_mem_and_notMem_level_factors ϑ D.piM D.piM_mul_star h_mem).left
  -- The tame part is trivial at `l` and `star l`: they are neither chosen places nor in `ϑ.Q`.
  have h_char := ThetaLift.liftChar_hasWeight D.chiZero_hasWeight D.chiM_hasWeight D.gap (ϑ.pow j) j
  apply h_char.hasWeight_rankTwist.charUnramifiedAt <;>
    simp_all [ThetaLift.liftTamePart, ϑ.tamePart_eq_one]

/-- At a marked prime `l` above a prime coprime to the level of the twist, projection to the
vacuum fixes the lift data of an admissible translate. -/
lemma projOn_translateDatum_eq_self {p : ℕ}
    [hp : Fact p.Prime] [PadicPlace p] (hQ : p.Coprime ϑ.normQ) {Λ : Finset (FinPlace D.E)}
    (hΛ : D.IsMarked Λ) {l : FinPlace D.E} (hl : l ∈ Λ)
    {x : D.Translations}
    (hx : x ∈ Seesaw.weightedChainTranslations D.X (ϑ.normQ * D.N) (star (D.piM : 𝔸f D.E)))
    (j : ℕ) :
    Space.projOn (homX j) {l} (D.translateDatum x j).val = (D.translateDatum x j).val := by
  have hl_split : star l ≠ l := hΛ.isSplit hl
  obtain ⟨h_level, h_piM, h_piMBar, h_N⟩ := hΛ.notMem_asIdeal hQ hl
  -- It suffices that `l` and `star l` avoid the level, and that neither is a chosen place.
  rw [translateDatum, UnitaryGroups.Space.heisenbergFinPart_apply_coe]
  refine P.projOn_finHeisenbergOp_intVacuum_of_integral (D.homX j)
    (Seesaw.mem_integralAfter_of_mem_weightedChainTranslations (s := D.towerExp) (I := D.X)
      D.piMBar (q := ϑ.normQ * D.N) (by simpa only [piM] using hx) ?_)
  simp_all [star_eq_iff_star_eq, FinPlace.Divides, l.isPrime.mul_mem_iff_mem_or_mem]

/-- Coefficient of the inverse Hecke series times a monomial. -/
noncomputable def heckeInverseCoeff (R : embValRing[X]) (i j : ℕ) : embValRing :=
  PowerSeries.coeff i ((R : PowerSeries embValRing).invOfUnit 1 * .X ^ j)

end New.Data

namespace ThetaLift.SiegelWeil

open Finset NumberField Polynomial Gf

/-- The signed coefficient that transfers the `i`-th Hecke operator to the `j`-th
operator after division by the extra Hecke factor `R`. -/
noncomputable def signedHeckeTransferCoeff {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (R : embValRing[X]) (q i j : ℕ) : embValRing :=
  (-1) ^ i * (New.Data.heckeInverseCoeff R i j * ((-1) ^ j * q ^ j.choose 2))

/-- A polynomial transfer for a linear lift at a split place gives a transfer of each
Hecke operator up to the source rank, with coefficients from the inverse series of `R`. -/
lemma heckeSplit_transfer_of_heckePolyOp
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
      ∑ j ∈ range (Fintype.card m + 1), (New.Data.heckeInverseCoeff R i j : ℂ) •
          ((-1) ^ j * l.q ^ j.choose 2 : ℂ) • heckeSplit ρ' hl j (Θ φ) =
        ((-s) ^ i * l.q ^ i.choose 2 : ℂ) • Θ (heckeSplit ρ hl i φ) :=
    sum_coeff_invOfUnit_smul_eq hR (mem_range_succ_iff.2 hi) h_poly
  -- Only the operators of index at most `i` contribute to the coefficient of degree `i`.
  have h_subset : Iic i ⊆ range (Fintype.card m + 1) := fun j hj ↦
    mem_range_succ_iff.2 ((mem_Iic.1 hj).trans (hi.trans h_rank))
  rw [← sum_subset h_subset fun j _ hj ↦ by
    simp [New.Data.heckeInverseCoeff, PowerSeries.coeff_mul_X_pow', mem_Iic.not.1 hj]] at h_coeff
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
lemma heckeSplit_transfer_compUpTo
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
lemma heckeSplit_transfer_scaled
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

/-- A Hecke-polynomial transfer at a split place gives the integral
single-step coefficients with common factor `p ^ (f * r * t)`. -/
lemma heckeSplit_transfer_scaled_of_heckePolyOp
    {E : Type*} [Field E] [NumberField E] [IsCMField E]
    {n m V W : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {l : FinPlace E}
    {ρ : Representation ℂ (Gf E n) V} {ρ' : Representation ℂ (Gf E m) W}
    (hl : star l ≠ l) (Θ : V →ₗ[ℂ] W) (φ : V) {R : embValRing[X]} {h f r t : ℕ}
    (h_q : l.q = (p ^ h) ^ 2) (h_f : 2 * h ≤ f) (h_t : r ≤ t)
    (hR : R.coeff 0 = 1) (h_rank : Fintype.card n ≤ Fintype.card m)
    (h_r : r ≤ Fintype.card n)
    (h_transfer : ∀ U : ℂ, heckePolyOp ρ' hl U (Θ φ) =
      R.aeval U • Θ (heckePolyOp ρ hl ((p ^ h : ℕ) ^ (t + 1) * U) φ)) :
    ∀ i ≤ r, ∑ j ≤ i, ((heckeTransferQuotient p h l f r t i *
          signedHeckeTransferCoeff R l.q i j : embValRing) : ℂ) •
        heckeSplit ρ' hl j (Θ φ) =
      (p : ℂ) ^ (f * r * t) • Θ (heckeSplit ρ hl i φ) := by
  refine heckeSplit_transfer_scaled hl Θ φ (signedHeckeTransferCoeff R l.q) h_q h_f h_t
    (fun i hi ↦ ?_)
  simpa only [← pow_mul] using
    heckeSplit_transfer_of_heckePolyOp hl Θ φ hR h_rank h_transfer i (hi.trans h_r)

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
lemma heckeSplit_transfer_normalized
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

/-- The normalized coefficients transfer the Hecke operator of index `r`
through `j` lifts with the common factor `p ^ total`, when each step has
the factor `p ^ e` and preserves spherical vectors. -/
lemma heckeSplit_transfer_compUpTo_normalized
    {E : Type*} [Field E] [NumberField E] [IsCMField E]
    {n W : ℕ → Type*} [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]
    [∀ j, AddCommGroup (W j)] [∀ j, Module ℂ (W j)]
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {l : FinPlace E}
    (ρ : ∀ j, Representation ℂ (Gf E (n j)) (W j)) (hl : star l ≠ l)
    (Θ : ∀ j, W j →ₗ[ℂ] W (j + 1)) (d : ℕ → ℕ → ℕ → embValRing) (r e total : ℕ)
    (h_step : ∀ j (v : W j), v ∈ sphericalAt (ρ j) l →
      Θ j v ∈ sphericalAt (ρ (j + 1)) l ∧
      ∀ i ≤ r, ∑ i' ≤ i, (d j i i' : ℂ) • heckeSplit (ρ (j + 1)) hl i' (Θ j v) =
        (p : ℂ) ^ e • Θ j (heckeSplit (ρ j) hl i v))
    {φ : W 0} (hφ : φ ∈ sphericalAt (ρ 0) l) (j : ℕ) :
    let c := normalizedHeckeTransferCoeff (j * e) total (convolvedHeckeTransferCoeff d r j)
    ∑ i ≤ r, c i • heckeSplit (ρ j) hl i (compUpTo Θ j φ) =
      (p : ℂ) ^ total • compUpTo Θ j (heckeSplit (ρ 0) hl r φ) := by
  have h_chain := (heckeSplit_transfer_compUpTo ρ hl Θ d r ((p : ℂ) ^ e) h_step hφ j).2
  refine heckeSplit_transfer_normalized hl (compUpTo Θ j) φ
    (convolvedHeckeTransferCoeff d r j) r (j * e) total ?_
  simpa only [← pow_mul, Nat.mul_comm j] using h_chain

/-- Polynomial transfer at every stage determines the common-exponent
Hecke transfer through the composite of the lifts. -/
lemma heckeSplit_transfer_compUpTo_normalized_of_heckePolyOp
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
    let d k i i' := heckeTransferQuotient p h l f r t i * signedHeckeTransferCoeff (R k) l.q i i'
    let c := normalizedHeckeTransferCoeff (j * (f * r * t)) total (convolvedHeckeTransferCoeff d r j)
    ∑ i ≤ r, c i • heckeSplit (ρ j) hl i (compUpTo Θ j φ) =
      (p : ℂ) ^ total • compUpTo Θ j (heckeSplit (ρ 0) hl r φ) := by
  intro d c
  refine heckeSplit_transfer_compUpTo_normalized ρ hl Θ d r (f * r * t) total
    (fun k v hv ↦ ?_) hφ j
  obtain ⟨h_spherical, h_polynomial⟩ := h_step k v hv
  exact ⟨h_spherical, heckeSplit_transfer_scaled_of_heckePolyOp hl (Θ k) v h_q h_f h_t
    (hR k) (h_rank k) (h_r k) h_polynomial⟩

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
    let d k i i' := heckeTransferQuotient p h l f r t i * signedHeckeTransferCoeff (R k) l.q i i'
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

end ThetaLift.SiegelWeil

namespace New.Data

variable {P : Parameters} {D : Data P} {ϑ : ClassField.TameChar D.E (D.M * D.N)}

open Fact Finset Real Polynomial SiegelWeil Gf Parameters Kernel

/-! ## Standard data -/

/-- At a marked prime `l` above a prime coprime to the level of the twist, the target maximal
compact group fixes the lift data of an admissible translate. -/
lemma liftKernel_omega_translateDatum_of_mem_maxCompactAt
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] (hQ : p.Coprime ϑ.normQ)
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) {l : FinPlace D.E} (hl : l ∈ Λ)
    {x : D.Translations}
    (hx : x ∈ Seesaw.weightedChainTranslations D.X (ϑ.normQ * D.N) (star (D.piM : 𝔸f D.E)))
    (j : ℕ)
    {b : Gf D.E (D.X (j + 1))}
    (hb : b ∈ maxCompactAt (D.X (j + 1)) l) :
    (D.liftKernel ϑ j).ω (1, b) (D.translateDatum x j) = D.translateDatum x j := by
  exact (D.liftKernel ϑ j).omega_eq_self_of_vacuum_of_mem_maxCompactAt
    (liftKernel_ω ..) (hΛ.isSplit hl) (hΛ.charUnramifiedAt_rankTwist hQ hl (j + 1) j)
    (D.translateDatum x j) (projOn_translateDatum_eq_self (ϑ := ϑ) hQ hΛ hl hx j) hb

variable {Ψ : D.Translations →₀ ℂ} {bound : ℝ}

/-- At a marked prime, the translates in the support of a weak chain datum are fixed by the
target maximal compact group. -/
lemma IsWeakChainDatum.liftKernel_omega_translateDatum_of_mem_maxCompactAt
    (H : IsWeakChainDatum ϑ Ψ bound) {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] (hQ : p.Coprime ϑ.normQ)
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) {l : FinPlace D.E} (hl : l ∈ Λ)
    {x : D.Translations} (hx : x ∈ Ψ.support) (j : ℕ) {b : Gf D.E (D.X (j + 1))}
    (hb : b ∈ maxCompactAt (D.X (j + 1)) l) :
    (D.liftKernel ϑ j).ω (1, b) (D.translateDatum x j) = D.translateDatum x j := by
  exact New.Data.liftKernel_omega_translateDatum_of_mem_maxCompactAt (ϑ := ϑ) hQ hΛ hl
    (H.support_subset x hx) j hb

/-- Let `Λ` be a marked set of primes of `E = D.E` above `p`, for the `p`-adic place `ιₚ : ℂ → ℂ_p`,
and let `l ∈ Λ`. For a character `ϑ` of `U(1)(𝔸)` of weight `0` with given tame part, let
`ν = D.chainChar ϑ e` be the character of lift `e` of the chain, the product of
`D.untwistedLiftChar e` and `ϑ ^ e`. The value of the base change `x ↦ ν(x/x̄)` at a uniformizer at
`l` is a `p`-adic unit, as the weights `D.liftWeight e τ` have the same sum over the places `τ` that
induce `l` and over those that induce `star l`. -/
lemma IsMarked.norm_baseChange_atUniformizer {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) {l : FinPlace D.E} (hl : l ∈ Λ)
    (ϑ : ClassField.TameChar D.E (D.M * D.N)) (e : ℕ) :
    ‖ιₚ ((D.chainChar ϑ e).baseChange.atUniformizer l)‖ = 1 := by
  classical
  refine ClassField.AutChar.HasWeight.norm_baseChange_atUniformizer_of_balanced
    (D.hasWeight_liftChar (ϑ := ϑ.pow e) (j := e)) l (hΛ.valuation_natCast_eq_exp_neg_one hl) ?_
  have h_balance := hΛ.sum_inducedPlace_sub_star_eq_zero e fun c w ↦ if w = l then -c else 0
  refine (Finset.sum_congr rfl fun τ _ ↦ ?_).trans h_balance
  by_cases h₁ : placeOfEmb (ιₚ.comp (Φ τ)) = l <;>
    by_cases h₂ : star (placeOfEmb (ιₚ.comp (Φ τ))) = l <;>
      simp [inducedPlace, h₁, h₂, hl, hΛ.isSplit hl]

/-- Signed transfer coefficient. -/
noncomputable def IsMarked.liftTransferCoeff {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) {l : FinPlace D.E} (hl : l ∈ Λ)
    (ϑ : ClassField.TameChar D.E (D.M * D.N)) (z e i j : ℕ) : embValRing :=
  let R := (ThetaLift.chainChar D.chiZero D.chiM D.gap ϑ (e + 1)).integralLiftHeckePolynomial
      l z (D.n e) (D.t + 1)
      (hΛ.norm_baseChange_atUniformizer hl ϑ (e + 1)).le
  signedHeckeTransferCoeff R l.q i j

/-- Coefficient at a nonsplit prime. -/
noncomputable def IsMarked.scaledLiftTransferCoeff {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) {l : FinPlace D.E} (hl : l ∈ Λ)
    (ϑ : ClassField.TameChar D.E (D.M * D.N)) (e i j : ℕ) : embValRing :=
  heckeTransferQuotient p (D.markedHalfDegree p) l D.f (Nat.clog p D.m) D.t i *
    hΛ.liftTransferCoeff hl ϑ (p ^ D.markedHalfDegree p) e i j

/-- Iterated transfer coefficients, convolved one stage at a time. -/
noncomputable def IsMarked.chainTransferCoeff {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) {l : FinPlace D.E} (hl : l ∈ Λ)
    (ϑ : ClassField.TameChar D.E (D.M * D.N)) : ℕ → ℕ → embValRing :=
  convolvedHeckeTransferCoeff (hΛ.scaledLiftTransferCoeff hl ϑ) (Nat.clog p D.m)

/-- The coefficient transferring the Hecke action through the first `j + 1` lifts. -/
noncomputable def IsMarked.heckeTransferCoeff {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) {l : FinPlace D.E} (hl : l ∈ Λ)
    (ϑ : ClassField.TameChar D.E (D.M * D.N)) (j i : ℕ) : ℂ :=
  normalizedHeckeTransferCoeff ((j + 1) * (D.f * Nat.clog p D.m * D.t))
    (D.transferExponent p) (hΛ.chainTransferCoeff hl ϑ (j + 1)) i

/-- The marked-prime transfer identity on the translates in the support of a weak chain datum. -/
lemma IsWeakChainDatum.heckeTransferCoeff_spec (H : IsWeakChainDatum ϑ Ψ bound) {p : ℕ} [hp : Fact p.Prime]
    [PadicPlace p] (hQ : p.Coprime ϑ.normQ) {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ)
    (l : FinPlace D.E) (hl : l ∈ Λ) (j : ℕ) :
    let c := hΛ.heckeTransferCoeff hl ϑ j
    (j < D.m → ∀ i : ℕ, c i ∈ embValRing) ∧
      ∀ x ∈ Ψ.support,
        ∀ φ ∈ sphericalAt (algFormRep (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) (D.lastEntry 0) (n := D.X 0)) l,
          ∑ i ≤ Nat.clog p D.m, c i •
              heckeSplit (algFormRep (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) (D.lastEntry (j + 1))) (hΛ.isSplit hl) i
                (chain (D.liftKernel ϑ) (D.translateDatum x) (j + 1) φ) =
            (p : ℂ) ^ D.transferExponent p • chain (D.liftKernel ϑ) (D.translateDatum x) (j + 1)
              (heckeSplit (algFormRep (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) (D.lastEntry 0)) (hΛ.isSplit hl)
                (Nat.clog p D.m) φ) := by
  let c := hΛ.chainTransferCoeff hl ϑ (j + 1)
  refine ⟨fun hj i ↦ ?_, fun x hx φ hφ ↦ ?_⟩
  · exact normalizedHeckeTransferCoeff_mem_embValRing
      (chainTransferExponent_le (Nat.succ_le_of_lt hj) (n := D.n D.m) le_add_self) c i
  · obtain ⟨h_q, h_f⟩ := hΛ.markedHalfDegree_spec hl
    have h_t : Nat.clog p D.m ≤ D.t :=
      D.nat_le_of_hasLogBound (A := D.ceilLogLifts p)
    have h_k : Nat.clog p D.m ≤ D.k :=
      D.nat_le_of_hasLogBound (A := D.ceilLogLifts p)
    have h_rank (i : ℕ) : Fintype.card (D.X (i + 1)) = Fintype.card (D.X i) + (D.t + 1) := by
      simpa only [card_X] using columnStageRank_succ D.k D.t i
    have h_even (i : ℕ) : Even (Fintype.card (D.X i)) := by grind [card_X, n_apply]
    have h_r (i : ℕ) : Nat.clog p D.m ≤ Fintype.card (D.X i) := by
      simpa only [card_X] using h_k.trans (le_columnStageRank D.k D.t i)
    let R (i : ℕ) :=
      (ThetaLift.chainChar D.chiZero D.chiM D.gap ϑ (i + 1)).integralLiftHeckePolynomial
        l (p ^ D.markedHalfDegree p) (Fintype.card (D.X i)) (D.t + 1)
        (hΛ.norm_baseChange_atUniformizer hl ϑ (i + 1)).le
    have h_coeff : hΛ.scaledLiftTransferCoeff hl ϑ = fun k i i' ↦
        heckeTransferQuotient p (D.markedHalfDegree p) l D.f (Nat.clog p D.m) D.t i *
          signedHeckeTransferCoeff (R k) l.q i i' := by
      funext k i i'
      simp only [R, card_X]
      rfl
    simpa only [IsMarked.heckeTransferCoeff, IsMarked.chainTransferCoeff, h_coeff, chain] using
      heckeSplit_transfer_compUpTo_normalized_of_vacuum
      (n := D.X) (weights := D.lastEntry)
      (D.liftKernel ϑ) (D.translateDatum x)
      (fun i ↦ ThetaLift.chainChar D.chiZero D.chiM D.gap ϑ (i + 1))
      (hΛ.isSplit hl) (D.transferExponent p) h_q h_f h_t h_rank h_even h_r
      (fun i ↦ liftKernel_ω ..)
      (fun i ↦ hΛ.charUnramifiedAt_rankTwist hQ hl (i + 1) i)
      (fun i ↦ hΛ.charUnramifiedAt_rankTwist hQ hl (i + 1) (i + 1))
      (fun i ↦ (hΛ.norm_baseChange_atUniformizer hl ϑ (i + 1)).le)
      (fun i ↦ projOn_translateDatum_eq_self (ϑ := ϑ) hQ hΛ hl (H.support_subset x hx) i)
      hφ (j + 1)

end New.Data

end
