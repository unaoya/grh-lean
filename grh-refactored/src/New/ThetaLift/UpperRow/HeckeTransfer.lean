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

namespace New.Data

variable {P : Parameters} {D : Data P} {ϑ : D.TameChar}
  {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] {Λ : Finset (FinPlace D.E)}

open Fact Finset Real Polynomial SiegelWeil Gf Parameters Kernel

/-! ## Hecke transfer along the chain of lifts -/

/-- Let `Λ` be a marked set of primes above a prime `p` coprime to the level of `ϑ`. At `l ∈ Λ` the
base change `x ↦ ν(x/x̄)` of the twist `ν = rankTwist` of the character of each lift of the chain,
by a power of the splitting character fixed by the rank, is unramified. -/
lemma IsMarked.charUnramifiedAt_rankTwist (hQ : p.Coprime ϑ.normQ)
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) {l : FinPlace D.E} (hl : l ∈ Λ) (j k : ℕ) :
    CharUnramifiedAt (rankTwist (D.chainChar ϑ j) (D.X k)).baseChange.finPart l := by
  have hl_split : star l ≠ l := hΛ.isSplit hl
  obtain ⟨h_level, h_piM, h_piMBar, h_N⟩ := hΛ.notMem_asIdeal hQ hl
  have h_notMem_Q : l ∉ ϑ.Q ∧ star l ∉ ϑ.Q :=
    not_or.1 fun h_mem ↦ h_level (D.normQ_mem_and_notMem_of_mem_Q ϑ h_mem).left
  -- The tame part is trivial at `l` and `star l`: they are neither chosen places nor in `ϑ.Q`.
  apply D.hasWeight_liftChar.hasWeight_rankTwist.charUnramifiedAt <;>
    simp_all [liftTamePart, IsChosen, TameChar.pow, ϑ.tamePart_eq_one]

/-- At a marked prime `l` above a prime coprime to the level of the twist, projection to the
vacuum fixes the lift data of an admissible translate. -/
lemma projOn_translateDatum_eq_self {p : ℕ}
    [hp : Fact p.Prime] [PadicPlace p] (hQ : p.Coprime ϑ.normQ) {Λ : Finset (FinPlace D.E)}
    (hΛ : D.IsMarked Λ) {l : FinPlace D.E} (hl : l ∈ Λ)
    {x : D.Translations} (hx : x ∈ D.admissibleTranslations (ϑ.normQ * D.N)) (j : ℕ) :
    Space.projOn (homX j) {l} (D.translateDatum x j).val = (D.translateDatum x j).val := by
  have hl_split : star l ≠ l := hΛ.isSplit hl
  obtain ⟨h_level, h_piM, h_piMBar, h_N⟩ := hΛ.notMem_asIdeal hQ hl
  -- It suffices that `l` and `star l` avoid the level, and that neither is a chosen place.
  rw [translateDatum, UnitaryGroups.Space.heisenbergFinPart_apply_coe]
  refine P.projOn_finHeisenbergOp_intVacuum_of_integral (D.homX j)
    (D.mem_integralAfter_of_mem_admissibleTranslations hx ?_)
  simp_all [star_eq_iff_star_eq, IsChosen, l.isPrime.mul_mem_iff_mem_or_mem]

/-- Let `Λ` be a marked set of primes of `E = D.E` above `p`, for the `p`-adic place `ιₚ : ℂ → ℂ_p`,
and let `l ∈ Λ`. For a character `ϑ` of `U(1)(𝔸)` of weight `0` with given tame part, let
`ν = D.chainChar ϑ e` be the character of lift `e` of the chain, the product of
`D.untwistedLiftChar e` and `ϑ ^ e`. The value of the base change `x ↦ ν(x/x̄)` at a uniformizer at
`l` is a `p`-adic unit, as the weights `D.liftWeight e τ` have the same sum over the places `τ` that
induce `l` and over those that induce `star l`. -/
lemma IsMarked.norm_baseChange_atUniformizer (hΛ : D.IsMarked Λ) {l : FinPlace D.E} (hl : l ∈ Λ)
    (ϑ : D.TameChar) (e : ℕ) :
    ‖ιₚ ((D.chainChar ϑ e).baseChange.atUniformizer l)‖ = 1 := by
  classical
  have hp_pos : (0 : ℝ) < p := mod_cast hp.out.pos
  -- As `p` is a uniformizer at `l`, the idele of the uniformizer has the norm of `p` at the
  -- embeddings that induce `l`, and norm `1` at the others.
  have h_unif (σ : D.E →+* ℂ_[p]) :
      ‖adeleExtension σ (locIdele l (uniformizer l)).val‖ =
        ‖adeleExtension (F := ℂ_[p]) σ (if placeOfEmb σ = l then p else 1)‖ := by
    split_ifs with h
    -- `↓` compares valuations before `simp` evaluates the right-hand side.
    · subst h
      simp [↓norm_adeleExtension_eq_iff, ← hΛ.valuation_natCast_eq_exp_neg_one hl,
        ← v_algebraMap_eq_valuation]
    · simp [h, ↓norm_adeleExtension_eq_iff]
  -- Write `w e τ` for the weight `D.liftWeight e τ` of lift `e` at the infinite place `τ`.
  -- The norm is `p` to the sum of `-w e τ` over the `τ` that induce `l` and of `w e τ` over those
  -- that induce `star l`, and this sum is `0` by the balance.
  set a : (𝔸f D.E)ˣ := locIdele l (uniformizer l)
  have h_balance := hΛ.sum_inducedPlace_sub_star_eq_zero e fun c w ↦ if w = l then -c else 0
  -- The base change at `l` is by definition the character at `a / star a`.
  change ‖ιₚ ((D.chainChar ϑ e).val (divStar (finIdeleIncl a)))‖ = 1
  have h_arch : ((divStar (finIdeleIncl a) : unitary (𝔸 D.E)) : 𝔸 D.E).fst = 1 :=
    (unitary _).one_mem.2
  rw [D.hasWeight_liftChar.norm_padic_eq_prod ιₚ _ h_arch, ← rpow_zero p, ← h_balance,
    rpow_sum_of_pos hp_pos]
  refine prod_congr rfl fun τ _ ↦ ?_
  -- At each `τ` compare the norm of `a / star a` with the corresponding power of `p`.
  change ‖adeleExtension (ιₚ.comp (Φ τ))
    ((a : 𝔸f D.E) * star ((a⁻¹ : (𝔸f D.E)ˣ) : 𝔸f D.E))‖ ^ _ = _
  rw [map_mul, adeleExtension_star, inducedPlace, ← placeOfEmb_comp_star, map_units_inv, norm_mul,
    norm_inv, h_unif, h_unif]
  split_ifs <;> simp_all [norm_p_eq_inv, NeZero.ne]

-- Keeps definitional checks from unfolding the finite sums.
/-- The transfer polynomial at a marked prime of norm `z ^ 2`. Its coefficients are integral
at the given `p`-adic place. -/
noncomputable def IsMarked.liftHeckePolynomial {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) {l : FinPlace D.E} (hl : l ∈ Λ)
    (ϑ : D.TameChar) (z e : ℕ) : embValRing[X] :=
  let χ : embValRing := ⟨(D.chainChar ϑ (e + 1)).baseChange.atUniformizer l,
    (hΛ.norm_baseChange_atUniformizer hl ϑ (e + 1)).le⟩
  ∏ k ∈ range (D.t + 1), (1 - C (l.q ^ k * z ^ D.n e * χ) * .X)

/-- The polynomial `R = liftHeckePolynomial` has constant term `1` and describes the action of
the Hecke polynomial on the spherical lift after rescaling the source argument by
`z ^ (D.t + 1)`. -/
lemma liftHeckePolynomial_spec {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] (hQ : p.Coprime ϑ.normQ)
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) {l : FinPlace D.E} (hl : l ∈ Λ)
    {z : ℕ} (hq : l.q = z ^ 2) (e : ℕ) :
    let R := hΛ.liftHeckePolynomial hl ϑ z e
    R.coeff 0 = 1 ∧ ∀ x ∈ D.admissibleTranslations (ϑ.normQ * D.N),
      ∀ φ ∈ sphericalAt (algFormRep D.columnCount (D.lastEntry e) (n := D.X e)) l,
        (D.liftKernel ϑ e).lift (D.translateDatum x e) φ ∈
          sphericalAt (algFormRep D.columnCount (D.lastEntry (e + 1))) l ∧
        ∀ U : ℂ, heckePolyOp (algFormRep D.columnCount (D.lastEntry (e + 1))) (hΛ.isSplit hl) U
            ((D.liftKernel ϑ e).lift (D.translateDatum x e) φ) =
          R.aeval U • (D.liftKernel ϑ e).lift (D.translateDatum x e)
            (heckePolyOp (algFormRep D.columnCount (D.lastEntry e)) (hΛ.isSplit hl)
              (z ^ (D.t + 1) * U) φ) := by
  have hz : (z : ℂ) ≠ 0 := fun hz ↦ by simpa [hq, Nat.cast_eq_zero.1 hz] using l.one_lt_q
  -- The value of the character of the lift at a uniformizer is integral.
  let χ : embValRing := ⟨_, (hΛ.norm_baseChange_atUniformizer hl ϑ (e + 1)).le⟩
  dsimp only [IsMarked.liftHeckePolynomial]
  refine ⟨by simp [coeff_zero_prod], fun x hx φ hφ ↦ ?_⟩
  have hk : Fintype.card (D.X (e + 1)) = Fintype.card (D.X e) + (D.t + 1) := by
    rw [card_X, card_X, n_succ]
  have h_unram (k : ℕ) :
      CharUnramifiedAt (rankTwist (D.chainChar ϑ (e + 1)) (D.X k)).baseChange.finPart l :=
    hΛ.charUnramifiedAt_rankTwist hQ hl (e + 1) k
  have h_vacuum : Space.projOn (homX e) {l} (D.translateDatum x e).val =
      (D.translateDatum x e).val :=
    projOn_translateDatum_eq_self (ϑ := ϑ) hQ hΛ hl hx e
  have h_equivariant (g : Gf D.E (D.X e)) (g' : Gf D.E (D.X (e + 1))) (v : D.FormX e) :
      algFormRep D.columnCount (D.lastEntry (e + 1)) g'
          ((D.liftKernel ϑ e).lift (D.translateDatum x e) v) =
        (D.liftKernel ϑ e).lift ((D.liftKernel ϑ e).ω (g, g') (D.translateDatum x e))
          (algFormRep D.columnCount (D.lastEntry e) g v) :=
    ((D.liftKernel ϑ e).lift_equivariant g g' (D.translateDatum x e) v).symm
  obtain ⟨h_sph, h_lift⟩ :=
    hecke_transfer_of_pairing hk (h_unram e) (h_unram (e + 1)) (hΛ.isSplit hl) h_vacuum
      (D.liftKernel ϑ e).lift (D.translateDatum x e).property
      (fun g g' v ↦ ⟨_, rfl, h_equivariant g g' v⟩) hφ
  refine ⟨h_sph, fun U ↦ (h_lift U).trans ?_⟩
  -- The ranks are even, so both characters are the base change of the character of the lift.
  have h_frob (i : ℕ) : (rankTwist (D.chainChar ϑ (e + 1)) (D.X i)).frobValue (D.X i) l =
      z ^ D.n i * χ := by
    simp [hq, AutChar.frobValue, ↓spaceChar_rankTwist, ↓card_X, χ,
      mul_comm]
  have hχ : (χ : ℂ) ≠ 0 := by simp [χ]
  have h_scale : (l.q : ℂ) ^ (D.t + 1) * (z ^ D.n e * χ) / (z ^ D.n (e + 1) * χ) =
      z ^ (D.t + 1) := by
    simp only [hq, n_succ, Nat.cast_pow]
    field
  rw [h_frob, h_frob, h_scale]
  simp [qPochhammer, map_prod, mul_assoc, χ]

/-- The Hecke polynomial at the split place `l` (`l` differs from `star l`), applied at `s * U` to a
form `φ` on `X_e`, equals `∑ i ≤ D.n e, U ^ i • ((-s) ^ i * l.q ^ (i choose 2)) • T_{l,i} φ`. Here
`T_{l,i}` is `heckeSplit`, and this is the expansion in powers of `U`. -/
lemma heckePolyOp_mul_apply {l : FinPlace D.E} (hl_split : star l ≠ l) (e : ℕ) (s U : ℂ)
    (φ : D.FormX e) :
    heckePolyOp (algFormRep D.columnCount (D.lastEntry e)) hl_split (s * U) φ =
      ∑ i ∈ range (D.n e + 1), U ^ i • ((-s) ^ i * l.q ^ i.choose 2) •
        heckeSplit (algFormRep D.columnCount (D.lastEntry e)) hl_split i φ := by
  simp only [heckePolyOp, heckePolyEval, card_X, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_smul, ← neg_mul, mul_pow, mul_comm (U ^ _), mul_right_comm]

/-- Coefficient of the inverse Hecke series times a monomial. -/
noncomputable def heckeInverseCoeff (R : embValRing[X]) (i j : ℕ) : embValRing :=
  PowerSeries.coeff i ((R : PowerSeries embValRing).invOfUnit 1 * .X ^ j)

/-- Signed transfer coefficient. -/
noncomputable def IsMarked.liftTransferCoeff {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) {l : FinPlace D.E} (hl : l ∈ Λ)
    (ϑ : D.TameChar) (z e i j : ℕ) : embValRing :=
  (-1) ^ i * (heckeInverseCoeff (hΛ.liftHeckePolynomial hl ϑ z e) i j *
    ((-1) ^ j * l.q ^ j.choose 2))

/-- Transfer of `T_i` through one lift with admissible translation data at a marked prime of norm
`z ^ 2`. On spherical forms, for `i ≤ D.n e`, the factor `z ^ ((D.t + 1) * i) * l.q ^ i.choose 2`
makes the moved operator a combination of the `T_{i'}` for `i' ≤ i` with `p`-integral coefficients. -/
lemma liftTransferCoeff_spec {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] (hQ : p.Coprime ϑ.normQ)
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) {l : FinPlace D.E} (hl : l ∈ Λ)
    {z : ℕ} (hq : l.q = z ^ 2) (e : ℕ) :
    let c := hΛ.liftTransferCoeff hl ϑ z e
    ∀ x ∈ D.admissibleTranslations (ϑ.normQ * D.N),
      ∀ φ ∈ sphericalAt (algFormRep D.columnCount (D.lastEntry e) (n := D.X e)) l,
        (D.liftKernel ϑ e).lift (D.translateDatum x e) φ ∈
          sphericalAt (algFormRep D.columnCount (D.lastEntry (e + 1))) l ∧
        ∀ i ≤ D.n e,
          ∑ i' ≤ i, (c i i' : ℂ) •
              heckeSplit (algFormRep D.columnCount (D.lastEntry (e + 1))) (hΛ.isSplit hl) i'
                ((D.liftKernel ϑ e).lift (D.translateDatum x e) φ) =
            (z ^ ((D.t + 1) * i) * l.q ^ i.choose 2 : ℂ) •
              (D.liftKernel ϑ e).lift (D.translateDatum x e)
                (heckeSplit (algFormRep D.columnCount (D.lastEntry e)) (hΛ.isSplit hl) i φ) := by
  -- Divide the identity for the Hecke polynomial by `R` in power series and compare the
  -- coefficients of degree `i`.
  have spec := liftHeckePolynomial_spec (ϑ := ϑ) hQ hΛ hl hq e
  set R := hΛ.liftHeckePolynomial hl ϑ z e
  obtain ⟨hR, h_transfer⟩ := spec
  -- `b i i'` is the coefficient of degree `i` of `R⁻¹ X ^ i'`. In `c` it is multiplied by the
  -- factor of `T_{i'}` in the Hecke polynomial and by the sign of that of `T_i` on the other side.
  let b := heckeInverseCoeff R
  let c := hΛ.liftTransferCoeff hl ϑ z e
  dsimp only
  intro x hx φ hφ
  obtain ⟨h_sph, h_lift⟩ := h_transfer x hx φ hφ
  refine ⟨h_sph, fun i hi ↦ ?_⟩
  let Θ : D.FormX e →ₗ[ℂ] D.FormX (e + 1) := (D.liftKernel ϑ e).lift (D.translateDatum x e)
  let T (k i : ℕ) : Module.End ℂ (D.FormX k) :=
    heckeSplit (algFormRep D.columnCount (D.lastEntry k)) (hΛ.isSplit hl) i
  let s : ℂ := z ^ (D.t + 1)
  have h_poly (U : ℂ) :
      ∑ i' ∈ range (D.n (e + 1) + 1),
          U ^ i' • ((-1) ^ i' * l.q ^ i'.choose 2 : ℂ) • T (e + 1) i' (Θ φ) =
        R.aeval U • ∑ i' ∈ range (D.n e + 1),
          U ^ i' • ((-s) ^ i' * l.q ^ i'.choose 2 : ℂ) • Θ (T e i' φ) := by
    rw [← heckePolyOp_mul_apply (hΛ.isSplit hl) (e + 1) 1 U, one_mul, h_lift U, heckePolyOp_mul_apply]
    simp only [map_sum, map_smul, Θ, T, s]
  have h_coeff :
      ∑ i' ∈ range (D.n (e + 1) + 1),
          (b i i' : ℂ) • ((-1) ^ i' * l.q ^ i'.choose 2 : ℂ) • T (e + 1) i' (Θ φ) =
        ((-s) ^ i * l.q ^ i.choose 2 : ℂ) • Θ (T e i φ) :=
    sum_coeff_invOfUnit_smul_eq hR (mem_range_succ_iff.2 hi) h_poly
  -- Only the `i' ≤ i` contribute to the coefficient of degree `i`.
  have h_subset : Iic i ⊆ range (D.n (e + 1) + 1) := fun i' hi' ↦
    mem_range_succ_iff.2 ((mem_Iic.1 hi').trans (hi.trans (D.n_mono e.le_succ)))
  rw [← sum_subset h_subset fun i' _ hi' ↦ by
    simp [b, heckeInverseCoeff, PowerSeries.coeff_mul_X_pow', mem_Iic.not.1 hi']] at h_coeff
  calc ∑ i' ≤ i, (c i i' : ℂ) • T (e + 1) i' (Θ φ)
      = ((-1) ^ i : ℂ) • ((-s) ^ i * l.q ^ i.choose 2 : ℂ) • Θ (T e i φ) := by
        simp [← h_coeff, smul_sum, c, b, R, IsMarked.liftTransferCoeff, smul_smul]
    _ = (z ^ ((D.t + 1) * i) * l.q ^ i.choose 2 : ℂ) • Θ (T e i φ) := by
        rw [smul_smul, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, pow_mul]

omit hp in
/-- Let `p` be a natural number, `f = D.f` the number of infinite places of `D.E`, and `t = D.t`,
where the rank grows by `t + 1` at each lift. Put `z = p ^ h` and `q = z ^ 2` with `2 h ≤ f`. For
`i ≤ r ≤ t` the number `z ^ ((t + 1) i) * q ^ i.choose 2 = p ^ (h i (t + i))` divides
`p ^ (f r t)`. -/
lemma pow_mul_pow_choose_two_dvd {h i r : ℕ} (h_le_f : 2 * h ≤ D.f) (hi : i ≤ r) (hr : r ≤ D.t) :
    (p ^ h) ^ ((D.t + 1) * i) * ((p ^ h) ^ 2) ^ i.choose 2 ∣ p ^ (D.f * r * D.t) := by
  have h_choose : i + 2 * i.choose 2 = i * i := by
    induction i <;> grind [Nat.choose_one_right]
  have h_power : (p ^ h) ^ ((D.t + 1) * i) * ((p ^ h) ^ 2) ^ i.choose 2 =
      p ^ (h * (D.t * i + i * i)) := by
    rw [← h_choose]
    ring
  rw [h_power]
  refine pow_dvd_pow p ?_
  have h_i_le_t : i ≤ D.t := hi.trans hr
  calc h * (D.t * i + i * i) ≤ h * (D.t * r + D.t * r) := by gcongr
    _ = 2 * h * r * D.t := by ring
    _ ≤ D.f * r * D.t := by gcongr

/-- The local factor in the coefficient of the Hecke polynomial. -/
noncomputable def heckeTransferDenominator (p : ℕ) (l : FinPlace D.E) (i : ℕ) : ℕ :=
  (p ^ D.markedHalfDegree p) ^ ((D.t + 1) * i) * l.q ^ i.choose 2

/-- Multiplier clearing the local power in a lift. -/
noncomputable def heckeTransferQuotient (p : ℕ) (l : FinPlace D.E) (i : ℕ) : ℕ :=
  p ^ (D.f * D.ceilLogLifts p * D.t) / D.heckeTransferDenominator p l i

/-- Coefficient at a nonsplit prime. -/
noncomputable def IsMarked.scaledLiftTransferCoeff {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) {l : FinPlace D.E} (hl : l ∈ Λ)
    (ϑ : D.TameChar) (e i j : ℕ) : embValRing :=
  D.heckeTransferQuotient p l i * hΛ.liftTransferCoeff hl ϑ (p ^ D.markedHalfDegree p) e i j

/-- Transfer of the first `D.ceilLogLifts p` Hecke operators through one lift. The uniform
factor `p ^ (D.f * D.ceilLogLifts p * D.t)` gives integral coefficients on spherical forms. -/
lemma scaledLiftTransferCoeff_spec {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] (hQ : p.Coprime ϑ.normQ)
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) {l : FinPlace D.E} (hl : l ∈ Λ)
    (e : ℕ) :
    let c := hΛ.scaledLiftTransferCoeff hl ϑ e
    ∀ x ∈ D.admissibleTranslations (ϑ.normQ * D.N),
      ∀ φ ∈ sphericalAt (algFormRep D.columnCount (D.lastEntry e) (n := D.X e)) l,
        (D.liftKernel ϑ e).lift (D.translateDatum x e) φ ∈
          sphericalAt (algFormRep D.columnCount (D.lastEntry (e + 1))) l ∧
        ∀ i ≤ D.ceilLogLifts p,
          ∑ i' ≤ i, (c i i' : ℂ) •
              heckeSplit (algFormRep D.columnCount (D.lastEntry (e + 1))) (hΛ.isSplit hl) i'
                ((D.liftKernel ϑ e).lift (D.translateDatum x e) φ) =
            (p : ℂ) ^ (D.f * D.ceilLogLifts p * D.t) •
              (D.liftKernel ϑ e).lift (D.translateDatum x e)
                (heckeSplit (algFormRep D.columnCount (D.lastEntry e)) (hΛ.isSplit hl) i φ) := by
  -- Multiply the identity for one lift by the missing power of `p`.
  let halfDeg := D.markedHalfDegree p
  obtain ⟨hq, h_le_f⟩ := hΛ.markedHalfDegree_spec hl
  let c := hΛ.liftTransferCoeff hl ϑ (p ^ halfDeg) e
  have h_transfer := liftTransferCoeff_spec (ϑ := ϑ) hQ hΛ hl hq e
  have h_le_t : D.ceilLogLifts p ≤ D.t := D.nat_le_of_hasLogBound
  have h_le_k : D.ceilLogLifts p ≤ D.k := D.nat_le_of_hasLogBound
  let factor := D.heckeTransferDenominator p l
  let a := D.heckeTransferQuotient p l
  have ha (i : ℕ) (hi : i ≤ D.ceilLogLifts p) :
      p ^ (D.f * D.ceilLogLifts p * D.t) = a i * factor i := by
    apply (Nat.div_mul_cancel _).symm
    simpa [factor, heckeTransferDenominator, hq] using pow_mul_pow_choose_two_dvd (p := p) h_le_f hi h_le_t
  change ∀ x ∈ D.admissibleTranslations (ϑ.normQ * D.N),
    ∀ φ ∈ _, _ ∧ ∀ i ≤ _, ∑ i' ≤ i, (↑(a i * c i i' : embValRing) : ℂ) • _ = _
  intro x hx φ hφ
  obtain ⟨h_sph, h_lift⟩ := h_transfer x hx φ hφ
  refine ⟨h_sph, fun i hi ↦ ?_⟩
  have h_power : (p : ℂ) ^ (D.f * D.ceilLogLifts p * D.t) =
      a i * ((p ^ halfDeg : ℕ) ^ ((D.t + 1) * i) * l.q ^ i.choose 2) := by
    exact_mod_cast ha i hi
  rw [h_power, mul_smul, ← h_lift i (hi.trans (h_le_k.trans (D.k_le_n e))), smul_sum]
  simp [mul_smul, c, halfDeg]

/-- Iterated transfer coefficients, convolved one stage at a time. -/
noncomputable def IsMarked.chainTransferCoeff {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) {l : FinPlace D.E} (hl : l ∈ Λ)
    (ϑ : D.TameChar) : ℕ → ℕ → embValRing
  | 0 => Pi.single (D.ceilLogLifts p) 1
  | e + 1 => fun j ↦ ∑ i ∈ Icc j (D.ceilLogLifts p),
      hΛ.chainTransferCoeff hl ϑ e i * hΛ.scaledLiftTransferCoeff hl ϑ e i j

/-- Transfer through the first `e` lifts with admissible translation data. The coefficients
are the convolution of the single-lift coefficients, and the factor is
`p ^ (e * (D.f * D.ceilLogLifts p * D.t))`. -/
lemma chainTransferCoeff_spec {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] (hQ : p.Coprime ϑ.normQ)
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) {l : FinPlace D.E} (hl : l ∈ Λ)
    (e : ℕ) :
    let c := hΛ.chainTransferCoeff hl ϑ e
    ∀ x ∈ D.admissibleTranslations (ϑ.normQ * D.N),
      ∀ φ ∈ sphericalAt (algFormRep D.columnCount (D.lastEntry 0) (n := D.X 0)) l,
        chain (D.liftKernel ϑ) (D.translateDatum x) e φ ∈
          sphericalAt (algFormRep D.columnCount (D.lastEntry e)) l ∧
        ∑ i ≤ D.ceilLogLifts p, (c i : ℂ) •
            heckeSplit (algFormRep D.columnCount (D.lastEntry e)) (hΛ.isSplit hl) i
              (chain (D.liftKernel ϑ) (D.translateDatum x) e φ) =
          (p : ℂ) ^ (e * (D.f * D.ceilLogLifts p * D.t)) •
            chain (D.liftKernel ϑ) (D.translateDatum x) e
              (heckeSplit (algFormRep D.columnCount (D.lastEntry 0)) (hΛ.isSplit hl)
                (D.ceilLogLifts p) φ) := by
  dsimp only
  set r : ℕ := D.ceilLogLifts p
  induction e with
  | zero =>
    intro x _ φ hφ
    refine ⟨hφ, ?_⟩
    simp only [IsMarked.chainTransferCoeff]
    simp [r, chain, compUpTo, Pi.single_apply, apply_ite]
  | succ e ih =>
    -- Apply the next lift `Θ` to the identity for `e` lifts, multiply by `p ^ (f r t)`, and move
    -- each `T_i` through `Θ`.
    let c := hΛ.chainTransferCoeff hl ϑ e
    have h_chain := ih
    let d := hΛ.scaledLiftTransferCoeff hl ϑ e
    have h_lift := scaledLiftTransferCoeff_spec (ϑ := ϑ) hQ hΛ hl e
    intro x hx φ hφ
    obtain ⟨h_sph, h_chain⟩ := h_chain x hx φ hφ
    obtain ⟨h_sph', h_lift⟩ := h_lift x hx _ h_sph
    refine ⟨h_sph', ?_⟩
    let Θ : D.FormX e →ₗ[ℂ] D.FormX (e + 1) := (D.liftKernel ϑ e).lift (D.translateDatum x e)
    let F : D.FormX 0 →ₗ[ℂ] D.FormX e := chain (D.liftKernel ϑ) (D.translateDatum x) e
    let T (j i : ℕ) : Module.End ℂ (D.FormX j) :=
      heckeSplit (algFormRep D.columnCount (D.lastEntry j)) (hΛ.isSplit hl) i
    -- By definition, the chain of `e + 1` lifts is `Θ` after `F`.
    calc ∑ i' ≤ r, ((∑ i ∈ Icc i' r, c i * d i i' : embValRing) : ℂ) • T (e + 1) i' (Θ (F φ))
        = ∑ i ≤ r, (c i : ℂ) • ∑ i' ≤ i, (d i i' : ℂ) • T (e + 1) i' (Θ (F φ)) := by
          simp only [smul_sum, smul_smul]
          rw [sum_comm' (t' := Iic r) (s' := fun i' ↦ Icc i' r) (by simp; omega)]
          simp [sum_smul]
      _ = (p : ℂ) ^ (D.f * r * D.t) • Θ (∑ i ≤ r, (c i : ℂ) • T e i (F φ)) := by
          rw [map_sum, smul_sum]
          refine sum_congr rfl fun i hi ↦ ?_
          rw [h_lift i (mem_Iic.1 hi), map_smul, smul_comm]
      _ = (p : ℂ) ^ ((e + 1) * (D.f * r * D.t)) • Θ (F (T 0 r φ)) := by
          rw [h_chain, map_smul, smul_smul, ← pow_add, Nat.succ_mul, add_comm (e * _)]

omit hp in
/-- With `𝔯 = D.ceilLogLifts p`, the exponent `j f 𝔯 t` of the power of `p` needed for `j ≤ m` lifts
is at most `D.transferExponent p = 𝔯 f (n_m + 𝔯)`, as `m t ≤ n_m`. -/
lemma mul_le_transferExponent {j : ℕ} (hj : j ≤ D.m) :
    j * (D.f * D.ceilLogLifts p * D.t) ≤ D.transferExponent p := by
  have h_rank : j * D.t ≤ D.n D.m := (Nat.mul_le_mul hj D.t.le_succ).trans le_add_self
  calc j * (D.f * D.ceilLogLifts p * D.t) = D.ceilLogLifts p * D.f * (j * D.t) := by ring
    _ ≤ D.transferExponent p := Nat.mul_le_mul_left _ (h_rank.trans le_self_add)

/-- At a marked prime `l` above a prime coprime to the level of the twist, the target maximal
compact group fixes the lift data of an admissible translate. -/
lemma liftKernel_omega_translateDatum_of_mem_maxCompactAt
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] (hQ : p.Coprime ϑ.normQ)
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) {l : FinPlace D.E} (hl : l ∈ Λ)
    {x : D.Translations} (hx : x ∈ D.admissibleTranslations (ϑ.normQ * D.N)) (j : ℕ)
    {b : Gf D.E (D.X (j + 1))}
    (hb : b ∈ maxCompactAt (D.X (j + 1)) l) :
    (D.liftKernel ϑ j).ω (1, b) (D.translateDatum x j) = D.translateDatum x j := by
  -- The datum is the vacuum at `l`, so `b` acts by a character of its determinant. The scalar is
  -- `1`, as this character is unramified at `l`.
  have h_unram :
      CharUnramifiedAt (rankTwist (D.chainChar ϑ (j + 1)) (D.X j)).baseChange.finPart l :=
    hΛ.charUnramifiedAt_rankTwist hQ hl (j + 1) j
  refine Subtype.ext ?_
  rw [liftKernel_ω]
  refine (pairWeil_eq_smul_of_projOn_eq {l}
    (projOn_translateDatum_eq_self (ϑ := ϑ) hQ hΛ hl hx j) (one_mem _) hb).trans ?_
  simp [h_unram.det_maxCompactAt_eq_one (hΛ.isSplit hl) hb, Prod.mk_one_one]

/-- The coefficient transferring the Hecke action through the first `j + 1` lifts. -/
noncomputable def IsMarked.heckeTransferCoeff {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) {l : FinPlace D.E} (hl : l ∈ Λ)
    (ϑ : D.TameChar) (j i : ℕ) : ℂ :=
  (p : ℂ) ^ ((D.transferExponent p : ℤ) - ((j + 1) * (D.f * D.ceilLogLifts p * D.t) : ℕ)) *
    hΛ.chainTransferCoeff hl ϑ (j + 1) i

/-- Transfer of the Hecke operator of the double coset of `diag(ϖ 1_𝔯, 1)` at a marked prime
`l` through the first `j + 1` lifts. On forms spherical at `l`, the transfer coefficients give
the identity for every admissible translate, with the factor `p ^ D.transferExponent p`.
The coefficients are `p`-integral when `j < D.m`. -/
lemma heckeTransferCoeff_spec {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (hQ : p.Coprime ϑ.normQ) {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ)
    (l : FinPlace D.E) (hl : l ∈ Λ) (j : ℕ) :
    let c := hΛ.heckeTransferCoeff hl ϑ j
    (j < D.m → ∀ i : ℕ, c i ∈ embValRing) ∧
      ∀ x ∈ D.admissibleTranslations (ϑ.normQ * D.N),
        ∀ φ ∈ sphericalAt (algFormRep D.columnCount (D.lastEntry 0) (n := D.X 0)) l,
          ∑ i ≤ D.ceilLogLifts p, c i •
              heckeSplit (algFormRep D.columnCount (D.lastEntry (j + 1))) (hΛ.isSplit hl) i
                (chain (D.liftKernel ϑ) (D.translateDatum x) (j + 1) φ) =
            (p : ℂ) ^ D.transferExponent p • chain (D.liftKernel ϑ) (D.translateDatum x) (j + 1)
              (heckeSplit (algFormRep D.columnCount (D.lastEntry 0)) (hΛ.isSplit hl)
                (D.ceilLogLifts p) φ) := by
  -- Multiply the identity for the chain by the missing power of `p`. Its exponent is taken in `ℤ`;
  -- it is nonnegative, and the power integral, if `j < m`.
  let c := hΛ.chainTransferCoeff hl ϑ (j + 1)
  have h_chain := chainTransferCoeff_spec (ϑ := ϑ) hQ hΛ hl (j + 1)
  set u : ℕ := (j + 1) * (D.f * D.ceilLogLifts p * D.t)
  change (j < D.m → ∀ i, (p : ℂ) ^ (D.transferExponent p - u : ℤ) * c i ∈ embValRing) ∧ _
  refine ⟨fun hj i ↦ ?_, fun x hx φ hφ ↦ ?_⟩
  · rw [← Nat.cast_sub (mul_le_transferExponent hj), zpow_natCast]
    exact mul_mem (pow_mem (natCast_mem _ p) _) (c i).property
  · obtain ⟨-, h_chain⟩ := h_chain x hx φ hφ
    have h_power : (p : ℂ) ^ D.transferExponent p = p ^ (D.transferExponent p - u : ℤ) * p ^ u := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (NeZero.ne _), sub_add_cancel]
    simp [IsMarked.heckeTransferCoeff, h_power, mul_smul, ← h_chain, smul_sum, u]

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

/-- The marked-prime transfer identity on the translates in the support of a weak chain datum. -/
lemma IsWeakChainDatum.heckeTransferCoeff_spec (H : IsWeakChainDatum ϑ Ψ bound) {p : ℕ} [hp : Fact p.Prime]
    [PadicPlace p] (hQ : p.Coprime ϑ.normQ) {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ)
    (l : FinPlace D.E) (hl : l ∈ Λ) (j : ℕ) :
    let c := hΛ.heckeTransferCoeff hl ϑ j
    (j < D.m → ∀ i : ℕ, c i ∈ embValRing) ∧
      ∀ x ∈ Ψ.support,
        ∀ φ ∈ sphericalAt (algFormRep D.columnCount (D.lastEntry 0) (n := D.X 0)) l,
          ∑ i ≤ D.ceilLogLifts p, c i •
              heckeSplit (algFormRep D.columnCount (D.lastEntry (j + 1))) (hΛ.isSplit hl) i
                (chain (D.liftKernel ϑ) (D.translateDatum x) (j + 1) φ) =
            (p : ℂ) ^ D.transferExponent p • chain (D.liftKernel ϑ) (D.translateDatum x) (j + 1)
              (heckeSplit (algFormRep D.columnCount (D.lastEntry 0)) (hΛ.isSplit hl)
                (D.ceilLogLifts p) φ) := by
  obtain ⟨h_integral, h_transfer⟩ := New.Data.heckeTransferCoeff_spec (ϑ := ϑ) hQ hΛ l hl j
  exact ⟨h_integral, fun x hx ↦ h_transfer x (H.support_subset x hx)⟩

end New.Data

end
