module

public import New.Exchange.EqualRankPeriod.NormalizedPeriod
public import New.NumberTheory.Twist.SpaceCharacters

/-!
# Exchange of theta integrals for matched functions and for data modulo an ideal

The exchange identity compares the theta integrals to U(W) from two spaces of complementary ranks.
For matched functions at the ramified places of a tame character, it holds with a constant whose
absolute value is expressed, up to a factor free of the character, through L-values and the ratio
`New.Exchange.normalizedEqualRankPeriod`. This ratio is the squared absolute value of the theta integral
in equal rank, divided by the product of L-values `L_*` at half the rank of the space. For a
suitable Schwartz vector it is a nonzero constant that does not depend on the character. Together
these give the exchange theorem for finite data given by functions on matrices over `O_E / 𝔪`.

## Main definitions and results

* `New.Exchange.exchange_of_matches`: the exchange identity, with the constant measured by
  `New.Exchange.lValueProdInt` and `New.Exchange.normalizedEqualRankPeriod`.
* `New.Exchange.exists_normalizedEqualRankPeriod_eq_const`: the value of that ratio on `H ⊕ W`, for `W` of
  rank `2 k + 2 q` with `q` negative signs and `k ≤ μ`.
* `New.Exchange.exchange_identity`: the exchange theorem for matched finite data and all compatible splitting characters.

Notions from other files:
* `New.PairFock E s t` is the Fock space of real data for a pair of spaces with signs `s`, `t`. A
  vector is a Schwartz vector (`New.Exchange.IsSchwartzVector`) if all its moments `fockMoment N v`
  are finite.
* `New.Exchange.thetaIntegral S T a b f` is the function g ↦ ∫ θ^{S,T}_{a,b}(f)(g,h) dh on U(S), the
  integral of the theta kernel `New.pairTheta` over [U(T)]. `New.Exchange.ramifiedThetaIntegral` and
  `New.Exchange.conjugateRamifiedThetaIntegral` are its cases for a datum v ⊗ Φ: Φ is read at the ramified places of a
  tame character, or Φ of the transpose is read at their conjugates.
* `New.Exchange.SplitTameChar.semilocalChar` is the character t ↦ ν(t/t̄) of ∏_{w∈S} E_w, t read as
  an idele supported on S, extended by 0 to non-invertible elements.
* `New.Exchange.lValueProd` is the number `L_*(e)` = (∏_{w ∈ S} Nw)^(e²) · ∏_{z=1}^{e}
  |L^S(z, ν)|²; `New.Exchange.lValueProdInt` extends it to integers by `L_*(-e) = L_*(e)⁻¹`.
* `υ` is the splitting character of the Weil data, `upsilonU1` its restriction to the norm-one
  ideles, and `rankTwist a n` is the character `a υ ^ ⌊|n| / 2⌋` of [U(1)].
* `AreMatched O σ χ Φ Ψ` says that `Φ` and `Ψ` are supported on the last rows of `k⁻¹` and the first
  columns of `k`, for `k` invertible over `O` and split by `σ`, and differ there by `χ (det k)`.
* `stdRowDatum σ χ z` and `stdColDatum χ z` are the standard functions of an integral matrix `z`:
  they send `x` to `χ⁻¹` of the determinant of `z` stacked on `x`, respectively of `z * x`, and to
  zero where this is not defined over the integers.
* `localDatum S T v Φ r` is the vector with real part `v`, the function `Φ` at the places that `r`
  reads, and the vacuum elsewhere; `modDatum S T 𝔪 Φ v` is the same for a function `Φ` modulo `𝔪`.

## Relation to the literature

Let V and V' be hermitian spaces of type `New.Space` over a CM field with `New.WeilData` whose ranks
and negative signs add up to those of W, which has q negative signs, with 2q + 2 ≤ rk W and rk
V − rk V' = 2e ≥ 0, and let the weights μ satisfy rk W ≤ 2μ + 2q. Then theta integrals over U(V) and
U(V') agree on matched ramified data up to a nonzero constant c, so theta lifts can be exchanged.
Only |c|² is given, up to an uncomputed factor: it is sized by the conductor and the Hecke L-values
at 1,…,e. Equal theta lifts of characters of complementary groups are known for trivial characters
(Siegel–Weil) and for O(3), O(1) to Mp(2). Related work: Snitz, Theta correspondence of automorphic
characters, J. Number Theory 122 (2007), arXiv math/0509486; Erez, Morphisms of global theta lifts
of non-trivial automorphic characters of orthogonal groups, arXiv 2401.13469, 2024; Gan–Qiu–Takeda,
The regularized Siegel–Weil formula (second term identity) and the Rallis inner product formula,
2014.
-/

@[expose] public section

noncomputable section

namespace New.Exchange

section ExchangeTheorem

open RingHom Fintype Rows Modulus IsLinearMap

variable {E : Type} [Field E] [CMType E] [WeilData E] {n a b : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] {s : n → ℤˣ} {t : a → ℤˣ} {t' : b → ℤˣ}
  (W : Space E n s) (V : Space E a t) (V' : Space E b t')

/-- Extend the integral components at the ramified places by zero. -/
def matchedIntegralSection {μ : NumberField.InfinitePlace E → ℤ} (𝔠 : SplitTameChar E μ)
    (y : SemilocalField.O (F := LocProd 𝔠.ramifiedPlaces)) : Ô E :=
  ⟨adeleOfLocal 𝔠.ramifiedPlaces y, by
    simpa only [← adeleOfLocal_evalPlaces, evalPlaces_adeleOfLocal] using
      (𝔠.readsAt.mem_iff (adeleOfLocal 𝔠.ramifiedPlaces y)).1
        (by simpa only [evalPlaces_adeleOfLocal] using y.prop)⟩

/-- Reduce the integral local data by inserting the components in the finite adeles. -/
def matchedLocalReduction {μ : NumberField.InfinitePlace E → ℤ}
    (𝔪 : Modulus E) (𝔠 : SplitTameChar E μ)
    (h_ramified : (𝔠.ramifiedPlaces : Set (FinPlace E)) = 𝔪.places) :
    SemilocalField.O (F := LocProd 𝔠.ramifiedPlaces) →+* 𝔪.ResidueRing :=
  let ev : Ô E →+* SemilocalField.O := (evalPlaces 𝔠.ramifiedPlaces).restrict _ _ evalPlaces_mem_O
  ev.liftOfRightInverse (matchedIntegralSection 𝔠)
    (fun y ↦ Subtype.ext (by
      change evalPlaces 𝔠.ramifiedPlaces (adeleOfLocal 𝔠.ramifiedPlaces y.val) = y.val
      exact evalPlaces_adeleOfLocal 𝔠.ramifiedPlaces y.val))
    ⟨𝔪.reduction, fun y hy ↦ by
      rw [mem_ker, ← map_zero 𝔪.reduction]
      exact 𝔪.reduction_congr fun w hw ↦
        congrFun (congrArg Subtype.val hy) ⟨w, h_ramified.ge hw⟩⟩

/-- Let `W`, `V`, `V'` be spaces with coordinates indexed by `n`, `a`, `b`, split by
`σ : b ⊕ a ≃ n`, and let the tame character `𝔠` be ramified exactly at the primes of the modulus
`𝔪`. Let `Φ`, `Ψ` be matched functions over `O_E / 𝔪` for the product `χ` of the residue characters
of `𝔠`: `Φ` is supported on the last rows of `k⁻¹` and `Ψ` on the first columns of `k` (split by
`σ`), for `k` in `GL_n(O_E / 𝔪)` (the subring `⊤`), and there `Φ = χ (det k) * Ψ`. Then there are
functions `Φ'`, `Ψ'` on matrices over the completions at these primes, matched over the local
integers `SemilocalField.O` for `𝔠.semilocalChar`, with `Ψ'` locally constant, that give the same
adelic data as `Φ` for `(W, V)` and `Ψ` for `(V', W)`, whatever the real vector. -/
lemma matchedLocalReduction_spec (σ : b ⊕ a ≃ n) {μ : NumberField.InfinitePlace E → ℤ}
    (𝔪 : Modulus E) (𝔠 : SplitTameChar E μ)
    (h_ramified : (𝔠.ramifiedPlaces : Set (FinPlace E)) = 𝔪.places)
    {Φ : Matrix a n 𝔪.ResidueRing → ℂ} {Ψ : Matrix n b 𝔪.ResidueRing → ℂ}
    (h_matched : AreMatched ⊤ σ (𝔪.charOfTamePart 𝔠.tamePart) Φ Ψ) :
    let π := matchedLocalReduction 𝔪 𝔠 h_ramified
    let Φ' := liftIntegralFn π Φ
    let Ψ' := liftIntegralFn π Ψ
    IsLocallyConstant Ψ' ∧
      AreMatched SemilocalField.O σ 𝔠.semilocalChar Φ' Ψ' ∧
      (∀ x : PairFock E s t, modDatum W V 𝔪 Φ x = localDatum W V x Φ' 𝔠.readsAt) ∧
      ∀ v : PairFock E t' s, modDatum V' W 𝔪 Ψ v = localDatum V' W v Ψ' 𝔠.readsAt := by
  -- `Φ'` and `Ψ'` are the lifts along the reduction `π` from the local integers to `𝔪.ResidueRing`.
  have h_reads : ReadsAt 𝔪.places (evalPlaces 𝔠.ramifiedPlaces) := by
    simpa only [h_ramified] using 𝔠.readsAt
  let ρ := adeleOfLocal 𝔠.ramifiedPlaces
  have hρ_cont := continuous_adeleOfLocal 𝔠.ramifiedPlaces
  have ev_ρ := evalPlaces_adeleOfLocal 𝔠.ramifiedPlaces
  have ρ_ev (z : 𝔸f E) : ρ (evalPlaces 𝔠.ramifiedPlaces z) = idem 𝔪.places * z := by
    rw [← h_ramified]
    exact adeleOfLocal_evalPlaces _ z
  let ev : Ô E →+* SemilocalField.O := (evalPlaces 𝔠.ramifiedPlaces).restrict _ _ evalPlaces_mem_O
  let sec := matchedIntegralSection 𝔠
  let π := matchedLocalReduction 𝔪 𝔠 h_ramified
  -- `π` is compatible with the residue maps, so it detects units; it is onto since
  -- `𝔪.reduction` is onto
  have π_res (i : 𝔠.ramifiedPlaces) (u : SemilocalField.O) :
      modulusResidue 𝔪 (h_ramified.le i.2) (π u) = residueAt i u := by
    refine (modulusResidue_reduction 𝔪 (h_ramified.le i.2) (sec u)).trans
      (congrArg (IsLocalRing.residue (LocInt i.val)) (Subtype.ext ?_))
    change evalPlaces 𝔠.ramifiedPlaces (ρ u.val) i = u.val i
    exact congrFun (ev_ρ u.val) i
  have π_local : IsLocalHom π := by
    refine ⟨fun u hu ↦ isUnit_iff_residueAt_ne_zero.2 fun i ↦ ?_⟩
    rw [← π_res]
    exact (hu.map _).ne_zero
  have π_surj : Function.Surjective π := by
    intro x
    obtain ⟨y, rfl⟩ := 𝔪.reduction_surjective x
    refine ⟨ev y, ?_⟩
    change matchedLocalReduction 𝔪 𝔠 h_ramified (ev y) = 𝔪.reduction y
    unfold matchedLocalReduction
    exact liftOfRightInverse_comp_apply ..
  -- on units both characters are the product of the residue characters `𝔠.tamePart`
  have π_char (u : SemilocalField.O) (hu : IsUnit u) :
      𝔠.semilocalChar u.val = 𝔪.charOfTamePart 𝔠.tamePart (π u) := calc
    _ = ∏ i : 𝔠.ramifiedPlaces, 𝔠.tamePart i (residueAt i u) :=
        𝔠.localChar_apply_of_isUnit _ u hu
    _ = ∏ᶠ i : 𝔠.ramifiedPlaces, 𝔠.tamePart i (modulusResidue 𝔪 (h_ramified.le i.2) (π u)) := by
        simp only [π_res, finprod_eq_prod_of_fintype]
    _ = ∏ᶠ w : 𝔪.places, 𝔠.tamePart w (modulusResidue 𝔪 w.2 (π u)) :=
        finprod_comp_equiv (f := fun w : 𝔪.places ↦ 𝔠.tamePart w (modulusResidue 𝔪 w.2 (π u)))
          (.subtypeEquivRight (Set.ext_iff.1 h_ramified))
  -- lifting from `𝔪.ResidueRing` to adeles is lifting along `π`, then reading the components
  have π_ev (z : 𝔸f E) (hz : evalPlaces 𝔠.ramifiedPlaces z ∈ SemilocalField.O) :
      π ⟨evalPlaces 𝔠.ramifiedPlaces z, hz⟩ = 𝔪.reduction
        ⟨idem 𝔪.places * z, (h_reads.mem_iff z).1 hz⟩ :=
    congrArg 𝔪.reduction (Subtype.ext (ρ_ev z))
  have h_lift {n n' : Type} [Fintype n] [Fintype n'] (Φ : Matrix n' n 𝔪.ResidueRing → ℂ) :
      𝔪.liftFn (Φ ∘ vecToMatrix) = fun y ↦
        liftIntegralFn π Φ (vecToMatrix (evalPlaces 𝔠.ramifiedPlaces ∘ y)) := by
    ext y
    rw [liftFn_apply, liftIntegralFn, mk'_apply]
    have h_int : (∀ i : n' × n, idem 𝔪.places * y i ∈ Ô E) ↔
        ∀ (i : n') (j : n), vecToMatrix (evalPlaces 𝔠.ramifiedPlaces ∘ y) i j ∈
          SemilocalField.O := by
      simp [vecToMatrix, h_reads.mem_iff]
    by_cases h : ∀ i : n' × n, idem 𝔪.places * y i ∈ Ô E
    · rw [dite_eq_left h, dite_eq_left (h_int.1 h)]
      exact congrArg Φ (Matrix.ext fun i j ↦ (π_ev (y (i, j)) (h_int.1 h i j)).symm)
    · rw [dite_eq_right h, dite_eq_right (mt h_int.2 h)]
  have h_locally_const : IsLocallyConstant (liftIntegralFn π Ψ) := by
    have h_schwartz : IsSchwartzBruhat 𝔪.places (𝔪.liftFn (Ψ ∘ vecToMatrix)) :=
      isSchwartzBruhat_liftFn 𝔪 (Ψ ∘ vecToMatrix)
    rw [h_lift] at h_schwartz
    simpa [Function.comp_def, ρ, -matrixToVec_apply] using
      h_schwartz.locally_constant.comp_continuous (f := fun y ↦ ρ ∘ matrixToVec y)
        (by fun_prop [matrixToVec])
  refine ⟨h_locally_const,
    h_matched.lift_of_reduction π π_local π_surj π_char, fun x ↦ ?_, fun v ↦ ?_⟩
  all_goals
    rw [modDatum, h_lift, ← h_ramified, localDatum]
    rfl

/-- Let `W`, `V`, `V'` have ranks `|n| = |b| + |a|` (split by `σ`), `|a| = |b| + 2e`, `|b|`. Let `W`
have as many negative signs `q` as `V` and `V'` together, with `2q + 2 ≤ |n| ≤ 2 μ + 2q`, and let
`v` be a real Schwartz vector for `(V', W)`. There are `K > 0` and a Schwartz vector `x` for
`(W, V)`, chosen before `𝔪` and `ν`, such that every character `ν` of `[U(1)]` of weight `μ` that is
tame for `(𝔪, χ)` has a nonzero coefficient `ζ` whose squared norm is
`K` times the L-value product.
For all `α`, `α'` such that the characters `α.spaceChar |a|` of `V` and `α'.spaceChar |b|` of `V'`
have product inverse to the base change `x ↦ ν (x / x̄)`, and all matched functions `Φ`, `Ψ` modulo
`𝔪`, the theta integral of `(x, Φ)` over `[U(V)]` is `ζ` times that of `(v, Ψ)` over `[U(V')]`, as
functions on `U(W)`. The character of `W` is `rankTwist ν⁻¹ n = ν⁻¹ υ ^ (|n| / 2)`, and `modDatum`
puts a function modulo `𝔪` at the primes of `𝔪` and the vacuum at the other finite places. -/
theorem exchange_identity (σ : b ⊕ a ≃ n) (h_signs : negCount s = negCount t + negCount t')
    {gap : ℕ} (h_rank : card a = card b + 2 * gap)
    {μ : NumberField.InfinitePlace E → ℤ} (h_range : RankBoundsFromWeightAndSignature s μ)
    {v : PairFock E t' s} (hv : IsSchwartzVector v) :
    ∃ K > (0 : ℝ),
      ∃ x : PairFock E s t, IsSchwartzVector x ∧
      ∀ (𝔪 : Modulus E) (ν : AutChar E) (χ : MulChar 𝔪.ResidueRing ℂ), IsTameFor 𝔪 ν μ χ →
      ∃ ζ : ℂ,
        ζ ≠ 0 ∧ ‖ζ‖ ^ 2 = K * lValueProd 𝔪.places ν gap ∧
        ∀ α α' : AutChar E,
          α.spaceChar (card a) * α'.spaceChar (card b) = ν.baseChange⁻¹ →
          ∀ (Φ : Matrix a n 𝔪.ResidueRing → ℂ) (Ψ : Matrix n b 𝔪.ResidueRing → ℂ),
            AreMatched ⊤ σ χ Φ Ψ →
            ∀ g : G E s,
              thetaIntegral W V (rankTwist ν⁻¹ n) α (modDatum W V 𝔪 Φ x) g =
                ζ * ∫ h : G E t',
                  pairTheta V' W α' (rankTwist ν⁻¹ n) (modDatum V' W 𝔪 Ψ v) (h, g)
                  ∂V'.quotMeasure := by
  -- Lift matched functions modulo `𝔪` to the completions at its primes and apply
  -- `exchange_of_matches`, at a `z` whose equal rank ratio is a nonzero constant.
  obtain ⟨h_few_neg, hμ⟩ := h_range
  have h_card_gap : card n = 2 * card b + 2 * gap := by
    rw [← card_congr σ, card_sum, h_rank]
    ring
  have h_weight (w : NumberField.InfinitePlace E) : (card n / 2 - negCount s : ℕ) ≤ μ w := by
    have h_bound : (card n : ℤ) ≤ 2 * μ w + 2 * negCount s := hμ w
    omega
  obtain ⟨z, hz, normalizedPeriod, h_period_pos, h_value⟩ :
      ∃ z : PairFock E (Sum.elim (hyperbolicSigns Unit) s) (Sum.elim (hyperbolicSigns Unit) s),
        IsSchwartzVector z ∧ ∃ normalizedPeriod > (0 : ℝ),
          ∀ 𝔠 : SplitTameChar E μ, normalizedEqualRankPeriod (hyperbolicSum Unit W) 𝔠 z = normalizedPeriod :=
    exists_normalizedEqualRankPeriod_eq_const W μ (card n / 2 - negCount s) (by omega) h_weight
  obtain ⟨descentScale, h_descent_pos, x, hx, h_core⟩ := exchange_of_matches W V V' μ σ hz hv h_signs (by omega)
  refine ⟨normalizedPeriod / descentScale, div_pos h_period_pos h_descent_pos, x, hx, ?_⟩
  intro 𝔪 ν χ ⟨h_ne, ψ, hν, h_ram, hχ⟩
  -- the tame character ramified at the primes of `𝔪`
  have h_places : 𝔪.places.toFinite.toFinset = 𝔪.places := 𝔪.places.toFinite.coe_toFinset
  let 𝔠 : SplitTameChar E μ :=
    { character := ν, tamePart := ψ, hasWeight := hν, ramifiedPlaces := 𝔪.places.toFinite.toFinset
      nonempty := 𝔪.places.toFinite.toFinset_nonempty.2 (Set.nonempty_coe_sort.1 h_ne)
      star_notMem := fun w hw hw' ↦ 𝔪.not_le_star w (h_places.le hw) (h_places.le hw')
      ne_one_iff := by simpa using h_ram
      weight_pos := fun w ↦ by linarith [hμ w] }
  obtain ⟨standardCoefficient, hc, h_exch⟩ := h_core 𝔠
  let ζ := standardCoefficient * adjointIntegralPhase W V' 𝔠
  -- the size of `ζ`: the right side below is not zero, so neither `descentScale` nor `ζ` is
  have hL : lValueProdInt 𝔠 gap = lValueProd 𝔪.places ν gap :=
    exchangeLValueProd_nat 𝔠 h_places gap
  replace hc : descentScale * ‖ζ‖ ^ 2 = lValueProd 𝔪.places ν gap * normalizedPeriod := by
    rw [hc, show targetRankSubHalfCommonRank (card n) (card a) = gap by unfold targetRankSubHalfCommonRank; omega, hL, h_value]
  have hL_ne : lValueProd 𝔪.places ν gap ≠ 0 := hL.symm.trans_ne (lValueProdInt_pos 𝔠 gap).ne'
  have hc_ne : ζ ≠ 0 := by
    intro h_zero
    simpa [h_zero] using hc.trans_ne (mul_ne_zero hL_ne h_period_pos.ne')
  have h_size : ‖ζ‖ ^ 2 = normalizedPeriod / descentScale * lValueProd 𝔪.places ν gap := by
    field_simp [h_descent_pos.ne']
    linear_combination hc
  set rankCharacter : AutChar E := rankTwist ν⁻¹ n
  have h_base (Φ : Matrix a n 𝔪.ResidueRing → ℂ) (Ψ : Matrix n b 𝔪.ResidueRing → ℂ)
      (h_matched : AreMatched ⊤ σ χ Φ Ψ) (g : G E s) :
      thetaIntegral W V rankCharacter 1 (modDatum W V 𝔪 Φ x) g =
        ζ * ∫ h : G E t', pairTheta V' W rankCharacter rankCharacter
          (modDatum V' W 𝔪 Ψ v) (h, g) ∂V'.quotMeasure := by
    -- matched functions modulo `𝔪` give the same data as matched functions on the completions
    let π := matchedLocalReduction 𝔪 𝔠 h_places
    let Φ' := liftIntegralFn π Φ
    let Ψ' := liftIntegralFn π Ψ
    have h_matched_mod : AreMatched ⊤ σ (𝔪.charOfTamePart 𝔠.tamePart) Φ Ψ := by
      rwa [hχ] at h_matched
    obtain ⟨h_locally_const, h_matched', hΦ, hΨ⟩ :=
      matchedLocalReduction_spec W V V' σ 𝔪 𝔠 h_places h_matched_mod
    rw [hΦ, hΨ]
    exact h_exch Φ' Ψ' h_locally_const h_matched' g
  refine ⟨ζ, hc_ne, h_size, fun α α' h_prod Φ Ψ h_matched g ↦ ?_⟩
  have h_card : card n = card a + card b := by rw [add_comm, ← card_sum, card_congr σ]
  -- The splitting characters determine `α * α' = rankCharacter`.
  have h_char : α * α' = rankCharacter :=
    (spaceChar_mul_spaceChar_eq_iff h_card ⟨card b + gap, by omega⟩).1 h_prod
  have h_char' : rankCharacter * α⁻¹ = α' := by rw [← h_char, mul_inv_cancel_comm]
  -- The twist law on both kernels, with the factor `d = α (det g)⁻¹`.
  let d : ℂ := (α.val g.det : ℂ)⁻¹
  have h_left (h : G E t) : pairTheta W V rankCharacter α (modDatum W V 𝔪 Φ x) (g, h) =
      d * pairTheta W V rankCharacter 1 (modDatum W V 𝔪 Φ x) (g, h) := by
    simpa using pairTheta_twist W V rankCharacter 1 1 α (modDatum W V 𝔪 Φ x) g h
  have h_right (h : G E t') : pairTheta V' W α' rankCharacter (modDatum V' W 𝔪 Ψ v) (h, g) =
      d * pairTheta V' W rankCharacter rankCharacter (modDatum V' W 𝔪 Ψ v) (h, g) := by
    simpa [h_char', circleChar_inv_apply] using
      pairTheta_twist V' W rankCharacter rankCharacter α⁻¹ 1 (modDatum V' W 𝔪 Ψ v) h g
  calc thetaIntegral W V rankCharacter α (modDatum W V 𝔪 Φ x) g
      = d * thetaIntegral W V rankCharacter 1 (modDatum W V 𝔪 Φ x) g := by
        simp only [thetaIntegral, h_left, MeasureTheory.integral_const_mul]
    _ = ζ * ∫ h : G E t', pairTheta V' W α' rankCharacter (modDatum V' W 𝔪 Ψ v) (h, g) ∂V'.quotMeasure := by
        rw [h_base Φ Ψ h_matched g]
        refine (mul_left_comm d ζ _).trans (congrArg (ζ * ·) ?_)
        rw [← MeasureTheory.integral_const_mul]
        exact MeasureTheory.integral_congr_ae (.of_forall fun h ↦ (h_right h).symm)

end ExchangeTheorem

end New.Exchange

end
