module

public import AutomorphicTheory.AutomorphicForm.General.GaugeBounds
public import New.UpperBound.Divisibility.LevelPrime.ColengthAtLevel
public import New.UpperBound.Divisibility.PrimeLossTotals
public import New.UpperBound.Divisibility.LevelPrime.ValuationAtLevel
public import New.NumberTheory.PrimeSums.PrimeLossBounds
public import New.NumberTheory.PrimeSums.PrimeSumRemainder
public import New.YoungDiagram.Grids.TargetParameter

/-!
# The divisibility of the composite lift at each prime

This file bounds the gauge of the composite lift `New.Data.compositeLift` at a prime p, for a fixed
embedding ι : ℂ → ℂ_p; for p ≠ N it does so through the expansion `New.Data.restrictedChain` into
chains of `m` lifts. At the exceptional primes the gauge bound uses the full mark to
describe the local source module.

A form *has valuation at least* `v` if its gauge at the base point `1` is at most `p ^ (-v)`. The
*a-places* (`New.Data.aPlaces`) are the infinite places ≡ 1 modulo q₀. At a non-split prime `p < x₁`
that is not *exceptional* (`New.Data.IsExceptional`), the loss pays for all collisions between
a-places. For an exceptional prime `p < x₁`, a *full mark* is a choice `Λ` of one prime from each
conjugate pair induced by the a-places; the places *inducing* `Λ` are those that induce a prime of
`Λ`, the *odd* places those that induce the conjugate of one.

With `m` the number of lifts, `f` the number of infinite places of `E` and `a` the length of a long
row, the exponents below are built from the following numbers.

* `D.heckeScalingExponent l` is `a` times the number of a-places that induce the prime `l`.
* `D.collisionExponent p`, written `j_p`, is the ceiling of `2 m f a / p`.
* `D.collisionSum p ev` is the sum of `a / p ^ e` over the collisions `(τ, e)` outside the set of
  places `ev` (`New.Data.IsCollision`).

## Main definitions and results

* `New.Data.IsWeakChainDatum.gaugeLe_restrictedChain_one`: for p different from N and d, the chain
  of lifts keeps integrality.
* `New.Data.IsWeakChainDatum.gaugeLe_restrictedChain_collisionSum`: at a non-split prime `p < x₁`
  the bounds for single lifts add up to the gain, less the loss and `m` times the collision sum.
* `New.Data.IsWeakChainDatum.gaugeLe_restrictedChain_of_isFullMark`: for a full mark Λ, the bound
  for `New.Data.restrictedChain` on the image of the m-th power of the product of the operators
  `New.Data.IsMarked.scaledHeckeOperator`.
* `New.Data.localSourceModule_gauge`: the local source module gives the valuation bound
  `gain p - allowedLoss p` on its ramified source forms.
* `New.Data.localSourceModule_colengthDvd_at_levelPrime`: the level-prime colength
  divides the power specified by the Up operator.

Notions from other files:
* `AutomorphicForm.GaugeLe d c φ`: for every `g`, the p-adic gauge of the value `φ g` at `g * d` is at most `c`.
* `MatrixAlgebra.ColengthDvd M N z`: the index of `N` in `M` divides `z`, that is, each finite family in `M`
  has combinations in `N` by a matrix whose determinant divides `z`.
* `MatrixAlgebra.IsOntoUpToColength p M n y c`: the endomorphism `y` keeps `M`, and `y (M) + p ^ n • M` has
  index dividing `p ^ l` in `M` for some natural number `l ≤ c`.
* `New.Data.allowedLoss`: twice the loss at a small nonsplit prime, the glued weights and Fourier
  denominators at the level prime, and zero elsewhere.
* `New.Data.gain`: the divisibility asked of the chain of lifts at p.

## Relation to the literature

For each prime p and twist of conductor prime to p, the chain of theta lifts is divisible by the
predicted power of p, less an error, on a submodule of the ramified source forms whose colength per
dimension is at most that error. The errors times log p have a small sum, which gives the
divisibility side of the bound. p-integrality of single theta lifts is known in the literature.
Related work: X. Zhang, Non-vanishing mod p of theta lifts for (O(2n+1),Mp(4n)), 2022; Berger,
Arithmetic properties of similitude theta lifts, 2009; Prasanna, Integrality of a ratio of Petersson
norms, 2006.

At an inert prime p pairing two a-places, each lift may lose divisibility. Outside a sparse set of
such p, the chain regains the predicted power of p, up to about one lift's loss, on the image of
scaled Hecke operators above p applied once per lift. Once enlarged by a p-power multiple of all
source forms, this image has small colength. Hecke operators passing through theta lifts, p-power
scaling by weight and p-adapted lifts at ordinary p are known in the literature. Related work:
Rallis, Langlands' functoriality and the Weil representation, 1982; V. Lafforgue, Estimées pour les
valuations p-adiques des valeurs propres des opérateurs de Hecke, 2011; Z. Liu, Test Schwartz
functions at p for theta lifts of Hida families, arXiv 2510.21644, 2025.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Module Finset Submodule Real

namespace New.Data

open scoped Classical Pointwise in
/-- At an exceptional prime below `x₁`, the local source module is `Y ^ m M + p ^ j_p M`. Here `M`
is the integral source and `Y` is the scaled Hecke product for the full mark. The exponent
`j_p` is `collisionExponent p`. At the level prime the module is the pullback of
`UpIntegralForm`, and at the remaining primes it is the integral source. -/
noncomputable def localSourceModule {P : Parameters} (D : Data P) (p : ℕ) [hp : Fact p.Prime]
    [pl : PadicPlace p] : Submodule embValRing D.SourceForm :=
  if hm : p ∈ D.smallNonsplitPrimes then
    if he : D.IsExceptional p then
      let hΛ := D.fullMark_spec (mem_smallNonsplitPrimes_iff_isSmallNonsplit.1 hm).1 he
      D.IntegralSourceForm.map (hΛ.scaledHeckeOperatorProduct ^ D.m) ⊔
        (p : embValRing) ^ D.collisionExponent p • D.IntegralSourceForm
    else D.IntegralSourceForm
  else if hn : p = D.N then
    match p, hn, hp, pl with
    | _, rfl, _, _ => D.UpIntegralForm.comap (D.SourceForm.subtype.restrictScalars embValRing)
  else D.IntegralSourceForm

/-- For `p` prime to the twist modulus norm `ϑ.normQ`, the composite lift of a ramified form
in the local source module satisfies `GaugeLe 1 (p ^ (allowedLoss p - gain p))` for the
chain datum. This is the gauge component of the former `localSourceModule_spec`. -/
theorem localSourceModule_gauge {P : Parameters} {D : Data P} {p : ℕ}
    [hp : Fact p.Prime] [PadicPlace p] :
    ∀ (ϑ : D.TameChar) (Ψ : D.Translations →₀ ℂ) {bound : ℝ},
      IsChainDatum ϑ Ψ bound → p.Coprime ϑ.normQ →
      ∀ φ ∈ D.localSourceModule p, φ ∈ D.RamifiedSourceForm →
        GaugeLe 1 (p ^ (D.allowedLoss p - D.gain p)) (compositeLift ϑ Ψ φ) := by
  classical
  have h_cases : (p ∉ D.smallNonsplitPrimes ∧ p ≠ D.N) ∨
    (p ∈ D.smallNonsplitPrimes ∧ ¬D.IsExceptional p) ∨
      (p ∈ D.smallNonsplitPrimes ∧ D.IsExceptional p) ∨ (p ∉ D.smallNonsplitPrimes ∧ p = D.N) := by
    tauto
  obtain ⟨h_mem, hN⟩ | ⟨h_mem, h_exc⟩ | ⟨h_mem, h_exc⟩ | ⟨h_mem, hN⟩ := h_cases
  · -- `p ≠ N` is split or at least `x₁`, so it differs from `d` and has no gain.
    simp only [allowedLoss, localSourceModule, h_mem, hN, ite_false, dite_false]
    have hd : p ≠ P.d := by
      rintro rfl
      exact h_mem (mem_smallNonsplitPrimes_iff_isSmallNonsplit.2
        ⟨D.lt_of_hasLogBound, by simp [chiK, ZMod.natCast_self]⟩)
    intro ϑ Ψ _ hΨ hQ φ hφ _
    obtain ⟨hΨ', h_eq⟩ := hΨ.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq
    rw [h_eq, D.gain_eq_zero (chiK_eq_one_or_le_of_notMem_smallNonsplitPrimes h_mem), sub_zero,
      rpow_zero]
    exact hΨ'.gaugeLe_restrictedChain_one hQ hφ hN hd
  · -- `p < x₁` is not exceptional: the loss pays for the collisions on all integral source forms.
    simp only [localSourceModule, h_mem, h_exc, dite_true, dite_false,
      D.allowedLoss_eq_ordinary h_mem h_exc]
    have h_nonsplit : D.IsSmallNonsplit p := mem_smallNonsplitPrimes_iff_isSmallNonsplit.1 h_mem
    intro ϑ Ψ _ hΨ hQ φ hφ _
    obtain ⟨hΨ', h_eq⟩ := hΨ.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq
    rw [h_eq]
    exact hΨ'.gaugeLe_restrictedChain_collisionSum hQ hφ h_nonsplit
  · -- `p < x₁` is exceptional: for a full mark `Λ` with operator `Y`, the module is
    -- `Y ^ m M + p ^ j_p M`, where `M` is the module of integral source forms.
    simp only [localSourceModule, h_mem, h_exc, dite_true,
      D.allowedLoss_eq_exceptional h_mem h_exc]
    let Λ := D.fullMark (p := p)
    have hΛ : D.IsFullMark Λ :=
      D.fullMark_spec (mem_smallNonsplitPrimes_iff_isSmallNonsplit.1 h_mem).1 h_exc
    intro ϑ Ψ _ hΨ hQ φ hφ _
    exact (hΨ.gaugeLe_compositeLift_of_isFullMark hQ hΛ hφ).rpow_mono
      (sub_le_sub_right (D.markedGaugeLoss_le_exceptionalPrimeLoss hΛ.isSmallNonsplit h_exc) _)
  · -- At `N`, the source module is the pullback of `UpIntegralForm`.
    subst hN
    simp only [localSourceModule, D.allowedLoss_at_levelPrime, h_mem, ↓reduceDIte]
    intro ϑ Ψ _ hΨ _ φ hφ h_ram
    rw [D.gain_eq_zero (.inl (Parameters.chiK_eq_one_of_modEq_one D.N_modEq_one)), sub_zero]
    intro g
    exact (D.gaugeLe_compositeLift_at_N hΨ h_ram hφ g).trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast D.N_prime.one_le) D.levelPrimeLossAt_le)

/-- The colength of the local source at the level prime divides `N ^ upIntegralExponent`,
and `upIntegralExponent ≤ allowedLoss N * finrank ℂ SourceForm`. This is the level-prime
colength component of the former `localSourceModule_spec`. -/
theorem localSourceModule_colengthDvd_at_levelPrime {P : Parameters} {D : Data P}
    [Fact D.N.Prime] [PadicPlace D.N] :
    D.upIntegralExponent ≤ D.allowedLoss D.N * finrank ℂ D.SourceForm ∧
    ColengthDvd D.IntegralSourceForm (D.localSourceModule D.N) (D.N ^ D.upIntegralExponent) := by
  classical
  have h_not : D.N ∉ D.smallNonsplitPrimes := by
    intro hm
    exact (not_lt_of_ge (D.le_of_hasLogBound : D.x₁ ≤ D.N))
      (mem_smallNonsplitPrimes_iff_isSmallNonsplit.1 hm).1
  simp only [localSourceModule, D.allowedLoss_at_levelPrime, h_not, ↓reduceDIte]
  -- Each glued pair contributes at least `b` at every `b`-place.
  have h_weights : (#D.bPlaces : ℝ) * D.b ≤ ∑ τ : D.Φ, (D.weight τ : ℝ) := by
    calc
      _ = ∑ τ ∈ D.bPlaces, (D.weight τ : ℝ) := by
        simp +contextual [D.weight_eq, D.cast_natB]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ Nat.cast_nonneg _)
  have h_pair (i : ℕ) : (#D.bPlaces : ℝ) * D.b ≤ D.gluedPairLiftWeightSum i := by
    grw [h_weights, gluedPairLiftWeightSum, Nat.cast_sum]
    exact sum_le_sum fun τ _ ↦ Nat.cast_le.2 (by
      split <;> simp [Data.liftWeight, Data.shiftedWeight])
  have h_loss : (D.ϱ + 1 : ℝ) * (#D.bPlaces * D.b) ≤ D.levelPrimeLoss := by
    calc
      _ = ∑ _i ∈ range (D.ϱ + 1), ((#D.bPlaces : ℝ) * D.b) := by simp
      _ ≤ (D.gluedLiftExponent : ℝ) := by
        simpa only [gluedLiftExponent, Nat.cast_sum] using sum_le_sum (fun i _ ↦ h_pair i)
      _ ≤ D.levelPrimeLossAt := by
        exact le_add_of_nonneg_right (by unfold New.directLiftExponentSum; positivity)
      _ ≤ D.levelPrimeLoss := D.levelPrimeLossAt_le
  have h_logB : 0 ≤ D.logB := (HasLogBound.pos D).le
  have h_x : 0 ≤ D.x := (HasLogBound.pos D).le
  have h_b : 0 ≤ D.b := (HasLogBound.pos D).le
  have h_f : (D.f : ℝ) ≤ #D.bPlaces * D.logB ^ 2 := by
    have h_totient : (P.q₀.totient : ℝ) ≤ D.logB := by
      have h_constant := (le_constantBound (P := P)).2.2.2
      have h_log := Real.log_le_sub_one_of_pos (HasLogBound.pos D : 0 < D.logB)
      linarith [D.constantBound_le, (le_constantBound (P := P)).1]
    have h_count : (#D.aPlaces : ℝ) ≤ #D.bPlaces * D.logB := by
      simpa only [D.card_aPlaces] using D.towerDeg_le_card_bPlaces_mul
    calc
      _ = (#D.aPlaces : ℝ) * P.q₀.totient := by exact_mod_cast D.f_eq_card_aPlaces_mul
      _ ≤ (#D.bPlaces * D.logB) * D.logB := by gcongr
      _ = _ := by ring
  have h_size : 2 * D.x * D.logB ^ 2 ≤ (D.k : ℝ) := D.le_of_hasLogBound
  have h_degree :
      (D.k * D.sumDegreeOf (.inr ()) : ℝ) ≤ finrank ℂ D.SourceForm * (D.f * D.a) := by
    exact_mod_cast D.mul_sumDegreeOf_le (.inr ())
  have h_pairs : (D.ϱ + 1 + 1 : ℝ) ≤ 2 * (D.ϱ + 1) := by linarith [(Nat.cast_nonneg D.ϱ : (0 : ℝ) ≤ D.ϱ)]
  have h_degree_mul :
      (D.f : ℝ) * D.a * (D.ϱ + 1 + 1) ≤ D.k * ((D.ϱ + 1) * (#D.bPlaces * D.b)) := calc
    _ ≤ (#D.bPlaces * D.logB ^ 2) * (D.x * D.b) * (2 * (D.ϱ + 1)) := by
      rw [D.cast_a]
      gcongr
    _ = (2 * D.x * D.logB ^ 2) * ((D.ϱ + 1) * (#D.bPlaces * D.b)) := by ring
    _ ≤ _ := by gcongr
  refine ⟨le_of_mul_le_mul_left (a := (D.k : ℝ)) ?_ (by simp),
    D.upIntegralExponent_spec.comap _ le_rfl fun _ _ ↦ mem_comap.2⟩
  simp only [upIntegralExponent, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  calc
    _ ≤ (finrank ℂ D.SourceForm : ℝ) * ((D.f * D.a) * (D.ϱ + 1 + 1)) := by
      rw [← mul_assoc, ← mul_assoc]
      gcongr
    _ ≤ (finrank ℂ D.SourceForm : ℝ) * (D.k * ((D.ϱ + 1) * (#D.bPlaces * D.b))) := by gcongr
    _ ≤ (finrank ℂ D.SourceForm : ℝ) * (D.k * D.levelPrimeLoss) := by gcongr
    _ = _ := by ring

end New.Data
