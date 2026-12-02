module

public import New.AutomorphicForm.General.GaugeBounds
public import New.UpperBound.Divisibility.LevelPrime.ColengthAtLevel
public import New.UpperBound.Divisibility.ExceptionalPrimes.ExceptionalSourceValuation
public import New.UpperBound.Divisibility.LevelPrime.ValuationAtLevel
public import New.NumberTheory.PrimeSums.PrimeLossBounds
public import New.YoungDiagram.Grids.TargetParameter

/-!
# The divisibility of the composite lift at each prime

This file bounds the gauge of the composite lift `New.Data.compositeLift` at a prime p, for a fixed
embedding ι : ℂ → ℂ_p; for p ≠ N it does so through the expansion `New.Data.restrictedChain` into
chains of `m` lifts. At the exceptional primes it uses the bound of
`New.Data.IsMarked.isOntoUpToColength_scaledHeckeOperator` for the elementary divisors of the
normalised Hecke operators `New.Data.IsMarked.scaledHeckeOperator`.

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
* `New.Data.IsMarked.isOntoUpToColength_prod_scaledHeckeOperator_pow`: this power keeps the integral
  source forms and is onto modulo `p ^ j_p` up to a small colength.
* `New.Data.localSourceModule_spec`: the explicit local source module has colength dividing
  `p ^ localSourceColengthExponent p` and gives the valuation bound `gain p - allowedLoss p` on its
  ramified source forms.

Notions from other files:
* `New.GaugeLe d c φ`: for every `g`, the p-adic gauge of the value `φ g` at `g * d` is at most `c`.
* `New.ColengthDvd M N z`: the index of `N` in `M` divides `z`, that is, each finite family in `M`
  has combinations in `N` by a matrix whose determinant divides `z`.
* `New.IsOntoUpToColength p M n y c`: the endomorphism `y` keeps `M`, and `y (M) + p ^ n • M` has
  index dividing `p ^ l` in `M` for some natural number `l ≤ c`.
* `New.Data.allowedLoss`: 2·loss(p) for a non-split prime p < x₁ (`New.Data.loss`); otherwise 2mfb
  if p = N, and 0 if not.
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

@[expose] public section

open Module Finset Submodule Real

namespace New.Data

open scoped Classical in
/-- The exponent of `p` in the colength bound for `localSourceModule`. It is
`⌊loss p * dim(SourceForm)⌋₊` at small exceptional non-split primes, `upIntegralExponent` at
`N`, and zero otherwise.
The former name `localSourceExponent` referred to the local source module whose colength is bounded. -/
noncomputable def localSourceColengthExponent {P : Parameters} (D : Data P) (p : ℕ) : ℕ :=
  if p ∈ D.smallNonsplitPrimes then
    if D.IsExceptional p then ⌊D.loss p * finrank ℂ D.SourceForm⌋₊ else 0
  else if p = D.N then D.upIntegralExponent else 0

open scoped Classical Pointwise in
/-- The local source module, using the full mark at exceptional primes and the Up operator at the
level. -/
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

/-- Let `l = localSourceColengthExponent p` and `S = localSourceModule p`. The exponent satisfies
`l ≤ allowedLoss p * dim(SourceForm)` and `ColengthDvd IntegralSourceForm S (p ^ l)`.
For each twist of level prime to `p` and each chain datum, the composite lift of a ramified source
form in `S` has valuation at least `gain p - allowedLoss p`. -/
theorem localSourceModule_spec {P : Parameters} {D : Data P} {p : ℕ}
    [hp : Fact p.Prime] [PadicPlace p] :
    let l := D.localSourceColengthExponent p
    let S := D.localSourceModule p
    l ≤ D.allowedLoss p * finrank ℂ D.SourceForm ∧
    ColengthDvd D.IntegralSourceForm S (p ^ l) ∧
    ∀ (ϑ : D.TameChar) (Ψ : D.Translations →₀ ℂ) {bound : ℝ},
      IsChainDatum ϑ Ψ bound → p.Coprime ϑ.normQ → ∀ φ ∈ S, φ ∈ D.RamifiedSourceForm →
        GaugeLe 1 (p ^ (D.allowedLoss p - D.gain p)) (compositeLift ϑ Ψ φ) := by
  -- There are four cases: `p ≠ N` split or at least `x₁`; `p < x₁` non-split and not exceptional;
  -- `p < x₁` exceptional; and `p = N`. Away from `N`, a chain datum expands into a weak chain
  -- datum.
  classical
  dsimp only
  have h_loss : 0 ≤ D.loss p := le_trans (by positivity) (D.le_loss p)
  have h_cases : (p ∉ D.smallNonsplitPrimes ∧ p ≠ D.N) ∨
    (p ∈ D.smallNonsplitPrimes ∧ ¬D.IsExceptional p) ∨
      (p ∈ D.smallNonsplitPrimes ∧ D.IsExceptional p) ∨ (p ∉ D.smallNonsplitPrimes ∧ p = D.N) := by
    tauto
  obtain ⟨h_mem, hN⟩ | ⟨h_mem, h_exc⟩ | ⟨h_mem, h_exc⟩ | ⟨h_mem, hN⟩ := h_cases
  · -- `p ≠ N` is split or at least `x₁`, so it differs from `d` and has no gain.
    simp only [allowedLoss, localSourceColengthExponent, localSourceModule, h_mem, hN, ite_false, dite_false]
    have hd : p ≠ P.d := by
      rintro rfl
      exact h_mem (mem_smallNonsplitPrimes_iff_isSmallNonsplit.2
        ⟨D.lt_of_hasLogBound, by simp [chiK, ZMod.natCast_self]⟩)
    refine ⟨by simp, .of_le le_rfl, fun ϑ Ψ {_} hΨ hQ φ hφ _ ↦ ?_⟩
    obtain ⟨hΨ', h_eq⟩ := hΨ.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq
    rw [h_eq, D.gain_eq_zero (chiK_eq_one_or_le_of_notMem_smallNonsplitPrimes h_mem), sub_zero,
      rpow_zero]
    exact hΨ'.gaugeLe_restrictedChain_one hQ hφ hN hd
  · -- `p < x₁` is not exceptional: the loss pays for the collisions on all integral source forms.
    simp only [allowedLoss, localSourceColengthExponent, localSourceModule, h_mem, h_exc, ite_true, ite_false, dite_true, dite_false]
    have h_nonsplit : D.IsSmallNonsplit p := mem_smallNonsplitPrimes_iff_isSmallNonsplit.1 h_mem
    have h_paid : D.m * D.collisionSum p ∅ ≤ D.loss p :=
      mul_collisionSum_le_loss h_nonsplit h_exc
    refine ⟨mod_cast by positivity, .of_le le_rfl,
      fun ϑ Ψ {_} hΨ hQ φ hφ _ ↦ ?_⟩
    obtain ⟨hΨ', h_eq⟩ := hΨ.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq
    rw [h_eq]
    exact (hΨ'.gaugeLe_restrictedChain_collisionSum hQ hφ h_nonsplit).rpow_mono (by linarith)
  · -- `p < x₁` is exceptional: for a full mark `Λ` with operator `Y`, the module is
    -- `Y ^ m M + p ^ j_p M`, where `M` is the module of integral source forms.
    simp only [allowedLoss, localSourceColengthExponent, localSourceModule, h_mem, h_exc, ite_true, dite_true]
    let Λ := D.fullMark (p := p)
    have hΛ : D.IsFullMark Λ :=
      D.fullMark_spec (mem_smallNonsplitPrimes_iff_isSmallNonsplit.1 h_mem).1 h_exc
    obtain ⟨-, l, hl, h_index⟩ : IsOntoUpToColength ↑p D.IntegralSourceForm (D.collisionExponent p)
        (hΛ.scaledHeckeOperatorProduct ^ D.m)
          (D.loss p * finrank ℂ D.SourceForm) :=
      hΛ.isOntoUpToColength_prod_scaledHeckeOperator_pow
    have h_le : D.loss p * finrank ℂ D.SourceForm ≤ 2 * D.loss p * finrank ℂ D.SourceForm := by
      gcongr
      linarith
    exact ⟨(Nat.floor_le ((Nat.cast_nonneg l).trans hl)).trans h_le,
      h_index.of_dvd (pow_dvd_pow _ (Nat.le_floor hl)), fun ϑ Ψ {_} hΨ hQ φ hφ _ ↦
      hΨ.gaugeLe_compositeLift_of_isFullMark hQ hΛ hφ⟩
  · -- `p = N`: the module consists of the source forms in `UpIntegralForm`, and `x₁ ≤ N` makes the
    -- gain zero.
    subst hN
    simp only [localSourceModule, localSourceColengthExponent, allowedLoss, h_mem, ite_false,
      ite_true, ↓reduceDIte]
    have h_size : 0 ≤ D.m * D.f * D.b := (HasLogBound.pos D).le
    let l := D.upIntegralExponent
    have hl : (l : ℝ) ≤ D.m * D.f * D.b * finrank ℂ D.SourceForm := by
      let degree : ℕ := D.sumDegreeOf (.inr ())
      dsimp only [l, upIntegralExponent]
      have h_degree : (D.k * degree : ℝ) ≤ Module.finrank ℂ D.SourceForm * (D.f * D.a) :=
        mod_cast D.mul_sumDegreeOf_le (.inr ())
      have h_size : (D.ϱ + 1 + 1 : ℝ) * D.a ≤ D.m * D.b * D.k := D.le_of_hasLogBound
      refine le_of_mul_le_mul_left (a := (D.k : ℝ)) ?_ (by simp)
      push_cast
      calc
        _ ≤ finrank ℂ D.SourceForm * (D.f * D.a) * (D.ϱ + 1 + 1 : ℝ) := by
          grw [← mul_assoc, h_degree]
        _ = finrank ℂ D.SourceForm * D.f * ((D.ϱ + 1 + 1 : ℝ) * D.a) := by ring
        _ ≤ finrank ℂ D.SourceForm * D.f * (D.m * D.b * D.k) := by gcongr
        _ = D.k * (D.m * D.f * D.b * finrank ℂ D.SourceForm) := by ring
    have h_le :
        D.m * D.f * D.b * finrank ℂ D.SourceForm ≤ 2 * D.m * D.f * D.b * finrank ℂ
          D.SourceForm := by
      gcongr
      linarith
    refine ⟨hl.trans h_le, D.upIntegralExponent_spec.comap _ le_rfl fun _ _ ↦ mem_comap.2,
      fun ϑ Ψ {_} hΨ _ φ hφ h_ram ↦ ?_⟩
    rw [D.gain_eq_zero (.inr D.le_of_hasLogBound), sub_zero]
    exact D.gaugeLe_compositeLift_at_N hΨ h_ram hφ

end New.Data
