module

public import AutomorphicTheory.AutomorphicForm.General.GaugeBounds
public import New.AutomorphicForm.SourceForms.LevelPrimeColength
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

* `New.Data.IsWeakChainDatum.gaugeLe_chain_one`: for p different from N and d, the chain
  of lifts keeps integrality.
* `New.Data.IsWeakChainDatum.gaugeLe_chain_collisionSum`: at a nonsplit prime
  `p < x₁`, the chain has valuation at least the gain less the diagram and collision losses.
* `New.Data.IsWeakChainDatum.gaugeLe_chain_of_isFullMark`: for a full mark Λ, the bound
  for the terminal form on the image of the m-th power of the product of the operators
  `New.Data.IsMarked.scaledHeckeOperator`.
* `New.Data.localSourceModule_gauge`: the local source module gives the valuation bound
  `gain p - allowedLoss p` on its ramified source forms.

Notions from other files:
* `AutomorphicForm.GaugeLe d c φ`: for every `g`, the p-adic gauge of the value `φ g` at `g * d` is at most `c`.
* `MatrixAlgebra.ColengthDvd M N z`: the index of `N` in `M` divides `z`, that is, each finite family in `M`
  has combinations in `N` by a matrix whose determinant divides `z`.
* `MatrixAlgebra.IsOntoUpToColength p M n y c`: the endomorphism `y` keeps `M`, and `y (M) + p ^ n • M` has
  index dividing `p ^ l` in `M` for some natural number `l ≤ c`.
* `New.Data.allowedLoss`: the collision and diagram losses at an ordinary small nonsplit prime,
  the diagram, marked-neighbor and colength losses at an exceptional prime, the glued weights and
  Fourier denominators at the level prime, and zero elsewhere.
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
  intro ϑ Ψ bound hΨ hQ φ hφ h_ram
  have h_finish {d : Gf D.E (D.X D.m)} {terminal : D.FormX D.m}
      (h_lift : compositeLift ϑ Ψ φ = D.restrictToY terminal)
      (h_diag : ∀ τ : D.Φ,
        Matrix.GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ)) d.val =
          diagGL fun i : D.X D.m ↦ if i.isLeft then 1 else
            if star (inducedPlace τ) ∈ D.piNPlaces then Units.mk0 (D.N : ℂ_[p]) NeZero.out else 1)
      (h_bound : GaugeLe (p := p) (κ := D.columnCount) (e := D.lastEntry D.m)
        d (p ^ (D.allowedLoss p - D.gain p)) terminal) :
      GaugeLe 1 (p ^ (D.allowedLoss p - D.gain p)) (compositeLift ϑ Ψ φ) := by
    rw [h_lift]
    exact GaugeLe.restrictToY_of_diag D h_diag h_bound
  by_cases hN : p = D.N
  · -- At the level prime use the glued tensor and the diagonal base point.
    subst p
    have h_mem : D.N ∉ D.smallNonsplitPrimes := by
      intro hm
      exact (not_lt_of_ge (D.le_of_hasLogBound : D.x₁ ≤ D.N))
        (mem_smallNonsplitPrimes_iff_isSmallNonsplit.1 hm).1
    simp only [localSourceModule, h_mem, ↓reduceDIte] at hφ
    let terminal : D.FormX D.m :=
      cast (congrArg (fun j : ℕ ↦ ↥(D.FormX j)) D.m_eq_two_mul_varrho_add_two.symm)
        (chainOfTensor ϑ φ (gluedTensor Ψ))
    refine h_finish (d := D.diagPointN D.m) (terminal := terminal) ?_
      (D.map_adeleExtension_diagPoint _ _) ?_
    · have h_restrict {l : ℕ} (hl : D.m = l) (f : D.FormX l) :
          restrictToYOfEq hl f = D.restrictToY (cast (congrArg (fun j : ℕ ↦ ↥(D.FormX j)) hl.symm) f) := by
        subst l
        rfl
      rw [compositeLift, h_restrict]
    · simp only [allowedLoss, h_mem, ↓reduceDIte, ite_true, terminal]
      rw [D.gain_eq_zero (.inl (Parameters.chiK_eq_one_of_modEq_one D.N_modEq_one)), sub_zero]
      exact (D.gaugeLe_terminalChain_at_N hΨ h_ram hφ).rpow_mono D.levelPrimeLossAt_le
  · -- At the other primes use the expanded chain and base point one.
    obtain ⟨hΨ', h_expanded⟩ := hΨ.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq
    refine h_finish (d := 1)
      (terminal := chainCombination ϑ (expandedChainDatum Ψ) D.translateDatum D.m φ.val) ?_ ?_ ?_
    · simpa only [restrictedChain, LinearMap.comp_apply, Submodule.subtype_apply] using h_expanded φ
    · intro τ
      simp [D.natCast_notMem_and_star_notMem_piNPlaces_of_ne hN, p_mem_inducedPlace, Units.ext_iff]
    · by_cases h_mem : p ∈ D.smallNonsplitPrimes
      · have h_small : D.IsSmallNonsplit p := mem_smallNonsplitPrimes_iff_isSmallNonsplit.1 h_mem
        by_cases h_exc : D.IsExceptional p
        · let Λ := D.fullMark (p := p)
          have hΛ : D.IsFullMark Λ := D.fullMark_spec h_small.1 h_exc
          simp only [localSourceModule, h_mem, h_exc, dite_true] at hφ
          simp only [allowedLoss, h_mem, h_exc, dite_true, ite_true]
          exact (hΨ'.gaugeLe_chain_on_fullMarkModule hQ hΛ hφ).rpow_mono
            (sub_le_sub_right (D.markedGaugeLoss_le_exceptionalPrimeLoss h_small h_exc) _)
        · simp only [localSourceModule, h_mem, h_exc, dite_true, dite_false] at hφ
          simp only [allowedLoss, h_mem, h_exc, dite_true, ite_false]
          exact hΨ'.gaugeLe_chain_collisionSum hQ hφ h_small
      · simp only [localSourceModule, h_mem, hN, dite_false] at hφ
        simp only [allowedLoss, h_mem, hN, dite_false, ite_false]
        have hd : p ≠ P.d := by
          rintro rfl
          exact h_mem (mem_smallNonsplitPrimes_iff_isSmallNonsplit.2
            ⟨D.lt_of_hasLogBound, by simp [chiK, ZMod.natCast_self]⟩)
        rw [D.gain_eq_zero (chiK_eq_one_or_le_of_notMem_smallNonsplitPrimes h_mem), sub_zero,
          rpow_zero]
        exact hΨ'.gaugeLe_chain_one hQ hφ hN hd

end New.Data
