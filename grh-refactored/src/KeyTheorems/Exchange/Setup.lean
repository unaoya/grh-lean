module

public import NumberTheory.NumberFields.Adelic.AdelicMatrixSpaces.MatrixConstructions
public import KeyTheorems.Exchange.SiegelWeil.Tower.FiniteTateIntegral
public import KeyTheorems.Exchange.SiegelWeil.Tower.LineGaussSums

/-!
# Conventions for the exchange identity

| Term | Meaning |
| --- | --- |
| matched functions | `AreMatched`: finite row and column functions supported on the last rows of the inverse and first columns of the same integral invertible matrix, with their values related by its determinant character. Use the specified subring (the whole ring for residue data). |
| partner | The other Hermitian space in a theta dual pair with the common space. |
| same-section pair | Schwartz–Bruhat functions whose determinant-weighted coset sections satisfy the matching equation. The equation concerns their sections, with the support conditions in `sameSectionPairs`. |
| datum | The assembled adelic Schwartz vector used in the theta kernel. Call its real input a Fock vector and its finite input a matrix function. The `…Datum` names imported from Lib for the input functions retain their library meanings. |

| Symbol | Meaning |
| --- | --- |
| `W`, `V`, `V'` | Common space, row-side partner, and column-side partner. The common space and the row-side partner grow together along the tower. |
| `gap` | Nonnegative half rank difference at the bottom. The signed index up the tower is `targetRankSubHalfCommonRank`. |
| `X` | Upper common space in the tower. When two splittings are passed together, `A` splits the common space and `targetSplit` splits the row-side partner. |
| `A`, `S` | Adapted splitting of the common space, and set of ramified finite places, respectively. |
| `σ` | Index equivalence ordering the column partner's indices before the row partner's. Block orderings of signed spaces are named for the space they order. |
| `γ` | Character-dependent nonzero coefficient of the large-side constant term in plane descent. Use `rankCharacter` for the rank-twisted character. |
| `κ` | The comparison of the real period with the polynomial pairing in the square. Write `vacuum` for the lower-rank vacuum factor. |
| `ν`, `μ` | The automorphic character in the L-value product and its integral weight at the infinite places. |
| `χ` | The tame part of `ν` in the exchange identity, also used to match the row and column functions. If the determinant data are tame for `χdet`, then `ν = α⁻¹ υ ^ (b + gap)` is tame for `χdet⁻¹`. |
| `halfRank` | Half the even rank in the construction at infinity. |
| `K`, `C` | Positive multiplier of the L-value product in the exchange, and real analytic bound, respectively. Use `planeSize` for the scale in plane descent. |
| `ρ'` | `finiteLevelPeriodWeight`: the real period weight restricted to the finite block translates of the standard level. |
| `d₀` | `scaledPartnerDeterminant`: the determinant of the scaled basis of the column-side partner. |
| `κ₀` | `periodVacuumFactor`: the large-to-small vacuum ratio times `√(ideleAbs d₀) ^ card n`. |
| `R`, `ε` | The unfolding factor of `ρ'` and the row datum scalar of the adapted frame, respectively. |
| `c`, `periodScale` | `periodExchangeCoefficient` is `R * (κ₀ * ε * ν^E(d₀) * I₀)`. `periodExchangeScale` is `‖R * κ₀‖`. |
| `M` | Domain submodule of an equivariant linear lift. Write `naturalWeight` when a natural weight is used as a polynomial exponent. |

## Relation to the literature

Source: new. Conventions for the exchange identity of this proof.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction UnitaryGroups Weil

@[expose] public section

open Weil

open Exchange Analysis.Exchange DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange UnitaryGroups.Exchange Weil.Exchange

namespace Exchange
open Analysis.Exchange DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange UnitaryGroups.Exchange Weil.Exchange

open Fintype

/-- The target rank minus the floor of half the common rank. At the bottom of an even-rank
exchange, the common rank is the sum of the two complementary ranks, so this is half their signed
difference. The former name `exchangeIndex` refers to its role as the index of the L-value product. -/
abbrev targetRankSubHalfCommonRank (commonRank targetRank : ℕ) : ℤ :=
  (targetRank : ℤ) - (commonRank : ℤ) / 2

/-- The weight of the rank-twisted inverse character on the common space. The former name
`exchangeWeight` refers to the weight on this side of the exchange identity. -/
abbrev rankTwistInverseWeight {ι : Type*} (commonRank : ℕ) (μ : ι → ℤ) : ι → ℤ :=
  fun τ ↦ (commonRank / 2 : ℕ) - μ τ

/-- The common rank is bounded below by the number of negative signs and above by that number
and the weight at each infinite place. The former name `ExchangeRange` refers to the range of
ranks in the exchange identity. -/
structure RankBoundsFromWeightAndSignature {n ι : Type*} [Fintype n] (signs : n → ℤˣ) (μ : ι → ℤ) : Prop where
  /-- The common rank is at least two more than twice its number of negative signs. -/
  rankLower : 2 * negCount signs + 2 ≤ card n
  /-- The weight at each infinite place bounds the common rank. -/
  rankUpper (τ : ι) : (card n : ℤ) ≤ 2 * μ τ + 2 * negCount signs

/-- The signed and natural L-value products agree for the same places and a natural index. -/
lemma exchangeLValueProd_nat {E : Type} [Field E] [CMType E] [WeilData E]
    {μ : NumberField.InfinitePlace E → ℤ} (𝔠 : SplitTameChar E μ)
    {S : Set (FinPlace E)} (hS : (𝔠.ramifiedPlaces : Set (FinPlace E)) = S) (e : ℕ) :
    lValueProdInt 𝔠 e = lValueProd S 𝔠.character e := by
  rw [lValueProdInt_natCast, hS]

/-- The order of the basis of `n ⊕ a ⊕ b` that puts the block `a` first. -/
def swapFirstTwo {a n b : Type*} : a ⊕ n ⊕ b ≃ n ⊕ a ⊕ b :=
  (Equiv.sumAssoc a n b).symm.trans (((Equiv.sumComm a n).sumCongr (Equiv.refl b)).trans (Equiv.sumAssoc n a b))

/-- The idelic modulus to the half-power of a rank, written without real-exponent division. -/
noncomputable abbrev ideleAbsHalfPow {E : Type*} [Field E] [NumberField E]
    (x : (𝔸 E)ˣ) (rank : ℕ) : ℝ :=
  Real.sqrt (ideleAbs x) ^ rank

/-- The theta integral using the finite matrix function at the ramified places of `𝔠` and the
vacuum elsewhere. Both splitting characters are the rank twist of `𝔠.character⁻¹` for the
rank of the common space. This is `thetaLarge` in the library's constant-term statements. -/
noncomputable abbrev ramifiedThetaIntegral {E n a : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a] {s : n → ℤˣ} {t : a → ℤˣ}
    (W : Space E n s) (V : Space E a t) {μ : NumberField.InfinitePlace E → ℤ}
    (𝔠 : SplitTameChar E μ) (v : PairFock E s t)
    (Φ : Matrix a n (LocProd 𝔠.ramifiedPlaces) → ℂ) : G E s → ℂ :=
  thetaIntegral W V (rankTwist 𝔠.character⁻¹ n) (rankTwist 𝔠.character⁻¹ n)
    (localDatum W V v Φ 𝔠.readsAt)

section TransposedData

open Matrix WeilData SemilocalField

variable {E : Type} [Field E] [CMType E] [WeilData E] {n a : Type}
  [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]
  {s : n → ℤˣ} {t : a → ℤˣ} {μ : NumberField.InfinitePlace E → ℤ}
  (W : Space E n s) (V : Space E a t) (𝔠 : SplitTameChar E μ)

/-- The theta integral on `U(W)` obtained by transposing the finite column function and reading it
at the conjugates of the ramified places of `𝔠`. The characters are the rank twist of
`ν = 𝔠.character` on the common side and the splitting character to the power `rk V` on the
integrated side. The real Fock vector is `v`. The finite datum is built with
`localDatum W V v (fun y ↦ Ψ yᵀ) 𝔠.readsAt.star`, so the translation formula can apply the Weil
action to this datum at the conjugate places. -/
noncomputable abbrev conjugateRamifiedThetaIntegral
    (v : (Fock.isVacuum_realVac (ε := realSigns E (homSigns s t))).Model)
    (Ψ : Matrix n a (LocProd 𝔠.ramifiedPlaces) → ℂ) : G E s → ℂ :=
  thetaIntegral W V (rankTwist 𝔠.character n) (upsilonU1 ^ card a)
    (localDatum W V v (fun y : Matrix a n (LocProd 𝔠.ramifiedPlaces) ↦ Ψ yᵀ) 𝔠.readsAt.star)

end TransposedData

section StandardData

open Matrix WeilData SemilocalField Space

variable {E : Type} [Field E] [CMType E] [WeilData E] {a b m : Type}
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype m] [DecidableEq m]
  {t : a → ℤˣ} {t' : b → ℤˣ} {r : m → ℤˣ} (X : Space E m r)
  (V : Space E a t) (V' : Space E b t') {μ : NumberField.InfinitePlace E → ℤ}
  (𝔠 : SplitTameChar E μ)

/-- The squared absolute value at `1` of the theta integral `ramifiedThetaIntegral` of the pair `(X, X)`, for
the real vector `v` and the datum `χ⁻¹ ∘ det` on integral invertible matrices, divided by `L_*(e)`
with `e` half the rank of `X`, rounded down. Here `L_*(e) = lValueProdInt 𝔠 e` is
`∏_{w ∈ S} q_w ^ (e ^ 2) ∏_{1 ≤ i ≤ e} |L^S(i, ν)| ^ 2` for `ν = 𝔠.character` and
`S = 𝔠.ramifiedPlaces`. -/
noncomputable def normalizedEqualRankPeriod
    (v : Heisenberg.IsVacuum.Model (Fock.realHeisenberg (realSigns E (homSigns r r)))) : ℝ :=
  ‖ramifiedThetaIntegral X X 𝔠 v (stdColDatum 𝔠.semilocalChar 1) 1‖ ^ 2 / lValueProdInt 𝔠 (card m / 2)

/-- The two theta integrals on standard row and column data for a fixed character and coefficient. -/
def StandardExchangeAt {μ : NumberField.InfinitePlace E → ℤ} (𝔠 : SplitTameChar E μ) (σ : b ⊕ a ≃ m)
    (v : PairFock E r t) (y : PairFock E r t') (c : ℂ) : Prop :=
  ∀ z : Matrix b m (LocProd 𝔠.ramifiedPlaces), IsIntMatrix O z →
    ramifiedThetaIntegral X V 𝔠 v (stdRowDatum σ 𝔠.semilocalChar z) =
      c • conjugateRamifiedThetaIntegral X V' 𝔠 y (stdColDatum 𝔠.semilocalChar z)

end StandardData

end Exchange
