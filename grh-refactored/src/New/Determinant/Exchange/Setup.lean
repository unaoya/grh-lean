module

public import Lib.Adelic.AdelicMatrixSpaces.MatrixConstructions
public import Lib.SiegelWeil.Tower.FiniteTateIntegral
public import Lib.Weil.DualPairIntegrals.ThetaIntegrals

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
| `gap` | Nonnegative half rank difference at the bottom. The signed index up the tower is `exchangeIndex`. |
| `X` | Upper common space in the tower. When two splittings are passed together, `A` splits the common space and `targetSplit` splits the row-side partner. |
| `A`, `S` | Adapted splitting of the common space, and set of ramified finite places, respectively. |
| `σ` | Index equivalence ordering the column partner's indices before the row partner's. Block orderings of signed spaces are named for the space they order. |
| `γ` | Character-dependent nonzero coefficient of the large-side constant term in plane descent. Use `rankCharacter` for the rank-twisted character. |
| `κ` | The comparison of the real period with the polynomial pairing in the square. Write `vacuum` for the lower-rank vacuum factor. |
| `ν`, `μ` | The automorphic character of the norm-one ideles and its integral weight at the infinite places. |
| `halfRank` | Half the even rank in the construction at infinity. |
| `K`, `C` | Positive multiplier of the L-value product in the exchange, and real analytic bound, respectively. Use `planeSize` for the scale in plane descent. |
| `ρ'` | `finiteLevelPeriodWeight`: the real period weight restricted to the finite block translates of the standard level. |
| `d₀` | `scaledPartnerDeterminant`: the determinant of the scaled basis of the column-side partner. |
| `κ₀` | `periodVacuumFactor`: the large-to-small vacuum ratio times `√(ideleAbs d₀) ^ card n`. |
| `R`, `ε` | The unfolding factor of `ρ'` and the row datum scalar of the adapted frame, respectively. |
| `c`, `periodScale` | `periodExchangeCoefficient` is `R * (κ₀ * ε * ν^E(d₀) * I₀)`. `periodExchangeScale` is `‖R * κ₀‖`. |
| `M` | Domain submodule of an equivariant linear lift. Write `naturalWeight` when a natural weight is used as a polynomial exponent. |
-/

@[expose] public section

namespace New.Exchange

open Fintype

/-- The signed index of the exchange. At the bottom of the tower it is half the rank difference
between the two spaces being integrated over. -/
abbrev exchangeIndex (commonRank targetRank : ℕ) : ℤ :=
  (targetRank : ℤ) - (commonRank : ℤ) / 2

/-- The weight of the rank-twisted inverse character on the common space. -/
abbrev exchangeWeight {ι : Type*} (commonRank : ℕ) (μ : ι → ℤ) : ι → ℤ :=
  fun τ ↦ (commonRank / 2 : ℕ) - μ τ

/-- The rank and weight inequalities on the common space. -/
structure ExchangeRange {n ι : Type*} [Fintype n] (signs : n → ℤˣ) (μ : ι → ℤ) : Prop where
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

end New.Exchange
