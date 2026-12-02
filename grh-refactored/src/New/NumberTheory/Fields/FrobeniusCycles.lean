module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Lib.Base

/-!
# Cycles of ring maps related by Frobenius
-/

@[expose] public section

namespace New

/-- A Frobenius cycle: a prime `p` with `P = p ^ frobExp ≥ 5`, where the residue field of `W` has
`P ^ N` elements. It also gives ring maps `embedding s : W → R` for `s` in `ℤ/N`, alternately even
and odd, with `embedding (s + 1) ≡ embedding s ^ P` modulo `p`, and an element `sqrtPrime` of `R`
with `sqrtPrime ^ 2 = p`. -/
structure FrobeniusCycle (N : ℕ) (W R : Type) [CommRing W] [IsLocalRing W] [CommRing R] where
  /-- The prime `p`. -/
  p : ℕ
  /-- The exponent `frobExp`, with `P = p ^ frobExp`. -/
  frobExp : ℕ
  /-- The ring maps `ι_s : W → R`, one for each letter `s ∈ ℤ/N`. -/
  embedding : ZMod N → W →+* R
  /-- Whether the letter `s` is even (`true`) or odd (`false`). -/
  isEven : ZMod N → Bool
  /-- A square root of `p` in `R`. -/
  sqrtPrime : R
  /-- `p` is prime. -/
  prime : p.Prime
  /-- `P = p ^ frobExp` is at least `5`. -/
  five_le_P : 5 ≤ p ^ frobExp
  /-- `sqrtPrime ^ 2 = p` in `R`. -/
  sqrtPrime_sq : sqrtPrime ^ 2 = p
  /-- `embedding (s + 1) ≡ embedding s ^ P` modulo `p`. -/
  frobenius_congr (s : ZMod N) (x : W) : (p : R) ∣ embedding (s + 1) x - embedding s x ^ p ^ frobExp
  /-- Even and odd letters alternate. -/
  isEven_succ (s : ZMod N) : isEven (s + 1) = !isEven s
  /-- The residue field of `W` has `(p ^ frobExp) ^ N` elements. -/
  card_residueField : Nat.card (IsLocalRing.ResidueField W) = (p ^ frobExp) ^ N

end New
