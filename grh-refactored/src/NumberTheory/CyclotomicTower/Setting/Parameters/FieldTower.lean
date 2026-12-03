module

public import NumberTheory.NumberFields.ClassField.Places.DecompositionCyclotomic
public import NumberTheory.NumberFields.General.NumberTheory.ImaginaryQuadraticField

/-!
# The field tower of the fixed parameters

Fix a multiple `q₀` of `1680` and a prime `d ≡ q₀/2 - 1 mod q₀`. The quadratic field is
`K = ℚ(√-d)`, and at level `s` the field `E` is formed by adjoining a primitive root of order
`q₁ = q₀ * towerDeg s` to `K`. The cyclotomic polynomial of this order is irreducible over `K`.
The embedding into the cyclotomic field of order `q₁ d` makes `E` abelian over `ℚ`.
The modulus `q₂` is `(q₀ d) ^ (s + 6)`, and `bigOmega` uses the logarithmic derivative of
`L(1, χ_K)` and the root discriminant of `E`.
-/

open ClassField Existence MatrixAlgebra NumberFields

@[expose] public section

noncomputable section

section Parameters

open NumberField Polynomial IsCyclotomicExtension jacobiSym InfinitePlace IsAlgClosed cyclotomic
  NeZero IsMulCommutative

/-- The fixed parameters: a multiple `q₀` of `1680 = 16 · 3 · 5 · 7` and a prime `d` with
`d ≡ q₀/2 - 1 mod q₀`. The congruence is stated as: `q₀` divides `2 (d + 1)` but not `d + 1`.
The first part forces `q₀ ≠ 0`; as `q₀` is even, it says that `q₀/2` divides `d + 1`, and the
second part says that the quotient is odd. The exponent `ε` of the scales is not a field: it enters
only the existence of admissible data (`New.eventually_exists_data`). -/
@[local grind]
structure CyclotomicTower.Parameters where
  /-- The modulus `q₀`. -/
  q₀ : ℕ
  /-- The prime `d` with `K = ℚ(√-d)`. -/
  d : ℕ
  /-- `q₀` is a multiple of `1680 = 16 · 3 · 5 · 7`. -/
  dvd_q₀ : 1680 ∣ q₀
  /-- `d` is prime. -/
  d_prime : d.Prime
  /-- `d ≡ q₀/2 - 1 mod q₀`, stated as: `q₀` divides `2 (d + 1)` but not `d + 1`. -/
  q₀_dvd_and_not_dvd : q₀ ∣ 2 * (d + 1) ∧ ¬q₀ ∣ d + 1

namespace CyclotomicTower.Parameters

variable (P : Parameters) (s : ℕ)

instance : NeZero P.q₀ := ⟨by grind [zero_dvd_iff]⟩

/-- The prime `d` is congruent to 7 modulo 8: `d + 1` is an odd multiple of `q₀/2`, and `16` divides
`q₀`. -/
@[local grind! .]
instance instPrimeSevenModEight : PrimeSevenModEight P.d where
  out := P.d_prime
  mod_eight := by grind [→ dvd_trans]

/-- The number `l₀`: for `s ≥ 1`, the least power of `3` above `27 s`. -/
def _root_.CyclotomicTower.l₀ (s : ℕ) : ℕ := 3 ^ (Nat.log 3 s + 4)

lemma _root_.CyclotomicTower.mul_lt_l₀ (s : ℕ) : 27 * s < l₀ s := by
  have h_log : s < 3 ^ (Nat.log 3 s + 1) := Nat.lt_pow_succ_log_self (by norm_num) s
  rw [l₀, pow_add] at *
  omega

lemma _root_.CyclotomicTower.l₀_le_mul {s : ℕ} (hs : s ≠ 0) : l₀ s ≤ 81 * s := by
  have h_log : 3 ^ Nat.log 3 s ≤ s := Nat.pow_log_le_self 3 hs
  rw [l₀, pow_add]
  omega

/-- The ratio `q₁ / q₀ = 3 l₀ 2 ^ s`; see `towerDeg_eq`. -/
def _root_.CyclotomicTower.towerDeg : ℕ := 3 ^ (Nat.log 3 s + 5) * 2 ^ s
  deriving NeZero

lemma _root_.CyclotomicTower.towerDeg_eq (s : ℕ) : towerDeg s = 3 * l₀ s * 2 ^ s := by
  rw [towerDeg, l₀, ← pow_succ']

/-- The order `q₁ = q₀ * towerDeg s` of the root of unity `ζ` that generates `E` over `K`. -/
abbrev q₁ : ℕ := P.q₀ * towerDeg s

lemma two_dvd_q₀ : 2 ∣ P.q₀ := (by norm_num : 2 ∣ 1680).trans P.dvd_q₀

lemma three_dvd_q₀ : 3 ∣ P.q₀ := (by norm_num : 3 ∣ 1680).trans P.dvd_q₀

/-- Let `P : Parameters` consist of the modulus `q₀` and the prime `d ≡ q₀/2 - 1 mod q₀`. Every
prime `p` dividing `P.q₁ s = q₀ * towerDeg s`, where `towerDeg s` is a power of `3` times `2 ^ s`,
divides `(d + 1) / 4`, the norm of `(1 + √-d) / 2`. -/
lemma dvd_d_add_one_div_four_of_dvd_q₁ {p s : ℕ} (hp : p.Prime) (hp_dvd : p ∣ P.q₁ s) :
    p ∣ (P.d + 1) / 4 := by
  -- The primes of `towerDeg s` are among `2` and `3`, and both divide `q₀`.
  have h_dvd_q₀ : p ∣ P.q₀ := by
    obtain h_left | h_three | h_two := (hp.dvd_mul.1 hp_dvd).imp_right hp.dvd_mul.1
    · exact h_left
    · exact (hp.dvd_of_dvd_pow h_three).trans P.three_dvd_q₀
    · exact (hp.dvd_of_dvd_pow h_two).trans P.two_dvd_q₀
  have h_mod_eight : P.d % 8 = 7 := PrimeSevenModEight.mod_eight
  have h_dvd : p ∣ 2 * (P.d + 1) := h_dvd_q₀.trans P.q₀_dvd_and_not_dvd.1
  -- As `d % 8 = 7`, this number is `2 ^ 3` times the even number `(d + 1) / 4`.
  rw [show 2 * (P.d + 1) = 2 ^ 3 * ((P.d + 1) / 4) by omega] at h_dvd
  obtain h_two | h_quot := hp.dvd_mul.1 h_dvd
  · exact (hp.dvd_of_dvd_pow h_two).trans (by omega)
  · exact h_quot

/-- The prime `d` exceeds `64`, as `2 (d + 1)` is a positive multiple of `q₀ ≥ 1680`. -/
lemma sixty_four_lt_d : 64 < P.d := by
  have h_le : 1680 ≤ 2 * (P.d + 1) := Nat.le_of_dvd (by omega)
    (P.dvd_q₀.trans P.q₀_dvd_and_not_dvd.1)
  omega

/-- Let `P : Parameters` consist of the modulus `q₀` and the prime `d ≡ q₀/2 - 1 mod q₀`. For every
prime `p` dividing `P.q₁ s = q₀ * towerDeg s`, the Legendre symbol `chiK d p = (p / d)` is `1`,
which is the criterion for `p` to split in `K = ℚ(√-d)`. -/
lemma chiK_eq_one_of_dvd {p s : ℕ} (hp : p.Prime) (hp_dvd : p ∣ P.q₁ s) : chiK P.d p = 1 := by
  -- The Jacobi symbol `(p / d)` depends on `d` only modulo `4 p`, and `d ≡ -1 mod 4 p`.
  have hp_pos : 0 < p := hp.pos
  have h_mod_eight : P.d % 8 = 7 := PrimeSevenModEight.mod_eight
  have h_dvd : 4 * p ∣ P.d + 1 := Nat.mul_dvd_of_dvd_div (by omega)
    (P.dvd_d_add_one_div_four_of_dvd_q₁ hp hp_dvd)
  have h_mod : P.d % (4 * p) = 4 * p - 1 := (Nat.mod_eq_sub_iff one_pos (by omega)).2 h_dvd
  have h_cast : (4 * p : ℤ) = 1 + (4 * p - 1 : ℕ) := by omega
  calc chiK P.d p = jacobiSym p (4 * p - 1) := by
        rw [chiK_eq_legendreSym, legendreSym.to_jacobiSym,
          mod_right' p (Nat.odd_iff.2 (by omega)), h_mod]
    -- the factor `4` is a square prime to the odd modulus
    _ = jacobiSym (4 * p : ℤ) (4 * p - 1) := by
        rw [← div_four_left (a := 4 * p) (by omega) (by omega),
          Int.mul_ediv_cancel_left _ four_ne_zero]
    _ = 1 := by rw [h_cast, mod_left' (Int.add_emod_right 1 _), one_left]

/-- A prime that does not split in `K = ℚ(√-d)`, that is `χ_K(p) ≠ 1`, is at least `5`. -/
lemma five_le_of_chiK_ne_one {p : ℕ} (hp : p.Prime) (h_ne : chiK P.d p ≠ 1) : 5 ≤ p := by
  -- Every prime below `5` divides `1680`, hence `q₀` and `q₁`.
  by_contra h_lt
  have h_dvd : p ∣ 1680 := by
    have hp_two := hp.two_le
    interval_cases p <;> trivial
  exact h_ne (P.chiK_eq_one_of_dvd hp (h_dvd.trans (P.dvd_q₀.mul_right (towerDeg 0))))

/-! ### The fields `K` and `E` -/

/-- The imaginary quadratic field K = ℚ(i√d), as a subfield of ℂ. -/
abbrev K : IntermediateField ℚ ℂ := QuadField P.d

/-- The number `q₂ = (q₀ d) ^ (s + 6)`, a multiple of `q₁ d`; the three primes of the data are `≡ 1`
modulo its square. -/
def q₂ : ℕ := (P.q₀ * P.d) ^ (s + 6)
  deriving NeZero

/-- Let `P` consist of the modulus `q₀` and the prime `d`. The product `q₁ d`, where
`q₁ = q₀ * towerDeg s = q₀ * 3 ^ (⌊log₃ s⌋ + 5) * 2 ^ s` is the order of `ζ`, divides
`q₂ = (q₀ d) ^ (s + 6)`. -/
lemma q₁_mul_d_dvd_q₂ {P : Parameters} {s : ℕ} : q₁ P s * P.d ∣ P.q₂ s := by
  have h_six : 3 * 2 ∣ P.q₀ * P.d := ((by norm_num : 3 * 2 ∣ 1680).trans P.dvd_q₀).mul_right _
  calc P.q₁ s * P.d = P.q₀ * P.d * (3 ^ (Nat.log 3 s + 5) * 2 ^ s) := mul_right_comm ..
    _ ∣ P.q₀ * P.d * (3 ^ (s + 5) * 2 ^ (s + 5)) := by grw [Nat.log_le_self, ← s.le_add_right 5]
    _ ∣ P.q₀ * P.d * (P.q₀ * P.d) ^ (s + 5) := by grw [← mul_pow, h_six]
    _ = P.q₂ s := (pow_succ' ..).symm

lemma coprime_q₁_d : (P.q₁ s).Coprime P.d := by
  -- If the prime `d` divided `q₁` then `chiK d d = 1`, but the character vanishes at `d`.
  refine (P.d_prime.coprime_iff_not_dvd.2 fun h_dvd ↦ ?_).symm
  simpa [chiK, ZMod.natCast_self] using P.chiK_eq_one_of_dvd P.d_prime h_dvd

/-- The field E = K(ζ) obtained from K by adjoining a primitive root of unity ζ of order q₁ = 3^c
2^s q₀. -/
def E : Type := CyclotomicField (P.q₁ s) P.K
  deriving Field, Algebra P.K, NumberField

/-- The infinite places of the field E = K(ζ) at level s; they carry the group structure of
Gal(E/K) (`CyclotomicTower.Parameters.galOfPlace`). -/
protected abbrev Φ : Type := InfinitePlace (P.E s)

/-- The real number exp(γ − Re L′/L(1, χ_K))·2π/rd_E, with γ Euler's constant and rd_E the
root discriminant of E. -/
def bigOmega : ℝ := Real.exp (chowlaSelbergConst P.d) * (2 * Real.pi / rootDiscr (P.E s))

instance : IsCyclotomicExtension {P.q₁ s} P.K (P.E s) := CyclotomicField.isCyclotomicExtension ..

/-- Let `P : Parameters` consist of the modulus `q₀` and the prime `d`, and let `s` be a natural
number. For `P.q₁ s = q₀ * towerDeg s`, the cyclotomic polynomial of order `P.q₁ s` is irreducible
over the quadratic field `P.K = ℚ(√-d)`. -/
lemma irreducible_cyclotomic : Irreducible (cyclotomic (P.q₁ s) P.K) := by
  -- Embed `K` in `M = ℚ(ζ_d)` and prove irreducibility over `M`: as `q₁` is prime to `d`, the field
  -- `L = M(ζ_{q₁})` has degree at least `φ(d) φ(q₁)` over `ℚ`, so at least `φ(q₁)` over `M`.
  let M : IntermediateField ℚ Ω := cycloField P.d
  let L : Type := CyclotomicField (P.q₁ s) M
  have hζ : IsPrimitiveRoot (zeta (P.q₁ s) M L) (P.q₁ s) := zeta_spec (P.q₁ s) M L
  have h_deg : P.d.totient * (P.q₁ s).totient ≤ P.d.totient * Module.finrank M L := by
    rw [← IsCyclotomicExtension.Rat.finrank P.d M, Module.finrank_mul_finrank,
      IsCyclotomicExtension.Rat.finrank P.d M]
    exact totient_mul_totient_le_finrank _ _ (P.coprime_q₁_d s) hζ
      ((zeta_spec P.d ℚ M).map_of_injective (algebraMap M L).injective)
  have h_finrank : Module.finrank M L = (minpoly M (zeta (P.q₁ s) M L)).natDegree := by
    simp [(hζ.powerBasis M).finrank]
  -- Hence the cyclotomic polynomial is the minimal polynomial of `ζ_{q₁}` over `M`.
  have h_assoc : Associated (minpoly M (zeta (P.q₁ s) M L)) (cyclotomic (P.q₁ s) M) := by
    apply associated_of_dvd_of_natDegree_le (minpoly.dvd_iff.2 (aeval_zeta ..)) (monic ..).ne_zero
    rw [natDegree_cyclotomic, ← h_finrank]
    exact Nat.le_of_mul_le_mul_left h_deg (Nat.totient_pos.2 (NeZero.pos P.d))
  -- Irreducibility descends along the embedding of `K` in `M` given by the Gauss sum.
  refine (monic (P.q₁ s) P.K).irreducible_of_irreducible_map
    (QuadField.embOfPrimitiveRoot P.d (zeta_spec P.d ℚ M)).toRingHom (cyclotomic (P.q₁ s) P.K) ?_
  simpa using h_assoc.irreducible (minpoly.irreducible (.of_finite M _))

/-- A chosen ℚ-algebra embedding of E = K(ζ), ζ of order q₁, into the cyclotomic field
ℚ(ζ_{q₁d}). -/
def toCycloField {P : Parameters} {s : ℕ} : E P s →ₐ[ℚ] cycloField (P.q₁ s * P.d) :=
  have hζ := zeta_spec (P.q₁ s * P.d) ℚ (cycloField (P.q₁ s * P.d))
  -- `ζ ^ q₁` is a primitive `d`-th root of unity, so the Gauss sum embeds `K`.
  let := (QuadField.embOfPrimitiveRoot P.d (hζ.pow NeZero.one_le rfl)).toAlgebra
  -- `ζ ^ d` is a primitive `q₁`-th root of unity: the cyclotomic polynomial of order `q₁` splits.
  (SplittingField.lift _ (by
    simp [cyclotomic_eq_prod_X_sub_primitiveRoots (hζ.pow one_le (mul_comm ..))])).toRatAlgHom

instance : IsAbelianGalois ℚ (P.E s) := (isAbelianGalois {P.q₁ s * P.d} ..).of_algHom toCycloField

instance : IsAbelianGalois P.K (P.E s) := .tower_top ℚ ..

instance : IsTotallyComplex (P.E s) := isTotallyComplex_of_algebra P.K _

/-- The number `bigOmega P s`, which is `exp (chowlaSelbergConst d) * 2π / rootDiscr E`, is
positive. Here `chowlaSelbergConst d` is `γ - Re L'/L(1, χ_K)`, with `γ` Euler's constant. -/
lemma bigOmega_pos {P : Parameters} {s : ℕ} : 0 < bigOmega P s := by
  simp [bigOmega, rootDiscr_pos, Real.pi_pos, Real.exp_pos]

end CyclotomicTower.Parameters

end Parameters

end
