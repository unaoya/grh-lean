module

public import KeyTheorems.HeckeColength.BoundedDefect.DefectLatticePoints
public import Foundations.PowerSeries.General.Algebra.HomogeneousMonomials

/-!
# Dimension of the forms of bounded defect

The lattice-point count and the Pieri cone volume give the dimension bound.

## Relation to the literature

Source: new. Part of the proof of `HeckeColength.FrobeniusCycle.elementary_divisors`, shown for
this proof.
-/

open Analysis FormalSeries MatrixAlgebra NumberFields SchurModule

@[expose] public section



/-! ## The volume of a slab and the dimension of the forms of bounded defect -/

section BoundedDefect

open Finset Module MeasureTheory Measure Real Nat Subgroup Set Matrix

namespace HeckeColength

variable {N k : ℕ}
  {W K : Type} [NeZero N] [CommRing W] [IsLocalRing W] [Field K]

/-- The image of `ν` under `MatrixAlgebra.permStep` with trivial permutations, that is, the vector
`± (P ν (b, s + 1) - ν (b, s))` with the sign `+` at even letters, has defect at most `0` along all
simple roots if and only if `ν` lies in `MatrixAlgebra.pieriCone`, the cone of Pieri's inequalities in the
coordinates `ν`. The index `a'` does not matter, as the bound is `0` at every root. -/
lemma FrobeniusCycle.permStep_mem_defectCone_iff (T : FrobeniusCycle N W K) {a' : Fin k}
    (ν : Fin k × ZMod N → ℝ) :
    permStep T.isEven T.P 1 ν ∈ T.defectCone a' 0 ↔ ν ∈ pieriCone T.isEven (T.P : ℝ) := by
  change (∀ (i : ZMod N) (b b' : Fin k), b.val + 1 = b' →
      T.defectWeight i b b' ⬝ᵥ permStep T.isEven T.P 1 ν ≤ if b = a' then (0 : ℝ) else 0) ↔
    ∀ (i : ZMod N) (b b' : Fin k), b.val + 1 = b' →
      permStep T.isEven T.P 1 ν ((if T.isEven i then b' else b), i) ≤ ν (b, i) - ν (b', i)
  refine forall₄_congr fun i b b' hb ↦ ?_
  rw [defectWeight_dotProduct_permStep, ite_self, sub_nonpos, rootVar]

/-- For a Frobenius cycle `T` with `q = T.P ^ N`, the cone `T.defectCone a 0` of Pieri's
inequalities fills the part `∏ (q - 1) / (q ^ (l + 1) - 1)`, over `l < k`, of the volume of every
slab of vectors `β ≥ 0` with degrees in `[D s - 1, D s]`. -/
lemma FrobeniusCycle.prod_mul_volume_defectCone_inter_degreeSlab (T : FrobeniusCycle N W K)
    {a : Fin k} (D : ZMod N → ℝ) :
    (∏ l : Fin k, (((T.P : ℝ) ^ N) ^ (l.val + 1) - 1) / (T.P ^ N - 1)) *
      volume.real (T.defectCone a 0 ∩ degreeSlab k D) = volume.real (degreeSlab k D) :=
  prod_mul_volume_real_inter_degreeSlab T.one_lt_P D T.permStep_mem_defectCone_iff

/-- Few forms have bounded defect. Let `T` be a Frobenius cycle from the local ring `W` to the field
`K` of characteristic `T.p`: ring maps `ι s : W → K`, one for each letter `s ∈ ℤ/N`, with
`ι (s + 1) ≡ ι s ^ P` modulo the prime `T.p`. Here `P = T.P` is a power of `T.p`, the residue field
of `W` has `q = T.q = P ^ N` elements, and the letters are alternately even and odd (`T.isEven`). A
matrix `g ∈ GL_k(W)` acts on polynomials in the variables `x (b, s)`, `b < k`, by the linear
substitution `T.polyAction g`, given in the letter `s` by `ι s g` for even `s` and by `ι s` of the
inverse transpose of `g` for odd `s`. The defect of a vector `β` indexed by
`(b, s) ∈ Fin k × ZMod N`, at the letter `i` along the root `(b, b')`, is the linear form with
coefficients `T.defectWeight i b b'`, namely
`β v + ∑ s, ± P ^ ((s - i) mod N) * (β (b', s) - β (b, s)) / (q - 1)`, with the sign `+` at even
`s`, and `v = (b', i)` for even `i`, `v = (b, i)` for odd `i`. Let `a' = a + 1` and `t ≥ 2 (k + 1)`,
and let `L = levi W (twoBlock k a')` be the group of block diagonal matrices with blocks `a'` and
`k - a'`. Let `S = T.defectConditions n a a' ⊥ (3 t)` be the space of forms of degree `n` in each
letter whose translates by `L` have coefficient in the ideal `⊥`, that is `0`, at every exponent of
defect above `3 t` along `(a, a')` at some letter. Let `θ ≤ 1`, and let `n > 0` satisfy
`8 N k t P ^ (2 a') ≤ θ n`. Then the index in `GL_k(W)` of the parahoric subgroup of these blocks
(upper right block in the maximal ideal) times `dim S` is at most `1 + θ` times the number of
`N`-tuples of monomials of degree `n` in `k` variables. -/
lemma FrobeniusCycle.index_mul_finrank_defectConditions_le (T : FrobeniusCycle N W K) {a a' : Fin k}
    [CharP K T.p] (ha : a.val + 1 = a') {n t : ℕ} {θ : ℝ} (hn : 0 < n) (ht : 2 * (k + 1) ≤ t)
    (hθ : θ ≤ 1) (h_large : 8 * N * k * t * T.P ^ (2 * a'.val) ≤ θ * n) :
    (parahoric W (twoBlock k a')).index * finrank K (T.defectConditions n a a' ⊥ (3 * t)) ≤
      (1 + θ) * Fintype.card (Monomials (Fin k) n) ^ N := by
  -- The index times the number of flags of the Levi subgroup is at most the number of all flags,
  -- which cancels the share of the cone in the slab. The degrees of the slab are at most `n + E`.
  obtain ⟨D, hD, h_flags⟩ := T.exists_defectSlabDegrees ha n ht
  set E : ℝ := 4 * t * T.P ^ (2 * a'.val) with hE_def
  have hE_le : 2 * N * k * E ≤ θ * n := by linarith
  have hE : 0 ≤ E := by positivity
  have hn_real : (0 : ℝ) < n := cast_pos.2 hn
  have h_deg (s : ZMod N) : D s ≤ rexp (E / n) * n :=
    calc D s ≤ (E / n + 1) * n := (hD s).2.trans_eq (by field)
      _ ≤ rexp (E / n) * n := mul_le_mul_of_nonneg_right (add_one_le_exp _) hn_real.le
  clear_value E -- the estimates below treat `E` as an atom
  obtain _ | k' := k
  · exact a.elim0
  let x : ℝ := N * (k' * (E / n))
  have h_exp : rexp x ≤ 1 + θ := by
    have hx_le : 2 * x ≤ θ :=
      calc 2 * x = 2 * N * k' * E / n := by ring
        _ ≤ 2 * N * (k' + 1 : ℕ) * E / n := by gcongr; exact k'.le_succ
        _ ≤ θ := (div_le_iff₀ hn_real).2 hE_le
    have h_bound : rexp x ≤ 1 + x * 2 := by
      simpa [one_add_one_eq_two] using
        exp_bound' (show 0 ≤ x by positivity) (show x ≤ 1 by linarith) one_pos
    linarith
  calc ((parahoric W (twoBlock (k' + 1) a')).index *
          finrank K (T.defectConditions n a a' ⊥ (3 * t)) : ℝ)
      ≤ (parahoric W (twoBlock (k' + 1) a')).index *
          (parahoric W Fin.val).relIndex (levi W (twoBlock (k' + 1) a')) *
          volume.real (T.defectCone a 0 ∩ degreeSlab (k' + 1) D) := by grw [h_flags, mul_assoc]
    _ ≤ volume.real (degreeSlab (k' + 1) D) := by
        let : Finite (IsLocalRing.ResidueField W) := T.finite_residueField
        grw [index_mul_relIndex_le, T.card_residueField, Nat.cast_pow,
          T.prod_mul_volume_defectCone_inter_degreeSlab]
    _ ≤ rexp x * (n ^ k' / k' !) ^ N := by
        refine (ENNReal.toReal_le_of_le_ofReal (b := ((rexp (E / n) * n) ^ k' / k' !) ^ N)
          (by positivity) ?_).trans_eq ?_
        · rw [ENNReal.ofReal_pow (by positivity), ← enorm_of_nonneg (by positivity)]
          exact volume_degreeSlab_le h_deg
        · rw [mul_pow, mul_div_assoc, mul_pow, ← exp_nat_mul, ← exp_nat_mul]
    _ ≤ (1 + θ) * Fintype.card (Monomials (Fin (k' + 1)) n) ^ N := by
        gcongr
        · exact (exp_pos _).le.trans h_exp
        · exact pow_div_factorial_le_card_monomials k' n

end HeckeColength

end BoundedDefect
