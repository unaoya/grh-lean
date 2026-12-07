module

public import Representations.UnitaryGroups.Weil.Periods.Grading
public import Foundations.LinearAlgebra.Adelic.Unitary.NegativeSignCounts
public import Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosedLocalInstances

/-!
# Graded lattice bases and Gram matrices

The graded lattice basis combines the positive block and the string. Its Gram matrix is unimodular, and the ordered frame puts the complex Gram matrix into the prescribed signs.
-/

open Analysis DiscreteSeries FormalSeries MatrixAlgebra NumberFields UnitaryGroups

namespace UnitaryGroups.Grading
end UnitaryGroups.Grading

@[expose] public section


open Exchange

noncomputable section

section LatticeAndTorsionDefs

open Matrix Valued

namespace AutomorphicForm

variable {E R X' ι : Type*} [DecidableEq X'] [Field E] [CMType E] [Fintype ι]
  [DecidableEq ι] {ε : ι → ℤˣ} {s : ℕ} {N : E} [CommRing R] [StarRing R] {V : Space E ι ε}

/-- A basis matrix (the basis vectors are its columns), for `X = X' ⊕ Unit` and a string of `s`
vectors, indexed by `ι` through `e`; write `π̄ = star π` and `ā = star a`. For odd `s`: the vectors
of `X'` are unchanged, the last vector `y` of `X` is replaced by `y / π̄ + u z / (π π̄)` with `z`
the middle vector of the string, and each string vector is multiplied by `u`. For even `s`:
diagonal, `1` on `X`, `u a⁻¹` on the first half of the string and `u ā` on the second half. -/
def gradedLatticeBasis (e : (X' ⊕ Unit) ⊕ Fin s ≃ ι) (a π : Rˣ) (u : unitary R) : Matrix ι ι R :=
  reindex e e
    (fromBlocks (if Odd s then diagonal (1 ⊕ᵥ fun _ : Unit ↦ ((star π)⁻¹ : Rˣ).val) else 1) 0
      (of fun b : Fin s ↦
        0 ⊕ᵥ fun _ : Unit ↦ if b = b.rev then (u : R) * ((star π * π)⁻¹ : Rˣ).val else 0)
      (diagonal fun b : Fin s ↦
        (u : R) * if Odd s then 1 else if 2 * (b : ℕ) < s then (a⁻¹ : Rˣ).val else star (a : R)))

open UnitaryGroups.Grading in
/-- Let `Y` present the hermitian space `V` as `X' ⊕ Unit` plus a string of `s` vectors. The
condition says that the finite frame `V.xFin` spans the same `Ô`-lattice as the basis
`AutomorphicForm.gradedLatticeBasis Y.indexEquiv a π u`: the two differ by some `k` in `GL(Ô)`. -/
def _root_.UnitaryGroups.Grading.SpansLattice (Y : Grading V N (X' ⊕ Unit) s) (a π : (𝔸f E)ˣ) (u : unitary (𝔸f E)) :
    Prop :=
  ∃ k ∈ intGL ι (Ô E), V.xFin.val = gradedLatticeBasis Y.indexEquiv a π u * k.val

end AutomorphicForm

end LatticeAndTorsionDefs

namespace AutomorphicForm.Seesaw

open Matrix Fintype Exchange

variable {R X ι : Type _} [DecidableEq X] {s N : ℕ} [CommRing R]

/-- The reversal Gram block on the string, with middle entry `-p` when the length is odd. -/
def stringReversalGram {K : Type*} [CommRing K] (s : ℕ) (p : K) : Matrix (Fin s) (Fin s) K :=
  of fun b c ↦ if b = c.rev then (if b = c then -p else 1) else 0

/-- The block coupling the final unit vector to the middle of the string by `-1`. -/
def stringMiddleCoupling {K : Type*} [CommRing K] (X : Type*) (s : ℕ) :
    Matrix (X ⊕ Unit) (Fin s) K :=
  of (0 ⊕ᵥ fun _ b ↦ if b = b.rev then -1 else 0)

/-- A form on `X ⊕ Unit` plus a string of `s` vectors, by blocks: identity on `X`; string vectors
paired antidiagonally to `1`, with `-p` in the middle; for odd `s` the vector of `Unit` has norm
`q` and pairs to `-1` with the middle vector (for even `s` it is a unit vector orthogonal to the
string). -/
def gluedGram {K : Type*} [CommRing K] (p q : K) :
    Matrix ((X ⊕ Unit) ⊕ Fin s) ((X ⊕ Unit) ⊕ Fin s) K :=
  let C : Matrix (X ⊕ Unit) (Fin s) K := stringMiddleCoupling X s
  fromBlocks (diagonal (1 ⊕ᵥ fun _ : Unit ↦ if Odd s then q else 1)) C Cᵀ
    (stringReversalGram s p)

/-- For odd `s`, the reversal `c ↦ s - 1 - c` of `Fin s` fixes exactly the middle index. -/
lemma eq_rev_iff_of_odd (hs : Odd s) (c : Fin s) : c = c.rev ↔ c = ⟨s / 2, by grind⟩ := by grind

/-- For even `s`, the reversal `c ↦ s - 1 - c` of `Fin s` has no fixed point. -/
lemma ne_rev_of_not_odd (hs : ¬ Odd s) (c : Fin s) : c ≠ c.rev := by grind

/-- A ring homomorphism carries `gluedGram p q` to the form with parameters `(f p, f q)`. -/
lemma map_gluedGram {K L : Type*} [CommRing K] [CommRing L] (f : K →+* L) (p q : K) :
    (gluedGram p q).map f = gluedGram (X := X) (s := s) (f p) (f q) := by
  ext ((i | i) | b) ((j | j) | c) <;> simp [gluedGram, stringMiddleCoupling, stringReversalGram, apply_ite f, diagonal_apply]

/-- The matrices `gluedGram p 0` and `gluedGram 0 p` multiply to `1`. -/
lemma gluedGram_mul_eq_one [Fintype X] {K : Type*} [CommRing K] (p : K) :
    gluedGram (X := X) (s := s) p 0 * gluedGram 0 p = 1 := by
  -- The product is computed block by block, by cases on whether there is a middle vector; `A r`,
  -- `C` and `J r` name the blocks of `gluedGram`.
  let J := stringReversalGram s (K := K)
  let A (r : K) : Matrix (X ⊕ Unit) (X ⊕ Unit) K :=
    diagonal (1 ⊕ᵥ fun _ : Unit ↦ if Odd s then r else 1)
  let C : Matrix (X ⊕ Unit) (Fin s) K := stringMiddleCoupling X s
  suffices (A 0 * A p + C * Cᵀ = 1 ∧ A 0 * C + C * J 0 = 0 ∧ Cᵀ * C + J p * J 0 = 1) ∧
      Cᵀ * A p + J p * Cᵀ = 0 by
    simp only [A, C, J] at this
    simp only [gluedGram, fromBlocks_multiply, this, fromBlocks_one]
  by_cases hs : Odd s
  · constructor
    · simp [A, C, J, stringMiddleCoupling, stringReversalGram, hs, eq_rev_iff_of_odd hs,
        ← ext_iff, mul_apply, one_apply, diagonal]
      grind
    · simp [A, C, J, stringMiddleCoupling, stringReversalGram, hs, eq_rev_iff_of_odd hs,
        ← ext_iff, mul_apply, diagonal, ← Fin.rev_eq_iff]
      grind
  · simp [A, C, J, stringMiddleCoupling, stringReversalGram, hs, ne_rev_of_not_odd hs,
      ← ext_iff, mul_apply, one_apply, diagonal]
    grind

/-- A ring homomorphism carries the graded Gram matrix with parameter `r` to the one with `f r`. -/
lemma map_gradedGram (e : (X ⊕ Unit) ⊕ Fin s ≃ ι) {S : Type*} [CommRing S] (f : S →+* R) (r : S) :
    (gradedGram e r).map f = gradedGram e (f r) := by
  simp [gradedGram, ← ext_iff, reindex_equiv e, apply_ite f, one_apply]

/-- The image of the graded Gram matrix `UnitaryGroups.gradedGram e N`, with `N` a natural number, under a
ring homomorphism `f` into a star ring is hermitian. -/
lemma isHermitian_map_gradedGram_natCast (e : (X ⊕ Unit) ⊕ Fin s ≃ ι) {S : Type*} [CommRing S]
    [StarRing R] (f : S →+* R) :
    ((gradedGram e (N : S)).map f).IsHermitian := by
  -- The blocks are `1`, `0`, `0` and a symmetric matrix with entries fixed by `star`.
  rw [map_gradedGram, map_natCast]
  refine (isHermitian_one.fromBlocks (by simp) (.ext fun b c ↦ ?_)).submatrix e.symm
  have h_rev : c = b.rev ↔ b = c.rev := by rw [eq_comm, Fin.rev_eq_iff]
  have h_eq : c = b ↔ b = c := eq_comm
  change star (if c = b.rev then (if c = b then -(N : R) else 1) else 0) =
    if b = c.rev then (if b = c then -(N : R) else 1) else 0
  simp only [h_rev, h_eq, apply_ite star, star_neg, star_natCast, star_one, star_zero]

variable [Fintype X] [Fintype ι]

omit [Fintype X] in
/-- Let `e` index `X ⊕ Unit` and a string of `s` vectors by `ι`. Let `J = UnitaryGroups.gradedGram e N` be the
form that is the identity on `X ⊕ Unit` and pairs string vectors `b` and `s - 1 - b` to `1`, or to
`-N` if they are equal, carried from `S` to the star ring `R` by `f`; write `π̄ = star π` and
`ā = star a`. The columns of `B = AutomorphicForm.gradedLatticeBasis e a π u` are the basis vectors, changed as
follows. For odd `s`, the string vectors are multiplied by `u` and the vector `y` of `Unit` becomes
`y / π̄ + u z / (π π̄)`, with `z` the middle string vector. For even `s`, the first half of the
string is multiplied by `u a⁻¹` and the second half by `u ā`. If `N = π π̄` in `R`, then `Bᴴ J B`
is `gluedGram N 0`, reindexed by `e`. It agrees with `J` except that, for odd `s`, the vector of
`Unit` has norm `0` and pairs to `-1` with the middle vector. -/
lemma gram_gradedLatticeBasis_eq_gluedGram (e : (X ⊕ Unit) ⊕ Fin s ≃ ι) {S : Type*} [CommRing S]
    [StarRing R] {f : S →+* R} (a : Rˣ) {π : Rˣ} (u : unitary R)
    (hN : f (N : S) = π * star (π : R)) :
    (gradedLatticeBasis e a π u)ᴴ * (gradedGram e (N : S)).map f * gradedLatticeBasis e a π u =
      reindex e e (gluedGram (N : R) 0) := by
  let : Fintype X := Fintype.ofInjective (e ∘ Sum.inl ∘ Sum.inl)
    (e.injective.comp (Sum.inl_injective.comp Sum.inl_injective))
  -- The blocks of the basis are `T`, `0`, `Z`, `D`; the form is `G` on the string.
  let T : Matrix (X ⊕ Unit) (X ⊕ Unit) R :=
    if Odd s then diagonal (1 ⊕ᵥ fun _ : Unit ↦ ((star π)⁻¹ : Rˣ).val) else 1
  let Z : Matrix (Fin s) (X ⊕ Unit) R := of fun b : Fin s ↦
    0 ⊕ᵥ fun _ : Unit ↦ if b = b.rev then (u : R) * ((star π * π)⁻¹ : Rˣ).val else 0
  let D : Matrix (Fin s) (Fin s) R := diagonal fun b : Fin s ↦
    (u : R) * if Odd s then 1 else if 2 * (b : ℕ) < s then (a⁻¹ : Rˣ).val else star (a : R)
  let G := (stringReversalGram s (N : S)).map f
  let C : Matrix (X ⊕ Unit) (Fin s) R := stringMiddleCoupling X s
  -- The unit `u` drops out as `ū u = 1`. For even `s` the factors `a⁻¹` and `ā` on partners in
  -- the string cancel; for odd `s` the last vector of `X ⊕ Unit` is glued, by `π π̄ = N`.
  have hu : star (u : R) * u = 1 := Unitary.coe_star_mul_self u
  have h_X : Tᴴ * T + Zᴴ * G * Z = diagonal (1 ⊕ᵥ fun _ ↦ if Odd s then 0 else 1) := by
    by_cases hs : Odd s
    · simp [T, Z, G, stringReversalGram, hs, eq_rev_iff_of_odd hs, apply_ite star, diagonal, ← ext_iff,
        mul_apply]
      grind [star_mul, star_one, Units.mul_inv, map_natCast]
    · simp [T, Z, G, stringReversalGram, hs, ne_rev_of_not_odd hs, diagonal, ← ext_iff, one_apply, mul_apply]
  have h_mixed : Zᴴ * G * D = C ∧ Dᴴ * G * Z = Cᵀ := by
    by_cases hs : Odd s
    · simp [Z, D, G, C, stringReversalGram, stringMiddleCoupling, hs, eq_rev_iff_of_odd hs, apply_ite star, diagonal, ← ext_iff, mul_apply]
      grind [star_mul, star_one, Units.mul_inv, map_natCast]
    · simp [Z, C, stringMiddleCoupling, ne_rev_of_not_odd hs, ← ext_iff, mul_apply]
  have h_string : Dᴴ * G * D = stringReversalGram s (N : R) := by
    simp [D, G, stringReversalGram, apply_ite star, diagonal, ← ext_iff, mul_apply]
    grind [star_mul, star_one, Units.mul_inv, map_natCast]
  have h_basis : gradedLatticeBasis e a π u = reindex e e (fromBlocks T 0 Z D) := rfl
  have h_form : (gradedGram e (N : S)).map f = reindex e e (fromBlocks 1 0 0 G) := by
    simp [gradedGram, G, stringReversalGram, ← ext_iff, reindex_equiv e, apply_ite f, one_apply]
  have h_blocks : (fromBlocks T 0 Z D)ᴴ * fromBlocks 1 0 0 G * fromBlocks T 0 Z D =
      fromBlocks (Tᴴ * T + Zᴴ * G * Z) (Zᴴ * G * D) (Dᴴ * G * Z) (Dᴴ * G * D) := by
    simp [fromBlocks_conjTranspose, fromBlocks_multiply]
  have h_gram : (fromBlocks T 0 Z D)ᴴ * fromBlocks 1 0 0 G * fromBlocks T 0 Z D =
      gluedGram (N : R) 0 := by
    simp only [h_blocks, h_X, h_mixed, h_string, gluedGram, C]
  simp [h_basis, h_form, ← h_gram]

variable [DecidableEq ι]

omit [Fintype X] in
/-- Let `e` index `X ⊕ Unit` and a string of `s` vectors by `ι`. Let `J = UnitaryGroups.gradedGram e N` be the
form that is the identity on `X ⊕ Unit` and pairs string vectors `b` and `s - 1 - b` to `1`, or to
`-N` if they are equal, carried from `S` to the star ring `R` by `f`. For units `a`, `π` and a
unitary `u` of `R`, the columns of `B = AutomorphicForm.gradedLatticeBasis e a π u` are the basis vectors,
changed as follows. For odd `s`, the string vectors are multiplied by `u` and the vector `y` of
`Unit` becomes `y / π̄ + u z / (π π̄)`, with `z` the middle string vector. For even `s`, the first
half of the string is multiplied by `u a⁻¹` and the second half by `u ā`. If `N = π π̄` in `R`,
then `Bᴴ J B` is unimodular over every subring `O` of `R`: it is hermitian and lies in `GL(O)`. -/
lemma isUnimodular_gradedLatticeBasis_gram {s N : ℕ} (e : (X ⊕ Unit) ⊕ Fin s ≃ ι) {S : Type*}
    {O : Subring R} [CommRing S] [StarRing R] {f : S →+* R} {a π : Rˣ} {u : unitary R}
    (hN : f (N : S) = π * star (π : R)) :
    IsUnimodular O ((gradedLatticeBasis e a π u)ᴴ * (gradedGram e (N : S)).map f *
      gradedLatticeBasis e a π u) := by
  let : Fintype X := Fintype.ofInjective (e ∘ Sum.inl ∘ Sum.inl)
    (e.injective.comp (Sum.inl_injective.comp Sum.inl_injective))
  -- The Gram matrix is `gluedGram N 0`, reindexed by `e`; it and its inverse `gluedGram 0 N` have
  -- entries in `O`.
  let B : Matrix ι ι R := gradedLatticeBasis e a π u
  let J : Matrix ι ι R := (gradedGram e (N : S)).map f
  let H (p q : O) : Matrix ι ι O := reindex e e (gluedGram p q)
  have h_hermitian : (Bᴴ * J * B).IsHermitian :=
    isHermitian_conjTranspose_mul_mul B (isHermitian_map_gradedGram_natCast e f)
  have h_inv : H N 0 * H 0 N = 1 := by simp [H, gluedGram_mul_eq_one]
  have h_gram : (H N 0).map O.subtype = Bᴴ * J * B := by
    simp only [B, J, H, gram_gradedLatticeBasis_eq_gluedGram e a u hN, reindex_apply,
      ← submatrix_map, map_gluedGram, map_natCast, map_zero]
  let w : GL ι O := .mkOfMulEqOne (H N 0) (H 0 N) h_inv
  exact ⟨h_hermitian, GeneralLinearGroup.map O.subtype w, ⟨w, rfl⟩, h_gram⟩

/-- The signs on a string of `s` vectors: `-1` at the first `⌊(s + 1) / 2⌋` indices and `1` at
the others. -/
def stringSign (s : ℕ) (b : Fin s) : ℤˣ := if (b : ℕ) < (s + 1) / 2 then -1 else 1

/-- A complex frame for a string of `s` vectors `e_b`, with `σ = stringSign s`. Column `b` is
`(σ b • e_b + e_{s - 1 - b}) / √2`. At the middle index `b = s - 1 - b` these two terms cancel,
as `σ b = -1`, and `e_b / √N` is added. -/
def stringFrame (s N : ℕ) : Matrix (Fin s) (Fin s) ℂ :=
  of fun a b : Fin s ↦
    (if a = b then ((stringSign s b / √2 : ℝ) : ℂ) else 0) +
      if a = b.rev then ((√2⁻¹ + if a = b then √N⁻¹ else 0 : ℝ) : ℂ) else 0

/-- On a string of `s` vectors `e_b`, take the form that pairs `e_b` and `e_{s - 1 - b}` to `1`, or
to `-N` if they are equal, with `N` a positive integer. Let `σ = stringSign s` be `-1` at the first
`⌊(s + 1) / 2⌋` indices and `1` at the others. The frame `stringFrame s N` has column `b` equal to
`(σ b • e_b + e_{s - 1 - b}) / √2`, or to `e_b / √N` if `b = s - 1 - b`. Its Gram matrix is the
diagonal matrix `MatrixAlgebra.signMatrix σ` of the signs `σ b`. -/
lemma gram_stringFrame_eq_signMatrix {s N : ℕ} (hN : 0 < N) :
    (stringFrame s N)ᴴ *
        (of fun a b : Fin s ↦ if a = b.rev then (if a = b then -(N : ℂ) else 1) else 0) *
        stringFrame s N =
      signMatrix (stringSign s) := by
  -- Away from the middle, columns `a` and `a.rev` span a hyperbolic plane, are orthogonal as their
  -- signs are opposite, and have norms `± 1`; the middle column has norm `-N / N = -1`.
  let σ (b : Fin s) : ℂ := stringSign s b
  let t : ℂ := (√2⁻¹ : ℝ)
  let r : ℂ := (√N⁻¹ : ℝ)
  have ht : t * t = 2⁻¹ := by simp [t, ← mul_inv, ← Complex.ofReal_mul]
  have hr : r * r * N = 1 := by simp [r, ← mul_inv, ← Complex.ofReal_mul, hN.ne']
  have hσ_mid (a : Fin s) (ha : a = a.rev) : σ a = -1 := by
    have h_lt : (a : ℕ) < (s + 1) / 2 := by grind
    simp [σ, stringSign, h_lt]
  have hσ_rev (a : Fin s) (ha : a ≠ a.rev) : σ a * σ a.rev = -1 := by
    have h_iff : (a.rev : ℕ) < (s + 1) / 2 ↔ ¬ (a : ℕ) < (s + 1) / 2 := by grind
    simp only [σ, stringSign, h_iff]
    by_cases h_lt : (a : ℕ) < (s + 1) / 2 <;> simp [h_lt]
  have h_col_mid (b : Fin s) (hb : b = b.rev) (i : Fin s) :
      stringFrame s N i b = if i = b then r else 0 := by
    by_cases hi : i = b <;> simp [stringFrame, ← hb, hi, r, σ, hσ_mid b hb, neg_div]
  have h_col (b : Fin s) (hb : b ≠ b.rev) (i : Fin s) :
      stringFrame s N i b = (if i = b then σ b * t else 0) + if i = b.rev then t else 0 := by
    by_cases hi : i = b <;> simp [stringFrame, hb, hi, t, σ, div_eq_mul_inv]
  have h_star (i b : Fin s) : star (stringFrame s N i b) = stringFrame s N i b := by
    simp [stringFrame, apply_ite star]
  ext a b
  suffices h_entry : ∑ i : Fin s, stringFrame s N i a *
      ((if i = i.rev then -(N : ℂ) else 1) * stringFrame s N i.rev b) = if a = b then σ a else 0 by
    rw [Matrix.mul_assoc]
    simpa [mul_apply, h_star, diagonal_apply, ← Fin.rev_eq_iff] using h_entry
  by_cases ha : a = a.rev
  · simp only [h_col_mid a ha, ite_mul, zero_mul, Fintype.sum_ite_eq', ← ha, hσ_mid a ha]
    by_cases hb : b = b.rev
    · -- Both columns are the middle one, and `r * (-N * r) = -1` by `hr`.
      rw [h_col_mid b hb]
      grind
    · -- Column `b` vanishes at the middle index.
      rw [h_col b hb]
      grind
  · simp only [h_col a ha, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Fintype.sum_ite_eq',
      Fin.rev_rev]
    by_cases hb : b = b.rev
    · -- The middle column vanishes at `a` and `a.rev`.
      simp only [h_col_mid b hb]
      grind
    · -- The entry is `2 * σ a * t * t = σ a` if `b = a` (`ht`), `(σ a * σ b + 1) * t * t = 0` if
      -- `b = a.rev` (`hσ_rev`), and `0` otherwise.
      simp only [h_col b hb]
      grind

/-- For `N = 1` the frame `stringFrame s N` is unitary. -/
lemma conjTranspose_stringFrame_one_mul_self : (stringFrame s 1)ᴴ * stringFrame s 1 = 1 := by
  ext a b
  simp [stringFrame, stringSign, mul_add, apply_ite star, one_apply, mul_apply,
    Finset.sum_add_distrib]
  split_ifs <;> first | lia | (norm_cast; grind)

omit [DecidableEq X] in
/-- The positive block and string have exactly half the string length, rounded up, in
negative signs. -/
lemma gradedGramSign_negCount :
    negCount ((1 : X ⊕ Unit → ℤˣ) ⊕ᵥ stringSign s) = (s + 1) / 2 := by
  rw [negCount_sumElim]
  simp [stringSign, negCount, card_fin_lt_of_le (show (s + 1) / 2 ≤ s by lia)]

/-- Number the positive block first and the string second. -/
def gradedGramIndexOrder (orderX : X ≃ Fin (card X)) :
    (X ⊕ Unit) ⊕ Fin s ≃ Fin (card X + 1 + s) :=
  (((orderX.sumCongr finOneEquiv.symm).trans finSumFinEquiv).sumCongr
    (Equiv.refl (Fin s))).trans finSumFinEquiv

/-- Match the signs of the positive block and string to the target signs in the supplied order. -/
def gradedGramSignMatching (e : (X ⊕ Unit) ⊕ Fin s ≃ ι) (orderX : X ≃ Fin (card X))
    {ε : ι → ℤˣ} (hε : negCount ε = (s + 1) / 2) : ι ≃ (X ⊕ Unit) ⊕ Fin s :=
  let order := gradedGramIndexOrder (s := s) orderX
  let sourceOrder := e.symm.trans order
  let := LinearOrder.lift' sourceOrder sourceOrder.injective
  let := LinearOrder.lift' order order.injective
  equivOfNegCountEq (b := (1 : X ⊕ Unit → ℤˣ) ⊕ᵥ stringSign s)
    (card_congr e.symm) (hε.trans gradedGramSign_negCount.symm)

omit [DecidableEq ι] in
omit [DecidableEq X] in
lemma gradedGramSignMatching_spec (e : (X ⊕ Unit) ⊕ Fin s ≃ ι) (orderX : X ≃ Fin (card X))
    {ε : ι → ℤˣ} (hε : negCount ε = (s + 1) / 2) :
    ((1 : X ⊕ Unit → ℤˣ) ⊕ᵥ stringSign s) ∘ gradedGramSignMatching e orderX hε = ε := by
  let order := gradedGramIndexOrder (s := s) orderX
  let sourceOrder := e.symm.trans order
  let := LinearOrder.lift' sourceOrder sourceOrder.injective
  let := LinearOrder.lift' order order.injective
  exact equivOfNegCountEq_spec (card_congr e.symm) (hε.trans gradedGramSign_negCount.symm)

/-- The graded frame is the identity on the positive block and the explicit string frame on the
string, reindexed by the ordered sign matching. -/
def gradedGramFrame (e : (X ⊕ Unit) ⊕ Fin s ≃ ι) (orderX : X ≃ Fin (card X)) (N : ℕ)
    {ε : ι → ℤˣ} (hε : negCount ε = (s + 1) / 2) : Matrix ι ι ℂ :=
  gradedBlocks e (gradedGramSignMatching e orderX hε).symm 1 (stringFrame s N)

/-- The ordered frame puts the graded Gram matrix into the prescribed signs and is unitary when
the string parameter is one. -/
lemma gradedGramFrame_spec (e : (X ⊕ Unit) ⊕ Fin s ≃ ι) (orderX : X ≃ Fin (card X))
    (φ : R →+* ℂ) (hN : 0 < N) {ε : ι → ℤˣ} (hε : negCount ε = (s + 1) / 2) :
    let y := gradedGramFrame e orderX N hε
    yᴴ * (gradedGram e (N : R)).map φ * y = signMatrix ε ∧ (N = 1 → yᴴ * y = 1) := by
  let σ : (X ⊕ Unit) ⊕ Fin s → ℤˣ := 1 ⊕ᵥ stringSign s
  let f := gradedGramSignMatching e orderX hε
  have hf : σ ∘ f = ε := gradedGramSignMatching_spec e orderX hε
  dsimp only [gradedGramFrame]
  constructor
  · rw [← congrArg signMatrix hf, map_gradedGram, map_natCast, gradedGram]
    simp [f, σ, fromBlocks_conjTranspose, fromBlocks_multiply, gram_stringFrame_eq_signMatrix hN,
      ← ext_iff, reindex_equiv f.symm, diagonal_apply, one_apply]
  · intro hN1
    simp [hN1, fromBlocks_conjTranspose, fromBlocks_multiply,
      conjTranspose_stringFrame_one_mul_self]

end AutomorphicForm.Seesaw

end
