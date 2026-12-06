module

public import NumberTheory.NumberFields.General.NumberTheory.NumberFieldEmbeddings

/-!
# Finite places of number fields

Finite places are height-one primes of the ring of integers. This file records their absolute
norms and the action of conjugation on them for CM fields.
-/

open MatrixAlgebra NumberFields

@[expose] public section

noncomputable section

open NumberField Ideal IsDedekindDomain IsCMField HeightOneSpectrum

namespace NumberFields

variable (E : Type*) [Field E] [NumberField E]

variable {E} in
instance (priority := low) : Countable E := (integralBasis E).repr.injective.countable

/-- The set of finite places of E, that is, nonzero prime ideals of its ring of integers. -/
abbrev FinPlace : Type _ := HeightOneSpectrum (𝓞 E)

variable {E} (w : FinPlace E)

/-- The absolute norm of the prime ideal w, that is, the order of its residue field. -/
abbrev FinPlace.q : ℕ := w.asIdeal.absNorm

@[simp] lemma FinPlace.one_lt_q : 1 < w.q := one_lt_absNorm w

lemma FinPlace.q_sub_one_pos : 0 < w.q - 1 := Nat.sub_pos_of_lt w.one_lt_q

lemma FinPlace.one_le_q : 1 ≤ w.q := w.one_lt_q.le

lemma FinPlace.q_pos : 0 < w.q := zero_lt_one.trans w.one_lt_q

lemma FinPlace.q_ne_zero : w.q ≠ 0 := w.q_pos.ne'

/-- The four consequences of `1 < w.q` for the order `w.q` of the residue field at `w`, collected
for `simp`. -/
@[simp] lemma FinPlace.q_bounds : 0 < w.q - 1 ∧ w.q ≠ 0 ∧ 1 ≤ w.q ∧ 0 < w.q :=
  ⟨w.q_sub_one_pos, w.q_ne_zero, w.one_le_q, w.q_pos⟩

section

variable {K : Type*} [Field K] [NumberField K]

/-- Only finitely many finite places of K divide a given nonzero natural number n. -/
lemma finite_natCast_mem (n : ℕ) [NeZero n] : {v : FinPlace K | (n : 𝓞 K) ∈ v.asIdeal}.Finite := by
  simp [← dvd_span_singleton, finite_factors, NeZero.ne]

end

variable [IsCMField E]

instance : InvolutiveStar (FinPlace E) where
  star := comap (starRingEnd (𝓞 E)) star_involutive.surjective
  star_involutive w := by aesop

/-- The finite place w of the CM field E is split over the maximal real subfield: it differs
from its complex conjugate. -/
abbrev FinPlace.IsSplit (w : FinPlace E) : Prop := star w ≠ w

@[simp]
lemma mem_star_place {w : FinPlace E} {x : 𝓞 E} : x ∈ (star w).asIdeal ↔ star x ∈ w.asIdeal := .rfl

section

variable (S : Set (FinPlace E))

/-- The set S ∪ S̄ of the finite places in S and their complex conjugates. -/
abbrev _root_.Set.conjClosure : Set (FinPlace E) := S ∪ star ⁻¹' S

lemma _root_.Set.Finite.conjClosure (hS : S.Finite) : S.conjClosure.Finite := hS.union hS.star

end

end NumberFields

end
