module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.HeckeEigenforms
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.Landherr
public import GaloisRepresentations.Selmer.GaloisRep.BaseChange.GlobalRoot
public import GaloisRepresentations.Selmer.GaloisRep.BaseChange.UnitaryRootQuotients
public import GaloisRepresentations.Existence.Shimura.TraceFormula.DefiniteTrace

/-! ## Double counting of moves between weighted samples of pairs -/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule Selmer ThetaFunction UnitaryGroups Weil

@[expose] public section

open Exchange

section MoveCounting

open Set Finsupp

/-- There are finitely many points `p i` with complex weights `w i` such that
`a = ∑ w i * F (p i)`, and `∑ w i * #(M (p i) y) = c` for every point `y` such that `F x ≠ 0`
whenever there is a move in `M x y`. Here `M x y` is thought of as the set of moves from `x` to
`y`, and `Set.ncard` is `0` on infinite sets. -/
def Selmer.IsSampleTotal {P A : Type*} (M : P → P → Set A) (F : P → ℂ) (c a : ℂ) : Prop :=
  ∃ w : P →₀ ℂ,
    a = lift ℂ ℂ P F w ∧
    ∀ y : P, (∀ x : P, ∀ g ∈ M x y, F x ≠ 0) → lift ℂ ℂ P (fun x ↦ (M x y).ncard) w = c

/-- Double counting of moves. `IsSampleTotal M F c a` says that, for finitely many points `p i` with
complex weights `w i`, `a = ∑ w i * F (p i)` and `∑ w i * #(M (p i) y) = c` for every `y` such that
`F x ≠ 0` whenever `M x y` (the set of moves from `x` to `y`, with `#` equal to `0` if infinite) is
nonempty. Let `a`, `b` be such totals of `F`, `F'` with weights `c`, `d` for the moves `M`, `N`, and
suppose: `F` vanishes off `S`; `F' y = F x` when `x ∈ S` and `y` has a move to `m x`; and for each
`y` with `F' y ≠ 0`, some `z` and `J` map, for every `x`, the moves from `x` to `z` bijectively onto
the moves from `y` to `m x` (onto `∅` if `x ∉ S`). Then `b * c = d * a`. -/
lemma Selmer.IsSampleTotal.mul_eq_mul_of_bijOn {P Q A B : Type*} {c d a b : ℂ} {M : P → P → Set A}
    {N : Q → Q → Set B} {F : P → ℂ} (F' : Q → ℂ) (h_tot : IsSampleTotal M F c a)
    (h_tot' : IsSampleTotal N F' d b) (m : P → Q) (S : Set P)
    (hF_supp : ∀ x : P, F x ≠ 0 → x ∈ S)
    (hF'_eq : ∀ x ∈ S, ∀ y : Q, ∀ g ∈ N y (m x), F' y = F x)
    (h_bij : ∀ y : Q, F' y ≠ 0 →
      ∃ (z : P) (J : A → B), ∀ x : P, BijOn J (M x z) {g ∈ N y (m x) | x ∈ S}) :
    b * c = d * a := by
  -- Count twice the moves from the points `y` of the second sample to the images `m x` of the
  -- first: summing over `x` first gives `b * c`, summing over `y` first gives `d * a`.
  obtain ⟨w, rfl, hw⟩ := h_tot
  obtain ⟨u, rfl, hu⟩ := h_tot'
  simp only [lift_apply, Finsupp.sum, smul_eq_mul] at hw hu ⊢
  -- If `F' y ≠ 0`, the moves from `y` are counted by the moves to the point `z` of `h_bij`.
  have sum_from (y : Q) :
      F' y * c = F' y * ∑ x ∈ w.support, w x * {g ∈ N y (m x) | x ∈ S}.ncard := by
    by_cases hy : F' y = 0
    · simp [hy]
    obtain ⟨z, J, hJ⟩ := h_bij y hy
    -- a move from `x` to `z` gives one from `y` to `m x` with `x ∈ S`, so `F x = F' y ≠ 0`
    have hF_ne_zero : ∀ x : P, ∀ g ∈ M x z, F x ≠ 0 := fun x g hg ↦ by
      obtain ⟨hg_move, hx_mem⟩ := (hJ x).mapsTo hg
      rwa [← hF'_eq x hx_mem y (J g) hg_move]
    simp only [← hw z hF_ne_zero, (hJ _).ncard_eq]
  -- If `F x ≠ 0`, then `F'` is nonzero at every point with a move to `m x`.
  have sum_to (x : P) : d * F x = F x * ∑ y ∈ u.support, u y * (N y (m x)).ncard := by
    by_cases hx : F x = 0
    · simp [hx]
    rw [← hu (m x) fun y g hg ↦ by rwa [hF'_eq x (hF_supp x hx) y g hg], mul_comm]
  -- The terms agree: a move from `y` to `m x`, `x ∈ S`, gives `F' y = F x`, and `F x = 0` off `S`.
  have term_eq (x : P) (y : Q) :
      F' y * {g ∈ N y (m x) | x ∈ S}.ncard = F x * (N y (m x)).ncard := by
    by_cases hx : x ∈ S
    · obtain h_empty | ⟨g, hg⟩ := (N y (m x)).eq_empty_or_nonempty
      · simp [h_empty]
      · simp [hx, hF'_eq x hx y g hg]
    · simp [hx, not_imp_comm.mp (hF_supp x) hx]
  calc
    _ = ∑ y ∈ u.support, u y * (F' y * c) := by simp only [Finset.sum_mul, mul_assoc]
    _ = ∑ y ∈ u.support, ∑ x ∈ w.support,
          w x * u y * (F' y * {g ∈ N y (m x) | x ∈ S}.ncard) := by
      simp only [sum_from, Finset.mul_sum, mul_assoc, mul_left_comm]
    _ = ∑ x ∈ w.support, ∑ y ∈ u.support, w x * u y * (F x * (N y (m x)).ncard) := by
      simp only [term_eq]
      exact Finset.sum_comm
    _ = ∑ x ∈ w.support, w x * (d * F x) := by
      simp only [sum_to, Finset.mul_sum, mul_assoc, mul_left_comm]
    _ = _ := by simp only [Finset.mul_sum, mul_left_comm]

end MoveCounting
