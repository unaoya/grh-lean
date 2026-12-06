module

public import AutomorphicTheory.Weil.TameAndSplittingCharacters.SplitTameCharacters

/-!
# Split levels and reduction modulo the level prime

At one place of each conjugate pair above the split prime, the residue field is `ℤ / N`.
The reduction homomorphism and its section describe integral matrices at these places.
-/

open Analysis ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section


open Exchange

noncomputable section

namespace AutomorphicForm

open Matrix Finset Function MulAction GeneralLinearGroup Exchange SemilocalField Valued WithZero

section

variable {E n : Type} [Field E] [CMType E]
  {P S : Finset (FinPlace E)} {N : ℕ} [Fact N.Prime] [Fintype n] [DecidableEq n]

/-- `P` consists of one place of each pair `w, w̄` above `N`; these places are unramified of degree
one. -/
class IsSplitLevel (P : Finset (FinPlace E)) (N : outParam ℕ) : Prop where
  /-- The conjugate of a place in `P` is not in `P`; in particular the places in `P` are split. -/
  star_notMem : ∀ w ∈ P, star w ∉ P
  /-- The residue field at each place in `P` has `N` elements. -/
  q_eq : ∀ w ∈ P, w.q = N
  /-- `N` is a uniformiser at each place in `P`. -/
  protected v_natCast : ∀ w ∈ P, v (N : LocField w) = exp (-1)
  /-- The places above `N` are those in `P` and their conjugates. -/
  natCast_mem_iff (w : FinPlace E) : ↑N ∈ w.1 ↔ w ∈ P ∨ star w ∈ P

/-- The finite adele that is `y w / N` at `w ∈ P`, with `y w` read in `[0, N)`, and `0`
elsewhere. -/
def residueOverN {E : Type} [Field E] [NumberField E] {P : Finset (FinPlace E)}
    (y : P → ZMod N) : 𝔸f E := adeleOfLocal P fun w : P ↦ (y w).val / N

open scoped Classical in
omit [Fact N.Prime] in
@[simp] lemma residueOverN_apply (y : P → ZMod N) (w : FinPlace E) :
    residueOverN y w = if h : w ∈ P then ((y ⟨w, h⟩).val / N : LocField w) else 0 := rfl

/-- The adele `residueOverN y` is supported on `P`, so the idempotent `idem P` (which is `1` at the
places of `P` and `0` elsewhere) fixes it. -/
lemma idem_mul_residueOverN (y : P → ZMod N) : idem P * residueOverN y = residueOverN y := by
  refine DFunLike.ext _ _ fun w ↦ ?_
  by_cases hw : w ∈ P <;> simp [hw]

namespace IsSplitLevel

open scoped Classical in
variable (n S) in
/-- The matrix `diag (1, …, 1, N)` at the places of `P` that lie in `S`, and `1` at the others. -/
def diagN [_Λ : IsSplitLevel P N] : GL (n ⊕ Unit) (LocProd P) :=
  diagGL fun i : n ⊕ Unit ↦ if i.isLeft then 1 else
    MulEquiv.piUnits.symm fun w : P ↦ if ↑w ∈ S then .mk0 N NeZero.out else 1

variable [Λ : IsSplitLevel P N]

/-- The residue field at a place of `P` is `ℤ / N`. -/
def residueEquiv (w : P) : ResField w.1 ≃+* ZMod N :=
  letI : Fintype (ResField w.1) := Fintype.ofFinite (ResField w.1)
  (ZMod.ringEquivOfPrime (ResField w.1) Fact.out (by simp [← card_ResField, ← Λ.q_eq w])).symm

/-- Reduction modulo `N` of the integers at `P`. -/
def reduction : O (F := LocProd P) →+* (P → ZMod N) :=
  RingHom.pi fun w : P ↦ (Λ.residueEquiv w).toRingHom.comp (residueAt w)

/-- At a split place `w`, reduction is its residue map followed by the identification with
`ZMod N`. -/
lemma reduction_apply (x : O (F := LocProd P)) (w : P) :
    Λ.reduction x w = Λ.residueEquiv w (residueAt w x) := rfl

section

/-- An integer `x` at `P` reduces to `c` modulo `N` exactly if `(x - c) / N` is integral at each
place `w` of `P`, where `c w` is read in `[0, N)`. -/
lemma reduction_eq_iff {x : O (F := LocProd P)} {c : P → ZMod N} :
    Λ.reduction x = c ↔ ∀ w : P, v (((x : LocProd P) w - (c w).val) / N) ≤ 1 := by
  -- At each place, `x - c` has residue `0` exactly if its valuation is below `1`, that is, at most
  -- the valuation of the uniformiser `N`.
  refine funext_iff.trans (forall_congr' fun w ↦ ?_)
  calc Λ.reduction x w = c w
      ↔ Λ.residueEquiv w (residueAt w (x - (c w).val)) = 0 := by
        simp only [reduction_apply, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_eq_zero]
    _ ↔ v ((x : LocProd P) w - (c w).val) < 1 :=
        (residueEquiv w).map_eq_zero_iff.trans (residueAt_eq_zero w)
    _ ↔ v (((x : LocProd P) w - (c w).val) / N) ≤ 1 := by
        simp [Λ.v_natCast, div_le_iff₀, ← lt_mul_exp_iff_le, ← exp_add]

instance : IsLocalHom Λ.reduction := ⟨by simp [reduction, Pi.isUnit_iff]⟩

lemma reduction_surjective : Surjective Λ.reduction := by
  intro y
  have h_int : (fun w : P ↦ ((y w).val : LocField w.1)) ∈ O (F := LocProd P) :=
    mem_O_locProd.2 fun w ↦ (v.mem_integer_iff _).1 (natCast_mem v.integer (y w).val)
  exact ⟨⟨_, h_int⟩, by simp [reduction_eq_iff]⟩

/-- The inclusion of the integral invertible matrices into all invertible matrices at `P`. -/
abbrev inclGL {E : Type} [Field E] [NumberField E] {P : Finset (FinPlace E)} :
    GL n (O (F := LocProd P)) →* GL n (LocProd P) := map (O (F := LocProd P)).subtype

/-- Reduction modulo `N` of integral invertible matrices. -/
abbrev reductionGL : GL n (O (F := LocProd P)) →* GL n (P → ZMod N) := map Λ.reduction

/-- A section of `reductionGL`. -/
abbrev liftGL : GL n (P → ZMod N) → GL n (O (F := LocProd P)) :=
  surjInv (GL_map_surjective Λ.reduction reduction_surjective)

lemma reductionGL_liftGL (k : GL n (P → ZMod N)) : reductionGL (Λ.liftGL k) = k := surjInv_eq _ k

end

/-- The matrix `diag (1, …, 1, N⁻¹)` at all places of `P`. -/
abbrev diagNInv : GL (n ⊕ Unit) (LocProd P) := (Λ.diagN n P)⁻¹

/-- An integer at `P` reduces to zero modulo `N` exactly if `N` divides it at every place. -/
lemma reduction_eq_zero_iff {x : O (F := LocProd P)} :
    Λ.reduction x = 0 ↔ ∀ w : P, v ((x : LocProd P) w) ≤ exp (-1) := by
  simp [reduction_eq_iff, Λ.v_natCast, div_le_one₀]

/-- An integer `x` at `P` reduces to one modulo `N` exactly if `N` divides `x - 1` at every
place. -/
lemma reduction_eq_one_iff {x : O (F := LocProd P)} :
    Λ.reduction x = 1 ↔ ∀ w : P, v ((x : LocProd P) w - 1) ≤ exp (-1) := by
  simp [reduction_eq_iff, Λ.v_natCast, div_le_one₀, ZMod.val_one]

end IsSplitLevel

end

end AutomorphicForm

end
