module

public import AutomorphicTheory.Weil.DualPair.LevelModulus -- shake: keep
public import New.NumberTheory.Twists.TameCharacters
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.SplitTameCharacters
public import New.NumberTheory.Levels.LevelN.SplitPrimeValuations
public import New.NumberTheory.Levels.LevelN.Size
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.MatrixReduction

/-!
# Residues at a split level

The places dividing `D.piN` form a split level at `D.N`. The residue operations describe integrality after translation and identify residues for the glued pair.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

open Exchange

noncomputable section

namespace AutomorphicForm

open Matrix GeneralLinearGroup Fintype WeilData Exchange Finset Gf stdLattice Space Seesaw
  SemilocalField

open scoped TensorProduct

variable {E n n' : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] {P S : Finset (FinPlace E)} {N : ℕ} [Fact N.Prime]
  {m : Type} [Fintype m] [DecidableEq m]

namespace IsSplitLevel

variable [h : IsSplitLevel P N]

include h

section

omit [WeilData E] [Fact N.Prime]

lemma isConjDisjoint : Set.IsConjDisjoint (E := E) P := by grind [star_notMem]

lemma natCast_level_mem : ∀ w ∈ P, ↑N ∈ w.1 := fun w hw ↦ (h.natCast_mem_iff w).2 (.inl hw)

end

section

omit [WeilData E]

/-- Let `x` be the component at `P` of `N u`, assumed integral. Its reduction modulo `N` is `c`
exactly when `u - c / N` is integral at `P`, with `c / N = residueOverN c`. -/
lemma reduction_eq_iff_idem_mul_mem {x : O (F := LocProd P)} {c : P → ZMod N} {u : 𝔸f E}
    (hx : x.1 = evalPlaces P (N * u)) :
    h.reduction x = c ↔ idem P * (u - residueOverN c) ∈ Ô E := by
  simp +contextual [hx, reduction_eq_iff, sub_div, idem_mul_mem_Ô, NeZero.ne]

end

section

omit [WeilData E]

open scoped Classical in
/-- The component `evalPlaces P (N * z)` if it is integral, and `0` otherwise. -/
noncomputable def integralResidueInput (P : Finset (FinPlace E)) (N : ℕ) (z : 𝔸f E) :
    O (F := LocProd P) :=
  if hz : evalPlaces P (N * z) ∈ O then ⟨_, hz⟩ else 0

/-- The residue class of `N * z` at the places in `P`, taken to be zero when it is not integral
there. The criterion `residueTranslation_spec` uses the residue together with the integrality of
`N * z` at `P`. -/
noncomputable def residueTranslation (z : 𝔸f E) : P → ZMod N :=
  h.reduction (integralResidueInput P N z)

/-- If `N * z` is integral at `P`, its residue is the reduction of that integral element. -/
lemma residueTranslation_of_integral (z : 𝔸f E) (hz : evalPlaces P (N * z) ∈ O) :
    h.residueTranslation z = h.reduction ⟨evalPlaces P (N * z), hz⟩ := by
  classical
  rw [residueTranslation, integralResidueInput, dite_eq_left hz]

/-- `z - residueOverN y` is integral at `P` exactly when `N * z` is integral there and
`residueTranslation z = y`. -/
lemma residueTranslation_spec (z : 𝔸f E) (y : P → ZMod N) :
    idem P * (z - residueOverN y) ∈ Ô E ↔
      idem P * ((N : 𝔸f E) * z) ∈ Ô E ∧ h.residueTranslation z = y := by
  classical
  -- If `z - y / N` is integral at `P`, so is `N z = N (z - y / N) + y`.
  have h_int (hz : idem P * (z - residueOverN y) ∈ Ô E) : idem P * ((N : 𝔸f E) * z) ∈ Ô E := by
    simpa [mul_sub, mul_div_cancel₀, mem_O_locProd, idem_mul_mem_Ô, idem_apply, NeZero.ne] using
      add_mem (nsmul_mem (evalPlaces_mem_O (P := P) _ hz) N)
        (mem_O_locProd.2 fun w ↦ natCast_mem (LocInt _) (y w).val)
  refine (iff_and_self.2 h_int).trans (and_congr_right fun hz ↦ ?_)
  have hNz : evalPlaces P (N * z) ∈ O := by simpa [mem_O_locProd, idem_mul_mem_Ô] using hz
  rw [h.residueTranslation_of_integral z hNz]
  exact (reduction_eq_iff_idem_mul_mem rfl).symm

/-- The finite adele `residueOverN y`, which is `y w / N` at each `w ∈ P` and `0` elsewhere,
multiplied on the left by its conjugate `star (residueOverN y)`, is zero. -/
lemma star_residueOverN_mul_self (y : P → ZMod N) : star (residueOverN y) * residueOverN y = 0 := by
  rw [← idem_mul_residueOverN y, star_mul', mul_mul_mul_comm, mul_comm (star (idem _)),
    idem_mul_star h.isConjDisjoint, zero_mul]

end

section Glued

omit h

omit [WeilData E] [Fact N.Prime] in
/-- The idempotent of the places in `P` and their conjugates is that of the places in `S` and their
conjugates, both being the places above `N`. -/
lemma idem_add_star_eq [hP : IsSplitLevel P N] (hS : IsSplitLevel S N) :
    (idem P + star (idem P) : 𝔸f E) = idem S + star (idem S) := by
  ext w
  simp [idem_apply]
  grind [hP.star_notMem w, hS.star_notMem w, hP.natCast_mem_iff w, hS.natCast_mem_iff w]

omit [WeilData E] in
/-- The residue class of the glued adele `idem P * t + star (idem P * s)` at the split places `S`.
The class is computed by `residueTranslation`. -/
noncomputable def gluedResidueClass (P : Finset (FinPlace E)) (hS : IsSplitLevel S N)
    (t s : 𝔸f E) : S → ZMod N :=
  hS.residueTranslation (idem P * t + star (idem P * s))

omit [WeilData E] in
/-- The shifted adeles `t - y / N` and `s - ȳ / N` are integral at `P` exactly when `t * p` and
`(N + 1 - p) * s` are integral there and `gluedResidueClass P hS t s = y`. -/
lemma gluedResidueClass_spec [hP : IsSplitLevel P N] (hS : IsSplitLevel S N)
    {p : 𝔸f E} (hp : p = 1 + idem S * ((N : 𝔸f E) - 1)) (t s : 𝔸f E) :
    ∀ y : S → ZMod N,
      idem P * (t - residueOverN y) ∈ Ô E ∧ idem P * (s - star (residueOverN y)) ∈ Ô E ↔
        (idem P * (t * p) ∈ Ô E ∧ idem P * (((N : 𝔸f E) + 1 - p) * s) ∈ Ô E) ∧
          gluedResidueClass P hS t s = y := by
  -- Integrality of an adele and its conjugate at `P` means integrality at all places above `N`.
  have h_closure (x : 𝔸f E) : idem P * x ∈ Ô E ∧ idem P * star x ∈ Ô E ↔
      idem S * x ∈ Ô E ∧ idem S * star x ∈ Ô E := by
    grind [IsSplitLevel, star_star, idem_mul_mem_Ô, v_star_apply]
  -- `b` is the class at `S` of the adele `z` that is `t` on `P` and `s̄` on the conjugates of `P`.
  let z : 𝔸f E := idem P * t + star (idem P * s)
  intro y
  have hb := hS.residueTranslation_spec z y
  have h_class : hS.residueTranslation z = gluedResidueClass P hS t s := rfl
  rw [h_class] at hb
  -- Apply this to `z - y / N` and to `p z`.
  have h_sub := h_closure (z - residueOverN y)
  have h_mul := h_closure (p * z)
  simp only [z, hp, star_sub, star_add, star_mul', star_star, star_one, star_natCast] at h_sub h_mul
  grind [idem_mul_star hP.isConjDisjoint, idem_mul_star hS.isConjDisjoint,
    hP.idem_add_star_eq hS, idem_mul_residueOverN, idem_mul_self, star_mul']

end Glued

end IsSplitLevel

end AutomorphicForm

section ColumnDefs

open Matrix Finset Subgroup Ideal Fintype NumberField

namespace AutomorphicForm

/-- The finite places dividing a nonzero generator of a principal level ideal. -/
def placesDividingLevelGenerator {E : Type} [Field E] [NumberField E]
    (a : 𝓞 E) (ha : a ≠ 0) : Finset (FinPlace E) :=
  (finite_factors (span_singleton_eq_bot.ne.mpr ha)).toFinset

@[simp] lemma mem_placesDividingLevelGenerator {E : Type} [Field E] [NumberField E]
    {a : 𝓞 E} {ha : a ≠ 0} {w : FinPlace E} :
    w ∈ placesDividingLevelGenerator a ha ↔ a ∈ w.asIdeal := by
  simp [placesDividingLevelGenerator]

section SplitLevelGenerator

variable {P : Parameters} {s N : ℕ} [hN : Fact N.Prime] {a : 𝓞 (P.E s)}

/-- A factor of norm `N` defines a split level when the prime `N` splits completely in the
cyclotomic field. -/
lemma isSplitLevel_placesDividingLevelGenerator
    (h_mod : N ≡ 1 [MOD P.q₁ s * P.d]) (h_norm : a * star a = N) :
    IsSplitLevel (placesDividingLevelGenerator a
      (left_ne_zero_of_mul (h_norm.trans_ne (Nat.cast_ne_zero.mpr hN.out.ne_zero)))) N := by
  let S := placesDividingLevelGenerator a
    (left_ne_zero_of_mul (h_norm.trans_ne (Nat.cast_ne_zero.mpr hN.out.ne_zero)))
  have h_above {w : FinPlace (P.E s)} (hw : w ∈ S) : (N : 𝓞 (P.E s)) ∈ w.asIdeal := by
    have ha := mem_placesDividingLevelGenerator.1 hw
    simpa only [h_norm] using w.asIdeal.mul_mem_right (star a) ha
  have h_star {w : FinPlace (P.E s)} (hw : (N : 𝓞 (P.E s)) ∈ w.asIdeal) :
      star w ∈ S ↔ w ∉ S := by
    simp only [S, mem_placesDividingLevelGenerator, mem_star_place]
    exact P.star_mem_iff_notMem h_mod hw (by simpa using h_norm) N.coprime_one_right
  refine
    { star_notMem := fun w hw hsw ↦ (h_star (h_above hw)).1 hsw hw
      q_eq := fun w hw ↦ P.q_eq_of_modEq_one h_mod (h_above hw)
      v_natCast := fun w hw ↦ ?_
      natCast_mem_iff := fun w ↦
        ⟨fun hw ↦ (em (w ∈ S)).elim Or.inl (fun h ↦ Or.inr ((h_star hw).2 h)), ?_⟩ }
  · simpa [← v_algebraMap_eq_intValuation] using
      Parameters.intValuation_natCast_eq_exp_neg_one (h_above hw)
        (Parameters.not_dvd_q₁_mul_d_of_modEq_one h_mod)
  · exact fun h ↦ h.elim h_above fun hsw ↦ by
      simpa only [mem_star_place, star_natCast] using h_above hsw

/-- The number of finite places dividing a generator of the split level equals the number of
infinite places. -/
lemma card_placesDividingLevelGenerator
    (h_mod : N ≡ 1 [MOD P.q₁ s * P.d]) (h_norm : a * star a = N) :
    #(placesDividingLevelGenerator a
      (left_ne_zero_of_mul (h_norm.trans_ne (Nat.cast_ne_zero.mpr hN.out.ne_zero))))
      = Fintype.card (P.Φ s) := by
  obtain ⟨e⟩ : Nonempty (P.Φ s ≃ {w : FinPlace (P.E s) // a ∈ w.asIdeal ∧ (N : 𝓞 (P.E s)) ∈ w.asIdeal}) :=
    P.nonempty_infinitePlace_equiv_finPlace h_mod (by simpa using h_norm) N.coprime_one_right
  have h_level := isSplitLevel_placesDividingLevelGenerator h_mod h_norm
  have h_mem (w : FinPlace (P.E s)) :
      w ∈ placesDividingLevelGenerator a
        (left_ne_zero_of_mul (h_norm.trans_ne (Nat.cast_ne_zero.mpr hN.out.ne_zero))) ↔
          a ∈ w.asIdeal := mem_placesDividingLevelGenerator
  simpa [-mem_placesDividingLevelGenerator, ← h_mem,
    and_iff_left_of_imp (h_level.natCast_level_mem _)] using
    e.cardinal_eq.symm

end SplitLevelGenerator

end AutomorphicForm

namespace New.Data

open AutomorphicForm

variable {P : Parameters} (D : Data P) (j : ℕ) {w : FinPlace D.E}

/-- The finite set of primes w of E dividing π = `D.piN`, the integer of E with π π̄ = N. -/
def piNPlaces : Finset (FinPlace D.E) :=
  placesDividingLevelGenerator D.piN (left_ne_zero_of_mul (D.piN_mul_star.trans_ne (NeZero.natCast_ne _ _)))

end New.Data
namespace AutomorphicForm
end AutomorphicForm

end ColumnDefs

end
