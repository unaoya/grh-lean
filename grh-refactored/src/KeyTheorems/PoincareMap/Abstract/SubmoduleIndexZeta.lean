module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Sums over submodules of finite index

The pullback and product formulas for indices bound the sum of inverse powers
of indices in submodules of a finite free module when its coefficient ring
has principal ideals of finite index.

## Relation to the literature

Source: undetermined. General facts on sums of inverse powers of indices of submodules; no reference
is recorded here.
-/

@[expose] public section

noncomputable section

open ENNReal

/-- If each target point has a preimage whose weight is at least its weight, the sum of the
target weights is at most that of the source weights. -/
theorem PoincareMap.tsum_le_of_exists_preimage_weight_ge {α β : Type*}
    (p : α → β) (w : β → ℝ≥0∞) (v : α → ℝ≥0∞)
    (h : ∀ y, ∃ x, p x = y ∧ w y ≤ v x) :
    ∑' y, w y ≤ ∑' x, v x := by
  calc
    _ ≤ ∑' y, ∑' x : p ⁻¹' {y}, v x := by
      refine ENNReal.tsum_le_tsum fun y ↦ ?_
      obtain ⟨x, hx, hw⟩ := h y
      exact hw.trans (ENNReal.le_tsum (f := fun x : p ⁻¹' {y} ↦ v x) ⟨x, hx⟩)
    _ = _ := ENNReal.tsum_fiberwise v p

namespace PoincareMap.Filling

section SubmoduleZeta

variable {R N N' : Type*} [CommRing R] [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N']

variable (R N) in
/-- The sum of `[N : M] ^ (-s)` over the submodules `M` of finite index in `N`. -/
def submoduleZeta (s : ℕ) : ℝ≥0∞ :=
  ∑' M : {M : Submodule R N // M.cardQuot ≠ 0}, (M.1.cardQuot : ℝ≥0∞)⁻¹ ^ s

/-- The index of the preimage of `M` under `f` is the index of `M ⊓ range f` in the range of `f`. -/
lemma cardQuot_comap (f : N →ₗ[R] N') (M : Submodule R N') :
    (M.comap f).cardQuot = M.toAddSubgroup.relIndex (LinearMap.range f).toAddSubgroup :=
  M.toAddSubgroup.index_comap f.toAddMonoidHom

/-- Pulling back along a surjective linear map keeps the index. -/
lemma cardQuot_comap_of_surjective {f : N →ₗ[R] N'} (hf : Function.Surjective f)
    (M : Submodule R N') : (M.comap f).cardQuot = M.cardQuot :=
  M.toAddSubgroup.index_comap_of_surjective (f := f.toAddMonoidHom) hf

lemma submoduleZeta_anti {s t : ℕ} (hst : s ≤ t) : submoduleZeta R N t ≤ submoduleZeta R N s := by
  refine ENNReal.tsum_le_tsum fun M ↦ pow_le_pow_of_le_one zero_le ?_ hst
  exact ENNReal.inv_le_one.2 (Nat.one_le_cast.2 (Nat.pos_of_ne_zero M.2))

/-- The sum of `[range f : M] ^ (-s)` over the submodules `M` of finite index in the range of a
linear map `f` is at most the same sum over the submodules of finite index in its domain. -/
lemma tsum_relIndex_range_le_submoduleZeta (f : N →ₗ[R] N') (s : ℕ) :
    ∑' M : {M : Submodule R N' // M ≤ LinearMap.range f ∧
        M.toAddSubgroup.relIndex (LinearMap.range f).toAddSubgroup ≠ 0},
      (M.1.toAddSubgroup.relIndex (LinearMap.range f).toAddSubgroup : ℝ≥0∞)⁻¹ ^ s ≤
      submoduleZeta R N s := by
  let pull (M : {M : Submodule R N' // M ≤ LinearMap.range f ∧
      M.toAddSubgroup.relIndex (LinearMap.range f).toAddSubgroup ≠ 0}) :
      {M : Submodule R N // M.cardQuot ≠ 0} :=
    ⟨M.1.comap f, (cardQuot_comap f M.1).trans_ne M.2.2⟩
  have h_inj : Function.Injective pull := by
    rintro ⟨M₁, h₁_le, _⟩ ⟨M₂, h₂_le, _⟩ h_eq
    have h_comap : M₁.comap f = M₂.comap f := congrArg Subtype.val h_eq
    simpa [Submodule.map_comap_eq_self, h₁_le, h₂_le] using congrArg (Submodule.map f) h_comap
  calc _ = ∑' M, ((pull M).1.cardQuot : ℝ≥0∞)⁻¹ ^ s :=
        tsum_congr fun M ↦ by simp only [pull, cardQuot_comap]
    _ ≤ submoduleZeta R N s := tsum_comp_le_tsum_of_injective h_inj fun M ↦
      (M.1.cardQuot : ℝ≥0∞)⁻¹ ^ s

/-- If `N` maps onto `N'`, then the sum of `[N' : M] ^ (-s)` over the submodules `M` of finite
index in `N'` is at most the same sum for `N`. -/
lemma submoduleZeta_le_of_surjective {f : N →ₗ[R] N'} (hf : Function.Surjective f) (s : ℕ) :
    submoduleZeta R N' s ≤ submoduleZeta R N s := by
  let pull (M : {M : Submodule R N' // M.cardQuot ≠ 0}) : {M : Submodule R N // M.cardQuot ≠ 0} :=
    ⟨M.1.comap f, (cardQuot_comap_of_surjective hf M.1).trans_ne M.2⟩
  have h_inj : Function.Injective pull := fun M₁ M₂ h_eq ↦
    Subtype.ext (Submodule.comap_injective_of_surjective hf (congrArg Subtype.val h_eq))
  calc _ = ∑' M, ((pull M).1.cardQuot : ℝ≥0∞)⁻¹ ^ s :=
        tsum_congr fun M ↦ by simp only [pull, cardQuot_comap_of_surjective hf]
    _ ≤ submoduleZeta R N s :=
      tsum_comp_le_tsum_of_injective h_inj fun M ↦ (M.1.cardQuot : ℝ≥0∞)⁻¹ ^ s

/-- The index of a submodule of a product is the index of its projection to the first factor times
the index of its intersection with the second factor. -/
lemma cardQuot_eq_cardQuot_map_fst_mul_comap_inr (M : Submodule R (N × N')) :
    M.cardQuot = (M.map (.fst R N N')).cardQuot * (M.comap (.inr R N N')).cardQuot := by
  let K : Submodule R (N × N') := LinearMap.range (.inr R N N')
  have h_sup : (M.map (.fst R N N')).comap (.fst R N N') = M ⊔ K := by
    rw [Submodule.comap_map_eq, LinearMap.ker_fst]
  have h_fst : (M ⊔ K).cardQuot = (M.map (.fst R N N')).cardQuot := by
    rw [← h_sup, cardQuot_comap_of_surjective LinearMap.fst_surjective]
  have h_snd : M.toAddSubgroup.relIndex (M ⊔ K).toAddSubgroup =
      (M.comap (.inr R N N')).cardQuot := by
    rw [cardQuot_comap, Submodule.sup_toAddSubgroup, sup_comm, AddSubgroup.relIndex_sup_right]
  rw [← h_fst, ← h_snd, mul_comm]
  exact (AddSubgroup.relIndex_mul_index (Submodule.toAddSubgroup_mono le_sup_left)).symm

/-- Let `M` be a submodule of `R × N` whose first coordinates are the multiples of `g`, and let
`(g, n) ∈ M`. Then `M` is spanned by `(g, n)` and its intersection with `N`. -/
lemma eq_span_sup_of_map_fst_eq_span {M : Submodule R (R × N)} {g : R} {n : N} (hn : (g, n) ∈ M)
    (hg : M.map (.fst R R N) = R ∙ g) :
    M = R ∙ (g, n) ⊔ (M.comap (.inr R R N)).map (.inr R R N) := by
  refine le_antisymm ?_
    (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 hn) (Submodule.map_comap_le _ _))
  rintro ⟨a, x⟩ hax
  obtain ⟨c, rfl⟩ : ∃ c : R, c • g = a :=
    Submodule.mem_span_singleton.1 (hg.le (Submodule.mem_map_of_mem hax))
  have h_rest : ((0 : R), x - c • n) ∈ M := by simpa using M.sub_mem hax (M.smul_mem c hn)
  refine Submodule.mem_sup.2 ⟨c • (g, n), Submodule.mem_span_singleton.2 ⟨c, rfl⟩,
    (0, x - c • n), Submodule.mem_map_of_mem (f := .inr R R N) h_rest, ?_⟩
  simp

/-- For a submodule `M` of finite index in `N`, the sum of `[N : M] ^ (-(s + 1))` over the classes
modulo `M` is `[N : M] ^ (-s)`. -/
lemma tsum_quotient_cardQuot_inv_pow {M : Submodule R N} (hM : M.cardQuot ≠ 0) (s : ℕ) :
    ∑' _ : N ⧸ M, (M.cardQuot : ℝ≥0∞)⁻¹ ^ (s + 1) = (M.cardQuot : ℝ≥0∞)⁻¹ ^ s := by
  have : Finite (N ⧸ M) := Nat.finite_of_card_ne_zero hM
  have h_card : (ENat.card (N ⧸ M) : ℝ≥0∞) = M.cardQuot := by
    rw [ENat.card_eq_coe_natCard, Submodule.cardQuot_apply, ENat.toENNReal_coe]
  rw [ENNReal.tsum_const, h_card, pow_succ', ← mul_assoc,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 hM) (natCast_ne_top _), one_mul]

/-- Write `ζ_X(s) = submoduleZeta R X s` for the sum of `[X : M] ^ (-s)` over the submodules `M` of
finite index in an `R`-module `X`. If the ideals of finite index of `R` are principal, then
`ζ_{R × N}(s + 1) ≤ ζ_R(s + 1) * ζ_N(s)`. -/
lemma submoduleZeta_prod_le (h_principal : ∀ I : Ideal R, I.cardQuot ≠ 0 → I.IsPrincipal) (s : ℕ) :
    submoduleZeta R (R × N) (s + 1) ≤ submoduleZeta R R (s + 1) * submoduleZeta R N s := by
  -- A submodule `M` is determined by the ideal `I = (g)` of its first coordinates, by its
  -- intersection `M'` with `N`, and by the class modulo `M'` of some `n` with `(g, n) ∈ M`.
  -- There are `[N : M']` classes, and `[R × N : M] = [R : I] [N : M']`.
  have h_generator (I : {I : Submodule R R // I.cardQuot ≠ 0}) : ∃ g : R, I.1 = R ∙ g :=
    (h_principal I.1 I.2).principal
  choose gen h_gen using h_generator
  let Data : Type _ := Σ (_ : {I : Submodule R R // I.cardQuot ≠ 0})
    (M' : {M' : Submodule R N // M'.cardQuot ≠ 0}), N ⧸ M'.1
  let build : Data → Submodule R (R × N) := fun ⟨I, M', c⟩ ↦
    R ∙ (gen I, c.out) ⊔ M'.1.map (.inr R R N)
  let weight : Data → ℝ≥0∞ := fun ⟨I, M', _⟩ ↦
    (I.1.cardQuot : ℝ≥0∞)⁻¹ ^ (s + 1) * (M'.1.cardQuot : ℝ≥0∞)⁻¹ ^ (s + 1)
  have h_data (M : {M : Submodule R (R × N) // M.cardQuot ≠ 0}) :
      ∃ d : Data, build d = M.1 ∧ weight d = (M.1.cardQuot : ℝ≥0∞)⁻¹ ^ (s + 1) := by
    have h_index : M.1.cardQuot =
        (M.1.map (.fst R R N)).cardQuot * (M.1.comap (.inr R R N)).cardQuot :=
      cardQuot_eq_cardQuot_map_fst_mul_comap_inr M.1
    obtain ⟨hI, hM'⟩ := mul_ne_zero_iff.1 (h_index.symm.trans_ne M.2)
    let I : {I : Submodule R R // I.cardQuot ≠ 0} := ⟨M.1.map (.fst R R N), hI⟩
    obtain ⟨⟨g, n⟩, hn, hg⟩ : gen I ∈ M.1.map (.fst R R N) :=
      (h_gen I).ge (Submodule.mem_span_singleton_self _)
    let M' : {M' : Submodule R N // M'.cardQuot ≠ 0} := ⟨M.1.comap (.inr R R N), hM'⟩
    let c : N ⧸ M'.1 := Submodule.Quotient.mk n
    have h_congr : c.out - n ∈ M'.1 := (Submodule.Quotient.eq _).1 c.out_eq
    have h_mem : (gen I, c.out) ∈ M.1 := by simpa [← hg] using M.1.add_mem hn h_congr
    have h_span : M.1 = build ⟨I, M', c⟩ := eq_span_sup_of_map_fst_eq_span h_mem (h_gen I)
    refine ⟨⟨I, M', c⟩, h_span.symm, ?_⟩
    rw [h_index, Nat.cast_mul, ENNReal.mul_inv (.inr (natCast_ne_top _)) (.inl (natCast_ne_top _)),
      mul_pow]
  -- Summing over the classes modulo `M'` lowers the exponent of `[N : M']` by one.
  have h_classes (M' : {M' : Submodule R N // M'.cardQuot ≠ 0}) :
      ∑' _ : N ⧸ M'.1, (M'.1.cardQuot : ℝ≥0∞)⁻¹ ^ (s + 1) = (M'.1.cardQuot : ℝ≥0∞)⁻¹ ^ s :=
    tsum_quotient_cardQuot_inv_pow M'.2 s
  let finiteIndexData := {d : Data // (build d).cardQuot ≠ 0}
  calc submoduleZeta R (R × N) (s + 1)
    _ ≤ ∑' d : finiteIndexData, weight d.val := by
      refine PoincareMap.tsum_le_of_exists_preimage_weight_ge
        (fun d : finiteIndexData ↦ ⟨build d.val, d.prop⟩) _ (fun d ↦ weight d.val) ?_
      intro M
      obtain ⟨d, h_build, h_weight⟩ := h_data M
      exact ⟨⟨d, h_build.symm ▸ M.prop⟩, Subtype.ext h_build, h_weight.ge⟩
    _ ≤ ∑' d, weight d := tsum_comp_le_tsum_of_injective Subtype.val_injective weight
    _ = submoduleZeta R R (s + 1) * submoduleZeta R N s := by
      simp only [Data, weight, ENNReal.tsum_sigma', ENNReal.tsum_mul_left, ENNReal.tsum_mul_right,
        submoduleZeta, h_classes]

/-- If the ideals of finite index of `R` are principal, then the sum of `[R ^ r : M] ^ (-(r + μ))`
over the submodules `M` of finite index is at most the `r`th power of the sum of `[R : I] ^ (-μ)`
over the ideals `I` of finite index. -/
lemma submoduleZeta_pi_le (h_principal : ∀ I : Ideal R, I.cardQuot ≠ 0 → I.IsPrincipal)
    (r μ : ℕ) : submoduleZeta R (Fin r → R) (r + μ) ≤ submoduleZeta R R μ ^ r := by
  induction r with
  | zero =>
    let top : {M : Submodule R (Fin 0 → R) // M.cardQuot ≠ 0} := ⟨⊤, by simp⟩
    rw [submoduleZeta,
      tsum_eq_single top fun M hM ↦ absurd (Subtype.ext (Subsingleton.elim M.1 top.1)) hM]
    simp [top]
  | succ r ih =>
    calc submoduleZeta R (Fin (r + 1) → R) (r + 1 + μ)
      _ ≤ submoduleZeta R (R × (Fin r → R)) (r + μ + 1) := by
        rw [add_right_comm]
        exact submoduleZeta_le_of_surjective (Fin.consLinearEquiv R fun _ ↦ R).surjective _
      _ ≤ submoduleZeta R R (r + μ + 1) * submoduleZeta R (Fin r → R) (r + μ) :=
        submoduleZeta_prod_le h_principal _
      _ ≤ submoduleZeta R R μ * submoduleZeta R R μ ^ r :=
        mul_le_mul' (submoduleZeta_anti (by omega)) ih
      _ = submoduleZeta R R μ ^ (r + 1) := (pow_succ' _ r).symm

end SubmoduleZeta

end PoincareMap.Filling

end
