module

public import Representations.SchurModule.General.LinearAlgebra.SchurModule.GramMatrix

/-!
# Weyl norm bounds for products of semi-invariants

The weight of a product is the sum of the weights and its squared Weyl norm is
bounded by the product of the individual bounds.

## Relation to the literature

Source: undetermined. The estimates use the norm on the Weyl module defined by its Gram matrix.
-/

open MatrixAlgebra SchurModule

@[expose] public section


noncomputable section

namespace SchurModule

variable {Φ n : Type} [Fintype Φ] [DecidableEq Φ] [Fintype n] [DecidableEq n]

/-- `F` is the polynomial (`toPoly`) of a coordinate vector `ξ` of weight `κ` whose squared norm for
the Gram matrix of `κ` (`weylNormSq`) is at most `b`. -/
def HasWeightNormSqLe (κ : Φ → ℕ → ℕ) (F : MatrixPoly (Σ _ : Φ, n) ℂ) (b : ℝ) : Prop :=
  ∃ ξ : WeylIndex n κ → ℂ, toPoly (fun _ : Φ ↦ n) κ ξ = F ∧ weylNormSq ξ ≤ b

omit [DecidableEq n] in
/-- A bound on the squared norm of a coordinate vector is nonnegative. -/
lemma HasWeightNormSqLe.nonneg {κ : Φ → ℕ → ℕ} {F : MatrixPoly (Σ _ : Φ, n) ℂ} {b : ℝ}
    (hF : HasWeightNormSqLe κ F b) : 0 ≤ b := by
  obtain ⟨ξ, -, hξ_le⟩ := hF
  exact (weylNormSq_nonneg ξ).trans hξ_le

omit [DecidableEq n] in
lemma HasWeightNormSqLe.one :
    HasWeightNormSqLe (0 : Φ → ℕ → ℕ) (1 : MatrixPoly (Σ _ : Φ, n) ℂ) 1 := by
  -- The coordinate vector is evaluation at `0`; its polynomial is an empty product of minors.
  have h_kernel : weylKernel (fun _ : Φ ↦ n) 0 (0 : (Σ _ : Φ, n) × ℕ → ℂ) = 1 := by
    simp [weylKernel, highestPoly, tableauPoly]
  refine ⟨weylEval (fun _ ↦ n) 0 0, by rw [toPoly_weylEval, h_kernel], ?_⟩
  simp [weylNormSq, GL.star_weylEval, h_kernel]

omit [DecidableEq n] in
/-- If `F` is the polynomial of a vector of the Weyl module of weight `κ` with squared norm for the
Gram matrix at most `b` (`HasWeightNormSqLe`), and likewise `G` for `κ'` and `c`, then `F * G` has
weight `κ + κ'` and squared norm at most `b * c`. -/
lemma HasWeightNormSqLe.mul {κ κ' : Φ → ℕ → ℕ} {F G : MatrixPoly (Σ _ : Φ, n) ℂ} {b c : ℝ}
    (hF : HasWeightNormSqLe κ F b) (hG : HasWeightNormSqLe κ' G c) :
    HasWeightNormSqLe (κ + κ') (F * G) (b * c) := by
  obtain ⟨ξ, hξ, hξ_le⟩ := hF
  obtain ⟨η, hη, hη_le⟩ := hG
  -- The product of two semi-invariants is a semi-invariant of the sum of the weights.
  have hFG_mem : F * G ∈ nablaFamily ℂ (fun _ : Φ ↦ n) (κ + κ') := by
    rw [nablaFamily, diagramWeight_add]
    exact SetLike.mul_mem_graded (range_toPoly.le ⟨ξ, hξ⟩) (range_toPoly.le ⟨η, hη⟩)
  obtain ⟨ζ, hζ : toPoly (fun _ ↦ n) (κ + κ') ζ = F * G⟩ := range_toPoly.ge hFG_mem
  have hζ_le : weylNormSq ζ ≤ weylNormSq ξ * weylNormSq η :=
    weylNormSq_le_mul_of_toPoly_eq (by rw [hζ, hξ, hη])
  exact ⟨ζ, hζ, hζ_le.trans
    (mul_le_mul hξ_le hη_le (weylNormSq_nonneg η) ((weylNormSq_nonneg ξ).trans hξ_le))⟩

/-- `F` is the polynomial of a coordinate vector `ξ` of weight `κ`, and if the condition `p` holds,
the squared norm of `ξ` is at most `b`. -/
def HasWeightNormSqLeIf (p : Prop) (κ : Φ → ℕ → ℕ) (F : MatrixPoly (Σ _ : Φ, n) ℂ) (b : ℝ) :
    Prop :=
  ∃ ξ : WeylIndex n κ → ℂ, toPoly (fun _ : Φ ↦ n) κ ξ = F ∧ (p → weylNormSq ξ ≤ b)

omit [DecidableEq n] in
/-- `F` has weight `κ` and, under `p`, squared norm at most `b` exactly when it has weight `κ` and
squared norm at most some `c` with `c ≤ b` under `p`. -/
lemma hasWeightNormSqLeIf_iff {p : Prop} {κ : Φ → ℕ → ℕ} {F : MatrixPoly (Σ _ : Φ, n) ℂ}
    {b : ℝ} :
    HasWeightNormSqLeIf p κ F b ↔ ∃ c : ℝ, HasWeightNormSqLe κ F c ∧ (p → c ≤ b) :=
  ⟨fun ⟨ξ, hξ, hξ_le⟩ ↦ ⟨weylNormSq ξ, ⟨ξ, hξ, le_rfl⟩, hξ_le⟩,
    fun ⟨_, ⟨ξ, hξ, hξ_le⟩, hc_le⟩ ↦ ⟨ξ, hξ, fun hp ↦ hξ_le.trans (hc_le hp)⟩⟩

omit [DecidableEq n] in
/-- If each `F i` has weight `κ i` and, under `p`, squared norm at most `b i`, then the product has
weight `∑ κ i` and, under `p`, squared norm at most `∏ b i`. -/
lemma HasWeightNormSqLeIf.prod {p : Prop} {ι : Type*} {s : Finset ι} {κ : ι → Φ → ℕ → ℕ}
    {F : ι → MatrixPoly (Σ _ : Φ, n) ℂ} {b : ι → ℝ}
    (hF : ∀ i ∈ s, HasWeightNormSqLeIf p (κ i) (F i) (b i)) :
    HasWeightNormSqLeIf p (∑ i ∈ s, κ i) (∏ i ∈ s, F i) (∏ i ∈ s, b i) := by
  induction s using Finset.cons_induction with
  | empty =>
    simpa using (hasWeightNormSqLeIf_iff.2 ⟨1, HasWeightNormSqLe.one, fun _ ↦ le_rfl⟩ :
      HasWeightNormSqLeIf (n := n) p 0 1 1)
  | cons i s hi ih =>
    obtain ⟨u, hu, hbu⟩ := hasWeightNormSqLeIf_iff.1 (hF i (by simp))
    obtain ⟨v, hv, hbv⟩ := hasWeightNormSqLeIf_iff.1 (ih fun j hj ↦ hF j (by simp [hj]))
    simp only [Finset.sum_cons, Finset.prod_cons]
    exact hasWeightNormSqLeIf_iff.2 ⟨u * v, hu.mul hv, fun hp ↦
      mul_le_mul (hbu hp) (hbv hp) hv.nonneg (hu.nonneg.trans (hbu hp))⟩

end SchurModule
