module

public import KeyTheorems.PoincareMap.RealPlace.OpenCell.OpenCellSobolevCoordinates

/-!
# Right derivatives of a Bessel convolution

Weights for a convolution are indexed by words of matrix entries. Differentiating
under the integral adds a letter supplied by the original Bessel function.

## Relation to the literature

Source: undetermined.
-/

open Analysis ClassField DiscreteSeries Existence MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section

open PoincareMap

section SobolevCell

open Complex ComplexOrder Set Metric Function Fintype Matrix MeasureTheory Subgroup Norms.L2Operator
  Real

/-- The letters `((a, b), c, d)` that index the derivatives of a convolution on `G₁`: `(a, b)` is
the matrix unit along which the function is differentiated, and `c`, `d` select the entries of `y`
and `y⁻¹` that the weight gains. -/
abbrev MatrixAlgebra.Shape.ConvolutionDerivIndex (𝔰 : Shape) : Type :=
  (𝔰.BesselIndex × 𝔰.BesselIndex) × 𝔰.BesselIndex × 𝔰.BesselIndex

/-- The weight on `G₁` attached to a word, starting from `φ` at the empty word: the letter
`((a, b), c, d)` multiplies the weight at `y` by the entry `(a, d)` of `y⁻¹` and the entry `(c, b)`
of `y`, over `R ^ 2`. -/
noncomputable def PoincareMap.RealPlace.convolutionWeight {𝔰 : Shape} (R : ℝ) (φ : 𝔰.G₁ → ℂ) :
    List 𝔰.ConvolutionDerivIndex → 𝔰.G₁ → ℂ
  | [] => φ
  | ((a, b), c, d) :: i => fun y ↦ convolutionWeight R φ i y * (y⁻¹.val a d * y.val c b / R ^ 2)

lemma PoincareMap.RealPlace.convolutionWeight_nil {𝔰 : Shape} (R : ℝ) (φ : 𝔰.G₁ → ℂ) :
    convolutionWeight R φ [] = φ :=
  rfl

lemma PoincareMap.RealPlace.convolutionWeight_cons {𝔰 : Shape} (R : ℝ) (φ : 𝔰.G₁ → ℂ)
    (a b c d : 𝔰.BesselIndex) (i : List 𝔰.ConvolutionDerivIndex) (y : 𝔰.G₁) :
    convolutionWeight R φ (((a, b), c, d) :: i) y =
      convolutionWeight R φ i y * (y⁻¹.val a d * y.val c b / R ^ 2) :=
  rfl

lemma PoincareMap.RealPlace.measurable_convolutionWeight {𝔰 : Shape} (R : ℝ) {φ : 𝔰.G₁ → ℂ}
    (hφ : Measurable φ) (i : List 𝔰.ConvolutionDerivIndex) :
      Measurable (convolutionWeight R φ i) := by
  induction i with
  | nil => exact hφ
  | cons l i ih => exact ih.mul (by fun_prop)

/-- Let `0 < R` and let the function `φ` on `G₁` vanish at every `y` of operator norm greater than
`R`. The weight `convolutionWeight R φ i` at `y` is `φ y` times one factor for each letter of the
word `i`: an entry of `y⁻¹` times an entry of `y`, divided by `R ^ 2`. Its norm at `y` is at most
`‖φ y‖`. -/
lemma PoincareMap.RealPlace.norm_convolutionWeight_le {𝔰 : Shape} {R : ℝ} (hR : 0 < R) {φ : 𝔰.G₁ → ℂ}
    (hφ_supp : ∀ y : 𝔰.G₁, φ y ≠ 0 → ‖(y : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ R)
    (i : List 𝔰.ConvolutionDerivIndex) (y : 𝔰.G₁) : ‖convolutionWeight R φ i y‖ ≤ ‖φ y‖ := by
  induction i with
  | nil => rfl
  | cons l i ih =>
    obtain ⟨⟨a, b⟩, c, d⟩ := l
    grw [convolutionWeight_cons, norm_mul, ih]
    by_cases hy : φ y = 0
    · simp [hy]
    -- Both entries have norm at most `‖y‖ = ‖y⁻¹‖ ≤ R`.
    have entry_le : ‖y.val c b‖ ≤ R := (norm_apply_le_l2_opNorm c b).trans (hφ_supp y hy)
    have inv_entry_le : ‖y⁻¹.val a d‖ ≤ R := by
      grw [norm_apply_le_l2_opNorm, U.norm_inv, hφ_supp y hy]
    grw [norm_div, norm_mul, entry_le, inv_entry_le]
    simp [abs_of_pos hR, hR.ne', ← sq]

/-- Let `V w` be bounded continuous functions on `G₁` such that along a curve `γ` in `G₁` with
`γ' = γ X` the derivative of `V w ∘ γ` is `∑ X a b • V ((a, b) :: w) ∘ γ`. Since
`g e^X y = g y e^(y⁻¹ X y)`, a derivative of `g ↦ ∫ ψ i y • V w (g y)` is a sum of such integrals in
which the weight gains an entry of `y⁻¹` and an entry of `y`. If the integrable weights `ψ` carry
these factors divided by `R ^ 2`, the integrals `W i g = ∫ ψ i y • V (i.map Prod.fst) (g y)` satisfy
`HasDerivWords W (R ^ 2)`: along a curve with `γ' = γ X` and `‖X‖ ≤ C` the derivative of `W i ∘ γ`
exists and has norm at most `R ^ 2 C ∑ l, ‖W (l :: i) γ‖`, over the letters `l = ((a, b), c, d)`. -/
lemma PoincareMap.RealPlace.hasDerivWords_integral {𝔰 : Shape} {I : Type} [Fintype I] {R : ℝ} (hR : 0 < R)
    {V : List 𝔰.EntryIndex → C(𝔰.G₁, EuclideanSpace ℂ I)}
    (V_bounded : ∀ w : List 𝔰.EntryIndex, IsBoundedMeasurable (V w))
    (V_deriv : ∀ (w : List 𝔰.EntryIndex) (γ : ℝ → 𝔰.G₁)
      (X : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ (γ s : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)) (γ t * X) t →
      HasDerivAt (V w ∘ γ) (∑ a : 𝔰.BesselIndex, ∑ b : 𝔰.BesselIndex, X a b • V ((a, b) :: w) (γ t))
        t)
    {ψ : List 𝔰.ConvolutionDerivIndex → 𝔰.G₁ → ℂ}
    (ψ_cons : ∀ (a b c d : 𝔰.BesselIndex) (i : List 𝔰.ConvolutionDerivIndex) (y : 𝔰.G₁),
      ψ (((a, b), c, d) :: i) y = ψ i y * (y⁻¹.val a d * y.val c b / R ^ 2))
    (ψ_int : ∀ i : List 𝔰.ConvolutionDerivIndex, Integrable (ψ i)) :
    HasDerivWords
      (fun (i : List 𝔰.ConvolutionDerivIndex) (g : 𝔰.G₁) ↦ ∫ y : 𝔰.G₁,
        ψ i y • V (i.map Prod.fst) (g * y))
      (R ^ 2) := by
  -- Differentiate under the integral; the `V w` are bounded and the weights integrable.
  intro i γ X C t₀ h_curve
  let T (i : List 𝔰.ConvolutionDerivIndex) (g y : 𝔰.G₁) : EuclideanSpace ℂ I :=
    ψ i y • V (i.map Prod.fst) (g * y)
  have T_int (i : List 𝔰.ConvolutionDerivIndex) (g : 𝔰.G₁) : Integrable (T i g) :=
    (V_bounded _).integrable_smul (ψ_int i) g
  -- The letter `((a, b), c, d)` enters the derivative with the entry `(d, c)` of `R ^ 2 • X t`.
  let coeff (t : ℝ) : 𝔰.ConvolutionDerivIndex → ℂ := fun (_, c, d) ↦ (R ^ 2 • X t) d c
  let F' (t : ℝ) (y : 𝔰.G₁) : EuclideanSpace ℂ I := ∑ l, coeff t l • T (l :: i) (γ t) y
  let N : Set ℝ := {t | HasDerivAt (fun s ↦ (γ s : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ))
    (γ t * X t) t ∧ ‖X t‖ ≤ C}
  have t₀_mem : t₀ ∈ N := h_curve.self_of_nhds
  have coeff_le (t : ℝ) (ht : t ∈ N) (l : 𝔰.ConvolutionDerivIndex) : ‖coeff t l‖ ≤ R ^ 2 * C := by
    grw [norm_apply_le_l2_opNorm, norm_smul, ht.2, Real.norm_of_nonneg (by positivity)]
  have T_deriv (y : 𝔰.G₁) (t : ℝ) (ht : t ∈ N) : HasDerivAt (fun t ↦ T i (γ t) y) (F' t y) t := by
    let Y : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ := y⁻¹ * X t * y
    have log_deriv : HasDerivAt (fun s ↦ ((γ s * y : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ))
        ((γ t * y : 𝔰.G₁) * Y) t := by simpa [Y, mul_assoc] using ht.1.mul_const _
    -- The entries of `Y = y⁻¹ * X t * y` bring the new factors of the weights.
    have Y_apply (a b : 𝔰.BesselIndex) :
        ψ i y * Y a b = ∑ c, ∑ d, coeff t ((a, b), c, d) * ψ (((a, b), c, d) :: i) y := by
      simp only [Y, coeff, ψ_cons, InvMemClass.coe_inv, coe_units_inv, mul_apply, Finset.sum_mul,
        Finset.mul_sum, Matrix.smul_apply, real_smul, ofReal_pow]
      congr! 2
      field
    have F'_eq : ψ i y • ∑ a, ∑ b, Y a b • V ((a, b) :: i.map Prod.fst) (γ t * y) = F' t y := by
      simp only [F', T, sum_prod_type, List.map_cons, Finset.smul_sum, smul_smul, Y_apply,
        Finset.sum_smul]
    exact ((V_deriv _ (fun s ↦ γ s * y) Y t log_deriv).fun_const_smul (ψ i y)).congr_deriv F'_eq
  -- For this fixed word, only the finitely many extensions by one letter enter the derivative.
  let values (l : 𝔰.ConvolutionDerivIndex) : Set ℝ :=
    Set.range fun g : 𝔰.G₁ ↦ ‖V ((l :: i).map Prod.fst) g‖
  have h_values : BddAbove (⋃ l ∈ (Set.univ : Set 𝔰.ConvolutionDerivIndex), values l) := by
    refine Set.finite_univ.bddAbove_biUnion.2 (fun l _ ↦ ?_)
    obtain ⟨M, hM⟩ := (V_bounded ((l :: i).map Prod.fst)).bounded
    refine ⟨M, ?_⟩
    rintro _ ⟨g, rfl⟩
    exact hM g
  obtain ⟨M, hM⟩ := h_values
  have hV (l : 𝔰.ConvolutionDerivIndex) (g : 𝔰.G₁) :
      ‖V ((l :: i).map Prod.fst) g‖ ≤ M :=
    hM (Set.mem_iUnion₂.2 ⟨l, Set.mem_univ _, ⟨g, rfl⟩⟩)
  have hC : 0 ≤ C := (norm_nonneg _).trans t₀_mem.2
  have F'_le (y : 𝔰.G₁) (t : ℝ) (ht : t ∈ N) :
      ‖F' t y‖ ≤ ∑ l, R ^ 2 * C * (‖ψ (l :: i) y‖ * M) := by
    grw [norm_sum_le, norm_smul_le, coeff_le t ht, norm_smul_le, hV]
  have deriv_integral : HasDerivAt (fun t ↦ ∫ y, T i (γ t) y) (∫ y, F' t₀ y) t₀ :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := N) h_curve (.of_forall (by fun_prop))
      (T_int i (γ t₀)) (by fun_prop) (.of_forall F'_le) (by fun_prop) (.of_forall T_deriv)).2
  refine ⟨∫ y, F' t₀ y, deriv_integral, ?_⟩
  calc
    _ = ‖∑ l, coeff t₀ l • ∫ y, T (l :: i) (γ t₀) y‖ := by
      simp (disch := fun_prop) only [F', integral_finsetSum, integral_smul]
    _ ≤ _ := by grw [norm_sum_le, norm_smul_le, coeff_le t₀ t₀_mem]

end SobolevCell
