module

public import AutomorphicTheory.AutomorphicForm.GLn.Dual
public import New.YoungDiagram.Weights.SourceDiagramBoxes
public import Foundations.LinearAlgebra.Colength
public import NumberTheory.CyclotomicTower.NumberTheory.Field.WeilData
public import New.AutomorphicForm.SourceForms.LevelPrimeSourceForms

/-!
# Colength after changing the source lattice and applying Up

| Notation | Meaning |
|---|---|
| `N` | Split rational prime at which integrality is measured |
| `chosen` | Places selecting the coordinates changed by the diagonal point |
| `δᵛ` | Dual diagonal point |
| `S` | Subspace of algebraic forms |
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

local instance {P : Parameters} (D : Data P) [PadicPlace D.N] :
    IsSplitLevel (P.conjugateInducedPlaces D.towerExp D.N) D.N :=
  P.isSplitLevel_conjugateInducedPlaces D.towerExp D.N (Parameters.modEq_one_of_q₂_sq (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq)

noncomputable section

namespace AutomorphicForm

open Matrix Finset Equiv IsSplitLevel NumberField

/-- The change from the dual to the diagonal lattice at the level prime has colength
dividing the product of the powers contributed by the last coordinate of each tableau.
Rewritten from `New.Data.colengthDvd_integralFormAt_diagPointN`. -/
lemma colengthDvd_integralFormAt_of_diagonal_last_coordinate
    {E I : Type} [Field E] [CMType E] [Fintype I] [DecidableEq I]
    {N : ℕ} [Fact N.Prime] [PadicPlace N]
    (K : Subgroup (Gf E (I ⊕ Unit))) [IsLevel K]
    (κ : InfinitePlace E → ℕ → ℕ) (δ δ' d : Gf E (I ⊕ Unit))
    (γ : StdClasses K → U (stdSpace E (I ⊕ Unit)).J)
    (h_dual : ∀ c, stdEmbFin (γ c) * c.out * δ' ∈ integralAbove (I ⊕ Unit) N)
    (h_diagPoint : ∀ c, d * (stdEmbFin (γ c) * c.out * δ) ∈ integralAbove (I ⊕ Unit) N)
    (h_level : ∀ k : K, δ⁻¹ * k.val * δ ∈ integralAbove (I ⊕ Unit) N)
    (h_diagonal : ∀ τ : InfinitePlace E,
      GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ)) d⁻¹.val =
        diagGL fun i : I ⊕ Unit ↦ if i.isLeft then 1 else .mk0 (N : ℂ_[N]) NeZero.out) :
    let S := levelSpace (algFormRep (E := E) (n := I ⊕ Unit) κ 0) K 1
    ColengthDvd (IntegralFormAt S δ') (IntegralFormAt S δ)
      (N ^ ∑ i : StdClasses K × WeylIndex (I ⊕ Unit) κ, ∑ τ, tableauWeight i.2 τ (.inr ())) := by
  intro S
  classical
  -- Evaluate at class representatives `r c` adapted to both points. A form lies in `𝒜^L` if each
  -- coordinate is divisible by `N` to its degree in the last variable.
  let J : Type := StdClasses K × WeylIndex (I ⊕ Unit) κ
  let r (c : StdClasses K) : Gf E (I ⊕ Unit) := stdEmbFin (γ c) * c.out
  let ev : AlgForm (E := E) (I ⊕ Unit) κ 0 →ₗ[embValRing] J → ℂ :=
    { toFun φ i := φ.val (r i.1) i.2, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  let incl : (J → embValRing) →ₗ[embValRing] J → ℂ := (Algebra.linearMap embValRing ℂ).compLeft J
  let A : Matrix J J embValRing := diagonal fun i ↦ N ^ ∑ τ, tableauWeight i.2 τ (.inr ())
  have h_diag : ColengthDvd (.map incl ⊤) (.map incl A.mulVecLin.range)
      (N ^ (∑ i : J, ∑ τ, tableauWeight i.2 τ (.inr ()))) :=
    (by
      simpa only [A, prod_pow_eq_pow_sum] using
        (ColengthDvd.of_diagonal (fun i : J ↦ (N : embValRing) ^ ∑ τ, tableauWeight i.2 τ (.inr ()))).map
          incl le_sup_left le_rfl)
  refine h_diag.comap ev ?_ ?_
  · -- The values at the `r c` of a form in `𝒜^∨` have integral coordinates.
    rintro φ ⟨-, hφ : GaugeLe (δ') 1 φ⟩
    exact ⟨fun i ↦ ⟨ev φ i, (weylGauge_le_one_iff _ (h_dual i.1)).1 (hφ (r i.1)) i.2⟩,
      trivial, rfl⟩
  rintro φ ⟨hφ : φ ∈ S, -⟩ ⟨_, ⟨y, rfl⟩, hy : incl (A *ᵥ y) = ev φ⟩
  refine ⟨hφ, fun g ↦ ?_⟩
  obtain ⟨c, η, k, rfl⟩ : ∃ (c : StdClasses K) (η : U (stdSpace E (I ⊕ Unit)).J)
      (k : K), g = stdEmbFin η * c.out * k :=
    exists_eq_map_mul_rep_mul stdEmbFin (K) Quotient.out_eq g
  -- The point `r c * k * δ_0` is `d⁻¹` times an integral factor.
  have h_point : d * (r c * (k * δ)) ∈ integralAbove (I ⊕ Unit) N := by
    simpa [r, mul_assoc] using mul_mem (h_diagPoint c) (h_level k)
  have h_value : ιₚ ∘ φ.val (r c) =
      schur κ (fun _ ↦ diagonal (1 ⊕ᵥ N)) *ᵥ fun w ↦ ιₚ (y (c, w)) := by
    ext w
    have h_entry : φ.val (r c) w = (A *ᵥ y) (c, w) := (congrFun hy (c, w)).symm
    simp [h_entry, A, schur_diagonal,
      prod_pow_eq_pow_sum, mulVec_diagonal]
  have h_class : φ.val (stdEmbFin η * c.out * k) =
      (stdSpace E (I ⊕ Unit)).weightRep κ 0 η (φ.val c.out) := by
    simpa using levelSpace_smoothFormRep_apply hφ η c.out k
  have h_rep : φ.val (r c) =
      (stdSpace E (I ⊕ Unit)).weightRep κ 0 (γ c) (φ.val c.out) := by
    simpa [r] using levelSpace_smoothFormRep_apply hφ (γ c) c.out 1
  calc
    _ = weylGauge κ 0 (r c * (k.val * δ)) (φ.val (r c)) := by
      rw [h_class, h_rep, mul_assoc, mul_assoc, mul_assoc, weylGauge_embFin, weylGauge_embFin]
    _ = weylGauge κ 0 d⁻¹ (φ.val (r c)) := by
      rw [← weylGauge_mul_of_mem_integralAbove d⁻¹ h_point, inv_mul_cancel_left d]
    _ = ‖fun w ↦ ιₚ (y (c, w))‖ := by
      -- `d` acts at each `τ` by the inverse of `diag (1, …, 1, N)`.
      have h_map (τ : InfinitePlace E) :
          (GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ)) d.val).val =
            diagonal (1 ⊕ᵥ fun _ : Unit ↦ (N : ℂ_[N])⁻¹) := by
        rw [← inv_inv d, Gf.coe_inv, map_inv, h_diagonal, ← map_inv, coe_diagGL]
        congr 1
        funext i
        cases i <;> simp
      have hN : (N : ℂ_[N]) ≠ 0 := by exact_mod_cast (Fact.out : N.Prime).ne_zero
      have h_cancel (i : I ⊕ Unit) :
          ((1 : I → ℂ_[N]) ⊕ᵥ fun _ : Unit ↦ (N : ℂ_[N])⁻¹) i *
            ((1 : I → ℂ_[N]) ⊕ᵥ (N : Unit → ℂ_[N])) i = 1 := by
        cases i <;> simp [hN]
      simp [weylGauge, h_value, weylRep, h_map, h_cancel, -coe_units_inv]
    _ ≤ 1 := (pi_norm_le_iff_of_nonempty _).2 fun w ↦ (y (c, w)).prop

end AutomorphicForm

namespace SchurModule

open Matrix Finset Equiv

/-- Summing the degree over all basis tableaux treats every variable equally:
conjugating a diagonal matrix by a transposition preserves its Schur determinant. -/
lemma sum_tableauWeight_over_basis_eq
    {I J C : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype C]
    (columns : J → ℕ → ℕ) (a b : I) :
    (∑ i : C × WeylIndex I columns, ∑ τ : J, tableauWeight i.2 τ a) =
      ∑ i : C × WeylIndex I columns, ∑ τ : J, tableauWeight i.2 τ b := by
  let A : Matrix I I ℤ := (diagonal fun c : I ↦ if c = a then 2 else 1).submatrix id (swap a b)
  let B : Matrix I I ℤ := submatrix 1 (swap a b) id
  have hAB : A * B = diagonal fun c : I ↦ if c = a then 2 else 1 := by simp [A, B]
  have hBA : B * A = diagonal fun c : I ↦ if c = b then 2 else 1 := by
    simp [A, B, ← submatrix_mul, swap_apply_eq_iff]
  have h_degree :
      (∑ i : WeylIndex I columns, ∑ τ : J, tableauWeight i τ a) =
        ∑ i : WeylIndex I columns, ∑ τ : J, tableauWeight i τ b := by
    simpa [hAB, hBA, schur_diagonal, prod_pow_eq_pow_sum] using
      det_mul_comm (schur columns (fun _ : J ↦ A)) (schur columns (fun _ : J ↦ B))
  simp only [Fintype.sum_prod_type, h_degree]

/-- The total degree in any one variable, multiplied by the number of variables,
is bounded by the number of basis vectors times the total bound on the boxes. -/
lemma card_mul_sum_tableauWeight_over_basis_le
    {I J C : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype C]
    (columns : J → ℕ → ℕ) (a : ℕ) (u : I)
    (h_boxes : ∀ τ : J, ∑ h ∈ range (Fintype.card I), h * columns τ h ≤ a) :
    Fintype.card I * (∑ i : C × WeylIndex I columns, ∑ τ : J, tableauWeight i.2 τ u) ≤
      Fintype.card (C × WeylIndex I columns) * (Fintype.card J * a) := by
  calc
    _ = ∑ c : I, ∑ i : C × WeylIndex I columns, ∑ τ : J, tableauWeight i.2 τ c := by
      simp [fun c ↦ sum_tableauWeight_over_basis_eq (C := C) columns c u]
    _ = ∑ i : C × WeylIndex I columns, ∑ τ : J, ∑ c : I, tableauWeight i.2 τ c :=
      sum_comm_cycle.symm
    _ ≤ ∑ _i : C × WeylIndex I columns, ∑ _τ : J, a :=
      sum_le_sum fun i _ ↦ sum_le_sum fun τ _ ↦ (sum_tableauWeight i.2 τ).trans_le (h_boxes τ)
    _ = _ := by simp

end SchurModule

namespace AutomorphicForm

open Matrix GeneralLinearGroup NumberField

/-- Multiplying the reference point by the inverse of an integral matrix
preserves a gauge bound for the untwisted Weyl representation. -/
lemma GaugeLe.inv_of_integral_weight_matrices
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {κ : InfinitePlace E → ℕ → ℕ}
    {d : Gf E n} {φ : AlgForm n κ 0} {c : ℝ}
    (hφ : GaugeLe 1 c φ)
    (h_int : ∀ (τ : InfinitePlace E) (i j : n),
      ‖(GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ)) d.val).val i j‖ ≤ 1) :
    GaugeLe d⁻¹ c φ := by
  intro g
  let A (τ : InfinitePlace E) : Matrix n n ℂ_[p] :=
    (GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ)) d.val).val
  let ξ : WeylIndex n κ → ℂ_[p] :=
    weylRep κ 0 (fun τ : InfinitePlace E ↦
      GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ)) (g * 1)⁻¹.val) *ᵥ ιₚ ∘ φ.val g
  calc
    _ = ‖schur κ A *ᵥ ξ‖ := by
      simp [weylGauge, weylRep, A, ξ, -coe_units_inv]
    _ ≤ ‖ξ‖ := Rows.norm_schur_mulVec_le .refl h_int ξ
    _ ≤ c := hφ g

open IsSplitLevel in
/-- `IntegralFormAt S 1 ≤ IntegralFormAt S δᵛ` for the dual diagonal point
`δᵛ` at a split prime of the cyclotomic tower. -/
lemma integralFormAt_one_le_dualLevelDiagonalPoint
    (P : Parameters) (s N : ℕ) [Fact N.Prime] [PadicPlace N]
    (h_split : N ≡ 1 [MOD P.q₁ s * P.d])
    {I : Type} [Fintype I] [DecidableEq I]
    {κ : InfinitePlace (P.E s) → ℕ → ℕ}
    (chosen : Finset (FinPlace (P.E s))) (S : Submodule ℂ (AlgForm (I ⊕ Unit) κ 0)) :
    let : IsSplitLevel (P.conjugateInducedPlaces s N) N :=
      P.isSplitLevel_conjugateInducedPlaces s N h_split
    IntegralFormAt (p := N) S 1 ≤
      IntegralFormAt S (dualLevelDiagonalPoint (N := N) (P.conjugateInducedPlaces s N) I chosen) := by
  intro h_level
  classical
  let A := P.conjugateInducedPlaces s N
  let d := levelDiagonalPoint (N := N) A I (A \ chosen)
  have h_dual : dualLevelDiagonalPoint (N := N) A I chosen = d⁻¹ := by
    simp [d, dualLevelDiagonalPoint, levelDiagonalPoint, diagN_eq_sdiff_mul chosen]
  rw [h_dual]
  intro φ hφ
  refine ⟨hφ.1, GaugeLe.inv_of_integral_weight_matrices (p := N) hφ.2 ?_⟩
  intro τ i j
  simp only [d, A, P.map_adeleExtension_weightEmbedding_levelDiagonalPoint s N h_split,
    coe_diagGL, diagonal_apply]
  split_ifs <;> simp [norm_p_lt_one.le]

/-- A weighted sum of right translates preserves a gauge bound when the
coefficients are integral and the reference points match up to right
multiplication by an integral matrix. -/
lemma GaugeLe.of_sum_right_translates
    {E n A : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
    {d d' : Gf E n} {φ ψ : AlgForm n κ e} {c : ℝ}
    (s : Finset A) (coeff : A → ℂ) (r : A → Gf E n)
    (hc : 0 ≤ c) (hφ : GaugeLe d c φ)
    (h_coeff : ∀ a ∈ s, ‖ιₚ (coeff a)‖ ≤ 1)
    (h_r : ∀ a ∈ s, d'⁻¹ * r a * d ∈ integralAbove n p)
    (h_value : ∀ g, ψ.val g = ∑ a ∈ s, coeff a • φ.val (g * r a)) :
    GaugeLe d' c ψ := by
  intro g
  rw [h_value g]
  refine weylGauge_sum_le (g * d') hc fun a ha ↦ ?_
  rw [weylGauge_smul, ← weylGauge_mul_of_mem_integralAbove _ (h_r a ha)]
  have h_point : g * d' * (d'⁻¹ * r a * d) = g * r a * d := by simp [mul_assoc]
  rw [h_point]
  exact (mul_le_of_le_one_left (norm_nonneg _) (h_coeff a ha)).trans (hφ (g * r a))

end AutomorphicForm

namespace AutomorphicForm.IsSplitLevel

open Matrix NumberField SemilocalField

/-- The split-level upward operator preserves a gauge bound after replacing the
reference point by its product with the embedded inverse diagonal. -/
lemma gaugeLe_upOperator_conjugatedLevelEmbedding
    {E I : Type} [Field E] [CMType E] [WeilData E] [Fintype I] [DecidableEq I]
    {N : ℕ} [Fact N.Prime] [PadicPlace N]
    {places : Finset (FinPlace E)} [IsSplitLevel places N]
    {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
    (δ : Gf E (I ⊕ Unit)) {φ : AlgForm (I ⊕ Unit) κ e} {c : ℝ}
    (hφ : GaugeLe δ c φ) (hc : 0 ≤ c)
    (h_coeff : ∀ y : places → ZMod N, ‖ιₚ (psiN y)‖ ≤ 1) :
    let π := Rep.of (X := AlgForm (I ⊕ Unit) κ e)
      ((algFormRep κ e).comp (conjugatedLevelEmbedding places δ))
    GaugeLe (δ * embedGL (diagNInv (P := places) (n := I))) c (upOperator π φ) := by
  classical
  intro π
  let δ' := δ * embedGL (diagNInv (P := places) (n := I))
  let k (y : I ⊕ Unit → places → ZMod N) : Gf E (I ⊕ Unit) := embedGL (inclGL (lastRowColGL y))
  let r y := δ' * k y * δ⁻¹
  have h_value (g : Gf E (I ⊕ Unit)) : (upOperator π φ).val g =
      ∑ y with IsUnit (y (.inr ())), psiN (y (.inr ())) • φ.val (g * r y) := by
    simp [π, upOperator, r, k, δ', mul_assoc]
  refine GaugeLe.of_sum_right_translates (p := N) (d := δ) (d' := δ')
    (φ := φ) (ψ := upOperator π φ) _ _ r hc hφ
    (fun y _ ↦ h_coeff (y (.inr ()))) ?_ h_value
  intro y _
  have h_point : δ'⁻¹ * r y * δ = k y := by simp [r, mul_assoc]
  rw [h_point]
  exact mem_integralAbove_of_inclGL_eq (P := places)
    (g := k y) (a := lastRowColGL y) (atPlaces_embedGL (inclGL (lastRowColGL y))).symm

end AutomorphicForm.IsSplitLevel

/-! ## Standard data -/

namespace New.Data

open Matrix Finset Equiv IsSplitLevel

variable {P : Parameters} (D : Data P)

/-- The degree in the variable `a`, summed over all pairs of a class and a basis vector of the
values of source forms. A basis vector is a family of tableaux (`WeylIndex`), one for each infinite
place `τ : D.Φ` of `E`; its degree in `a` is the number of entries equal to `a` (`tableauWeight`),
summed over `τ`. -/
noncomputable def sumDegreeOf (a : D.X 0) : ℕ :=
  ∑ i : StdClasses (D.levelX 0) × WeylIndex (D.X 0) (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)), ∑ τ : D.Φ,
    tableauWeight i.2 τ a

/-- The number `D.sumDegreeOf u` counts the entries equal to `u` in a family of tableaux, a basis
vector of the Weyl module in which source forms take values, summed over all pairs of a double coset
for the level `D.levelX 0` and such a basis vector. There are `D_X = finrank ℂ D.SourceForm` pairs,
and the mean is at most `D.f * D.a / D.k`. -/
lemma mul_sumDegreeOf_le (u : D.X 0) :
    D.k * D.sumDegreeOf u ≤ Module.finrank ℂ D.SourceForm * (D.f * D.a) := by
  let J : Type := StdClasses (D.levelX 0) × WeylIndex (D.X 0) (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a))
  have h_rank : Module.finrank ℂ D.SourceForm = Fintype.card J := by
    simp [J, Space.finrank_levelSpace_formTranslation (stdSpace D.E (D.X 0))
      ((columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)), D.lastEntry 0) 1 D.classAut_levelX_zero_eq_bot, -Fintype.card_pi,
      -MonoidHom.coe_range]
  have h_card : Fintype.card (D.X 0) = D.k := (D.card_X 0).trans D.n_apply_zero
  simpa only [sumDegreeOf, h_card, h_rank, J, Data.f, Core.numInfPlaces] using!
    SchurModule.card_mul_sum_tableauWeight_over_basis_le (C := StdClasses (D.levelX 0))
      (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) D.a u
      (fun τ ↦ sum_height_mul_columnCountsAt_le D.k D.t D.gap D.a D.aPlaces
        (D.liftWeight 1) τ h_card)

variable [PadicPlace D.N]

/-- `𝒜_ι ⊆ 𝒜^∨`, with `𝒜_ι` and `𝒜^∨` the source forms integral at `1` and at `D.dualPointN 0`. A
source form `φ` is integral at `d` if the coordinates of `(g * d)⁻¹ φ g` are `N`-integral for all
`g`. -/
lemma integralFormAt_one_le :
    IntegralFormAt D.SourceForm 1 ≤ IntegralFormAt D.SourceForm (D.dualPointN 0) :=
  AutomorphicForm.integralFormAt_one_le_dualLevelDiagonalPoint P D.towerExp D.N
    (Parameters.modEq_one_of_q₂_sq D.N_modEq_one_q₂_sq) D.piNPlaces D.SourceForm

-- Keeps definitional checks from unfolding the finite sums.
/-- For every finite adelic point `c` there is a rational point `γ` such that `γ c δ_0^∨` is
integral above `N` and `γ c δ_0` is `diag (1, …, 1, N)` at `Σ_N` times an element integral above
`N`. Here `δ_0 = D.diagPointN 0` and `δ_0^∨ = D.dualPointN 0`. -/
lemma exists_mul_dualPointN_mem_integralAbove (c : Gf D.E (D.X 0)) :
    ∃ γ : U (stdSpace D.E (D.X 0)).J,
      stdEmbFin γ * c * D.dualPointN 0 ∈ integralAbove (D.X 0) D.N ∧
      (D.diagPoint 0 (P.conjugateInducedPlaces D.towerExp D.N))⁻¹ * (stdEmbFin γ * c * D.diagPointN 0) ∈
        integralAbove (D.X 0) D.N := by
  simpa [mul_assoc] using exists_mul_mem_integralAbove D.N (c * D.dualPointN 0)
    (D.diagPoint 0 (P.conjugateInducedPlaces D.towerExp D.N))⁻¹

/-- Let `𝒜^L` and `𝒜^∨` be the modules of source forms `φ` integral at `δ_0 = D.diagPointN 0` and at
`δ_0^∨ = D.dualPointN 0`. The colength (`ColengthDvd`) of `𝒜^L` in `𝒜^∨` divides `N ^ l`, with
`l = D.sumDegreeOf (.inr ())` the sum of the degrees in the last variable. -/
lemma colengthDvd_integralFormAt_diagPointN :
    ColengthDvd (IntegralFormAt D.SourceForm (D.dualPointN 0))
      (IntegralFormAt D.SourceForm (D.diagPointN 0)) (D.N ^ D.sumDegreeOf (.inr ())) := by
  classical
  let d := (D.diagPoint 0 (P.conjugateInducedPlaces D.towerExp D.N))⁻¹
  choose γ h_dual h_diagPoint using D.exists_mul_dualPointN_mem_integralAbove
  have h_level (k : D.levelX 0) :
      (D.diagPointN 0)⁻¹ * k.val * D.diagPointN 0 ∈ integralAbove (D.X 0) D.N := by
    obtain ⟨a, -, ha⟩ := D.atPlaces_conj_mem_mirabolic k
    exact mem_integralAbove_of_inclGL_eq ha
  simpa only [sumDegreeOf] using!
    colengthDvd_integralFormAt_of_diagonal_last_coordinate (D.levelX 0)
      (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a))
      (D.diagPointN 0) (D.dualPointN 0) d (fun c ↦ γ c.out) (fun c ↦ h_dual c.out)
      (fun c ↦ h_diagPoint c.out) h_level (by
        intro τ
        simpa only [d, inv_inv, P.star_inducedPlace_mem_conjugateInducedPlaces D.towerExp D.N, ite_true]
          using D.map_adeleExtension_diagPoint 0 (P.conjugateInducedPlaces D.towerExp D.N) τ)

-- Keeps definitional checks from unfolding the finite sums.
/-- The operator `Up = upOperator (D.formRepAtN 0)`, a sum of right translates with roots of unity
as coefficients (see `upOperator_mem_sourceForm`), maps `𝒜^L`, the source forms integral at
`D.diagPointN 0`, to `𝒜^∨`, those integral at `D.dualPointN 0`. -/
lemma upOperator_mem_integralFormAt {φ : D.FormX 0}
    (hφ : φ ∈ IntegralFormAt D.SourceForm (D.diagPointN 0)) :
    upOperator (D.formRepAtN 0) φ ∈ IntegralFormAt D.SourceForm (D.dualPointN 0) := by
  refine ⟨D.upOperator_mem_sourceForm hφ.1, ?_⟩
  simpa only [diagPointN, diagPoint, dualPointN, dualLevelDiagonalPoint, levelDiagonalPoint,
    map_inv, formRepAtN, conjEmbedGL] using!
    IsSplitLevel.gaugeLe_upOperator_conjugatedLevelEmbedding
      (places := P.conjugateInducedPlaces D.towerExp D.N) (D.diagPointN 0) hφ.2 zero_le_one
      (fun y ↦ by rw [psiN, P.norm_map_selfDualAddChar])

/-- Let `𝒜_ι` and `𝒜^L` be the modules of source forms (`D.SourceForm`) that are integral at the
points `1` and `δ_0 = D.diagPointN 0`. Let `Up = upOperator (D.formRepAtN 0)` be the sum of right
translates described at `upOperator_mem_sourceForm`. Let `l = D.sumDegreeOf (.inr ())` be the summed
degree in the last variable of `X_0`. Then the index (`ColengthDvd`) in `𝒜_ι` of the preimage of
`𝒜^L` under `Up ^ i` divides `N ^ (l (i + 1))`. -/
lemma colengthDvd_comap_upOperator_pow (i : ℕ) :
    ColengthDvd (IntegralFormAt D.SourceForm 1)
      ((IntegralFormAt D.SourceForm (D.diagPointN 0)).comap
        ((upOperator (D.formRepAtN 0) ^ i).restrictScalars embValRing))
      (D.N ^ (D.sumDegreeOf (.inr ()) * (i + 1))) := by
  let T : Module.End ℂ (D.FormX 0) := upOperator (D.formRepAtN 0)
  have h_pow : (T.restrictScalars embValRing) ^ i = (T ^ i).restrictScalars embValRing := by
    apply LinearMap.ext
    intro φ
    simp only [Module.End.pow_apply, LinearMap.restrictScalars_apply, LinearMap.coe_restrictScalars]
  simpa only [h_pow, ← pow_mul] using!
    D.colengthDvd_integralFormAt_diagPointN.comap_pow D.integralFormAt_one_le
      (T.restrictScalars embValRing) (fun φ hφ ↦ D.upOperator_mem_integralFormAt hφ) i

/-- Exponent obtained by iterating the upward operator through the tower. -/
def upIntegralExponent := D.sumDegreeOf (.inr ()) * (D.ϱ + 1 + 1)

end New.Data

end
