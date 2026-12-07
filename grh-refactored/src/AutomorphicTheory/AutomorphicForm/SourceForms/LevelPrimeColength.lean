module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import Foundations.LinearAlgebra.Colength
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelPrimeCharacters
public import AutomorphicTheory.AutomorphicForm.SourceForms.LevelPrimeSourceForms
public import AutomorphicTheory.ThetaFunction.CMConstants.ConstantBound
public import NumberTheory.CyclotomicTower.NumberTheory.Field.WeilData
public import Representations.SchurModule.YoungDiagram.Weights.SourceDiagramBoxes
import AutomorphicTheory.AutomorphicForm.GLn.Dual
import AutomorphicTheory.AutomorphicForm.GLn.MixedCartanProduct
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.DeterminantTwistedSchur
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.SchurMatrix

/-!
# Colength at a split level prime

The determinant of the diagonal change of coordinates bounds the colength
between the lattices defined by two gauge points. Bounds for the upward operator use the
total weight over tableaux and the contribution of each glued pair.

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm CyclotomicTower DiscreteSeries MatrixAlgebra NumberFields SchurModule UnitaryGroups Weil

@[expose] public section


noncomputable section

namespace AutomorphicForm

open Matrix Finset NumberField

/-- The change from the dual to the diagonal lattice at the level prime has colength
dividing the product of the powers contributed by the last coordinate of each tableau. -/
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

/-- The degree in variable `a`, summed over the basis tableaux at every place and
over the finite set of class indices `C`. -/
def sumBasisTableauWeight
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (C : Type) [Fintype C] (columns : J → ℕ → ℕ) (a : I) : ℕ :=
  ∑ i : C × WeylIndex I columns, ∑ τ : J, tableauWeight i.2 τ a

/-- Summing the degree over all basis tableaux treats every variable equally:
conjugating a diagonal matrix by a transposition preserves its Schur determinant. -/
private lemma sum_tableauWeight_over_basis_eq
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
private lemma GaugeLe.inv_of_integral_weight_matrices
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
private lemma GaugeLe.of_sum_right_translates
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

namespace AutomorphicForm

open Finset in
/-- Bound the Up colength exponent by the level loss times the dimension. The weight
on each distinguished place contributes to every glued pair, while the total degree
bounds the colength cost of one Up step. -/
lemma upColengthExponent_le_of_pairWeights
    {Φ : Type} [Fintype Φ] (bPlaces : Finset Φ)
    (pairWeight : ℕ → Φ → ℕ) (pairs k degree dim : ℕ)
    (b degreeBudget levelLoss : ℝ) (h_k : 0 < k)
    (h_pair : ∀ i < pairs, ∀ τ ∈ bPlaces, b ≤ (pairWeight i τ : ℝ))
    (h_degree : (k : ℝ) * degree ≤ dim * degreeBudget)
    (h_scale : degreeBudget * (pairs + 1) ≤ k * ((pairs : ℝ) * (#bPlaces * b)))
    (h_loss : (∑ i ∈ range pairs, ∑ τ : Φ, (pairWeight i τ : ℝ)) ≤ levelLoss) :
    ((degree * (pairs + 1) : ℕ) : ℝ) ≤ levelLoss * dim := by
  classical
  have h_weights (i : ℕ) (hi : i < pairs) :
      (#bPlaces : ℝ) * b ≤ ∑ τ : Φ, (pairWeight i τ : ℝ) := by
    calc
      _ = ∑ _τ ∈ bPlaces, b := by simp
      _ ≤ ∑ τ ∈ bPlaces, (pairWeight i τ : ℝ) :=
        sum_le_sum fun τ hτ ↦ h_pair i hi τ hτ
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ Nat.cast_nonneg _)
  have h_glued : (pairs : ℝ) * (#bPlaces * b) ≤ levelLoss := by
    calc
      _ = ∑ _i ∈ range pairs, ((#bPlaces : ℝ) * b) := by simp
      _ ≤ ∑ i ∈ range pairs, ∑ τ : Φ, (pairWeight i τ : ℝ) :=
        sum_le_sum fun i hi ↦ h_weights i (mem_range.1 hi)
      _ ≤ _ := h_loss
  apply le_of_mul_le_mul_left (a := (k : ℝ)) _ (Nat.cast_pos.2 h_k)
  push_cast
  calc
    _ = ((k : ℝ) * degree) * (pairs + 1) := by ring
    _ ≤ dim * degreeBudget * (pairs + 1) := by gcongr
    _ = dim * (degreeBudget * (pairs + 1)) := by ring
    _ ≤ dim * (k * ((pairs : ℝ) * (#bPlaces * b))) := by gcongr
    _ ≤ dim * (k * levelLoss) := by gcongr
    _ = _ := by ring

end AutomorphicForm

namespace CyclotomicTower.Parameters

/-- A bound on the tower degree and a logarithmic bound on the base-field
constant give a bound on the number of infinite places. -/
lemma card_infinitePlace_le_mul_sq_of_towerDeg
    (P : Parameters) (s : ℕ) {c L : ℝ}
    (hL : 0 < L) (hc : 0 ≤ c)
    (h_deg : (towerDeg s : ℝ) ≤ c * L)
    (h_const : P.constantBound ≤ Real.log L) :
    (Fintype.card (P.Φ s) : ℝ) ≤ c * L ^ 2 := by
  have h_totient : (P.q₀.totient : ℝ) ≤ L :=
    (AdmissibleData.le_constantBound (P := P)).2.2.2.trans
      (h_const.trans ((Real.log_le_sub_one_of_pos hL).trans (sub_le_self _ zero_le_one)))
  have h_card : Fintype.card (P.Φ s) = towerDeg s * P.q₀.totient := P.numInfPlaces_E s
  have h_card_real : (Fintype.card (P.Φ s) : ℝ) = (towerDeg s : ℝ) * P.q₀.totient := by
    exact_mod_cast h_card
  calc
    _ = (towerDeg s : ℝ) * P.q₀.totient := h_card_real
    _ ≤ (c * L) * L := mul_le_mul h_deg h_totient (Nat.cast_nonneg _) (mul_nonneg hc hL.le)
    _ = _ := by ring

end CyclotomicTower.Parameters

end
