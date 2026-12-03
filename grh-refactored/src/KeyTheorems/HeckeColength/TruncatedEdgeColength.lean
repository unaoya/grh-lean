module

public import KeyTheorems.HeckeColength.ElementaryDivisorTheorem
public import NumberTheory.ProductFormula.TruncatedColength

/-! # Truncated colength in the natural edge Hecke coordinates 

## Relation to the literature

Source: new. A consequence of `HeckeColength.FrobeniusCycle.elementary_divisors`, shown for this
proof.
-/

open New Analysis FormalSeries MatrixAlgebra NumberFields SchurModule Selmer

@[expose] public section


open scoped NNReal Pointwise

namespace HeckeColength.FrobeniusCycle

open Matrix Submodule

private lemma curry_single {O X J : Type*} [CommRing O] [DecidableEq X] [DecidableEq J]
    (j : X × J) :
    LinearEquiv.curry O O X J (Pi.single j (1 : O)) = Pi.single j.1 (Pi.single j.2 1) := by
  ext x w
  by_cases hx : x = j.1 <;> by_cases hw : w = j.2 <;>
    simp [Prod.ext_iff, hx, hw]

private lemma truncatedColength_of_curry_onto {O X J : Type*} [CommRing O] [Fintype X]
    [Fintype J] [DecidableEq X] [DecidableEq J] {p m : ℕ} {cost : ℝ} (hp : 1 < p)
    (F : Module.End O (X → J → O)) (hF : IsOntoUpToColength (p : O) ⊤ m F cost)
    (v : Valuation O ℝ≥0) (h_integral : ∀ a : O, v a ≤ 1) (hv : v (p : O) = (p : ℝ≥0)⁻¹) :
    let A : Matrix (X × J) (X × J) O :=
      Matrix.of fun i j ↦ F (Pi.single j.1 (Pi.single j.2 1)) i.1 i.2
    Matrix.truncatedColength p v A ((p : O) ^ m) ≤ cost := by
  let A : Matrix (X × J) (X × J) O := Matrix.of fun i j ↦ F (Pi.single j.1 (Pi.single j.2 1)) i.1 i.2
  change Matrix.truncatedColength p v A ((p : O) ^ m) ≤ cost
  let c := LinearEquiv.curry O O X J
  let f := c.symm.toLinearMap ∘ₗ F ∘ₗ c.toLinearMap
  have h_mat : LinearMap.toMatrix' f = A := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    change F (c (Pi.single j 1)) i.1 i.2 = _
    rw [curry_single]
    rfl
  have h_map (x : X × J → O) : A.mulVecLin x = f x := by
    rw [← h_mat]
    exact LinearMap.toMatrix'_mulVec f x
  obtain ⟨-, l, hl, h_colength⟩ := hF
  have h_idx :
      ColengthDvd ⊤ (A.mulVecLin.range ⊔ (p : O) ^ m • ⊤) ((p : O) ^ l) := by
    refine h_colength.comap c.toLinearMap (fun _ _ ↦ mem_top) fun x _ hx ↦ ?_
    obtain ⟨u, ⟨y, -, rfl⟩, w, hw, h⟩ := Submodule.mem_sup.1 hx
    obtain ⟨z, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists w _ _).1 hw
    refine Submodule.mem_sup.2 ⟨A.mulVecLin (c.symm y), ⟨_, rfl⟩, (p : O) ^ m • c.symm z,
      (Submodule.mem_smul_pointwise_iff_exists _ _ _).2 ⟨_, mem_top, rfl⟩, c.injective ?_⟩
    rw [map_add, h_map, map_smul]
    simpa only [f, LinearMap.comp_apply, LinearEquiv.coe_coe, c.apply_symm_apply] using h
  exact (Matrix.truncatedColength_le_of_colengthDvd A hp v h_integral hv h_idx).trans hl

/-- The cost of the two end matrices, the near inverse and the extra generators bounds
the truncated colength of the edge Hecke matrix. The matrix acts on the product of the
class, exponent and multiplicity indices. -/
theorem truncatedColength_edgeHeckeOperator_le {N k n : ℕ} {W O : Type} [NeZero N] [CommRing W]
    [IsLocalRing W] [CommRing O] [IsDomain O] [ValuationRing O] [CharZero O]
    (T : FrobeniusCycle N W O) {X H : Type*} [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H]
    (hp : ¬IsUnit (T.p : O)) {r : ℕ} {θ : ℝ} (h_large : T.IsLargeDegree k n r θ)
    [Fintype (ParahoricCosets W k r)] (𝓔 : EdgeCoordinates W O k r X H) (m : ℕ)
    (v : Valuation O ℝ≥0) (h_integral : ∀ a : O, v a ≤ 1) (hv : v (T.p : O) = (T.p : ℝ≥0)⁻¹) :
    let A : Matrix (X × (Exponents N k n × H)) (X × (Exponents N k n × H)) O :=
      Matrix.of fun i j ↦
        T.edgeHeckeOperator n (Equiv.refl _) 𝓔 (Pi.single j.1 (Pi.single j.2 1)) i.1 i.2
    Matrix.truncatedColength T.p v A ((T.p : O) ^ m) ≤
      (divisorConstant N T.P k n r + 2 * (N * T.multinomialExponent k : ℝ) + θ * m) *
        (Nat.card X * Nat.card (Exponents N k n × H)) := by
  exact truncatedColength_of_curry_onto T.prime.one_lt _
    (T.elementary_divisors_edgeHeckeOperator hp h_large 𝓔 m) v h_integral hv

/-- The same exact bound in any numbering of the Weyl, exponent and multiplicity indices. -/
theorem truncatedColength_edgeHeckeOperator_reindex_le {N k n : ℕ} {W O : Type}
    [NeZero N] [CommRing W] [IsLocalRing W] [CommRing O] [IsDomain O] [ValuationRing O] [CharZero O]
    (T : FrobeniusCycle N W O) {X H I : Type*} [Fintype X] [DecidableEq X]
    [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
    (hp : ¬IsUnit (T.p : O)) {r : ℕ} {θ : ℝ} (h_large : T.IsLargeDegree k n r θ)
    [Fintype (ParahoricCosets W k r)] (J : I ≃ Exponents N k n × H)
    (𝓔 : EdgeCoordinates W O k r X H) (m : ℕ)
    (v : Valuation O ℝ≥0) (h_integral : ∀ a : O, v a ≤ 1) (hv : v (T.p : O) = (T.p : ℝ≥0)⁻¹) :
    let A : Matrix (X × I) (X × I) O :=
      Matrix.of fun i j ↦ T.edgeHeckeOperator n J 𝓔 (Pi.single j.1 (Pi.single j.2 1)) i.1 i.2
    Matrix.truncatedColength T.p v A ((T.p : O) ^ m) ≤
      (divisorConstant N T.P k n r + 2 * (N * T.multinomialExponent k : ℝ) + θ * m) *
        (Nat.card X * Nat.card I) := by
  let e := (Equiv.refl X).prodCongr J
  let F := T.edgeHeckeOperator n (Equiv.refl _) 𝓔
  let A₀ : Matrix (X × (Exponents N k n × H)) (X × (Exponents N k n × H)) O :=
    Matrix.of fun i j ↦ F (Pi.single j.1 (Pi.single j.2 1)) i.1 i.2
  let A : Matrix (X × I) (X × I) O :=
    Matrix.of fun i j ↦ T.edgeHeckeOperator n J 𝓔 (Pi.single j.1 (Pi.single j.2 1)) i.1 i.2
  have h_reindex (u : X → Exponents N k n × H → O) (x : X) (i : I) :
      T.edgeHeckeOperator n J 𝓔 (fun x j ↦ u x (J j)) x i = F u x (J i) := by
    simp only [F, edgeHeckeOperator_apply, Equiv.refl_apply]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← J.symm.sum_comp]
    simp only [Equiv.apply_symm_apply]
  have h_mat : A = A₀.submatrix e e := by
    ext i j
    let u : X → Exponents N k n × H → O := Pi.single j.1 (Pi.single (J j.2) 1)
    have h_single : Pi.single j.1 (Pi.single j.2 (1 : O)) = fun x l ↦ u x (J l) := by
      funext x l
      by_cases hx : x = j.1 <;> by_cases hl : l = j.2 <;>
        simp [u, hx, hl, J.injective.eq_iff]
    change T.edgeHeckeOperator n J 𝓔 (Pi.single j.1 (Pi.single j.2 1)) i.1 i.2 =
      F u i.1 (J i.2)
    rw [h_single]
    exact h_reindex _ _ _
  change Matrix.truncatedColength T.p v A ((T.p : O) ^ m) ≤ _
  rw [h_mat, Matrix.truncatedColength_submatrix_equiv, Nat.card_congr J]
  exact T.truncatedColength_edgeHeckeOperator_le hp h_large 𝓔 m v h_integral hv

end HeckeColength.FrobeniusCycle

end
