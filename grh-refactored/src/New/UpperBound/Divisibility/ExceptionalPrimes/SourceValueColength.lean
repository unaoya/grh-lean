module

public import New.AutomorphicForm.SourceForms.HeckeEdgeCoordinates
public import KeyTheorems.HeckeColength.TruncatedEdgeColength

/-! # The edge colength bound in source value coordinates -/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open HeckeColength

noncomputable section

open scoped NNReal

namespace New.Columns

open Matrix

variable {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]

open scoped Classical in
/-- For an operator intertwined with an edge Hecke operator by evaluation at integral class
representatives, the exact truncated colength bound holds in the source value coordinates.
Its matrix entries are the values of the images of the coordinate basis vectors. -/
theorem truncatedColength_sourceFormOfValues_le {N r : ℕ} {W : Type} [NeZero N] [CommRing W]
    [IsLocalRing W] (T : FrobeniusCycle N W embValRing) {θ : ℝ}
    (hp : ¬IsUnit (T.p : embValRing)) (h_large : T.IsLargeDegree D.k D.a r θ)
    {H : Type} [Fintype H] [DecidableEq H] [Fintype (ParahoricCosets W D.k r)]
    (J : WeylIndex (D.X 0) D.columnCount ≃ Exponents N D.k D.a × H)
    (𝓔 : EdgeCoordinates W embValRing D.k r (StdClasses (D.levelX 0)) H)
    {ρ : StdClasses (D.levelX 0) → Gf D.E (D.X 0)}
    (hρ : ∀ x, DoubleCoset.mk stdRatPoints (D.levelX 0) (ρ x) = x)
    (hρ_int : ∀ x, ρ x ∈ integralAbove (D.X 0) p)
    (Y : Module.End embValRing D.SourceForm)
    (hY : Y ∘ₗ sourceFormOfValues hρ = sourceFormOfValues hρ ∘ₗ T.edgeHeckeOperator D.a J 𝓔)
    (m : ℕ) (v : Valuation embValRing ℝ≥0) (h_integral : ∀ a : embValRing, v a ≤ 1)
    (hv : v (T.p : embValRing) = (T.p : ℝ≥0)⁻¹) :
    let A : Matrix (StdClasses (D.levelX 0) × WeylIndex (D.X 0) D.columnCount)
        (StdClasses (D.levelX 0) × WeylIndex (D.X 0) D.columnCount) embValRing :=
      Matrix.of fun i j ↦ T.edgeHeckeOperator D.a J 𝓔 (Pi.single j.1 (Pi.single j.2 1)) i.1 i.2
    (sourceFormOfValues hρ).range = D.IntegralSourceForm ∧
    (∀ i j, (A i j : ℂ) =
      (Y (sourceFormOfValues hρ (Pi.single j.1 (Pi.single j.2 1)))).val.val (ρ i.1) i.2) ∧
      Matrix.truncatedColength T.p v A ((T.p : embValRing) ^ m) ≤
        (divisorConstant N T.P D.k D.a r + 2 * (N * T.multinomialExponent D.k : ℝ) + θ * m) *
          Module.finrank ℂ D.SourceForm := by
  classical
  let A : Matrix (StdClasses (D.levelX 0) × WeylIndex (D.X 0) D.columnCount)
      (StdClasses (D.levelX 0) × WeylIndex (D.X 0) D.columnCount) embValRing :=
    Matrix.of fun i j ↦ T.edgeHeckeOperator D.a J 𝓔 (Pi.single j.1 (Pi.single j.2 1)) i.1 i.2
  change (sourceFormOfValues hρ).range = D.IntegralSourceForm ∧
    (∀ i j, (A i j : ℂ) =
      (Y (sourceFormOfValues hρ (Pi.single j.1 (Pi.single j.2 1)))).val.val (ρ i.1) i.2) ∧ _
  refine ⟨range_sourceFormOfValues hρ hρ_int, ?_, ?_⟩
  · intro i j
    let u : StdClasses (D.levelX 0) → WeylIndex (D.X 0) D.columnCount → embValRing :=
      Pi.single j.1 (Pi.single j.2 1)
    have h_op : Y (sourceFormOfValues hρ u) =
        sourceFormOfValues hρ (T.edgeHeckeOperator D.a J 𝓔 u) := LinearMap.congr_fun hY u
    change (A i j : ℂ) = (Y (sourceFormOfValues hρ u)).val.val (ρ i.1) i.2
    rw [h_op]
    exact (congrFun (sourceFormOfValues_apply_rep hρ (T.edgeHeckeOperator D.a J 𝓔 u) i.1) i.2).symm
  · have h_dim : (Module.finrank ℂ D.SourceForm : ℝ) =
        Nat.card (StdClasses (D.levelX 0)) * Nat.card (WeylIndex (D.X 0) D.columnCount) := by
      simp [Space.finrank_levelSpace_formTranslation (stdSpace D.E (D.X 0))
        (D.columnCount, D.lastEntry 0) 1 D.classAut_levelX_zero_eq_bot]
    rw [h_dim]
    exact T.truncatedColength_edgeHeckeOperator_reindex_le hp h_large J 𝓔 m v h_integral hv

end New.Columns

end
