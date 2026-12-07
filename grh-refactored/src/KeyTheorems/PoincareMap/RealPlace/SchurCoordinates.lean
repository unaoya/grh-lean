module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.SmoothAlgebraicForms
public import AutomorphicTheory.AutomorphicForm.GLn.SchurModule.SchurNorm
public import Representations.DiscreteSeries.UnitaryLieActions.SchurOrthogonality
public import KeyTheorems.PoincareMap.RealPlace.Average
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.DeterminantTwistedSchur
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.SchurMatrix

/-!
# Unitary coordinates for the Schur representation

Conjugation by the positive square root of the Weyl Gram matrix gives a
unitary realization of the Schur representation. In this realization, the
coefficient at the highest vector equals the discrete-series coefficient on
the compact unitary group.

## Relation to the literature

Source: undetermined. General facts on a unitary realization of a representation of a compact
unitary group; no reference is recorded here.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

open PoincareMap

namespace PoincareMap

open MeasureTheory Matrix Finset Fintype Filling RealPlace DiscreteSeries Norms.L2Operator CStarRing
  MatrixOrder ConjAct

open scoped ComplexOrder in
/-- The positive square root of the Weyl Gram matrix as a unit.
The former name `AdmissibleData.schurGramSqrt` denoted this construction for the Schur representation. -/
noncomputable def schurGramSqrt {𝔰 : Shape} (w : Unit → ℕ → ℕ) :
    (Matrix (WeylIndex 𝔰.κ w) (WeylIndex 𝔰.κ w) ℂ)ˣ :=
  let G : Matrix (WeylIndex 𝔰.κ w) (WeylIndex 𝔰.κ w) ℂ := weylGramOver
  let B := CFC.sqrt G
  let Ginv := G.det⁻¹ • G.adjugate
  (Units.mkOfMulEqOne (Ginv * B) B (by
    have hG : G.PosDef := weylGramOver_posDef
    have h_det : G.det ≠ 0 := ((isUnit_iff_isUnit_det G).1 hG.isUnit).ne_zero
    rw [Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self G hG.isStrictlyPositive.nonneg]
    change (G.det⁻¹ • G.adjugate) * G = 1
    rw [smul_mul_assoc, Matrix.adjugate_mul, ← mul_smul, inv_mul_cancel₀ h_det, one_smul]))⁻¹

open scoped ComplexOrder in
/-- The square root gives the Gram factorization used to make the Schur representation unitary.
The former name `AdmissibleData.schurGramSqrt_spec` denoted this construction for the Schur representation. -/
lemma schurGramSqrt_spec {𝔰 : Shape} (w : Unit → ℕ → ℕ) :
    weylGramOver = star (schurGramSqrt (𝔰 := 𝔰) w).val * (schurGramSqrt (𝔰 := 𝔰) w).val := by
  let G : Matrix (WeylIndex 𝔰.κ w) (WeylIndex 𝔰.κ w) ℂ := weylGramOver
  have hG : G.PosDef := weylGramOver_posDef
  change G = star (CFC.sqrt G) * CFC.sqrt G
  rw [(CFC.sqrt_nonneg G).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self G hG.isStrictlyPositive.nonneg]

/-- Conjugation by the positive square root of the Weyl Gram matrix.
The former name `AdmissibleData.schurGramConj` denoted this construction for the Schur representation. -/
noncomputable def schurGramConj {𝔰 : Shape} (w : Unit → ℕ → ℕ) :
    Matrix (WeylIndex 𝔰.κ w) (WeylIndex 𝔰.κ w) ℂ ≃ₐ[ℂ]
      Matrix (WeylIndex 𝔰.κ w) (WeylIndex 𝔰.κ w) ℂ :=
  MulSemiringAction.toAlgEquiv ℂ (Matrix (WeylIndex 𝔰.κ w) (WeylIndex 𝔰.κ w) ℂ)
    (toConjAct (schurGramSqrt (𝔰 := 𝔰) w))

/-- The Schur representation in coordinates orthonormal for the Weyl Gram form.
The former name `AdmissibleData.unitarySchurRep` denoted this construction for the Schur representation. -/
noncomputable def unitarySchurRep {𝔰 : Shape} (w : Unit → ℕ → ℕ) :
    U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup (WeylIndex 𝔰.κ w) ℂ :=
  let B := schurGramSqrt (𝔰 := 𝔰) w
  let φ := schurGramConj (𝔰 := 𝔰) w
  have h_gram : weylGramOver = star B.val * B.val := schurGramSqrt_spec (𝔰 := 𝔰) w
  have hφ (A : Matrix (WeylIndex 𝔰.κ w) (WeylIndex 𝔰.κ w) ℂ) : φ A = B.val * A * B.val⁻¹ := by
    simp [φ, schurGramConj, units_smul_def, B]
  have h_unitary (g : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) :
      φ (schur w fun _ : Unit ↦ g.val.val) ∈ unitaryGroup (WeylIndex 𝔰.κ w) ℂ := by
    -- The Schur matrix of a unitary `g` keeps the Gram form.
    have h_form : (schur w fun _ : Unit ↦ g.val.val)ᴴ *
        (weylGramOver * schur w fun _ : Unit ↦ g.val.val) = weylGramOver (R := ℂ) := by
      simpa [← U.inv_val_eq_conjTranspose] using GL.schur_conjTranspose_weylGram_schur .refl
        (κ := w) (fun _ : Unit ↦ g.val.val) (fun _ : Unit ↦ g.val.val)
    rw [mem_unitaryGroup_iff', hφ]
    simpa [h_gram, star_eq_conjTranspose, conjTranspose_nonsing_inv, mul_assoc] using
      congrArg (fun A ↦ B.valᴴ⁻¹ * A * B.val⁻¹) h_form
  .mk' (fun g ↦ ⟨φ (schur w fun _ : Unit ↦ g.val.val), h_unitary g⟩) (by simp [schur_mul_left])

/-- The highest vector expressed in coordinates orthonormal for the Weyl Gram form.
The former name `AdmissibleData.unitarySchurVector` denoted this construction for the Schur representation. -/
noncomputable def unitarySchurVector {𝔰 : Shape} (w : Unit → ℕ → ℕ)
    (u : Unit → HCParam (n := 𝔰.κ) 1) : EuclideanSpace ℂ (WeylIndex 𝔰.κ w) :=
  .toLp 2 ((schurGramSqrt (𝔰 := 𝔰) w).val *ᵥ highestVector w u)

/-- The unitary Schur representation is continuous and irreducible. Its highest vector has
diagonal coefficient `dsCoeff`.
The former name `AdmissibleData.unitarySchurRep_spec` denoted this construction for the Schur representation. -/
lemma unitarySchurRep_spec {𝔰 : Shape} {w : Unit → ℕ → ℕ} {u : Unit → HCParam (n := 𝔰.κ) 1}
    (hu : IsHCParam w 0 u) :
    let rep := unitarySchurRep (𝔰 := 𝔰) w
    let C := star (schurGramSqrt (𝔰 := 𝔰) w)
    let v := unitarySchurVector (𝔰 := 𝔰) w u
    (∀ h : U 1, C.val * (rep h).val = (schur w fun _ : Unit ↦ h.val.valᵀ)ᵀ * C.val) ∧
      (∀ M : Matrix (WeylIndex 𝔰.κ w) (WeylIndex 𝔰.κ w) ℂ,
        (∀ h : U 1, Commute M (rep h).val) → M ∈ Set.range (scalar (WeylIndex 𝔰.κ w))) ∧
      Continuous rep ∧
      ∀ k : U 1, inner ℂ v ((besselValueRep rep k).val v) = (u ()).dsCoeff k := by
  let B := schurGramSqrt (𝔰 := 𝔰) w
  let φ := schurGramConj (𝔰 := 𝔰) w
  let rep := unitarySchurRep (𝔰 := 𝔰) w
  have h_gram : weylGramOver = star B.val * B.val := schurGramSqrt_spec (𝔰 := 𝔰) w
  have hφ (A : Matrix (WeylIndex 𝔰.κ w) (WeylIndex 𝔰.κ w) ℂ) :
      schurGramConj (𝔰 := 𝔰) w A = B.val * A * B.val⁻¹ := by
    simp [schurGramConj, units_smul_def, B]
  refine ⟨fun g ↦ ?_, fun M hM ↦ ?_, ?_, fun k ↦ ?_⟩
  · -- `star B = weylGramOver * B⁻¹`, so this is adjointness for the Gram form.
    have h_adjoint : (weylGramOver * schur w fun _ : Unit ↦ g.val.val) =
        (schur w fun _ : Unit ↦ g.val.valᵀ)ᵀ * weylGramOver := weylGramOver_mul_schur (R := ℂ) _
    rw [h_gram] at h_adjoint
    change star B.val * schurGramConj (𝔰 := 𝔰) w (schur w fun _ : Unit ↦ g.val.val) =
      (schur w fun _ : Unit ↦ g.val.valᵀ)ᵀ * star B.val
    simp [hφ, ← mul_assoc, h_adjoint]
  · -- Schur's lemma for `φ.symm M`.
    obtain ⟨c, hc⟩ : φ.symm M ∈ Set.range (scalar (WeylIndex 𝔰.κ w)) :=
      mem_range_scalar_of_commute_schur fun g hg ↦ by
        simpa [rep, unitarySchurRep, φ] using! (hM (U.of isUnit_one (g ()) (by simp [hg]))).map φ.symm
    exact ⟨c, (φ.commutes c).symm.trans (φ.eq_symm_apply.mp hc)⟩
  · have h_cont : Continuous fun g : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) ↦
        schurGramConj (𝔰 := 𝔰) w (schur w fun _ : Unit ↦ g.val.val) := by
      simp only [hφ]
      fun_prop
    exact h_cont.subtype_mk (fun g ↦ (rep g).property)
  · -- The coefficient at `B x`, with `x` the highest vector, is that of `x` for the Gram form: a
    -- product of principal minors of `k` in the decreasing order `p` of `u ()`, as is `dsCoeff` on
    -- this group.
    let p := decreasingPositionEquiv (hu ()).1
    have hp (a : 𝔰.κ) : decreasingPosition (u ()) a = p a := (decreasingPositionEquiv_spec (hu ()).1 a).1
    set x : WeylIndex 𝔰.κ w → ℂ := highestVector w u with hx
    calc _ = star (B.val *ᵥ x) ⬝ᵥ φ (schur w fun _ : Unit ↦ k.val.val) *ᵥ B.val *ᵥ x :=
          dotProduct_comm _ _
      _ = x ⬝ᵥ weylGramOver *ᵥ (schur w fun _ : Unit ↦ k.val.val) *ᵥ x := by
          simp [hx, φ, hφ, h_gram, star_mulVec, star_highestVector, dotProduct_mulVec, mul_assoc,
            star_eq_conjTranspose]
      _ = (u ()).dsCoeff k := by
          simpa [hx, weylRep, hp, highestVector, funext (hu.lowestKType_eq _),
            dsCoeff_of_mem_maxCompactU (hu.hasGap () 0) (k := ⟨k, _⟩) k.prop] using!
            weylRep_coeff_eq_prod_weightMinors (κ := w) (e := 0) (fun _ : Unit ↦ p) _

/-- The index of the largest entry of the compact Harish-Chandra parameter. -/
def lowestKTypeIndex (𝔰 : Shape) {u : 𝔰.κ → ℤ} (hu : u.Injective) : 𝔰.κ :=
  letI : Nonempty 𝔰.κ := ⟨𝔰.k₀⟩
  (decreasingPositionEquiv hu).symm ⟨0, card_pos⟩

/-- The compact Harish-Chandra parameter for the column counts of the Bessel representation. -/
noncomputable def besselValueParameter (𝔰 : Shape) (columns : ℕ → ℕ) :
    Unit → HCParam (n := 𝔰.κ) 1 :=
  fun w i ↦ hcParameter (fun _ : Unit ↦ columns) 0 (Fintype.card 𝔰.κ) w
    (Fintype.equivFin 𝔰.κ i)

/-- The parameter built from column counts has the prescribed Schur weight. -/
lemma besselValueParameter_spec (𝔰 : Shape) (columns : ℕ → ℕ) :
    IsHCParam (fun _ : Unit ↦ columns) 0 (besselValueParameter 𝔰 columns) :=
  isHCParam_hcParameter 𝔰.κ _ 0

/-- The highest vector in the unitary realization of the Schur representation has norm one. -/
lemma unitarySchurVector_norm {𝔰 : Shape} {w : Unit → ℕ → ℕ}
    {u : Unit → HCParam (n := 𝔰.κ) 1} (hu : IsHCParam w 0 u) :
    ‖unitarySchurVector (𝔰 := 𝔰) w u‖ = 1 := by
  have h_coef := (unitarySchurRep_spec (𝔰 := 𝔰) hu).2.2.2
  have h_sq := congrArg norm (h_coef 1)
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by simpa using h_sq)

end PoincareMap
