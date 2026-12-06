module

public import KeyTheorems.ChainVolume.ComparisonGeometry.LineCoordinateData
public import AutomorphicTheory.Weil.DualPair.KernelLaws
public import KeyTheorems.ChainVolume.ComparisonGeometry.ComparisonData

/-!
# Conjugation of the first-factor series

Conjugate the first-factor kernel and distribute the common normalization over the two class sums.

## Relation to the literature

Source: undetermined.
-/

open Analysis AutomorphicForm ClassField DiscreteSeries MatrixAlgebra NumberFields SchurModule ThetaFunction ThetaLift UnitaryGroups Weil ThetaLift

@[expose] public section

open ChainVolume

open Exchange

open Exchange

open ThetaLift.Rows Rows ThetaLift.Rows

noncomputable section

open _root_.Exchange (CarrierIndex FirstFactorIndex AddedIndex)

open NumberField Matrix Sum MvPolynomial ComplexConjugate Fintype in
/-- Conjugate the kernel on the negative source and expand the carrier coefficient.
After multiplying by the three scales, the result is a double class sum of products
of the three definite kernels at the chosen polynomials. -/
lemma Exchange.leftSideSeries_star_smul_eq
    {E n ι : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
    (m j : ℕ) :
    let c := thetaNegSourcePhase (stdSpace E (Fin j)) (stdSpace E (FirstFactorIndex n m j))
    ‖c‖ = 1 ∧
    ∀ (g : ℕ) (c₀ c₁ c₂ : ℂ) (H : ℤ)
      (modulus chosen : Modulus E) (reduce : modulus.ResidueRing →+* chosen.ResidueRing)
      (ν χ : AutChar E) (u : Matrix (CarrierIndex m) (FirstFactorIndex n m j) chosen.ResidueRing)
      (rowRep : Gf E (FlatIndex m))
      (ζ : ι → MvPolynomial (InfinitePlace E × FirstFactorIndex n m j × AddedIndex m j) ℂ)
      (h : Gf E (FirstFactorIndex n m j)),
      let Ψ : Matrix (FirstFactorIndex n m j) (Fin j) modulus.ResidueRing → ℂ := fun x ↦
        (conj ∘ Pi.single (inclMatrix modulus.ResidueRing (inl ∘ inr ∘ inl)) 1)
          (modulus.normNegOne • x)
      let b' : AutChar E := ν⁻¹ * WeilData.upsilonU1 ^ Nat.card (FirstFactorIndex n m j)
      let k₀ (v : Gf E (Fin m)) (w : Gf E (CarrierIndex m)) : ℂ :=
        c₀ * modKernelStdSpace (stdSpace E (Fin m)) χ 1 (ThetaLift.Rows.unitModulus E) 1 1 (1, v) w
      let k₁ : ℂ := c₁ * modKernelStdSpace (stdSpace E (Fin j)) 1 b' modulus Ψ 1 (1, 1) h
      star ((g * g * c₂ * H * c₀ * conj c₁ * c : ℂ) •
          Exchange.leftSideSeries m j modulus chosen reduce ν χ u rowRep ζ h) =
        (g ^ 2 : ℂ) •
          stdClassSum (stdLevel E (CarrierIndex m)) fun w : Gf E (CarrierIndex m) ↦
            stdClassSum (stdLevel E (Fin m)) fun v : Gf E (Fin m) ↦
              star ((k₀ v w * conj k₁) • c₂ •
                modKernelBilin (stdSpace E (AddedIndex m j)) (stdSpace E (FirstFactorIndex n m j))
                  ν ν modulus (1, U.blockSumOne (1, U.blockSumOne (rowRep, w))) (1, h)
                  (Exchange.addedDatum m j modulus chosen reduce u) ∘ (H • ζ)) := by
  intro c
  obtain ⟨hc, h_neg⟩ :=
    conj_modKernel_eq_mul_modKernel_neg (stdSpace E (Fin j)) (stdSpace E (FirstFactorIndex n m j))
  refine ⟨hc, fun g c₀ c₁ c₂ H modulus chosen reduce ν χ u rowRep ζ h ↦ ?_⟩
  intro Ψ b' k₀ k₁
  ext l
  have h_char : b'⁻¹ * WeilData.upsilonU1 ^ card (FirstFactorIndex n m j) = ν := by
    rw [← Nat.card_eq_fintype_card, mul_inv, inv_inv, inv_mul_cancel_right]
  have h_first : conj k₁ = conj c₁ * c *
      modKernelStdSpace (stdSpace E (Fin j)).neg (WeilData.upsilonU1 ^ j) ν modulus
        (Pi.single (inclMatrix modulus.ResidueRing (inl ∘ inr ∘ inl)) 1) 1 1 h := by
    rw [map_mul, h_neg, h_char, mul_assoc]
    simp [c, Ψ, Prod.mk_one_one]
  let θ (w : Gf E (CarrierIndex m)) : ℂ :=
    modKernelStdSpace (stdSpace E (AddedIndex m j)) ν ν modulus
      (Exchange.addedDatum m j modulus chosen reduce u) (ζ l)
      (1, U.blockSumOne (1, U.blockSumOne (rowRep, w))) h
  let series := Exchange.leftSideSeries m j modulus chosen reduce ν χ u rowRep ζ h l
  have h_series : c₂ * H * c₀ * conj c₁ * c * series =
      stdClassSum (stdLevel E (CarrierIndex m)) fun w : Gf E (CarrierIndex m) ↦
        stdClassSum (stdLevel E (Fin m)) fun v : Gf E (Fin m) ↦
          k₀ v w * conj k₁ * (c₂ * (H * θ w)) := by
    simp only [series, Exchange.leftSideSeries, ThetaLift.Rows.carrierCoeff, classSum_mul, mul_classSum,
      h_first, k₀, θ]
    ac_rfl
  have h_coord {L : Type} [Fintype L] [DecidableEq L] (F : Gf E L → ι → ℂ) :
      stdClassSum (stdLevel E L) F l = stdClassSum (stdLevel E L) fun x ↦ F x l :=
    map_classSum (Pi.evalAddMonoidHom (fun _ ↦ ℂ) l) F
  have h_scalar : g * g * c₂ * H * c₀ * conj c₁ * c * series =
      g ^ 2 * (c₂ * H * c₀ * conj c₁ * c * series) := by ring
  rw [Pi.star_apply, Pi.smul_apply, smul_eq_mul, h_scalar, h_series]
  simp [h_coord, map_classSum, θ, ← Int.cast_smul_eq_zsmul ℂ H]

end
