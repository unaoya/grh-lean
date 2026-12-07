module

public import KeyTheorems.Exchange.TopOfTower.ParabolicThetaTerms
public import KeyTheorems.Exchange.MatchedFunctions.StableSpacesStandardData
public import KeyTheorems.Exchange.TopOfTower.ParabolicThetaData
public import KeyTheorems.Exchange.TopOfTower.ParabolicPeriodWeights
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.IsotropicLeviRadical
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.IsotropicSplitting

/-!
# Unfolding parabolic theta periods

Unfolding the period identifies the integral of the standard term using the period identity.
It also gives integrability and vanishing of the other centre coefficients.
-/

open Analysis ClassField MatrixAlgebra NumberFields UnitaryGroups Weil CyclotomicTower DiscreteSeries

@[expose] public section

namespace Exchange
open Analysis.Exchange DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange UnitaryGroups.Exchange Weil.Exchange

open Matrix WeilData MeasureTheory SemilocalField Fintype Space Splitting RingHom

variable {E : Type} [Field E] [CMType E] [WeilData E] {n a b m : Type} [Fintype n]
  [DecidableEq n] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype m]
  [DecidableEq m] {s : n → ℤˣ} {t : a → ℤˣ} {t' : b → ℤˣ} {r : m → ℤˣ} (X : Space E m r)
  {W₁ : Space E n s} {W : Space E a t} (D : X.Splitting W₁ b) (D₁ : W₁.Splitting W Unit)
  [IsBaseAdapted D] (V : Space E a t) (V' : Space E b t') {μ : NumberField.InfinitePlace E → ℤ}
  (𝔠 : SplitTameChar E μ)

open scoped Classical in
/-- Let `D` split `X` as `W₁`, of even rank `n`, plus a hyperbolic space, let `lFrame` be the
L-block of the dual frame at the ramified places of `𝔠`, and let
`p = radicalElement c z * levi (q, g)` with `q = scaleIdele • V'.x * Y`, where the finite part of
`Y` times some `k ∈ GL_b(Ô E)` (`intGL`) is in the unitary group `U 1` of the form `1`. Let
`IsPeriodIdentity` hold: at every real point, the integral over `[U W₁]` (for `quotMeasure`) of the
theta functional of the moved slice of `v` is the weight `ρ` times the period `I₀`, divided by
`ν(ζ / ζ̄) |ζ| ^ (n / 2)` for the infinite part `ζ` of a determinant, times that of the slice of
`v'`; here `ν = 𝔠.character`. Let the row datum of `lFrame` be `ε` times the standard datum of the
frame. For a point `(gInf, u)` of `U (V' ⊕ W₁)` there is `k'` in `U V' × U W₁` such that the term at
`(1; 0)` of the large theta kernel at `p`, integrated over the translates of `k' (gInf, u)` by
`U V' × [U W₁]`, equals `ρ gInf * (κ₀ ε ν(d₀ / d̄₀) I₀)` times the integral over `U V'` of the term
at `1` of the small theta kernel; it is zero if no block diagonal translate `blockSumOne u₀ * u`
lies in `stdLevel`. The constants `d₀` and `κ₀` depend only on the spaces and `D`. -/
lemma exists_integral_thetaTerm_eq_of_periods {σ' : b ⊕ b ⊕ n ≃ m} {v : PairFock E r (t' ⊕ᵥ s)}
    {v' : PairFock E r t'} {ρ : GInf E (t' ⊕ᵥ s) → ℝ} {I₀ ε : ℂ} (hn : 2 ∣ card n)
    (h_period : IsPeriodIdentity X D V' 𝔠 v v' ρ I₀)
    (h_std : stdRowDatum σ' 𝔠.semilocalChar (adaptedFrame 𝔠.readsAt D).dualL =
      (adaptedFrame 𝔠.readsAt D).stdDatum fun x :
        Matrix (b ⊕ n) (b ⊕ n) (LocProd 𝔠.ramifiedPlaces) ↦
        ε * invOnUnits 𝔠.semilocalChar x.det)
    (c : Matrix n b (𝔸 E)) (z : Matrix b b (𝔸 E)) (g : G E s) {Y : GL b (𝔸 E)} {k : GL b (𝔸f E)}
    (hk : k ∈ intGL b (Ô E))
    (hY : Y.map (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E)) * k ∈ U 1)
    (gInf : GInf E (t' ⊕ᵥ s)) (u : Gf E (b ⊕ n)) :
    let p : G E r := D.radicalElement c z * D.levi (scaleIdele E • V'.x * Y, g)
    let lFrame : Matrix b m (LocProd 𝔠.ramifiedPlaces) := (adaptedFrame 𝔠.readsAt D).dualL
    ∃ k' : G E t' × G E s,
      ∫ y : G E t', ∫ y' : G E s,
          D.thetaTerm (V'.sum W₁) (rankTwist 𝔠.character⁻¹ m) (rankTwist 𝔠.character⁻¹ m)
            (localDatum X (V'.sum W₁) v (stdRowDatum σ' 𝔠.semilocalChar lFrame) 𝔠.readsAt) p
              (fromRows 1 0)
            (G.sum (y, y') * (G.sum k' * (gInf, u))) ∂W₁.quotMeasure =
        finiteLevelPeriodWeight ρ (gInf, u) *
          (periodVacuumFactor D V' * ε *
            𝔠.character.baseChange.val (scaledPartnerDeterminant V') * I₀ *
            ∫ y : G E t', D.thetaTerm V' (rankTwist 𝔠.character m) (upsilonU1 ^ card b)
              (localDatum X V' v' (fun w : Matrix b m (LocProd 𝔠.ramifiedPlaces) ↦
                stdColDatum 𝔠.semilocalChar lFrame wᵀ)
                𝔠.readsAt.star) p 1 y) := by
  intro p lFrame
  rw [finiteLevelPeriodWeight_apply]
  obtain ⟨N, hN⟩ := hn
  have h_lFrame : IsIntMatrix O lFrame :=
    (adaptedFrame 𝔠.readsAt D).blockRelations.isIntMatrix_dualL
  split_ifs with hu
  swap
  · -- If `u` is not in `(U V' × U W₁) * stdLevel`, no lattice condition holds and all terms vanish.
    use 1
    simp only [p, lFrame, map_one, one_mul, thetaTerm_stdRowDatum_eq X D V' 𝔠 v h_std c z g Y _ rfl,
      finiteVacuumSlice, ite_eq_right fun h_int ↦ hu (exists_blockSumOne_mul_mem_stdLevel hk hY h_int),
      zero_mul,
      mul_zero, integral_zero]
  -- Otherwise translate by `(δ₁, δ₂)` at infinity and `(u₁, u₂)` at the finite places; compare at
  -- each `y ∈ U V'`.
  obtain ⟨⟨δ₁, δ₂⟩, h_identity⟩ := h_period gInf
  obtain ⟨⟨u₁, u₂⟩, hu₀⟩ := hu
  let k' : G E t' × G E s := ((δ₁, u₁), (δ₂, u₂))
  use k'
  simp_rw [← integral_const_mul]
  congr with y
  -- `x` is the finite part of `B = y⁻¹ Y`
  let B : GL b (𝔸 E) := y⁻¹.toUnitary * Y
  let x : GL b (𝔸f E) := y.2⁻¹ * Y.map (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E))
  -- The standard datum is fixed by `stdLevel`, so the finite part of the translate drops out.
  let w : G E (t' ⊕ᵥ s) :=
    ((fun τ ↦ U.sum (signMatrix_sum t' s) (δ₁ τ, δ₂ τ)) * gInf, 1)
  have h_translate (y' : G E s) : G.sum (y, y') * (G.sum k' * (gInf, u)) =
      G.sum (y, y') * w * (1, U.blockSumOne (u₁, u₂) * u) := by
    simp [w, k', G.sum]
  have h_fin_small : (y⁻¹.adeleMatrix * Y.val).map Prod.snd = x.val :=
    map_snd_adeleMatrix_inv_mul y Y.val
  have h_fin_large (y' : G E s) : ((G.sum (y, y') * w)⁻¹.adeleMatrix *
      fromRows Y.val (0 : Matrix n b (𝔸 E))).map Prod.snd = fromRows x.val 0 := by
    rw [map_snd_adeleMatrix_inv_mul]
    simp [w, G.sum, U.sum, x, blockGL, fromRows_map, fromBlocks_mul_fromRows]
  have h_int_iff : IsIntMatrix (Ô E) (fromRows x.val (0 : Matrix n b (𝔸f E))) ↔
      IsIntMatrix (Ô E) x.val := by simp [IsIntMatrix]
  simp_rw [h_translate, thetaTerm_stdRowDatum_mul_of_mem_stdLevel X D _ 𝔠 σ' h_lFrame hu₀, p,
    lFrame,
    fun y' : G E s ↦ thetaTerm_stdRowDatum_eq X D V' 𝔠 v h_std c z g Y _ (h_fin_large y'),
    thetaTerm_stdColDatum_eq X D V' 𝔠 v' c z g Y y h_fin_small, finiteVacuumSlice,
    parabolicLeviFactor, h_int_iff, integral_const_mul]
  -- Both terms vanish unless `x` is integral, and then `det x` is a unit.
  split_ifs with hx
  on_goal 2 => ring
  have det_unit : x.det ∈ idelesUnitOff ∅ :=
    det_mem_idelesUnitOff_of_mul_mem hk hx (by simp [x, mul_assoc, mul_mem, hY])
  -- The finite slices are multiples of the vector in `h_identity` and of the vacuum.
  rw [namedVector_det_fromCols_eq_boxProd V' 𝔠 ε hx, namedVector_det_star_eq_vacElem V' 𝔠 x,
    rankTwist_eq_mul_of_splitting D]
  -- Bring the integrand over `[U W₁]` into the form of `h_identity`: the real point `w` acts
  -- through the real slice.
  have h_slice (y' : G E s) : (G.sum (y, y') * w)⁻¹.adeleMatrix * fromRows (m₂ := n) Y.val 0 =
      w⁻¹.adeleMatrix * fromRows (m₂ := n) B.val 0 := adeleMatrix_inv_sum_mul_mul_fromRows ..
  simp_rw [h_slice, w, thetaOnRealData_mul_real, thetaOnRealData_smul, fromRows_mul,
    Matrix.zero_mul, integral_const_mul]
  rw [h_identity B]
  -- Compare the scalars: `det B = det Y / det y` splits into an infinite and a finite factor;
  -- `det y` is unitary and `det x` is a unit of `Ô E`, so both have absolute value `1`.
  have det_inf : realIdele (infiniteDet B) = B.det * (finIdeleIncl x.det)⁻¹ := eq_mul_inv_of_mul_eq
    (det_eq_realIdele_mul_finIdeleIncl (Matrix.map_mul (f := RingHom.snd _ _))).symm
  have det_y : y.toUnitary.val.det = Unitary.toUnits y.det := Units.ext rfl
  have abs_inf : ideleAbs (realIdele (infiniteDet B)) = ideleAbs Y.det := by
    rw [det_inf]
    simp [B, det_y, ideleAbs_eq_one_of_mem_unitary, ideleAbs_finIdeleIncl_eq_one det_unit]
  -- on a unit `ζ` of `Ô E`, `χ⁻¹ (ζ̄) = χ⁻¹ (ζ) * ν (ζ / ζ̄)`
  have cut_star : invOnUnits 𝔠.semilocalChar (evalPlaces 𝔠.ramifiedPlaces x.det) *
    𝔠.character.baseChange.finPart x.det =
      invOnUnits 𝔠.semilocalChar (evalPlaces 𝔠.ramifiedPlaces (star x.det)) :=
    eq_of_div_eq_one (𝔠.invOnUnits_mul_finPart_div_star_eq_one det_unit)
  -- the two functionals of `(W₁, V')` differ by the factor `ν (det y) ^ 2`
  have h_twist (β : AutChar E) (f : 𝒮 (W₁.hom V')) (c' : Matrix b n (𝔸 E)) (φ : PairFock E s t') :
      thetaOnRealData W₁ V' (rankTwist 𝔠.character n) β f c' (g, y) φ =
        (𝔠.character.val y.det : ℂ) ^ 2 * thetaOnRealData W₁ V' (rankTwist 𝔠.character⁻¹ n) β f c'
          (g, y) φ := by
    simp [thetaOnRealData, rankTwist, pairWeil, sq, mul_assoc]
  rw [abs_inf, det_inf, ← cut_star, h_twist]
  simp [HeckeChar.finPart, rankTwist, AutChar.spaceChar, AutChar.baseChange_toUnits, det_y,
    periodVacuumFactor_eq, scaledPartnerDeterminant_eq, hN, B, G.adeleMatrix, Matrix.mul_assoc]
  field (disch := simp)

/-- Let `D` split `X` as `W₁` plus a hyperbolic space, let `𝔠` be a tame character, let `v` be a
Schwartz vector in the real (Fock) data `PairFock` of `(X, V' ⊕ W₁)`, and take the row datum
`stdRowDatum` of the L-block of the dual frame of `D` at the ramified places of `𝔠`. At the point
`radicalElement c z * levi (q, g)` of the parabolic subgroup, (a) the terms of the large theta
kernel, that of `(X, V' ⊕ W₁)`, are integrable, and (b) the Fourier coefficient of `ramifiedThetaIntegral` at
`j • T`, with `j` the purely imaginary element of the Weil data, vanishes under two conditions: `T`
is not of the form `yᴴ diag(t') y` at some infinite place (`¬RepresentedBy`), while the Gram matrix
of every `x` at which the real slice of `v` is non-zero has this form at all infinite places. -/
lemma ramifiedThetaIntegral_integrableTerms_and_centreCoeff_eq_zero (σ' : b ⊕ b ⊕ n ≃ m)
    {v : PairFock E r (t' ⊕ᵥ s)} (hv : IsSchwartzVector v) (c : Matrix n b (𝔸 E))
    (z : Matrix b b (𝔸 E)) (q : GL b (𝔸 E)) (g : G E s) :
    let Φ : Matrix (b ⊕ n) m (LocProd 𝔠.ramifiedPlaces) → ℂ :=
      stdRowDatum σ' 𝔠.semilocalChar (adaptedFrame 𝔠.readsAt D).dualL
    let p : G E r := D.radicalElement c z * D.levi (q, g)
    D.HasIntegrableTerms (V'.sum W₁) (rankTwist 𝔠.character⁻¹ m) (rankTwist 𝔠.character⁻¹ m)
        (localDatum X (V'.sum W₁) v Φ 𝔠.readsAt) p ∧
      ∀ T : Matrix b b E, ¬RepresentedBy t' (T.map toAdele) →
        SlicesVanishOutside D (V'.sum W₁) t' v →
        D.centreCoeff ((j : E) • T) (ramifiedThetaIntegral X (V'.sum W₁) 𝔠 v Φ) p = 0 := by
  let ε := (adaptedFrame 𝔠.readsAt D).basisDetCharacterValue 𝔠.semilocalChar σ'
  obtain ⟨-, h_std⟩ := (adaptedFrame 𝔠.readsAt D).basisDetCharacterValue_spec
    (χ := 𝔠.semilocalChar) σ'
  obtain ⟨⟨h_int, -⟩, h_zero⟩ := thetaTerm_eq_and_centreCoeff_eq_zero W₁ D (V'.sum W₁) 𝔠.readsAt
    (rankTwist 𝔠.character⁻¹ m) 𝔠.semilocalChar ε 1 (stdRowDatum_mem σ' 𝔠.semilocalChar)
      (by simpa using h_std) hv
    (rankTwist_eq_mul_of_splitting (ν := 𝔠.character⁻¹) D) c z q g
  exact ⟨h_int, h_zero t'⟩

/-- Let `D` split `X` as `W₁` plus a hyperbolic space, `V'` have rank `b` and signs `t'`, and `𝔠` be
a tame character. Let `v'` be a Schwartz vector in the real (Fock) data `PairFock` of `(X, V')` and
take the column datum `stdColDatum` for the L-block `l` of the dual frame of `D`, used at the
conjugates of the ramified places. At the point `radicalElement c z * levi (q, g)`, (a) the terms of
the small theta kernel, that of `(X, V')`, are integrable, and (b) the Fourier coefficient of
`conjugateRamifiedThetaIntegral` at `j • T`, with `j` the purely imaginary element of the Weil data, vanishes if the
signs `t'` do not represent `T` at the infinite places. -/
lemma conjugateRamifiedThetaIntegral_integrableTerms_and_centreCoeff_eq_zero {v' : PairFock E r t'}
    (hv' : IsSchwartzVector v') (c : Matrix n b (𝔸 E)) (z : Matrix b b (𝔸 E)) (q : GL b (𝔸 E))
    (g : G E s) :
    let Ψ : Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ :=
      stdColDatum 𝔠.semilocalChar (adaptedFrame 𝔠.readsAt D).dualL
    let p : G E r := D.radicalElement c z * D.levi (q, g)
    D.HasIntegrableTerms V' (rankTwist 𝔠.character m) (upsilonU1 ^ card b)
        (localDatum X V' v' (fun y : Matrix b m (LocProd 𝔠.ramifiedPlaces) ↦ Ψ yᵀ) 𝔠.readsAt.star) p
          ∧
      ∀ T : Matrix b b E, ¬RepresentedBy t' (T.map toAdele) →
        D.centreCoeff ((j : E) • T) (conjugateRamifiedThetaIntegral X V' 𝔠 v' Ψ) p = 0 := by
  obtain ⟨⟨h_int, -⟩, h_zero⟩ := thetaTerm_eq_and_centreCoeff_eq_zero W₁ D V' 𝔠.readsAt.star
    (upsilonU1 ^ card b) 𝔠.semilocalChar 1 (fromRows 1 0)
      (stdColDatum_mem_schwartzBruhat 𝔠.semilocalChar
      (adaptedFrame 𝔠.readsAt D).blockRelations.isIntMatrix_dualL).transpose_mem_schwartzBruhat
    (stdColDatum_transpose_eq_stdDatum X D 𝔠) hv' (rankTwist_eq_mul_of_splitting D) c z q g
  -- the Gram matrix of any `x` in `V'` is represented by `t'`
  exact ⟨h_int, fun T hT ↦ h_zero t' T hT fun x _ w ↦ ⟨atRealPlace x w, gram_atRealPlace x w⟩⟩

end Exchange
