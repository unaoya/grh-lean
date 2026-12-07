module

public import KeyTheorems.PoincareMap.DiscreteSeries.ArchimedeanCells.SphereFibres
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorMeasures
public import KeyTheorems.PoincareMap.LocalDensities.Places.Lengths
public import Representations.DiscreteSeries.Haar.CayleyChart
public import KeyTheorems.PoincareMap.LocalDensities.RealPlace.RealPlaceHaarComparison

/-!
# Kernel eigenframes and integrals of spherical densities

An orthonormal frame in the kernel gives coordinates for the projection. Bounds on
spherical densities estimate the integrals over the corresponding polydiscs.

## Relation to the literature

Source: new. These estimates are used for the Poincaré map at the complex place.
-/

open Analysis DiscreteSeries MatrixAlgebra

@[expose] public section

noncomputable section

section RealPlaceGauge

namespace PoincareMap
namespace Floors
open MatrixAlgebra.Floors

open MeasureTheory Measure Matrix Real Metric Fintype ENNReal RealPlace Sum Norms.L2Operator
  FloorGroups WithLp

variable {𝔰 : Shape} {ρ : ℝ} {s : ℕ} {b : ℝ} {L : ℝ} (hF : RealPlaceSizes 𝔰 ρ s b)

attribute [local simp] ofReal_pow_to_ofReal ofReal_mul_to_ofReal
attribute [local simp] ENNReal.coe_nnreal_eq
attribute [local simp ←] dotProduct_mulVec
attribute [local simp] inclMatrix star_mulVec Size.vecsOfSize MeasureTheory.volume_pi_closedBall
  pi_norm_le_iff_of_nonneg

open Fock Set ComplexOrder ProbabilityTheory Complex EuclideanSpace Size

/-- The polydisc of radius `r` in `ι → ℂ` has volume `(π r²) ^ card ι`. -/
lemma volume_closedBall_pi_complex {ι : Type} [Fintype ι] {r : ℝ} (hr : 0 ≤ r) :
    volume (closedBall (0 : ι → ℂ) r) = ENNReal.ofReal ((π * r ^ 2) ^ card ι) := by
  rw [MeasureTheory.volume_pi_closedBall _ hr, ofReal_pow (by positivity), ofReal_mul pi_pos.le,
    ofReal_pow hr, ← NNReal.coe_real_pi, ofReal_coe_nnreal, mul_comm]
  simp only [Complex.volume_closedBall, Finset.prod_const, Finset.card_univ]

open scoped Classical in
/-- The first `d` zero-eigenvalue indices of `Cᴴ * C` in the finite enumeration. -/
noncomputable def kernelEigenIndices {m ι : Type} [Fintype m] [Fintype ι] [DecidableEq ι]
    (C : Matrix m ι ℂ) (d : ℕ) : Finset ι :=
  let H := C.isHermitian_conjTranspose_mul_self
  (((List.ofFn (Fintype.equivFin ι).symm).filter fun i ↦ H.eigenvalues i = 0).take d).toFinset

/-- The indicated columns of the unitary eigenbasis of `Cᴴ * C`. -/
noncomputable def kernelEigenFrame {m ι : Type} [Fintype m] [Fintype ι] [DecidableEq ι]
    (C : Matrix m ι ℂ) (d : ℕ) : Matrix ι (kernelEigenIndices C d) ℂ :=
  C.isHermitian_conjTranspose_mul_self.eigenvectorUnitary.val.submatrix id (↑)

open scoped Classical in
lemma kernelEigenFrame_spec {m ι : Type} [Fintype m] [Fintype ι] [DecidableEq ι]
    (C : Matrix m ι ℂ) {d : ℕ} (hd : C.rank + d ≤ card ι) :
    (kernelEigenIndices C d).card = d ∧ C * kernelEigenFrame C d = 0 ∧
      (kernelEigenFrame C d)ᴴ * kernelEigenFrame C d = 1 := by
  let H := C.isHermitian_conjTranspose_mul_self
  let Q := H.eigenvectorUnitary
  let e := Fintype.equivFin ι
  let zs := (List.ofFn e.symm).filter fun i ↦ H.eigenvalues i = 0
  have hs : zs.Nodup := (List.nodup_ofFn.2 e.symm.injective).filter _
  have hz : zs.toFinset = ({i | H.eigenvalues i = 0} : Finset ι) := by
    ext i
    simp [zs, List.mem_ofFn, e.symm.surjective i]
  have h_rank : C.rank = card {i : ι // H.eigenvalues i ≠ 0} := by
    rw [← H.rank_eq_card_non_zero_eigs, rank_conjTranspose_mul_self]
  have h_le : d ≤ zs.length := by
    rw [← List.toFinset_card_of_nodup hs, hz]
    grind [card_subtype_compl, card_subtype]
  have h_card : (kernelEigenIndices C d).card = d := by
    change (zs.take d).toFinset.card = d
    rw [List.toFinset_card_of_nodup (List.Nodup.sublist (List.take_sublist _ _) hs),
      List.length_take_of_le h_le]
  refine ⟨h_card, ?_, ?_⟩
  · change C * Q.val.submatrix id ((↑) : kernelEigenIndices C d → ι) = 0
    rw [← conjTranspose_mul_self_mul_eq_zero]
    ext a i
    have hi : (i : ι) ∈ zs.take d := List.mem_toFinset.1 i.prop
    have h_eig : H.eigenvalues i = 0 := by
      simpa using (List.mem_filter.1 (List.mem_of_mem_take hi)).2
    have h_ker : (Cᴴ * C) *ᵥ ⇑(H.eigenvectorBasis i) = 0 := by
      rw [H.mulVec_eigenvectorBasis, h_eig, zero_smul]
    exact congrFun h_ker a
  · let D := kernelEigenIndices C d
    change (Q.val.submatrix id ((↑) : D → ι))ᴴ * Q.val.submatrix id ((↑) : D → ι) = 1
    have hQ : Q.valᴴ * Q.val = 1 := Unitary.star_mul_self_of_mem Q.2
    rw [conjTranspose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id, hQ]
    exact submatrix_one _ Subtype.val_injective

/-- Let `Q` be a unitary matrix and `D` a nonempty set of indices. Send `u` to the squared length of
the coordinates in `D` of `Qᴴ u` and to the other coordinates. This carries Lebesgue measure to the
product of Lebesgue measure and the measure on `r > 0` with density
`sphereDensity #D r / 2 = π ^ #D r ^ (#D - 1) / (#D - 1)!`. -/
lemma measurePreserving_normSq_prod_compl {ι : Type} [Fintype ι] [DecidableEq ι]
    (Q : unitaryGroup ι ℂ) (D : Finset ι) [Nonempty D] :
    MeasurePreserving
      (fun u : ι → ℂ ↦ (‖star (fun i : D ↦ (Q.valᴴ *ᵥ u) i) ⬝ᵥ fun i : D ↦ (Q.valᴴ *ᵥ u) i‖,
        fun i : {i : ι // i ∉ D} ↦ (Q.valᴴ *ᵥ u) i))
      volume
      (((volume.restrict (Ioi 0)).withDensity fun r : ℝ ↦
        ENNReal.ofReal (sphereDensity (card D) r / 2)).prod volume) := by
  have h_unitary : MeasurePreserving (fun u : ι → ℂ ↦ Q.valᴴ *ᵥ u) volume volume :=
    complexPlace.measurePreserving_mulVec Q.valᴴ (Unitary.star_mul_self_of_mem
      (det_of_mem_unitary (star Q).2))
  have h_split : MeasurePreserving
      (fun w : ι → ℂ ↦ (fun i : D ↦ w i, fun i : {i : ι // i ∉ D} ↦ w i)) volume volume := by
    have h_pi := volume_preserving_piEquivPiSubtypeProd (fun _ : ι ↦ ℂ) (· ∈ D)
    rwa [Subsingleton.elim (Subtype.fintype (· ∈ D)) inferInstance] at h_pi
  exact ((measurePreserving_normSq_sphereDensity.prod (.id _)).comp h_split).comp h_unitary

/-- If the entries of `u` have modulus at most `R` and `Q` is unitary, then the entries of `Qᴴ u`
have modulus at most `card ι * R`. -/
lemma norm_unitary_conjTranspose_mulVec_le {ι : Type} [Fintype ι] [DecidableEq ι]
    (Q : unitaryGroup ι ℂ) {R : ℝ} {u : ι → ℂ} (hu : ∀ i : ι, ‖u i‖ ≤ R) (i : ι) :
    ‖(Q.valᴴ *ᵥ u) i‖ ≤ card ι * R := by
  calc ‖(Q.valᴴ *ᵥ u) i‖ ≤ ∑ k : ι, ‖star (Q.val k i) * u k‖ := norm_sum_le _ _
    _ ≤ ∑ _k : ι, 1 * R := by
        gcongr with k
        grw [norm_mul, norm_star, entry_norm_bound_of_unitary Q.2, hu k]
    _ = card ι * R := by simp

/-- The integral of `(36 / r) ^ s` over `0 < r ≤ R` against the density
`sphereDensity (s + 1) r / 2 = π ^ (s + 1) r ^ s / s!` is at most `4 * 3 ^ 144 * R`. -/
lemma setLIntegral_inv_pow_sphereDensity_le (s : ℕ) (R : ℝ) :
    ∫⁻ r : ℝ in Iic R, (ENNReal.ofReal (r / 36))⁻¹ ^ s
        ∂(volume.restrict (Ioi 0)).withDensity
          (fun r : ℝ ↦ ENNReal.ofReal (sphereDensity (s + 1) r / 2)) ≤
      ENNReal.ofReal (4 * 3 ^ 144) * ENNReal.ofReal R := by
  have integrand_le (r : ℝ) (hr : 0 < r) : ENNReal.ofReal (sphereDensity (s + 1) r / 2) *
      (ENNReal.ofReal (r / 36))⁻¹ ^ s ≤ ENNReal.ofReal (4 * 3 ^ 144) := by
    rw [← ofReal_inv_of_pos (by positivity), ← ofReal_pow (by positivity),
      ← ofReal_mul (by positivity)]
    apply ofReal_le_ofReal
    calc sphereDensity (s + 1) r / 2 * (r / 36)⁻¹ ^ s = π * ((π * 36) ^ s / s.factorial) := by
          simp only [sphereDensity, Nat.add_sub_cancel, inv_div, div_pow, mul_pow, pow_succ]
          field
      _ ≤ 4 * ((4 * 36) ^ s / s.factorial) := by gcongr <;> exact pi_le_four
      _ ≤ 4 * rexp (4 * 36) := by grw [pow_div_factorial_le_exp _ (by norm_num) s]
      _ = 4 * rexp 1 ^ 144 := by norm_num [exp_one_pow]
      _ ≤ 4 * 3 ^ 144 := by grw [exp_one_lt_three]
  rw [restrict_withDensity measurableSet_Iic, restrict_restrict measurableSet_Iic, Iic_inter_Ioi]
  calc _ ≤ ∫⁻ r : ℝ in Ioc 0 R, ENNReal.ofReal (sphereDensity (s + 1) r / 2) *
          (ENNReal.ofReal (r / 36))⁻¹ ^ s :=
        lintegral_withDensity_le_lintegral_mul _ (by fun_prop) _
    _ ≤ ∫⁻ _r : ℝ in Ioc 0 R, ENNReal.ofReal (4 * 3 ^ 144) :=
        setLIntegral_mono' measurableSet_Ioc fun r hr ↦ integrand_le r hr.1
    _ = ENNReal.ofReal (4 * 3 ^ 144) * ENNReal.ofReal R := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero]

/-- Let n = `𝔰.n` = ϱ + 1; the shape 𝔰 enters only through this number. Let C be a matrix with
s + 1 + 3 n ≤ L columns and rank at most 3 n, and let L ≥ 4. The kernel of C contains orthonormal
vectors, the columns of a matrix O, such that for every j the integral of (36 / |Oᴴ u|²)^s over the
u with entries of modulus at most L^j is at most (L²)^(99 n (j+1)). -/
lemma kernelEigenFrame_lintegral_le {𝔰 : Shape} {s : ℕ} {L : ℝ} {m ι : Type}
    [Fintype m] [Fintype ι] [DecidableEq ι] (C : Matrix m ι ℂ)
    (hcard : card ι = s + 1 + 3 * 𝔰.n) (h4 : 4 ≤ L) (hrank : C.rank ≤ 3 * 𝔰.n) (hL : card ι ≤ L) :
    let O := kernelEigenFrame C (s + 1)
    ∀ j : ℕ,
      ∫⁻ u : ι → ℂ in {u : ι → ℂ | ∀ i : ι, ‖u i‖ ≤ L ^ j},
          (ENNReal.ofReal (‖star (Oᴴ *ᵥ u) ⬝ᵥ Oᴴ *ᵥ u‖ / 36))⁻¹ ^ s ≤
        (ENNReal.ofReal L ^ 2) ^ (99 * 𝔰.n * (j + 1)) := by
  -- In the unitary eigenbasis, the squared norm in the first `s + 1` zero eigendirections
  -- has law `μ`, independent of the other coordinates.
  let Q := C.isHermitian_conjTranspose_mul_self.eigenvectorUnitary
  let D := kernelEigenIndices C (s + 1)
  let O := kernelEigenFrame C (s + 1)
  have D_card : D.card = s + 1 := (kernelEigenFrame_spec C (by lia)).1
  dsimp only
  intro j
  have : Nonempty D := (D.card_pos.1 (by lia)).coe_sort
  have hL_pos : 0 < L := by linarith
  let μ : Measure ℝ :=
    (volume.restrict (Ioi 0)).withDensity fun r ↦ ENNReal.ofReal (sphereDensity (s + 1) r / 2)
  let Φ (u : ι → ℂ) : ℝ × ({i : ι // i ∉ D} → ℂ) :=
    (‖star (Oᴴ *ᵥ u) ⬝ᵥ Oᴴ *ᵥ u‖, fun i ↦ (Q.valᴴ *ᵥ u) i)
  have h_coord (u : ι → ℂ) : Oᴴ *ᵥ u = fun i : D ↦ (Q.valᴴ *ᵥ u) i := rfl
  have hΦ : MeasurePreserving Φ volume (μ.prod volume) := by
    simpa only [Φ, μ, h_coord, card_coe, D_card] using measurePreserving_normSq_prod_compl Q D
  let R : ℝ := L * (L * L ^ j) ^ 2
  let B : Set ({i : ι // i ∉ D} → ℂ) := closedBall 0 (L * L ^ j)
  have box_subset : {u : ι → ℂ | ∀ i : ι, ‖u i‖ ≤ L ^ j} ⊆ Φ ⁻¹' Iic R ×ˢ B := by
    intro u hu
    have coord_le (i : ι) : ‖(Q.valᴴ *ᵥ u) i‖ ≤ L * L ^ j := by
      grw [norm_unitary_conjTranspose_mulVec_le Q hu i, hL]
    refine ⟨?_, mem_closedBall_zero_iff.2
      ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ coord_le i)⟩
    calc ‖star (Oᴴ *ᵥ u) ⬝ᵥ Oᴴ *ᵥ u‖ = ∑ i : D, ‖(Q.valᴴ *ᵥ u) i‖ ^ 2 := by
          rw [star_dotProduct_self_eq_norm_sq, norm_pow, norm_real, norm_norm, norm_sq_eq, h_coord]
      _ ≤ ∑ _i : D, (L * L ^ j) ^ 2 := by
          gcongr with i
          exact coord_le i
      _ = D.card * (L * L ^ j) ^ 2 := by simp
      _ ≤ L * (L * L ^ j) ^ 2 := by grw [D.card_le_univ, hL]
  have hB : volume B = ENNReal.ofReal ((π * (L * L ^ j) ^ 2) ^ (3 * 𝔰.n)) := by
    have h_compl : card {i : ι // i ∉ D} = 3 * 𝔰.n := by simp [hcard, D_card]
    rw [volume_closedBall_pi_complex (by positivity), h_compl]
  have const_le : 4 * 3 ^ 144 * R * (π * (L * L ^ j) ^ 2) ^ (3 * 𝔰.n) ≤
      (L ^ 2) ^ (99 * 𝔰.n * (j + 1)) := by
    have h3 : 3 ≤ L := by linarith
    have h_exp : 145 + (2 * j + 3) * (3 * 𝔰.n + 1) ≤ 2 * (99 * 𝔰.n * (j + 1)) := by
      nlinarith only [Nat.succ_pos 𝔰.ϱ, show 𝔰.n = 𝔰.ϱ + 1 from rfl]
    calc 4 * 3 ^ 144 * R * (π * (L * L ^ j) ^ 2) ^ (3 * 𝔰.n)
        ≤ L * L ^ 144 * R * (L * (L * L ^ j) ^ 2) ^ (3 * 𝔰.n) := by
          gcongr
          exact pi_le_four.trans h4
      _ = L ^ (145 + (2 * j + 3) * (3 * 𝔰.n + 1)) := by
          simp only [R]
          ring
      _ ≤ L ^ (2 * (99 * 𝔰.n * (j + 1))) := pow_le_pow_right₀ (by linarith) h_exp
      _ = (L ^ 2) ^ (99 * 𝔰.n * (j + 1)) := pow_mul ..
  calc
    _ ≤ ∫⁻ u in Φ ⁻¹' Iic R ×ˢ B, (ENNReal.ofReal ((Φ u).1 / 36))⁻¹ ^ s :=
      lintegral_mono_set box_subset
    _ = ∫⁻ p in Iic R ×ˢ B, (ENNReal.ofReal (p.1 / 36))⁻¹ ^ s ∂μ.prod volume :=
      hΦ.setLIntegral_comp_preimage (f := fun p ↦ (ENNReal.ofReal (p.1 / 36))⁻¹ ^ s)
        (measurableSet_Iic.prod measurableSet_closedBall) (by fun_prop)
    _ = (∫⁻ r in Iic R, (ENNReal.ofReal (r / 36))⁻¹ ^ s ∂μ) * volume B := by
      rw [← prod_restrict, lintegral_prod_symm _ (by fun_prop)]
      simp
    _ ≤ ENNReal.ofReal (4 * 3 ^ 144) * ENNReal.ofReal R * volume B := by
      grw [setLIntegral_inv_pow_sphereDensity_le]
    _ ≤ (ENNReal.ofReal L ^ 2) ^ (99 * 𝔰.n * (j + 1)) := by
      rw [hB, ← ofReal_mul (by positivity), ← ofReal_mul (by positivity), ← ofReal_pow hL_pos.le,
        ← ofReal_pow (by positivity)]
      exact ofReal_le_ofReal const_le

end Floors
end PoincareMap

end RealPlaceGauge

end
