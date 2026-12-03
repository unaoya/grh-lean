module

public import New.UpperBound.ProjectedPoincareIndex
public import New.UpperBound.Divisibility.LevelPrime.LevelPrimeMinorCoordinates
public import NumberTheory.ProductFormula.CoordinateMinors
import New.AutomorphicForm.SourceForms.HeckeEdgeCoordinates

/-! # Source coordinates and the norm of a local colength -/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open ProductFormula

open HeckeColength

noncomputable section

open scoped NNReal ENNReal

namespace New

open Finset Matrix Submodule

/-- If `ColengthDvd M (coordinateLattice ι c) (p ^ l)` with `p = ι.prime`, then
`colengthNorm ι c M ≤ ENNReal.ofReal (p ^ l)`. For each finite family, the certificate
combines the rows into the coordinate lattice with a determinant dividing `p ^ l`. -/
lemma colengthNorm_le_of_colengthDvd {V J : Type} [AddCommGroup V] [Module ℂ V] [Fintype J]
    (ι : PrimePadicIso) (c : V →ₗ[ℂ] J → ℂ) (M : Submodule ι.integers V) (l : ℕ)
    (h : ColengthDvd M (coordinateLattice ι c) ((ι.prime : ℕ) ^ l)) :
    colengthNorm ι c M ≤ ENNReal.ofReal (((ι.prime : ℕ) : ℝ) ^ l) := by
  refine iSup_le fun n ↦ iSup_le fun x ↦ ?_
  obtain ⟨u, hu_det, hu⟩ := h n (fun i ↦ (x i : V)) fun i ↦ (x i).prop
  let U : Matrix (Fin n) (Fin n) ℂ := u.map ι.integers.subtype
  have h_mat : maximalMinorNorm ι.iso.toRingHom (U * coordinateMatrix c (fun i ↦ (x i : V))) ≤ 1 := by
    rw [← coordinateMatrix_sum_smul]
    exact maximalMinorNorm_le_one ι.iso.toRingHom fun i j ↦
      (coordinateLattice_mem_iff ι c _).1 (hu i) j
  rw [maximalMinorNorm_mul_left] at h_mat
  have h_det_eq : U.det = (u.det : ℂ) := (ι.integers.subtype.map_det u).symm
  have h_det : ((((ι.prime : ℕ) : ℝ) ^ l)⁻¹) ≤ ‖ι.iso U.det‖ := by
    rw [h_det_eq]
    exact ι.inv_pow_le_norm_of_dvd hu_det
  have h_prod : ‖ι.iso U.det‖ *
      (coordinateMinorNorm ι c (fun i ↦ (x i : V)) : ℝ) ≤ 1 := by
    exact_mod_cast h_mat
  have h_pos : 0 < ((ι.prime : ℕ) : ℝ) ^ l :=
    pow_pos (by exact_mod_cast ι.prime.prop.pos) _
  have h_scaled : (coordinateMinorNorm ι c (fun i ↦ (x i : V)) : ℝ) /
      (((ι.prime : ℕ) : ℝ) ^ l) ≤ 1 := by
    rw [div_eq_inv_mul]
    exact (mul_le_mul_of_nonneg_right h_det (by positivity)).trans h_prod
  have h_norm : (coordinateMinorNorm ι c (fun i ↦ (x i : V)) : ℝ) ≤
      ((ι.prime : ℕ) : ℝ) ^ l := by
    simpa only [one_mul] using (div_le_iff₀ h_pos).1 h_scaled
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal h_norm

namespace Data

variable {P : Parameters} (D : Data P)

/-- The coordinates of a source form are indexed by a level class and a Weyl basis vector. -/
abbrev SourceValueIndex := StdClasses (D.levelX 0) × WeylIndex (D.X 0) D.columnCount

/-- Evaluate a source form at a specified representative of each class, in the Weyl basis. -/
def sourceValueCoordAt (r : StdClasses (D.levelX 0) → Gf D.E (D.X 0)) :
    D.SourceForm →ₗ[ℂ] D.SourceValueIndex → ℂ where
  toFun φ j := φ.val.val (r j.1) j.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Source values at representatives integral over `p` cut out the local integral source. -/
lemma coordinateLattice_sourceValueCoordAt (ι : PrimePadicIso)
    {r : StdClasses (D.levelX 0) → Gf D.E (D.X 0)}
    (hr : ∀ x, DoubleCoset.mk stdRatPoints (D.levelX 0) (r x) = x)
    (hr_int : ∀ x, r x ∈ integralAbove (D.X 0) (ι.prime : ℕ)) :
    coordinateLattice ι (D.sourceValueCoordAt r) = (letI := ι.place; D.IntegralSourceForm) := by
  let : PadicPlace ι.prime := ι.place
  ext φ
  rw [coordinateLattice_mem_iff]
  constructor
  · intro hφ
    rw [← Columns.range_sourceFormOfValues hr hr_int]
    let F (x : StdClasses (D.levelX 0)) (j : WeylIndex (D.X 0) D.columnCount) : ι.integers :=
      ⟨D.sourceValueCoordAt r φ (x, j), (ι.norm_place _).trans_le (hφ (x, j))⟩
    refine ⟨F, levelSpace_ext_doubleCosets hr fun x ↦ ?_⟩
    exact Columns.sourceFormOfValues_apply_rep hr F x
  · intro hφ
    rw [← Columns.range_sourceFormOfValues hr hr_int] at hφ
    obtain ⟨F, rfl⟩ := hφ
    intro j
    have h_eval : D.sourceValueCoordAt r (Columns.sourceFormOfValues hr F) j = (F j.1 j.2 : ℂ) :=
      congrFun (Columns.sourceFormOfValues_apply_rep hr F j.1) j.2
    rw [← ι.norm_place, h_eval]
    exact (F j.1 j.2).prop

/-- Away from the level prime and the exceptional primes in `D.smallNonsplitPrimes`, the
ramified source has coordinates `cs` with `colengthNorm ι cs (D.integralRamifiedAt ι) = 1`.
Their coordinate lattice maps into `D.localSourceModule ι.prime`. -/
lemma exists_ordinarySourceCoordinates (ι : PrimePadicIso)
    (hN : (ι.prime : ℕ) ≠ D.N)
    (h_exceptional : ¬((ι.prime : ℕ) ∈ D.smallNonsplitPrimes ∧ D.IsExceptional ι.prime)) :
    ∃ cs : D.RamifiedSourceForm →ₗ[ℂ] D.SourceValueIndex → ℂ,
      (∀ φ : D.RamifiedSourceForm, φ ∈ coordinateLattice ι cs →
        letI := ι.place
        φ.val ∈ D.localSourceModule ι.prime) ∧
      colengthNorm ι cs (D.integralRamifiedAt ι) = 1 := by
  classical
  let : PadicPlace ι.prime := ι.place
  obtain ⟨r, hr, h_int⟩ := exists_reps_integralAbove (K := D.levelX 0) (ι.prime : ℕ)
  let cs := (D.sourceValueCoordAt r).comp D.RamifiedSourceForm.subtype
  have h_coords :
      coordinateLattice ι cs = D.integralRamifiedAt ι := by
    exact congrArg (Submodule.comap (D.RamifiedSourceForm.subtype.restrictScalars ι.integers))
      (D.coordinateLattice_sourceValueCoordAt ι hr h_int)
  have h_local : D.localSourceModule ι.prime = D.IntegralSourceForm := by
    by_cases hm : (ι.prime : ℕ) ∈ D.smallNonsplitPrimes
    · have he : ¬D.IsExceptional ι.prime := fun he ↦ h_exceptional ⟨hm, he⟩
      simp [localSourceModule, hm, he]
    · simp [localSourceModule, hm, hN]
  refine ⟨cs, fun φ hφ ↦ ?_, le_antisymm ?_ (one_le_colengthNorm ..)⟩
  · rw [h_local]
    exact h_coords.le hφ
  · simpa using colengthNorm_le_of_colengthDvd ι cs (D.integralRamifiedAt ι) 0
      (ColengthDvd.of_le h_coords.ge)

/-- At the level prime `p = D.N`, the adapted source coordinates have colength norm at most
`p ^ (allowedLoss p * finrank ℂ SourceForm)` on the integral ramified source.
Their coordinate lattice maps into the local source module. The coordinates use the Up operator. -/
lemma exists_sourceCoordinates_at_levelPrime (ι : PrimePadicIso) (hN : (ι.prime : ℕ) = D.N) :
    ∃ cs : D.RamifiedSourceForm →ₗ[ℂ] D.SourceValueIndex → ℂ,
      (∀ φ : D.RamifiedSourceForm, φ ∈ coordinateLattice ι cs →
        letI := ι.place
        φ.val ∈ D.localSourceModule ι.prime) ∧
      colengthNorm ι cs (D.integralRamifiedAt ι) ≤
        ENNReal.ofReal (((ι.prime : ℕ) : ℝ) ^ (D.allowedLoss ι.prime * Module.finrank ℂ D.SourceForm)) := by
  classical
  rcases ι with ⟨⟨p, hp⟩, iso⟩
  dsimp only at hN
  subst p
  let ι : PrimePadicIso := ⟨⟨D.N, hp⟩, iso⟩
  let : PadicPlace D.N := ι.place
  obtain ⟨cs, hcs⟩ := D.exists_levelPrimeSourceCoordinates iso
  have h_not : D.N ∉ D.smallNonsplitPrimes := by
    intro hm
    exact (not_lt_of_ge (D.le_of_hasLogBound : D.x₁ ≤ D.N))
      (mem_smallNonsplitPrimes_iff_isSmallNonsplit.1 hm).1
  have h_lattice (φ : D.RamifiedSourceForm) :
      φ ∈ coordinateLattice ι cs ↔ φ.val ∈ D.localSourceModule D.N := by
    simpa only [localSourceModule, h_not, dite_false, dite_true, Submodule.mem_comap,
      LinearMap.restrictScalars_apply, Submodule.subtype_apply] using hcs φ
  obtain ⟨hl, h_index⟩ := localSourceModule_colengthDvd_at_levelPrime (D := D)
  let l := D.upIntegralExponent
  have h_colength : ColengthDvd (D.integralRamifiedAt ι) (coordinateLattice ι cs) (D.N ^ l) :=
    h_index.comap (D.RamifiedSourceForm.subtype.restrictScalars ι.integers)
      (fun _ h ↦ h) (fun φ _ hφ ↦ (h_lattice φ).2 hφ)
  refine ⟨cs, fun φ ↦ (h_lattice φ).1, (colengthNorm_le_of_colengthDvd ι cs _ l h_colength).trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_le) hl

end Data

end New

end
