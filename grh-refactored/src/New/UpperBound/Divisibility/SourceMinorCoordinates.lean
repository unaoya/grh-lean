module

public import New.UpperBound.ProjectedPoincareIndex
public import New.UpperBound.Divisibility.LevelPrime.LevelPrimeMinorCoordinates
public import NumberTheory.ProductFormula.CoordinateColength

/-! # Source coordinates and the norm of a local colength -/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open ProductFormula

open HeckeColength

noncomputable section

open scoped NNReal ENNReal

namespace New

open Finset Matrix Submodule

namespace Data

variable {P : Parameters} (D : Data P)

/-- At the level prime `p = D.N`, the adapted source coordinates have colength norm at most
`p ^ (allowedLoss p * finrank ℂ SourceForm)` on the integral ramified source.
Their coordinate lattice maps into the local source module. The coordinates use the Up operator. -/
lemma exists_sourceCoordinates_at_levelPrime (ι : PrimePadicIso) (hN : (ι.prime : ℕ) = D.N) :
    ∃ cs : D.RamifiedSourceForm →ₗ[ℂ] (StdClasses (D.levelX 0) × WeylIndex (D.X 0) D.columnCount) → ℂ,
      (∀ φ : D.RamifiedSourceForm, φ ∈ coordinateLattice ι cs →
        letI := ι.place
        φ.val ∈ D.localSourceModule ι.prime) ∧
      colengthNorm ι cs (letI := ι.place
        D.IntegralSourceForm.comap (D.RamifiedSourceForm.subtype.restrictScalars ι.integers)) ≤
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
  let l := D.upIntegralExponent
  let ramifiedLattice : Submodule ι.integers D.RamifiedSourceForm :=
    D.IntegralSourceForm.comap (D.RamifiedSourceForm.subtype.restrictScalars ι.integers)
  let U : Module.End ℂ (D.FormX 0) := AutomorphicForm.IsSplitLevel.upOperator (D.formRepAtN 0)
  have h_pow (i : ℕ) : (U.restrictScalars embValRing) ^ i = (U ^ i).restrictScalars embValRing := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ, ih, pow_succ]; rfl
  have h := D.colengthDvd_integralFormAt_diagPointN.comap_pow D.integralFormAt_one_le
    (U.restrictScalars embValRing) (fun _ hφ ↦ D.upOperator_mem_integralFormAt hφ) (D.ϱ + 1)
  have h_up_colength :
      ColengthDvd (IntegralFormAt D.SourceForm 1) D.UpIntegralForm
        (D.N ^ D.upIntegralExponent) := by
    simpa only [h_pow, ← pow_mul, upIntegralExponent] using h
  have h_colength : ColengthDvd ramifiedLattice (coordinateLattice ι cs) (D.N ^ l) :=
    h_up_colength.comap
      ((D.SourceForm.subtype.comp D.RamifiedSourceForm.subtype).restrictScalars ι.integers)
      (fun _ h ↦ h) (fun φ _ hφ ↦ (hcs φ).2 hφ)
  have hl : (l : ℝ) ≤ D.allowedLoss D.N * Module.finrank ℂ D.SourceForm := by
    simp only [allowedLoss, h_not, ↓reduceDIte, ite_true, l]
    -- Each glued pair contributes at least `b` at every `b`-place.
    have h_weights : (#D.bPlaces : ℝ) * D.b ≤ ∑ τ : D.Φ, (D.weight τ : ℝ) := by
      calc
        _ = ∑ τ ∈ D.bPlaces, (D.weight τ : ℝ) := by
          simp +contextual [D.weight_eq, D.cast_natB]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ Nat.cast_nonneg _)
    have h_pair (i : ℕ) : (#D.bPlaces : ℝ) * D.b ≤ D.gluedPairLiftWeightSum i := by
      grw [h_weights, gluedPairLiftWeightSum, Nat.cast_sum]
      exact sum_le_sum fun τ _ ↦ Nat.cast_le.2 (by
        split <;> simp [Data.liftWeight, Data.shiftedWeight])
    have h_loss : (D.ϱ + 1 : ℝ) * (#D.bPlaces * D.b) ≤ D.levelPrimeLoss := by
      calc
        _ = ∑ _i ∈ range (D.ϱ + 1), ((#D.bPlaces : ℝ) * D.b) := by simp
        _ ≤ (D.gluedLiftExponent : ℝ) := by
          simpa only [gluedLiftExponent, Nat.cast_sum] using sum_le_sum (fun i _ ↦ h_pair i)
        _ ≤ D.levelPrimeLossAt := by
          exact le_add_of_nonneg_right (by unfold New.directLiftExponentSum; positivity)
        _ ≤ D.levelPrimeLoss := D.levelPrimeLossAt_le
    have h_logB : 0 ≤ D.logB := (HasLogBound.pos D).le
    have h_x : 0 ≤ D.x := (HasLogBound.pos D).le
    have h_b : 0 ≤ D.b := (HasLogBound.pos D).le
    have h_f : (D.f : ℝ) ≤ #D.bPlaces * D.logB ^ 2 := by
      have h_totient : (P.q₀.totient : ℝ) ≤ D.logB := by
        have h_constant := (le_constantBound (P := P)).2.2.2
        have h_log := Real.log_le_sub_one_of_pos (HasLogBound.pos D : 0 < D.logB)
        linarith [D.constantBound_le, (le_constantBound (P := P)).1]
      have h_count : (#D.aPlaces : ℝ) ≤ #D.bPlaces * D.logB := by
        simpa only [D.card_aPlaces] using D.towerDeg_le_card_bPlaces_mul
      calc
        _ = (#D.aPlaces : ℝ) * P.q₀.totient := by exact_mod_cast D.f_eq_card_aPlaces_mul
        _ ≤ (#D.bPlaces * D.logB) * D.logB := by gcongr
        _ = _ := by ring
    have h_size : 2 * D.x * D.logB ^ 2 ≤ (D.k : ℝ) := D.le_of_hasLogBound
    have h_degree :
        (D.k * D.sumDegreeOf (.inr ()) : ℝ) ≤ Module.finrank ℂ D.SourceForm * (D.f * D.a) := by
      exact_mod_cast D.mul_sumDegreeOf_le (.inr ())
    have h_pairs : (D.ϱ + 1 + 1 : ℝ) ≤ 2 * (D.ϱ + 1) := by linarith [(Nat.cast_nonneg D.ϱ : (0 : ℝ) ≤ D.ϱ)]
    have h_degree_mul :
        (D.f : ℝ) * D.a * (D.ϱ + 1 + 1) ≤ D.k * ((D.ϱ + 1) * (#D.bPlaces * D.b)) := calc
      _ ≤ (#D.bPlaces * D.logB ^ 2) * (D.x * D.b) * (2 * (D.ϱ + 1)) := by
        rw [D.cast_a]
        gcongr
      _ = (2 * D.x * D.logB ^ 2) * ((D.ϱ + 1) * (#D.bPlaces * D.b)) := by ring
      _ ≤ _ := by gcongr
    apply le_of_mul_le_mul_left (a := (D.k : ℝ)) _ (by simp)
    simp only [upIntegralExponent, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ (Module.finrank ℂ D.SourceForm : ℝ) * ((D.f * D.a) * (D.ϱ + 1 + 1)) := by
        rw [← mul_assoc, ← mul_assoc]
        gcongr
      _ ≤ (Module.finrank ℂ D.SourceForm : ℝ) * (D.k * ((D.ϱ + 1) * (#D.bPlaces * D.b))) := by gcongr
      _ ≤ (Module.finrank ℂ D.SourceForm : ℝ) * (D.k * D.levelPrimeLoss) := by gcongr
      _ = _ := by ring
  have h_norm := ProductFormula.colengthNorm_le_of_colengthDvd ι cs ramifiedLattice l h_colength
  refine ⟨cs, fun φ ↦ (h_lattice φ).1, h_norm.trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_le) hl

end Data

end New

end
