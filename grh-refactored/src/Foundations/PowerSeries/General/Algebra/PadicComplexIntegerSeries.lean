module

public import Foundations.LinearAlgebra.NumberTheory.General.PadicComplexInt
public import Foundations.PowerSeries.General.Algebra.SeriesCongruences

/-! # Power series over the p-adic complex integers -/

@[expose] public section

noncomputable section

namespace PadicComplexInt

open MvPowerSeries PowerSeries WithPiTopology

variable {p : ℕ} [Fact p.Prime] {σ : Type*} {ι : Type*}

/-- The inclusion of integral power series into power series over the p-adic complex field. -/
abbrev seriesToCp : MvPowerSeries σ (PadicComplexInt p) →+* MvPowerSeries σ ℂ_[p] :=
  MvPowerSeries.map (PadicComplexInt p).subtype

@[simp]
theorem seriesToCp_smul (k : PadicComplexInt p) (f : MvPowerSeries σ (PadicComplexInt p)) :
    seriesToCp (k • f) = (k : ℂ_[p]) • seriesToCp f := rfl

/-- A power series over `ℂ_[p]` comes from an integral power series if and only if its coefficients
have norm at most one. -/
theorem mem_range_seriesToCp {f : ℂ_[p]⟦X⟧} :
    f ∈ seriesToCp.range ↔ ∀ n : ℕ, ‖f.coeff n‖ ≤ 1 := by
  constructor
  · rintro ⟨g, rfl⟩ n
    exact mem_iff_norm_le_one.mp (g.coeff (Finsupp.single () n)).property
  · intro hf
    have h_mem (d : Unit →₀ ℕ) : f d ∈ PadicComplexInt p := by
      rw [d.unique_single, mem_iff_norm_le_one]
      exact hf (d ())
    exact ⟨fun d ↦ ⟨f d, h_mem d⟩, rfl⟩

/-- A p-adic complex integer is a unit if and only if its norm is one. -/
@[simp]
theorem isUnit_iff_norm_eq_one {x : PadicComplexInt p} : IsUnit x ↔ ‖(x : ℂ_[p])‖ = 1 := by
  rw [isUnit_iff_dvd_one, dvd_iff_norm_le]
  simp only [OneMemClass.coe_one, norm_one]
  exact ⟨le_antisymm (mem_iff_norm_le_one.mp x.property), fun h ↦ h.ge⟩

/-- A convergent sum of multiples of a p-adic complex integer remains a multiple of that integer. -/
theorem dvd_of_hasSum {π a : PadicComplexInt p} {f : ι → PadicComplexInt p} (h_sum : HasSum f a)
    (hf : ∀ i, π ∣ f i) : π ∣ a := by
  have h_closed : IsClosed {y : PadicComplexInt p | π ∣ y} := by
    simpa only [dvd_iff_norm_le] using isClosed_le continuous_subtype_val.norm continuous_const
  exact h_closed.mem_of_tendsto h_sum (.of_forall fun t ↦ Finset.dvd_sum fun i _ ↦ hf i)

/-- A convergent sum of integral power series divisible by a constant remains divisible by it. -/
theorem C_dvd_of_hasSum {π : PadicComplexInt p} {F : MvPowerSeries σ (PadicComplexInt p)}
    {f : ι → MvPowerSeries σ (PadicComplexInt p)} (h_sum : HasSum f F) (hf : ∀ i, MvPowerSeries.C π ∣ f i) :
    MvPowerSeries.C π ∣ F :=
  FormalSeries.C_dvd_iff_forall_dvd_coeff.2 fun d ↦
    dvd_of_hasSum (hasSum_iff_hasSum_coeff.1 h_sum d) fun i ↦
      FormalSeries.C_dvd_iff_forall_dvd_coeff.1 (hf i) d

end PadicComplexInt

end
