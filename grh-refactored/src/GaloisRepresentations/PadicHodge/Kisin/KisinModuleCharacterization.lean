module

public import GaloisRepresentations.PadicHodge.Kisin.KisinExponentDivisibility
public import GaloisRepresentations.PadicHodge.Kisin.FrameTheorem

/-! # Characterization of Kisin modules by crystalline forms -/

open Analysis AutomorphicForm ClassField Existence FormalSeries MatrixAlgebra NumberFields PadicHodge ThetaFunction UnitaryGroups

@[expose] public section

section FrameTheorem

namespace PadicHodge.Lift.KummerChart.JumpLattice
open ClassField.Lift NumberFields.Lift

open Period Pointwise Submodule Set FrobGroup Module FaithfulSMul Matrix Algebra MulSemiringAction
  Finset LinearMap TensorProduct algebraMap
open Chart hiding φ

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p]
  {k : KummerChart Γ} {O : Coeffs} {L : JumpLattice O}

private lemma mem_kisinAinf_of_mem_kisinModule {x : L.Ambient} (hx : x ∈ L.kisinModule) :
    x ∈ L.kisinAinf :=
  hx.left

/-- Some power of `tau` multiplies a vector of `kisinAinf` into `ainfLattice`. -/
private lemma mem_saturateBy_of_mem_kisinAinf {x : L.Ambient} (hx : x ∈ L.kisinAinf) :
    x ∈ saturateBy (Submonoid.powers tau) L.ainfLattice :=
  hx.left


/-- After inverting `tau`, the `Ainf`-span of the Kisin module and `ainfLattice` agree: they have
the same saturation by the powers of `tau`. This is a case of the comparison over `A_inf[1/μ]` for
Breuil–Kisin–Fargues modules (Bhatt–Morrow–Scholze 2018, Lemma 4.26), before the Frobenius twist. -/
lemma saturateBy_tau_span_kisinModule :
    saturateBy (Submonoid.powers tau) (span Ainf (L.kisinModule : Set L.Ambient)) =
      saturateBy (Submonoid.powers tau) L.ainfLattice := by
  -- `tau ^ jumpBound` carries each of `kisinAinf` and `ainfLattice` into the other.
  have h_le {M N : Submodule Ainf L.Ambient} (hMN : ∀ {x}, x ∈ M → tau ^ L.jumpBound • x ∈ N) :
      saturateBy (Submonoid.powers tau) M ≤ saturateBy (Submonoid.powers tau) N := by
    rintro x ⟨r, hr, hrx⟩
    exact ⟨tau ^ L.jumpBound * r, mul_mem ⟨L.jumpBound, rfl⟩ hr, by simpa [mul_smul] using hMN hrx⟩
  rw [← kisinAinf_eq_span_kisinModule]
  exact le_antisymm (h_le tau_pow_jumpBound_smul_mem_ainfLattice_of_mem_kisinAinf)
    (h_le tau_pow_jumpBound_smul_mem_kisinAinf_of_mem_ainfLattice)

/-- In W(C^♭) ⊗ L, `kisinAinf` is the A_inf-module of those `x` in A_inf[1/τ] ⊗ L with
μ(φ^n x) ∈ B_dR⁺ for all n ≥ 1 and all μ in `L.forms`. Then `x` lies in `kisinAinf` if
and only if two conditions hold. First, some power of `tau` = [ε^{1/p}] − 1 multiplies `x` into
`ainfLattice`, the A_inf-span of the elements 1 ⊗ y with y in L. Second, for some `n` and every `μ`
in `crysForms`, `E ^ n • μ x` is the image in `BdR` of an element of `BPlus`; here `crysForms` are
the invariant forms whose restriction to 1 ⊗ L comes from a Z_p-linear map L → `Bmax`, and `E` is
`k.E`. -/
theorem mem_kisinAinf_iff_crysForms {x : L.Ambient} :
    x ∈ L.kisinAinf ↔ x ∈ saturateBy (Submonoid.powers tau) L.ainfLattice ∧
      ∃ n : ℕ, ∀ μ ∈ L.crysForms, ∃ s : BPlus, k.E.val ^ n • μ x = algebraMap BPlus BdR s := by
  -- Forwards: expand `x` in a family `v` that spans `kisinAinf` and bound the values on each `v i`.
  -- Backwards: some `tau ^ N • x` lies in `kisinAinf`, and the crystalline forms show that it is
  -- divisible by `tau ^ N` there.
  obtain ⟨v, h_span_S, h_span_A, -⟩ := exists_span_eq_kisinModule_linearIndependent (L := L)
  constructor
  · intro hx
    refine ⟨mem_saturateBy_of_mem_kisinAinf hx, L.jumpBound, fun μ hμ ↦ ?_⟩
    obtain ⟨u, rfl⟩ := (mem_span_range_iff_exists_fun Ainf).mp (h_span_A.ge hx)
    choose q _ hq using fun i : Fin (finrank ℤ_[p] L.Carrier) ↦
      exists_mem_bicommutant_pow_smul_eq_of_mem_kisinModule hμ (h_span_S.le (subset_span ⟨i, rfl⟩))
    refine ⟨∑ i, u i • q i, ?_⟩
    simp only [map_sum, map_smul, Finset.smul_sum, smul_comm _ (u _), hq, algebraMap.smul]
  rintro ⟨hx_sat, n, h_val⟩
  rw [← saturateBy_tau_span_kisinModule, ← kisinAinf_eq_span_kisinModule] at hx_sat
  obtain ⟨r, ⟨N, rfl⟩, hx_tau : tau ^ N • x ∈ L.kisinAinf⟩ := hx_sat
  have h_dvd : tau ^ N • x ∈ tau ^ N • L.kisinAinf := by
    refine mem_smul_kisinAinf_of_crysForms tau_pow_dvd_of_dvd_E_pow_mul hx_tau (n := n)
      fun μ hμ ↦ ?_
    obtain ⟨s, hs⟩ := h_val μ hμ
    refine mem_span_singleton.mpr ⟨s, ?_⟩
    rw [map_smul, smul_comm (k.E.val ^ n), hs, Algebra.smul_def, Algebra.smul_def, mul_comm]
  obtain ⟨w, hw, hw_eq⟩ := (mem_smul_pointwise_iff_exists _ (tau ^ N) L.kisinAinf).mp h_dvd
  rwa [← smul_right_injective L.Ambient (pow_ne_zero N tau_ne_zero) hw_eq]

/-- Let the vectors `v i` lie in the Kisin module of `L`, and let `u i ∈ Ainf`. Suppose that for
every `ν` in `crysForms` (the invariant A_inf-linear functionals to B_dR whose restriction to 1 ⊗ L
comes from a Z_p-linear map L → B_max), `E ^ n • ν (∑ i, u i • v i)` is the image in `BdR` of an
element of `bicommutant`, the elements of B^+ = A_max[1/p] whose multiplication commutes with every
S-linear endomorphism of B^+ preserving the image of A_max. Then every `μ` in `crysForms` vanishes
on `∑ i, (u i - k.coord₀ (u i)) • v i`, where `k.coord₀ (u i)` is the coordinate of `u i` in S for
the chosen topological basis of `Ainf` over S, i.e. the coordinate that is the identity on S. -/
lemma apply_sum_sub_coord₀_smul_eq_zero_of_mem_crysForms {μ : L.Functional} {ι : Type} [Fintype ι]
    {v : ι → L.Ambient} (hv_mem : ∀ i : ι, v i ∈ L.kisinModule) {u : ι → Ainf} {n : ℕ}
    (h_val : ∀ ν ∈ L.crysForms, ∃ s ∈ k.bicommutant,
      k.E.val ^ n • ν (∑ i : ι, u i • v i) = algebraMap BPlus BdR s)
    (hμ : μ ∈ L.crysForms) :
    μ (∑ i : ι, (u i - algebraMap k.S Ainf (k.coord₀ (u i))) • v i) = 0 := by
  -- Write `E ^ a • μ (v i)`, with `a = jumpBound`, as the image of `q i ∈ bicommutant`, and put
  -- `w i = E ^ n * q i`. In `BPlus`, `E ^ (a + n)` times the value on `∑ i, u i • v i` is
  -- `∑ i, u i * w i`, which lies in `bicommutant`. The extended coordinate at `1` fixes it and
  -- replaces each `u i` by its coordinate `c i`, so `E ^ (a + n)` kills the value on the
  -- difference.
  set a : ℕ := L.jumpBound
  set c : ι → Ainf := fun i ↦ algebraMap k.S Ainf (k.coord₀ (u i))
  choose q hq_mem hq using fun i : ι ↦
    exists_mem_bicommutant_pow_smul_eq_of_mem_kisinModule hμ (hv_mem i)
  obtain ⟨s, hs_mem, hs⟩ := h_val μ hμ
  let w : ι → BPlus := fun i ↦ ainfToBPlus (k.E.val ^ n) * q i
  have hw_mem (i : ι) : w i ∈ k.bicommutant :=
    mul_mem (ainfToBPlus_mem_bicommutant (k.E ^ n)) (hq_mem i)
  have h_value (r : ι → Ainf) : k.E.val ^ a • k.E.val ^ n • μ (∑ i, r i • v i) =
      algebraMap BPlus BdR (∑ i, ainfToBPlus (r i) * w i) := by
    simp only [map_sum, map_smul, Finset.smul_sum, smul_comm (k.E.val ^ a), a, hq]
    simp only [w, map_mul, ← IsScalarTower.algebraMap_apply, Algebra.smul_def, mul_left_comm]
  have h_eq : ∑ i, ainfToBPlus (u i) * w i = ainfToBPlus (k.E.val ^ a) * s := by
    apply algebraMap_injective BPlus BdR
    rw [← h_value, hs, map_mul, ← IsScalarTower.algebraMap_apply, Algebra.smul_def]
  have h_mem : ainfToBPlus (k.E.val ^ a) * s ∈ k.bicommutant :=
    mul_mem (ainfToBPlus_mem_bicommutant (k.E ^ a)) hs_mem
  have h_coord (i : ι) :
      k.chart.extendedCoord k.oneIndex (ainfToBPlus (u i) * w i) = ainfToBPlus (c i) * w i := by
    rw [mul_comm, k.chart.extendToBPlus_mul _ (hw_mem i), k.chart.extendToBPlus_ainfToBPlus,
      LinearMap.comp_apply, Algebra.linearMap_apply, mul_comm]
  have h_fix : ∑ i, ainfToBPlus (c i) * w i = ∑ i, ainfToBPlus (u i) * w i := by
    simpa only [← h_eq, map_sum, h_coord] using k.chart.extendedCoord_oneIndex_eq_self h_mem
  have h_zero : k.E.val ^ a • k.E.val ^ n • μ (∑ i, (u i - c i) • v i) = 0 := by
    simp only [h_value, map_sub, sub_mul, Finset.sum_sub_distrib, h_fix, sub_self, map_zero]
  simpa only [smul_eq_zero, pow_ne_zero _ k.chart.E_ne_zero, false_or] using h_zero

/-- Let `x` be a vector of W(C^♭) ⊗ L, for a lattice `L` with jump sets over the Kummer chart `k`
with ring S. Then `x` lies in the Kisin module of `L` if and only if two conditions hold. First,
some power of `tau` = [ε^{1/p}] − 1 multiplies `x` into `ainfLattice`, the A_inf-span of the 1 ⊗ y
with y in L. Second, for some `n` and every `μ` in `crysForms` (the invariant A_inf-linear
functionals to B_dR whose restriction to 1 ⊗ L comes from a Z_p-linear map L → B_max), `E ^ n • μ x`
is the image in `BdR` of an element of `bicommutant`, the elements of B^+ = A_max[1/p] whose
multiplication commutes with every S-linear endomorphism of B^+ preserving the image of A_max, which
equals `adjoinEDivPClosure` by `Chart.adjoinEDivPClosure_eq_bicommutant`. -/
theorem mem_kisinModule_iff_crysForms {x : L.Ambient} :
    x ∈ L.kisinModule ↔ x ∈ saturateBy (Submonoid.powers tau) L.ainfLattice ∧
      ∃ n : ℕ, ∀ μ ∈ L.crysForms, ∃ s ∈ k.bicommutant,
        k.E.val ^ n • μ x = algebraMap BPlus BdR s := by
  -- Forwards: the values of crystalline forms on the Kisin module. Backwards: `x` lies in
  -- `kisinAinf`, so it is a combination `∑ i, u i • v i` of a family `v` that spans it. Replacing
  -- each `u i` by its coordinate at `1` changes `x` by a vector on which every crystalline form
  -- vanishes, and that vector is `0` by the divisibility test with `d = 0`.
  obtain ⟨v, h_span_S, h_span_A, -⟩ := exists_span_eq_kisinModule_linearIndependent (L := L)
  constructor
  · intro hx
    exact ⟨mem_saturateBy_of_mem_kisinAinf (mem_kisinAinf_of_mem_kisinModule hx), L.jumpBound,
      fun μ hμ ↦ exists_mem_bicommutant_pow_smul_eq_of_mem_kisinModule hμ hx⟩
  rintro ⟨hx_sat, n, h_val⟩
  have hx_A : x ∈ L.kisinAinf := by
    refine mem_kisinAinf_iff_crysForms.mpr ⟨hx_sat, n, fun μ hμ ↦ ?_⟩
    obtain ⟨s, -, hs⟩ := h_val μ hμ
    exact ⟨s, hs⟩
  obtain ⟨u, rfl⟩ := (mem_span_range_iff_exists_fun Ainf).mp (h_span_A.ge hx_A)
  have hv_mem (i : Fin (finrank ℤ_[p] L.Carrier)) : v i ∈ L.kisinModule :=
    h_span_S.le (subset_span ⟨i, rfl⟩)
  -- `d = 0` passes the hypothesis of the divisibility test, as `E ≠ 0`.
  have h_zero_cancel {m : ℕ} {r : Ainf}
      (h_dvd : ainfToBPlus (0 : Ainf) ∣ ainfToBPlus (k.E.val ^ m * r)) : (0 : Ainf) ∣ r := by
    simpa only [map_zero, zero_dvd_iff, map_eq_zero_iff _ (algebraMap_injective Ainf BPlus),
      mul_eq_zero, pow_ne_zero m k.chart.E_ne_zero, false_or] using h_dvd
  have h_diff_mem : ∑ i, (u i - algebraMap k.S Ainf (k.coord₀ (u i))) • v i ∈ L.kisinAinf :=
    sum_mem fun i _ ↦ L.kisinAinf.smul_mem _ (mem_kisinAinf_of_mem_kisinModule (hv_mem i))
  have h_diff : ∑ i, (u i - algebraMap k.S Ainf (k.coord₀ (u i))) • v i ∈
      (0 : Ainf) • L.kisinAinf := by
    refine mem_smul_kisinAinf_of_crysForms h_zero_cancel h_diff_mem (n := 0) fun μ hμ ↦ ?_
    simp only [apply_sum_sub_coord₀_smul_eq_zero_of_mem_crysForms hv_mem h_val hμ, smul_zero,
      zero_mem]
  have hx_coord : ∑ i, u i • v i = ∑ i, k.coord₀ (u i) • v i := by
    obtain ⟨y, -, hy⟩ := (mem_smul_pointwise_iff_exists _ (0 : Ainf) L.kisinAinf).mp h_diff
    simpa only [zero_smul, sub_smul, Finset.sum_sub_distrib, algebraMap_smul, sub_eq_zero]
      using hy.symm
  rw [hx_coord]
  exact sum_mem fun i _ ↦ L.kisinModule.smul_mem (k.coord₀ (u i)) (hv_mem i)

end PadicHodge.Lift.KummerChart.JumpLattice

end FrameTheorem
