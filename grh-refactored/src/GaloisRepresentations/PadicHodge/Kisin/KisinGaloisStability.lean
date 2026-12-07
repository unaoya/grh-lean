module

public import GaloisRepresentations.PadicHodge.PeriodRings.AinfAdicCompleteness
public import GaloisRepresentations.PadicHodge.Kisin.KisinExponentDivisibility
public import GaloisRepresentations.PadicHodge.Kisin.Modules
public import GaloisRepresentations.PadicHodge.Kisin.PeriodMatrixFrame
public import GaloisRepresentations.PadicHodge.Kisin.RadiusLemma

open Analysis AutomorphicForm ClassField Existence FormalSeries MatrixAlgebra NumberFields PadicHodge ThetaFunction UnitaryGroups

@[expose] public section

/-! ## Galois elements normalising a subgroup -/

namespace PadicHodge.Lift.KummerChart.JumpLattice
open ClassField.Lift NumberFields.Lift

open Period Submodule FrobGroup

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p]
  {k : KummerChart Γ} {O : Coeffs} {L : JumpLattice O} {x : L.Ambient} {μ : L.Functional}

/-- For the Kummer chart `k`, let `k.bicommutant` be its ring S_B: the elements of `BPlus` whose
multiplication commutes with every `k.S`-linear map of `BPlus` keeping the image of A_max,
equivalently the closure of `S[E/p]` in `BPlus` with `p` inverted. Let `E` be the chart's element
`k.E`. If `g ∈ G_p` and `d ∈ BPlus` are such that `d` divides `g • y - y` for every `y` in
`k.bicommutant`, and `x ∈ BdR` has `E ^ m • x` equal to the image of an element of `k.bicommutant`,
then `E ^ (2 * m) • (g • x - x)` is a `BPlus`-multiple of the image of `d` in `BdR`. -/
lemma pow_smul_gal_sub_mem_span_of_dvd {g : Gp p} {d : BPlus} {m : ℕ} {x : BdR}
    (hd : ∀ {y : BPlus}, y ∈ k.bicommutant → d ∣ g • y - y)
    (hx_mem : ∃ s ∈ k.bicommutant, k.E.val ^ m • x = algebraMap BPlus BdR s) :
    k.E.val ^ (2 * m) • (g • x - x) ∈ BPlus ∙ algebraMap BPlus BdR d := by
  obtain ⟨s, hs, hx⟩ := hx_mem
  -- In `BdR` put `F = E ^ m`. As `g • E` is associate to `E`, `F = (g • F) v` for some `v`. As `g`
  -- moves elements of `bicommutant` by multiples of `d`, `g • F - F = d r` and `g • s - s = d t`.
  -- Then `F ^ 2 (g • x - x) = v (F (g • s - s) - (g • F - F) s) = v (F t - r s) d`.
  set F : BdR := algebraMap Ainf BdR (k.E.val ^ m) with hF
  set gF : BdR := algebraMap Ainf BdR ((g • k.E.val) ^ m) with hgF
  obtain ⟨v, hv⟩ : (g • k.E.val) ^ m ∣ k.E.val ^ m :=
    pow_dvd_pow_of_dvd (k.associated_smul_E g).dvd' m
  obtain ⟨r, hr⟩ :
      d ∣ g • algebraMap Ainf BPlus (k.E.val ^ m) - algebraMap Ainf BPlus (k.E.val ^ m) :=
    hd (k.ainfToBPlus_mem_bicommutant (k.E ^ m))
  obtain ⟨t, ht⟩ := hd hs
  have h_assoc : F = gF * algebraMap Ainf BdR v := by rw [hF, hgF, ← map_mul, ← hv]
  have h_x : F * x = algebraMap BPlus BdR s := by rw [hF, ← Algebra.smul_def, hx]
  have h_gx :
      gF * (g • x) = algebraMap BPlus BdR s + algebraMap BPlus BdR d * algebraMap BPlus BdR t :=
    calc gF * (g • x) = g • (F * x) := by simp [hF, hgF, smul_mul', smul_pow']
      _ = algebraMap BPlus BdR (g • s) := by rw [h_x, smul_algebraMap_eq_algebraMap_smul]
      _ = _ := by rw [eq_add_of_sub_eq' ht, map_add, map_mul]
  have h_gF : gF - F = algebraMap BPlus BdR d * algebraMap BPlus BdR r := by
    simpa [hF, hgF, ← IsScalarTower.algebraMap_apply, smul_pow'] using
      congrArg (algebraMap BPlus BdR) hr
  have h_key : F ^ 2 * (g • x - x) = algebraMap Ainf BdR v * (F * algebraMap BPlus BdR t -
      algebraMap BPlus BdR r * algebraMap BPlus BdR s) * algebraMap BPlus BdR d := by
    linear_combination (F * algebraMap Ainf BdR v) * h_gx + (F * g • x - algebraMap BPlus BdR s) *
      h_assoc - F * h_x - (algebraMap Ainf BdR v * algebraMap BPlus BdR s) * h_gF
  refine mem_span_singleton.mpr ⟨v • (k.E.val ^ m • t - r * s), ?_⟩
  simpa [hF, Algebra.smul_def, ← IsScalarTower.algebraMap_apply, pow_mul'] using h_key.symm

/-- Let `g ∈ Γ` satisfy `g Γ' g⁻¹ ⊆ Γ'`, and let `μ` be a `Γ'`-equivariant form (`forms`). Then the
conjugate `conjForm μ g`, the form `y ↦ g⁻¹ • μ (g • y)`, is `Γ'`-equivariant. -/
lemma conjForm_mem_forms {g : GroupOverGp.G} (hg : ∀ γ ∈ k.subgroup, g * γ * g⁻¹ ∈ k.subgroup)
    (hμ : μ ∈ L.forms) : conjForm μ g ∈ L.forms := by
  -- For `γ ∈ Γ'`, use the equivariance of `μ` under `g γ g⁻¹ ∈ Γ'` at the vector `g t`.
  intro t γ
  simpa [mul_smul, inv_smul_eq_iff] using hμ (L.ρ g t) ⟨g * γ * g⁻¹, hg γ γ.prop⟩

/-- Let `g ∈ Γ` satisfy `g Γ' g⁻¹ ⊆ Γ'`. Then `g`, acting through `inr`, maps the module `kisinAinf`
of `L` into itself. -/
lemma smul_mem_kisinAinf {g : GroupOverGp.G} (hg : ∀ γ ∈ k.subgroup, g * γ * g⁻¹ ∈ k.subgroup)
    (hx : x ∈ L.kisinAinf) : inr g • x ∈ L.kisinAinf := by
  obtain ⟨⟨_, ⟨N, rfl⟩, hτx⟩, h_fil⟩ := hx
  refine ⟨?_, fun n μ hμ ↦ ?_⟩
  · -- `g • τ ^ N` multiplies `g • x` into `L.ainfLattice`, and it divides `τ ^ N`.
    have h_mem : (inr g • tau ^ N) • inr g • x ∈ L.ainfLattice := by
      simpa only [frobGroup_smul_smul] using smul_mem_ainfLattice (inr g) hτx
    have h_dvd : inr g • tau ^ N ∣ tau ^ N := by simp [associated_smul_tau.pow_pow.dvd]
    exact mem_saturateBy_of_smul h_dvd ⟨N, rfl⟩ (mem_saturateBy_of_mem h_mem)
  · -- The conjugate form `conjForm μ g` is again invariant, and `g` commutes with `φ`.
    have h_conj : conjForm μ g (φ ^ (n + 1) • x) ∈ hodgeFil 0 :=
      h_fil n (conjForm μ g) (conjForm_mem_forms hg hμ)
    have h_val : μ (inr g • φ ^ (n + 1) • x) ∈ hodgeFil 0 := by
      simpa using smul_mem_hodgeFil (toGp g) h_conj
    have h_comm : φ ^ (n + 1) * inr g = inr g * φ ^ (n + 1) :=
      ((FrobGroup.commute_phi (inr g)).pow_left (n + 1)).eq
    rwa [smul_smul, h_comm, ← smul_smul]

end PadicHodge.Lift.KummerChart.JumpLattice
