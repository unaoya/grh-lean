module

public import KeyTheorems.PoincareMap.LocalDensities.Places.WeightedCorrelationIntegrals
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorBesselSubgroups
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorConvolutions
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorGroupConjugation
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorGroups
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorHeisenbergMeasures
public import KeyTheorems.PoincareMap.DiscreteSeries.Bruhat.FloorMeasures

/-!
# Squared correlations cut to the position ball

The cut square is the squared partial correlation on pairs in the
position ball. The Heisenberg measure at one floor and the convolution
of the remaining floor measures control its integral.

## Relation to the literature

Source: new. Part of the proof of the Poincaré map estimate, shown for this proof.
-/

open Analysis MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section

open PoincareMap

noncomputable section

namespace PoincareMap.Floors
open MatrixAlgebra.Floors

open Matrix MeasureTheory Measure ENNReal Fintype FloorGroups ComplexConjugate InnerProductSpace
  PlaceData Finset Function RCLike Place

variable {A : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {𝔰 : Shape} {j : ℕ}
  {T : 𝔰.Form A} [IsHermitianUnit T.splitGram] {F : PlaceData ι T m} {p q : ℕ → Aˣ}
  {I : Type} [Fintype I] {W : T.G → EuclideanSpace ℂ I} {x : T.G} (Γ Γ' : Gauge F)


/-- For a pairing kernel `k`, the modulus of the correlation `F.partialCorrelation (l + 1) k` above
floor `l` does not change when its second point is multiplied on the left by an element `n` of
`unipotentBelow l`, the unipotent group of the first `l` floors. -/
lemma PlaceData.IsPairingKernel.enorm_partialCorrelation_mul_of_mem_unipotentBelow
    {k : T.G → T.G → ℂ} {d n : T.G} {l : ℕ}
    (hK : F.IsPairingKernel j k d) (hn : n ∈ unipotentBelow l) (g y : T.G) :
    ‖F.partialCorrelation (l + 1) k g (n * y)‖ₑ = ‖F.partialCorrelation (l + 1) k g y‖ₑ := by
  -- The two correlations differ by a value of `ψ`, which has modulus `1`.
  have h_law : F.partialCorrelation (l + 1) k (1 * g) (n * y) =
      ψ (F.levelUnit⁻¹.val * (simpleRootSum (d * n * d⁻¹) - simpleRootSum 1)) *
        F.partialCorrelation (l + 1) k g y :=
    hK.equivariance (one_mem _) hn g y
  rw [one_mul] at h_law
  simp [h_law, ← ofReal_norm]

/-- The measure of the `ν` in the unipotent group of the first `l` floors for which `g⁻¹ ν y` lies
in the position ball. -/
def Gauge.closeMass (l : ℕ) (g y : T.G) : ℝ≥0∞ :=
  ∫⁻ ν : T.G, Γ.positionsOfSize.indicator 1 (g⁻¹ * (ν * y)) ∂ascConv heisenbergMeasure l

/-- The squared modulus of the correlation above floor `l`, cut to the pairs `(g, y)` for which the
positions `g⁻¹ ν y` in the position ball have positive measure: `∞ * m` is `0` for `m = 0` and `∞`
otherwise, so the minimum is `0` or the square. Such a `y` lies in `Γ.closeBelow l g`; the cut takes
the place of the indicator of that set because it is measurable in the pair. -/
def Gauge.cutSquare (k : T.G → T.G → ℂ) (l : ℕ) (g y : T.G) : ℝ≥0∞ :=
  (∞ * Γ.closeMass l g y) ⊓ ‖F.partialCorrelation (l + 1) k g y‖ₑ ^ 2

/-- The cost of one step up from floor `l`: `Γ.positionFloorIntegralBound l` below the top floor, and `1` on the top
floor, where only the group H is left, of mass at most `1` on near points. -/
def Gauge.climbConst (l : ℕ) : ℝ≥0∞ := if l < 𝔰.ϱ then Γ.positionFloorIntegralBound l else 1

/-- If translating the Haar measure of the unipotent group of the first `l` floors by `σ` on the
left is the same as translating it by `t` on the right, then moving `g`, `y` to `σ g`, `t y` does
not change the mass of the position ball. -/
lemma Gauge.closeMass_mul_mul {l : ℕ} {g y σ t : T.G}
    (h : dirac σ ∗ₘ ascConv heisenbergMeasure l = ascConv heisenbergMeasure l ∗ₘ dirac t) :
    Γ.closeMass l (σ * g) (t * y) = Γ.closeMass l g y := by
  -- Substitute `ν ↦ σ⁻¹ ν t` in the integral on the right.
  have h_subst : Γ.closeMass l g y =
      ∫⁻ ν : T.G, Γ.positionsOfSize.indicator 1 (g⁻¹ * (σ⁻¹ * ν * t * y))
        ∂ascConv heisenbergMeasure l :=
    lintegral_eq_of_dirac_mconv_eq h
  rw [h_subst]
  simp [closeMass, mul_assoc]

/-- For a pairing kernel `k`, the cut square of floor `l` is jointly measurable in its two
points. -/
@[fun_prop]
lemma Gauge.measurable_cutSquare {k : T.G → T.G → ℂ} {d : T.G} (hK : F.IsPairingKernel j k d)
    (l : ℕ) : Measurable ↿(Γ.cutSquare k l) := by
  have hB : MeasurableSet Γ.positionsOfSize := Γ.measurableSet_positionsOfSize
  unfold cutSquare closeMass
  fun_prop

/-- The two factors and lift associated to the specified translate of the near point. -/
lemma Gauge.centre_of_nearTranslate_spec (Γ : Gauge F) (a : Fin 𝔰.ϱ) {g y n₀ ν₀ : T.G}
    {ξ : T.G} (hξ : ξ ∈ partialUnitriangularGroup (a + 1)) (h_box : ξ * g ∈ F.boxSet)
    (hn₀ : n₀ ∈ floorUnipotent a) (hν₀ : ν₀ ∈ unipotentBelow a)
    (hy₀ : g⁻¹ * (ν₀ * (n₀ * y)) ∈ Γ.positionsOfSize) :
    let t := (floorFactors a ξ).1
    let ν := (floorFactors a ξ).2
    t ∈ partialUnitriangularGroup (a + 1) ⊓ floorGroup a ∧ ν ∈ unipotentBelow (a + 1) ∧
      Γ.HasMatrixSize 1 (t * ν * g).val.val ∧
      ∀ n ∈ floorUnipotent a, n * y ∈ Γ.closeBelow a g → ∃ v : 𝔰.BesselIndex → A,
        CongrBelow a (((t * n₀ * (t * n)⁻¹).val.val - 1) *ᵥ Pi.single (eStar a) 1) v ∧
        F.levelUnit⁻¹.val • v ∈ Γ.vecsOfSize 17 := by
  let t := (floorFactors a ξ).1
  let ν := (floorFactors a ξ).2
  obtain ⟨ht, hν, h_eq⟩ := floorFactors_spec (partialUnitriangularGroup_anti a.val.le_succ hξ)
  rw [h_eq] at h_box
  have ht_mem : t ∈ partialUnitriangularGroup (a + 1) ⊓ floorGroup a :=
    ⟨(mul_mem_cancel_right (unipotentBelow_le_partialUnitriangularGroup hν)).1 (h_eq ▸ hξ), ht⟩
  have hν_succ : ν ∈ unipotentBelow (a + 1) := by grind
  refine ⟨ht_mem, hν_succ, Γ.hasMatrixSize_boxSet h_box, ?_⟩
  rintro n hn ⟨μ, hμ, hy⟩
  -- Put `δ = n n₀⁻¹`; the translating element is `t δ t⁻¹`.
  let δ : T.G := n * n₀⁻¹
  have hδ : δ ∈ floorUnipotent a := mul_mem hn (inv_mem hn₀)
  have h_move : t * n * (t * n₀)⁻¹ ∈ floorUnipotent a := by
    let s := (splitFloorStep a t).1
    let r := (splitFloorStep a t).2
    obtain ⟨hs, hr, htr⟩ := splitFloorStep_spec ht_mem
    have h_inner : r * δ * r⁻¹ ∈ floorUnipotent a := mul_mem (mul_mem hr hδ) (inv_mem hr)
    have h_outer : s * (r * δ * r⁻¹) * s⁻¹ ∈ floorUnipotent a :=
      conj_mem_floorUnipotent h_inner s hs
    have h_eq : t * n * (t * n₀)⁻¹ = s * (r * δ * r⁻¹) * s⁻¹ := by
      calc
        _ = t * δ * t⁻¹ := by simp [δ, mul_assoc]
        _ = (s * r) * δ * (s * r)⁻¹ := congrArg (fun v : T.G ↦ v * δ * v⁻¹) htr
        _ = _ := by simp [mul_assoc]
    exact h_eq.symm ▸ h_outer
  -- The translate is `t δ ν ν₀ n₀ y`, and `κ = t ν μ δ (ν ν₀)⁻¹ δ⁻¹ t⁻¹` moves it to `t ν μ n y`.
  let κ : T.G := t * (ν * μ * (δ * (ν * ν₀)⁻¹ * δ⁻¹)) * t⁻¹
  have h_conj : δ * (ν * ν₀)⁻¹ * δ⁻¹ ∈ unipotentBelow a :=
    conj_mem_unipotentBelow hδ.1 (inv_mem (mul_mem hν hν₀))
  have hκ : κ ∈ unipotentBelow a := conj_mem_unipotentBelow ht (mul_mem (mul_mem hν hμ) h_conj)
  let n₁ : T.G := t * n * (t * n₀)⁻¹
  let y₁ : T.G := t * ν * (ν₀ * (n₀ * y))
  have h_pos : (t * ν * g)⁻¹ * (κ * (n₁ * y₁)) ∈ Γ.positionsOfSize := by
    simpa [κ, δ, n₁, y₁, mul_assoc] using hy
  have h_start : (t * ν * g)⁻¹ * y₁ ∈ Γ.positionsOfSize := by
    simpa [y₁, mul_assoc] using hy₀
  have h_lift := Γ.closeBelowLift_spec a h_box h_start h_move hκ h_pos
  dsimp only at h_lift
  refine ⟨closeBelowLift a n₁ κ, ?_⟩
  simpa only [n₁, _root_.mul_inv_rev, inv_inv] using h_lift

-- Keeps definitional checks from unfolding the finite sums.
/-- One floor up. Let `Γ` be a gauge (size bounds for the place data `F`), `k` a pairing kernel for
`F` whose twist `d` commutes with G^(j) = `floorGroup j`, and `j ≤ l ≤ ϱ`. The cut square
`Γ.cutSquare k l g y` is the squared modulus of the correlation `k` above floor `l`. It is set to
zero where the positions of `(g, y)` in the position ball have measure zero. Its integral over `n`
against `heisenbergMeasure l`, taken at `(g, n * y)`, is at most the step cost `Γ.climbConst l`
times the integral of `Γ.cutSquare k (l + 1)` at `(σ * g, σ * y)` against `F.floorMeasure (l + 1)`.
Below the top floor this is Parseval's formula; on the top floor it is Cauchy–Schwarz on
H = `T.besselH`. -/
lemma Gauge.lintegral_cutSquare_le (Γ : Gauge F) {k : T.G → T.G → ℂ} {d : T.G} {l : ℕ}
    (hK : F.IsPairingKernel j k d) (hjl : j ≤ l) (hl : l ≤ 𝔰.ϱ) (g y : T.G) :
    ∫⁻ n : T.G, Γ.cutSquare k l g (n * y) ∂heisenbergMeasure l ≤
      Γ.climbConst l *
        ∫⁻ σ : T.G, Γ.cutSquare k (l + 1) (σ * g) (σ * y) ∂F.floorMeasure (l + 1) := by
  have h_positions : MeasurableSet Γ.positionsOfSize := Γ.measurableSet_positionsOfSize
  by_cases h_closeMass : Γ.closeMass (l + 1) g y = 0
  · -- Then `Γ.closeMass l g (n * y) = 0` for almost every `n`, since the measure of the
    -- unipotent group of the first `l + 1` floors is that of the first `l` floors convolved with
    -- `heisenbergMeasure l`.
    have h_meas : Measurable fun n : T.G ↦ Γ.closeMass l g (n * y) := by
      unfold closeMass
      fun_prop
    have h_zero : ∫⁻ n : T.G, Γ.closeMass l g (n * y) ∂heisenbergMeasure l = 0 := by
      simpa (disch := fun_prop) [closeMass, ascConv, lintegral_mconv_symm, mul_assoc]
        using h_closeMass
    calc ∫⁻ n : T.G, Γ.cutSquare k l g (n * y) ∂heisenbergMeasure l
        ≤ ∫⁻ n : T.G, ∞ * Γ.closeMass l g (n * y) ∂heisenbergMeasure l :=
          lintegral_mono fun n ↦ inf_le_left
      _ = 0 := by rw [lintegral_const_mul _ h_meas, h_zero, mul_zero]
      _ ≤ _ := zero_le
  -- Otherwise the truncation on the right does nothing: by `closeMass_mul_mul` the mass of the
  -- position ball is the same at `σ g`, `σ y`.
  suffices h_uncut :
      ∫⁻ n : T.G, (∞ * Γ.closeMass l g (n * y)) ⊓ ‖F.partialCorrelation (l + 1) k g (n * y)‖ₑ ^ 2
          ∂heisenbergMeasure l ≤
        Γ.climbConst l * ∫⁻ σ : T.G, ‖F.partialCorrelation (l + 1 + 1) k (σ * g) (σ * y)‖ₑ ^ 2
          ∂F.floorMeasure (l + 1) by
    simpa +contextual only [cutSquare, Γ.closeMass_mul_mul
      (ascConv_heisenbergMeasure_dirac_comm _ _),
      top_mul h_closeMass, top_inf_eq] using h_uncut
  unfold climbConst
  split_ifs with hlϱ
  · -- Below the top floor this is Parseval, `Gauge.parseval_heisenbergMeasure_le`, at the
    -- frequency `F.levelUnit⁻¹`; on `floorUnipotent l` the function `Γ.cutSquare k l g (· * y)`
    -- vanishes off the set `S`.
    let a : Fin 𝔰.ϱ := ⟨l, hlϱ⟩
    let S : Set T.G :=
      {n ∈ floorUnipotent l | n * y ∈ Γ.closeBelow l g ∧ F.IsNear (l + 1) g}
    have h_twist (s : T.G) (hs : s ∈ floorUnipotent l) :
        F.levelUnit⁻¹.val * (simpleRootSum (d * s * d⁻¹) - simpleRootSum (s ^ 0)) =
          F.levelUnit⁻¹.val * simpleRootSum s := by
      simp [hK.conj_eq_self _ (floorGroup_anti hjl hs.1), simpleRootSum_eq_zero_of_mem_besselH]
    have h_supp (n : T.G) (hn : n ∈ floorUnipotent l) (h_ne : Γ.cutSquare k l g (n * y) ≠ 0) :
        n ∈ S := by
      obtain ⟨h_mass, h_up⟩ : Γ.closeMass l g (n * y) ≠ 0 ∧
          F.partialCorrelation (l + 1) k g (n * y) ≠ 0 := by
        simpa [cutSquare] using h_ne
      obtain ⟨ν, hν, h_pos⟩ : ∃ ν ∈ unipotentBelow l,
          Γ.positionsOfSize.indicator (1 : T.G → ℝ≥0∞) (g⁻¹ * (ν * (n * y))) ≠ 0 :=
        exists_ne_zero_of_ae ae_ascConv_mem_unipotentBelow h_mass
      exact ⟨hn, ⟨ν, hν, Set.mem_of_indicator_ne_zero h_pos⟩,
        hK.isNear_of_partialCorrelation_ne_zero h_up⟩
    have h_centre : ∀ n₀ ∈ S, ∃ t ∈ partialUnitriangularGroup (a + 1) ⊓ floorGroup a,
        ∃ ν ∈ unipotentBelow (a + 1), Γ.HasMatrixSize 1 (t * ν * g).val.val ∧
          ∀ n ∈ S, ∃ v : 𝔰.BesselIndex → A,
            CongrBelow a (((t * n₀ * (t * n)⁻¹).val.val - 1) *ᵥ Pi.single (eStar a) 1) v ∧
            F.levelUnit⁻¹.val • v ∈ Γ.vecsOfSize 17 := by
      rintro n₀ ⟨hn₀, ⟨ν₀, hν₀, hy₀⟩, h_near⟩
      obtain ⟨ξ, hξ, h_box⟩ := h_near
      let t := (floorFactors a ξ).1
      let ν := (floorFactors a ξ).2
      obtain ⟨ht, hν, h_size, h_lift⟩ := Γ.centre_of_nearTranslate_spec a hξ h_box hn₀ hν₀ hy₀
      exact ⟨t, ht, ν, hν, h_size, fun n ⟨hn, h_close, _⟩ ↦ h_lift n hn h_close⟩
    refine (Γ.parseval_heisenbergMeasure_le a (ξ := F.levelUnit⁻¹) (u := F.levelUnit) (ε := 0)
      (C := 1)
      (hK.mono (hjl.trans l.le_succ)) g y h_twist
      (fun n hn h_ne ↦ ⟨h_supp n hn h_ne, by simp [a, cutSquare]⟩) h_centre).trans ?_
    -- The constant of Parseval's inequality is `Γ.positionFloorIntegralBound l`.
    have h_freq : P.modulus (F.levelUnit⁻¹.val * F.levelUnit.val) = 1 := by simp
    have h_exp : 100 * 𝔰.n * (1 + 17 + 31) = 4900 * 𝔰.n := by ring
    rw [h_freq, h_exp, div_one, one_mul, positionFloorIntegralBound]
    exact le_of_eq (by ring)
  · -- On the top floor `heisenbergMeasure l` is the unit mass, and Cauchy–Schwarz costs the
    -- constant 1.
    have hl_top : l = 𝔰.ϱ := by lia
    obtain ⟨-, -, h_mass⟩ := F.measureH_mem_and_invariant_and_le_one
    have h_vol : F.FloorMassLe (l + 1) 1 1 := fun g' ↦ by
      have h_le : F.measureH {h : T.G | ∃ u ∈ besselU, u * (h * g') ∈ F.boxSet} ≤ 1 := h_mass g'
      -- Without `Subtype.exists` both sets keep the same form.
      simpa [IsNear, hl_top, -Subtype.exists] using h_le
    grw [heisenbergMeasure_eq_dirac_one (by lia),
      ← hK.floorCorrelationL1Norm_sq_le_of_floorMassLe_one h_vol, ← hK.enorm_partialCorrelation_le]
    simp

/-- Convolve the measure on the top floor with the Heisenberg measures of the indicated floors. -/
def PlaceData.cutSquareTailMeasure (F : PlaceData ι T m) : ℕ → ℕ → Measure T.G
  | _, 0 => F.quotientMeasureFrom 0
  | l, n + 1 => heisenbergMeasure l ∗ₘ F.cutSquareTailMeasure (l + 1) n

instance (l n : ℕ) :
    SFinite (F.cutSquareTailMeasure l n) := by
  induction n generalizing l with
  | zero => exact inferInstanceAs (SFinite (F.quotientMeasureFrom 0))
  | succ n ih =>
    rw [PlaceData.cutSquareTailMeasure]
    have := ih (l + 1)
    infer_instance

/-- The measure left after the Heisenberg measures below floor `l` have been factored out. -/
def PlaceData.cutSquareQuotientMeasure (F : PlaceData ι T m) (l : ℕ) : Measure T.G :=
  F.cutSquareTailMeasure l (𝔰.ϱ + 1 - l)

/-- All floors above `l`. Let `k` be a pairing kernel at floor `j` and `j ≤ l ≤ ϱ + 1`. The Haar
measure `F.groupMeasure` factors as the convolution of `ascConv heisenbergMeasure l`, the measure of
the unipotent group of the first `l` floors, with an s-finite measure `ρ`; and the integral of the
cut square against `ρ` and the floors up to `l`, times the costs of the floors below `l`, is at most
the product of all costs times the squared L² norm of the kernel.

The factorization is a form of Weil's quotient integral formula for the unipotent group of the
first `l` floors, with an s-finite measure `ρ` on the group in place of the invariant measure on
cosets. -/
lemma Gauge.cutSquareQuotientMeasure_spec (Γ : Gauge F) [F.groupMeasure.IsHaarMeasure]
    {k : T.G → T.G → ℂ} {d : T.G} {l : ℕ} (hK : F.IsPairingKernel j k d) (hjl : j ≤ l)
    (hl : l ≤ 𝔰.ϱ + 1) :
    let ρ := F.cutSquareQuotientMeasure l
    F.groupMeasure = ascConv heisenbergMeasure l ∗ₘ ρ ∧
      (∏ a ∈ range l, Γ.climbConst a) *
          ∫⁻ g : T.G, ∫⁻ y : T.G, Γ.cutSquare k l g y ∂ρ ∂descConv F.floorMeasure 0 (l + 1) ≤
        (∏ a ∈ range 𝔰.ϱ, Γ.positionFloorIntegralBound a) *
          ∫⁻ g : T.G, ∫⁻ y : T.G, ‖k g y‖ₑ ^ 2 ∂F.quotientMeasureFrom 0 ∂F.quotientMeasureFrom
            0 := by
  have h_meas (l : ℕ) : Measurable ↿(Γ.cutSquare k l) := Γ.measurable_cutSquare hK l
  induction hl using Nat.decreasingInduction with
  | self =>
    simp only [PlaceData.cutSquareQuotientMeasure, Nat.sub_self, PlaceData.cutSquareTailMeasure]
    refine ⟨by simp [partialGroupMeasure_zero_eq, ascConv], ?_⟩
    -- Above the top floor the kernel is not averaged and there is no cost.
    gcongr ?_ * ∫⁻ g, ∫⁻ y, ?_ ∂_ ∂_
    · simp [climbConst, prod_range, Fin.prod_univ_castSucc]
    · simp [cutSquare, partialCorrelation, descConv]
  | of_succ l hl ih =>
    -- By induction there is such a measure `ρ` for `l + 1`.
    let ρ := F.cutSquareQuotientMeasure (l + 1)
    have hρ : SFinite ρ := inferInstanceAs (SFinite (F.cutSquareTailMeasure _ _))
    obtain ⟨h_factor_succ, h_mass⟩ := ih (by lia)
    have h_quotient : F.cutSquareQuotientMeasure l = heisenbergMeasure l ∗ₘ ρ := by
      simp only [ρ, PlaceData.cutSquareQuotientMeasure]
      rw [show 𝔰.ϱ + 1 - l = 𝔰.ϱ + 1 - (l + 1) + 1 by omega]
      rfl
    simp only [h_quotient]
    have h_factor : F.groupMeasure = ascConv heisenbergMeasure l ∗ₘ (heisenbergMeasure l ∗ₘ ρ) := by
      rw [h_factor_succ, ascConv, mconv_assoc]
    refine ⟨h_factor, le_trans ?_ h_mass⟩
    grw [prod_range_succ, mul_assoc, descConv_succ (l + 1), lintegral_mconv_symm (by fun_prop),
      ← lintegral_const_mul (Γ.climbConst l) (by fun_prop)]
    gcongr with g
    -- `Γ.cutSquare k (l + 1) g'` is left invariant under `unipotentBelow (l + 1)`, so
    -- `lintegral_mul_left_eq_of_factor` lets `y` move by `σ`.
    have h_shift (σ : T.G) (hσ : σ ∈ floorGroup (l + 1)) :
        ∫⁻ y, Γ.cutSquare k (l + 1) (σ * g) (σ * y) ∂ρ =
          ∫⁻ y, Γ.cutSquare k (l + 1) (σ * g) y ∂ρ := by
      refine lintegral_mul_left_eq_of_factor h_factor_succ ae_ascConv_mem_unipotentBelow
        (fun ν hν ↦ (ascConv_heisenbergMeasure_invariant hν).1)
        (ascConv_heisenbergMeasure_dirac_comm _ hσ) (by fun_prop) fun ν hν y ↦ ?_
      have h_closeMass :
          Γ.closeMass (l + 1) (σ * g) (ν * y) = Γ.closeMass (l + 1) (σ * g) y := by
        simpa using Γ.closeMass_mul_mul (σ := 1) (g := σ * g) (y := y)
          (by simp [ascConv_heisenbergMeasure_invariant hν])
      simp [cutSquare, h_closeMass, hK.enorm_partialCorrelation_mul_of_mem_unipotentBelow hν]
    -- Apply `lintegral_cutSquare_le` for each `y`, swap the integrals and undo the shift.
    calc ∫⁻ y, Γ.cutSquare k l g y ∂heisenbergMeasure l ∗ₘ ρ
        = ∫⁻ y, ∫⁻ n, Γ.cutSquare k l g (n * y) ∂heisenbergMeasure l ∂ρ :=
          lintegral_mconv_symm (by fun_prop)
      _ ≤ ∫⁻ y, Γ.climbConst l *
            ∫⁻ σ, Γ.cutSquare k (l + 1) (σ * g) (σ * y) ∂F.floorMeasure (l + 1) ∂ρ :=
          lintegral_mono fun y ↦ Γ.lintegral_cutSquare_le hK hjl hl.le_pred g y
      _ = Γ.climbConst l *
            ∫⁻ σ, ∫⁻ y, Γ.cutSquare k (l + 1) (σ * g) (σ * y) ∂ρ ∂F.floorMeasure (l + 1) := by
          rw [lintegral_const_mul _ (by fun_prop), lintegral_lintegral_swap (by fun_prop)]
      _ = Γ.climbConst l *
            ∫⁻ σ, ∫⁻ y, Γ.cutSquare k (l + 1) (σ * g) y ∂ρ ∂F.floorMeasure (l + 1) := by
          rw [lintegral_floorMeasure_congr rfl h_shift]

end PoincareMap.Floors

end
