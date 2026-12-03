module

public import New.UpperBound.ProjectedPoincareIndex
public import AutomorphicTheory.AutomorphicForm.General.FreeLevelCoordinates

/-!
# Local integrality and minor norms of the projected Poincaré forms

For a given twist, the rescaled Poincaré form lies in the integral target lattice.
Coordinates obtained by evaluation at integral representatives describe that lattice.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open ProductFormula

noncomputable section

namespace New.Data

open Finset LevelPlaces.LevelForm

variable {P : Parameters} (D : Data P)

/-- Evaluation at integral representatives identifies the integral lattice at one twist. -/
lemma coordinateLattice_valueCoordAt_target (ι : PrimePadicIso) (ϑ : D.MFoldTwist)
    {r : StdClasses (levelOf (D.levelPlaces ϑ.toTameChar).placeAt (lastResidueLevel ϑ.toTameChar)) →
      Gf D.E (D.Y D.m)}
    (hr : ∀ x, DoubleCoset.mk stdRatPoints
      (levelOf (D.levelPlaces ϑ.toTameChar).placeAt (lastResidueLevel ϑ.toTameChar)) (r x) = x)
    (hr_int : ∀ x, r x ∈ integralAbove (D.Y D.m) (ι.prime : ℕ)) :
    coordinateLattice ι
        (AutomorphicForm.LevelPlaces.valueCoordAt (χ := lastLevelChar ϑ.toTameChar)
          (κ := D.columnsY) (e := D.lastEntry D.m) r) = D.targetLattice.lattice ϑ ι := by
  ext φ
  exact (coordinateLattice_mem_iff _ _ _).trans
    (AutomorphicForm.LevelPlaces.mem_integralForm_iff_norm_valueCoordAt_le_one ι hr hr_int φ).symm

variable {scale : ℂˣ} {g₀ : GInf D.E (D.signsY 0)}
  {t₀ : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ}

/-- The normalized projected lift of a vector in the local source module is integral at each
allowed twist. The scaling is the same for all twists at the prime of `ι`. -/
lemma zpow_smul_projectedPoincare_lift_mem_lattice
    (h_scale : IsSeesawScale t₀ g₀ scale) (ι : PrimePadicIso) (s : D.chosenGL) (ϑ : D.MFoldTwist)
    (hϑ : Nat.Coprime ι.prime ϑ.normQ) {φ : D.RamifiedSourceForm}
    (hφ : letI := ι.place; φ.val ∈ D.localSourceModule ι.prime) :
    ((ι.prime : ℕ) : ℂ) ^ (-D.gainExponent ι.prime) •
      D.targetLattice.lift ϑ (D.projectedPoincareAt g₀ t₀ scale s φ) ∈
        D.targetLattice.lattice ϑ ι := by
  let : PadicPlace ι.prime := ι.place
  exact D.zpow_smul_lowerChainAtLevel_projectedPoincare_mem_integralForm h_scale s ϑ.toTameChar hϑ
    fun ϑ' Ψ hΨ hQ ↦ localSourceModule_gauge (D := D) (p := ι.prime) ϑ' Ψ hΨ hQ
      φ.val hφ φ.prop

open scoped NNReal ENNReal

/-- The supremum of the local source colength norms over all embeddings at `p`. -/
def primeSourceColengthNorm (κ : PrimePadicIso → ℝ≥0∞) (p : Nat.Primes) : ℝ≥0∞ :=
  ⨆ (ι : PrimePadicIso) (_ : ι.prime = p), κ ι

/-- The additive source colength bound is `log U.toReal / log p`, where
`U = primeSourceColengthNorm κ p` is the supremum over all embeddings at `p`. -/
def primeSourceColength (κ : PrimePadicIso → ℝ≥0∞) (p : Nat.Primes) : ℝ :=
  Real.log (primeSourceColengthNorm κ p).toReal / Real.log (p : ℕ)

/-- If each local colength norm at `p` is at most `p ^ b` and their supremum is at least one,
then `primeSourceColength κ p ≤ b`, with `b = D.allowedLoss p * finrank ℂ D.SourceForm`. -/
lemma primeSourceColength_le
    (κ : PrimePadicIso → ℝ≥0∞) (p : Nat.Primes)
    (hκ : ∀ ι : PrimePadicIso, ι.prime = p →
      κ ι ≤ ENNReal.ofReal (((p : ℕ) : ℝ) ^ (D.allowedLoss p * Module.finrank ℂ D.SourceForm)))
    (h₁ : 1 ≤ primeSourceColengthNorm κ p) :
    primeSourceColength κ p ≤ D.allowedLoss p * Module.finrank ℂ D.SourceForm := by
  have hp : (1 : ℝ) < (p : ℕ) := by exact_mod_cast p.prop.one_lt
  have h_log := Real.log_pos hp
  have h_sup : primeSourceColengthNorm κ p ≤
      ENNReal.ofReal (((p : ℕ) : ℝ) ^ (D.allowedLoss p * Module.finrank ℂ D.SourceForm)) :=
    iSup_le fun ι ↦ iSup_le fun he ↦ hκ ι he
  have h_fin : primeSourceColengthNorm κ p ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top h_sup
  have h_pos : 0 < (primeSourceColengthNorm κ p).toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le h₁).ne' h_fin
  have h_real := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_sup
  rw [ENNReal.toReal_ofReal (by positivity)] at h_real
  have h_log_bound := Real.log_le_log h_pos h_real
  rw [Real.log_rpow (zero_lt_one.trans hp)] at h_log_bound
  exact (div_le_iff₀ h_log).2 h_log_bound

private lemma coordinateMinorNorm_le_pow_card_of_mem
    {V J S G : Type} [AddCommGroup V] [Module ℂ V] [Fintype J] [Fintype S] [DecidableEq S]
    (ι : PrimePadicIso) (c : V →ₗ[ℂ] J → ℂ) {y : S → V} (t : Finset G)
    {A : G → Set V} {b : ℝ≥0}
    (hA : ∀ s ∈ t, ∀ (n : ℕ) (z : Fin n → V), (∀ i, z i ∈ A s) → coordinateMinorNorm ι c z ≤ b)
    (hy : ∀ i : S, ∃ s ∈ t, y i ∈ A s) :
    coordinateMinorNorm ι c y ≤ b ^ t.card := by
  induction t using Finset.cons_induction generalizing S with
  | empty =>
    have : IsEmpty S := ⟨fun i ↦ by simpa using hy i⟩
    simp [coordinateMinorNorm, Matrix.maximalMinorNorm_of_isEmpty]
  | cons s t hs ih =>
    classical
    let inSet (i : S) : Prop := y i ∈ A s
    let f : Fin (Fintype.card { i : S // inSet i }) ≃ { i : S // inSet i } :=
      (Fintype.equivFin _).symm
    let left : { i : S // inSet i } → V := fun i ↦ y i
    let right : { i : S // ¬inSet i } → V := fun i ↦ y i
    have h_mem : coordinateMinorNorm ι c left ≤ b := by
      have h_eq := Matrix.maximalMinorNorm_submatrix_equiv ι.iso.toRingHom (coordinateMatrix c left) f
      have h_mat : (coordinateMatrix c left).submatrix f id = coordinateMatrix c (left ∘ f) := rfl
      rw [h_mat] at h_eq
      rw [coordinateMinorNorm, ← h_eq]
      exact hA s (Finset.mem_cons_self s t) _ (left ∘ f) (fun i ↦ (f i).prop)
    have h_rest : coordinateMinorNorm ι c right ≤ b ^ t.card :=
      ih (fun s' hs' ↦ hA s' (Finset.mem_cons_of_mem hs')) fun i ↦ by
        simpa [right, i.prop, inSet] using hy i
    have h_stack : Matrix.fromRows (coordinateMatrix c left) (coordinateMatrix c right) =
        (coordinateMatrix c y).submatrix (Equiv.sumCompl inSet) id := by
      ext (i | i) j <;> rfl
    rw [coordinateMinorNorm,
      ← Matrix.maximalMinorNorm_submatrix_equiv ι.iso.toRingHom (coordinateMatrix c y) (Equiv.sumCompl inSet),
      ← h_stack, Finset.card_cons, pow_succ']
    exact (Matrix.maximalMinorNorm_fromRows_le ι.iso.toRingHom _ _).trans (mul_le_mul' h_mem h_rest)

/-- For projected Poincaré forms at an allowed twist, bound the full-family minor norm
by `p` raised to the source colength bound times `t.card`, minus the integer gain times `n`.
Each translate in `t` contributes the source colength bound even if its block is empty. -/
theorem targetIndexNorm_projectedPoincare_le
    (h_scale : IsSeesawScale t₀ g₀ scale) (κ : PrimePadicIso → ℝ≥0∞) (ι : PrimePadicIso)
    (t : Finset D.chosenGL) {n : ℕ} {y : Fin n → D.TargetForm}
    (hy : ∀ i, ∃ s ∈ t, y i ∈ D.projectedPoincareAt g₀ t₀ scale s '' (D.integralRamifiedAt ι : Set _))
    (ϑ : D.MFoldTwist) (hϑ : Nat.Coprime ι.prime ϑ.normQ)
    {J Jsrc : Type} [Fintype J] [Fintype Jsrc] (c : D.targetLattice.Space ϑ →ₗ[ℂ] J → ℂ)
    (h_coord : coordinateLattice ι c = D.targetLattice.lattice ϑ ι)
    (cs : D.RamifiedSourceForm →ₗ[ℂ] Jsrc → ℂ)
    (h_source : ∀ φ : D.RamifiedSourceForm, φ ∈ coordinateLattice ι cs →
      letI := ι.place; φ.val ∈ D.localSourceModule ι.prime)
    (hκ : colengthNorm ι cs (D.integralRamifiedAt ι) ≤ κ ι)
    (hκ_fin : primeSourceColengthNorm κ ι.prime ≠ ⊤) :
    (D.targetIndexNorm ι ϑ c y : ℝ) ≤
      ((ι.prime : ℕ) : ℝ) ^
        (t.card * primeSourceColength κ ι.prime - n * (D.gainExponent ι.prime : ℝ)) := by
  let : PadicPlace ι.prime := ι.place
  let p : ℕ := ι.prime
  let g := D.gainExponent p
  let a : ℂ := (p : ℂ) ^ (-g)
  let L := D.targetLattice.lift ϑ
  let B := primeSourceColengthNorm κ ι.prime
  have hκ_sup : κ ι ≤ B :=
    le_iSup_of_le ι (le_iSup_of_le rfl le_rfl)
  have hB : 1 ≤ B :=
    (one_le_colengthNorm ι cs (D.integralRamifiedAt ι)).trans (hκ.trans hκ_sup)
  have h_real : 1 ≤ B.toReal := by simpa using ENNReal.toReal_mono hκ_fin hB
  have hp : 0 < (p : ℝ) := by exact_mod_cast ι.prime.prop.pos
  have h_log : Real.log (p : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast ι.prime.prop.one_lt)).ne'
  let f (s : D.chosenGL) : D.RamifiedSourceForm →ₗ[ℂ] D.targetLattice.Space ϑ :=
    a • (L ∘ₗ D.projectedPoincareAt g₀ t₀ scale s)
  let images (s : D.chosenGL) : Set (D.targetLattice.Space ϑ) :=
    f s '' (D.integralRamifiedAt ι : Set D.RamifiedSourceForm)
  have h_norm :
      coordinateMinorNorm ι c (fun i ↦ a • L (y i)) ≤ B.toNNReal ^ t.card := by
    apply coordinateMinorNorm_le_pow_card_of_mem ι c t (A := images)
    · intro s _ k z hz
      choose x hx h_eq using hz
      have hz_eq : z = f s ∘ x := funext fun i ↦ (h_eq i).symm
      have h_map := coordinateAllMinorNorm_map_le ι (c := cs) (c' := c) (f s) ⊤
        (fun φ _ hφ ↦ by
          rw [h_coord]
          exact D.zpow_smul_projectedPoincare_lift_mem_lattice h_scale ι s ϑ hϑ (h_source φ hφ))
        x (fun _ ↦ Submodule.mem_top)
      have h_bound := (coordinateAllMinorNorm_le_colengthNorm ι cs
        (D.integralRamifiedAt ι) (fun i ↦ ⟨x i, hx i⟩)).trans (hκ.trans hκ_sup)
      have h_bound' : coordinateAllMinorNorm ι cs x ≤ B.toNNReal := by
        rwa [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hκ_fin]
      rw [hz_eq]
      exact (Matrix.maximalMinorNorm_le_allMinorNorm _ _).trans (h_map.trans h_bound')
    · intro i
      obtain ⟨s, hs, φ, hφ, h_eq⟩ := hy i
      exact ⟨s, hs, φ, hφ, congrArg (fun v ↦ a • L v) h_eq⟩
  have h_mat : coordinateMatrix c (fun i ↦ a • L (y i)) =
      a • coordinateMatrix (c.comp L) y := by
    ext i j
    simp [coordinateMatrix]
  have h_scale_norm : ‖ι.iso a‖ = (p : ℝ) ^ (g : ℝ) := by
    rw [← ι.norm_place, Real.rpow_intCast]
    simp [a, p, norm_p_eq_inv]
  have h_norm_real : ((p : ℝ) ^ (g : ℝ)) ^ n * (D.targetIndexNorm ι ϑ c y : ℝ) ≤
      B.toReal ^ t.card := by
    unfold coordinateMinorNorm at h_norm
    rw [h_mat, Matrix.maximalMinorNorm_smul, Fintype.card_fin] at h_norm
    have h' := NNReal.coe_le_coe.mpr h_norm
    simpa only [NNReal.coe_mul, NNReal.coe_pow, coe_nnnorm,
      RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, h_scale_norm,
      ENNReal.coe_toNNReal_eq_toReal, targetIndexNorm, coordinateMinorNorm] using h'
  have h_log_eq : (p : ℝ) ^ primeSourceColength κ ι.prime = B.toReal := by
    rw [primeSourceColength, Real.rpow_def_of_pos hp, mul_comm (Real.log (p : ℝ)),
      div_mul_cancel₀ _ h_log,
      Real.exp_log (zero_lt_one.trans_le h_real)]
  rw [Real.rpow_sub hp, mul_comm (t.card : ℝ), Real.rpow_mul_natCast hp.le, h_log_eq,
    mul_comm (n : ℝ), Real.rpow_mul_natCast hp.le]
  exact (le_div_iff₀ (by positivity)).2 (by simpa only [mul_comm] using h_norm_real)

end New.Data

end
