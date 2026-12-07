module

public import GaloisRepresentations.PadicHodge.PeriodRings.CrystallineDivisibility
public import GaloisRepresentations.PadicHodge.PeriodRings.PeriodRingDomains
public import GaloisRepresentations.PadicHodge.PeriodRings.AinfAdicCompleteness
public import GaloisRepresentations.PadicHodge.Crystalline.HodgeTateJumps
public import GaloisRepresentations.PadicHodge.CrystallineRegularity.Regularity
public import GaloisRepresentations.PadicHodge.Kisin.KisinExponentDivisibility
public import GaloisRepresentations.PadicHodge.Kisin.PeriodMatrixBasis

open Analysis ClassField Existence FormalSeries MatrixAlgebra NumberFields PadicHodge

@[expose] public section

/-!
## Period matrices of crystalline lattices with bounded jumps

`ρ` is a representation of `Γ` on a free `ℤ_p`-module with basis `e` (matrices
`PadicHodge.Period.repMatrix ρ e g`), `𝒥.toGp` maps `Γ` onto an open subgroup of `Gal(ℚ̄_p/ℚ_p)`, and `c`
is a chart for it (`hc : IsChartOf c 𝒥.toGp`). Here `Bmax = BPlus [1/μ]`, `BdRPlus ⊂ BdR` with
`t = tUnit`, `hodgeMatrix P k = P diag (t ^ k i)`, `hodgeFil s` is the filtration `t ^ s BdRPlus`,
and the prime `p` is fixed by the instance `[ThePrime p]`.
-/

namespace PadicHodge.Lift.Chart
open ClassField.Lift NumberFields.Lift

open Period Module Function Algebra Matrix RingHom BdRPlus algebraMap Basis

variable {p : ℕ} [ThePrime p] {T Γ ι : Type} [AddCommGroup T] [Module ℤ_[p] T] [Group Γ] [Fintype ι]
  [DecidableEq ι] [𝒥 : OverGp Γ p] {ρ : Representation ℤ_[p] Γ T} (a b : ℕ) {c : Chart}

open ClassField.Period NumberFields.Period PadicHodge.Period in
/-- The columns of `M` are the coordinates, in the basis `e`, of vectors of `B ⊗ T` fixed by `Γ`:
`ρ(g) * g M = M`, where `ρ(g)` is the matrix of `ρ g` in `e` and `g` acts on entries through
`toGp`. -/
def _root_.PadicHodge.Period.HasInvariantColumns (ρ : Representation ℤ_[p] Γ T) (e : Basis ι ℤ_[p] T)
    {B : Type} [CommRing B] [Algebra ℤ_[p] B] [SMul (Gp p) B] (M : Matrix ι ι B) : Prop :=
  ∀ g : Γ, (repMatrix ρ e g).map (algebraMap ℤ_[p] B) * M.map (toGp g • ·) = M

/-- `U` over `BPlus` is the period matrix of `ρ` in the basis `e` made from the matrix `M` over
`Bmax` with invariant columns by the factor `(E τ) ^ a`. Here `v` is the unit `μ / (E τ)`. Its
height is `a + b` and its Frobenius factor is `v ^ a`. -/
structure IsPeriodMatrixOf (ρ : Representation ℤ_[p] Γ T) (a b : ℕ) (c : Chart)
    (e : Basis ι ℤ_[p] T) (M : Matrix ι ι Bmax) (U : Matrix ι ι BPlus) (v : Ainfˣ) : Prop where
  /-- The columns of `M` are invariant vectors. -/
  hasInvariantColumns : HasInvariantColumns ρ e M
  /-- The unit `v` is `μ / (E τ)`. -/
  E_mul_tau_mul : c.E * tau * v.val = mu
  /-- `U` is a period matrix of height `a + b` with Frobenius factor `v ^ a`. -/
  isPeriodMatrix : c.IsPeriodMatrix U (a + b) (v ^ a)
  /-- `U = (E τ) ^ a M` over `Bmax`. -/
  map_eq_smul : U.map (algebraMap BPlus Bmax) = (c.E * tau) ^ a • M

open ClassField.Period NumberFields.Period PadicHodge.Period in
/-- The action of an element of `FrobGal` on matrices over `Bmax`, entry by entry; `(.ofAdd n, 1)`
acts as `φ ^ n` and `(1, g)` as `g` in `Gal(ℚ̄_p/ℚ_p)`. -/
noncomputable abbrev _root_.PadicHodge.Period.matrixAction (m : FrobGal) :
    Matrix ι ι Bmax →+* Matrix ι ι Bmax :=
  (MulSemiringAction.toRingHom FrobGal Bmax m).mapMatrix

open ClassField.Period NumberFields.Period PadicHodge.Period in
/-- The twist `φ ^ n M` of an invertible matrix over `Bmax` by a power of Frobenius. -/
noncomputable abbrev _root_.PadicHodge.Period.frobTwist (n : ℕ) (M : GL ι Bmax) : GL ι Bmax :=
  Units.map (matrixAction (.ofAdd n, 1)).toMonoidHom M

open ClassField.Period NumberFields.Period PadicHodge.Period PadicHodge.Period.IsCrystalline in
/-- A crystalline `ρ` (`Bmax ⊗ T` has a `Bmax`-basis of `Γ`-invariant vectors) has an invertible
matrix over `Bmax` with invariant columns. -/
lemma _root_.PadicHodge.Period.IsCrystalline.exists_hasInvariantColumns (h : IsCrystalline ρ)
    (e : Basis ι ℤ_[p] T) : ∃ M : GL ι Bmax, HasInvariantColumns ρ e M.val := by
  -- `M` holds the coordinates, in the basis `e`, of a basis of invariant vectors.
  obtain ⟨s, u, hu⟩ := h.exists_basis le_top
  let u' : Basis ι Bmax (TensorProduct ℤ_[p] Bmax T) := u.reindex (u.indexEquiv (e.baseChange Bmax))
  have hu' (g : Γ) (i : ι) : tensorAction Bmax (toGp g) (ρ g) (u' i) = u' i := by
    simpa [u'] using hu _ g
  let : Invertible ((e.baseChange Bmax).toMatrix u') := (e.baseChange Bmax).invertibleToMatrix u'
  exact ⟨unitOfInvertible ((e.baseChange Bmax).toMatrix u'), fun g ↦ ext_col fun i ↦
    (equivFun_tensorAction ρ e g (u' i)).symm.trans
      (congrArg (e.baseChange Bmax).equivFun (hu' g i))⟩

section InvariantColumns

variable {e : Basis ι ℤ_[p] T}

open ClassField.Period NumberFields.Period PadicHodge.Period PadicHodge.Period.HasInvariantColumns in
/-- Frobenius commutes with the Galois action, so `φ ^ n M` has invariant columns if `M` has. -/
lemma _root_.PadicHodge.Period.HasInvariantColumns.frobTwist {M : GL ι Bmax}
    (hM : HasInvariantColumns ρ e M.val) (n : ℕ) :
    HasInvariantColumns ρ e (frobTwist n M).val := by
  intro g
  have h_inv : (repMatrix ρ e g).map (↑) * matrixAction (1, toGp g) M.val = M.val := hM g
  show (repMatrix ρ e g).map (↑) * matrixAction (1, toGp g) (Period.frobTwist n M).val =
    (Period.frobTwist n M).val
  refine .trans ?_ (congrArg (matrixAction (.ofAdd n, 1)) h_inv)
  simp [comp_def, smul_smul]

open ClassField.Period NumberFields.Period PadicHodge.Period PadicHodge.Period.HasInvariantColumns in
/-- An invertible matrix `M` over `Bmax` with invariant columns has a Hodge frame
`M Y = W diag (t ^ k i)` with `Y` fixed by `Γ`, and this product has invariant columns. -/
lemma _root_.PadicHodge.Period.HasInvariantColumns.exists_hodge_frame {M : GL ι Bmax}
    (hM : HasInvariantColumns ρ e M.val) :
    ∃ (Y : SpecialLinearGroup ι (PadicAlgCl p)) (W : GL ι BdRPlus) (k : ι → ℤ),
      (∀ g : Γ, Y.val.map (toGp g) = Y.val) ∧
      M.val.map (algebraMap Bmax BdR) * Y.val.map (algebraMap (PadicAlgCl p) BdR) =
        hodgeMatrix W.val k ∧
      HasInvariantColumns ρ e (hodgeMatrix W.val k) := by
  have hM_dR : HasInvariantColumns ρ e (M.val.map (algebraMap Bmax BdR)) := fun g ↦ by
    refine .trans ?_ (congrArg (fun X : Matrix ι ι Bmax ↦ X.map (ofId Bmax BdR)) (hM g))
    simp [comp_def]
  obtain ⟨Y, W', k, h_frame⟩ :=
    Period.exists_isHodgeFrame Γ le_top (M.isUnit.map (mapMatrix _)) hM_dR
  obtain ⟨W, rfl⟩ := h_frame.isUnit
  exact ⟨Y, W, k, Filter.eventually_top.mp h_frame.eventually_map_eq, h_frame.mul_map_eq,
    Filter.eventually_top.mp h_frame.eventually_mul_smul_eq⟩

open ClassField.Period NumberFields.Period PadicHodge.Period PadicHodge.Period.HasInvariantColumns in
/-- If `W diag (t ^ k i)` has invariant columns, then each `k i` is a Hodge–Tate jump of `ρ`. -/
lemma _root_.PadicHodge.Period.HasInvariantColumns.jump_ne_zero {W : GL ι BdRPlus} {k : ι → ℤ}
    (hW : HasInvariantColumns ρ e (hodgeMatrix W.val k)) (i : ι) :
    jump ρ (ofId ℤ_[p] ℂ_[p]) (k i) ≠ 0 := by
  -- The rows of `θ(W)⁻¹` are Hodge–Tate forms of weights `k`.
  have h_jumps : HasJumps ρ (ofId ℤ_[p] ℂ_[p]) (Finset.univ.val.map k) := by
    refine (hasJumps_of_rows e (.map (thetaBdR : BdRPlus →+* ℂ_[p]) W)⁻¹ k
      (.of_forall fun g ↦ ?_)).1
    exact inv_mul_apply_of_isHodgeTateFrame (isHodgeTateFrame_of_hodgeMatrix (hW g))
  exact (h_jumps (k i)).trans_ne (by simp)

open ClassField.Period NumberFields.Period PadicHodge.Period in
/-- A matrix `B` with `B Q = P diag (t ^ k i)`, `Q` invertible over `BdRPlus` and `s ≤ k i` for all
`i`, has entries in `hodgeFil s`. -/
lemma _root_.PadicHodge.Period.mem_hodgeFil_of_mul_eq_hodgeMatrix {B : Matrix ι ι BdR} {k : ι → ℤ}
    {s : ℤ} {P : Matrix ι ι BdRPlus} (Q : GL ι BdRPlus) (hk : ∀ i : ι, s ≤ k i)
    (hB : B * Q.val.map (algebraMap BdRPlus BdR) = hodgeMatrix P k) (i l : ι) :
    B i l ∈ hodgeFil s := by
  rw [(Q.map _).eq_mul_inv_iff_mul_eq.mpr hB]
  refine sum_mem fun m _ ↦ hodgeFil_anti (hk m) ?_
  simp [mem_hodgeFil, ← map_inv, field, ← map_mul, hodgeMatrix]

omit [Fintype ι] [DecidableEq ι] in
/-- If all Frobenius twists of `B` have entries in `hodgeFil (-m)`, then `(E τ) ^ m B` lies over
`BPlus`. -/
lemma exists_map_eq_pow_smul (c : Chart) (B : Matrix ι ι Bmax) (m : ℕ)
    (hB : ∀ (n : ℕ) (i l : ι),
      algebraMap Bmax BdR (((.ofAdd n, 1) : FrobGal) • B i l) ∈ hodgeFil (-m)) :
    ∃ C : Matrix ι ι BPlus, C.map (algebraMap BPlus Bmax) = (c.E * tau) ^ m • B := by
  choose C hC using
    fun i l ↦ pow_smul_mem_range_BPlus (B i l) m c.associated_E_mul_tau_mu.dvd' fun n ↦ hB n i l
  exact ⟨of C, ext hC⟩

/-- Let the jumps of `ρ` lie in `[-a, b]` and let `M` be invertible over `Bmax` with invariant
columns. Then `(E τ) ^ a M` and `(E τ) ^ b M⁻¹` lie over `BPlus`. -/
lemma exists_map_eq_pow_smul_of_hasInvariantColumns (c : Chart) {e : Basis ι ℤ_[p] T}
    {M : GL ι Bmax} (hM : HasInvariantColumns ρ e M.val)
    (hab : ∀ k : ℤ, jump ρ (ofId ℤ_[p] ℂ_[p]) k ≠ 0 → -(a : ℤ) ≤ k ∧ k ≤ (b : ℤ)) :
    (∃ U : Matrix ι ι BPlus, U.map (algebraMap BPlus Bmax) = (c.E * tau) ^ a • M.val) ∧
      ∃ U' : Matrix ι ι BPlus, U'.map (algebraMap BPlus Bmax) = (c.E * tau) ^ b • M.inv := by
  -- Hodge frames `φ ^ n M * Y n = W n * t ^ k n` for every Frobenius twist; the `k n i` are jumps.
  choose Y W k h_fix h_hodge h_inv using fun n ↦ (hM.frobTwist n).exists_hodge_frame
  have hk (n : ℕ) (i : ι) : -(a : ℤ) ≤ k n i ∧ k n i ≤ b := hab _ ((h_inv n).jump_ne_zero i)
  refine ⟨c.exists_map_eq_pow_smul _ a fun n ↦ ?_, c.exists_map_eq_pow_smul _ b fun n ↦ ?_⟩
  · exact mem_hodgeFil_of_mul_eq_hodgeMatrix (.map _ (Y n).toGL) (fun i ↦ (hk n i).left) (h_hodge n)
  · -- Invert the frame: `(φ ^ n M)⁻¹ * W n = Y n * t ^ (-k n)`.
    let N : GL ι BdR := .map (algebraMap Bmax BdR) (frobTwist n M)
    refine mem_hodgeFil_of_mul_eq_hodgeMatrix (P := (Y n).val.map (↑)) (W n)
      (fun i ↦ neg_le_neg (hk n i).right) (N.inv_mul_eq_iff_eq_mul.mpr ?_)
    -- `Y n` reaches `BdR` through `BdRPlus`; `h_hodge` writes the two casts as one map
    have h_cast : (((Y n).val.map (↑) : Matrix ι ι BdRPlus).map (↑) : Matrix ι ι BdR) =
        (Y n).val.map (algebraMap (PadicAlgCl p) BdR) := by
      simp [Matrix.map_map, comp_def, ← IsScalarTower.algebraMap_apply]
    rw [hodgeMatrix, ← mul_assoc, h_cast,
      show (N : Matrix ι ι BdR) * _ = hodgeMatrix (W n).val (k n) from h_hodge n]
    simp [zpow_ne_zero, hodgeMatrix, mul_assoc]

/-- Let `c` be a chart for `toGp` (`hc`). An element of `Bmax` fixed by `Γ` comes from
`c.bicommutant`. -/
lemma IsChartOf.exists_mem_bicommutant_of_fixed (hc : IsChartOf c 𝒥.toGp) {b : Bmax}
    (hb : ∀ g : Γ, toGp g • b = b) :
    ∃ s ∈ c.bicommutant, algebraMap BPlus Bmax s = b := by
  -- `p ^ m * b` is a constant `w` in `WittFq c.f`, and `p` has an inverse `u` in `c.bicommutant`;
  -- so `b` is the image of `u ^ m * w`.
  have h_comm : ∀ g : Γ, (1 : Bmax) * toGp g • b = toGp g • (1 : Bmax) * b := by simpa using hb
  obtain ⟨m, w, hw⟩ := exists_pow_mul_eq_wittFq_mul_of_isChartOf hc (b := b) one_ne_zero h_comm
  obtain ⟨u, hu, hup⟩ := c.exists_bicommutant_mul_p_eq_one
  -- the witness is `u ^ m * w`
  refine ⟨_, mul_mem (pow_mem hu m) (ainfToBPlus_mem_bicommutant w), ?_⟩
  have h_pow : (u * p) ^ m • b = b := by rw [hup, one_pow, one_smul]
  simpa [smul_def, mul_pow, hw, ← IsScalarTower.algebraMap_apply, mul_assoc] using h_pow

/-- Let `c` be a chart for `toGp` (`hc`). The transition matrix of two invertible matrices with
invariant columns has entries in `c.bicommutant`. -/
lemma IsChartOf.exists_transition_matrix (hc : IsChartOf c 𝒥.toGp) {e : Basis ι ℤ_[p] T}
    {M N : GL ι Bmax} (hM : HasInvariantColumns ρ e M.val) (hN : HasInvariantColumns ρ e N.val) :
    ∃ X : Matrix ι ι BPlus, (∀ i l : ι, X i l ∈ c.bicommutant) ∧
      X.map (algebraMap BPlus Bmax) = M.val⁻¹ * N.val := by
  have h_fix (g : Γ) : matrixAction (1, toGp g) (M.val⁻¹ * N.val) = M.val⁻¹ * N.val := by
    set σ : Matrix ι ι Bmax →+* Matrix ι ι Bmax := matrixAction (1, toGp g)
    set R : Matrix ι ι Bmax := (repMatrix ρ e g).map (algebraMap ℤ_[p] Bmax)
    have hMg : R * σ M.val = M.val := hM g
    have hNg : R * σ N.val = N.val := hN g
    have h_det : IsUnit M.val.det := isUnits_det_units M
    calc σ (M.val⁻¹ * N.val)
        = M.val⁻¹ * (R * σ M.val) * σ (M.val⁻¹ * N.val) := by
          rw [hMg, nonsing_inv_mul _ h_det, one_mul]
      _ = M.val⁻¹ * (R * σ (M.val * (M.val⁻¹ * N.val))) := by
          rw [map_mul σ M.val, mul_assoc, mul_assoc]
      _ = M.val⁻¹ * N.val := by rw [mul_nonsing_inv_cancel_left _ _ h_det, hNg]
  choose X hX_mem hX using
    fun i l ↦ hc.exists_mem_bicommutant_of_fixed fun g ↦ congrFun₂ (h_fix g) i l
  exact ⟨of X, hX_mem, ext hX⟩

/-- Let `c` be a chart of `𝒥.toGp : Γ →* G_p` (`hc`), let `M` be invertible over `Bmax` with columns
`Γ`-invariant for `ρ` in the basis `e`, and let `U` over `BPlus` have image `(c.E * tau) ^ a • M` in
`Bmax`. If `U y = E ^ n w` for some `w` over `BPlus`, then `U (c.extendToBPlus f ∘ y) = E ^ n w'`
for some `w'`. Here `c.extendToBPlus f` is the chosen extension to `BPlus` of the `c.S`-linear map
`f` of `A_inf`. -/
lemma IsChartOf.exists_mulVec_extendToBPlus_eq_smul (hc : IsChartOf c 𝒥.toGp) {e : Basis ι ℤ_[p] T}
    {M : GL ι Bmax} {U : Matrix ι ι BPlus}
    (hM : HasInvariantColumns ρ e M.val)
    (hU : U.map (algebraMap BPlus Bmax) = (c.E * tau) ^ a • M.val) {n : ℕ}
    (f : Ainf →ₗ[c.S] Ainf) {y : ι → BPlus}
    (hy : ∃ w : ι → BPlus, U *ᵥ y = c.E.val ^ n • w) :
    ∃ w : ι → BPlus, U *ᵥ c.extendToBPlus f ∘ y = c.E.val ^ n • w := by
  obtain ⟨Y, W, k, hY, h_hodge, -⟩ := hM.exists_hodge_frame
  -- The rows of `Y⁻¹` lie over the fixed field, so `c.extendToBPlus f` multiplies the `l`-th
  -- coordinate of `Y⁻¹ y` by some `s l` in `BdRPlus`.
  have hY_mem (l i : ι) : Y⁻¹.val l i ∈ localFieldOf Γ := by
    rintro ⟨_, g, rfl⟩
    -- `g` fixes the entries of `Y`, hence those of its adjugate `Y⁻¹`
    have h_adj : Y.val.adjugate.map (toGp g) = Y.val.adjugate :=
      ((toGp g).toAlgHom.map_adjugate Y.val).trans (congrArg adjugate (hY g))
    exact congrFun₂ h_adj l i
  have h_dvd_row (l : ι) :
      ∑ i : ι, Y⁻¹.val l i * algebraMap BPlus BdRPlus (y i) ∣
        ∑ i : ι, (Y⁻¹.val l i : BdRPlus) * c.extendToBPlus f (y i) :=
    hc.dvd_extendToBPlus (Y⁻¹.val l) (hY_mem l) f y
  choose s hs using h_dvd_row
  -- Divisibility by `E ^ n` in `BPlus` is divisibility by `ξ ^ n` in `BdRPlus`.
  have h_dvd_iff (x : ι → BPlus) : (∃ w : ι → BPlus, x = c.E.val ^ n • w) ↔
      ∀ i : ι, algebraMap Ainf BdRPlus xi ^ n ∣ algebraMap BPlus BdRPlus (x i) := by
    simp [smul_def, ← dvd_def, pi_dvd_iff, ← xi_pow_dvd_iff,
      (c.associated_E_xi.map _).pow_pow.dvd_iff_dvd_left]
  rw [h_dvd_iff] at hy ⊢
  intro i
  have hU_dR : U.map (fun x ↦ algebraMap BPlus BdR x) =
      (c.E * tau) ^ a • M.val.map (algebraMap Bmax BdR) := by
    simpa [ofId, comp_def, ← IsScalarTower.algebraMap_apply, AlgHom.map_smul_of_tower] using
      congrArg (ofId Bmax BdR).mapMatrix hU
  have hM_dR : M.val.map (algebraMap Bmax BdR) =
      hodgeMatrix W.val k * Y.val.adjugate.map (algebraMap (PadicAlgCl p) BdR) := by
    simpa [← map_inv] using (Y.toGL.map _).eq_mul_inv_iff_mul_eq.mpr h_hodge
  have hs_dR (l : ι) :
      ∑ j, algebraMap (PadicAlgCl p) BdR (Y.val.adjugate l j) *
          algebraMap BPlus BdR (c.extendToBPlus f (y j)) =
        (∑ j, algebraMap (PadicAlgCl p) BdR (Y.val.adjugate l j) * algebraMap BPlus BdR (y j)) *
          algebraMap BdRPlus BdR (s l) := by
    simpa [← IsScalarTower.algebraMap_apply] using congrArg (algebraMap BdRPlus BdR) (hs l)
  -- As `U = (E τ) ^ a W t ^ k Y⁻¹` over `BdR`, `U (c.extendToBPlus f ∘ y) = W diag(s) W⁻¹ (U y)`.
  have h_mulVec_extend : ((W.val * diagonal s * W.inv) *ᵥ algebraMap BPlus BdRPlus ∘ (U *ᵥ y)) i =
      algebraMap BPlus BdRPlus ((U *ᵥ c.extendToBPlus f ∘ y) i) := by
    simp [RingHom.map_mulVec, ← coe_inj _ BdR, mul_assoc, comp_def,
      ← IsScalarTower.algebraMap_apply]
    simp [hU_dR, hM_dR, ← mul_assoc, hodgeMatrix, smul_mulVec]
    -- As `U = (E τ) ^ a W t ^ k adj(Y)` over `BdR`, both sides are `(E τ) ^ a W` times a vector.
    show (c.E.val * tau) ^ a •
        (((W.val.map (algebraMap BdRPlus BdR) *
            diagonal fun j ↦ algebraMap BdRPlus BdR (s j) * (tUnit : BdR) ^ k j) *
          Y.val.adjugate.map (algebraMap (PadicAlgCl p) BdR)) *ᵥ
          fun j ↦ algebraMap BPlus BdR (y j)) i =
      (c.E.val * tau) ^ a •
        (((W.val.map (algebraMap BdRPlus BdR) * diagonal fun j ↦ (tUnit : BdR) ^ k j) *
          Y.val.adjugate.map (algebraMap (PadicAlgCl p) BdR)) *ᵥ
          fun j ↦ algebraMap BPlus BdR (c.extendToBPlus f (y j))) i
    -- Row by row (`hs_dR`), `adj(Y)` times the extended vector is `diag(s)` times `adj(Y) y`.
    have h_rows : Y.val.adjugate.map (algebraMap (PadicAlgCl p) BdR) *ᵥ
          (fun j ↦ algebraMap BPlus BdR (c.extendToBPlus f (y j))) =
        (diagonal fun l ↦ algebraMap BdRPlus BdR (s l)) *ᵥ
          (Y.val.adjugate.map (algebraMap (PadicAlgCl p) BdR) *ᵥ
            fun j ↦ algebraMap BPlus BdR (y j)) := by
      ext l
      rw [mulVec_diagonal]
      simpa [mulVec, dotProduct, mul_comm] using hs_dR l
    have h_diag : (diagonal fun j ↦ algebraMap BdRPlus BdR (s j) * (tUnit : BdR) ^ k j) =
        (diagonal fun j ↦ (tUnit : BdR) ^ k j) * diagonal fun j ↦ algebraMap BdRPlus BdR (s j) := by
      rw [diagonal_mul_diagonal]
      exact congrArg diagonal (funext fun j ↦ mul_comm _ _)
    rw [h_diag]
    simp only [← mulVec_mulVec, h_rows]
  -- the left side of `h_mulVec_extend` combines the entries of `U y`, each divisible by `ξ ^ n`
  rw [← h_mulVec_extend]
  exact Finset.dvd_sum fun l _ ↦ (hy l).mul_left _

end InvariantColumns

/-- Let `c` be a chart of `𝒥.toGp : Γ → G_p` (`hc`), let `ρ` be crystalline with Hodge–Tate jumps at
the identity embedding in `[-a, b]`, and let `e` be a `ℤ_p`-basis of `T`. Then there are an
invertible matrix `M` over `Bmax`, whose columns (in the basis `e`) are invariant under
`toGp g ⊗ ρ g` for all `g`, and a unit `v = μ / (E τ)` of `Ainf`. With these, `U = (E τ) ^ a M` is a
period matrix of `ρ` over `BPlus` of height `a + b` with Frobenius factor `v ^ a`
(`IsPeriodMatrixOf`).

This does part of the work usually done by Kisin's theorem on the module attached to a crystalline
lattice: it supplies only a period matrix over `B⁺` for jumps in `[-a, b]`, not the Frobenius-stable
submodule itself. -/
lemma IsChartOf.exists_isPeriodMatrixOf (hc : IsChartOf c 𝒥.toGp) (h : IsCrystalline ρ)
    (e : Basis ι ℤ_[p] T)
    (hab : ∀ k : ℤ, jump ρ (ofId ℤ_[p] ℂ_[p]) k ≠ 0 → -(a : ℤ) ≤ k ∧ k ≤ (b : ℤ)) :
    ∃ (M : GL ι Bmax) (U : Matrix ι ι BPlus) (v : Ainfˣ),
      c.IsPeriodMatrixOf ρ a b e M.val U v := by
  -- Take `M` with invariant columns. Then `U = (E τ) ^ a M` and `U' = (E τ) ^ b M⁻¹` lie over
  -- `BPlus`, and it remains to check the four fields of `IsPeriodMatrix`.
  let incl : Matrix ι ι BPlus →ₐ[BPlus] Matrix ι ι Bmax := (ofId BPlus Bmax).mapMatrix
  have incl_inj : Injective incl := map_injective injective_BPlus_Bmax
  obtain ⟨v, hv⟩ : ∃ v : Ainfˣ, c.E * tau * v = mu := c.associated_E_mul_tau_mu
  obtain ⟨w, hw_mem, hw⟩ : ∃ w ∈ c.bicommutant, w * Chart.ainfToBPlus (c.φ c.E) = 1 :=
    c.exists_bicommutant_mul_phi_E_eq_one
  obtain ⟨M, hM⟩ := h.exists_hasInvariantColumns e
  obtain ⟨⟨U, hU⟩, U', hU'⟩ :
      (∃ U : Matrix ι ι BPlus, incl U = (c.E * tau) ^ a • M.val) ∧
        ∃ U' : Matrix ι ι BPlus, incl U' = (c.E * tau) ^ b • M.inv :=
    c.exists_map_eq_pow_smul_of_hasInvariantColumns a b hM hab
  have hU_smul (m : FrobGal) :
      incl (m • U) = (m • c.E.val * m • tau) ^ a • matrixAction m M.val := by
    ext i l
    simpa [incl, smul_def] using congrArg (fun A : Matrix ι ι Bmax ↦ m • A i l) hU
  -- The Frobenius matrix of `U` is `φ E ^ a • X`, with `X = M⁻¹ φ M` and left inverse
  -- `w ^ a • X'`.
  obtain ⟨X, hX_mem, hX⟩ :
      ∃ X : Matrix ι ι BPlus, (∀ i l : ι, X i l ∈ c.bicommutant) ∧
        incl X = M.val⁻¹ * (frobTwist 1 M).val :=
    hc.exists_transition_matrix hM (hM.frobTwist 1)
  obtain ⟨X', -, hX'⟩ :
      ∃ X' : Matrix ι ι BPlus, (∀ i l : ι, X' i l ∈ c.bicommutant) ∧
        incl X' = (frobTwist 1 M).val⁻¹ * M.val :=
    hc.exists_transition_matrix (hM.frobTwist 1) hM
  have hX'X : X' * X = 1 := incl_inj <| by
    rw [map_mul, map_one, hX, hX', mul_assoc, mul_nonsing_inv_cancel_left _ _ (isUnits_det_units M),
      nonsing_inv_mul _ (isUnits_det_units _)]
  -- The four fields of `IsPeriodMatrix`, then those of `IsPeriodMatrixOf`.
  have h_exists_inv : ∃ W : Matrix ι ι BPlus, U * W = (c.E * tau) ^ (a + b) • 1 :=
    ⟨U', incl_inj <| by simp [hU, hU', pow_add, mul_comm, smul_smul, AlgHom.map_smul_of_tower]⟩
  have h_exists_frob : ∃ F F' : Matrix ι ι BPlus, (∀ i j : ι, F i j ∈ c.bicommutant) ∧
      F' * F = 1 ∧ U.map frobEnd = v ^ a • (U * F) := by
    refine ⟨Chart.ainfToBPlus (c.φ c.E) ^ a • X, w ^ a • X', ?_, ?_, incl_inj ?_⟩
    · simp [hX_mem, mul_mem, pow_mem]
    · rw [smul_mul_smul, ← mul_pow, hw, hX'X, one_pow, one_smul]
    · -- `φ (E τ) = φ E * μ = φ E * v * E τ`
      refine (hU_smul _).trans ?_
      simp [Units.smul_def, hU, hX, ← hv, φ, FrobGal.smul_def, mul_assoc, AlgHom.map_smul_of_tower]
      -- both sides are `(φ E · E τ v) ^ a` times `φ M`
      show (frobEnd c.E.val * (c.E.val * (tau * v.val))) ^ a • matrixAction (.ofAdd 1, 1) M.val =
        v.val ^ a • Chart.ainfToBPlus (frobEnd c.E.val) ^ a • (c.E.val * tau) ^ a •
          matrixAction (.ofAdd 1, 1) M.val
      module
  have h_exists_gal (g : Gp p) (hg : c.FixesThetaZ g) :
      ∃ R : Matrix ι ι Ainf, R.map Chart.ainfToBPlus * g • U = U := by
    -- An element fixing the chart comes from `Γ`; the factor `r` is `E τ / g (E τ)`.
    obtain ⟨g, rfl⟩ : ∃ g' : Γ, toGp g' = g := hc g hg
    obtain ⟨r, hr⟩ : ∃ r : Ainfˣ, toGp g • c.E.val * toGp g • tau * r = c.E.val * tau :=
      (c.associated_smul_E (toGp g)).symm.mul_mul associated_smul_tau
    have h_act : incl (toGp g • U) =
        (toGp g • c.E.val * toGp g • tau) ^ a • matrixAction (1, toGp g) M.val :=
      hU_smul (1, toGp g)
    have h_incl :
        incl ((r.val ^ a • (repMatrix ρ e g).map (↑) : Matrix ι ι Ainf).map Chart.ainfToBPlus) =
          r.val ^ a • (repMatrix ρ e g).map (algebraMap ℤ_[p] Bmax) := by
      ext i j
      simp [incl, Matrix.smul_apply, smul_def (A := Bmax), ← IsScalarTower.algebraMap_apply]
    refine ⟨r.val ^ a • (repMatrix ρ e g).map (↑), incl_inj ?_⟩
    rw [map_mul, h_act, hU, h_incl, smul_mul_smul, ← mul_pow, mul_comm, hr,
      show (repMatrix ρ e g).map (↑) * matrixAction (1, toGp g) M.val = M.val from hM g]
    -- the two sides agree up to unfolding instances
    rfl
  exact ⟨M, U, v,
    { hasInvariantColumns := hM
      E_mul_tau_mul := hv
      isPeriodMatrix :=
        { exists_mul_eq_smul_one := h_exists_inv
          exists_frob := h_exists_frob
          exists_gal := h_exists_gal
          extendToBPlus_stable := fun f y ↦ hc.exists_mulVec_extendToBPlus_eq_smul a hM hU f }
      map_eq_smul := hU }⟩

end PadicHodge.Lift.Chart
