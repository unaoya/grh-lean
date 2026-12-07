module

public import Foundations.LinearAlgebra.General.Groups.CongruenceSubgroups
public import Foundations.LinearAlgebra.General.LinearAlgebra.IntegralLattices
public import Foundations.LinearAlgebra.General.LinearAlgebra.HermitianMatrices

/-!
# Witt extension by column transport

Quasi-reflections preserve the form and transport columns with the same Gram matrix.
Applying the transport to successive columns proves Witt’s theorem over a field with involution.
-/

open Analysis MatrixAlgebra

namespace MatrixAlgebra.HasLeftInv
end MatrixAlgebra.HasLeftInv

namespace UnitaryGroups.Filling
end UnitaryGroups.Filling

@[expose] public section

section QuasiReflection

open Matrix IsLocalRing

namespace UnitaryGroups

variable {R n k : Type*} [DecidableEq k] [CommRing R] [Fintype n] [DecidableEq n]
  (O : Subring R) (X : Matrix n k R) [StarRing R] {J : Matrix n n R}

/-- The submodule of R^n spanned by the columns of the matrix X. -/
abbrev colSpan [Fintype k] : Submodule R (n → R) := X.mulVecLin.range


/-- The quasi-reflection x ↦ x − v σ⁻¹ h(v, x) in U(J), where h(v, x) = vᴴJx, J is hermitian and
invertible, and σ is a unit with σ + σ̄ = h(v, v). -/
noncomputable def quasiReflection (hJ : Jᴴ = J) (hJ' : IsUnit J) (v : n → R) (σ : Rˣ)
    (h : (σ : R) + star (σ : R) = star v ⬝ᵥ J *ᵥ v) : U J :=
  U.of hJ' (1 - (↑σ⁻¹ : R) • vecMulVec v (star v ᵥ* J)) <| by
    set τ : R := ↑σ⁻¹
    have h_coeff : τ * star τ * (star v ᵥ* J ⬝ᵥ v) = star τ + τ := by
      have hτ : τ * σ = 1 := σ.inv_mul
      have hτ_star : star τ * star (σ : R) = 1 := by rw [← star_mul', hτ, star_one]
      rw [← dotProduct_mulVec, ← h]
      linear_combination star τ * hτ + τ * hτ_star
    ext i j
    simp [sub_mul, mul_sub, vecMulVec_mul, mul_vecMulVec, star_vecMul, vecMulVec_mulVec,
      vecMulVec_apply, hJ]
    linear_combination (J *ᵥ v) i * (star v ᵥ* J) j * h_coeff

/-- The quasi-reflection along `v` with parameter `σ` sends `x` to `x − σ⁻¹ h(v, x) v`. -/
lemma quasiReflection_mulVec (hJ : Jᴴ = J) (hJ' : IsUnit J) (v : n → R) (σ : Rˣ)
    (hσ : (σ : R) + star (σ : R) = star v ⬝ᵥ J *ᵥ v) (x : n → R) :
    quasiReflection hJ hJ' v σ hσ *ᵥ x = x - ((↑σ⁻¹ : R) * star v ⬝ᵥ J *ᵥ x) • v := by
  simp [quasiReflection, sub_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct_mulVec, smul_smul]

end UnitaryGroups

end QuasiReflection

namespace UnitaryGroups

/-!
## Witt's theorem over a field with involution

Witt's extension theorem for an invertible hermitian matrix `J` over a field with an involution that
is not the identity (some `z - star z` is a unit).

The columns are matched one at a time, each by at most two quasi-reflections that fix the columns
already matched.
-/

section Witt

open Matrix Finset

variable {R n k : Type _} [Field R] [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
variable {X Y : Matrix n k R}

open MatrixAlgebra.HasLeftInv in
omit [DecidableEq n] in
lemma _root_.MatrixAlgebra.HasLeftInv.injective_mulVec (hX : HasLeftInv X) : X.mulVec.Injective :=
  let ⟨L, (hL : L * X = 1)⟩ := hX
  Function.LeftInverse.injective (g := L.mulVec) fun x ↦ by simp [hL]

open MatrixAlgebra.HasLeftInv in
omit [DecidableEq n] in
/-- A matrix `X` over a field whose map `x ↦ X *ᵥ x` has trivial kernel has a left inverse. -/
lemma _root_.MatrixAlgebra.HasLeftInv.of_ker_le_bot (h_ker : X.mulVecLin.ker ≤ ⊥) : HasLeftInv X := by
  classical
  obtain ⟨g, hg⟩ := X.toLin'.exists_leftInverse_of_injective (le_bot_iff.1 h_ker)
  refine ⟨g.toMatrix', toLin'.injective ?_⟩
  rw [toLin'_mul, toLin'_toMatrix', hg, toLin'_one]

open MatrixAlgebra.HasLeftInv in
omit [DecidableEq n] in
/-- A nonzero vector over a field, read as a matrix with one column, has a left inverse. -/
lemma _root_.MatrixAlgebra.HasLeftInv.of_ne_zero {x : n → R} (h_ne : x ≠ 0) : HasLeftInv (replicateCol Unit x) := by
  classical
  obtain ⟨i, hi⟩ : ∃ i : n, x i ≠ 0 := Function.ne_iff.1 h_ne
  exact ⟨single () i (x i)⁻¹, by aesop⟩

omit [Fintype k] [DecidableEq k] in
/-- Pull the row of a supplied left inverse back through an invertible matrix. -/
noncomputable def dualColumnRow (L : Matrix k n R) (A : Matrix n n R) (j : k) : n → R :=
  L j ᵥ* A⁻¹

omit [Fintype k] in
/-- The pulled-back row evaluates to the Kronecker delta on the columns. -/
lemma dualColumnRow_spec {L : Matrix k n R} (hL : L * X = 1) {A : Matrix n n R}
    (hA : IsUnit A) (j i : k) :
    dualColumnRow L A j ⬝ᵥ A *ᵥ X.col i = if j = i then 1 else 0 := by
  rw [dotProduct_mulVec, dualColumnRow, vecMul_vecMul,
    nonsing_inv_mul A ((isUnit_iff_isUnit_det A).1 hA), vecMul_one]
  change (L * X) j i = _
  rw [hL, one_apply]

open MatrixAlgebra.Filling in
/-- Write a supplied coordinate basis of a subspace as the columns of a matrix. -/
noncomputable def Filling.columnBasisMatrix (L : Submodule R (n → R)) {d : ℕ}
    (e : (Fin d → R) ≃ₗ[R] L) : Matrix n (Fin d) R :=
  (L.subtype ∘ₗ e.toLinearMap).toMatrix'

open MatrixAlgebra.Filling in
omit [DecidableEq n] in
/-- The matrix has a left inverse and its column space is the original subspace. -/
lemma Filling.columnBasisMatrix_spec (L : Submodule R (n → R)) {d : ℕ}
    (e : (Fin d → R) ≃ₗ[R] L) :
    HasLeftInv (columnBasisMatrix L e) ∧ colSpan (columnBasisMatrix L e) = L := by
  let f : (Fin d → R) →ₗ[R] n → R := L.subtype ∘ₗ e.toLinearMap
  have h_lin : (columnBasisMatrix L e).mulVecLin = f := by
    rw [columnBasisMatrix, ← toLin'_apply', toLin'_toMatrix']
  have h_ker : f.ker = ⊥ := by simp [f, LinearMap.ker_comp]
  have h_range : f.range = L := by simp [f]
  exact ⟨.of_ker_le_bot (by rw [h_lin, h_ker]), by rw [colSpan, h_lin, h_range]⟩

open MatrixAlgebra.Filling in
/-- Express a supplied projection onto the subspace in the coordinates of its column basis. -/
noncomputable def Filling.columnBasisLeftInverse (L : Submodule R (n → R)) {d : ℕ}
    (e : (Fin d → R) ≃ₗ[R] L) (P : (n → R) →ₗ[R] L) : Matrix (Fin d) n R :=
  (e.symm.toLinearMap ∘ₗ P).toMatrix'

open MatrixAlgebra.Filling in
/-- A projection fixing the subspace gives the left inverse in the chosen basis. -/
lemma Filling.columnBasisLeftInverse_spec (L : Submodule R (n → R)) {d : ℕ}
    (e : (Fin d → R) ≃ₗ[R] L) (P : (n → R) →ₗ[R] L) (hP : P.comp L.subtype = LinearMap.id) :
    columnBasisLeftInverse L e P * columnBasisMatrix L e = 1 := by
  rw [columnBasisLeftInverse, columnBasisMatrix, ← LinearMap.toMatrix'_comp,
    ← LinearMap.comp_assoc, LinearMap.comp_assoc L.subtype P e.symm.toLinearMap, hP]
  simp

open MatrixAlgebra.Filling in
omit [DecidableEq n] in
/-- A subspace `L` of `n → R` has a basis written as the columns of an `n × d` matrix `x`, where `d`
is the dimension of `L`: `x` has a left inverse and its column space is `L`.
For a supplied basis, `Filling.columnBasisMatrix` and `Filling.columnBasisMatrix_spec` give a
matrix with that column space. -/
lemma Filling.exists_hasLeftInv_colSpan_eq (L : Submodule R (n → R)) :
    ∃ x : Matrix n (Fin (Module.finrank R L)) R, HasLeftInv x ∧ colSpan x = L := by
  let e : (Fin (Module.finrank R L) → R) ≃ₗ[R] L := .ofFinrankEq _ _ (by simp)
  exact ⟨_, columnBasisMatrix_spec L e⟩

variable [StarRing R] {J : Matrix n n R}

open MatrixAlgebra.HasLeftInv in
omit [DecidableEq n] in
lemma _root_.MatrixAlgebra.HasLeftInv.of_isUnit_gram (h_gram : IsUnit (Xᴴ * J * X)) : HasLeftInv X :=
  ⟨h_gram.unit⁻¹.val * (Xᴴ * J), by rw [Matrix.mul_assoc, h_gram.val_inv_mul]⟩

/-- A trace lift using an element moved by the involution. -/
def traceLift (z c : R) : R :=
  z * (c - star z) / (z - star z)

/-- The trace lift of an invariant scalar is nonzero. -/
lemma traceLift_ne_zero {z c : R} (hz : IsUnit (z - star z)) (hc : star c = c) :
    traceLift z c ≠ 0 := by
  have h_skew : z - star z ≠ 0 := hz.ne_zero
  have hz_ne : z ≠ 0 := by grind [star_eq_zero]
  have hc_ne : c - star z ≠ 0 := by grind [star_star]
  exact div_ne_zero (mul_ne_zero hz_ne hc_ne) h_skew

/-- The lift has the prescribed trace. -/
lemma traceLift_spec {z c : R} (hz : IsUnit (z - star z)) (hc : star c = c) :
    traceLift z c + star (traceLift z c) = c := by
  have h_trace : z * (c - star z) / (z - star z) + star z * (c - z) / (star z - z) = c := by
    have h_skew : z - star z ≠ 0 := hz.ne_zero
    grind
  simpa [traceLift, hc] using h_trace

/-- The parameter h(y, y − x) of the quasi-reflection taking x to y. -/
def reflectionParameter (J : Matrix n n R) (x y : n → R) : R :=
  star y ⬝ᵥ J *ᵥ (y - x)

omit [DecidableEq n] in
/-- The parameter has the trace required for reflection along x − y. -/
lemma reflectionParameter_trace (hJ : Jᴴ = J) {x y : n → R}
    (hxy : star x ⬝ᵥ J *ᵥ x = star y ⬝ᵥ J *ᵥ y) :
    reflectionParameter J x y + star (reflectionParameter J x y) =
      star (x - y) ⬝ᵥ J *ᵥ (x - y) := by
  simp only [reflectionParameter, star_dotProduct_mulVec_comm hJ, star_sub, sub_dotProduct,
    mulVec_sub, dotProduct_sub, hxy]
  ring

/-- Reflection with parameter h(y, y − x) sends x to y. -/
lemma quasiReflection_mulVec_eq_of_equal_norm (hJ : Jᴴ = J) (hJ' : IsUnit J)
    {x y : n → R} (hxy : star x ⬝ᵥ J *ᵥ x = star y ⬝ᵥ J *ᵥ y)
    (hne : reflectionParameter J x y ≠ 0) :
    quasiReflection hJ hJ' (x - y) (Units.mk0 _ hne) (reflectionParameter_trace hJ hxy) *ᵥ x = y := by
  have h_form : star (x - y) ⬝ᵥ J *ᵥ x = (Units.mk0 _ hne : Rˣ) := by
    simp [reflectionParameter, mulVec_sub, hxy]
  exact (quasiReflection_mulVec hJ hJ' _ (Units.mk0 _ hne) _ x).trans (by
    rw [h_form, Units.inv_mul, one_smul, sub_sub_cancel])

/-- The quasi-reflection along x − y taking x to y. -/
noncomputable def matchingReflection (hJ : Jᴴ = J) (hJ' : IsUnit J) {x y : n → R}
    (hxy : star x ⬝ᵥ J *ᵥ x = star y ⬝ᵥ J *ᵥ y) (hne : star y ⬝ᵥ J *ᵥ (y - x) ≠ 0) : U J :=
  quasiReflection hJ hJ' (x - y) (Units.mk0 (reflectionParameter J x y) hne)
    (reflectionParameter_trace hJ hxy)

/-- The matching reflection sends x to y and fixes vectors orthogonal to x − y. -/
lemma matchingReflection_spec (hJ : Jᴴ = J) (hJ' : IsUnit J) {x y : n → R}
    (hxy : star x ⬝ᵥ J *ᵥ x = star y ⬝ᵥ J *ᵥ y) (hne : star y ⬝ᵥ J *ᵥ (y - x) ≠ 0) :
    let r := matchingReflection hJ hJ' hxy hne
    r *ᵥ x = y ∧ ∀ z : n → R, star (x - y) ⬝ᵥ J *ᵥ z = 0 → r *ᵥ z = z := by
  refine ⟨quasiReflection_mulVec_eq_of_equal_norm hJ hJ' hxy hne, fun z hz ↦ ?_⟩
  exact (quasiReflection_mulVec hJ hJ' (x - y) (Units.mk0 _ hne) _ z).trans (by
    rw [hz, mul_zero, zero_smul, sub_zero])

open scoped Classical in
/-- Select a dual row pairing nontrivially with both vectors, using the sum if needed. -/
noncomputable def wittRepairRow (J : Matrix n n R) (x y a b : n → R) : n → R :=
  if a ⬝ᵥ J *ᵥ y ≠ 0 then a
  else if b ⬝ᵥ J *ᵥ x ≠ 0 then b
  else a + b

/-- The preliminary reflection that gives a nonzero parameter for column matching. -/
noncomputable def wittRepair (hJ : Jᴴ = J) (hJ' : IsUnit J)
    (z : R) (hz : IsUnit (z - star z)) (u : n → R) : U J :=
  let c := star (star u) ⬝ᵥ J *ᵥ star u
  have hc : star c = c := star_dotProduct_mulVec_comm hJ (star u) (star u)
  quasiReflection hJ hJ' (star u) (Units.mk0 (traceLift z c) (traceLift_ne_zero hz hc))
    (traceLift_spec hz hc)

open scoped Classical in
/-- Apply the reflection that matches the specified column when its parameter is nonzero. -/
noncomputable def wittMatchColumn (hJ : Jᴴ = J) (hJ' : IsUnit J)
    (h_gram : Xᴴ * J * X = Yᴴ * J * Y) (g : U J) (j : k) : U J :=
  let x : n → R := (g : Matrix n n R) *ᵥ X.col j
  let y : n → R := Y.col j
  have hxy : star x ⬝ᵥ J *ᵥ x = star y ⬝ᵥ J *ᵥ y := by
    change star (g *ᵥ X.col j) ⬝ᵥ J *ᵥ (g *ᵥ X.col j) = star (Y.col j) ⬝ᵥ J *ᵥ Y.col j
    rw [U.form_mulVec_mulVec, dotProduct_mulVec, dotProduct_mulVec]
    exact congrFun₂ h_gram j j
  if h : reflectionParameter J x y ≠ 0 then
    let σ : Rˣ := Units.mk0 (reflectionParameter J x y) h
    let r : U J := quasiReflection hJ hJ' (x - y) σ (reflectionParameter_trace hJ hxy)
    r * g
  else g

open scoped Classical in
/-- Match one column, applying a preliminary reflection if its matching parameter vanishes. -/
noncomputable def wittColumnStep (hJ : Jᴴ = J) (hJ' : IsUnit J)
    (z : R) (hz : IsUnit (z - star z)) (L_X L_Y : Matrix k n R)
    (h_gram : Xᴴ * J * X = Yᴴ * J * Y) (g : U J) (j : k) : U J :=
  let g' := if star (Y.col j) ⬝ᵥ J *ᵥ (Y.col j - g *ᵥ X.col j) ≠ 0 then g else
    let a := dualColumnRow L_X (J * (g : Matrix n n R)) j
    let b := dualColumnRow L_Y J j
    let u := wittRepairRow J (g *ᵥ X.col j) (Y.col j) a b
    wittRepair hJ hJ' z hz u * g
  wittMatchColumn (X := X) (Y := Y) hJ hJ' h_gram g' j

omit [Fintype k] in
private lemma wittColumnStep_spec (hJ : Jᴴ = J) (hJ' : IsUnit J)
    (z : R) (hz : IsUnit (z - star z)) {L_X L_Y : Matrix k n R}
    (hL_X : L_X * X = 1) (hL_Y : L_Y * Y = 1)
    (h_gram : Xᴴ * J * X = Yᴴ * J * Y) (H : Subgroup (U J))
    (hH : ∀ (v : n → R) (σ : Rˣ) (hσ : (σ : R) + star (σ : R) = star v ⬝ᵥ J *ᵥ v),
      quasiReflection hJ hJ' v σ hσ ∈ H)
    {s : List k} {g : U J} (hg : g ∈ H) (hs : ∀ i ∈ s, g *ᵥ X.col i = Y.col i)
    {j : k} (hj : j ∉ s) :
    let g' := wittColumnStep (X := X) (Y := Y) hJ hJ' z hz L_X L_Y h_gram g j
    g' ∈ H ∧ ∀ i ∈ s ++ [j], g' *ᵥ X.col i = Y.col i := by
  have h_col (i j : k) : star (X.col i) ⬝ᵥ J *ᵥ X.col j = star (Y.col i) ⬝ᵥ J *ᵥ Y.col j := by
    rw [dotProduct_mulVec, dotProduct_mulVec]
    exact congrFun₂ h_gram i j
  have mul_act (g₁ g₂ : U J) (x : n → R) :
      (g₁ * g₂ : U J) *ᵥ x = (g₁ : Matrix n n R) *ᵥ (g₂ : Matrix n n R) *ᵥ x := by simp
  have reflect (g : U J) (hg : g ∈ H) (hs : ∀ i ∈ s, g *ᵥ X.col i = Y.col i)
      (h_ne : star (Y.col j) ⬝ᵥ J *ᵥ (Y.col j - g *ᵥ X.col j) ≠ 0) :
      let g' := wittMatchColumn (X := X) (Y := Y) hJ hJ' h_gram g j
      g' ∈ H ∧ ∀ i ∈ s ++ [j], g' *ᵥ X.col i = Y.col i := by
    have h_param : reflectionParameter J ((g : Matrix n n R) *ᵥ X.col j) (Y.col j) ≠ 0 := h_ne
    simp only [wittMatchColumn, dite_eq_left h_param]
    have hxy : star (g *ᵥ X.col j) ⬝ᵥ J *ᵥ (g *ᵥ X.col j) =
        star (Y.col j) ⬝ᵥ J *ᵥ Y.col j := by rw [U.form_mulVec_mulVec, h_col]
    let r : U J := matchingReflection hJ hJ' (x := (g : Matrix n n R) *ᵥ X.col j)
      (y := Y.col j) hxy h_ne
    have hr : r ∈ H := hH ((g : Matrix n n R) *ᵥ X.col j - Y.col j)
      (Units.mk0 _ h_ne) (reflectionParameter_trace hJ hxy)
    change r * g ∈ H ∧ ∀ i ∈ s ++ [j], (r * g : U J) *ᵥ X.col i = Y.col i
    obtain ⟨h_map, h_fix⟩ := matchingReflection_spec hJ hJ' (x := (g : Matrix n n R) *ᵥ X.col j)
      (y := Y.col j) hxy h_ne
    refine ⟨mul_mem hr hg, fun i hi ↦ ?_⟩
    rcases List.mem_append.1 hi with hi | hi
    · have h_orth : star (g *ᵥ X.col j - Y.col j) ⬝ᵥ J *ᵥ g *ᵥ X.col i = 0 := by
        rw [star_sub, sub_dotProduct, U.form_mulVec_mulVec, h_col, hs i hi, sub_self]
      rw [mul_act]
      exact (h_fix _ h_orth).trans (hs i hi)
    · obtain rfl := List.mem_singleton.1 hi
      rw [mul_act]
      exact h_map
  by_cases! h_zero : star (Y.col j) ⬝ᵥ J *ᵥ (Y.col j - g *ᵥ X.col j) ≠ 0
  · simpa only [wittColumnStep, ite_eq_left h_zero] using reflect g hg hs h_zero
  let a := dualColumnRow L_X (J * (g : Matrix n n R)) j
  let b := dualColumnRow L_Y J j
  have ha (i : k) : a ⬝ᵥ J *ᵥ g *ᵥ X.col i = if j = i then 1 else 0 := by
    simpa using dualColumnRow_spec hL_X (hJ'.mul (g : GL n R).isUnit) j i
  have hb (i : k) : b ⬝ᵥ J *ᵥ Y.col i = if j = i then 1 else 0 :=
    dualColumnRow_spec hL_Y hJ' j i
  let u := wittRepairRow J (g *ᵥ X.col j) (Y.col j) a b
  have ⟨hu_s, hu_Y, hu_X⟩ : (∀ i ∈ s, u ⬝ᵥ J *ᵥ Y.col i = 0) ∧
      u ⬝ᵥ J *ᵥ Y.col j ≠ 0 ∧ u ⬝ᵥ J *ᵥ g *ᵥ X.col j ≠ 0 := by
    have ha_s (i : k) (hi : i ∈ s) : a ⬝ᵥ J *ᵥ Y.col i = 0 := by
      have hji : j ≠ i := fun e ↦ hj (e ▸ hi)
      rw [← hs i hi, ha, ite_eq_right hji]
    have hb_s (i : k) (hi : i ∈ s) : b ⬝ᵥ J *ᵥ Y.col i = 0 := by
      have hji : j ≠ i := fun e ↦ hj (e ▸ hi)
      rw [hb, ite_eq_right hji]
    have ha_x : a ⬝ᵥ J *ᵥ g *ᵥ X.col j = 1 := (ha j).trans (ite_eq_left (c := j = j) rfl)
    have hb_y : b ⬝ᵥ J *ᵥ Y.col j = 1 := (hb j).trans (ite_eq_left (c := j = j) rfl)
    by_cases ha_j : a ⬝ᵥ J *ᵥ Y.col j ≠ 0
    · have hu : u = a := by simp only [u, wittRepairRow, ite_eq_left ha_j]
      rw [hu]
      exact ⟨ha_s, ha_j, ha_x.trans_ne one_ne_zero⟩
    by_cases hb_j : b ⬝ᵥ J *ᵥ g *ᵥ X.col j ≠ 0
    · have hu : u = b := by simp only [u, wittRepairRow, ite_eq_right ha_j, ite_eq_left hb_j]
      rw [hu]
      exact ⟨hb_s, hb_y.trans_ne one_ne_zero, hb_j⟩
    have hu : u = a + b := by simp only [u, wittRepairRow, ite_eq_right ha_j, ite_eq_right hb_j]
    rw [hu]
    refine ⟨fun i hi ↦ ?_, ?_, ?_⟩
    · rw [add_dotProduct, ha_s i hi, hb_s i hi, zero_add]
    · rw [add_dotProduct, not_not.mp ha_j, hb_y, zero_add]
      exact one_ne_zero
    · rw [add_dotProduct, not_not.mp hb_j, ha_x, add_zero]
      exact one_ne_zero
  let c := star (star u) ⬝ᵥ J *ᵥ star u
  have hc : star c = c := star_dotProduct_mulVec_comm hJ (star u) (star u)
  let σ := Units.mk0 (traceLift z c) (traceLift_ne_zero hz hc)
  have hσ : (σ : R) + star (σ : R) = c := traceLift_spec hz hc
  let ρ := wittRepair hJ hJ' z hz u
  have hρ (x : n → R) : ρ *ᵥ x = x - ((↑σ⁻¹ : R) * u ⬝ᵥ J *ᵥ x) • star u := by
    change (quasiReflection hJ hJ' (star u) σ hσ : Matrix n n R) *ᵥ x = _
    rw [quasiReflection_mulVec, star_star]
  have hr : ρ ∈ H := hH (star u) σ hσ
  have hs' (i : k) (hi : i ∈ s) : (ρ * g : U J) *ᵥ X.col i = Y.col i := by
    rw [mul_act, hs i hi, hρ, hu_s i hi, mul_zero, zero_smul, sub_zero]
  have h_ne : star (Y.col j) ⬝ᵥ J *ᵥ (Y.col j - (ρ * g : U J) *ᵥ X.col j) ≠ 0 := by
    have h_value : star (Y.col j) ⬝ᵥ J *ᵥ (Y.col j - (ρ * g : U J) *ᵥ X.col j) =
        ↑σ⁻¹ * u ⬝ᵥ J *ᵥ g *ᵥ X.col j * star (u ⬝ᵥ J *ᵥ Y.col j) := by
      rw [mul_act, hρ, ← sub_add, mulVec_add, dotProduct_add, h_zero, zero_add, mulVec_smul,
        dotProduct_smul, ← star_dotProduct_mulVec_comm hJ (star u), star_star, smul_eq_mul]
    rw [h_value]
    exact mul_ne_zero (mul_ne_zero σ⁻¹.ne_zero hu_X) (star_ne_zero.2 hu_Y)
  have hstep : wittColumnStep (X := X) (Y := Y) hJ hJ' z hz L_X L_Y h_gram g j =
      wittMatchColumn (X := X) (Y := Y) hJ hJ' h_gram (ρ * g) j := by
    simp only [wittColumnStep, h_zero, ne_eq, not_true_eq_false, ite_false, ρ, u, a, b]
  rw [hstep]
  exact reflect (ρ * g) (mul_mem hr hg) hs' h_ne

/-- Compose the quasi-reflections matching the columns in a supplied order. -/
noncomputable def wittTransportOrdered (hJ : Jᴴ = J) (hJ' : IsUnit J) (z : R)
    (hz : IsUnit (z - star z)) (L_X L_Y : Matrix k n R) (order : List k)
    (h_gram : Xᴴ * J * X = Yᴴ * J * Y) : U J :=
  order.foldl (wittColumnStep (X := X) (Y := Y) hJ hJ' z hz L_X L_Y h_gram) 1

omit [Fintype k] in
/-- The ordered transport matches every listed column and lies in a subgroup containing
the quasi-reflections, provided the column list has no duplicates. -/
lemma wittTransportOrdered_spec (hJ : Jᴴ = J) (hJ' : IsUnit J) (z : R)
    (hz : IsUnit (z - star z)) {L_X L_Y : Matrix k n R} (hL_X : L_X * X = 1)
    (hL_Y : L_Y * Y = 1) (order : List k) (h_order : order.Nodup)
    (h_gram : Xᴴ * J * X = Yᴴ * J * Y) (H : Subgroup (U J))
    (hH : ∀ (v : n → R) (σ : Rˣ) (hσ : (σ : R) + star (σ : R) = star v ⬝ᵥ J *ᵥ v),
      quasiReflection hJ hJ' v σ hσ ∈ H) :
    let g := wittTransportOrdered hJ hJ' z hz L_X L_Y order h_gram
    g ∈ H ∧ ∀ i ∈ order, g *ᵥ X.col i = Y.col i := by
  induction order using List.reverseRecOn with
  | nil => simp [wittTransportOrdered]
  | append_singleton s j ih =>
    have h_split := List.nodup_append.mp h_order
    have hj' : j ∉ s := fun h ↦ h_split.2.2 j h j (by simp) rfl
    have hs := h_split.1
    obtain ⟨hg, hgs⟩ := ih hs
    simpa only [wittTransportOrdered, List.foldl_append, List.foldl_cons, List.foldl_nil] using
      wittColumnStep_spec hJ hJ' z hz hL_X hL_Y h_gram H hH hg hgs hj'

omit [Fintype k] in
/-- Witt's theorem by quasi-reflections: over a field with involution having some z ≠ z̄, for
invertible hermitian J and a subgroup H of the unitary group U(J) containing all quasi-reflections
x ↦ x − v σ⁻¹ vᴴJx, left invertible X, Y with XᴴJX = YᴴJY satisfy gX = Y for some g in H.

A variant of Witt's extension theorem for nondegenerate hermitian forms.
With a column order, left inverses and a skew element, `wittTransportOrdered` constructs an
isometry. -/
lemma witt_of_quasiReflection_mem [Finite k] (hz : ∃ z : R, IsUnit (z - star z)) {J : Matrix n n R}
    (hJ : Jᴴ = J) (hJ' : IsUnit J) (hX : HasLeftInv X) (hY : HasLeftInv Y)
    (h_gram : Xᴴ * J * X = Yᴴ * J * Y) (H : Subgroup (U J))
    (hH : ∀ (v : n → R) (σ : Rˣ) (hσ : (σ : R) + star (σ : R) = star v ⬝ᵥ J *ᵥ v),
      quasiReflection hJ hJ' v σ hσ ∈ H) :
    ∃ g ∈ H, (g : Matrix n n R) * X = Y := by
  let _ : Fintype k := Fintype.ofFinite k
  obtain ⟨L_X, hL_X⟩ := hX
  obtain ⟨L_Y, hL_Y⟩ := hY
  obtain ⟨z, hz⟩ := hz
  obtain ⟨e⟩ := Fintype.truncEquivFin k
  let order := List.ofFn e.symm
  have h_order : order.Nodup := List.nodup_ofFn.2 e.symm.injective
  obtain ⟨hg, hcols⟩ := wittTransportOrdered_spec hJ hJ' z hz hL_X hL_Y order h_order h_gram H hH
  exact ⟨_, hg, ext_col fun i ↦ hcols i (List.mem_ofFn.2 ⟨e i, e.symm_apply_apply i⟩)⟩

omit [Fintype k] in
/-- An order listing every column yields the full frame transport. -/
lemma wittTransportOrdered_mul (hJ : Jᴴ = J) (hJ' : IsUnit J) (z : R)
    (hz : IsUnit (z - star z)) {L_X L_Y : Matrix k n R} (hL_X : L_X * X = 1)
    (hL_Y : L_Y * Y = 1) (order : List k) (h_order : order.Nodup) (h_all : ∀ i, i ∈ order)
    (h_gram : Xᴴ * J * X = Yᴴ * J * Y) :
    (wittTransportOrdered hJ hJ' z hz L_X L_Y order h_gram : Matrix n n R) * X = Y := by
  have h := (wittTransportOrdered_spec hJ hJ' z hz hL_X hL_Y order h_order h_gram ⊤ (by simp)).2
  exact ext_col fun i ↦ h i (h_all i)

omit [Fintype k] in
/-- **Witt's theorem.** Let `R` be a field with an involution that is not the identity and let `J`
be an invertible hermitian matrix. Left invertible `X`, `Y` with `Xᴴ * J * X = Yᴴ * J * Y` satisfy
`g * X = Y` for some `g` in the unitary group `U J` of the `g` with `gᴴ * J * g = J`.

Known result: Witt's extension theorem for hermitian forms.
For ordered columns with supplied left inverses and a skew element, `wittTransportOrdered_mul`
describes the computed transport. -/
lemma witt [Finite k] (hz : ∃ z : R, IsUnit (z - star z)) {J : Matrix n n R} (hJ : Jᴴ = J) (hJ' : IsUnit J)
    (hX : HasLeftInv X) (hY : HasLeftInv Y) (h_gram : Xᴴ * J * X = Yᴴ * J * Y) :
    ∃ g : U J, (g : Matrix n n R) * X = Y :=
  let ⟨g, _, hg⟩ := witt_of_quasiReflection_mem hz hJ hJ' hX hY h_gram ⊤ (by simp)
  ⟨g, hg⟩

end Witt

end UnitaryGroups
