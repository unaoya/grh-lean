module

public import Representations.UnitaryGroups.Adelic.Unitary.Defs
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.IsotropicSplitting
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.IsotropicLeviRadical

/-!
# Generation by opposite parabolic subgroups

For a splitting with no middle summand, the stabilizers of the opposite isotropic frames
generate the rational unitary group.
-/

open ClassField MatrixAlgebra NumberFields UnitaryGroups Weil

@[expose] public section

open Exchange

noncomputable section

/-! ## Two opposite parabolic subgroups generate the group of a split space -/

section SiegelParabolic

namespace UnitaryGroups

open Matrix Polynomial

variable {E p : Type*} [Field E] [CMType E] [Fintype p]

/-- The standard hermitian form `xᴴ x` over the CM field `E` is anisotropic. -/
lemma eq_zero_of_star_dotProduct_self {x : p → E} (hx : star x ⬝ᵥ x = 0) : x = 0 := by
  -- Any complex embedding `φ` turns the conjugation of `E` into complex conjugation.
  obtain ⟨φ⟩ : Nonempty (E →+* ℂ) := inferInstance
  have h_image : star (φ ∘ x) ⬝ᵥ (φ ∘ x) = 0 := by
    simpa [dotProduct, map_star_complex] using congrArg φ hx
  open ComplexOrder in
  exact φ.injective.comp_left (by simpa using dotProduct_star_self_eq_zero.1 h_image)

/-- Let `a`, `c` be square matrices over the CM field `E` with `aᴴ c + cᴴ a = 0` and with no common
kernel. Then `a + t c` is invertible for some purely imaginary scalar `t`. -/
lemma exists_skew_isUnit_add_smul [WeilData E] [DecidableEq p] {a c : Matrix p p E}
    (h_iso : aᴴ * c + cᴴ * a = 0) (h_ker : ∀ v : p → E, a *ᵥ v = 0 → c *ᵥ v = 0 → v = 0) :
    ∃ t : E, star t = -t ∧ IsUnit (a + t • c) := by
  -- The polynomial `det (a + X c)` does not vanish at `1`, so it has finitely many roots.
  -- Indeed `(a + c)ᴴ (a + c) = aᴴ a + cᴴ c` is definite: `(a + c) v = 0` gives `a v = c v = 0`.
  have h_gram : (a + c)ᴴ * (a + c) = aᴴ * a + cᴴ * c :=
    calc (a + c)ᴴ * (a + c)
      _ = aᴴ * a + cᴴ * c + (aᴴ * c + cᴴ * a) := by
        rw [conjTranspose_add]
        noncomm_ring
      _ = aᴴ * a + cᴴ * c := by rw [h_iso, add_zero]
  have h_one : (a + c).det ≠ 0 := by
    rw [Ne, ← exists_mulVec_eq_zero_iff]
    rintro ⟨v, hv_ne, hv⟩
    have h_form (m : Matrix p p E) : star (m *ᵥ v) ⬝ᵥ m *ᵥ v = star v ⬝ᵥ (mᴴ * m) *ᵥ v := by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
    let u : p ⊕ p → E := Sum.elim (a *ᵥ v) (c *ᵥ v)
    have h_zero : u = 0 := eq_zero_of_star_dotProduct_self <|
      calc star u ⬝ᵥ u
        _ = star (a *ᵥ v) ⬝ᵥ a *ᵥ v + star (c *ᵥ v) ⬝ᵥ c *ᵥ v := by simp [u, dotProduct]
        _ = star ((a + c) *ᵥ v) ⬝ᵥ (a + c) *ᵥ v := by
          simp only [h_form, h_gram, add_mulVec (aᴴ * a), dotProduct_add]
        _ = 0 := by rw [hv, dotProduct_zero]
    exact hv_ne (h_ker v (congrArg (· ∘ Sum.inl) h_zero) (congrArg (· ∘ Sum.inr) h_zero))
  let P : E[X] := (a.map C + (X : E[X]) • c.map C).det
  have h_eval (t : E) : P.eval t = (a + t • c).det := by
    rw [← coe_evalRingHom, RingHom.map_det]
    exact congrArg det (Matrix.ext fun i j ↦ by simp [mul_comm t])
  have h_ne : P ≠ 0 := fun h_zero ↦ h_one (by simpa [h_zero] using (h_eval 1).symm)
  -- The multiples of `j` by natural numbers are infinitely many purely imaginary scalars.
  have h_inf : (Set.range fun m : ℕ ↦ (m : E) * WeilData.j).Infinite :=
    Set.infinite_range_of_injective
      ((mul_left_injective₀ WeilData.j_ne_zero).comp Nat.cast_injective)
  obtain ⟨t, ⟨m, rfl⟩, h_root⟩ : ∃ t ∈ Set.range fun m : ℕ ↦ (m : E) * WeilData.j, ¬P.IsRoot t :=
    h_inf.exists_notMem_finite (finite_setOfPred_isRoot h_ne)
  have h_det : (a + ((m : E) * WeilData.j) • c).det ≠ 0 := by rwa [← h_eval]
  exact ⟨m * WeilData.j, by simp [WeilData.star_j], (isUnit_iff_isUnit_det _).2 h_det.isUnit⟩

namespace Space.Splitting

variable [DecidableEq p] {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  {V : Space E n s} (D : V.Splitting (stdSpace E Empty) p)

/-- The parabolic subgroup of a splitting `D` without middle part: the rational unitary `γ` that
map the maximal isotropic subspace spanned by the frame `D.k` onto itself. The opposite parabolic
subgroup, of the dual frame `D.l`, is `D.symm.siegelParabolic`. -/
def siegelParabolic : Subgroup (U V.J) where
  carrier := {γ : U V.J | ∃ a : GL p E, γ.val.val * D.k = D.k * a.val}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro γ δ ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a * b, by simp [Matrix.mul_assoc, hb, ← Matrix.mul_assoc γ.val.val, ha]⟩
  inv_mem' := by
    rintro γ ⟨a, ha⟩
    refine ⟨a⁻¹, ?_⟩
    calc γ⁻¹.val.val * D.k
      _ = γ⁻¹.val.val * (γ.val.val * D.k) * a⁻¹.val := by simp [ha, Matrix.mul_assoc]
      _ = D.k * a⁻¹.val := by simp

/-- For a skew-hermitian matrix `b`, the translation `k ↦ k`, `l ↦ l + k b` of the frames of `D` is
given by an element of the parabolic subgroup of `D`. -/
lemma exists_mem_siegelParabolic_mul_l_eq {b : Matrix p p E} (hb : bᴴ = -b) :
    ∃ u ∈ D.siegelParabolic, u.val.val * D.k = D.k ∧ u.val.val * D.l = D.l + D.k * b := by
  have h_kk (X : Matrix p n E) : D.kᴴ * (V.J * (D.k * X)) = 0 := by simp [← Matrix.mul_assoc]
  have h_form : (1 + D.k * b * (D.kᴴ * V.J))ᴴ * V.J * (1 + D.k * b * (D.kᴴ * V.J)) = V.J := by
    simp [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, V.conjTranspose_J, hb, h_kk]
  let u : U V.J := U.of V.isUnit_J _ h_form
  have hu (X : Matrix n p E) : u.val.val * X = X + D.k * b * (D.kᴴ * V.J * X) := by
    simp [u, Matrix.add_mul, Matrix.mul_assoc]
  have h_k : u.val.val * D.k = D.k := by rw [hu, D.gram_kk, Matrix.mul_zero, add_zero]
  exact ⟨u, ⟨1, by simpa using h_k⟩, h_k, by rw [hu, D.gram_kl, Matrix.mul_one]⟩

variable {D} {g : U V.J} {a c : Matrix p p E}

/-- If `g k = k a + l c` for a unitary `g`, then `aᴴ c + cᴴ a = 0`, as `g k` is isotropic. -/
lemma conjTranspose_mul_add_eq_zero (hg : g.val.val * D.k = D.k * a + D.l * c) :
    aᴴ * c + cᴴ * a = 0 := by
  have h_gram (X Y : Matrix n p E) (x y : Matrix p p E) :
      (X * x)ᴴ * V.J * (Y * y) = xᴴ * (Xᴴ * V.J * Y) * y := by simp [Matrix.mul_assoc]
  calc aᴴ * c + cᴴ * a
    _ = (D.k * a + D.l * c)ᴴ * V.J * (D.k * a + D.l * c) := by
      simp [Matrix.add_mul, Matrix.mul_add, h_gram, add_comm, -conjTranspose_mul]
    _ = 0 := by rw [← hg, U.gram_invariant, D.gram_kk]

/-- The big cell: if `g k = k a + l c` with `a` invertible, then some element of the opposite
parabolic subgroup moves `g` into the parabolic subgroup of `D`. -/
lemma exists_mul_mem_siegelParabolic (hg : g.val.val * D.k = D.k * a + D.l * c) (ha : IsUnit a) :
    ∃ v ∈ D.symm.siegelParabolic, v * g ∈ D.siegelParabolic := by
  -- Take the translation `l ↦ l`, `k ↦ k - l c a⁻¹`.
  obtain ⟨a, rfl⟩ := ha
  have h_iso : cᴴ * a = -(a.valᴴ * c) :=
    eq_neg_of_add_eq_zero_right (conjTranspose_mul_add_eq_zero hg)
  have h_skew : (-(c * a⁻¹.val))ᴴ = -(-(c * a⁻¹.val)) :=
    calc (-(c * a⁻¹.val))ᴴ
      _ = -(a⁻¹.valᴴ * (cᴴ * a) * a⁻¹.val) := by simp [Matrix.mul_assoc]
      _ = -(-(c * a⁻¹.val)) := by simp [h_iso, ← Matrix.mul_assoc, ← conjTranspose_mul]
  obtain ⟨v, hv, hv_l, hv_k⟩ : ∃ v ∈ D.symm.siegelParabolic,
      v.val.val * D.l = D.l ∧ v.val.val * D.k = D.k + D.l * -(c * a⁻¹.val) :=
    D.symm.exists_mem_siegelParabolic_mul_l_eq h_skew
  refine ⟨v, hv, a, ?_⟩
  calc (v * g).val.val * D.k
    _ = v.val.val * D.k * a.val + v.val.val * D.l * c := by
      simp [hg, Matrix.mul_assoc, Matrix.mul_add]
    _ = D.k * a.val := by simp [hv_k, hv_l, Matrix.add_mul, Matrix.mul_assoc]

variable (D)

/-- In a splitting without middle part every vector is the sum of its components along the frames
`k` and `l`. -/
lemma k_mul_add_l_mul_eq_one : D.k * (D.lᴴ * V.J) + D.l * (D.kᴴ * V.J) = 1 := by
  have h_card : Fintype.card n = Fintype.card (p ⊕ p) := by simp [D.card_eq, two_mul]
  rw [← fromCols_mul_fromRows, mul_eq_one_comm_of_card_eq _ _ _ h_card, fromRows_mul_fromCols,
    D.gram_lk, D.gram_ll, D.gram_kk, D.gram_kl, fromBlocks_one]

/-- Let `D` be a splitting of `V` without middle part. The stabilizers of the spans of the two
isotropic frames `D.k` and `D.l` generate the rational unitary group of `V`. -/
lemma siegelParabolic_sup_symm_eq_top [WeilData E] :
    D.siegelParabolic ⊔ D.symm.siegelParabolic = ⊤ := by
  -- Write `g k = k a + l c`. A translation `u : l ↦ l + t k` turns `a` into `a + t c`, which is
  -- invertible for a suitable `t`; then `u g` lies in the big cell.
  refine eq_top_iff.2 fun g _ ↦ ?_
  obtain ⟨a, c, hg⟩ : ∃ a c : Matrix p p E, g.val.val * D.k = D.k * a + D.l * c := by
    refine ⟨D.lᴴ * V.J * (g.val.val * D.k), D.kᴴ * V.J * (g.val.val * D.k), ?_⟩
    rw [← Matrix.mul_assoc D.k, ← Matrix.mul_assoc D.l, ← Matrix.add_mul, k_mul_add_l_mul_eq_one,
      Matrix.one_mul]
  have h_ker (v : p → E) (hav : a *ᵥ v = 0) (hcv : c *ᵥ v = 0) : v = 0 :=
    calc v
      _ = ((g.val.val * D.l)ᴴ * V.J) *ᵥ (g.val.val * D.k) *ᵥ v := by
        rw [mulVec_mulVec, U.gram_invariant, D.gram_lk, one_mulVec]
      _ = 0 := by simp [hg, add_mulVec, ← mulVec_mulVec, hav, hcv]
  obtain ⟨t, ht, h_unit⟩ : ∃ t : E, star t = -t ∧ IsUnit (a + t • c) :=
    exists_skew_isUnit_add_smul (conjTranspose_mul_add_eq_zero hg) h_ker
  obtain ⟨u, hu, hu_k, hu_l⟩ : ∃ u ∈ D.siegelParabolic,
      u.val.val * D.k = D.k ∧ u.val.val * D.l = D.l + D.k * (t • 1) :=
    D.exists_mem_siegelParabolic_mul_l_eq (by simp [ht])
  have h_ug : (u * g).val.val * D.k = D.k * (a + t • c) + D.l * c := by
    rw [Subgroup.coe_mul, Units.val_mul, Matrix.mul_assoc, hg, Matrix.mul_add,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hu_k, hu_l]
    simp [Matrix.add_mul, Matrix.mul_add, add_assoc, add_comm (D.l * c)]
  obtain ⟨v, hv, h_vug⟩ : ∃ v ∈ D.symm.siegelParabolic, v * (u * g) ∈ D.siegelParabolic :=
    exists_mul_mem_siegelParabolic h_ug h_unit
  rw [← mul_mem_cancel_left (Subgroup.mem_sup_left hu),
    ← mul_mem_cancel_left (Subgroup.mem_sup_right hv)]
  exact Subgroup.mem_sup_left h_vug

end Space.Splitting

end UnitaryGroups

end SiegelParabolic

end
