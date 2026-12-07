module

public import NumberTheory.CyclotomicTower.ClassField.Global.CMSplittingCharacters
public import GaloisRepresentations.Selmer.GaloisRep.BaseChange.CommutingHeckeFamilies
public import NumberTheory.NumberFields.Adelic.Adeles.CMFields

open Analysis AutomorphicForm ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields Selmer ThetaFunction UnitaryGroups

namespace MatrixAlgebra.U
end MatrixAlgebra.U

@[expose] public section

/-! ## Unitary roots, twisted norms and products of matching pairs -/

namespace Selmer

open Matrix Polynomial U

variable {R : Type*} {S : Type*}
  {n : Type*} [CommRing R] [StarRing R] [Fintype n] [DecidableEq n]
  {γ γ' a c : U (1 : Matrix n n R)} {σ : R →+* R} {z w : R[X]} {p : ℕ} {u v : R} {D : Subgroup Rˣ}
  {x y : Matrix n n R} [CommRing S] [StarRing S]
  {hσ : ∀ (x : R), σ (star x) = star (σ x)}

/-- A unitary matrix commutes with its adjoint, which is its inverse. -/
instance : IsStarNormal γ.val.val where
  star_comm_self := by simp [commute_iff_eq, star, ← inv_val_eq_conjTranspose]

/-! ### Roots -/

open MatrixAlgebra.U in
/-- Suppose `γ * c = c * γ'` in the unitary group and `a` satisfies `a * z(γ')ᴴ = z(γ')`
(`Selmer.IsRootQuotient`). Then the conjugate `c * a * c⁻¹` satisfies the same relation for `γ`
and `z`. -/
lemma _root_.MatrixAlgebra.U.isRootQuotient_conj (hc : γ * c = c * γ') (ha : IsRootQuotient γ' z a) :
    IsRootQuotient γ z ↑(c * a * c⁻¹) := by
  have h_semiconj : SemiconjBy c.val.val γ'.val.val γ.val.val :=
    congrArg (fun g : U (1 : Matrix n n R) ↦ g.val.val) hc.symm
  have h_conj : c.val.val * aeval γ'.val.val z * c.val⁻¹.val = aeval γ.val.val z :=
    c.val.mul_inv_eq_iff_eq_mul.mpr (aeval_semiconj h_semiconj z)
  have ha_conj : c.val.val * (a.val.val * (aeval γ'.val.val z)ᴴ) * c.val⁻¹.val =
      c.val.val * aeval γ'.val.val z * c.val⁻¹.val :=
    congrArg (fun M : Matrix n n R ↦ c.val.val * M * c.val⁻¹.val) ha
  -- As `c` is unitary, `cᴴ = c⁻¹` and the inner factors `c⁻¹ * c` cancel.
  simpa [← h_conj, ← inv_val_eq_conjTranspose, IsRootQuotient, mul_assoc,
    conjTranspose_nonsing_inv] using ha_conj

open MatrixAlgebra.U in
/-- Let `f` be a ring homomorphism commuting with the involutions. If `a * z(γ)ᴴ = z(γ)`, then
applying `f` to `γ`, to `a` and to the coefficients of `z` preserves this relation. -/
lemma _root_.MatrixAlgebra.U.isRootQuotient_map {f : R →+* S} (hf : ∀ x : R, f (star x) = star (f x))
    (h_root : IsRootQuotient γ z a) :
    IsRootQuotient (map f hf (one_map_ringHom f) γ) (z.map f)
      (map f hf (one_map_ringHom f) a : U (1 : Matrix n n S)) := by
  have h_map : (a.val.val * (aeval γ.val.val z)ᴴ).map f = (aeval γ.val.val z).map f :=
    congrArg (fun M : Matrix n n R ↦ M.map f) h_root
  show (a.val.val).map f * (aeval ((γ.val.val).map f) (z.map f))ᴴ =
    aeval ((γ.val.val).map f) (z.map f)
  simpa [conjTranspose_map _ hf, map_aeval_matrix] using h_map

open MatrixAlgebra.U in
/-- If `z(γ)` is invertible, exactly one unitary `a` satisfies `a * z(γ)ᴴ = z(γ)`
(`Selmer.IsRootQuotient`), namely `z(γ) * (z(γ)ᴴ)⁻¹`. -/
lemma _root_.MatrixAlgebra.U.existsUnique_isRootQuotient (h_unit : IsUnit (aeval γ.val.val z)) :
    ∃! a : U 1, IsRootQuotient γ z a.val.val := by
  have h_invertible : Invertible (aeval γ.val.val z) := h_unit.invertible
  -- The root is `z(γ) / z(γ)ᴴ`, which is unitary as `z(γ)` commutes with its adjoint.
  have h_unitary :
      (aeval γ.val.val z * ⅟(aeval γ.val.val z)ᴴ)ᴴ * 1 *
        (aeval γ.val.val z * ⅟(aeval γ.val.val z)ᴴ) = 1 := by
    simp [commute_conjTranspose_aeval, Commute.left_comm, conjTranspose_nonsing_inv, mul_assoc]
  refine ⟨of isUnit_one _ h_unitary,
    invOf_mul_cancel_right (aeval γ.val.val z) (aeval γ.val.val z)ᴴ, fun b hb ↦ ?_⟩
  exact Subtype.ext (Units.ext (mul_right_eq_iff_eq_mul_invOf.mp hb))

/-- If `x * z(γ)ᴴ = z(γ)` and `y * w(γ)ᴴ = w(γ)`, then `(x * y) * (z * w)(γ)ᴴ = (z * w)(γ)`: the
values of polynomials at `γ` commute with their adjoints. -/
lemma IsRootQuotient.mul (hx : IsRootQuotient γ z x) (hy : IsRootQuotient γ w y) :
    IsRootQuotient γ (z * w) (x * y) := by
  have h_comm :
      (aeval γ.val.val z)ᴴ * aeval γ.val.val w = aeval γ.val.val w * (aeval γ.val.val z)ᴴ :=
    (commute_conjTranspose_aeval γ.val.val).eq
  grind [conjTranspose_mul]

/-! ### Matching pairs and norms -/

/-- Let `u`, `v` be orthogonal self-adjoint idempotents. If `(f, φ)` is a matching pair for `u` and
level `K` and `(f', φ')` one for `v` and level `L`, then the products `(f * f', φ * φ')` form a
matching pair for `u + v` and level `K ⊓ L`. -/
lemma IsMatchingPair.mul {A : Type*} {j : A → U (1 : Matrix n n R)}
    {K L : Subgroup (U (1 : Matrix n n R))} {f f' : A → ℂ} {φ φ' : U (1 : Matrix n n R) → ℂ}
    (h : IsMatchingPair hσ p u D j K f φ) (h' : IsMatchingPair hσ p v D j L f' φ')
    (huv : u * v = 0) (hu_idem : u * u = u) (hv_idem : v * v = v) (hu_star : star u = u)
    (hv_star : star v = v) :
    IsMatchingPair hσ p (u + v) D j (K ⊓ L) (f * f') (φ * φ') := by
  -- For orthogonal idempotents `u`, `v` the product `z * w` of the two roots is a root for `u + v`:
  -- it is `z` on the part cut out by `u`, `w` on the part cut out by `v`, and `1` elsewhere.
  obtain ⟨h_inv, h_match⟩ := h
  obtain ⟨h'_inv, h'_match⟩ := h'
  refine ⟨fun k hk δ ↦ ?_, fun P hP hPσ ↦ ?_⟩
  · -- Invariance under `K ⊓ L` holds factor by factor.
    obtain ⟨hk_K, hk_L⟩ : k ∈ K ∧ k ∈ L := Subgroup.mem_inf.mp hk
    simp only [Pi.mul_apply, h_inv k hk_K δ, h'_inv k hk_L δ]
  -- The supports of the products lie in those of the factors.
  have hP_of_support {f₀ : A → ℂ} {φ₀ : U (1 : Matrix n n R) → ℂ}
      (hf : (f * f').support ⊆ f₀.support) (hφ : (φ * φ').support ⊆ φ₀.support) :
      P ∈ (fun g : U (1 : Matrix n n R) ↦ g.val.val.charpoly) ''
        (j '' f₀.support ∪ twistedNorm (mapEnd hσ) p '' φ₀.support) :=
    Set.image_mono (Set.union_subset_union (Set.image_mono hf) (Set.image_mono hφ)) hP
  obtain ⟨z, ⟨hz_off, hz_root⟩, hz_match⟩ := h_match P (hP_of_support
    (Function.support_mul_subset_left f f') (Function.support_mul_subset_left φ φ')) hPσ
  obtain ⟨w, ⟨hw_off, hw_root⟩, hw_match⟩ := h'_match P (hP_of_support
    (Function.support_mul_subset_right f f') (Function.support_mul_subset_right φ φ')) hPσ
  refine ⟨z * w, ⟨?_, fun γ hγ ↦ ⟨?_, ?_⟩⟩, fun γ r hγ hr ↦ ?_⟩
  · -- `(1 - u) (1 - v) = 1 - (u + v)`.
    have h_off_mul : (1 - u) • z * (1 - v) • w = (1 - u) • (1 : R[X]) * (1 - v) • (1 : R[X]) := by
      rw [hz_off, hw_off]
    grind [smul_mul_smul]
  · -- The determinant of `(z * w)(γ)` is a product of two elements of `D`.
    grind [mul_mem, det_mul]
  · -- `(1 + u (γ - 1)) (1 + v (γ - 1)) = 1 + (u + v) (γ - 1)`.
    obtain ⟨-, hz_norm⟩ := hz_root γ hγ
    obtain ⟨-, hw_norm⟩ := hw_root γ hγ
    have h_norm_mul : twistedNorm (Polynomial.map σ) p (z * w) =
        twistedNorm (Polynomial.map σ) p z * twistedNorm (Polynomial.map σ) p w := by
      simp [twistedNorm_map_eq_prod, Finset.prod_mul_distrib]
    have h_factor : (1 + u • (γ.val.val - 1)) * (1 + v • (γ.val.val - 1)) =
        1 + (u + v) • (γ.val.val - 1) := by
      simp [add_mul, mul_add, smul_smul, huv, mul_comm v u, add_smul, add_assoc]
    rw [h_norm_mul, ← h_factor]
    exact hz_norm.mul hw_norm
  · -- A quotient `r` for `(u + v) z w` is one for `u z` and one for `v w`.
    have hw_off_u : z * u • ((1 - v) • w) = z * u • ((1 - v) • (1 : R[X])) := by
      rw [hw_off]
    have hz_off_v : v • ((1 - u) • z) * w = v • ((1 - u) • (1 : R[X])) * w := by
      rw [hz_off]
    have huzw : u • (z * w) = u • z := by
      simpa [smul_smul, mul_sub, huv] using hw_off_u
    have hvzw : v • (z * w) = v • w := by
      simpa [smul_smul, mul_sub, mul_comm v u, huv] using hz_off_v
    -- multiply the relation for `(u + v) • (z * w)` by `e = u`, and by `e = v`
    have hr_part {e : R} {f₀ : R[X]} (he : e * (u + v) = e) (he_star : star e = e)
        (h_part : e • (z * w) = e • f₀) : IsRootQuotient γ (e • f₀) r.val := by
      rw [← h_part]
      simpa [smul_smul, he, he_star, hu_star, hv_star, IsRootQuotient] using
        congrArg (fun M : Matrix n n R ↦ e • M) hr
    have hu_sum : u * (u + v) = u := by rw [mul_add, hu_idem, huv, add_zero]
    have hv_sum : v * (u + v) = v := by rw [mul_add, mul_comm v u, huv, hv_idem, zero_add]
    have hr_u : IsRootQuotient γ (u • z) r.val := hr_part hu_sum hu_star huzw
    have hr_v : IsRootQuotient γ (v • w) r.val := hr_part hv_sum hv_star hvzw
    simp +contextual [hz_match γ r hγ hr_u, hw_match γ r hγ hr_v]

/-- Let `z(γ)` be invertible, and let `a * z(γ)ᴴ = z(γ)`. Let `γ * N(γ)ᴴ = N(γ)` for
`N = twistedNorm (.map σ) p z = z * σ(z) * ⋯ * σ^(p-1)(z)` (likewise `twistedNorm (mapEnd hσ) p
c = c * σ(c) * ⋯ * σ^(p-1)(c)`), and let `c` conjugate `σ γ` to `γ`. Then the twisted norm of `c` is
`γ` times that of `a⁻¹ * c`. -/
lemma IsRootQuotient.twistedNorm_eq_mul
    (h_norm : IsRootQuotient γ (twistedNorm (Polynomial.map σ) p z) γ)
    (h_conj : γ * c = c * mapEnd hσ γ) (h_root_a : IsRootQuotient γ z a)
    (h_isUnit : IsUnit (aeval γ.val.val z)) :
    twistedNorm (mapEnd hσ) p c = γ * twistedNorm (mapEnd hσ) p (a⁻¹ * c) := by
  -- By induction on `q`, the quotient of the two norms of length `q` is the root for the norm
  -- of `z` of length `q`, whose value at `γ` is a unit. For `q = p` roots are unique.
  have h_quotient_root (q : ℕ) :
      IsUnit (aeval γ.val.val (twistedNorm (.map σ) q z)) ∧
      IsRootQuotient γ (twistedNorm (.map σ) q z)
        ↑(twistedNorm (mapEnd hσ) q c * (twistedNorm (mapEnd hσ) q (a⁻¹ * c))⁻¹) := by
    induction q with
    | zero => simp [twistedNorm, IsRootQuotient]
    | succ q ih =>
      obtain ⟨ih_unit, ih_root⟩ := ih
      -- Apply `σ`, conjugate by `c` back to `γ`, and multiply by the root `a` of `z`.
      have h_unit : IsUnit (c.val.val * σ.mapMatrix (aeval γ.val.val (twistedNorm (.map σ) q z))) :=
        c.val.isUnit.mul (ih_unit.map σ.mapMatrix)
      have h_root :
          IsRootQuotient γ ((twistedNorm (.map σ) q z).map σ * z)
            ((c *
              mapEnd hσ (twistedNorm (mapEnd hσ) q c * (twistedNorm (mapEnd hσ) q (a⁻¹ * c))⁻¹) *
              c⁻¹).val.val * a.val.val) :=
        (isRootQuotient_conj h_conj (isRootQuotient_map hσ ih_root)).mul h_root_a
      have h_succ : twistedNorm (Polynomial.map σ) (q + 1) z =
          (twistedNorm (Polynomial.map σ) q z).map σ * z :=
        (twistedNorm_succ' (mapRingHom σ).toMonoidHom q z).trans (mul_comm _ _)
      rw [h_succ]
      have h_semiconj : SemiconjBy c.val.val (γ.val.val.map σ) γ.val.val :=
        congrArg (fun g : U (1 : Matrix n n R) ↦ g.val.val) h_conj.symm
      simpa [h_isUnit, aeval_semiconj h_semiconj, twistedNorm_succ', mul_assoc,
        map_aeval_matrix] using And.intro h_unit h_root
  obtain ⟨h_unit_p, h_root_p⟩ := h_quotient_root p
  exact eq_mul_of_mul_inv_eq ((existsUnique_isRootQuotient h_unit_p).unique h_root_p h_norm)

end Selmer
