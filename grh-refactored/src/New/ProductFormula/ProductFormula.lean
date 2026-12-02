module

public import Lib.General.MatrixMinors.GramDeterminant
public import New.ProductFormula.CoordinateGram
public import New.ProductFormula.TwistedLattice.Covolume
public import New.ProductFormula.RationalProductFormula

/-!
# Twisted lattices

A twisted lattice on a complex vector space `V` is a family of linear maps `Θ_ξ` from `V` to inner
product spaces, one for each twist `ξ`, with a module of integral vectors at every `ι ∣ p` in each
of these spaces, and coordinates on the space for the trivial twist in which the inner product
has a rational matrix. A twist is a member of an index type `T`, the trivial twist is `1`, and for
each prime `p` some twists are called allowed at `p` (`IsAllowed`). At an allowed twist the
finite-place bounds use the integral lattice in its lift space. The covolume uses the trivial twist.
The definition of `Z(ξ)` assumes that `V` has a finite-dimensional inner product.

* `New.TwistedLattice.CovolumeLe`, `New.TwistedLattice.volume`: the covolume of a family in `V`
  and the number `Z(ξ) = det (Θ_ξ* Θ_ξ)`.
* `New.TwistedLattice.nnnorm_padic_scaled_det_gram_le_minorNorm_mul`: bound a scaled Gram
  determinant by the product of full-family minor norms at conjugate embeddings.
* `New.TwistedLattice.CovolumeLe.norm_map_det_gram_le`, `New.TwistedLattice.CovolumeLe.sumElim`,
  `New.TwistedLattice.norm_det_mul_det_gram_le_one`: conjugates of Gram determinants, adjoining
  vectors, and valuations of Gram determinants.
* `New.TwistedLattice.norm_padic_mul_det_gram_one_le_of_volume_mul_eq`: the p-adic bound for
  the normalized Gram determinant, using one allowed twist and its conjugate embedding.

Notions from other files:
* `New.PrimePadicIso`: pairs `ι` of a prime `p = ι.prime` and an isomorphism `ι.iso : ℂ ≃ ℚ̄_p`,
  written `ι ∣ p`. A number `x` is integral at `ι` if `‖ι.iso x‖ ≤ 1`.
* `New.formGram G v`: the matrix of the products `v_i* G v_k`.

## Relation to the literature

Size-versus-divisibility bounds for a determinant are known in the literature. Related work: Bost,
Algebraic leaves of algebraic foliations over number fields, 2001; Laurent, Linear forms in two
logarithms and interpolation determinants, 1994.
-/

@[expose] public section

noncomputable section

namespace New

open Finset Matrix Module Real Submodule InnerProductSpace ComplexOrder

namespace TwistedLattice

section Twist

variable {V T : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V] [One T]
  (L : TwistedLattice V T)

/-- The number `Z(ξ) = det (Θ_ξ* Θ_ξ)`, the Gram determinant of the images of an orthonormal basis
of `V`. -/
def volume (ξ : T) : ℂ := (L.lift ξ).normDet ^ 2

variable {L}

lemma volume_ne_zero {ξ : T} (h_inj : Function.Injective (L.lift ξ)) : L.volume ξ ≠ 0 := by
  simp [volume, LinearMap.normDet_eq_zero_iff_ker_ne_bot, LinearMap.ker_eq_bot.2 h_inj]

section

omit [Module.Finite ℂ V]

/-- **Gram determinants, valuations.** Let `L` be a twisted lattice on `V` with maps
`Θ_ξ = L.lift ξ`. Let `ι` consist of a prime `p` and an isomorphism `ι.iso : ℂ ≃ ℚ̄_p`, and let
`ῑ z = ι z̄`. Let `ξ` be allowed at `p`. If `u` takes the vectors `Θ_ξ w_i` to vectors integral at
`ι` and `u'` takes them to vectors integral at `ῑ`, then
`‖ι (conj (det u') · Gram(ξ) · det u)‖ ≤ 1`, where `Gram(ξ) = det ⟨Θ_ξ w_i, Θ_ξ w_k⟩`. -/
lemma norm_det_mul_det_gram_le_one {ι : PrimePadicIso} {ξ : T} (hξ : L.IsAllowed ι.prime ξ)
    {S : Type} [Fintype S] [DecidableEq S] {w : S → V} {u u' : Matrix S S ℂ}
    (hu : ∀ i : S, ∑ k : S, u i k • L.lift ξ (w k) ∈ L.lattice ξ ι)
    (hu' : ∀ i : S, ∑ k : S, u' i k • L.lift ξ (w k) ∈ L.lattice ξ ι.conj) :
    ‖ι.conj.iso u'.det‖ * ‖ι.iso (gram ℂ (L.lift ξ ∘ w)).det‖ * ‖ι.iso u.det‖ ≤ 1 := by
  rw [ι.conj_snd_apply]
  exact norm_det_mul_det_gram_mul_det_le_one ι.iso.toRingHom fun i k ↦
    L.norm_inner_le_one ι hξ _ (hu' i) _ (hu k)

/-- Estimate the Gram determinant using the coordinates of the lifted family at one
allowed twist. Both coordinate lattices refer to that same twist. -/
lemma nnnorm_padic_det_gram_le_minorNorm_mul
    {ι : PrimePadicIso} {ξ : T} (hξ : L.IsAllowed ι.prime ξ)
    {S J J' : Type} [Fintype S] [DecidableEq S] [Fintype J] [Fintype J']
    (c : L.Space ξ →ₗ[ℂ] J → ℂ) (c' : L.Space ξ →ₗ[ℂ] J' → ℂ)
    (h_coord : coordinateLattice ι c = L.lattice ξ ι)
    (h_coord' : coordinateLattice ι.conj c' = L.lattice ξ ι.conj) (w : S → V) :
    ‖ι.iso (gram ℂ (L.lift ξ ∘ w)).det‖₊ ≤
      coordinateMinorNorm ι (c.comp (L.lift ξ)) w *
        coordinateMinorNorm ι.conj (c'.comp (L.lift ξ)) w :=
  nnnorm_padic_det_gram_le_coordinateMinorNorm_mul ι c c'
    (fun u hu v hv ↦ L.norm_inner_le_one ι hξ u (h_coord' ▸ hu) v (h_coord ▸ hv))
    (L.lift ξ ∘ w)

/-- Complete the family with rows that become integral after multiplication by a single scalar.
At the two conjugate embeddings, only the maximal minor norms of the original family remain. -/
lemma nnnorm_padic_scaled_det_gram_le_minorNorm_mul
    {ι : PrimePadicIso} {ξ : T} (hξ : L.IsAllowed ι.prime ξ)
    {n n' : ℕ} {J J' : Type} [Fintype J] [Fintype J']
    (c : L.Space ξ →ₗ[ℂ] J → ℂ) (c' : L.Space ξ →ₗ[ℂ] J' → ℂ)
    (h_coord : coordinateLattice ι c = L.lattice ξ ι)
    (h_coord' : coordinateLattice ι.conj c' = L.lattice ξ ι.conj)
    (y : Fin n → V) (z : Fin n' → V) {γ : ℂ}
    (hz : ∀ i, γ • L.lift ξ (z i) ∈ L.lattice ξ ι)
    (hz' : ∀ i, γ • L.lift ξ (z i) ∈ L.lattice ξ ι.conj) :
    ‖ι.iso (((‖γ‖ : ℂ) ^ 2) ^ n' * (gram ℂ (L.lift ξ ∘ Sum.elim y z)).det)‖₊ ≤
      coordinateMinorNorm ι (c.comp (L.lift ξ)) y *
        coordinateMinorNorm ι.conj (c'.comp (L.lift ξ)) y := by
  have h_block {K : Type} [Fintype K] (μ : PrimePadicIso) (d : L.Space ξ →ₗ[ℂ] K → ℂ) :
      coordinateMinorNorm μ (d.comp (L.lift ξ)) (Sum.elim y z) ≤
        coordinateMinorNorm μ (d.comp (L.lift ξ)) y *
          coordinateMinorNorm μ (d.comp (L.lift ξ)) z := by
    let f := d.comp (L.lift ξ)
    have h : coordinateMatrix f (Sum.elim y z) =
        fromRows (coordinateMatrix f y) (coordinateMatrix f z) := by
      ext (i | i) j <;> rfl
    simpa only [coordinateMinorNorm, h, f] using
      maximalMinorNorm_fromRows_le μ (coordinateMatrix f y) (coordinateMatrix f z)
  have h_short {K : Type} [Fintype K] (μ : PrimePadicIso) (d : L.Space ξ →ₗ[ℂ] K → ℂ)
      (hd : coordinateLattice μ d = L.lattice ξ μ)
      (h : ∀ i, γ • L.lift ξ (z i) ∈ L.lattice ξ μ) :
      ‖μ.iso γ‖₊ ^ n' * coordinateMinorNorm μ (d.comp (L.lift ξ)) z ≤ 1 := by
    unfold coordinateMinorNorm
    have h_scaled := maximalMinorNorm_smul μ γ (coordinateMatrix (d.comp (L.lift ξ)) z)
    rw [Fintype.card_fin] at h_scaled
    rw [← h_scaled]
    refine maximalMinorNorm_le_one μ fun i j ↦ ?_
    have hi := (coordinateLattice_mem_iff μ d _).1 (hd.symm ▸ h i) j
    simpa only [LinearMap.map_smul, coordinateMatrix, Matrix.of_apply, Matrix.smul_apply,
      LinearMap.comp_apply, Pi.smul_apply] using hi
  let v := Sum.elim y z
  have h_gram := (nnnorm_padic_det_gram_le_minorNorm_mul hξ c c' h_coord h_coord' v).trans
    (mul_le_mul_of_nonneg (h_block ι c) (h_block ι.conj c') zero_le zero_le)
  have h_γ : (‖γ‖ : ℂ) ^ 2 = starRingEnd ℂ γ * γ := (Complex.conj_mul' γ).symm
  let Ny := coordinateMinorNorm ι (c.comp (L.lift ξ)) y
  let Nz := coordinateMinorNorm ι (c.comp (L.lift ξ)) z
  let Ny' := coordinateMinorNorm ι.conj (c'.comp (L.lift ξ)) y
  let Nz' := coordinateMinorNorm ι.conj (c'.comp (L.lift ξ)) z
  calc
    _ = (‖ι.conj.iso γ‖₊ ^ n' * ‖ι.iso γ‖₊ ^ n') * ‖ι.iso (gram ℂ (L.lift ξ ∘ v)).det‖₊ := by
      simp only [h_γ, map_mul, map_pow, nnnorm_mul, nnnorm_pow, mul_pow, ← ι.conj_snd_apply, v]
    _ ≤ (‖ι.conj.iso γ‖₊ ^ n' * ‖ι.iso γ‖₊ ^ n') * ((Ny * Nz) * (Ny' * Nz')) :=
      mul_le_mul_of_nonneg_left h_gram zero_le
    _ = (Ny * Ny') * ((‖ι.iso γ‖₊ ^ n' * Nz) * (‖ι.conj.iso γ‖₊ ^ n' * Nz')) := by ac_rfl
    _ ≤ _ := by
      have h_short_mul := mul_le_mul_of_nonneg (h_short ι c h_coord hz)
        (h_short ι.conj c' h_coord' hz') zero_le zero_le
      exact mul_le_of_le_one_right zero_le (h_short_mul.trans_eq (one_mul _))

/-- The Gram determinant bound also applies to complex matrices carrying the family to integral
vectors. Their bound `a` on the determinant valuation may be negative. -/
lemma norm_pow_mul_det_gram_le_of_complex_matrix {n n' : ℕ} {y : Fin n → V}
    {z : Fin n' → V} {ι : PrimePadicIso} {ξ : T} (hξ : L.IsAllowed ι.prime ξ) {a : ℝ}
    {u u' : Matrix (Fin n) (Fin n) ℂ}
    (hu_det_bound : ((ι.prime : ℕ) : ℝ) ^ (-a) ≤ ‖ι.iso u.det‖)
    (hu'_det_bound : ((ι.prime : ℕ) : ℝ) ^ (-a) ≤ ‖ι.conj.iso u'.det‖)
    (hu : ∀ i : Fin n, ∑ k : Fin n, u i k • L.lift ξ (y k) ∈ L.lattice ξ ι)
    (hu' : ∀ i : Fin n, ∑ k : Fin n, u' i k • L.lift ξ (y k) ∈ L.lattice ξ ι.conj)
    {γ : ℂ} (hz : ∀ i : Fin n', γ • L.lift ξ (z i) ∈ L.lattice ξ ι)
    (hz' : ∀ i : Fin n', γ • L.lift ξ (z i) ∈ L.lattice ξ ι.conj) :
    ‖ι.iso (((‖γ‖ : ℂ) ^ 2) ^ n' * (gram ℂ (L.lift ξ ∘ Sum.elim y z)).det)‖ ≤
      exp (2 * (a * log ι.prime)) := by
  let extend (w : Matrix (Fin n) (Fin n) ℂ) :=
    fromBlocks w 0 0 (γ • (1 : Matrix (Fin n') (Fin n') ℂ))
  have h_extend (μ : PrimePadicIso) (w : Matrix (Fin n) (Fin n) ℂ)
      (hw : ∀ i : Fin n, ∑ k : Fin n, w i k • L.lift ξ (y k) ∈ L.lattice ξ μ)
      (hzμ : ∀ i : Fin n', γ • L.lift ξ (z i) ∈ L.lattice ξ μ) :
      (extend w).det = w.det * γ ^ n' ∧
        ∀ i : Fin n ⊕ Fin n',
          ∑ k : Fin n ⊕ Fin n', extend w i k • L.lift ξ (Sum.elim y z k) ∈
            L.lattice ξ μ := by
    refine ⟨by simp [extend], ?_⟩
    rintro (i | i)
    · simpa [extend] using hw i
    · simpa [extend, one_apply] using hzμ i
  let v := extend u
  let v' := extend u'
  obtain ⟨hv_det, hv_mem⟩ := h_extend ι u hu hz
  obtain ⟨hv'_det, hv'_mem⟩ := h_extend ι.conj u' hu' hz'
  set Gram : ℂ := (gram ℂ (L.lift ξ ∘ Sum.elim y z)).det
  have h_int : ‖ι.conj.iso v'.det‖ * ‖ι.iso Gram‖ * ‖ι.iso v.det‖ ≤ 1 :=
    norm_det_mul_det_gram_le_one hξ hv_mem hv'_mem
  set β : ℝ := a * log ι.prime with hβ
  have h_exp : exp (-β) = ((ι.prime : ℕ) : ℝ) ^ (-a) := by
    rw [rpow_def_of_pos (mod_cast ι.prime.prop.pos), mul_neg, mul_comm, hβ]
  have hu_det : exp (-β) ≤ ‖ι.iso u.det‖ := h_exp.trans_le hu_det_bound
  have hu'_det : exp (-β) ≤ ‖ι.conj.iso u'.det‖ := h_exp.trans_le hu'_det_bound
  calc ‖ι.iso (((‖γ‖ : ℂ) ^ 2) ^ n' * Gram)‖
      = ‖ι.conj.iso γ‖ ^ n' * ‖ι.iso Gram‖ * ‖ι.iso γ‖ ^ n' := by
        simp [← Complex.conj_mul', mul_pow, mul_right_comm]
    _ = exp (2 * β) *
          (exp (-β) * ‖ι.conj.iso γ‖ ^ n' * ‖ι.iso Gram‖ * (exp (-β) * ‖ι.iso γ‖ ^ n')) := by
        rw [two_mul, Real.exp_add, Real.exp_neg]
        field_simp
    _ ≤ exp (2 * β) * (‖ι.conj.iso v'.det‖ * ‖ι.iso Gram‖ * ‖ι.iso v.det‖) := by
        simp only [v, v', hv_det, hv'_det, map_mul, map_pow, norm_mul, norm_pow]
        gcongr
    _ ≤ exp (2 * β) := mul_le_of_le_one_right (exp_nonneg _) h_int

end

/-- Bound the Gram determinant at the trivial twist multiplied by `F 1`, using
the value of `F` at a single allowed twist. The equality of the normalized volumes
`F ξ * L.volume ξ = F 1 * L.volume 1` allows the Gram determinant and reciprocal
bounds to be evaluated at the same twist. For the Gram bound, take the product of the
full-family minor bounds at the two conjugate embeddings. -/
lemma norm_padic_mul_det_gram_one_le_of_volume_mul_eq
    {n n' : ℕ} {y : Fin n → V} {z : Fin n' → V}
    (h_card : finrank ℂ V = n + n')
    (ι : PrimePadicIso) (ξ : T) (hξ : L.IsAllowed ι.prime ξ)
    {F γ : T → ℂ} (hF : F ξ * L.volume ξ = F 1 * L.volume 1)
    {e a g : ℝ}
    {J J' : Type} [Fintype J] [Fintype J']
    (coords : L.Space ξ →ₗ[ℂ] J → ℂ) (coords_conj : L.Space ξ →ₗ[ℂ] J' → ℂ)
    (h_coords : coordinateLattice ι coords = L.lattice ξ ι)
    (h_coords_conj : coordinateLattice ι.conj coords_conj = L.lattice ξ ι.conj)
    (he : (coordinateMinorNorm ι (coords.comp (L.lift ξ)) y : ℝ) ≤
      ((ι.prime : ℕ) : ℝ) ^ e)
    (he_conj : (coordinateMinorNorm ι.conj (coords_conj.comp (L.lift ξ)) y : ℝ) ≤
      ((ι.prime : ℕ) : ℝ) ^ e)
    (hγ_ne : γ ξ ≠ 0)
    (hz_int : ∀ i : Fin n', γ ξ • L.lift ξ (z i) ∈ L.lattice ξ ι)
    (hz_int_conj : ∀ i : Fin n', γ ξ • L.lift ξ (z i) ∈ L.lattice ξ ι.conj)
    (hF_loc : ‖ι.iso (F ξ)‖ ≤ exp a)
    (hγ_loc : ‖ι.iso ((‖γ ξ‖ : ℂ) ^ 2)⁻¹‖ ≤ exp g) :
    ‖ι.iso (F 1 * (gram ℂ (L.lift 1 ∘ Sum.elim y z)).det)‖ ≤
      exp (2 * e * log ι.prime + n' * g + a) := by
  let Gram (ζ : T) : ℂ := (gram ℂ (L.lift ζ ∘ Sum.elim y z)).det
  have h_gram (ζ : T) : Gram ζ = L.volume ζ * (gram ℂ (Sum.elim y z)).det :=
    det_gram_comp (L.lift ζ) _ (by simpa using h_card)
  have h_equal : F 1 * Gram 1 = F ξ * Gram ξ := by
    simpa only [h_gram, mul_assoc] using congrArg (· * (gram ℂ (Sum.elim y z)).det) hF.symm
  let c : ℂ := (‖γ ξ‖ : ℂ) ^ 2
  have hc : c ≠ 0 := by simp [c, hγ_ne]
  have h_cancel : c ^ n' * c⁻¹ ^ n' = 1 := by rw [← mul_pow, mul_inv_cancel₀ hc, one_pow]
  have h_expanded : F ξ * Gram ξ = (c ^ n' * Gram ξ) * (c⁻¹ ^ n' * F ξ) := by
    calc _ = (c ^ n' * c⁻¹ ^ n') * (F ξ * Gram ξ) := by rw [h_cancel, one_mul]
      _ = _ := by ac_rfl
  have h_minors := nnnorm_padic_scaled_det_gram_le_minorNorm_mul hξ coords coords_conj
    h_coords h_coords_conj y z hz_int hz_int_conj
  have hp : 0 < ((ι.prime : ℕ) : ℝ) := by exact_mod_cast ι.prime.prop.pos
  have h_scaled : ‖ι.iso (c ^ n' * Gram ξ)‖ ≤ exp (2 * (e * log ι.prime)) := by
    calc
      _ ≤ (coordinateMinorNorm ι (coords.comp (L.lift ξ)) y : ℝ) *
          (coordinateMinorNorm ι.conj (coords_conj.comp (L.lift ξ)) y : ℝ) := by
            simpa only [NNReal.coe_mul, coe_nnnorm, c, Gram] using (NNReal.coe_le_coe.mpr h_minors)
      _ ≤ ((ι.prime : ℕ) : ℝ) ^ e * ((ι.prime : ℕ) : ℝ) ^ e :=
        mul_le_mul he he_conj (by positivity) (by positivity)
      _ = _ := by
        simp only [rpow_def_of_pos hp, ← exp_add]
        congr 1
        ring
  calc ‖ι.iso (F 1 * Gram 1)‖ =
      ‖ι.iso (c ^ n' * Gram ξ)‖ * (‖ι.iso c⁻¹‖ ^ n' * ‖ι.iso (F ξ)‖) := by
        simp only [h_equal, h_expanded, map_mul, norm_mul, map_pow, norm_pow]
    _ ≤ exp (2 * (e * log ι.prime)) * (exp g ^ n' * exp a) := by
      gcongr
    _ = _ := by
      rw [← exp_nat_mul, ← exp_add, ← exp_add]
      congr 1
      ring


end Twist

end TwistedLattice

end New

end
