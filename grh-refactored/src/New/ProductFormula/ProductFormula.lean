module

public import Lib.General.MatrixMinors.GramDeterminant
public import New.ProductFormula.TwistedLattice.Index
public import New.ProductFormula.TwistedLattice.Covolume
public import New.ProductFormula.RationalProductFormula

/-!
# Twisted lattices

A twisted lattice on a complex vector space `V` is a family of linear maps `Θ_ξ` from `V` to inner
product spaces, one for each twist `ξ`, with a module of integral vectors at every `ι ∣ p` in each
of these spaces, and coordinates on the space for the trivial twist in which the inner product
has a rational matrix. A twist is a member of an index type `T`, the trivial twist is `1`, and for
each prime `p` some twists are called allowed at `p` (`IsAllowed`). A vector of `V` is integral at
`ι ∣ p` if its images for all twists allowed at `p` are (`integralVectors`), while the covolume
refers to the trivial twist alone. An inner product on `V` and its finite dimension are assumed only
from the definition of the number `Z(ξ)` on.

* `New.TwistedLattice.IndexAtLe`, `New.TwistedLattice.SignedIndexAtLe`,
  `New.TwistedLattice.CovolumeLe`, `New.TwistedLattice.volume`: index
  and covolume of a family in `V`, and the number `Z(ξ) = det (Θ_ξ* Θ_ξ)`.
* `New.TwistedLattice.CovolumeLe.norm_map_det_gram_le`, `New.TwistedLattice.CovolumeLe.sumElim`,
  `New.TwistedLattice.norm_det_mul_det_gram_le_one`: conjugates of Gram determinants, adjoining
  vectors, and valuations of Gram determinants.
* `New.TwistedLattice.covolume_add_index_nonneg_of_signedIndexAtLe`: given an allowed twist `ξ_ι` for each `ι`, a
  lower bound for the covolume of a family in terms of its index, the height of `Z(1) / Z(ξ_ι)`,
  and the sizes and denominators of vectors that complete the family to a basis.

Notions from other files:
* `New.PrimePadicIso`: pairs `ι` of a prime `p = ι.prime` and an isomorphism `ι.iso : ℂ ≃ ℚ̄_p`,
  written `ι ∣ p`. A number `x` is integral at `ι` if `‖ι.iso x‖ ≤ 1`.
* `New.HeightLe c y`: the family `y`, with one complex number for each `ι`, has height at most `c`:
  for some `H ≠ 0`, bounds for all `log |σ H|` and for `log ‖ι (H y_ι)‖` at each prime add up to at
  most `c`.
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

/-- Use the signed index at a place and its conjugate to bound the scaled Gram determinant.
Both integral families are evaluated at the same allowed twist. -/
private lemma norm_padic_scaled_gram_le_of_signedIndexAtLe
    {n n' : ℕ} {y : Fin n → V} {z : Fin n' → V}
    {ι : PrimePadicIso} {ξ : T} (hξ : L.IsAllowed ι.prime ξ) {e : ℝ}
    (he : L.SignedIndexAtLe ι y e) (he_conj : L.SignedIndexAtLe ι.conj y e) {γ : ℂ}
    (hz : ∀ i : Fin n', γ • L.lift ξ (z i) ∈ L.lattice ξ ι)
    (hz_conj : ∀ i : Fin n', γ • L.lift ξ (z i) ∈ L.lattice ξ ι.conj) :
    ‖ι.iso (((‖γ‖ : ℂ) ^ 2) ^ n' * (gram ℂ (L.lift ξ ∘ Sum.elim y z)).det)‖ ≤
      exp (2 * (e * log ι.prime)) := by
  obtain ⟨u, hu_det, hu_mem⟩ := he
  obtain ⟨u', hu'_det, hu'_mem⟩ := he_conj
  have h_int (μ : PrimePadicIso) (w : Matrix (Fin n) (Fin n) ℂ)
      (h_allowed : L.IsAllowed μ.prime ξ)
      (hw : ∀ i : Fin n, ∑ k : Fin n, w i k • y k ∈ L.integralVectors μ) :
      ∀ i : Fin n, ∑ k : Fin n, w i k • L.lift ξ (y k) ∈ L.lattice ξ μ := fun i ↦ by
    simpa using (mem_integralVectors.1 (hw i)) ξ h_allowed
  exact norm_pow_mul_det_gram_le_of_complex_matrix hξ hu_det hu'_det
    (h_int ι u hξ hu_mem) (h_int ι.conj u' hξ hu'_mem) hz hz_conj

/-- Bound the Gram determinant at the trivial twist multiplied by `F 1`, using
the value of `F` at a single allowed twist. The equality of the normalized volumes
`F ξ * L.volume ξ = F 1 * L.volume 1` lets both local estimates use the same twist.
This is the local estimate in `covolume_add_index_nonneg_of_signedIndexAtLe`. -/
lemma norm_padic_mul_det_gram_one_le_of_volume_mul_eq
    {n n' : ℕ} {y : Fin n → V} {z : Fin n' → V}
    (h_card : finrank ℂ V = n + n')
    (ι : PrimePadicIso) (ξ : T) (hξ : L.IsAllowed ι.prime ξ)
    {F γ : T → ℂ} (hF : F ξ * L.volume ξ = F 1 * L.volume 1)
    {e a g : ℝ}
    (he : L.SignedIndexAtLe ι y e) (he_conj : L.SignedIndexAtLe ι.conj y e)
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
  have h_scaled := norm_padic_scaled_gram_le_of_signedIndexAtLe hξ he he_conj hz_int hz_int_conj
  calc ‖ι.iso (F 1 * Gram 1)‖ =
      ‖ι.iso (c ^ n' * Gram ξ)‖ * (‖ι.iso c⁻¹‖ ^ n' * ‖ι.iso (F ξ)‖) := by
        simp only [h_equal, h_expanded, map_mul, norm_mul, map_pow, norm_pow]
    _ ≤ exp (2 * (e * log ι.prime)) * (exp g ^ n' * exp a) := by
      gcongr
    _ = _ := by
      rw [← exp_nat_mul, ← exp_add, ← exp_add]
      congr 1
      ring

/-- A signed local index bound contributes twice its logarithmic sum to the covolume inequality.
Only finite sets of primes containing `S` enter this sum. -/
theorem covolume_add_index_nonneg_of_signedIndexAtLe {n n' : ℕ} {y : Fin n → V} {z : Fin n' → V}
    (h_inj : ∀ ξ : T, Function.Injective (L.lift ξ))
    (h_indep : LinearIndependent ℂ (Sum.elim y z)) (h_card : finrank ℂ V = n + n')
    {θ : PrimePadicIso → T} (hθ : ∀ ι : PrimePadicIso, L.IsAllowed ι.prime (θ ι))
    {c δ b_volume b_short b_denom : ℝ} (hc : L.CovolumeLe y c)
    {e : ℕ → ℝ} (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (he : ∀ ι : PrimePadicIso, L.SignedIndexAtLe ι y (e ι.prime))
    (h_sum : ∀ U : Finset ℕ, (∀ p ∈ U, p.Prime) → S ⊆ U →
      ∑ p ∈ U, e p * log p ≤ δ)
    {γ : T → ℂ} (hγ_ne : ∀ ξ : T, γ ξ ≠ 0)
    (hz_int : ∀ (i : Fin n') (ι : PrimePadicIso) (ξ : T), L.IsAllowed ι.prime ξ →
      γ ξ • L.lift ξ (z i) ∈ L.lattice ξ ι)
    (hz_short : ∀ (i : Fin n') (σ : ℂ ≃+* ℂ), L.normSqAt (z i) σ ≤ exp b_short)
    (hγ : HeightLe b_denom fun ι : PrimePadicIso ↦ ((‖γ (θ ι)‖ : ℂ) ^ 2)⁻¹)
    (hZ : HeightLe b_volume fun ι : PrimePadicIso ↦ L.volume 1 / L.volume (θ ι)) :
    0 ≤ c + 2 * δ + n' * (b_short + b_denom) + b_volume := by
  let Gram (ξ : T) : ℂ := (gram ℂ (L.lift ξ ∘ Sum.elim y z)).det
  have h_gram (ξ : T) : Gram ξ = L.volume ξ * (gram ℂ (Sum.elim y z)).det :=
    det_gram_comp (L.lift ξ) _ (by simpa using h_card)
  have h_factor (ι : PrimePadicIso) : Gram 1 = ((‖γ (θ ι)‖ : ℂ) ^ 2) ^ n' * Gram (θ ι) *
      ((‖γ (θ ι)‖ : ℂ) ^ 2)⁻¹ ^ n' * (L.volume 1 / L.volume (θ ι)) := by
    have hγ_norm : (‖γ (θ ι)‖ : ℂ) ≠ 0 := by simpa using hγ_ne (θ ι)
    have hZ_ne : L.volume (θ ι) ≠ 0 := volume_ne_zero (h_inj (θ ι))
    simp [h_gram, field]
  let X (ι : PrimePadicIso) := ((‖γ (θ ι)‖ : ℂ) ^ 2) ^ n' * Gram (θ ι)
  let Y (ι : PrimePadicIso) := ((‖γ (θ ι)‖ : ℂ) ^ 2)⁻¹ ^ n' *
    (L.volume 1 / L.volume (θ ι))
  have h_local (ι : PrimePadicIso) : ‖ι.iso (X ι)‖ ≤ ((ι.prime : ℕ) : ℝ) ^ (2 * e ι.prime) := by
    rw [rpow_def_of_pos (mod_cast ι.prime.prop.pos), mul_comm (log _), mul_assoc]
    exact norm_padic_scaled_gram_le_of_signedIndexAtLe (hθ ι) (he ι) (he ι.conj)
      (fun i ↦ hz_int i ι (θ ι) (hθ ι)) (fun i ↦ hz_int i ι.conj (θ ι) (hθ ι))
  have hY : HeightLe (n' * b_denom + b_volume) Y := (hγ.pow n').mul hZ
  have h_ne : Gram 1 ≠ 0 :=
    det_gram_ne_zero_iff_linearIndependent.2 (h_indep.map_injOn _ (h_inj 1).injOn)
  have h_conj (σ : ℂ ≃+* ℂ) : ‖σ (Gram 1)‖ ≤ exp (c + n' * b_short) :=
    (hc.sumElim hz_short).norm_map_det_gram_le σ
  have h_total := hY.neg_le_of_norm_map_le_mul_of_local_norm_le (x := X)
    (e := fun p ↦ 2 * e p) S hS h_ne
    (fun ι ↦ by simpa only [X, Y, mul_assoc] using (h_factor ι).symm) h_local
    (b := 2 * δ) (fun U hU hSU ↦ by
      simpa [mul_assoc, ← mul_sum] using mul_le_mul_of_nonneg_left (h_sum U hU hSU) zero_le_two)
    h_conj
  linarith

end Twist

end TwistedLattice

end New

end
