module

public import AutomorphicTheory.Weil.DualPairIntegrals.MixedModel
public import AutomorphicTheory.ThetaLift.Weil.Unramified.HeckeTransfer
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.SplitTameCharacters
public import NumberTheory.ClassField.HeckeL.NormOneEulerProductProperties
public import AutomorphicTheory.ThetaLift.SiegelWeil.Formula.LagrangianZeroTerms
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.IsotropicLeviRadical
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.IsotropicSplitting

/-!
# Bounds for Lagrangian zero terms

The parabolic acts on the norm of a zero term by a power of the adelic absolute value of its
determinant. The Iwasawa decomposition then gives a bound along the normalised torus.

* `ThetaLift.SiegelWeil.norm_zeroTerm_parabolic_mul` shows that an element `g` with
  `g k = k a` multiplies the norm of the zero term by `√|det a| ^ rank T`.
* `ThetaLift.SiegelWeil.exists_zeroTerm_normalisedTorus_le` bounds the zero term of a second
  splitting along `ThetaLift.SiegelWeil.normalisedTorus T P x`.

## Relation to the literature

Source: undetermined.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

namespace UnitaryGroups.Space
end UnitaryGroups.Space
namespace UnitaryGroups.Space.Splitting
end UnitaryGroups.Space.Splitting
namespace ThetaLift.SiegelWeil.CompleteSplitting
end ThetaLift.SiegelWeil.CompleteSplitting
namespace ThetaLift.SiegelWeil.Lagrangian
end ThetaLift.SiegelWeil.Lagrangian

@[expose] public section

open Weil


open Exchange

noncomputable section

/-!
## Size of the zero term under the parabolic and along the torus

The tool is the Iwasawa decomposition. `P.kAdelic` is the frame `k` in adelic coordinates,
`UnitaryGroups.Core.dyadicDiag x` is the diagonal matrix with `2 ^ x i` at the infinite places and `1` at the
finite ones, and `NumberFields.Core.numInfPlaces E` is the number of infinite places.
-/

namespace ThetaLift.SiegelWeil
open FormalSeries.SiegelWeil UnitaryGroups.SiegelWeil Weil.SiegelWeil

open Matrix Fintype Space Splitting NumberFields.Core UnitaryGroups.Core Real ContinuousLinearMap G Subsingleton

variable {E n m p r : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r]
  {s : n → ℤˣ} {t : m → ℤˣ} {S : Space E n s} {T : Space E m t} {P : CompleteSplitting S p}
  (P' : CompleteSplitting S r)

/-- Let `P` be a complete splitting of `S` with isotropic frame `k`. If `g` acts on the frame by
`a`, that is `g k = k a`, then a left factor `g` multiplies the norm of the zero term along the
Lagrangian of `P` by `√|det a| ^ card m`, where `card m` is the rank of `T`. -/
lemma norm_zeroTerm_parabolic_mul {g : G E s} {a : GL p (𝔸 E)} (hk : P.ActsOnFrame g a.val)
    (g' : G E s) (f : 𝒮 (S.hom T)) :
    ‖P.lagrangian.zeroTerm T (splitWeil S T (g * g', 1) f)‖ =
      √(ideleAbs a.det) ^ card m * ‖P.lagrangian.zeroTerm T (splitWeil S T (g', 1) f)‖ := by
  -- The complement of `P` has rank zero, so the block of `g` on it is `1`. Hence `g` multiplies
  -- the zero term by `√|det a| ^ card m` and a character of norm one.
  have h_scale (φ : 𝒮 (S.hom T)) : (P.homSource T).zeroTerm (splitWeil S T (g, 1) φ) =
      (((AutChar.spaceChar 1 (card m)).val a.det : ℂ)⁻¹ * √(ideleAbs a.det) ^ card m) •
        (P.homSource T).zeroTerm φ := by
    rw [splitWeil, show card n / 2 = card p by simp [P.card_eq],
      P.homSource_zeroTerm_pairWeil T 1 1 g 1 a hk (Subsingleton.elim _ _)]
    simp [Prod.mk_one_one]
  rw [← Prod.mk_one_mul_mk_one, ← rep_apply_apply, zeroTerm_lagrangian_eq_theta,
    zeroTerm_lagrangian_eq_theta, h_scale]
  simp [Circle.norm_coe, abs_of_nonneg]

open UnitaryGroups.Space UnitaryGroups.Space.Splitting in
/-- Let `D` split `V` completely (`V₀` has rank zero). For every `g`, the slice `D.slice x` of
`ω(g) vac` is the vacuum of `V₀` times a nonzero constant `c`, the standard additive character at
`-xᴴ z x / 2` for a hermitian matrix `z`, and `‖vacuumFn (γᴴ x)‖ ^ 2` for an invertible matrix `γ`;
the last factor is a Gaussian times the indicator of a lattice. -/
lemma _root_.UnitaryGroups.Space.Splitting.exists_slice_omega_vacElem_of_isEmpty {n₀ : Type} [Fintype n₀]
    [DecidableEq n₀] [IsEmpty n₀] {s₀ : n₀ → ℤˣ} {V : Space E n s} {V₀ : Space E n₀ s₀}
    (D : V.Splitting V₀ p) (g : G E s) :
    ∃ (c : ℂ) (z : Matrix p p (𝔸 E)) (γ : GL p (𝔸 E)),
      c ≠ 0 ∧
      zᴴ = z ∧
      ∀ x : p → 𝔸 E, D.slice x (V.ω g V.vacElem) =
        (c * stdAddChar E (-(toAdele (2⁻¹ : E) * star x ⬝ᵥ z *ᵥ x)) *
          ‖vacuumFn (γ.valᴴ *ᵥ x)‖ ^ 2) • V₀.vacElem := by
  -- Write `g` as radical times Levi times adapted; the slices of the adapted vacuum are known, and
  -- the other two factors act on slices by a substitution and by the character.
  obtain ⟨c₀, b, γ, g₀, h, h_adapted : D.IsAdapted h 1,
      hg : g = D.radicalElement c₀ b * D.levi (γ, g₀) * h⟩ :=
    D.exists_eq_radicalElement_mul_levi_mul_isAdapted g
  let c := D.sliceVacuumCoefficient h
  have hc_ne := h_adapted.sliceVacuumCoefficient_ne_zero
  have hc (x : p → 𝔸 E) :
      D.slice x (V.ω h V.vacElem) = (c * ‖vacuumFn x‖ ^ 2) • V₀.vacElem := by
    simpa [c] using h_adapted.sliceVacuumCoefficient_spec x
  let z : Matrix p p (𝔸 E) := toAdele (2⁻¹ : E) • (b + bᴴ)
  have hz : zᴴ = z := by simp [z, add_comm]
  have h_sum : z + zᴴ = b + bᴴ := by
    rw [hz, ← add_smul, ← map_add, ← two_mul, mul_inv_cancel₀ two_ne_zero, map_one, one_smul]
  have h_centre : D.radicalElement c₀ b = D.radicalElement 0 z :=
    G.ext_adeleMatrix (by simp only [radicalElement, G.adeleMatrix_ofMatrix, h_sum,
      Subsingleton.elim c₀ 0])
  obtain rfl : g₀ = 1 := G.ext_adeleMatrix (Subsingleton.elim _ _)
  refine ⟨(chiAdelic γ.det)⁻¹ * c, z, γ,
    mul_ne_zero (inv_ne_zero (chiAdelic.toHomUnits γ.det).ne_zero) hc_ne, hz, fun x ↦ ?_⟩
  let ψx : ℂ := stdAddChar E (-(toAdele (2⁻¹ : E) * star x ⬝ᵥ z *ᵥ x))
  calc D.slice x (V.ω g V.vacElem)
      = D.slice x (V.ω (D.radicalElement 0 z) (V.ω (D.levi (γ, 1)) (V.ω h V.vacElem))) := by
        rw [hg, h_centre, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
    _ = ψx • (chiAdelic γ.det)⁻¹ • D.slice (γ.valᴴ *ᵥ x) (V.ω h V.vacElem) := by
        rw [D.slice_omega_radicalElement_zero hz, D.slice_omega_levi, map_one,
          one_apply_eq_self]
    _ = ((chiAdelic γ.det)⁻¹ * c * ψx * ‖vacuumFn (γ.valᴴ *ᵥ x)‖ ^ 2) • V₀.vacElem := by
        rw [hc, smul_smul, smul_smul]
        ring_nf

variable (T P)

/-- The zero term along the Lagrangian of a complete splitting `P` of `S` does not vanish on any
translate of the vacuum vector `vacElem` of `Hom(S, T)` by an element `g` of the group of `S`. -/
lemma norm_zeroTerm_vacElem_pos (g : G E s) :
    0 < ‖P.lagrangian.zeroTerm T (splitWeil S T (g, 1) (vacElem (S.hom T)))‖ := by
  -- Up to a character this is the zero term of the splitting `P.homSource T` of `S.hom T`; only
  -- that splitting and the image of `g` matter.
  suffices (P.homSource T).zeroTerm ((S.hom T).ω (onHom (g, 1)) (S.hom T).vacElem) 0 ≠ 0 by
    simpa [zeroTerm_lagrangian_eq_theta, pairWeil]
  generalize P.homSource T = D, onHom (g, 1) (s' := t) = g
  -- The zero term is the slice at `0`, where the character and the Gaussian take the value `1`.
  obtain ⟨c, z, γ, hc_ne : c ≠ 0, -, h_slice⟩ := D.exists_slice_omega_vacElem_of_isEmpty g
  have h_zero : D.zeroTerm ((S.hom T).ω g (S.hom T).vacElem) =
      c • ((stdSpace E Empty).hom T).vacElem := by
    simpa [slice_zero, vacuumFn] using h_slice 0
  have h_vac : ((stdSpace E Empty).hom T).vacElem 0 = 1 := by
    simp [vacElem_apply_eq_prod_lineTheta (h := fun _ ↦ Subsingleton.elim _ _), Fintype.prod_empty]
  simpa [h_zero, h_vac] using hc_ne

/-- The idele norm is bounded on the ideles that lie in a compact set `C` of adeles. -/
private lemma exists_ideleAbs_le_of_isCompact {F : Type} [Field F] [CMType F] {C : Set (𝔸 F)}
    (hC : IsCompact C) : ∃ R : ℝ, ∀ d : (𝔸 F)ˣ, d.val ∈ C → ideleAbs d ≤ R := by
  -- The ideles in `C` of norm at least `1`, read as `1 × 1` matrices, form a compact set.
  have h_compact : IsCompact {A : GL (Fin 1) (𝔸 F) |
      A.val ∈ (fun d : 𝔸 F ↦ !![d]) '' C ∧ 1 ≤ ideleAbs A.det} :=
    isCompact_setOf_le_ideleAbs_det (hC.image_of_continuous _) one_pos
  obtain ⟨R, hR⟩ := (h_compact.image_of_continuous fun A ↦ ideleAbs A.det).bddAbove
  refine ⟨max R 1, fun d hd ↦ (le_total (ideleAbs d) 1).elim le_max_of_le_right fun h_ge ↦ ?_⟩
  have h_det : (GeneralLinearGroup.scalar (Fin 1) d).det = d := Units.ext (by simp)
  rw [← h_det] at h_ge ⊢
  exact le_max_of_le_left (hR ⟨.scalar (Fin 1) d, ⟨⟨d, hd, by simp [← ext_iff]⟩, h_ge⟩, rfl⟩)

/-- Let `P` and `P'` be complete splittings of `S` into `p` and `r` planes, with frames `k` and
`k'`. Let `Z` be an adelic `r × n` matrix with `Z k' = 1`, and let `K` be a compact set in the group
of `S`. Let `normalisedTorus T P x` be the normalised action of the Levi element `δ(x)` of `P`
(`δ = UnitaryGroups.Core.dyadicDiag`). There is a constant `R` such that, for all `g ∈ K`, all `x`, `u` in
`ℕ ^ p` with `Z g k δ(x) = Z g k δ(u)` and all `f`, the zero term along the Lagrangian of `P'` of
`splitWeil S T (g, 1) (normalisedTorus T P x f)` has norm at most
`R * ‖f‖ * 2 ^ (d * (∑ u - ∑ x) * card m)`. Here `d` is the number of infinite places and `card m`
is the rank of `T`. `splitWeil` is the Weil representation of the pair `(S, T)` on test functions on
`Hom(S, T)`. The zero term along `L` sends `f` to the mean of `θ (ϱ z f)` over the maps `z : S → T`
vanishing on `L`, adelic modulo rational. -/
lemma exists_zeroTerm_normalisedTorus_le {K : Set (G E s)} (Z : Matrix r n (𝔸 E))
    (hZ : Z * P'.kAdelic = 1) (hK : IsCompact K) :
    ∃ R : NNReal, ∀ g ∈ K, ∀ x u : p → ℕ,
      Z * g.adeleMatrix * P.kAdelic * (dyadicDiag fun i : p ↦ x i : GL p (𝔸 E)).val =
        Z * g.adeleMatrix * P.kAdelic * (dyadicDiag fun i : p ↦ u i : GL p (𝔸 E)).val →
      ∀ f : 𝒮 (S.hom T),
        ‖P'.lagrangian.zeroTerm T (splitWeil S T (g, 1) (normalisedTorus T P x f))‖ ≤
          R * ‖f‖ * ((2 ^ Core.numInfPlaces E) ^ (∑ i : p, u i - ∑ i : p, x i : ℤ)) ^ card m := by
  -- Write `g · levi (dyadicDiag x) · κ · k' = k' a` by Iwasawa. Then `det a / det (dyadicDiag u)`
  -- is the determinant of a block matrix that stays in a compact set, and
  -- `norm_zeroTerm_parabolic_mul` moves `a` out.
  let blockDet : G E s × G E s × Matrix p p (𝔸 E) × Matrix p p (𝔸 E) → 𝔸 E := fun (g, κ, b, c) ↦
    (fromBlocks (Z * g.adeleMatrix * (P.lAdelic * cᴴ * P.lCoord) * κ.adeleMatrix * P'.kAdelic)
      (Z * g.adeleMatrix * P.kAdelic) (-P.kCoord * κ.adeleMatrix * P'.kAdelic) b).det
  let box : Set (Matrix p p (𝔸 E)) := Set.matrix (Metric.closedBall 0 1 ×ˢ Ô E)
  have h_box : IsCompact box := isCompact_closedBall_prod_integral.matrix
  obtain ⟨R₁, hR₁⟩ := exists_ideleAbs_le_of_isCompact
    ((hK.prod (isCompact_maxCompact.prod (h_box.prod h_box))).image_of_continuous blockDet)
  -- The maximal compact subgroup acts by operators of bounded norm.
  obtain ⟨R₂, hR₂⟩ : ∃ R₂ : ℝ, ∀ k ∈ (maxCompact E s : Set (G E s)) ×ˢ
      (maxCompact E t : Set (G E t)), ‖splitWeil S T k‖ ≤ R₂ :=
    (pairThetaKer ..).exists_norm_le_of_isCompact (isCompact_maxCompact.prod isCompact_maxCompact)
  refine ⟨(√R₁ ^ card m * (‖P'.lagrangian.zeroTerm T‖ * R₂)).toNNReal, fun g hg x u hu f ↦ ?_⟩
  let δx : GL p (𝔸 E) := dyadicDiag (x ·)
  let δu : GL p (𝔸 E) := dyadicDiag (u ·)
  obtain ⟨κ, hκ, a, -, ha, -⟩ := P'.iwasawa (g * P.levi (δx, 1)) (wt := 0)
  -- Multiply `ha` by `Z` to read off `a`, which is the Schur complement of the lower right block.
  have h_schur : a.val = Z * g.adeleMatrix * (P.lAdelic * δx⁻¹.valᴴ * P.lCoord) * κ.adeleMatrix *
    P'.kAdelic +
      Z * g.adeleMatrix * P.kAdelic * δu.val * P.kCoord * κ.adeleMatrix * P'.kAdelic := by
    rw [← Matrix.one_mul a.val, ← hZ, Matrix.mul_assoc, ← ha]
    simp [δx, δu, ← hu, Splitting.levi, add_comm, Matrix.mul_add, Matrix.add_mul,
      eq_zero iAdelic, ← Matrix.mul_assoc]
  have h_mem : (δu.det⁻¹ * a.det).val ∈ blockDet '' K ×ˢ maxCompact E s ×ˢ box ×ˢ box :=
    ⟨(g, κ, δu⁻¹.val, δx⁻¹.val), ⟨hg, hκ, dyadicDiag_inv_mem u, dyadicDiag_inv_mem x⟩,
      by simp [blockDet, h_schur, det_fromBlocks₂₂ .., ← Matrix.mul_assoc]⟩
  have sqrt_a : √(ideleAbs a.det) ≤ (2 ^ Core.numInfPlaces E) ^ (∑ i, u i) * √R₁ := by
    rw [← mul_inv_cancel_left δu.det a.det, map_mul, sqrt_mul' _ ideleAbs_nonneg_and_ne_zero.1,
      ideleAbs_det_dyadicDiag_natCast u, sqrt_sq (by positivity)]
    grw [hR₁ _ h_mem]
  -- Clear the normalising factor of `normalisedTorus`, which accounts for `∑ i, x i`.
  have h_norm : ‖P'.lagrangian.zeroTerm T (splitWeil S T (g, 1) (normalisedTorus T P x f))‖ =
      (((2 ^ Core.numInfPlaces E : ℝ) ^ ∑ i, x i) ^ card m)⁻¹ *
        ‖P'.lagrangian.zeroTerm T (splitWeil S T (g * P.levi (δx, 1), 1) f)‖ := by
    simp [δx, normalisedTorus, rep_apply_apply]
  suffices h_unscaled : ‖P'.lagrangian.zeroTerm T (splitWeil S T (g * P.levi (δx, 1), 1) f)‖ ≤
      √R₁ ^ card m * (‖P'.lagrangian.zeroTerm T‖ * R₂) * ‖f‖ *
        ((2 ^ Core.numInfPlaces E) ^ ∑ i, u i) ^ card m by
    grw [h_norm, h_unscaled, zpow_natCast_sub_natCast₀ (by positivity), div_pow, ← le_coe_toNNReal]
    exact le_of_eq (by ring)
  calc _ = √(ideleAbs a.det) ^ card m * ‖P'.lagrangian.zeroTerm T (splitWeil S T (κ⁻¹, 1) f)‖ := by
        rw [← norm_zeroTerm_parabolic_mul ha, mul_inv_cancel_right]
    _ ≤ ((2 ^ Core.numInfPlaces E) ^ (∑ i, u i) * √R₁) ^ card m *
          (‖P'.lagrangian.zeroTerm T‖ * (R₂ * ‖f‖)) := by
        grw [sqrt_a, le_opNorm, le_opNorm, hR₂ (κ⁻¹, 1) ⟨inv_mem hκ, one_mem _⟩]
    _ = _ := by ring

end ThetaLift.SiegelWeil

end
