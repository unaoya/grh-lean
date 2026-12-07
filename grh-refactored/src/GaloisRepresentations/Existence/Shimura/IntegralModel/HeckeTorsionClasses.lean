module

public import GaloisRepresentations.Existence.Shimura.TorsionReduction.KernelReduction
public import GaloisRepresentations.Existence.Shimura.IntegralModel.UniversalFamily
public import GaloisRepresentations.Existence.Shimura.ThetaModuli.PELPeriodData

/-!
# Adelic Hecke action on torsion classes

Describe the action of Hecke elements on w-torsion and count the relevant classes.

## Relation to the literature

Source: variant of known. T. Wedhorn, *Congruence relations on some Shimura varieties* (2000).

Known result: Pointwise step of the Eichler–Shimura congruence relation for GU(1,n−1) at a split
place. Only the geometric step is treated here, and it uses no ordinary locus. At each geometric
point of the special fibre, the Frobenius-twisted Hecke neighbour of a subspace depends only on its
sum with one fixed non-zero subspace. Source: Wedhorn, Congruence relations on some Shimura
varieties, J. reine angew. Math. 524 (2000) 43–71; the method follows Katz–Mazur 1985 ch. 13 and
Harris–Taylor 2001 III.4.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction UnitaryGroups Weil

namespace Existence.PEL
end Existence.PEL
namespace Existence.PEL.IsGoodAt
end Existence.PEL.IsGoodAt

@[expose] public section

/-! ## The w-torsion and the action of Hecke elements on adelic torsion -/

namespace Existence.Variety
open AutomorphicForm.Variety ClassField.Variety FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety UnitaryGroups.Variety

open NumberField Matrix IsDedekindDomain HeightOneSpectrum Submodule Nat Set QuadField
  GeneralLinearGroup

section

variable {E n : Type} [Field E] [NumberField E] [Fintype n]

/-- The `w`-torsion of `(𝔸_f / Ô)ⁿ` is a copy of `(𝓞 / w)ⁿ`, and an integral matrix kills a
torsion point exactly when its reduction modulo `w` kills the corresponding vector. -/
lemma exists_residue_torsion_emb (w : HeightOneSpectrum (𝓞 E)) :
    ∃ ρ : (n → ResField w) →ₗ[𝓞 E] AdelicTorsion E n,
      -- (a) `ρ` is injective with image the `w`-torsion
      (⇑ρ).Injective ∧
      ρ.range = Submodule.torsionBySet (𝓞 E) (AdelicTorsion E n) w.asIdeal ∧
      -- (b) integral matrices kill `ρ x` exactly when their reduction kills `x`
      ∀ x : n → ResField w, ∃ v : n → 𝔸f E,
        ρ x = torsionClass v ∧
        ∀ g : Matrix n n (Ô E),
          torsionClass (g.map (fun a : Ô E ↦ a.val) *ᵥ v) = 0 ↔
            x ∈ residueKer (g.map (fun a : Ô E ↦ a.val w)) := by
  -- Let `ϖ` be the uniformiser at `w`. The map `f : c ↦ torsionClass (ϖ⁻¹ c)` on `𝓞ⁿ` (component
  -- at `w` only) has the same kernel as reduction `p` modulo `w`, so it factors through an
  -- injection `ρ` of `(𝓞 / w)ⁿ`.
  have h_class_eq_zero_iff (x : n → Ô E) :
      torsionClass (fun i ↦ singleAdele w (uniformizer w).val⁻¹ * (x i).val) = 0 ↔
        (fun i ↦ reduceAt w (x i)) = 0 := by
    simp_all [funext_iff, mem_Ô, ← and_forall_ne w, ← v_uniformizer_inv_mul_le_one_iff]
  let p : (n → 𝓞 E) →ₗ[𝓞 E] n → ResField w := (Algebra.linearMap (𝓞 E) (ResField w)).compLeft n
  let f : (n → 𝓞 E) →ₗ[𝓞 E] AdelicTorsion E n :=
    torsionClass ∘ₗ (singleAdele w (uniformizer w)⁻¹ • (Algebra.linearMap (𝓞 E) (𝔸f E)).compLeft n)
  have h_ker : f.ker = p.ker := ext fun c ↦ h_class_eq_zero_iff (algebraMap _ _ ∘ c)
  have hp : (⇑p).Surjective := (algebraMap_ResField_surjective w).comp_left
  let ρ : (n → ResField w) →ₗ[𝓞 E] AdelicTorsion E n :=
    p.ker.liftQ f h_ker.ge ∘ₗ (p.quotKerEquivOfSurjective hp).symm.toLinearMap
  have h_inj : (⇑ρ).Injective :=
    ρ.ker_eq_bot.mp (by simp [ρ, LinearMap.ker_comp, ker_liftQ, h_ker])
  have hρ (c : n → 𝓞 E) : ρ (p c) = f c := by simp [ρ]
  refine ⟨ρ, h_inj, ?_, hp.forall.mpr fun c ↦
    ⟨(singleAdele w (uniformizer w)⁻¹ • (Algebra.linearMap (𝓞 E) (𝔸f E)).compLeft n) c, hρ c,
      fun g ↦ ?_⟩⟩
  · -- The image is killed by `w` and has as many elements as the `w`-torsion.
    have h_card : Nat.card (torsionBySet (𝓞 E) (AdelicTorsion E n) w.asIdeal) =
        Nat.card (n → ResField w) := by
      rw [card_torsionBySet_adelicTorsion w.ne_bot, card_fun, card_ResField, card_eq_fintype_card]
    have h_le : ρ.range ≤ torsionBySet (𝓞 E) (AdelicTorsion E n) w.asIdeal := by
      simp +contextual [IsConcreteLE.le_iff, ← map_smul, funext_iff, Algebra.smul_def, h_inj,
        algebraMap_ResField_eq_zero]
    exact SetLike.ext' (Finite.eq_of_subset_of_card_le
      (finite_of_card_ne_zero (h_card.trans_gt card_pos).ne') h_le
      (h_card.trans (card_range_of_injective h_inj).symm).le)
  · -- `using!`: after simp the two sides differ only by unfolding `algebraMap` through `E` and
    -- `reduceAt`, which plain `using` does not do.
    simpa [mulVec_smul, funext_iff, mulVec_apply_eq_sum, residueOrZero, mem_Ô.1] using!
      h_class_eq_zero_iff (g *ᵥ algebraMap _ _ ∘ c)

end

variable {E n : Type} [Field E] [CMBase E] [Fintype n] [DecidableEq n] {D : PEL E} {d₀ : ℕ}
  [HasQuadSubfield d₀ E] {v : n → 𝔸f E} {w : SplitFinPlace E}
  {C : Submodule (ResField w.val) (n → ResField w.val)}

omit [Fintype n] [DecidableEq n] in
/-- An integer `a` of `E` kills the class of `v` in `(𝔸_f / Ô)ⁿ` exactly when
`|a|_u · |v i|_u ≤ 1` for every coordinate `i` and every finite place `u`. -/
lemma smul_torsionClass_eq_zero_iff {a : 𝓞 E} :
    a • torsionClass v = 0 ↔
      ∀ (i : n) (u : HeightOneSpectrum (𝓞 E)), u.intValuation a * Valued.v (v i u) ≤ 1 := by
  rw [← map_smul, torsionClass_eq_zero]
  have h_component (u : HeightOneSpectrum (𝓞 E)) :
      (algebraMap (𝓞 E) (𝔸f E) a) u = algebraMap E (LocField u) (a : E) := rfl
  simp [mem_Ô, Algebra.smul_def, ← v_algebraMap_eq_intValuation, h_component]

/-- If `w` is safe for `I`, then at `w` the inverse of the Hecke element `invHeckeIsogeny w C` is
the matrix `basicCosetRep C`. -/
lemma invHeckeIsogeny_inv_at_eq_basicCosetRep {I : 𝓞 E} (hw : IsSafe I w.val) :
    (invHeckeIsogeny w C)⁻¹.val.map (evalAt w.val) = (basicCosetRep C).val := by
  -- The place below `w` is split, so the central factor is trivial at `w`; the local factor at
  -- `w` is the inverse transpose of the transpose of `basicCosetRep C`, that is its inverse.
  obtain ⟨h_split_disc, -, -⟩ := hw
  obtain ⟨h_isSplit, -⟩ := h_split_disc.isSplit_and_prime_q
  rw [← val_map_apply, invHeckeIsogeny, map_inv, map_mul, map_inv, map_pow, map_inv, map_pow,
    evalAt_centralScalar_of_ne h_isSplit.symm]
  simp [invTransposeGL, transposeGL]

/-- The inverse Hecke element acts trivially at the places other than `w` that do not lie above the
conjugate of the place below `w`. -/
lemma invHeckeIsogeny_inv_mulVec_of_ne {u : FinPlace E} (hu : u ≠ w.val)
    (h_below : u.below (QuadField d₀) ≠ star (w.val.below (QuadField d₀))) (i : n) :
    ((invHeckeIsogeny w C)⁻¹.val *ᵥ v) i u = v i u := by
  -- Both factors of `invHeckeIsogeny` have component `1` at `u`: the central one lives above the
  -- conjugate of the place below `w`, the local one at `w` and its conjugate.
  refine ((evalAt u).map_mulVec (invHeckeIsogeny w C)⁻¹.val v i).trans ?_
  have h_star_ne : star u ≠ w.val := by grind [below_star, star_star]
  rw [← val_map_apply, invHeckeIsogeny, map_inv, map_mul, map_inv, map_pow, map_inv, map_pow,
    evalAt_centralScalar_of_ne h_below, evalAt_conjAtSplit_of_ne _ hu h_star_ne]
  simp

/-- The Hecke element `g = invHeckeIsogeny w C` is a frame for the scalar form `q ^ dim C`: the
matrix `q ^ dim C • gᴴ g` is a scalar unit of the profinite integers. -/
lemma isScalarFrame_invHeckeIsogeny :
    IsScalarFrame (invHeckeIsogeny w C) (w.val.q ^ Module.finrank (ResField w.val) C : ℕ) := by
  set r : ℕ := Module.finrank (ResField w.val) C
  -- `uniformizerNorm w` is the norm to `QuadField d₀` of the uniformiser at `w` and norms keep the
  -- idelic absolute value, so `(uniformizerNorm w ^ r)⁻¹` has absolute value `q ^ r` and
  -- `centralScalar_mem_GU` applies.
  have h_abs : ((w.val.q ^ r : ℕ) : ℚ) =
      finIdeleAbs (((uniformizerNorm w ^ r)⁻¹).map (adeleNorm ℚ (QuadField d₀))) := by
    simp [finIdeleAbs_adeleNorm, norm_locField_eq_q_zpow]
  obtain ⟨h_pos, h_centre_frame⟩ :
      IsScalarFrame (centralScalar (uniformizerNorm w ^ r)⁻¹ : GL n (𝔸f E)) (w.val.q ^ r : ℕ) :=
    (centralScalar_mem_GU (uniformizerNorm w ^ r)⁻¹).2 ((w.val.q ^ r : ℕ) : ℚ) h_abs
  -- The local factor is unitary, so the product is still a frame for `q ^ r • 1`.
  have h_local :
      IsFrameFor ((1 : E) • 1 : Matrix n n E) (conjAtSplit w (transposeGL (basicCosetRep C))) :=
    ⟨1, by simp⟩
  have h_frame : IsFrameFor ((((w.val.q ^ r : ℕ) : ℚ) : E) • 1)
      (centralScalar (uniformizerNorm w ^ r)⁻¹ * conjAtSplit w
        (transposeGL (basicCosetRep C))) := by
    simpa only [one_smul] using (IsFrameFor.mul_iff _ _ h_centre_frame).2 h_local
  exact ⟨h_pos, h_frame⟩

/-- If `w` is safe for the level `𝔑` and the class of `v` is killed by `𝔑`, then the inverse of
the Hecke element `Existence.Variety.invHeckeIsogeny w C` fixes the class of `v`. -/
lemma torsionClass_inv_mulVec_eq_of_mem_levelTorsion
    (C : Submodule (ResField w.val) (D.Index → ResField w.val)) (v : D.Index → 𝔸f E)
    (hw : IsSafe D.level w) (hv : torsionClass v ∈ D.levelTorsion) :
    torsionClass ((invHeckeIsogeny w C)⁻¹.val *ᵥ v) = torsionClass v := by
  -- At every place `u`, the two vectors differ by an integral vector: the matrix is integral and
  -- acts trivially at the places dividing the level.
  simp only [PEL.levelTorsion, mem_torsionBy_iff, smul_torsionClass_eq_zero_iff] at hv
  refine torsionClass_eq_iff.mpr fun i ↦ Subring.mem_iInf.mpr fun u ↦ ?_
  by_cases h𝔑 : D.level ∈ u.asIdeal
  · -- At a place dividing the level the matrix acts trivially, since `w` is safe.
    have hu_ne : u ≠ w.val := by grind [IsSafe]
    obtain ⟨-, -, h_level_conj⟩ := hw
    have h_below : u.below (QuadField d₀) ≠ star (w.val.below (QuadField d₀)) :=
      fun h_eq ↦ h_level_conj u h_eq h𝔑
    simp [-coe_units_inv, invHeckeIsogeny_inv_mulVec_of_ne hu_ne h_below]
  · -- Elsewhere `v` is integral, and so is its image under the integral matrix.
    have hv_int (j : D.Index) : Valued.v (v j u) ≤ 1 := by
      simpa [intValuation_eq_one_iff.mpr h𝔑] using hv j u
    refine ((LocInt u).toSubring.comap (evalAt u)).sub_mem ?_ (hv_int i)
    rw [mulVec_apply_eq_sum]
    obtain ⟨-, h_inv_int⟩ := invHeckeIsogeny_mem_GUPlus w C
    exact sum_mem fun j _ ↦ mul_mem (mem_Ô.mp (h_inv_int i j) u) (hv_int j)

/-- Let `E` be a CM field containing `ℚ(√-d₀)`, with `D.β` the image of `betaK d₀ = (1 + √-d₀)/2`.
Let `w` be a split finite place of `E` that is safe for the level `D.level` (`IsSafe`: the place of
`ℚ(√-d₀)` below `w` is split and prime to the discriminant, and `𝔑` lies neither in `w` nor in any
place above the conjugate place), and let `b` be an integer with `β - b ∈ w` coprime to
`star β - b`. For a vector `v` of finite adeles and a subspace `C` of `k_wⁿ` (`k_w` the residue
field at `w`), suppose `(β - b) ^ N` kills the class `torsionClass v` in `(𝔸f E / Ô E)ⁿ`, and the
inverse of the Hecke matrix `invHeckeIsogeny w C` attached to `C` sends `v` to a vector of class
`0`; then the ideal `w` kills `torsionClass v`. -/
lemma mem_torsionBySet_of_pow_smul_eq_zero_of_torsionClass_inv_mulVec_eq_zero
    (C : Submodule (ResField w.val) (D.Index → ResField w.val)) (v : D.Index → 𝔸f E)
    (hβ : D.β = (algebraMap (𝓞 (QuadField d₀)) (𝓞 E)) (betaK d₀)) (hw : IsSafe D.level w) {b : ℤ}
    (h_coprime : IsCoprime (D.β - b) (star D.β - b)) (hb : D.β - b ∈ w.val.asIdeal) (N : ℕ)
    (hN : (D.β - b) ^ N • torsionClass v = 0)
    (h_zero : torsionClass ((invHeckeIsogeny w C)⁻¹.val *ᵥ v) = 0) :
    torsionClass v ∈ torsionBySet (𝓞 E) (AdelicTorsion E D.Index) w.val.asIdeal := by
  -- An integrality statement, checked place by place: `a • v` is integral at every place `u`.
  simp only [smul_torsionClass_eq_zero_iff, map_pow, torsionClass_eq_zero, mem_Ô,
    mem_torsionBySet_iff, SetLike.coe_sort_coe, Subtype.forall] at hN h_zero ⊢
  intro a ha i u
  rcases eq_or_ne u w with rfl | hu
  · -- At `w`, `v` is `(basicCosetRep C)⁻¹` applied to an integral vector; the simple pole of
    -- this matrix is cancelled by `a ∈ w`.
    have hv_eq : v i w = ((basicCosetRep C)⁻¹.val *ᵥ
        fun j ↦ evalAt _ (((invHeckeIsogeny w C)⁻¹.val *ᵥ v) j)) i := by
      simp [-coe_units_inv, RingHom.map_mulVec, invHeckeIsogeny_inv_at_eq_basicCosetRep hw]
    obtain ⟨⟨-, h_inv_entries, -⟩, -⟩ := basicCosetRep_mem_and_residueKer_eq C
    rw [hv_eq]
    exact mul_le_mul' ((intValuation_le_pow_iff_mem w.val a 1).mpr (by simpa using ha))
      (v_matrix_mul_le h_inv_entries (fun j _ ↦ h_zero j w.val) i i)
  -- At the other places `v` itself is integral.
  refine mul_le_one' (u.intValuation_le_one a) ?_
  by_cases hu_mem : D.β - b ∈ u.asIdeal
  · -- The matrix acts trivially at `u`: if `u` lay above the conjugate place, `w` would contain
    -- both `β - b` and its conjugate, which are coprime.
    have h_below : FinPlace.below (QuadField d₀) u ≠ star (w.val.below (QuadField d₀)) := by
      refine fun h_eq ↦ w.val.isPrime.notMem_of_isCoprime_of_mem h_coprime hb ?_
      have h_mem_iff : betaK d₀ - b ∈ (FinPlace.below (QuadField d₀) u).asIdeal ↔
          betaK d₀ - b ∈ (star (FinPlace.below (QuadField d₀) w.val)).asIdeal := by
        rw [h_eq]
      -- `using!`: simp leaves `RingOfIntegers.mapRingHom` where the goal has `algebraMap` between
      -- the rings of integers, which agree only by unfolding
      have h_iff : D.β - b ∈ u.asIdeal ↔ star D.β - b ∈ w.val.asIdeal := by
        simpa [hβ, ↓D.star_beta] using! h_mem_iff
      exact h_iff.mp hu_mem
    simpa only [invHeckeIsogeny_inv_mulVec_of_ne hu h_below] using h_zero i u
  · -- `β - b` is a unit at `u`, so `v` is integral there by `hN`.
    simpa [intValuation_eq_one_iff.mpr hu_mem] using hN i u

end Existence.Variety
