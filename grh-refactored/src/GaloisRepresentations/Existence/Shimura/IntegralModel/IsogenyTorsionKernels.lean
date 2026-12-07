module

public import GaloisRepresentations.Existence.Shimura.TorsionReduction.KernelReduction
public import GaloisRepresentations.Existence.Shimura.IntegralModel.UniversalFamily
public import GaloisRepresentations.Existence.Shimura.ThetaModuli.PELPeriodData
public import GaloisRepresentations.Existence.Shimura.IntegralModel.HeckeTorsionClasses
public import GaloisRepresentations.Existence.General.Geometry.PicardGroup

/-!
# Torsion kernels of Hecke isogenies

Use density of torsion sections and the prime factors of the multiplier to compare kernels.

## Relation to the literature

Source: variant of known. T. Wedhorn, *Congruence relations on some Shimura varieties* (2000).
-/

open Analysis AutomorphicForm ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction UnitaryGroups Weil

namespace Existence.PEL
end Existence.PEL
namespace Existence.PEL.IsGoodAt
end Existence.PEL.IsGoodAt

@[expose] public section

/-!
## Reductions of Frobenius twists of Hecke neighbours

Take a point of level one over a valuation subring of ℂ. Let w be the split place below its
reduction to an algebraically closed residue field, good for `D` and safe. The point has one Hecke
neighbour for each subspace A of k_wⁿ. Reduce it to that field and twist by the Frobenius of
exponent q ^ (n - dim A). Under a further condition on `D.β`, for some nonzero subspace W, the
result depends only on A + W.
-/

section CongruenceStep

open Module Matrix CategoryTheory FiniteField NumberField Over CartesianMonoidalCategory
  ThetaObject Obj Pic QuadField IsGroupBaseChange Category AddSubgroup AlgebraicGeometry

namespace Existence.Variety
open AutomorphicForm.Variety ClassField.Variety FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety UnitaryGroups.Variety

/-! ### Counting fibres, torsion bounds and Frobenius on residue fields -/

/-- For a homomorphism `Φ` from a finite group `G`, `n` times the number of elements of the fibre
of `Φ` over `a` is `n * |G| / |Φ.range|` if `a` is in the range of `Φ`, and `0` otherwise. -/
lemma mul_card_preimage_singleton {G H : Type} [AddCommGroup G] [AddCommGroup H] [Finite G]
    (Φ : G →+ H) (n : ℕ) (a : H) [Decidable (a ∈ Φ.range)] :
    n * Nat.card (Φ ⁻¹' {a}) = if a ∈ Φ.range then n * Nat.card G / Nat.card Φ.range else 0 := by
  split_ifs with ha
  · obtain ⟨v, rfl⟩ := ha
    rw [Nat.card_congr (Φ.fiberEquivKer v), ← index_ker, ← Φ.ker.card_mul_index]
    simp [← mul_assoc, index_ne_zero_of_finite]
  · simp [Set.preimage_singleton_eq_empty.2 ha]

variable {E k : Type} [Field E] [CMBase E] [Field k] {D : PEL E}

/-- A torsion class killed by `(invHeckeIsogeny w C)⁻¹` is killed by `q ^ dim C`, where `q` is the
norm of `w`. -/
lemma q_pow_smul_torsionClass_eq_zero {d₀ : ℕ} [HasQuadSubfield d₀ E] {w : SplitFinPlace E}
    {C : Submodule (ResField w.val) (D.Index → ResField w.val)} {v : D.Index → 𝔸f E}
    (hv : torsionClass ((invHeckeIsogeny w C)⁻¹.val *ᵥ v) = 0) :
    w.val.q ^ finrank (ResField w.val) C • torsionClass v = 0 := by
  -- With `γ = (invHeckeIsogeny w C)⁻¹`, the scalar `q ^ dim C` is an integral matrix times `γ`.
  obtain ⟨-, ε, hε⟩ :
      IsScalarFrame (invHeckeIsogeny w C) (w.val.q ^ finrank (ResField w.val) C : ℕ) :=
    isScalarFrame_invHeckeIsogeny
  obtain ⟨-, h_inv_int⟩ := invHeckeIsogeny_mem_GUPlus w C
  set A : Matrix D.Index D.Index (𝔸f E) :=
    (invHeckeIsogeny w C)⁻¹.valᴴ * finAdeleIncl ℚ E ε • 1 with hA
  have h_int (i j : D.Index) : A i j ∈ Ô E := by
    simp [A, mul_mem, star_mem_Ô, h_inv_int, -coe_units_inv]
  have h_zero : torsionClass (A *ᵥ (invHeckeIsogeny w C)⁻¹.val *ᵥ v) = 0 :=
    torsionClass_mulVec_eq_zero h_int hv
  rw [mulVec_mulVec, hA, gram_inv_of_gram_eq hε] at h_zero
  simpa [map_smul', ← map_nsmul, smul_mulVec] using h_zero

/-- If `D.β - b` vanishes in a field of characteristic `l`, then `l ^ n` divides the `n`-th power
of its norm `(D.β - b) * (star D.β - b)`, so that power kills the `l ^ n`-torsion. -/
lemma pow_smul_conj_pow_smul_eq_zero {d₀ : ℕ} [HasQuadSubfield d₀ E]
    (hβ : D.β = algebraMap (𝓞 (QuadField d₀)) (𝓞 E) (betaK d₀)) {l : ℕ} [CharP k l]
    {ρ : 𝓞 E →+* k} {b : ℤ} (hb : D.β - b ∈ RingHom.ker ρ) {N : Type} [AddCommGroup N]
    [Module (𝓞 E) N] {n : ℕ} {s : N} (hs : l ^ n • s = 0) :
    (D.β - b) ^ n • (star D.β - b) ^ n • s = 0 := by
  have h_norm : ((|Algebra.norm ℤ (betaK d₀ - b)| : ℤ) : 𝓞 E) = (D.β - b) * (star D.β - b) := by
    simpa [← hβ, ← D.star_beta] using
      congrArg (algebraMap (𝓞 (QuadField d₀)) (𝓞 E)) (absNorm_span_eq_mul_star d₀ (betaK d₀ - b))
  obtain ⟨i, hi⟩ : (l : ℤ) ∣ Algebra.norm ℤ (betaK d₀ - b) := by
    simpa [CharP.intCast_eq_zero_iff] using
      Ideal.mem_of_dvd (RingHom.ker ρ) ⟨star D.β - b, h_norm⟩ hb
  have hl : (l : 𝓞 E) ^ n • s = 0 := mod_cast hs
  rw [← mul_smul, ← mul_pow, ← h_norm]
  simp [hi, mul_pow, ← mul_comm i, mul_smul, hl]

/-- Raising to a power of the norm `q` of `w` fixes the residue field of `w`, so it does not
change a ring map with kernel `w`. -/
lemma iterateFrobenius_comp_eq_of_ker_eq {w : FinPlace E} {ρ : 𝓞 E →+* k}
    (h_ker : w.asIdeal = RingHom.ker ρ) {l f r : ℕ} [Fact l.Prime] [CharP k l]
    (h_pow : l ^ f = w.q ^ r) : (iterateFrobenius k l f).comp ρ = ρ := by
  ext c
  have := Fintype.ofFinite (ResField w)
  have h_mem : c ^ w.q ^ r - c ∈ w.asIdeal := by
    simp [← card_ResField, ← algebraMap_ResField_eq_zero, pow_card_pow]
  simpa [h_ker, iterateFrobenius, h_pow, sub_eq_zero] using h_mem

variable {Z : Scheme} {τ : Z ⟶ Spec (CommRingCat.of (𝓞 E))} {X : ThetaFamily D Z τ}

/-- The torsion sections are dense in the kernel of an isogeny `ψ`, so a number `μ` that kills the
torsion sections of the kernel kills all its points. -/
lemma comp_nsmul_id_eq_zero_of_torsionPoint {V : ValuationSubring ℂ}
    {y y' : ThetaObject X (Spec (CommRingCat.of V))} (e : y.FullLevelStructure)
    (ψ : y.groupScheme ⟶ y'.groupScheme) [IsIsogeny ψ] {μ : ℕ}
    (h_tor : ∀ s : AdelicTorsion E D.Index, e.torsionPoint s ≫ ψ = 0 → μ • s = 0)
    {T : Over (Spec (CommRingCat.of V))} (a : T ⟶ y.groupScheme) (ha : a ≫ ψ = 0) :
    a ≫ (μ • 𝟙 y.groupScheme) = 0 := by
  refine eq_zero_iff_factors_zero_section.2
    (ker_factors_of_torsionPoint e ψ (μ • 𝟙 y.groupScheme) (fun s hs ↦ ?_) a ha)
  refine ⟨𝟙 _, ?_⟩
  -- `μ` kills the torsion class `s`, so `μ` times its torsion point is zero
  simp [← map_nsmul, Hom.zero_def, h_tor s hs, comp_nsmul]

section HeckeIsogenyTorsion

variable {d₀ : ℕ} [HasQuadSubfield d₀ E] {V : Type} [CommRing V]
  {y y' : ThetaObject X (Spec (CommRingCat.of V))} {e : y.FullLevelStructure}
  {e' : y'.FullLevelStructure} {ψ : y.groupScheme ⟶ y'.groupScheme} {w : SplitFinPlace E}
  {C : Submodule (ResField w.val) (D.Index → ResField w.val)}

/-- If `ψ` acts on torsion sections by `(invHeckeIsogeny w C)⁻¹` and `w` is safe for the level,
then `ψ` respects the level points. -/
lemma torsionPoint_comp_eq_of_mem_levelTorsion
    (hψ : ∀ v : D.Index → 𝔸f E, e.torsionPoint (torsionClass v) ≫ ψ =
      e'.torsionPoint (torsionClass ((invHeckeIsogeny w C)⁻¹.val *ᵥ v)))
    (h_safe : IsSafe D.level w.val) {s : AdelicTorsion E D.Index} (hs : s ∈ D.levelTorsion) :
    e.torsionPoint s ≫ ψ = e'.torsionPoint s := by
  induction s using torsionClass_induction with | _ v => ?_
  rw [hψ, torsionClass_inv_mulVec_eq_of_mem_levelTorsion C v h_safe hs]

/-- If `ψ` acts on torsion sections by `(invHeckeIsogeny w C)⁻¹`, then `q ^ dim C` kills each
torsion class whose section `ψ` kills, where `q` is the norm of `w`. -/
lemma nsmul_eq_zero_of_torsionPoint_comp_eq_zero
    (hψ : ∀ v : D.Index → 𝔸f E, e.torsionPoint (torsionClass v) ≫ ψ =
      e'.torsionPoint (torsionClass ((invHeckeIsogeny w C)⁻¹.val *ᵥ v)))
    {s : AdelicTorsion E D.Index} (hs : e.torsionPoint s ≫ ψ = 0) :
    w.val.q ^ finrank (ResField w.val) C • s = 0 := by
  induction s using torsionClass_induction with | _ v => ?_
  have h_inv_zero : torsionClass ((invHeckeIsogeny w C)⁻¹.val *ᵥ v) = 0 := by
    rwa [hψ, map_eq_zero_iff _ e'.injective] at hs
  exact q_pow_smul_torsionClass_eq_zero h_inv_zero

/-- Let `ψ` act on torsion sections by `(invHeckeIsogeny w C)⁻¹`, with `w` safe for the level and
`D.β - b ∈ w` coprime to its conjugate. A torsion class killed by a power of `D.β - b` whose
section `ψ` kills is `w`-torsion. -/
lemma mem_torsionBySet_of_pow_smul_eq_zero_of_torsionPoint_comp_eq_zero
    (hψ : ∀ v : D.Index → 𝔸f E, e.torsionPoint (torsionClass v) ≫ ψ =
      e'.torsionPoint (torsionClass ((invHeckeIsogeny w C)⁻¹.val *ᵥ v)))
    (hβ : D.β = algebraMap (𝓞 (QuadField d₀)) (𝓞 E) (betaK d₀)) (h_safe : IsSafe D.level w.val)
    {b : ℤ} (h_cop : IsCoprime (D.β - b) (star D.β - b)) (hb : D.β - b ∈ w.val.asIdeal)
    {s : AdelicTorsion E D.Index} {N : ℕ} (hN : (D.β - b) ^ N • s = 0)
    (hs : e.torsionPoint s ≫ ψ = 0) :
    s ∈ Submodule.torsionBySet (𝓞 E) (AdelicTorsion E D.Index) w.val.asIdeal := by
  induction s using torsionClass_induction with | _ v => ?_
  have h_inv_zero : torsionClass ((invHeckeIsogeny w C)⁻¹.val *ᵥ v) = 0 := by
    rwa [hψ, map_eq_zero_iff _ e'.injective] at hs
  exact mem_torsionBySet_of_pow_smul_eq_zero_of_torsionClass_inv_mulVec_eq_zero C v hβ h_safe
    h_cop hb N hN h_inv_zero

/-- Let `ψ` act on torsion sections by `(invHeckeIsogeny w C)⁻¹`, with `w` safe of norm `q` and
`D.β - b ∈ w` coprime to its conjugate. Then `ψ` respects the level points, `q ^ dim C` kills the
torsion of its kernel, and the part of that torsion killed by a power of `D.β - b` is
`w`-torsion. -/
lemma torsionPoint_comp_of_heckeIsogeny {d₀ : ℕ} [HasQuadSubfield d₀ E] {V : Type} [CommRing V]
    {y y' : ThetaObject X (Spec (CommRingCat.of V))} {e : y.FullLevelStructure}
    {e' : y'.FullLevelStructure} {ψ : y.groupScheme ⟶ y'.groupScheme} {w : SplitFinPlace E}
    {C : Submodule (ResField w.val) (D.Index → ResField w.val)}
    (hψ : ∀ v : D.Index → 𝔸f E, e.torsionPoint (torsionClass v) ≫ ψ =
      e'.torsionPoint (torsionClass ((invHeckeIsogeny w C)⁻¹.val *ᵥ v)))
    (hβ : D.β = algebraMap (𝓞 (QuadField d₀)) (𝓞 E) (betaK d₀)) (h_safe : IsSafe D.level w.val)
    {b : ℤ} (h_cop : IsCoprime (D.β - b) (star D.β - b)) (hb : D.β - b ∈ w.val.asIdeal)
    (s : AdelicTorsion E D.Index) :
    (s ∈ D.levelTorsion → e.torsionPoint s ≫ ψ = e'.torsionPoint s) ∧
    (e.torsionPoint s ≫ ψ = 0 → w.val.q ^ finrank (ResField w.val) C • s = 0) ∧
    (∀ N : ℕ, (D.β - b) ^ N • s = 0 → e.torsionPoint s ≫ ψ = 0 →
      s ∈ Submodule.torsionBySet (𝓞 E) (AdelicTorsion E D.Index) w.val.asIdeal) :=
  ⟨fun hs ↦ torsionPoint_comp_eq_of_mem_levelTorsion hψ h_safe hs,
    fun hs ↦ nsmul_eq_zero_of_torsionPoint_comp_eq_zero hψ hs,
    fun _ hN hs ↦ mem_torsionBySet_of_pow_smul_eq_zero_of_torsionPoint_comp_eq_zero hψ hβ h_safe
      h_cop hb hN hs⟩

/-- Let `σ : k_wⁿ → (𝔸_f / Ô)ⁿ` be `𝓞 E`-linear, with `σ v` the class of the adelic vector
`rep v`, such that an integral matrix kills `σ v` exactly when its reduction at `w` kills `v`. If
`ψ` acts on torsion sections by `(invHeckeIsogeny w C)⁻¹` and `w` is safe, then `ψ` kills the
torsion section of `σ v` exactly when `v ∈ C`. -/
lemma torsionPoint_comp_eq_zero_iff_mem {d₀ : ℕ} [HasQuadSubfield d₀ E] {V : Type} [CommRing V]
    {y y' : ThetaObject X (Spec (CommRingCat.of V))} {e : y.FullLevelStructure}
    {e' : y'.FullLevelStructure} {ψ : y.groupScheme ⟶ y'.groupScheme} {w : SplitFinPlace E}
    {C : Submodule (ResField w.val) (D.Index → ResField w.val)}
    (hψ : ∀ v : D.Index → 𝔸f E, e.torsionPoint (torsionClass v) ≫ ψ =
      e'.torsionPoint (torsionClass ((invHeckeIsogeny w C)⁻¹.val *ᵥ v)))
    (h_safe : IsSafe D.level w.val) {σ : (D.Index → ResField w.val) →ₗ[𝓞 E] AdelicTorsion E D.Index}
    {rep : (D.Index → ResField w.val) → D.Index → 𝔸f E}
    (hσ_rep : ∀ v : D.Index → ResField w.val, σ v = torsionClass (rep v))
    (hσ_ker : ∀ (v : D.Index → ResField w.val) (g : Matrix D.Index D.Index (Ô E)),
      torsionClass (g.map (fun a : Ô E ↦ a.val) *ᵥ rep v) = 0 ↔
        v ∈ residueKer (g.map (fun a : Ô E ↦ a.val w.val)))
    (v : D.Index → ResField w.val) :
    e.torsionPoint (σ v) ≫ ψ = 0 ↔ v ∈ C := by
  -- `M` is the integral matrix `(invHeckeIsogeny w C)⁻¹`. At `w` it is `basicCosetRep C`, whose
  -- reduction has kernel `C`.
  obtain ⟨-, h_inv_int⟩ := invHeckeIsogeny_mem_GUPlus w C
  obtain ⟨-, h_residueKer⟩ := basicCosetRep_mem_and_residueKer_eq C
  let M : Matrix D.Index D.Index (Ô E) := fun i j ↦ ⟨(invHeckeIsogeny w C)⁻¹.val i j, h_inv_int i j⟩
  have hM_val : M.map (fun a ↦ a.val) = (invHeckeIsogeny w C)⁻¹.val := rfl
  have hM_at : M.map (fun a ↦ a.val w.val) = (invHeckeIsogeny w C)⁻¹.val.map (evalAt w.val) := rfl
  rw [hσ_rep, hψ, map_eq_zero_iff _ e'.injective, ← hM_val, hσ_ker, hM_at,
    invHeckeIsogeny_inv_at_eq_basicCosetRep h_safe, h_residueKer]

end HeckeIsogenyTorsion

section Multiplier

variable [IsAlgClosed k] {x₀ x x' : ThetaObject X (Spec (CommRingCat.of k))} {μ : ℕ}
  {g : x₀.groupScheme ⟶ x.groupScheme} {g' : x₀.groupScheme ⟶ x'.groupScheme}
  [IsIsogeny g] [IsIsogeny g'] [IsLinear g] [IsLinear g']

omit [IsIsogeny g'] in
/-- Let `g` and `g'` be linear isogenies with the same source and the same multiplier `μ`. A map `j`
with `g ≫ j = c • g'` satisfies `⟨c • u, g v⟩ = ⟨j u, g' v⟩`, where `⟨·,·⟩` is the pairing
`picClass.pairing` of the line bundle class of `x`, resp. `x'`. -/
lemma pairing_smul_eq_of_comp_eq_smul
    (hg : pull g.left x.lineBundle.picClass = μ • x₀.lineBundle.picClass)
    (hg' : pull g'.left x'.lineBundle.picClass = μ • x₀.lineBundle.picClass)
    {j : x.groupScheme ⟶ x'.groupScheme} (c : 𝓞 E) (hj : g ≫ j = c • g')
    ⦃T : Over (Spec (CommRingCat.of k))⦄ (u : T ⟶ x.groupScheme) (v : T ⟶ x₀.groupScheme) :
    x.lineBundle.picClass.pairing (u ≫ (c • 𝟙 x.groupScheme)) (v ≫ g) =
      x'.lineBundle.picClass.pairing (u ≫ j) (v ≫ g') := by
  -- For `u` in the image of `g` both sides are `μ` times one pairing on `x₀.groupScheme`, and the
  -- identity descends along `g`.
  refine pairing_eq_of_fpqc_cover (.id_horiz _) g (c • 𝟙 x.groupScheme) g j g' ?_ u v
  simp [hj, hg, hg', ← IsLinear.smul_comp, ← pairing_comp]

/-- Let `g : x₀ ⟶ x` and `g' : x₀ ⟶ x'` be linear isogenies of objects over an algebraically closed
field `k` with multiplier `μ` (`E` is the CM field of the datum `D`), `x` rigid, and let `l ^ n`
kill the kernel of `g'`. If `(star D.β - b) ^ n` times each of `g`, `g'` factors through the other,
and `D.β - b` is coprime to its conjugate, then `g` itself factors through `g'`. -/
lemma exists_factor_of_conj_pow_smul_factors {l n : ℕ} [Fact l.Prime] [CharP k l] {b : ℤ}
    (h_cop : IsCoprime (D.β - b) (star D.β - b)) (h_rigid : x.HasSpanningCoords)
    (hg : pull g.left x.lineBundle.picClass = μ • x₀.lineBundle.picClass)
    (hg' : pull g'.left x'.lineBundle.picClass = μ • x₀.lineBundle.picClass)
    (h_killed : ∀ (B : Type) [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra k B]
      (u : specOver k B ⟶ x₀.groupScheme), u ≫ g' = 0 → u ≫ (l ^ n • 𝟙 x₀.groupScheme) = 0)
    {ν : x.groupScheme ⟶ x'.groupScheme} (hν : g ≫ ν = (star D.β - b) ^ n • g')
    {ν' : x'.groupScheme ⟶ x.groupScheme} [IsAdditive ν']
    (hν' : g' ≫ ν' = (star D.β - b) ^ n • g) :
    ∃ j : x'.groupScheme ⟶ x.groupScheme, IsAdditive j ∧ g' ≫ j = g := by
  -- `g` kills the kernel of `g'`, since its multiples by the coprime elements `(D.β - b) ^ n` and
  -- `(star D.β - b) ^ n` do.
  refine exists_isAdditive_comp_eq_of_isIsogeny g' g
    fun B hB_ring hB_local hB_alg hB_finite hB_noeth u hu ↦ ?_
  have h_conj : u ≫ ((star D.β - b) ^ n • g) = 0 := by simp [← hν', reassoc_of% hu]
  have h_self : u ≫ ((D.β - b) ^ n • g) = 0 := by
    refine h_rigid.eq_zero_of_pairing_eq_zero (id_comp x) (u ≫ ((D.β - b) ^ n • g)) n (𝟙 _) ?_
      fun T a c ↦ ?_
    · -- `l ^ n` kills `u`, since `u ≫ g' = 0`
      have h_l_pow : l ^ n • u = 0 := by simpa [comp_nsmul] using h_killed B u hu
      rw [← comp_nsmul, ← nsmul_comp, h_l_pow]
      simp
    · -- Move the scalar across the pairing, then use the identity for `ν` and `u ≫ g' = 0`.
      have h_ν : x.lineBundle.picClass.pairing
            (c ≫ ((star D.β - b) ^ n • 𝟙 x.groupScheme)) ((a ≫ u) ≫ g) =
          x'.lineBundle.picClass.pairing (c ≫ ν) ((a ≫ u) ≫ g') :=
        pairing_smul_eq_of_comp_eq_smul hg hg' _ hν c (a ≫ u)
      simpa [pairing_comm _ (a ≫ _), pairing.eq_1 _ _ 0, hu, pairing_pow_smul_adjoint] using h_ν
  obtain ⟨c₁, c₂, h_bezout⟩ :
      ∃ c₁ c₂ : 𝓞 E, c₁ * (D.β - b) ^ n + c₂ * (star D.β - b) ^ n = 1 := h_cop.pow
  -- Bézout: `u ≫ g` is a combination of `u ≫ (D.β - b) ^ n • g` and `u ≫ (star D.β - b) ^ n • g`
  have h_comb :
      u ≫ ((c₁ * (D.β - b) ^ n + c₂ * (star D.β - b) ^ n) • g) = u ≫ ((1 : 𝓞 E) • g) := by
    rw [h_bezout]
  simpa [add_smul, mul_smul, h_conj, h_self, comp_add] using h_comb.symm

omit [IsIsogeny g] in
/-- Let `g : x₀ ⟶ x`, `g' : x₀ ⟶ x'` be linear isogenies of objects over an algebraically closed
field `k` with the same multiplier (`E` is the CM field of the datum `D`), `x'` rigid, and
`g' ≫ j = g`. If `x` and `x'` have the same map `𝓞 E → k` and `j` respects the level points, then
`x' = x` and `j` respects the maps to the family. -/
lemma eq_of_comp_eq_of_pull_picClass_eq (h_rigid : x'.HasSpanningCoords)
    (hg : pull g.left x.lineBundle.picClass = μ • x₀.lineBundle.picClass)
    (hg' : pull g'.left x'.lineBundle.picClass = μ • x₀.lineBundle.picClass)
    (h_base : x'.baseHom = x.baseHom) {j : x'.groupScheme ⟶ x.groupScheme} [IsAdditive j]
    (hj : g' ≫ j = g) (h_level : ∀ s : D.levelTorsion, x'.levelPoints s ≫ j = x.levelPoints s) :
    x' = x ∧ j.left ≫ x.toFamily.left = x'.toFamily.left := by
  have hj_lin : IsLinear j := by
    refine ⟨fun c ↦ (epi_of_epi_left g').left_cancellation _ _ ?_⟩
    -- after `g'`, both sides are `c • g`, by `hj` and the linearity of `g`
    simpa [← assoc, ← hj] using IsLinear.smul_id_comp (f := g) c
  have hj_one : g' ≫ j = (1 : 𝓞 E) • g := by rw [one_smul, hj]
  -- by descent along `g'`, it is enough to compare the pairings on the image of `g'`
  have hj_pair : ∀ ⦃T : Over (Spec (CommRingCat.of k))⦄ (u v : T ⟶ x'.groupScheme),
      x'.lineBundle.picClass.pairing u v = x.lineBundle.picClass.pairing (u ≫ j) (v ≫ j) :=
    pairing_eq_of_fpqc_cover (.id_horiz _) g' (𝟙 _) (𝟙 _) j j fun T a v ↦ by
      simpa [pairing_comm, hj] using
        pairing_smul_eq_of_comp_eq_smul hg' hg 1 hj_one v a
  exact h_rigid.eq_and_comp_toFamily_eq_of_hom (id_comp x') h_base j hj_pair h_level

end Multiplier

end Existence.Variety
end CongruenceStep
