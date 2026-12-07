module

public import GaloisRepresentations.Existence.Shimura.TorsionReduction.KernelReduction
public import GaloisRepresentations.Existence.Shimura.IntegralModel.UniversalFamily
public import GaloisRepresentations.Existence.Shimura.ThetaModuli.PELPeriodData
public import GaloisRepresentations.Existence.Shimura.IntegralModel.HeckeTorsionClasses
public import GaloisRepresentations.Existence.Shimura.IntegralModel.IsogenyTorsionKernels
public import GaloisRepresentations.Existence.Shimura.IntegralModel.FrobeniusTwistedReduction
public import GaloisRepresentations.Existence.Shimura.IntegralModel.ArcModelRigidity
public import GaloisRepresentations.Existence.General.Geometry.LineBundles
public import GaloisRepresentations.Existence.General.Geometry.PicardGroup

/-!
# Congruences of Hecke neighbours

Frobenius-twisted Hecke neighbours coincide after comparing the multiplicities of torsion sections.

## Relation to the literature

Source: variant of known. T. Wedhorn, *Congruence relations on some Shimura varieties* (2000).
-/

open Analysis AutomorphicForm ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction UnitaryGroups Weil

namespace Existence.PEL
end Existence.PEL
namespace Existence.PEL.IsGoodAt
end Existence.PEL.IsGoodAt

@[expose] public section

section CongruenceStep

open Module Matrix CategoryTheory FiniteField NumberField Over CartesianMonoidalCategory
  ThetaObject Obj Pic QuadField IsGroupBaseChange Category AddSubgroup AlgebraicGeometry

namespace Existence.Variety
open AutomorphicForm.Variety ClassField.Variety FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety UnitaryGroups.Variety

variable {E k : Type} [Field E] [CMBase E] [Field k] {D : PEL E}

variable {Z : Scheme} {τ : Z ⟶ Spec (CommRingCat.of (𝓞 E))} {X : ThetaFamily D Z τ}

/-- Let `X` be a theta family of the PEL datum `D` of the CM field `E`, and `k` a field of
characteristic `l`. Let `D.β` be the image of `betaK d₀ = (1 + √-d₀)/2` (`hβ`), and let `D.β - b`
vanish under `ρ : 𝓞 E → k`. Suppose that `l ^ M` kills the torsion classes whose sections `ψ` kills,
that such a class killed by a power of `D.β - b` lies in the image of `σ`, and that `ψ` kills the
section of `σ v` exactly when `v ∈ C`. Then `(star D.β - b) ^ M` maps each torsion class whose
section `ψ` kills into `σ C`. -/
lemma exists_apply_eq_conj_pow_smul_of_comp_eq_zero {d₀ : ℕ} [HasQuadSubfield d₀ E]
    (hβ : D.β = algebraMap (𝓞 (QuadField d₀)) (𝓞 E) (betaK d₀)) {l : ℕ} [CharP k l]
    {ρ : 𝓞 E →+* k} {b : ℤ} (hb : D.β - b ∈ RingHom.ker ρ) {V : Type} [CommRing V]
    {y y' : ThetaObject X (Spec (CommRingCat.of V))} {e : y.FullLevelStructure}
    {ψ : y.groupScheme ⟶ y'.groupScheme} [IsLinear ψ] {w : SplitFinPlace E}
    {C : Submodule (ResField w.val) (D.Index → ResField w.val)}
    {σ : (D.Index → ResField w.val) →ₗ[𝓞 E] AdelicTorsion E D.Index} {M : ℕ}
    (h_range : ∀ (s : AdelicTorsion E D.Index) (N : ℕ), (D.β - b) ^ N • s = 0 →
      e.torsionPoint s ≫ ψ = 0 → s ∈ σ.range)
    (h_tor_killed : ∀ s : AdelicTorsion E D.Index, e.torsionPoint s ≫ ψ = 0 → l ^ M • s = 0)
    (h_ker_res : ∀ v : D.Index → ResField w.val, e.torsionPoint (σ v) ≫ ψ = 0 ↔ v ∈ C)
    (s : AdelicTorsion E D.Index) (hs : e.torsionPoint s ≫ ψ = 0) :
    ∃ v : C, σ v = (star D.β - b) ^ M • s := by
  have h_zero : e.torsionPoint ((star D.β - b) ^ M • s) ≫ ψ = 0 := by simp [hs]
  obtain ⟨v, hv⟩ :=
    h_range _ M (pow_smul_conj_pow_smul_eq_zero hβ hb (h_tor_killed s hs)) h_zero
  exact ⟨⟨v, by rwa [← h_ker_res, hv]⟩, hv⟩

open Existence.PEL Existence.PEL.IsGoodAt in
/-- A place `w` good for `D` contains `D.β - b` for an integer `b` with `D.β - b` coprime to its
conjugate. -/
lemma _root_.Existence.PEL.IsGoodAt.exists_coprime {w : Ideal (𝓞 E)} (h_good : D.IsGoodAt w) :
    ∃ b : ℤ, D.β - b ∈ w ∧ IsCoprime (D.β - b) (star D.β - b) := by
  obtain ⟨-, p, b, -, -, hb, h_cop, -⟩ := h_good
  exact ⟨b, hb, h_cop⟩

/-- Let the torsion section of `σ t` reduce to zero at the closed point, and let
`l ^ m B * q ^ dim B` be the same for all subspaces `B` of `k_wⁿ`. If `A' ⊔ span t = A ⊔ span t`,
then the number of `v ∈ A` whose section `σ v` reduces to a given `k`-point `a`, weighted by
`l ^ m A`, equals the same number for `A'`, weighted by `l ^ m A'`. -/
private lemma pow_mul_sectionCount_eq_of_sup_span_eq {V : ValuationSubring ℂ} {π : V →+* k}
    {y : ThetaObject X (Spec (CommRingCat.of V))} (e : y.FullLevelStructure) {w : SplitFinPlace E}
    (σ : (D.Index → ResField w.val) →ₗ[𝓞 E] AdelicTorsion E D.Index) {t : D.Index → ResField w.val}
    (ht_red : toUnit ((Over.map (specMap π)).obj (specOver k k)) ≫ e.torsionPoint (σ t) = 0)
    {l : ℕ} {m : Submodule (ResField w.val) (D.Index → ResField w.val) → ℕ}
    (h_split : ∀ B : Submodule (ResField w.val) (D.Index → ResField w.val),
      l ^ m B * w.val.q ^ finrank (ResField w.val) B = l ^ m ⊥)
    {A A' : Submodule (ResField w.val) (D.Index → ResField w.val)}
    (h_sup : A' ⊔ (ResField w.val ∙ t) = A ⊔ (ResField w.val ∙ t))
    (a : (Over.map (specMap π)).obj (specOver k k) ⟶ y.groupScheme) :
    l ^ m A * sectionCount e (fun v : A ↦ σ v) a =
      l ^ m A' * sectionCount e (fun v : A' ↦ σ v) a := by
  classical
  -- `Φ B` reduces the sections in `B` to `k`-points. The sizes of its fibres, weighted by
  -- `l ^ m B`, depend only on its image, and adding `t` does not change that image.
  let Φ (B : Submodule (ResField w.val) (D.Index → ResField w.val)) :
      B →+ ((Over.map (specMap π)).obj (specOver k k) ⟶ y.groupScheme) :=
    .mk' (fun v ↦ toUnit _ ≫ e.torsionPoint (σ v)) (by simp [comp_add])
  have h_fibre (B : Submodule (ResField w.val) (D.Index → ResField w.val)) :
      l ^ m B * sectionCount e (fun v : B ↦ σ v) a =
        if a ∈ (Φ B).range then l ^ m ⊥ / Nat.card (Φ B).range else 0 := by
    rw [← h_split B, ← card_ResField, ← natCard_eq_pow_finrank]
    exact mul_card_preimage_singleton (Φ B) (l ^ m B) a
  have h_range : (Φ A').range = (Φ A).range := by
    simpa [Φ, SetLike.ext_iff, ht_red, Submodule.mem_span_singleton,
      (algebraMap_ResField_surjective _).exists, comp_add] using
      congrArg (fun B : Submodule (ResField w.val) (D.Index → ResField w.val) ↦ (Φ B).range) h_sup
  rw [h_fibre A, h_fibre A', h_range]

/-- The kernel and rigidity steps of `Existence.Variety.UniversalFamily.exists_ne_bot_factorsThrough_sup`.
Here `X` is a theta family of the PEL datum `D` of the CM field `E`, `k` is a field,
`ψ B : y ⟶ y' B` are linear isogenies respecting the level points, `g B` their twisted reductions,
isogenies with multiplier `l ^ M` onto rigid `x B`, and `σ` embeds `k_wⁿ` onto the torsion killed by
the kernel of `x₀.baseHom`, which holds `D.β - b` (`hb`, `h_cop`). Suppose `ψ B` kills the section
of `σ v` exactly when `v ∈ B`, `l ^ M` kills the torsion classes whose sections `ψ B` kills, those
among them killed by a power of `D.β - b` lie in the range of `σ`, `x₀` is rigid, and each `x B` has
the map `𝓞 E → k` of `x₀`. If `A`, `A'` have equal weighted section counts, then `x A' = x A`, and
some `j` with `g A' ≫ j = g A` respects the maps to the family. -/
private lemma exists_comp_eq_and_eq_of_sectionCount_eq [IsAlgClosed k] {d₀ : ℕ}
    [HasQuadSubfield d₀ E] (hβ : D.β = algebraMap (𝓞 (QuadField d₀)) (𝓞 E) (betaK d₀))
    {w : SplitFinPlace E} {V : ValuationSubring ℂ} {π : V →+* k} {l : ℕ} [Fact l.Prime] [CharP k l]
    {y : ThetaObject X (Spec (CommRingCat.of V))} (e : y.FullLevelStructure)
    {x₀ : ThetaObject X (Spec (CommRingCat.of k))} {hx₀ : x₀.IsPullbackAlong (specMap π) y}
    (h_rigid₀ : x₀.HasSpanningCoords) {b : ℤ} (hb : D.β - b ∈ RingHom.ker x₀.baseHom)
    (h_cop : IsCoprime (D.β - b) (star D.β - b))
    {σ : (D.Index → ResField w.val) →ₗ[𝓞 E] AdelicTorsion E D.Index}
    (hσ_inj : Function.Injective σ)
    (hσ_range : σ.range =
      Submodule.torsionBySet (𝓞 E) (AdelicTorsion E D.Index) (RingHom.ker x₀.baseHom))
    {m : Submodule (ResField w.val) (D.Index → ResField w.val) → ℕ} {M : ℕ}
    {y' : Submodule (ResField w.val) (D.Index → ResField w.val) →
      ThetaObject X (Spec (CommRingCat.of V))}
    (e' : ∀ B : Submodule (ResField w.val) (D.Index → ResField w.val), (y' B).FullLevelStructure)
    {ψ : ∀ B : Submodule (ResField w.val) (D.Index → ResField w.val),
      y.groupScheme ⟶ (y' B).groupScheme}
    [∀ B : Submodule (ResField w.val) (D.Index → ResField w.val), IsIsogeny (ψ B)]
    [∀ B : Submodule (ResField w.val) (D.Index → ResField w.val), IsLinear (ψ B)]
    (h_level : ∀ B : Submodule (ResField w.val) (D.Index → ResField w.val), ∀ s ∈ D.levelTorsion,
      e.torsionPoint s ≫ ψ B = (e' B).torsionPoint s)
    (h_tor_killed : ∀ (B : Submodule (ResField w.val) (D.Index → ResField w.val))
      (s : AdelicTorsion E D.Index), e.torsionPoint s ≫ ψ B = 0 → l ^ M • s = 0)
    (h_place : ∀ (B : Submodule (ResField w.val) (D.Index → ResField w.val))
      (s : AdelicTorsion E D.Index) (N : ℕ),
      (D.β - b) ^ N • s = 0 → e.torsionPoint s ≫ ψ B = 0 → s ∈ σ.range)
    (h_ker_res : ∀ (B : Submodule (ResField w.val) (D.Index → ResField w.val))
      (v : D.Index → ResField w.val),
      e.torsionPoint (σ v) ≫ ψ B = 0 ↔ v ∈ B)
    {x : Submodule (ResField w.val) (D.Index → ResField w.val) →
      ThetaObject X (Spec (CommRingCat.of k))}
    {hx : ∀ B : Submodule (ResField w.val) (D.Index → ResField w.val),
      (x B).IsPullbackAlong (specMap ((iterateFrobenius k l (m B)).comp π)) (y' B)}
    {g : ∀ B : Submodule (ResField w.val) (D.Index → ResField w.val),
      x₀.groupScheme ⟶ (x B).groupScheme}
    [∀ B : Submodule (ResField w.val) (D.Index → ResField w.val), IsIsogeny (g B)]
    [∀ B : Submodule (ResField w.val) (D.Index → ResField w.val), IsLinear (g B)]
    (hg : ∀ B : Submodule (ResField w.val) (D.Index → ResField w.val),
      IsTwistedReduction hx₀ (hx B) (ψ B) (g B))
    (hg_cls : ∀ B : Submodule (ResField w.val) (D.Index → ResField w.val),
      pull (g B).left (x B).lineBundle.picClass = l ^ M • x₀.lineBundle.picClass)
    (h_rigid : ∀ B : Submodule (ResField w.val) (D.Index → ResField w.val), (x B).HasSpanningCoords)
    (h_baseHom : ∀ B : Submodule (ResField w.val) (D.Index → ResField w.val),
      (x B).baseHom = x₀.baseHom)
    {A A' : Submodule (ResField w.val) (D.Index → ResField w.val)}
    (h_count : ∀ a : (Over.map (specMap π)).obj (specOver k k) ⟶ y.groupScheme,
      l ^ m A * sectionCount e (fun v : A ↦ σ v) a =
        l ^ m A' * sectionCount e (fun v : A' ↦ σ v) a) :
    ∃ j : (x A').groupScheme ⟶ (x A).groupScheme,
      g A' ≫ j = g A ∧ x A' = x A ∧ j.left ≫ (x A).toFamily.left = (x A').toFamily.left := by
  -- `l ^ M` kills the torsion sections in the kernel of `ψ C`, hence the kernel of `g C`.
  have h_killed (C : Submodule (ResField w.val) (D.Index → ResField w.val)) (B : Type)
      [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra k B]
      (u : specOver k B ⟶ x₀.groupScheme) (hu : u ≫ g C = 0) :
      u ≫ (l ^ M • 𝟙 x₀.groupScheme) = 0 :=
    (hg C).comp_nsmul_id_eq_zero h_rigid₀ (hg_cls C)
      (comp_nsmul_id_eq_zero_of_torsionPoint e (ψ C) (h_tor_killed C)) B u hu
  have h_conj_killed (C : Submodule (ResField w.val) (D.Index → ResField w.val)) (B : Type)
      [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra k B]
      (u : specOver k B ⟶ x₀.groupScheme) (hu : u ≫ g C = 0) :
      (D.β - b) ^ M • (star D.β - b) ^ M • u = 0 := by
    have h_nsmul : l ^ M • u = 0 := by simpa [comp_nsmul] using h_killed C B u hu
    exact pow_smul_conj_pow_smul_eq_zero hβ hb h_nsmul
  -- `(star D.β - b) ^ M` maps the torsion sections of the kernel of `ψ C` into `σ C`; so
  -- `(star D.β - b) ^ M • g C'` factors through `g C` when the counts agree.
  have h_factor (C C' : Submodule (ResField w.val) (D.Index → ResField w.val))
      (h_count_eq : ∀ a : (Over.map (specMap π)).obj (specOver k k) ⟶ y.groupScheme,
        l ^ m C * sectionCount e (fun v : C ↦ σ v) a =
          l ^ m C' * sectionCount e (fun v : C' ↦ σ v) a) :
      ∃ ν : (x C).groupScheme ⟶ (x C').groupScheme,
        IsAdditive ν ∧ g C ≫ ν = (star D.β - b) ^ M • g C' :=
    (hg C).exists_comp_eq_smul (hg C') e hb h_cop
      (c := fun v : C ↦ σ v) (c' := fun v : C' ↦ σ v) hσ_inj.injOn.injective
      hσ_inj.injOn.injective (fun v ↦ hσ_range.le ⟨v, rfl⟩) (fun v ↦ hσ_range.le ⟨v, rfl⟩)
      (exists_apply_eq_conj_pow_smul_of_comp_eq_zero hβ hb (h_place C) (h_tor_killed C)
        (h_ker_res C))
      (fun v ↦ (h_ker_res C' v).2 v.property) (h_conj_killed C) h_count_eq
  obtain ⟨ν, -, hν⟩ := h_factor A A' h_count
  obtain ⟨ν', hν'_add, hν'⟩ := h_factor A' A fun a ↦ (h_count a).symm
  -- By rigidity, the two factorizations make the objects `x A'` and `x A` equal.
  exact (hg A).eq_of_conj_pow_smul_factors (hg A') e (e' A) (e' A') (h_level A) (h_level A')
    (h_rigid A) (h_rigid A') (hg_cls A) (hg_cls A') (h_killed A')
    ((h_baseHom A').trans (h_baseHom A).symm) h_cop hν hν'

end Existence.Variety

open AutomorphicForm.Variety ClassField.Variety FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety UnitaryGroups.Variety in
/-- The pointwise step of the congruence relation at the split place `w` below `π`, good for `D` and
safe, of norm `q`, where `π : V → k` is onto an algebraically closed field of characteristic `l`.
Here `E` contains the imaginary quadratic field ℚ(√−d₀), and `D.β` is its integer
`betaK d₀ = (1 + √−d₀)/2`. Let `x₀` reduce the object under the level-one point `s` with moduli
point `z`, and let `α A` be the Hecke neighbour of `z` given by `A ≤ k_wⁿ`, with
`l ^ m A = q ^ (n - dim A)` with `n = D.rank`. Then for some `W ≠ ⊥`, the reduction of `α A` twisted
by `t ↦ t ^ l ^ m A` depends only on `A ⊔ W`. -/
lemma Existence.Variety.UniversalFamily.exists_ne_bot_factorsThrough_sup {E k : Type} {d d₀ : ℕ} [Field E]
  [CMBase E]
    {D : PEL E} {R : Subalgebra (𝓞 E) E} [HasQuadSubfield d₀ E] (U : UniversalFamily D R)
    (hβ : D.β = algebraMap (𝓞 (QuadField d₀)) (𝓞 E) (betaK d₀))
    -- a point of level one over a valuation subring of `ℂ`
    {V : ValuationSubring ℂ} {z : ModuliPoint E D.Index d}
    {s : Spec (CommRingCat.of V) ⟶ (U.family.fibrePower (NonzeroTorsion 1 D.Index ⊕ Fin d)).left}
    (h_point : U.family.IsPointOf 1 z s)
    -- the reduction `x₀` of the object under `s` to an algebraically closed field
    {w : SplitFinPlace E} [Field k] [IsAlgClosed k] {π : V →+* k} (hπ : Function.Surjective π)
    {x₀ : ThetaObject U.family (Spec (CommRingCat.of k))}
    (hx₀ : x₀.IsPullbackAlong (specMap π)
      (s ≫ (U.family.fibrePower (NonzeroTorsion 1 D.Index ⊕ Fin d)).hom))
    -- the place lies below the reduction map, and is good and safe
    (h_ker : w.val.asIdeal = RingHom.ker x₀.baseHom) (h_good : D.IsGoodAt w.val.asIdeal)
    (h_safe : IsSafe D.level w.val)
    -- for each subspace, a Frobenius exponent and the point of the Hecke neighbour
    {l : ℕ} [Fact l.Prime] [CharP k l]
    {m : Submodule (ResField w.val) (D.Index → ResField w.val) → ℕ}
    {α : Submodule (ResField w.val) (D.Index → ResField w.val) →
      (Spec (CommRingCat.of V) ⟶ (U.family.fibrePower (NonzeroTorsion 1 D.Index ⊕ Fin d)).left)}
    (h_exp : ∀ A : Submodule (ResField w.val) (D.Index → ResField w.val),
      l ^ m A = w.val.q ^ (D.rank - finrank (ResField w.val) A))
    (h_nbr : ∀ A : Submodule (ResField w.val) (D.Index → ResField w.val),
      U.family.IsPointOf 1 (z.act ⟨invHeckeIsogeny w A, invHeckeIsogeny_mem_GUPlus w A⟩) (α A)) :
    ∃ W : Submodule (ResField w.val) (D.Index → ResField w.val), W ≠ ⊥ ∧
      Function.FactorsThrough
        (fun A : Submodule (ResField w.val) (D.Index → ResField w.val) ↦
          specMap ((iterateFrobenius k l (m A)).comp π) ≫ α A)
        (fun A : Submodule (ResField w.val) (D.Index → ResField w.val) ↦ A ⊔ W) := by
  classical
  -- Let `y` and `y' B` be the objects over `V` behind the points `s` and `α B`; `x₀` and `x B` are
  -- their reductions to `k`, the latter twisted by Frobenius. The isogeny `ψ B` from `y` to `y' B`
  -- reduces to an isogeny `g B` from `x₀` to `x B`. Its kernel depends only on the reduction of the
  -- sections in `B`, which does not change when a vector `t` whose section reduces to zero is
  -- added; then rigidity identifies the targets.
  obtain @⟨y, V_torus, inst_torus, Y_period, e, rfl⟩ := h_point
  choose y' V_tori inst_tori Y_periods e' hα_eq using fun A ↦
    (ThetaFamily.isPointOf_iff ..).mp (h_nbr A)
  -- `ψ A` has multiplier `q ^ dim A` and acts on torsion by `(invHeckeIsogeny w A)⁻¹`.
  choose hψ_ρ ψ hψ_isog hψ_lin hψ_cls hψ_ev hψ_π using fun A ↦
    e.exists_isogeny 1 (by simp [ratConj, ModuliPoint.act]) (e' A) (by simp [ModuliPoint.act])
      (invHeckeIsogeny_mem_GUPlus w A).2 isScalarFrame_invHeckeIsogeny
  -- Goodness gives an integer `b` with `D.β - b ∈ w` coprime to its conjugate.
  obtain ⟨b, hb, h_cop⟩ := h_good.exists_coprime
  -- `σ` identifies `k_wⁿ` with the `w`-torsion of `(𝔸_f / Ô)ⁿ`; an integral matrix kills `σ v`
  -- exactly when its reduction modulo `w` kills `v` (`hσ_ker`).
  choose σ hσ_inj hσ_range rep hσ_rep hσ_ker using exists_residue_torsion_emb (n := D.Index) w.val
  -- `ψ C` respects level points, `q ^ dim C` kills the torsion of its kernel, and the part of that
  -- torsion killed by a power of `D.β - b` is `w`-torsion.
  choose h_level h_q_kills h_place using fun C ↦
    torsionPoint_comp_of_heckeIsogeny (hψ_ev C) hβ h_safe h_cop hb
  rw [← hσ_range] at h_place
  simp_rw [h_ker, pointOf_hom] at h_good hb hσ_range hx₀
  -- A nonzero `w`-torsion section `σ t` reduces to zero.
  obtain ⟨_, ⟨t, rfl⟩, ht_ne, ht_red⟩ : ∃ s ∈ σ.range, s ≠ 0 ∧
      toUnit (map (specMap π) (specOver k k)) ≫ e.fullStructure.torsionPoint s = 0 := by
    rw [hσ_range]
    obtain ⟨-, h_exists_zero, -⟩ := exists_param_pow_card_eq_zero h_good e.fullStructure hx₀
    exact h_exists_zero
  -- The reduced isogenies `g B` all have multiplier `l ^ m ⊥ = q ^ n`: a factor `q ^ dim B` from
  -- `ψ B` and `l ^ m B = q ^ (n - dim B)` from Frobenius.
  have h_split (B : Submodule (ResField w.val) (D.Index → ResField w.val)) :
      l ^ m B * w.val.q ^ finrank (ResField w.val) B = l ^ m ⊥ := by
    simpa [h_exp] using pow_sub_mul_pow _ B.finrank_le
  choose x hx g hg hg_cls hg_isog using fun B ↦
    exists_isTwistedReduction_isIsogeny hπ hx₀ (ψ B) (hψ_cls B) (h_split B)
  have hg_lin (B : Submodule (ResField w.val) (D.Index → ResField w.val)) : IsLinear (g B) :=
    (hg B).isLinear
  -- The torsion sections in the kernel of `ψ C`: the `w`-part is `C`, and `l ^ m ⊥` kills them all.
  have h_ker_res (C : Submodule (ResField w.val) (D.Index → ResField w.val))
      (v : D.Index → ResField w.val) : e.fullStructure.torsionPoint (σ v) ≫ ψ C = 0 ↔ v ∈ C :=
    torsionPoint_comp_eq_zero_iff_mem (hψ_ev C) h_safe hσ_rep hσ_ker v
  have h_tor_killed (C : Submodule (ResField w.val) (D.Index → ResField w.val))
      (s : AdelicTorsion E D.Index)
      (hs : e.fullStructure.torsionPoint s ≫ ψ C = 0) : l ^ m ⊥ • s = 0 := by
    rw [← h_split C, mul_smul, h_q_kills C s hs, smul_zero]
  -- The line `W` is spanned by `t`; adding it does not change the weighted counts of sections.
  refine ⟨ResField w.val ∙ t, by simpa using ne_zero_of_map ht_ne, fun A' A h_sup ↦ ?_⟩
  have h_count (a : (Over.map (specMap π)).obj (specOver k k) ⟶ y.groupScheme) :
      l ^ m A * sectionCount e.fullStructure (fun v : A ↦ σ v) a =
        l ^ m A' * sectionCount e.fullStructure (fun v : A' ↦ σ v) a :=
    pow_mul_sectionCount_eq_of_sup_span_eq e.fullStructure σ ht_red h_split h_sup a
  -- The twist by `l ^ m B`, a power of `q`, does not change the map `𝓞 E → k`.
  have h_baseHom (B : Submodule (ResField w.val) (D.Index → ResField w.val)) :
      (x B).baseHom = x₀.baseHom := by
    rw [(hx B).baseHom_eq_comp, hψ_ρ, RingHom.comp_assoc, ← hx₀.baseHom_eq_comp,
      iterateFrobenius_comp_eq_of_ker_eq h_ker (h_exp B)]
  -- By rigidity the objects `x A'` and `x A` are equal, and some `j` with `g A' ≫ j = g A`
  -- respects the maps to the family.
  obtain ⟨j, hj, h_base, h_proj⟩ :=
    exists_comp_eq_and_eq_of_sectionCount_eq hβ e.fullStructure
      (e.hasSpanningCoords_of_specMap_comp_eq π hx₀)
      hb h_cop hσ_inj hσ_range (fun B ↦ (e' B).fullStructure) h_level h_tor_killed h_place h_ker_res
      hg hg_cls (fun B ↦ (e' B).hasSpanningCoords_of_specMap_comp_eq _ (hx B)) h_baseHom h_count
  -- The two points agree on the base by `h_base`, and on each section by `h_proj` and `hj`.
  have hψ_π_one : ∀ (B : Submodule (ResField w.val) (D.Index → ResField w.val))
      (r : RealVectors E D.Index), e.π r ≫ ψ B = (e' B).π r := by simpa using hψ_π
  -- `↓`: `hψ_π_one` must rewrite the sections before `simp` splits the composites
  simp [fibrePower_ext_iff, hα_eq, ModuliPoint.act, ↓← hψ_π_one, -comp_left,
    ← comp_left_assoc, ← (hx _).isGroupBaseChange.pullSection_comp_assoc,
    ← (hg _).pullSection_comp, (hx _).comp_toFamily, ← h_proj, hj, hx, h_base]

end CongruenceStep
