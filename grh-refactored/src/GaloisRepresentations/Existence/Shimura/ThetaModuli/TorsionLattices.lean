module

public import GaloisRepresentations.Existence.Shimura.AbelianScheme.Basic
public import GaloisRepresentations.Existence.Shimura.ThetaModuli.FlatClosure
public import GaloisRepresentations.Existence.Shimura.ThetaNormality.NormalGeneration
public import GaloisRepresentations.Existence.Shimura.Uniformisation.AdelicFrames
public import GaloisRepresentations.Existence.Shimura.ThetaModuli.PELPeriodData

/-!
# Torsion lifts and lattices of polarised period maps

Describe the integral action, the period lattice and its duals, and the Appell–Humbert conditions.

## Relation to the literature

Source: variant of known. G. Shimura, *On analytic families of polarized abelian varieties and automorphic functions* (1963). The PEL objects here are described by their complex uniformisations.
-/

open Analysis Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

namespace Existence.ThetaTori
end Existence.ThetaTori

@[expose] public section

noncomputable section

/-!
## Lattices of polarised period maps and the theta coordinates θ_t

* `Existence.ThetaTori.ThetaTorus`: period maps on which `𝓞 E` acts by the standard diagonal maps.

The multiplier `Existence.ThetaTori.PeriodMap.multiplier` is `χ(u) = exp (π i e(β₁ u, u))`, with `e` the
Riemann form of `x.automorphyForm` and `β₁ = D.rescaledBeta`, for which `β₁ + β̄₁ = 1`. The phase
`x.automorphyForm.riemannPhase u w` is exp(2πi·e(u, w)).
-/

namespace Existence

open AddSubgroup Submodule Variety Complex Function NumberField AddChar Set thetaSpace
  IsAppellHumbert PEL

variable {E n : Type} [Field E] [CMBase E] [Fintype n] [DecidableEq n] (D : PEL E)

/-! ### Lifts of torsion classes, the action of `𝓞 E` and theta tori -/

/-- The integer β₁ = |T|β − ⌊|T|/2⌋ of E. -/
def PEL.rescaledBeta : 𝓞 E := Nat.card D.dualTorsion • D.β - ↑(Nat.card D.dualTorsion / 2)

/-- The Lagrangian subgroup `L` lies in `T`. -/
lemma PEL.lagrangian_le_dualTorsion : D.lagrangian ≤ D.dualTorsion := by
  -- A class of `L` pairs trivially with every class of `L`, among them the class `0` of the
  -- integral vectors; so it lies in `T`.
  refine torsionClass_induction fun (y : D.Index → 𝔸f E) (hy : torsionClass y ∈ D.lagrangian) ↦ ?_
  exact (D.mem_dualTorsion y).mpr fun z hz ↦ (D.mem_lagrangian y).mp hy z (by simp [hz])

/-- The `D.paddedNorm`-torsion subgroup of the torsion module indexed by `D.Index`: the classes `s`
with `D.paddedNorm • s = 0`. -/
def PEL.rTorsion : AddSubgroup (AdelicTorsion E D.Index) :=
  AddSubgroup.comap (nsmulAddMonoidHom D.paddedNorm) ⊥

namespace ThetaTori
open ThetaFunction.ThetaTori

variable {D : PEL E} {g : GL D.Index (𝔸f E)} {ℓ : Matrix D.Index D.Index ℂ} {y z : D.Index → E}
  {V : Type} [FinComplexSpace V] (x : PeriodMap D g ℓ V) (s t : D.dualTorsion) {u : V}
  {S S' : AddSubgroup (AdelicTorsion E D.Index)}

/-- A chosen vector `y` of `Eⁿ` with `frameTorsionClass g y = s`, normalised so that the class `0`
is represented by `0`. -/
def ratLift (g : GL n (𝔸f E)) (s : AdelicTorsion E n) : n → E :=
  surjInv (frameTorsionClass_surjective (g := g)) s -
    surjInv (frameTorsionClass_surjective (g := g)) 0

@[simp]
lemma frameTorsionClass_ratLift (s : AdelicTorsion E D.Index) :
    frameTorsionClass g (ratLift g s) = s := by
  simp [ratLift, surjInv_eq]

/-- The ring homomorphism from O_E to the complex endomorphisms of V given by multiplication,
transported through the period map. -/
def PeriodMap.intAction : 𝓞 E →+* V →L[ℂ] V :=
  x.isPeriodMap.complexMul.comp (cmEmbedding.comp (algebraMap (𝓞 E) E))

variable (D g ℓ V) in
/-- A theta torus is a polarised period map in which ℓ is a reflection and multiplication by c̄ is
adjoint to multiplication by c for B. Also, some isomorphism V ≅ `Existence.Variety.BallFibre` makes each
a ∈ O_E act by Φ_{v₀}(a) on the line, by its conjugate on the complement, and by Φ_w(a) at each
place w ≠ v₀. -/
structure ThetaTorus extends PeriodMap D g ℓ V where
  /-- The matrix `ℓ` is a reflection. -/
  reflection : IsReflection ℓ
  /-- The adjoint for `automorphyForm` of multiplication by `c ∈ 𝓞 E` is multiplication by
  `star c`. -/
  adjoint (c : 𝓞 E) (y z : V) :
      automorphyForm (toPeriodMap.intAction c y) z = automorphyForm y
        (toPeriodMap.intAction (star c) z)
  /-- In suitable coordinates `a ∈ 𝓞 E` acts diagonally: at `v₀` by `Φ v₀ a` on the line and by its
  conjugate on the complement, and by `Φ w a` at each place `w ≠ v₀`. -/
  exists_std_equiv : ∃ e : V ≃ₗ[ℂ] BallFibre E D.Index, ∀ a : 𝓞 E,
    e.1 ∘ₗ toPeriodMap.intAction a ∘ₗ e.symm.1 =
      .prodMap (.prodMap (Φ v₀ a.val • 1) (star (Φ v₀ a.val) • 1)) (.piMap (Φ ·.1 a • 1))

namespace PeriodMap

/-- For a subgroup S of the torsion module, the image in V under the period map of the vectors
of E^n whose class with respect to g lies in S. -/
abbrev latticeOver (S : AddSubgroup (AdelicTorsion E D.Index)) : Submodule ℤ V :=
  classLattice g S x.realEquiv

/-! ### Lattices over groups of torsion classes and their duals -/

/-- The period lattice in V: the image under the period map of the vectors y in E^n with g⁻¹y
integral. -/
abbrev periodLattice : Submodule ℤ V := x.latticeOver ⊥

/-- The function on V sending u to exp(πi·e(β₁u, u)), where e is the Riemann form of B and β₁ =
|T|β − ⌊|T|/2⌋. -/
abbrev multiplier : V → ℂ := canonicalMultiplier x.automorphyForm (x.intAction D.rescaledBeta)

/-- For y in E^n, the point of V obtained by applying the period map of x to the image of y in the
real vectors (E ⊗ ℝ)^n. -/
abbrev periodPoint (y : D.Index → E) : V := x.realEquiv (toRealVectors y)

/-- For a torsion class s, the vector of V that is the image under the period map of the chosen
representative of s in E^n. -/
def torsionLift (s : AdelicTorsion E D.Index) : V := x.periodPoint (ratLift g s)

attribute [instance] isPosRiemann

@[simp]
lemma torsionLift_zero : x.torsionLift 0 = 0 := by simp [ratLift, torsionLift]

/-- The image `x.periodPoint y` of a rational vector lies in the lattice over `S` exactly when
its class `frameTorsionClass g y` lies in `S`. -/
@[simp]
lemma mem_latticeOver : x.periodPoint y ∈ x.latticeOver S ↔ frameTorsionClass g y ∈ S :=
  mem_map_iff_mem (f := (x.realEquiv : RealVectors E D.Index →+ V).comp toRealVectors)
    (by simp [toRealVectors_injective])

/-- The lattice over a group of torsion classes grows with the group. -/
lemma latticeOver_mono (h_le : S ≤ S') : x.latticeOver S ≤ x.latticeOver S' :=
  AddSubgroup.toIntSubmodule.monotone (AddSubgroup.map_mono (AddSubgroup.comap_mono h_le))

/-- For a subgroup `S` of the torsion module `(𝔸f E / Ô E)ⁿ`, `x.latticeOver S` is the image in `V`,
under the period map, of the vectors of `Eⁿ` whose class with respect to `g` lies in `S`. If `S'` is
the annihilator of `S` for the adelic pairing `(y, w) ↦ ψ_f(ξ wᴴ y)`, then the vectors of
`x.latticeOver ⊤` lying in the dual of `x.latticeOver S` for the Riemann form of `x.automorphyForm`
are exactly those of `x.latticeOver S'`. -/
lemma dualLattice_inf_latticeOver_top
    (h_ann : ∀ y : D.Index → 𝔸f E,
      torsionClass y ∈ S' ↔ ∀ w : D.Index → 𝔸f E, torsionClass w ∈ S → ψf E (xiForm D.ξ y w) = 1) :
    x.automorphyForm.dualLattice (L := x.latticeOver S) ⊓ x.latticeOver ⊤ = x.latticeOver S' := by
  ext u
  -- Annihilating the vectors over `S` is a closed condition, so rational vectors (dense) suffice.
  have h_dense (y : D.Index → 𝔸f E)
      (hy : ∀ a : D.Index → E,
        torsionClass (frameCoords g a) ∈ S → ψf E (xiForm D.ξ y (frameCoords g a)) = 1) :
      ∀ w : D.Index → 𝔸f E, torsionClass w ∈ S → ψf E (xiForm D.ξ y w) = 1 :=
    isClosed_property denseRange_frameCoords (isClosed_imp (isOpen_preimage_torsionClass S.carrier)
      (isClosed_eq (by fun_prop [xiForm]) continuous_one)) hy
  -- On rational vectors, the Riemann form is integral exactly when the adelic pairing is trivial.
  have h_riem (a b : D.Index → E) :
      Real.fourierChar (x.automorphyForm.riemannForm (x.periodPoint a) (x.periodPoint b)) = 1 ↔
        ψf E (xiForm D.ξ (frameCoords g a) (frameCoords g b)) = 1 := by
    rw [x.riemannForm_eq, fourierChar_polarisationForm x.isFrameFor.choose_spec,
      ψf_unit_mul_eq_one_iff]
  -- Both sides consist of images `x.periodPoint a` of rational vectors `a`; compare the conditions.
  constructor
  · rintro ⟨hu_dual, hu_top⟩
    obtain ⟨a, -, rfl⟩ := mem_classLattice.mp hu_top
    have h_pair : ∀ b : D.Index → E, torsionClass (frameCoords g b) ∈ S →
        ψf E (xiForm D.ξ (frameCoords g a) (frameCoords g b)) = 1 := by
      intro b hb
      obtain ⟨n, hn⟩ : ∃ n : ℤ, x.automorphyForm.riemannForm (x.periodPoint a) (x.periodPoint b) =
        n :=
        hu_dual (x.periodPoint b) (x.mem_latticeOver.mpr (by rwa [frameTorsionClass_apply]))
      exact (h_riem a b).mp (fourierChar_eq_one_iff.mpr ⟨n, hn⟩)
    rw [x.mem_latticeOver, frameTorsionClass_apply]
    exact (h_ann _).mpr (h_dense _ h_pair)
  · intro hu
    obtain ⟨a, ha, rfl⟩ := mem_classLattice.mp hu
    have ha_ann : ∀ w : D.Index → 𝔸f E,
        torsionClass w ∈ S → ψf E (xiForm D.ξ (frameCoords g a) w) = 1 :=
      (h_ann (frameCoords g a)).mp (by rwa [← frameTorsionClass_apply])
    refine ⟨fun l hl ↦ ?_, x.mem_latticeOver.mpr (AddSubgroup.mem_top _)⟩
    obtain ⟨b, hb, rfl⟩ := mem_classLattice.mp hl
    rw [frameTorsionClass_apply] at hb
    exact fourierChar_eq_one_iff.mp ((h_riem a b).mpr (ha_ann _ hb))

/-- Multiplication by an integer of `E` maps the period lattice into itself. -/
lemma intAction_mem_periodLattice (c : 𝓞 E) :
    ∀ l ∈ x.periodLattice, x.intAction c l ∈ x.periodLattice := by
  intro l hl
  obtain ⟨y, hy, rfl⟩ := mem_classLattice.mp hl
  -- `x.intAction c` sends the image of `y` to the image of `c • y`, and `c • y` is again integral.
  have h_image : x.intAction c (x.realEquiv (toRealVectors y)) = x.periodPoint (c • y) := by
    simp [intAction, ← toRealVectors_smul]
  have h_class : frameTorsionClass g (c • y) ∈ (⊥ : AddSubgroup (AdelicTorsion E D.Index)) := by
    rw [AddSubgroup.mem_bot] at hy ⊢
    rw [map_smul, hy, smul_zero]
  rw [h_image]
  exact x.mem_latticeOver.mpr h_class

/-- For `m ≠ 0`, `m • u` lies in the lattice over `S` exactly when `u` lies in the lattice over the
classes that multiplication by `m` sends into `S`. -/
lemma nsmul_mem_latticeOver {m : ℕ} (hm : m ≠ 0) :
    m • u ∈ x.latticeOver S ↔ u ∈ x.latticeOver (S.comap (nsmulAddMonoidHom m)) := by
  -- Every rational vector is `m` times a rational vector, and `m` cancels.
  have hm_cast : (m : E) ≠ 0 := by exact_mod_cast hm
  refine (MulAction.surjective₀ hm_cast).exists.trans ?_
  simp only [mem_classLattice]
  refine exists_congr fun y ↦ and_congr ?_ ?_
  · rw [Nat.cast_smul_eq_nsmul E]
    simp only [SetLike.mem_coe, AddSubgroup.mem_comap, map_nsmul, nsmulAddMonoidHom_apply,
      AddMonoidHom.coe_ofClass]
  · rw [Nat.cast_smul_eq_nsmul E]
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.coe_ofClass, map_nsmul]
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ m u]
    exact smul_right_inj (Nat.cast_ne_zero.mpr hm)

/-- The lattice over `S`, as an additive subgroup, is the image under `x.realEquiv ∘ toRealVectors`
of the rational vectors whose class lies in `S`. -/
private lemma toAddSubgroup_latticeOver :
    (x.latticeOver S).toAddSubgroup =
      (S.comap (frameTorsionClass g : (D.Index → E) →+ AdelicTorsion E D.Index)).map
        ((x.realEquiv : RealVectors E D.Index →+ V).comp toRealVectors) :=
  rfl

/-- The index of the lattice over `S` in the lattice over `S'` is the index of `S` in `S'`. -/
lemma relIndex_latticeOver :
    (x.latticeOver S).toAddSubgroup.relIndex (x.latticeOver S').toAddSubgroup = S.relIndex S' := by
  rw [x.toAddSubgroup_latticeOver, x.toAddSubgroup_latticeOver, relIndex_map_map_of_injective,
    relIndex_comap, map_comap_eq_self_of_surjective]
  · simp [frameTorsionClass_surjective]
  · simp [toRealVectors_injective]

/-- `|T|` times a vector of the lattice over `T` lies in the period lattice. -/
lemma card_nsmul_mem_periodLattice (h : u ∈ x.latticeOver D.dualTorsion) :
    Nat.card D.dualTorsion • u ∈ x.periodLattice := by
  -- The index of `x.periodLattice` in `x.latticeOver D.dualTorsion` is the order of `T`.
  rw [← D.dualTorsion.relIndex_bot_left, ← x.relIndex_latticeOver]
  exact nsmul_relIndex_mem _ h

/-- If `S ≤ D.dualTorsion`, multiplication by `β₁ = |T|β − ⌊|T|/2⌋` (`Existence.PEL.rescaledBeta`) maps
the lattice over `S` into itself. -/
lemma intAction_rescaledBeta_mem_latticeOver (h_le : S ≤ D.dualTorsion) (hu : u ∈ x.latticeOver S) :
    x.intAction D.rescaledBeta u ∈ x.latticeOver S := by
  -- `rescaledBeta u = β (#T • u) - ⌊#T / 2⌋ • u`, and `#T • u` lies in `x.periodLattice`.
  have h_β : x.intAction D.β (Nat.card D.dualTorsion • u) ∈ x.periodLattice :=
    x.intAction_mem_periodLattice D.β _
      (x.card_nsmul_mem_periodLattice (x.latticeOver_mono h_le hu))
  have h_eq : x.intAction D.rescaledBeta u =
      x.intAction D.β (Nat.card D.dualTorsion • u) - (Nat.card D.dualTorsion / 2) • u := by
        simp [rescaledBeta]
  rw [h_eq]
  exact _root_.sub_mem (x.latticeOver_mono bot_le h_β) (nsmul_mem hu _)

/-- e(β₁u, w) + e(u, β₁w) = e(u, w) for the Riemann form e of B, where β₁ is `D.rescaledBeta`. -/
lemma riemannForm_intAction_rescaledBeta (u w : V) :
    x.automorphyForm.riemannForm (x.intAction D.rescaledBeta u) w =
      x.automorphyForm.riemannForm u w - x.automorphyForm.riemannForm u
        (x.intAction D.rescaledBeta w) := by
  -- With `#T = 2 τ + 1` we have `rescaledBeta = (2 τ + 1) β - τ`, and `star β = 1 - β`.
  have h_star : star D.rescaledBeta = 1 - D.rescaledBeta := by
    obtain ⟨τ, hτ⟩ : ∃ τ : ℕ, Nat.card D.dualTorsion = 2 * τ + 1 := D.odd_card
    have h_half : Nat.card D.dualTorsion / 2 = τ := by omega
    rw [rescaledBeta, h_half, hτ, star_sub, star_nsmul, D.star_beta, star_natCast, nsmul_eq_mul]
    push_cast
    ring
  -- For the Riemann form, the adjoint of `rescaledBeta` is `star rescaledBeta`. The flags
  -- `-smul_eq_mul` and `-mul_re` stop `simp` from expanding the form into coordinates.
  -- Stated for all vectors, so that `reindex_equiv x.realEquiv` can move it to the real vectors.
  have h_adj : ∀ u w : V, x.automorphyForm.riemannForm (x.intAction D.rescaledBeta u) w =
      x.automorphyForm.riemannForm u (x.intAction (star D.rescaledBeta) w) := by
    simp [reindex_equiv x.realEquiv, intAction, riemannForm_eq, polarisationForm,
      ← map_star_complex,
      ← Pi.smul_def, -smul_eq_mul, ← coe_star_ringOfIntegers, -mul_re, Matrix.mulVec_smul]
  rw [h_adj u w, h_star, map_sub, map_one, _root_.sub_apply, one_apply_eq_self, map_sub]

/-- The multiplier χ is a semicharacter of every subgroup of the lattice over `D.lagrangian`. -/
lemma isAppellHumbert_of_le {L : Submodule ℤ V} (hL : L ≤ x.latticeOver D.lagrangian) :
    IsAppellHumbert (L := L) x.automorphyForm x.multiplier := by
  refine ThetaTori.isAppellHumbert_canonicalMultiplier x.riemannForm_intAction_rescaledBeta
    x.re_symm fun u hu w hw ↦ ?_
  -- `x.latticeOver D.lagrangian` is stable under `rescaledBeta` and lies in its own dual lattice.
  have h_dual : x.intAction D.rescaledBeta u ∈
      x.automorphyForm.dualLattice (L := x.latticeOver D.lagrangian) ⊓ x.latticeOver ⊤ := by
    rw [x.dualLattice_inf_latticeOver_top D.mem_lagrangian]
    exact x.intAction_rescaledBeta_mem_latticeOver D.lagrangian_le_dualTorsion (hL hu)
  exact (Submodule.mem_inf.mp h_dual).left w (hL hw)

/-- The multiplier χ is a semicharacter of the period lattice for B. -/
instance isAppellHumbert_periodLattice : IsAppellHumbert x.automorphyForm x.multiplier :=
  x.isAppellHumbert_of_le (x.latticeOver_mono bot_le)

/-- The multiplier χ is a semicharacter of the lattice over `D.lagrangian` for B. -/
instance isAppellHumbert_latticeOver_lagrangian :
    IsAppellHumbert (L := x.latticeOver D.lagrangian) x.automorphyForm x.multiplier :=
  x.isAppellHumbert_of_le le_rfl

/-- Every vector of the dual of the lattice over `S`, for the Riemann form of `x.automorphyForm`, is
rational: it lies in the lattice over `⊤`. -/
lemma dualLattice_le_latticeOver_top :
    x.automorphyForm.dualLattice (L := x.latticeOver S) ≤ x.latticeOver ⊤ := by
  -- Some `N ≠ 0` multiplies the dual of `x.periodLattice` into `x.periodLattice`, so dual vectors
  -- are rational.
  obtain ⟨N, hN, h_mul⟩ := x.isAppellHumbert_periodLattice.exists_nsmul_mem_of_mem_dualLattice
  intro u hu
  have h_dual : u ∈ x.automorphyForm.dualLattice (L := x.periodLattice) :=
    fun l hl ↦ hu l (x.latticeOver_mono bot_le hl)
  exact x.latticeOver_mono le_top ((x.nsmul_mem_latticeOver hN).1 (h_mul u h_dual))

/-- The dual of the period lattice for the Riemann form of `x.automorphyForm` is the lattice over
`T = D.dualTorsion`. -/
lemma dualLattice_periodLattice : x.automorphyForm.dualLattice = x.latticeOver D.dualTorsion := by
  -- Dual vectors are rational, and `T` is the annihilator of the zero subgroup.
  rw [← inf_of_le_left x.dualLattice_le_latticeOver_top,
    x.dualLattice_inf_latticeOver_top D.mem_dualTorsion]

/-- The lattice over `D.lagrangian` is discrete. -/
instance discreteTopology_latticeOver_lagrangian : DiscreteTopology (x.latticeOver D.lagrangian) :=
  -- `x.latticeOver D.lagrangian` lies in `x.latticeOver D.dualTorsion`, the dual lattice of
  -- `x.periodLattice`.
  isFullRankLattice_dualLattice.toDiscreteTopology.of_subset
    ((x.latticeOver_mono D.lagrangian_le_dualTorsion).trans x.dualLattice_periodLattice.ge)

/-- The images in `V` of two rational vectors `y` and `z` differ by a vector of the period lattice
exactly when `y` and `z` have the same torsion class. -/
lemma sub_mem_periodLattice_iff :
    x.periodPoint y - x.periodPoint z ∈ x.periodLattice ↔
      frameTorsionClass g y = frameTorsionClass g z := by
  simp [← map_sub, ← sub_eq_zero]

lemma torsionLift_mem_latticeOver : x.torsionLift s ∈ x.latticeOver D.dualTorsion := by
  simp [torsionLift]

end PeriodMap
end ThetaTori
end Existence
