module

public import AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.LevelAlgebra
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.Basic

/-!
# Spherical Hecke actions on fixed vectors
-/

open Analysis AutomorphicForm MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section


noncomputable section

namespace AutomorphicForm

open MonoidAlgebra Representation

variable {G I : Type*} [Group G] (H J : Subgroup G)
  {W : I → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
  (ρ : ∀ i, Representation ℂ G (W i))

/-- The elements of the group algebra of `H` that preserve `J`-fixed vectors
in every representation of `G`. -/
def sphericalAlgebraAtLevel : Subalgebra ℂ ℂ[H] :=
  (universalLevelAlgebra J).comap (mapDomainAlgHom ℂ ℂ H.subtype)

/-- The action of the spherical group algebra on the fixed vectors of one representation. -/
def sphericalHeckeActionOn {M : Type} [AddCommGroup M] [Module ℂ M]
    (π : Representation ℂ G M) :
    sphericalAlgebraAtLevel H J →ₐ[ℂ] Module.End ℂ (levelSpace π J) :=
  (levelAction π J).comp
    (((mapDomainAlgHom ℂ ℂ H.subtype).comp (sphericalAlgebraAtLevel H J).val).codRestrict
      (levelAlgebra π J) (fun a ↦ universalLevelAlgebra_le _ _ a.2))

/-- A spherical group algebra element acts on the fixed vectors of each representation. -/
def sphericalHeckeActionAtLevel :
    sphericalAlgebraAtLevel H J →ₐ[ℂ] (∀ i, Module.End ℂ (levelSpace (ρ i) J)) :=
  AlgHom.pi fun i ↦ sphericalHeckeActionOn H J (ρ i)

/-- The simultaneous image of the spherical group algebra on this family of fixed spaces. -/
def sphericalHeckeAlgebra :
    Subalgebra ℂ (∀ i, Module.End ℂ (levelSpace (ρ i) J)) :=
  (sphericalHeckeActionAtLevel H J ρ).range

/-- The spherical group algebra acts simultaneously on forms of the given parameter fixed by
the level, for every Hermitian space with the given basis indices. -/
def sphericalHeckeActionOnForms {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    (H J : Subgroup (Gf E n)) (l : NumberField.InfinitePlace E → n → ℤ) :
    sphericalAlgebraAtLevel H J →ₐ[ℂ]
      (∀ {s : n → ℤˣ} (V : Space E n s), Module.End ℂ (V.levelFormSubmodule (typeKernel l s) J 1)) :=
  AlgHom.pi fun s ↦ sphericalHeckeActionAtLevel H J
    (fun V : Space E n s ↦ V.formRep (typeKernel l s))

/-- A spherical Hecke action on forms is the ambient action of the image of the group-ring
element under the inclusion of the off-level group. -/
lemma coe_sphericalHeckeActionOnForms_apply
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    (H J : Subgroup (Gf E n)) (l : NumberField.InfinitePlace E → n → ℤ)
    (a : sphericalAlgebraAtLevel H J) {s : n → ℤˣ} (V : Space E n s)
    (y : V.levelFormSubmodule (typeKernel l s) J 1) :
    (sphericalHeckeActionOnForms H J l a V y).val =
      (V.formRep (typeKernel l s)).asAlgebraHom (mapDomain H.subtype a.val) y := rfl

/-- A family of operators on level forms belongs to the spherical Hecke image if a single
spherical group-ring element gives its action on every space of forms. -/
lemma mem_range_sphericalHeckeActionOnForms
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    (H J : Subgroup (Gf E n)) (l : NumberField.InfinitePlace E → n → ℤ)
    {T : ∀ {s : n → ℤˣ} (V : Space E n s),
      Module.End ℂ (V.levelFormSubmodule (typeKernel l s) J 1)} :
    (fun {s} (V : Space E n s) ↦ T V) ∈ (sphericalHeckeActionOnForms H J l).range ↔
      ∃ a ∈ sphericalAlgebraAtLevel H J,
        ∀ {s : n → ℤˣ} (V : Space E n s)
          (y : V.levelFormSubmodule (typeKernel l s) J 1),
          (T V y).val =
            (V.formRep (typeKernel l s)).asAlgebraHom (mapDomain H.subtype a) y := by
  constructor
  · rintro ⟨⟨a, ha⟩, hT⟩
    exact ⟨a, ha, fun V y ↦ congrArg (fun U ↦ (U V y).val) hT.symm⟩
  · rintro ⟨a, ha, hT⟩
    refine ⟨⟨a, ha⟩, ?_⟩
    funext s V
    exact LinearMap.ext fun y ↦ Subtype.ext (hT V y).symm

section

open Gf Module

variable {E n : Type} [Field E] [NumberField E] [NumberField.IsCMField E] [Fintype n]
  [DecidableEq n] {S : Set (FinPlace E)}

/-- A vector has level `K` (with trivial character) if and only if every element of `K` fixes it. -/
lemma mem_levelSpace_iff_forall_apply_eq {G M : Type*} [Group G] [AddCommGroup M] [Module ℂ M]
    {ρ : Representation ℂ G M} {K : Subgroup G} {y : M} :
    y ∈ levelSpace ρ K ↔ ∀ k ∈ K, ρ k y = y := by simp

/-- Let `G_f = Gf E n` be the finite adelic unitary group over the CM field `E` in the variables
indexed by `n`, let `S` be a set of finite places of `E`, and let `H = trivialOn n S` be the
subgroup of the elements with component `1` at the places of `S`. In every representation `ρ` of
`G_f`, an element `a` of the group algebra of `H` commutes with the action of each `k` that is
supported at the places of `S` and their conjugates. -/
lemma commute_asAlgebraHom_mapDomain_trivialOn {W : Type} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (Gf E n) W) {k : Gf E n} (hk : k ∈ supportedOn n S)
    (a : ℂ[trivialOn n S]) :
    Commute (ρ k) (ρ.asAlgebraHom (mapDomain (trivialOn n S).subtype a)) := by
  rw [asAlgebraHom_mapDomain]
  exact commute_asAlgebraHom
    (fun g : trivialOn n S ↦ (commute_supportedOn_trivialOn hk g.prop).map ρ) a

/-- Let `G_f = Gf E n` be the finite adelic unitary group over the CM field `E` in the variables
indexed by `n`, `S` a set of finite places of `E`, and `H = trivialOn n S` the subgroup of the
elements with component `1` at the places of `S`. Let `J` be a subgroup of the maximal compact group
`K₀ = stdLevel E n` that contains `K₀ ∩ H`. If an element `a` of `ℂ[H]` keeps the vectors fixed by
`K₀ ∩ H` in every representation of `H`, then its image in `ℂ[G_f]` keeps the vectors fixed by `J`
in every representation of `G_f`. -/
lemma mapDomain_mem_universalLevelAlgebra {J : Subgroup (Gf E n)} (hJ_le : J ≤ stdLevel E n)
    (hJ_ge : stdLevel E n ⊓ trivialOn n S ≤ J) {a : ℂ[trivialOn n S]}
    (ha : a ∈ universalLevelAlgebra ((stdLevel E n).subgroupOf (trivialOn n S))) :
    mapDomain (trivialOn n S).subtype a ∈ universalLevelAlgebra J := by
  refine mem_universalLevelAlgebra.2 fun W _ _ ρ ↦ mem_levelAlgebra.2 fun y hy ↦
    mem_levelSpace_iff_forall_apply_eq.2 fun k hk ↦ ?_
  rw [mem_levelSpace_iff_forall_apply_eq] at hy
  set T : End ℂ W := ρ.asAlgebraHom (mapDomain (trivialOn n S).subtype a) with hT
  -- Split `k ∈ J` as `u v` with `u` at `S` and `v ∈ K₀ ∩ H`; then `v` and `u` lie in `J`.
  obtain ⟨u, hu, v, hv, rfl, h_int⟩ := exists_supportedOn_mul_trivialOn S k
  have hv_int : v ∈ stdLevel E n := (h_int (hJ_le hk)).right
  have hu_mem : u ∈ J := (J.mul_mem_cancel_right (hJ_ge ⟨hv_int, hv⟩)).1 hk
  -- The vector `y` is fixed by `K₀ ∩ H`, hence so is `T y`.
  have hTy_off : T y ∈ levelSpace (ρ.comp (trivialOn n S).subtype)
      ((stdLevel E n).subgroupOf (trivialOn n S)) := by
    rw [hT, asAlgebraHom_mapDomain]
    exact mem_levelAlgebra.1 (universalLevelAlgebra_le _ _ ha) y
      (mem_levelSpace_iff_forall_apply_eq.2 fun z hz ↦ hy z (hJ_ge ⟨hz, z.prop⟩))
  have h_comm : Commute (ρ u) T := commute_asAlgebraHom_mapDomain_trivialOn ρ hu a
  have hv_fix : ρ v (T y) = T y := mem_levelSpace_iff_forall_apply_eq.1 hTy_off ⟨v, hv⟩ hv_int
  calc ρ (u * v) (T y) = ρ u (T y) := by rw [map_mul, End.mul_apply, hv_fix]
    _ = T y := by rw [← End.mul_apply, h_comm, End.mul_apply, hy u hu_mem]

end

end AutomorphicForm

end
