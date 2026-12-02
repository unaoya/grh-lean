module

public import Lib.Adelic.TraceFormula.LevelAlgebra
public import New.AutomorphicForm.FormSpaces.PrincipalForms

/-!
# Spherical Hecke operators away from the level

Elements of the off-level group algebra that preserve principal level act on all principal form
spaces. The image of this action contains the split Hecke operators away from the chosen places.
-/

@[expose] public section

noncomputable section

namespace New

open Submodule MonoidAlgebra Representation Gf Module ComplexOrder

section General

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

end General

namespace Data

variable {P : Parameters} (D : Data P) {s : D.RowIndex → ℤˣ} (V : Space D.E D.RowIndex s)

/-- The level `M` is the product of the two primes `D.levelPrime 0` and `D.levelPrime 1`, and the
places `D.chosenPlace x` are the chosen places of `D.E` above them. The Hecke operators are read at
the finite places `w` that are split (`star w ≠ w`, where `star w` is the complex conjugate) and are
neither a chosen place nor the conjugate of one. In this file, "not above `M`" and "away from `M`"
refer to the places that are neither chosen nor conjugate to a chosen one. -/
structure IsSplitOffLevel (w : FinPlace D.E) : Prop where
  /-- The place `w` differs from its conjugate. -/
  isSplit : w.IsSplit
  /-- The place `w` is neither a chosen place nor the conjugate of one. -/
  notMem_conjClosure : w ∉ (Set.range D.chosenPlace).conjClosure

/-- If the place `w` is split and neither it nor its conjugate is a chosen place above the level
`M`, then the same holds of the conjugate `star w`. -/
protected lemma IsSplitOffLevel.star {D : Data P} {w : FinPlace D.E}
    (hw : D.IsSplitOffLevel w) : D.IsSplitOffLevel (star w) where
  isSplit h_eq := hw.isSplit (star_injective h_eq)
  notMem_conjClosure h_mem := hw.notMem_conjClosure <| by
    simpa only [Set.mem_union, Set.mem_preimage, star_star, or_comm] using h_mem

/-- The group `G^M` of the elements of the finite adelic unitary group `G_f` that have component
`1` at the chosen places above `M`. -/
abbrev offLevelGroup : Subgroup (Gf D.E D.RowIndex) :=
  trivialOn D.RowIndex (Set.range D.chosenPlace)

/-- If `w` is split and neither it nor its conjugate is a chosen place above the level `M`, the
embedding `ofSplitPlace` of `GL(E_w)` in the finite adelic unitary group `G_f`, at the places `w`
and `star w`, has its image in the group `G^M = D.offLevelGroup` of the elements that are `1` at
every chosen place. -/
lemma IsSplitOffLevel.ofSplitPlace_mem {D : Data P} {w : FinPlace D.E} (hw : D.IsSplitOffLevel w)
    (g : GL D.RowIndex (LocField w)) : ofSplitPlace hw.isSplit g ∈ D.offLevelGroup := by
  obtain ⟨hw_off, hw_star_off⟩ : w ∉ Set.range D.chosenPlace ∧ star w ∉ Set.range
    D.chosenPlace := by
    simpa only [Set.mem_union, Set.mem_preimage, not_or] using hw.notMem_conjClosure
  exact mem_trivialOn.2 fun u hu ↦ atPlace_ofSplitPlace_of_ne hw.isSplit g
    (ne_of_mem_of_not_mem hu hw_off) fun h_eq ↦ hw_star_off (by simpa [← h_eq] using hu)

/-- If `w` is split and not above `M`, the forms of principal level are spherical at `w`, that is,
fixed by the part of `K₀` supported at `w` and its conjugate. -/
lemma principalForm_le_sphericalAt {w : FinPlace D.E} (hw : D.IsSplitOffLevel w) :
    D.PrincipalForm V ≤ sphericalAt (V.formRep (FormKernel.ofHC D.paramW s)) w :=
  levelSpace_anti (maxCompactAt_le_levelOf hw.notMem_conjClosure)

/-- Let `w` be a split place such that neither it nor its conjugate is a chosen place above the
level `M`. The Hecke operator `T_{w,i}` keeps the forms of principal level on `V`. -/
lemma heckeSplit_mem_principalForm {w : FinPlace D.E} (hw : D.IsSplitOffLevel w) (i : ℕ)
    {y : V.Form (FormKernel.ofHC D.paramW s)} (hy : y ∈ D.PrincipalForm V) :
    heckeSplit (V.formRep (FormKernel.ofHC D.paramW s)) hw.isSplit i y ∈ D.PrincipalForm V :=
  heckeSplit_mem_levelSpace hw.isSplit i (D.principalForm_le_sphericalAt V hw hy)
    levelOf_le_stdLevel hy

/-- The restriction of the Hecke operator `T_{w,i}` to the forms of principal level on `V`, at a
split place `w` such that neither it nor its conjugate is a chosen place above the level `M`. -/
def principalHeckeSplit {w : FinPlace D.E} (hw : D.IsSplitOffLevel w) (i : ℕ) :
    End ℂ (D.PrincipalForm V) :=
  (heckeSplit (V.formRep (typeKernel D.paramW s)) hw.isSplit i).restrict
    fun _ hy ↦ D.heckeSplit_mem_principalForm V hw i hy

/-- The value of the restricted split Hecke operator is the value of `heckeSplit`
on the ambient form. -/
lemma coe_principalHeckeSplit_apply {w : FinPlace D.E} (hw : D.IsSplitOffLevel w) (i : ℕ)
    (y : D.PrincipalForm V) :
    (D.principalHeckeSplit V hw i y).val =
      heckeSplit (V.formRep (FormKernel.ofHC D.paramW s)) hw.isSplit i y := rfl

/-- The spherical elements away from `M`: the elements of the group algebra of
`G^M = D.offLevelGroup` that keep the vectors fixed by the principal level `J_M = D.chosenLevel` in
every representation of `G_f`. -/
def sphericalAlgebra : Subalgebra ℂ ℂ[D.offLevelGroup] :=
  (universalLevelAlgebra D.chosenLevel).comap (mapDomainAlgHom ℂ ℂ D.offLevelGroup.subtype)

/-- An element is spherical when its image under the inclusion of the off-level group preserves
the chosen level in every representation. -/
lemma mem_sphericalAlgebra {a : ℂ[D.offLevelGroup]} :
    a ∈ D.sphericalAlgebra ↔
      mapDomain D.offLevelGroup.subtype a ∈ universalLevelAlgebra D.chosenLevel := Iff.rfl

/-- An element `a` of the group algebra of `G^M = D.offLevelGroup`, the elements of the finite
adelic unitary group `G_f` that are `1` at the chosen places above the level `M`, is spherical away
from `M` as soon as it keeps the vectors fixed by `K₀ ∩ G^M` in every representation of `G^M`. -/
lemma mem_sphericalAlgebra_of_mem_universalLevelAlgebra {a : ℂ[D.offLevelGroup]}
    (ha : a ∈ universalLevelAlgebra ((stdLevel D.E D.RowIndex).subgroupOf D.offLevelGroup)) :
    a ∈ D.sphericalAlgebra :=
  D.mem_sphericalAlgebra.2
    (mapDomain_mem_universalLevelAlgebra levelOf_le_stdLevel inf_trivialOn_le_levelOf ha)

/-- A spherical group-ring element acts on the principal forms of every Hermitian space
with the given rows and weight. -/
def sphericalHeckeAction : D.sphericalAlgebra →ₐ[ℂ]
    (∀ {s : D.RowIndex → ℤˣ} (V : Space D.E D.RowIndex s), End ℂ (D.PrincipalForm V)) :=
  AlgHom.pi fun s ↦ AlgHom.pi fun V ↦
    (levelAction (V.formRep (typeKernel D.paramW s)) D.chosenLevel).comp
      (((mapDomainAlgHom ℂ ℂ D.offLevelGroup.subtype).comp D.sphericalAlgebra.val).codRestrict
        (levelAlgebra (V.formRep (typeKernel D.paramW s)) D.chosenLevel)
        (fun a ↦ universalLevelAlgebra_le _ _ (D.mem_sphericalAlgebra.1 a.2)))

/-- The Hecke algebra away from the level is the image of the spherical group-ring action. -/
def heckeAlgebra : Subalgebra ℂ
    (∀ {s : D.RowIndex → ℤˣ} (V : Space D.E D.RowIndex s), End ℂ (D.PrincipalForm V)) :=
  D.sphericalHeckeAction.range

/-- Let `G^M = D.offLevelGroup` be the group of the finite adelic elements that are `1` at the
chosen places above the level `M`. A family `T` of operators on the forms of principal level of all
hermitian spaces `V` lies in the Hecke algebra if and only if one spherical element acts as `T V`
for every `V`. -/
lemma mem_heckeAlgebra
    {T : ∀ {s : D.RowIndex → ℤˣ} (V : Space D.E D.RowIndex s), End ℂ (D.PrincipalForm V)} :
    (fun {s : D.RowIndex → ℤˣ} (V : Space D.E D.RowIndex s) ↦ T V) ∈ D.heckeAlgebra ↔
      ∃ a ∈ D.sphericalAlgebra,
        ∀ {s : D.RowIndex → ℤˣ} (V : Space D.E D.RowIndex s) (y : D.PrincipalForm V),
          (T V y).val = (V.formRep (FormKernel.ofHC D.paramW s)).asAlgebraHom
            (mapDomain D.offLevelGroup.subtype a) y := by
  constructor
  · rintro ⟨⟨a, ha⟩, hT⟩
    exact ⟨a, ha, fun V y ↦ congrArg (fun T ↦ (T V y).val) hT.symm⟩
  · rintro ⟨a, ha, hT⟩
    refine ⟨⟨a, ha⟩, ?_⟩
    funext s V
    exact LinearMap.ext fun y ↦ Subtype.ext (hT V y).symm

/-- Let `G^M = D.offLevelGroup` be the group of the elements of `G_f` that are `1` at the chosen
places, the prime divisors of `D.piM`. Let `a` be a spherical element of its group algebra. Then `a`
gives a member `T` of the Hecke algebra `D.heckeAlgebra`. On each hermitian space `V` with signs `s`
at the infinite places, `T` acts on `D.PrincipalForm V` as `a` does through `V.formRep`. -/
noncomputable def sphericalHeckeOperator {a : ℂ[D.offLevelGroup]} (ha : a ∈ D.sphericalAlgebra) : D.heckeAlgebra :=
  ⟨D.sphericalHeckeAction ⟨a, ha⟩, ⟨⟨a, ha⟩, rfl⟩⟩

/-- The spherical operator acts by the representation of the indicated group-ring element. -/
lemma sphericalHeckeOperator_spec {a : ℂ[D.offLevelGroup]} (ha : a ∈ D.sphericalAlgebra) :
    let T := D.sphericalHeckeOperator ha
    ∀ {s : D.RowIndex → ℤˣ} (V : Space D.E D.RowIndex s) (y : D.PrincipalForm V),
        (T.val V y).val = (V.formRep (FormKernel.ofHC D.paramW s)).asAlgebraHom
          (mapDomain D.offLevelGroup.subtype a) y := by
  exact fun _ _ ↦ rfl

/-- Let `w` be a split place of `D.E` such that neither `w` nor its conjugate is a chosen place
above the level `M`, and let `G^M = D.offLevelGroup` be the elements of the finite adelic unitary
group `G_f` that are `1` at the chosen places. One element `a ∈ ℂ[G^M]` acts as the Hecke operator
`T_{w,i}` in every representation `ρ` of `G_f`, on any complex vector space `W`. -/
noncomputable def splitHeckeElement {w : FinPlace D.E} (hw : D.IsSplitOffLevel w) (i : ℕ) : ℂ[D.offLevelGroup] :=
  let ι : GL D.RowIndex (LocField w) →* D.offLevelGroup :=
    (ofSplitPlace hw.isSplit).codRestrict D.offLevelGroup hw.ofSplitPlace_mem
  heckeGL ((leftRegular ℂ D.offLevelGroup).comp ι) i 1

/-- The split Hecke element acts by the split Hecke operator in every representation. -/
lemma splitHeckeElement_spec {w : FinPlace D.E} (hw : D.IsSplitOffLevel w) (i : ℕ) :
    let a := D.splitHeckeElement hw i
    ∀ (W : Type) [AddCommGroup W] [Module ℂ W]
      (ρ : Representation ℂ (Gf D.E D.RowIndex) W),
      ρ.asAlgebraHom (mapDomain D.offLevelGroup.subtype a) = heckeSplit ρ hw.isSplit i := by
  -- Apply the operator of the regular representation of `G^M` to `1`.
  let ι : GL D.RowIndex (LocField w) →* D.offLevelGroup :=
    (ofSplitPlace hw.isSplit).codRestrict D.offLevelGroup hw.ofSplitPlace_mem
  dsimp only [splitHeckeElement]
  refine fun M _ _ ρ ↦ LinearMap.ext fun y ↦ ?_
  rw [asAlgebraHom_mapDomain]
  -- Both sides are the sum of `ρ (ofSplitPlace g) y` over the cosets `g K_w` in the double coset.
  simp [heckeSplit, heckeGL, heckeFun_eq_sum_toFinset, one_def]

/-- Let `w` be a split place of `D.E` such that neither `w` nor its conjugate is a chosen place
above the level `M`, and let `T_{w,i}` be the Hecke operator of the double coset of
`diag (ϖ 1_i, 1)` at `w`. The family of its restrictions `D.principalHeckeSplit V hw i` to the forms
of principal level, as `V` runs over the hermitian spaces, lies in `D.heckeAlgebra`: one spherical
element of the group algebra of `D.offLevelGroup` gives all of them.
The proof uses `splitHeckeElement`. -/
lemma principalHeckeSplit_mem_heckeAlgebra {w : FinPlace D.E} (hw : D.IsSplitOffLevel w) (i : ℕ) :
    (fun {s : D.RowIndex → ℤˣ} (V : Space D.E D.RowIndex s) ↦ D.principalHeckeSplit V hw i) ∈
      D.heckeAlgebra := by
  -- One element `a` of the group algebra of `G^M` acts as `T_{w,i}` in every representation.
  let a := D.splitHeckeElement hw i
  have ha := D.splitHeckeElement_spec hw i
  have h_sph : a ∈ D.sphericalAlgebra := by
    refine D.mem_sphericalAlgebra.2 (mem_universalLevelAlgebra.2 fun W _ _ ρ ↦
      mem_levelAlgebra.2 fun y hy ↦ ?_)
    have hy_sph : y ∈ sphericalAt ρ w :=
      levelSpace_anti (maxCompactAt_le_levelOf hw.notMem_conjClosure) hy
    rw [ha]
    exact heckeSplit_mem_levelSpace hw.isSplit i hy_sph levelOf_le_stdLevel hy
  exact D.mem_heckeAlgebra.2 ⟨a, h_sph, fun V y ↦ by rw [ha, coe_principalHeckeSplit_apply]⟩

/-- The Hecke operator at a split place away from the level, acting on each space of
principal forms by the corresponding split Hecke operator. -/
def heckeOperatorOfSplitOffLevel {w : FinPlace D.E} (hw : D.IsSplitOffLevel w) (i : ℕ) :
    D.heckeAlgebra :=
  ⟨fun V ↦ D.principalHeckeSplit V hw i, D.principalHeckeSplit_mem_heckeAlgebra hw i⟩

open scoped Classical in
/-- The Hecke operator `T_{w,i}`, as a member of the Hecke algebra, for `x = (w, i)` with `w` split
and not above `M`; it is `0` at the other places. -/
def heckeOperator (x : FinPlace D.E × ℕ) : D.heckeAlgebra :=
  if hx : D.IsSplitOffLevel x.1 then D.heckeOperatorOfSplitOffLevel hx x.2 else 0

/-- The Hecke operator is zero at places where the split off-level condition fails. -/
lemma heckeOperator_eq_zero_of_not_splitOffLevel (x : FinPlace D.E × ℕ)
    (hx : ¬ D.IsSplitOffLevel x.1) : D.heckeOperator x = 0 := by
  simp [heckeOperator, hx]


/-- At a split place `w` not above `M`, `D.heckeOperator (w, i)` acts on forms as `T_{w,i}`. -/
lemma coe_heckeOperator_apply {w : FinPlace D.E} (hw : D.IsSplitOffLevel w) (i : ℕ)
    (y : D.PrincipalForm V) :
    ((D.heckeOperator (w, i)).val V y).val =
      heckeSplit (V.formRep (FormKernel.ofHC D.paramW s)) hw.isSplit i y := by
  rw [heckeOperator, dite_eq_left hw, heckeOperatorOfSplitOffLevel, coe_principalHeckeSplit_apply]


end Data

end New

end
