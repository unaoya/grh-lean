module

public import GaloisRepresentations.Existence.Cohomology.TorsionCoefficients.TorsionTheories
public import GaloisRepresentations.Existence.Cohomology.Etale.AdditiveYoneda
public import GaloisRepresentations.Existence.Cohomology.Etale.CohomologyAsExt
public import GaloisRepresentations.Existence.Cohomology.Etale.CohomologyFunctoriality
public import GaloisRepresentations.Existence.Cohomology.Etale.TestCohomology
public import GaloisRepresentations.Existence.Cohomology.TorsionCoefficients.TensorClasses

/-!
# The Kummer sequence and the Tate-module action

Construct the Tate module on tests, its Kummer extension and its action on torsion coefficients.

## Relation to the literature

Source: variant of known. SGA 4½, Cycle. The Kummer sequence and the first Chern class of O(1) are used here in the category of functors to abelian groups.
-/

open Analysis ClassField Existence FormalSeries MatrixAlgebra NumberFields PadicHodge UnitaryGroups

namespace Existence.Variety.projLine
end Existence.Variety.projLine

@[expose] public section

noncomputable section

/-- For an additive map χ from ℚ and a nonzero natural number n, n times the map x ↦ χ(x / n) is
χ. -/
theorem AddMonoidHom.nsmul_comp_mulRight_inv_natCast {G : Type*} [AddCommGroup G] (χ : ℚ →+ G)
    (n : ℕ) [NeZero n] : n • χ.comp (AddMonoidHom.mulRight (n : ℚ)⁻¹) = χ := by
  ext
  simp [← map_nsmul, mul_left_comm]

namespace Existence.Variety
open FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety

/-!
## Kummer sequence, Tate module and its action on torsion coefficients

`Existence.Variety.TotalH N F` is total Ext(N, F), `Existence.Variety.TotalH.comp` the Yoneda product in diagram
order, and `Existence.Variety.abTensor` the pointwise tensor product over ℤ.
-/

section TateModule

open CategoryTheory AddCommGrpCat Polynomial Module TotalH Function TensorProduct NeZero
  AddCommGroup

set_option backward.isDefEq.respectTransparency false

variable {C C' : Type _} [Category C] [Category C'] {ℓ : ℕ} {A : Type} [CommRing A]
  (g : C ⥤ TestOver A)

/-! ### The Kummer sequence and the Tate module -/

/-- The Kummer short complex 𝕋 → Hom(ℚ, G_m) → G_m of functors along g, formed by evaluation at
1 and its kernel 𝕋, the Tate module. -/
abbrev kummerSeq : ShortComplex (AbFunctor C) :=
  -- the kernel sequence of evaluation at 1 on homomorphisms from `ℚ` to the units
  kerComplex
    (M :=
      CategoryTheory.Functor.mk (fun c ↦ of (ℚ →+ (ringOf g ⋙ Gm) c)) fun f ↦
        ofHom (AddMonoidHom.compHom ((ringOf g ⋙ Gm).map f).hom))
    (G := ringOf g ⋙ Gm) {app _ := ofHom (AddMonoidHom.eval 1)}

/-- The Tate module 𝕋 of the multiplicative group along g: its value at c is the group of
homomorphisms χ from ℚ to the units of g(c) with χ(1) = 1. It is the first term `X₁` of the
Kummer complex `Existence.Variety.kummerSeq`, that is, the kernel of evaluation at 1,
Hom(ℚ, G_m) → G_m. A member χ is a compatible system χ(1/n) of n-th roots of unity for all
n ≥ 1, so all primes are included, not only ℓ. -/
abbrev tateModule : AbFunctor C := (kummerSeq g).X₁

instance : HasFlatValues (tateModule g) where
  flat c := by
    -- Homomorphisms from `ℚ` form a `ℚ`-vector space, so their subgroups are torsion-free.
    let : Module ℚᵐᵒᵖ (ℚ →+ (ringOf g ⋙ Gm) c) := AddMonoidHom.instDomMulActModule
    have : HasUniqueDiv (ℚ →+ (ringOf g ⋙ Gm).obj c) :=
      HasUniqueDiv.of_isTorsionFree ℚᵐᵒᵖ (ℚ →+ (ringOf g ⋙ Gm) c)
    exact inferInstanceAs (Flat ℤ (AddMonoidHom.ker _))

/-- Along a functor g to tests over A, the Kummer sequence 0 → 𝕋 → Hom(ℚ, G_m) → G_m → 0, with
last map evaluation at 1, is short exact. -/
lemma shortExact_kummerSeq : (kummerSeq g).ShortExact := by
  -- Evaluation at 1 is onto: g(c) is absolutely integrally closed, so every unit has a compatible
  -- system of roots.
  refine kerComplex_shortExact fun (c : C) (y : (ringOf g ⋙ Gm).obj c) ↦ ?_
  obtain ⟨χ, hχ⟩ :=
    exists_compatible_roots (h := (g c).property.toIsAbsIntegrallyClosed) (.ofMul y.down)
  let up : Additive ((ringOf g).obj c)ˣ →+ (ringOf g ⋙ Gm).obj c := .mk' ULift.up fun _ _ ↦ rfl
  exact ⟨up.comp χ, congrArg ULift.up hχ⟩

variable [u : InvertsPrime A ℓ]

/-! ### A generator of the Tate module modulo ℓ -/

/-- For a prime ℓ invertible in a local, absolutely integrally closed ring A, there is a
homomorphism χ from ℚ to A^× with χ(1) = 1 such that χ(1/ℓ) is a root of the ℓ-th cyclotomic
polynomial. -/
def compatibleRootsOfUnity :
    {χ : Multiplicative ℚ →* Aˣ //
      χ (Multiplicative.ofAdd 1) = 1 ∧
      (cyclotomic ℓ A).IsRoot (χ (Multiplicative.ofAdd (1 / ℓ)))} :=
  Nonempty.some <| by
    -- Take a root ζ of the cyclotomic polynomial; it is a unit with ζ ^ ℓ = 1. Choose a compatible
    -- system of roots χ of ζ, with χ 1 = ζ, and rescale it to s ↦ χ (ℓ * s).
    obtain ⟨ζ, hζ⟩ : ∃ ζ : A, (cyclotomic ℓ A).IsRoot ζ :=
      IsAbsIntegrallyClosed.exists_root _ (cyclotomic.monic ℓ A)
        (by simp [natDegree_cyclotomic, pos])
    have hζ_pow : ζ ^ ℓ = 1 := isRoot_of_unity_of_root_cyclotomic (by aesop) hζ
    obtain ⟨χ, hχ⟩ :
        ∃ χ : ℚ →+ Additive Aˣ, χ 1 = Additive.ofMul (Units.ofPowEqOne ζ ℓ hζ_pow (ne ℓ)) :=
      exists_compatible_roots _
    exact ⟨(ℓ • χ).toMultiplicativeLeft, by simp [hχ], by simpa [← map_nsmul, hχ] using hζ⟩

lemma compatibleRootsOfUnity_ofAdd_one :
    (compatibleRootsOfUnity (A := A) (ℓ := ℓ)).val (Multiplicative.ofAdd 1) = 1 :=
  compatibleRootsOfUnity.property.left

lemma isRoot_cyclotomic_compatibleRootsOfUnity :
    (cyclotomic ℓ A).IsRoot
      ((compatibleRootsOfUnity (A := A) (ℓ := ℓ)).val (Multiplicative.ofAdd (1 / ℓ))) :=
  compatibleRootsOfUnity.property.right

/-- The section ε of the Tate module `Existence.Variety.tateModule` along g, as a map from the constant
functor ℤ (the free abelian group on the one-point functor). At c it is the homomorphism
`Existence.Variety.compatibleRootsOfUnity` χ: ℚ → Aˣ, with χ(1) = 1 and χ(1/ℓ) a root of the ℓ-th
cyclotomic polynomial, followed by the structure map A → g(c). -/
def tateGen : freeAb (onePointFunctor C) ⟶ tateModule g :=
  -- at `c`, the image of `compatibleRootsOfUnity` under the structure map of `g c`, which still
  -- sends 1 to 1
  freeAb.desc
    (fun c _ ↦
      ⟨AddMonoidHom.comp (AddMonoidHom.mk' ULift.up fun _ _ ↦ rfl)
          ((Units.map (algebraMap A (g c).1).1).comp compatibleRootsOfUnity.1).toAdditiveRight,
        Gm.ext.2 ((congrArg (fun x : Aˣ ↦ algebraMap A (g c).1 x)
          compatibleRootsOfUnity_ofAdd_one).trans (map_one _))⟩)
    (by
      intros
      congr
      ext
      exact Gm.ext.2 ((g.map _).1.hom.2 _).symm)

end TateModule

section TateAction

open CategoryTheory AddCommGrpCat Polynomial Module TotalH Function TensorProduct NeZero
  AddCommGroup

set_option backward.isDefEq.respectTransparency false

variable {C C' : Type _} [Category C] [Category C'] {ℓ : ℕ} {A : Type} [CommRing A]
  {g : C ⥤ TestOver A} [u : InvertsPrime A ℓ] {S S' P F : AbFunctor C}

/-- For t in the Tate module at c, the value t(1/ℓ) is an ℓ-th root of unity of the ring g(c):
ℓ • t(1/ℓ) = t(1), which is the unit 1 (written 0, as the group of units is written additively). -/
private lemma tateModule_apply_inv_mem_rootsOfUnity {c : C} (t : tateModule g c) :
    (t.val (1 / ℓ)).down ∈ rootsOfUnity ℓ ((ringOf g).obj c) := by
  have h_pow : ℓ • t.val (1 / ℓ) = 0 := by
    calc ℓ • t.val (1 / ℓ) = (ℓ • t.val.comp (.mulRight (ℓ : ℚ)⁻¹)) 1 := by
          simp only [AddMonoidHom.smul_apply, AddMonoidHom.comp_apply, AddMonoidHom.mulRight_apply,
            one_mul, one_div]
      _ = t.val 1 := by rw [AddMonoidHom.nsmul_comp_mulRight_inv_natCast]
      _ = 0 := t.property
  exact congrArg ULift.down h_pow

/-- For a ring map ψ from g(c) to K, the additive map t ↦ ψ(t(1/ℓ)) from the Tate module at c to
the ℓ-th roots of unity of K, written additively. -/
private def tateRoot {c : C} {K : Type} [CommRing K] (ψ : (ringOf g).obj c →+* K) :
    tateModule g c →+ Additive (rootsOfUnity ℓ K) :=
  (restrictRootsOfUnity ψ ℓ).toAdditive.comp
    (.mk' (fun t ↦ ⟨(t.val (1 / ℓ)).down, tateModule_apply_inv_mem_rootsOfUnity t⟩) fun _ _ ↦ rfl)

/-- For a ring map ψ from g(c) to a domain K, the image ψ(ε(1/ℓ)) of the section
ε = `Existence.Variety.tateGen` is a primitive ℓ-th root of unity. -/
private lemma isPrimitiveRoot_tateRoot_tateGen {c : C} {K : Type} [CommRing K] [IsDomain K]
    (ψ : (ringOf g).obj c →+* K) :
    IsPrimitiveRoot (tateRoot ψ (tateGen g c (.of ⟨⟩))).val ℓ := by
  -- ψ(ε(1/ℓ)) is the image of a root of the ℓ-th cyclotomic polynomial, and ℓ ≠ 0 in K
  let φ : A →+* K := ψ.comp (algebraMap A (g c).obj)
  have h_unit : IsUnit (ℓ : K) := by simpa using (InvertsPrime.isUnit_prime (A := A)).map φ
  have h_ne_zero : NeZero (ℓ : K) := ⟨h_unit.ne_zero⟩
  have h_val : ((tateRoot ψ (tateGen g c (.of ⟨⟩))).val : K) =
      φ ((compatibleRootsOfUnity (A := A)).val (.ofAdd (1 / ℓ))) := by
    simp only [tateRoot, tateGen, freeAb.desc_of]
    rfl
  have h_root : (cyclotomic ℓ K).IsRoot ((tateRoot ψ (tateGen g c (.of ⟨⟩))).val : K) := by
    rw [h_val, ← map_cyclotomic ℓ φ]
    exact isRoot_cyclotomic_compatibleRootsOfUnity.map
  exact IsPrimitiveRoot.coe_units_iff.mp (isRoot_cyclotomic_iff.mp h_root)

/-- Let A be local and absolutely integrally closed, with the prime ℓ invertible in A. If ℓ kills
every value of S and F satisfies Zariski descent along g (a subfunctor that contains everything near
each maximal ideal of the rings g(c) is dense for F), then the map S → S ⊗ 𝕋, x ↦ x ⊗ ε, induces
bijections on all Ext^n(−, F). Here 𝕋 is the Tate module and ε = `Existence.Variety.tateGen`. -/
lemma isCohomEquiv_tensorPoint_tateGen (hS : ∀ (c : C) (x : S c), ℓ • x = 0)
    (hF : HasZariskiDescent (ringOf g) F) :
    IsCohomEquiv F (tensorPoint (tateGen g) S) := by
  -- The map is locally bijective. In the localization at a maximal ideal, a domain, ζ = ε (1 / ℓ)
  -- is a primitive ℓ-th root of unity. So s ⊗ ε = 0 forces s = 0; and every t in the Tate module
  -- is i • ε plus an element t' that is locally divisible by ℓ, so that s ⊗ t' is locally zero.
  let ε {c : C} : tateModule g c := tateGen g c (.of ⟨⟩)
  -- The localization at a maximal ideal is a local domain, absolutely integrally closed.
  have h_local {d : C} (m : Ideal ((ringOf g).obj d)) [m.IsPrime] :
      IsAbsIntegrallyClosedLocal (Localization.AtPrime m) :=
    (IsTest.exists_valuationSubring_atPrime (g d).property m).left
  -- It suffices that kernel and cokernel are locally zero; by Zariski descent this is tested near
  -- each maximal ideal m, along each map f from c.
  have h_prim {c d : C} (f : c ⟶ d) (m : Ideal ((ringOf g).obj d)) [m.IsPrime] :
      IsPrimitiveRoot (tateRoot ((algebraMap _ (Localization.AtPrime m)).comp
        ((ringOf g).map f).hom) (ε (c := c))).val ℓ :=
    isPrimitiveRoot_tateRoot_tateGen _
  refine LocalIso.isCohomEquiv ⟨?_, ?_⟩
  · -- Kernel: the discrete logarithm l to the base ζ turns s ⊗ ε = 0 into l ζ • s = 0.
    rintro c (s : S c) hs
    refine hF fun d f m hm ↦ ?_
    let ψ : (ringOf g).obj c →+* Localization.AtPrime m :=
      (algebraMap _ (Localization.AtPrime m)).comp ((ringOf g).map f.down).hom
    have hζ : IsPrimitiveRoot (tateRoot ψ ε).val ℓ := h_prim f.down m
    have h_zmod : Module (ZMod ℓ) (S c) := zmodModule (hS c)
    let l : Additive (rootsOfUnity ℓ (Localization.AtPrime m)) ≃+ ZMod ℓ :=
      (hζ.zmodEquivZPowers.trans (MulEquiv.toAdditive (MulEquiv.subgroupCongr hζ.zpowers_eq))).symm
    have hl : l (tateRoot ψ ε) ≠ 0 :=
      l.map_ne_zero_iff.mpr fun h ↦ hζ.ne_one Fact.out (congrArg Subtype.val h)
    -- pair s ⊗ t with l (tateRoot ψ t) ∈ ZMod ℓ, which acts on S c
    let pairing : S c →ₗ[ℤ] tateModule g c →ₗ[ℤ] S c :=
      ((l.toAddMonoidHom.comp (tateRoot ψ)).toIntLinearMap.smulRight 1).flip
    have h_tmul : s ⊗ₜ[ℤ] ε = 0 := hs
    have h_smul : l (tateRoot ψ ε) • s = 0 := by
      simpa [pairing] using congrArg (lift pairing) h_tmul
    obtain rfl : s = 0 := (smul_eq_zero_iff_right hl).mp h_smul
    exact ⟨1, m.one_notMem, fun b f' _ ↦ map_zero (S.map _).hom⟩
  · -- Cokernel: t (1 / ℓ) = ζ ^ i at m, so y = t' (1 / ℓ) is 1 at m for t' = t - i • ε.
    intro c t
    refine t.inductionOn (fun s t ↦ hF fun d f m hm ↦ ?_) fun _ _ ↦ add_mem
    let ψ : (ringOf g).obj c →+* Localization.AtPrime m :=
      (algebraMap _ (Localization.AtPrime m)).comp ((ringOf g).map f.down).hom
    have hζ : IsPrimitiveRoot (tateRoot ψ ε).val ℓ := h_prim f.down m
    obtain ⟨i, hi : (tateRoot ψ ε).val ^ i = (tateRoot ψ t).val⟩ :=
      hζ.zpowers_eq.ge (tateRoot ψ t).property
    let t' : tateModule g c := t - i • ε
    let y : (ringOf g).obj c := (t'.val (1 / ℓ)).down.val
    have h_ker : tateRoot ψ t' = 0 := by
      rw [map_sub, map_zsmul, show i • tateRoot ψ ε = tateRoot ψ t from Subtype.ext hi, sub_self]
    -- read in the localization, ψ(t'(1/ℓ)) = 1
    have hy : ψ y = 1 :=
      congrArg (fun r : Additive (rootsOfUnity ℓ (Localization.AtPrime m)) ↦
        ((r.val : (Localization.AtPrime m)ˣ) : Localization.AtPrime m)) h_ker
    -- Hence a y = a for some a outside m, and where a is a unit, y = 1.
    obtain ⟨a, ha⟩ :
        ∃ a : m.primeCompl, (a : (ringOf g).obj d) * (ringOf g).map f.down y = a * 1 :=
      Localization.isLocalization.exists_of_eq (hy.trans (map_one _).symm)
    refine ⟨a, a.property, fun b f' h_unit ↦ ?_⟩
    have hy_map : (ringOf g).map (f.down ≫ f') y = 1 := by
      rw [(ringOf g).map_comp_apply, ← h_unit.mul_eq_left, ← map_mul, ha, mul_one]
    -- There, for the image τ of t', τ (· / ℓ) lies in the Tate module, so τ is divisible by ℓ,
    -- which kills S.
    let τ : tateModule g b := (tateModule g).map (f.down ≫ f') t'
    let τ' : tateModule g b := ⟨τ.val.comp (.mulRight (ℓ : ℚ)⁻¹), Gm.ext.mpr hy_map⟩
    have hτ : τ = ℓ • τ' := Subtype.ext (AddMonoidHom.nsmul_comp_mulRight_inv_natCast τ.val ℓ).symm
    have h_zero : S.map (f.down ≫ f') s ⊗ₜ[ℤ] τ = 0 := by rw [hτ, ← smul_tmul, hS, zero_tmul]
    -- In the cokernel s ⊗ t and s ⊗ t' agree, as they differ by (i • s) ⊗ ε.
    have h_sub : (i • s) ⊗ₜ[ℤ] ε = s ⊗ₜ[ℤ] t - s ⊗ₜ[ℤ] t' := by simp [t', tmul_sub, smul_tmul]
    have h_class : (abCoker.π ((tensorPoint (tateGen g)).app S)).app c (s ⊗ₜ[ℤ] t) =
        (abCoker.π ((tensorPoint (tateGen g)).app S)).app c (s ⊗ₜ[ℤ] t') :=
      QuotientAddGroup.eq_iff_sub_mem.mpr ⟨i • s, h_sub⟩
    calc _ = (abCoker ((tensorPoint (tateGen g)).app S)).map (f.down ≫ f')
          ((abCoker.π ((tensorPoint (tateGen g)).app S)).app c (s ⊗ₜ[ℤ] t')) :=
        congrArg ((abCoker ((tensorPoint (tateGen g)).app S)).map (f.down ≫ f')) h_class
      _ = 0 := congrArg _ h_zero

/-! ### The action on coefficients and the product with a class -/

variable (M K : TorsionCoeff g) (φ : C' ⥤ C) (M' : TorsionCoeff (φ ⋙ g))
  (T : TotalH (φ ⋙ K.functor) M'.functor)

/-- The action of the Tate module 𝕋 on a coefficient M: the class in Ext⁰(M ⊗ 𝕋, M) whose
pull-back along x ↦ x ⊗ ε, ε = `Existence.Variety.tateGen`, is the identity. -/
def TorsionCoeff.tateAction : H ((abTensor.flip.obj (tateModule g)).obj M.functor) M.functor 0 :=
  surjInv (isCohomEquiv_tensorPoint_tateGen M.prime_smul_eq_zero M.zariski_descent 0).2
    (Abelian.Ext.mk₀ (𝟙 ((𝟭 (AbFunctor C)).obj M.functor)))

/-- The class `Existence.Variety.TorsionCoeff.tateAction` of M pulls back along x ↦ x ⊗ ε to the identity
class of M (ε = `Existence.Variety.tateGen`). -/
lemma TorsionCoeff.pullbackAlong_tensorPoint_tateAction :
    pullbackAlong (tensorPoint (tateGen g) M.functor) M.tateAction.toTotalH = homClass
      (𝟙 M.functor) := by
  -- `M.tateAction` is defined as a preimage of the identity class under this pull-back
  rw [pullbackAlong_of, show H.map M.functor (tensorPoint (tateGen g) M.functor) 0 M.tateAction =
    Abelian.Ext.mk₀ (𝟙 M.functor) from
      surjInv_eq (isCohomEquiv_tensorPoint_tateGen M.prime_smul_eq_zero M.zariski_descent 0).2 _]
  rfl

/-- The generator ε acts as the identity: for a class y in total Ext(S, M), the Yoneda composite of
x ↦ x ⊗ ε, y ⊗ 𝕋 and `Existence.Variety.TorsionCoeff.tateAction` of M is y (𝕋 the Tate module,
ε = `Existence.Variety.tateGen`). -/
lemma TorsionCoeff.pullbackAlong_tensorPoint_comp_tateAction (y : TotalH S M.functor) :
    pullbackAlong (tensorPoint (tateGen g) S)
      (TotalH.comp (TotalH.map (abTensor.flip.obj (tateModule g)) y)
        M.tateAction.toTotalH) = y := by
  -- By naturality x ↦ x ⊗ ε moves past `y`; and `M.tateAction` pulls back along this map to the
  -- identity class.
  calc _ = TotalH.comp (TotalH.map (𝟭 (AbFunctor C)) y)
          (pullbackAlong (tensorPoint (tateGen g) M.functor) M.tateAction.toTotalH) :=
        TotalH.comp_assoc_of_sq (y.naturality (tensorPoint (tateGen g))).symm _
    _ = TotalH.comp y (homClass (𝟙 M.functor)) := by
        rw [M.pullbackAlong_tensorPoint_tateAction, TotalH.map_id]
        rfl
    _ = y := TotalH.comp_id

/-- For coefficients K along g and M' along g∘φ, every class T in total Ext(K∘φ, M') commutes
with the actions μ = `Existence.Variety.TorsionCoeff.tateAction` of the Tate module 𝕋: in diagram
order, μ_K restricted along φ and then T equals T ⊗ 𝕋 and then μ_{M'}. -/
lemma TorsionCoeff.tateAction_comm :
    mapThenComp (restrictAlong φ) T K.tateAction.toTotalH =
      TotalH.comp (TotalH.map (abTensor.flip.obj (tateModule (φ ⋙ g))) T)
        M'.tateAction.toTotalH := by
  -- Pull-back along x ↦ x ⊗ ε is injective on classes with values in `M'.functor`, and it sends
  -- both sides to `T`, because ε acts as the identity on both coefficients.
  apply (isCohomEquiv_tensorPoint_tateGen (S := φ ⋙ K.functor)
    (fun (c : C') ↦ K.prime_smul_eq_zero (φ.obj c))
    M'.zariski_descent).bijective_pullbackAlong.injective
  rw [M'.pullbackAlong_tensorPoint_comp_tateAction T]
  -- On the left, the action on K restricted along φ pulls back to the identity class as well.
  have h_restricted :
      pullbackAlong (tensorPoint (tateGen (φ ⋙ g)) (φ ⋙ K.functor))
        (TotalH.map (restrictAlong φ) K.tateAction.toTotalH) = homClass (𝟙 (φ ⋙ K.functor)) := by
    have h_mapped :
        TotalH.map (restrictAlong φ)
            (pullbackAlong (tensorPoint (tateGen g) K.functor) K.tateAction.toTotalH) =
          TotalH.map (restrictAlong φ) (homClass (𝟙 K.functor)) :=
      congrArg _ K.pullbackAlong_tensorPoint_tateAction
    rw [map_pullbackAlong, map_homClass, CategoryTheory.Functor.map_id] at h_mapped
    exact h_mapped
  calc _ = TotalH.comp (pullbackAlong (tensorPoint (tateGen (φ ⋙ g)) (φ ⋙ K.functor))
          (TotalH.map (restrictAlong φ) K.tateAction.toTotalH)) T :=
        (TotalH.comp_assoc _ _).symm
    _ = T := by
        rw [h_restricted]
        exact TotalH.pullbackAlong_id

/-- The product with a class ξ in total Ext(P, 𝕋), 𝕋 the Tate module `Existence.Variety.tateModule`. For
S with flat values it is the additive map y ↦ y · ξ from total Ext(S, M) to total Ext(S ⊗ P, M),
where y · ξ is the Yoneda composite S ⊗ P → S ⊗ 𝕋 → M ⊗ 𝕋 → M of S ⊗ ξ, y ⊗ 𝕋 and
`Existence.Variety.TorsionCoeff.tateAction`. -/
def TorsionCoeff.mulClass [HasFlatValues S] (ξ : TotalH P (tateModule g)) :
    TotalH S M.functor →+ TotalH ((abTensor.obj S).obj P) M.functor :=
  (ξ.map (abTensor S)).comp.comp (mapThenComp (abTensor.flip (tateModule g)) M.tateAction.toTotalH)

lemma TorsionCoeff.mulClass_apply [HasFlatValues S] (ξ : TotalH P (tateModule g))
    (y : TotalH S M.functor) :
    M.mulClass ξ y = TotalH.comp (TotalH.map (abTensor S) ξ)
      (mapThenComp (abTensor.flip (tateModule g)) M.tateAction.toTotalH y) :=
  rfl

/-- The product is natural in the coefficient. Let φ : C' ⥤ C, K a coefficient along g (an ℓ-torsion
functor with Zariski descent, `TorsionCoeff`) and M' one along φ ⋙ g, and let S have flat values.
Let y be a class in total Ext(S, K), ξ one in total Ext(P, 𝕋) (𝕋 the Tate module) and T one in total
Ext(K∘φ, M'). Restricting the product y · ξ ∈ total Ext(S ⊗ P, K) along φ and composing with T gives
the product of (y restricted, then T) with ξ restricted. -/
lemma TorsionCoeff.mulClass_naturality [HasFlatValues S] (ξ : TotalH P (tateModule g))
    (y : TotalH S K.functor) :
    mapThenComp (restrictAlong φ) T (K.mulClass ξ y) =
      M'.mulClass (S := φ ⋙ S) (P := φ ⋙ P) (TotalH.map (restrictAlong φ) ξ)
        (mapThenComp (restrictAlong φ) T y) := by
  -- Both sides expand to the product of S ⊗ ξ, y ⊗ 𝕋, `T` ⊗ 𝕋 and the action μ (𝕋 the Tate
  -- module): restriction along φ and tensoring with 𝕋 are multiplicative, and `T` commutes with μ.
  -- Restricting along φ and tensoring commute, as the two composite functors agree by definition.
  have h_ξ : TotalH.map (restrictAlong φ) (TotalH.map (abTensor.obj S) ξ) =
      TotalH.map (abTensor.obj (φ ⋙ S)) (TotalH.map (restrictAlong φ) ξ) := by
    rw [TotalH.map_map, TotalH.map_map]
    rfl
  have h_y : TotalH.map (restrictAlong φ) (TotalH.map (abTensor.flip.obj (tateModule g)) y) =
      TotalH.map (abTensor.flip.obj (tateModule (φ ⋙ g))) (TotalH.map (restrictAlong φ) y) := by
    rw [TotalH.map_map, TotalH.map_map]
    rfl
  calc mapThenComp (restrictAlong φ) T (K.mulClass ξ y)
      = TotalH.comp (TotalH.map (restrictAlong φ) (TotalH.map (abTensor.obj S) ξ))
          (TotalH.comp
            (TotalH.map (restrictAlong φ) (TotalH.map (abTensor.flip.obj (tateModule g)) y))
            (TotalH.comp (TotalH.map (restrictAlong φ) K.tateAction.toTotalH) T)) :=
        (map_comp_assoc (restrictAlong φ) T).trans
          (congrArg _ (map_comp_assoc (restrictAlong φ) T))
    _ = TotalH.comp (TotalH.map (abTensor.obj (φ ⋙ S)) (TotalH.map (restrictAlong φ) ξ))
          (TotalH.comp
            (TotalH.map (abTensor.flip.obj (tateModule (φ ⋙ g))) (TotalH.map (restrictAlong φ) y))
            (TotalH.comp (TotalH.map (abTensor.flip.obj (tateModule (φ ⋙ g))) T)
              M'.tateAction.toTotalH)) :=
        -- (a term: `rw` cannot match these sides, whose implicit objects differ by unfolding)
        congrArg₂ (fun a b ↦ TotalH.comp a b) h_ξ
          (congrArg₂ (fun a b ↦ TotalH.comp a b) h_y (K.tateAction_comm φ M' T))
    _ = M'.mulClass (S := φ ⋙ S) (P := φ ⋙ P) (TotalH.map (restrictAlong φ) ξ)
          (mapThenComp (restrictAlong φ) T y) :=
        congrArg _ (map_comp_assoc (abTensor.flip.obj (tateModule (φ ⋙ g))) _).symm

/-- Let Θ be a theory along g (an ℓ-torsion coefficient F = Θ.functor with Zariski descent that
behaves well on closed loci). Let J be a compatible family of ideals J_c of the rings g(c), and
U = `relFreeAb J.topLocus` (ℤ modulo ℤ[V], V the locus where J is the unit ideal). Let ξ be a class
in Ext²(U, 𝕋), 𝕋 the Tate module. If a, a' : S' → S, between functors with flat values, agree at
every c with J_c = 0, then (a^*y) · ξ = (a' ⊗ U)^*(y · ξ) for every class y in total Ext(S, F). Here
y · ξ in total Ext(S ⊗ U, F) is the Yoneda composite of S ⊗ ξ, y ⊗ 𝕋 and the action of 𝕋 on F. -/
lemma Theory.mulClass_congr_of_eq_on_zeros [HasFlatValues S] [HasFlatValues S'] (Θ : Theory g)
    (J : IdealFamily (ringOf g)) (ξ : H (relFreeAb J.topLocus) (tateModule g) 2)
    {a a' : S' ⟶ S} (h_agree : ∀ c : C, J.ideal c = ⊥ → a c = a' c) (y : TotalH S Θ.functor) :
    Θ.mulClass ξ.toTotalH (pullbackAlong a y) =
      pullbackAlong (abTensor.map a' (relFreeAb J.topLocus)) (Θ.mulClass ξ.toTotalH y) := by
  -- The product z · ξ is z ⊗ U, then F ⊗ U → F_J ⊗ U, then one class v that depends only on ξ; here
  -- F = `Θ.functor`, F_J = `J.zerosCoeff Θ.functor` and U = `relFreeAb J.topLocus`. So z · ξ
  -- depends only on the image of z with coefficients F_J, and there the pull-backs along a and a'
  -- agree.
  let Φ : AbFunctor C ⥤ AbFunctor C := abTensor.flip.obj (relFreeAb J.topLocus)
  -- By `exists_isTensorClass`, a class w from F ⊗ U to F ⊗ 𝕋 (𝕋 the Tate module) has
  -- z ∪ ξ = (z ⊗ U, then w).
  obtain ⟨w, hw⟩ :
      ∃ w : TotalH (Φ.obj Θ.functor) ((abTensor.flip.obj (tateModule g)).obj Θ.functor),
        ∀ (S : AbFunctor C) [HasFlatValues S] (z : TotalH S Θ.functor),
          TotalH.comp (.map Φ z) w = z.cup ξ.toTotalH := by
    obtain ⟨family, h_family⟩ := exists_isTensorClass ξ
    refine ⟨(family C (𝟭 C) Θ.functor).toTotalH, fun S _ z ↦ ?_⟩
    -- for S with flat values the class of the family is S ⊗ ξ
    have h_flat : (family C (𝟭 C) S).toTotalH = TotalH.map (abTensor.obj S) ξ.toTotalH :=
      (h_family.eq_of_flat C (𝟭 C) S).trans (congrArg _ TotalH.map_id)
    refine (h_family.comm C (𝟭 C) S Θ.functor z).trans ?_
    rw [h_flat]
    rfl
  -- The sections of ker (F → F_J) ⊗ U are locally zero: locally s dies, or J is the unit ideal
  -- and then U is zero.
  have h_loc (c : C) (t : Φ (kerComplex (J.toZerosCoeff Θ.functor)).X₁ c) :
      t ∈ locallyZero Θ.functor _ c := by
    refine t.inductionOn (fun s r ↦ ?_) fun x y hx hy ↦ add_mem hx hy
    refine (Θ.zariski_descent (Θ.isZariskiLocallyTop_ker_toZerosCoeff J)).of_preimage_le
      (pointMap s) fun b f hf ↦ ?_
    show (kerComplex (J.toZerosCoeff Θ.functor)).X₁.map f.down s ⊗ₜ[ℤ]
        (relFreeAb J.topLocus).map f.down r = 0
    rcases hf with (hs : (kerComplex (J.toZerosCoeff Θ.functor)).X₁.map f.down s = 0) | hb
    · -- s dies along f
      rw [hs, zero_tmul]
    · -- J is the unit ideal at b, where the relative chains U vanish
      have h_r : (relFreeAb J.topLocus).map f.down r = 0 :=
        AddSubgroup.mem_bot.mp (relFreeAb.mem_of_mk_mem ⊥ (fun _ ↦ relFreeAb.mk_eq_zero hb) _)
      simp [h_r]
  -- Hence F ⊗ U → F_J ⊗ U is an equivalence for F, and the class (w, then the action) lifts to v.
  have h_eqv : IsCohomEquiv Θ.functor ((kerComplex (J.toZerosCoeff Θ.functor)).map Φ).g :=
    isCohomEquiv_quotient_of_acyclic
      ((kerComplex_shortExact fun _ ↦ Quot.mk_surjective).map_of_exact Φ)
      (cohomology_eq_zero_of_locallyZero h_loc)
  obtain ⟨v, hv⟩ : ∃ v : TotalH (Φ.obj (J.zerosCoeff Θ.functor)) Θ.functor,
      pullbackAlong (Φ.map (J.toZerosCoeff Θ.functor)) v = w.comp Θ.tateAction.toTotalH :=
    h_eqv.bijective_pullbackAlong.surjective (w.comp Θ.tateAction.toTotalH)
  have h_dot (S : AbFunctor C) [HasFlatValues S] (z : TotalH S Θ.functor) :
      Θ.mulClass ξ.toTotalH z =
        TotalH.comp (.map Φ (z.comp (.homClass (J.toZerosCoeff Θ.functor)))) v := by
    rw [map_comp_assoc, map_homClass, hv]
    exact (TotalH.comp_assoc_of_sq (hw S z) _).symm
  -- The inclusion of ker (a - a') is bijective where J = 0, a dense locus for F_J, and it
  -- equalizes a and a'.
  have h_ker : IsCohomEquiv (J.zerosCoeff Θ.functor) (kerComplex (a - a')).f :=
    (Θ.isCohomDense_botLocus J).isCohomEquiv_of_bijective_on fun (c : C) (hc : J.ideal c = ⊥) ↦ by
      have h_mem (x : S' c) : x ∈ ((a - a').app c).hom.ker := by simp [h_agree c hc]
      exact ⟨Subtype.val_injective, fun x ↦ ⟨⟨x, h_mem x⟩, rfl⟩⟩
  -- the inclusion ι of ker (a - a') has ι ≫ a = ι ≫ a'
  let ι : (kerComplex (a - a')).X₁ ⟶ S' := (kerComplex (a - a')).f
  have h_equalizes : ι ≫ a = ι ≫ a' :=
    sub_eq_zero.mp ((Preadditive.comp_sub ι a a').symm.trans (kerComplex (a - a')).zero)
  have h_classes :
      TotalH.comp (homClass ι) (homClass a) = TotalH.comp (homClass ι) (homClass a') := by
    rw [← homClass_comp, ← homClass_comp, h_equalizes]
  have h_pull (z : TotalH S (J.zerosCoeff Θ.functor)) : pullbackAlong a z = pullbackAlong a' z :=
    h_ker.bijective_pullbackAlong.injective (TotalH.comp_assoc_of_sq h_classes z)
  calc Θ.mulClass ξ.toTotalH (pullbackAlong a y)
      = TotalH.comp
          (TotalH.map Φ (pullbackAlong a (y.comp (homClass (J.toZerosCoeff Θ.functor))))) v := by
        rw [h_dot, TotalH.comp_assoc]
    _ = TotalH.comp
          (TotalH.map Φ (pullbackAlong a' (y.comp (homClass (J.toZerosCoeff Θ.functor))))) v := by
        rw [h_pull]
    _ = pullbackAlong (Φ.map a')
          (TotalH.comp (TotalH.map Φ (y.comp (homClass (J.toZerosCoeff Θ.functor)))) v) := by
        rw [map_comp_assoc, map_homClass]
    _ = pullbackAlong (abTensor.map a' (relFreeAb J.topLocus)) (Θ.mulClass ξ.toTotalH y) := by
        -- `Φ.map a'` is a' ⊗ U by definition; the two sides differ only in how this is written
        rw [← h_dot]
        rfl

end TateAction

end Existence.Variety
end
