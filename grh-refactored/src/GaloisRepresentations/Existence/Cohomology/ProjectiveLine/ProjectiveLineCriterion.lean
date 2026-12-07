module

public import GaloisRepresentations.Existence.Cohomology.ProjectiveLine.PerfectLine
public import GaloisRepresentations.Existence.Cohomology.ProperBaseChange.ZeroLocusCohomology
public import GaloisRepresentations.Existence.Cohomology.ChernClasses.ChernClass
public import GaloisRepresentations.Existence.Cohomology.ChernClasses.KummerTateAction
public import GaloisRepresentations.Existence.Cohomology.ChernClasses.ProjectiveLineFormula
public import GaloisRepresentations.Existence.Cohomology.ProjectiveLine.TodaCancellation
public import GaloisRepresentations.Existence.Cohomology.Etale.AdditiveYoneda
public import GaloisRepresentations.Existence.Cohomology.Etale.CohomologyAsExt
public import GaloisRepresentations.Existence.Cohomology.Etale.CohomologyFunctoriality
public import GaloisRepresentations.Existence.Cohomology.TorsionCoefficients.SliceCohomology
public import GaloisRepresentations.Existence.Cohomology.TorsionCoefficients.TensorClasses
public import GaloisRepresentations.Existence.Cohomology.TorsionCoefficients.TorsionTheories

/-!
# A criterion for the projective line formula

Interpret cup product with η on the slice and give a criterion using the Toda square.

## Relation to the literature

Source: undetermined.
-/

open Analysis ClassField Existence FormalSeries MatrixAlgebra NumberFields PadicHodge UnitaryGroups

@[expose] public section

section TiltedLineFormula

set_option backward.isDefEq.respectTransparency false

namespace Existence.Variety
open FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety

open CategoryTheory Limits Abelian TotalH PerfectLine projLine Finsupp
open ShortComplex (exact_cokernel ShortExact)
open Function hiding comp comp_id comp_assoc

variable {C : Type 1} [Category.{0} C] {W' W Z₀ : AbFunctor C} {S T : ShortComplex (AbFunctor C)}
variable {ℓ : ℕ}
  {A : Type} [CommRing A] [InvertsPrime A ℓ]
  {g : C ⥤ TestOver A} (M : TorsionCoeff g) (Θ : Theory g)
  {S : AbFunctor C} [HasFlatValues S]

-- Keeps definitional checks from unfolding the Ext groups and their group structure.
seal CategoryTheory.Abelian.Ext addCommGroupH in
/-- Let `S` have flat values, let `M` be a torsion coefficient and let `v` lie in total Ext(S, M).
Take the product `v η` in total Ext(S ⊗ ℤ[ℙ¹], M), with η = `etaClass g`, and move it by
`sliceEquiv` to the category of points (c, x) of ℙ¹. The result is the restriction of `v` there
composed with `cupClass`, the product with η at the tautological point x. -/
lemma TorsionCoeff.sliceEquiv_mulClass (v : TotalH S M.functor) :
    sliceEquiv (M.mulClass (etaClass g).toTotalH v) =
      comp (TotalH.map (restrictAlong (elementsProj (projLineAlong g))) v) M.cupClass.toTotalH := by
  let π : (projLineAlong g).Elements ⥤ C := elementsProj (projLineAlong g)
  let η : TotalH (freeAb (projLineAlong (π ⋙ g))) (tateModule (π ⋙ g)) :=
    (etaClass (π ⋙ g)).toTotalH
  -- Restricting along `π` and composing with the identity class is restricting along `π`.
  have h_id {N : AbFunctor C} (x : TotalH N M.functor) :
      mapThenComp (restrictAlong π) (homClass (𝟙 (π ⋙ M.functor))) x = TotalH.map (restrictAlong π)
        x :=
    comp_id
  -- Restriction to the points of the line commutes with the product by η, and η restricts to η.
  have h_res : TotalH.map (restrictAlong π) (M.mulClass (etaClass g).toTotalH v) =
      M.onElements.mulClass (S := π ⋙ S) η (TotalH.map (restrictAlong π) v) :=
    calc TotalH.map (restrictAlong π) (M.mulClass (etaClass g).toTotalH v)
      _ = M.onElements.mulClass (S := π ⋙ S) (TotalH.map (restrictAlong π) (etaClass g).toTotalH)
          (mapThenComp (restrictAlong π) (homClass (𝟙 (π ⋙ M.functor))) v) :=
        (h_id _).symm.trans (M.mulClass_naturality π M.onElements _ _ v)
      _ = M.onElements.mulClass (S := π ⋙ S) η (TotalH.map (restrictAlong π) v) :=
        congrArg₂ (fun ξ y ↦ M.onElements.mulClass (S := π ⋙ S) ξ y)
          (map_restrictAlong_etaClass ..) (h_id v)
  -- Restricting and then evaluating at the tautological point is the definition of `sliceEquiv`.
  calc sliceEquiv (M.mulClass (etaClass g).toTotalH v)
    _ = pullbackAlong (tensorPoint (freeAb.map tautologicalSection) (π ⋙ S))
        (M.onElements.mulClass (S := π ⋙ S) η (TotalH.map (restrictAlong π) v)) :=
      congrArg _ h_res
    _ = comp (TotalH.map (restrictAlong π) v) M.cupClass.toTotalH :=
      M.onElements.mulClass_eq_comp_etaAt (S := π ⋙ S) η _ rfl _

/-- Let `Θ` be a theory along `g` with coefficient `F` (an `ℓ`-torsion coefficient with Zariski
descent that behaves well on closed loci), `S` a functor with flat ℤ-module values, and `x` a class
in total `Ext(S ⊗ ℤ[ℙ¹], F)` whose pull-back along `s ↦ s ⊗ [(1 : 1)]` is zero. Then
`x(q) η(r) = x(r) η(q)` (Yoneda composites) for all sections `q`, `r` of the line. Here `x(q)` is
the pull-back of `x` along `s ↦ s ⊗ [q]`, and `η(r) = Θ.etaAt r ∈ Ext²(F, F)` is the composite
`F → F ⊗ ℤ[ℙ¹] → (F ⊗ T)[2] → F[2]` of `y ↦ y ⊗ [r]`, of `F ⊗ η` and of the action of the Tate
module `T`. -/
lemma etaAt_swap (x : TotalH (abTensor S (freeAb (projLineAlong g))) Θ.functor)
    (h_inf : pullbackAlong (tensorPoint (freeAbSectionMap (basePt g)) S) x = 0)
    (q r : (projLineAlong g).sections) :
    comp (pullbackAlong (tensorPoint (freeAbSectionMap q) S) x)
        (Θ.etaAt (freeAbSectionMap r)).toTotalH =
      comp (pullbackAlong (tensorPoint (freeAbSectionMap r) S) x)
        (Θ.etaAt (freeAbSectionMap q)).toTotalH := by
  -- `t q` is evaluation at `q`, and `o q r` is the product `x(q) η(r)`.
  let t (q : (projLineAlong g).sections) : S ⟶ abTensor S (freeAb (projLineAlong g)) :=
    tensorPoint (freeAbSectionMap q) S
  let o (q r : (projLineAlong g).sections) : TotalH S Θ.functor :=
    comp (pullbackAlong (t q) x) (Θ.etaAt (freeAbSectionMap r)).toTotalH
  -- `η_q + η_r` comes from a class `ξ` relative to the locus where `J` is the unit ideal, and
  -- `q = r` where `J = 0`: the product with it does not see the difference of `t q` and `t r`.
  have h_sum (q r : (projLineAlong g).sections) : o q q + o q r = o r q + o r r := by
    obtain ⟨J, hJ, ξ, hξ⟩ := exists_etaClass_supported_diagonal q r
    have h_cut (a : (projLineAlong g).sections) (ha : ∀ c : C, J.ideal c = ⊥ → t a c = t r c) :
        o a q + o a r = pullbackAlong (tensorPoint (relFreeAb.π J.topLocus) S)
          (pullbackAlong ((abTensor.map (t r)).app _) (Θ.mulClass (.of _ 2 ξ) x)) := by
      rw [← Θ.mulClass_congr_of_eq_on_zeros J ξ ha x, Θ.mulClass_eq_comp_etaAt _ _ hξ]
      simp [o]
    rw [h_cut r fun _ _ ↦ rfl]
    refine h_cut q fun c hc ↦ ?_
    ext s
    show _ ⊗ₜ FreeAbelianGroup.of (q.val c) = _ ⊗ₜ FreeAbelianGroup.of (r.val c)
    rw [hJ c hc]
  -- Taking `r` to be the base point, where both `x` and `η` vanish, kills the diagonal terms.
  have h_diag (q : (projLineAlong g).sections) : o q q = 0 := by
    have h_eta_base : o q (basePt g) = 0 := Θ.comp_etaAt_basePt _
    have h_x_base (r : (projLineAlong g).sections) : o (basePt g) r = 0 := by
      simp [o, show pullbackAlong (t (basePt g)) x = 0 from h_inf]
    simpa [h_eta_base, h_x_base] using h_sum q (basePt g)
  simpa [h_diag] using h_sum q r

-- Keeps definitional checks from unfolding the group structure of the Ext groups.
seal addCommGroupH in
/-- For a theory `Θ` along `g` and `S` with flat values, the projective line formula
(`Existence.Variety.IsLerayHirschBasis` of `Θ.lineBasis`, the two classes η and 1 indexed by `Bool`) holds
at `S` under two conditions. First, `h_inj`: the product y ↦ y · η is injective, where `η`
(`etaClass g`) is the class in Ext²(ℤ[ℙ¹], 𝕋) with 𝕋 the Tate module, and the map goes from total
Ext(S, F) to total Ext(S ⊗ ℤ[ℙ¹], F). Second, `h_image`: its image contains every `x` on
`S ⊗ ℤ[ℙ¹]` whose slice `sliceEquiv x` times `η`, on the category of points of the line, equals the
restriction of `x` composed with `η` at the tautological point (`Θ.cupClass`). -/
lemma isLerayHirschBasis_lineBasis_of_injective
    (h_inj : Injective (Θ.mulClass (S := S) (etaClass g).toTotalH))
    (h_image : ∀ x : TotalH (abTensor S (freeAb (projLineAlong g))) Θ.functor,
      Θ.onElements.mulClass (S := elementsProj (projLineAlong g) ⋙ S)
          (etaClass (elementsProj (projLineAlong g) ⋙ g)).toTotalH (sliceEquiv x) =
        comp (TotalH.map (restrictAlong (elementsProj (projLineAlong g))) x) Θ.cupClass.toTotalH →
      x ∈ (Θ.mulClass (etaClass g).toTotalH).range) :
    IsLerayHirschBasis Θ.lineBasis S := by
  -- The product with `η` and evaluation `at_inf` at the base point form a short exact sequence.
  -- It is split by `pull`, the pull-back to the points of the line read through `sliceEquiv`,
  -- and its splitting is the Leray–Hirsch map.
  let at_inf : TotalH (abTensor S (freeAb (projLineAlong g))) Θ.functor →+ TotalH S Θ.functor :=
    pullbackAlong (tensorPoint (freeAbSectionMap (basePt g)) S)
  let pull : TotalH S Θ.functor →+ TotalH (abTensor S (freeAb (projLineAlong g))) Θ.functor :=
    sliceEquiv.symm.toAddMonoidHom.comp
      (TotalH.map (restrictAlong (elementsProj (projLineAlong g))))
  have h_exact : Exact (Θ.mulClass (S := S) (etaClass g).toTotalH).toIntLinearMap
      at_inf.toIntLinearMap := by
    -- One inclusion holds as `η` vanishes at the base point.
    have h_comp (v : TotalH S Θ.functor) : at_inf (Θ.mulClass (etaClass g).toTotalH v) = 0 :=
      (Θ.mulClass_eq_comp_etaAt _ _ rfl v).trans (Θ.comp_etaAt_basePt v)
    refine .of_comp_of_mem_range (funext h_comp) fun x h_inf ↦ h_image x (sliceEquiv.injective ?_)
    -- If `x` vanishes at the base point, `etaAt_swap` over pairs of points of the line exchanges
    -- the two tautological points `a`, `b`; this is the criterion `h_image`.
    let π₁ : (projLineAlong g).Elements ⥤ C := elementsProj (projLineAlong g)
    let π₂ : (projLineAlong (π₁ ⋙ g)).Elements ⥤ (projLineAlong g).Elements :=
      elementsProj (projLineAlong (π₁ ⋙ g))
    let a : (projLineAlong (π₂ ⋙ π₁ ⋙ g)).sections :=
      ⟨fun X ↦ (π₂.obj X).2, fun f ↦ (π₂.map f).2⟩
    let b : (projLineAlong (π₂ ⋙ π₁ ⋙ g)).sections := ⟨fun X ↦ X.2, fun f ↦ f.2⟩
    let x' : TotalH (abTensor (π₂ ⋙ π₁ ⋙ S) (freeAb (projLineAlong (π₂ ⋙ π₁ ⋙ g))))
        Θ.onElements.onElements.functor :=
      TotalH.map (restrictAlong π₂) (TotalH.map (restrictAlong π₁) x)
    -- Evaluation at the base point commutes with the two restrictions, and it kills `x`.
    have h_inf' : pullbackAlong
        (tensorPoint (freeAbSectionMap (basePt (π₂ ⋙ π₁ ⋙ g))) (π₂ ⋙ π₁ ⋙ S)) x' = 0 := by
      have h_restrict :
          TotalH.map (restrictAlong π₂) (TotalH.map (restrictAlong π₁) (at_inf x)) = 0 := by
        rw [show at_inf x = 0 from h_inf, map_zero, map_zero]
      -- `using!`: the restricted base point and evaluation there agree with those of the
      -- restricted line only up to unfolding definitions.
      simpa -dsimp [at_inf, map_pullbackAlong] using! h_restrict
    -- Restriction respects products, and it takes `η` at a point to `η` at that point.
    have h_cup : TotalH.map (restrictAlong π₂)
          (comp (TotalH.map (restrictAlong π₁) x) Θ.cupClass.toTotalH) =
        comp x' (Θ.onElements.onElements.etaAt (freeAbSectionMap a)).toTotalH :=
      (map_comp _).trans (congrArg (comp x') (Θ.onElements.map_etaAt_onElements _ _))
    calc sliceEquiv (Θ.onElements.mulClass (S := π₁ ⋙ S) (etaClass (π₁ ⋙ g)).toTotalH
          (sliceEquiv x))
      _ = comp (TotalH.map (restrictAlong π₂) (sliceEquiv x)) Θ.onElements.cupClass.toTotalH :=
        Θ.onElements.sliceEquiv_mulClass (S := π₁ ⋙ S) _
      _ = comp (pullbackAlong (tensorPoint (freeAbSectionMap a) (π₂ ⋙ π₁ ⋙ S)) x')
          (Θ.onElements.onElements.etaAt (freeAbSectionMap b)).toTotalH :=
        congrArg (fun ξ ↦ comp ξ Θ.onElements.cupClass.toTotalH) map_pullbackAlong
      _ = comp (pullbackAlong (tensorPoint (freeAbSectionMap b) (π₂ ⋙ π₁ ⋙ S)) x')
          (Θ.onElements.onElements.etaAt (freeAbSectionMap a)).toTotalH :=
        etaAt_swap Θ.onElements.onElements x' h_inf' a b
      _ = sliceEquiv (N := π₁ ⋙ S) (X := projLineAlong (π₁ ⋙ g))
          (comp (TotalH.map (restrictAlong π₁) x) Θ.cupClass.toTotalH) :=
        (comp_assoc ..).trans (congrArg (pullbackAlong _) h_cup.symm)
  -- Restriction `r` from the points of the line to the base point undoes the pull-back, and it
  -- corresponds to `at_inf` under `sliceEquiv`.
  let r {N : AbFunctor C} : TotalH (elementsProj (projLineAlong g) ⋙ N)
      (elementsProj (projLineAlong g) ⋙ Θ.functor) →+ TotalH N Θ.functor :=
    TotalH.map (restrictAlong (sectionLift (𝟭 C) (basePt g)))
  have h_res {N : AbFunctor C} (x : TotalH N Θ.functor) :
      r (TotalH.map (restrictAlong (elementsProj (projLineAlong g))) x) = x :=
    (x.map_map (restrictAlong (elementsProj (projLineAlong g)))
      (restrictAlong (sectionLift (𝟭 C) (basePt g)))).trans x.map_id
  have h_base (x : TotalH (abTensor S (freeAb (projLineAlong g))) Θ.functor) :
      r (sliceEquiv x) = at_inf x := map_pullbackAlong.trans (congrArg _ (h_res x))
  have h_section (x : TotalH S Θ.functor) : at_inf (pull x) = x := by
    rw [← h_base]
    exact (congrArg r (sliceEquiv.apply_symm_apply _)).trans (h_res x)
  let split : (TotalH S Θ.functor × TotalH S Θ.functor) ≃ₗ[ℤ]
      TotalH (abTensor S (freeAb (projLineAlong g))) Θ.functor :=
    (Exact.splitSurjectiveEquiv h_exact h_inj
      ⟨pull.toIntLinearMap, LinearMap.ext h_section⟩).val.symm
  -- A family indexed by `Bool` is a pair: first the coefficient of `η`, then that of `1`.
  let pair : (Bool →₀ TotalH S Θ.functor) ≃ TotalH S Θ.functor × TotalH S Θ.functor :=
    equivFunOnFinite.trans (.boolArrowEquivProd _)
  refine (Comparison.bijective_iff_of_comm_sq (fun p ↦ ?_) pair.symm.bijective
    sliceEquiv.bijective).1 split.bijective
  -- Both sides are the sum of `π^* p.2` and `π^* p.1 · η`, with `π^*` the restriction to the points
  -- of the line, in opposite orders (`using!` unfolds `restrictAlong` in the type of the groups).
  simpa [split, pair, pull, lerayHirsch, sum_fintype, mapThenComp, TorsionCoeff.lineBasis,
    Θ.sliceEquiv_mulClass, Exact.splitSurjectiveEquiv] using!
    add_comm (TotalH.map (restrictAlong (elementsProj (projLineAlong g))) p.2)
      (comp (TotalH.map (restrictAlong (elementsProj (projLineAlong g))) p.1) Θ.cupClass.toTotalH)

-- Keeps definitional checks from unfolding the group structure of the Ext groups.
seal addCommGroupH in
open TensorProduct in
/-- The projective line formula holds for a theory `Θ` along `g` if the class `η` is cancelled
(`Existence.Variety.IsTodaCancellation`) along a map `i`, with `ε` the generator `tateGen` of the Tate
module, and `S ⊗ coker i` is acyclic for the coefficient of `Θ` whenever `S` has flat values. -/
lemma hasLineFormula_of_isTodaCancellation {B K : AbFunctor C} {i : W' ⟶ W} {δ : W ⟶ W}
    {q : W ⟶ freeAb (projLineAlong g)} {j : B ⟶ freeAb (projLineAlong g)}
    {y : freeAb (onePointFunctor C) ⟶ K} {ω : TotalH B K}
    (h_toda : IsTodaCancellation i δ q (etaClass g) (tateGen g) j y ω)
    (h_acyclic : ∀ (S : AbFunctor C) [HasFlatValues S] (n : ℕ),
      Subsingleton (H (abTensor S (cokernel i)) Θ.functor n)) :
    Θ.HasLineFormula := by
  -- Check the two conditions of `isLerayHirschBasis_lineBasis_of_injective`.
  -- It suffices to treat representable `S = ℤ[h_c]`.
  refine isLerayHirschBasis_of_reprBy fun c ↦
    isLerayHirschBasis_lineBasis_of_injective Θ ((injective_iff_map_eq_zero _).2 fun v hv ↦ ?_)
      fun x hx ↦ ?_
  · -- If `η v = 0`, take `s = 0` in `h_toda`: the action `m` of the Tate module on `v` pulls
    -- back to `0` along the generator `tateGen`, and that pull-back is `v`.
    let Φ : AbFunctor C ⥤ AbFunctor C := abTensor (freeAb (reprBy c))
    let m : TotalH (Φ (tateModule g)) Θ.functor :=
      comp (TotalH.map (abTensor.flip _) v) Θ.tateAction.toTotalH
    have h_eq : pullbackAlong (Φ.map j) (comp (TotalH.map Φ (etaClass g).toTotalH) m) =
        comp (TotalH.map Φ ω) 0 := by
      rw [show comp (TotalH.map Φ (etaClass _).toTotalH) m = 0 from hv, map_zero, map_zero]
    have h_pull : pullbackAlong (tensorPoint (tateGen _) _) m = 0 :=
      (h_toda.pullbackAlong_comp_map_eq Φ (h_acyclic _) (tensorPoint (𝟙 _) _) m 0 h_eq).trans
        (map_zero _)
    exact (Θ.pullbackAlong_tensorPoint_comp_tateAction v).symm.trans h_pull
  -- Write `j^* x = ω w`; the preimage of `x` is `y^* w`. Check this over the points of `ℙ¹`.
  let S : AbFunctor C := freeAb (reprBy c)
  let L : AbFunctor C := freeAb (projLineAlong g)
  obtain ⟨w, hw⟩ : ∃ w : TotalH (abTensor S K) Θ.functor,
      comp (TotalH.map (abTensor S) ω) w = pullbackAlong ((abTensor S).map j) x :=
    h_toda.surjective (abTensor S) (h_acyclic S) _
  refine ⟨pullbackAlong (tensorPoint y _) w, sliceEquiv.injective ?_⟩
  -- Over the points of `ℙ¹`, apply `h_toda` to the functor `Φ`, with `m` the action of the Tate
  -- module on `x` and `s = w η`.
  let π : (projLineAlong g).Elements ⥤ C := elementsProj (projLineAlong g)
  let Φ : AbFunctor C ⥤ AbFunctor (projLineAlong g).Elements := restrictAlong π ⋙ abTensor (π ⋙ S)
  let m : TotalH (Φ (tateModule g)) Θ.onElements.functor :=
    comp (TotalH.map (abTensor.flip (tateModule (π ⋙ g))) (sliceEquiv x))
      Θ.onElements.tateAction.toTotalH
  let s : TotalH (Φ K) Θ.onElements.functor :=
    comp (TotalH.map (restrictAlong π) w) Θ.cupClass.toTotalH
  -- The hypothesis `j^* (η m) = ω s` of `h_toda` follows from `hx` and `hw`.
  have h_eq : pullbackAlong (Φ.map j) (comp (TotalH.map Φ (etaClass g).toTotalH) m) =
      comp (TotalH.map Φ ω) s := by
    have h_eta : comp (TotalH.map Φ (etaClass g).toTotalH) m =
        comp (TotalH.map (restrictAlong π) x) Θ.cupClass.toTotalH := by
      -- `erw`: the left side is the product by `η` of `hx` only up to unfolding `Φ` and `m`.
      erw [← TotalH.map_map, map_restrictAlong_etaClass, hx]
    have h_restrict :
        comp (TotalH.map (restrictAlong π) (pullbackAlong ((abTensor S).map j) x))
          Θ.cupClass.toTotalH =
        comp (TotalH.map (restrictAlong π) (comp (TotalH.map (abTensor S) ω) w))
          Θ.cupClass.toTotalH := by rw [hw]
    rw [h_eta]
    -- `using!`: restriction along the points of `ℙ¹` matches `Φ` only up to unfolding.
    simpa -dsimp [Φ, s, map_comp_assoc, TotalH.map_map, Ext.mapExactFunctor_mk₀] using! h_restrict
  -- Acyclicity over the points of `ℙ¹` is that of `h_c × ℙ¹`, after swapping two tensor factors.
  have h_acyclic_Φ (n : ℕ) : Subsingleton (H (Φ (cokernel i)) Θ.onElements.functor n) := by
    let swap : abTensor (abTensor S L) (cokernel i) ≅
        abTensor (abTensor S (cokernel i)) L :=
      NatIso.ofComponents (fun _ ↦ (rightComm ℤ _ _ _).toAddCommGrpIso) fun _ ↦ by
        refine addCommGrp_tensor_hom_ext fun t ↦ ?_
        induction t using TensorProduct.inductionOn with
        | tmul x l => exact fun r ↦ rfl
        | add x x' h₁ h₂ => exact fun r ↦ by simp only [add_tmul, map_add, h₁ r, h₂ r]
    have h_line (k : ℕ) : Subsingleton (H (abTensor (abTensor S L) (cokernel i)) Θ.functor k) :=
      h_acyclic (abTensor S L) k
    have h_swapped : Subsingleton (TotalH (abTensor (abTensor S (cokernel i)) L) Θ.functor) :=
      (IsCohomEquiv.of_isIso swap.hom).bijective_pullbackAlong.injective.subsingleton
    have h_total : Subsingleton (TotalH (Φ (cokernel i)) Θ.onElements.functor) :=
      (sliceEquiv (N := abTensor S (cokernel i))).symm.injective.subsingleton
    exact (DirectSum.of_injective (β := H (Φ (cokernel i)) Θ.onElements.functor) n).subsingleton
  calc sliceEquiv (Θ.mulClass (S := S) (etaClass g).toTotalH (pullbackAlong (tensorPoint y S) w))
    _ = pullbackAlong (tensorPoint (𝟙 _) (π ⋙ S) ≫ Φ.map y) s := by
      -- `erw`: restriction of `tensorPoint y S` is this composite only up to unfolding.
      erw [Θ.sliceEquiv_mulClass, map_pullbackAlong, comp_assoc]
      rfl
    _ = pullbackAlong (tensorPoint (𝟙 _) (π ⋙ S) ≫ Φ.map (tateGen g)) m :=
      (h_toda.pullbackAlong_comp_map_eq Φ h_acyclic_Φ _ m s h_eq).symm
    _ = sliceEquiv x := Θ.onElements.pullbackAlong_tensorPoint_comp_tateAction (S := π ⋙ S) _

end Existence.Variety
end TiltedLineFormula
