module

public import Representations.UnitaryGroups.Adelic.Unitary.Defs
public import GaloisRepresentations.Existence.Cohomology.Hodge.DiagonalClass
public import GaloisRepresentations.Existence.Cohomology.Hodge.Kunneth
public import Foundations.PowerSeries.General.Algebra.MultivariatePolynomials
public import GaloisRepresentations.Existence.Cohomology.Hodge.GrothendieckSymbol
public import GaloisRepresentations.Existence.Cohomology.Hodge.GrothendieckSymbolProduct
public import GaloisRepresentations.Existence.Cohomology.Hodge.PointClasses
public import GaloisRepresentations.Existence.Cohomology.Etale.TangentPolynomials

/-!
# Jacobians of isolated coincidences

Describe reduced coincidences of two maps and the Jacobian determinant attached to an isolated coincidence.

## Relation to the literature

Source: variant of known. V. Srinivas, *Gysin maps and cycle classes for Hodge cohomology* (1993). The characteristic-zero cohomology here is Ext of functors on test rings.
-/

open Analysis ClassField Existence FormalSeries MatrixAlgebra NumberFields PadicHodge UnitaryGroups

@[expose] public section

namespace Existence.Variety
open FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety

/-!
## Reduced coincidences and their Jacobian determinants

A chart `Existence.Variety.EtaleChart d X` is an affine open of `X` with `d` étale coordinates, given by a
ring `R` and a point of `X` in `R`; its locus `Existence.Variety.EtaleChart.locus` is the open subfunctor
of the points that come from `R`. Tangent vectors are `k[ε]`-points; `Existence.Variety.SqZeroExt.fst` is
the map `k ⊕ M → k` (so `k[ε] → k`) and `Existence.Variety.structureMap` the structure map of a
`k`-algebra.
-/

section IsolatedCoincidences

open CategoryTheory Ideal CommAlgCat Algebra TrivSqZeroExt Matrix Set SqZeroExt NatTrans DualNumber
  Module

variable {k E : Type} {d : ℕ} [Field k] {W X : CommAlg k ⥤ Type 1} [Field E] [Algebra E k]

/-- For two maps `u c : W ⟶ X`: if the `k[ε]`-valued point `x` of `W` is a coincidence of `u` and
`c`, then it is constant, that is, the image of its base point under `k → k[ε]`. -/
abbrev ConstIfCoincident (u c : W ⟶ X) (x : W.obj (CommAlgCat.of k k[ε])) : Prop :=
  c.app (CommAlgCat.of k k[ε]) x = u.app (CommAlgCat.of k k[ε]) x →
    x = W.map (SqZeroExt.fst ≫ structureMap) x

/-- The finite set `s` of `k`-points of `W` is the set of coincidences of the maps `u c : W ⟶ X`,
and these are reduced: every `k[ε]`-valued coincidence is constant, every point of `s` is a
coincidence, and every field-valued coincidence comes from a point of `s`. -/
def IsCoincidenceSet (u c : W ⟶ X) (s : Finset (W.obj (CommAlgCat.of k k))) : Prop :=
  (∀ x : W.obj (CommAlgCat.of k k[ε]), ConstIfCoincident u c x) ∧
  (∀ w ∈ s, c.app (CommAlgCat.of k k) w = u.app (CommAlgCat.of k k) w) ∧
  ∀ K : CommAlg k, IsField K → ∀ x : W.obj K, c.app K x = u.app K x →
    ∃ w ∈ s, x = W.map structureMap w

/-- Let `k` be algebraically closed, `X` separated (`IsSeparatedFunctor X`) and `u c : W ⟶ X` two
maps. Suppose that every `k[ε]`-valued coincidence of `u` and `c` is constant (`h_red`) and that
finitely many charts `a i` of `W`, affine opens with `d` étale coordinates, contain all
field-valued coincidences (`h_cover`). Then there is a finite set `s` of `k`-points of `W` with
`IsCoincidenceSet u c s`: the coincidences are the points of `s`, and they are reduced. -/
lemma exists_isCoincidenceSet (u c : W ⟶ X) [IsAlgClosed k] [hX : IsSeparatedFunctor X]
    (h_red : ∀ x : W.obj (CommAlgCat.of k k[ε]), ConstIfCoincident u c x)
    {ι : Sort*} [Finite ι] (a : ι → EtaleChart d W)
    (h_cover : ∀ K : CommAlg k, IsField K → ∀ x : W.obj K, c.app K x = u.app K x →
      ∃ i : ι, x ∈ (a i).locus.obj K) :
    ∃ s : Finset (W.obj (CommAlgCat.of k k)), IsCoincidenceSet u c s := by
  -- In each chart the coincidences are cut out by an ideal `J i`. Choose a rational point on each
  -- of its finitely many components; as the coincidences have no nonzero tangent vectors
  -- (`h_red`), a component is that point.
  have h_ideal (i : ι) : ∃ J : Ideal (a i).coordRing, ∀ (B : CommAlg k) (φ : (a i).coordRing ⟶ B),
      c.app B (W.map φ (a i).point) = u.app B (W.map φ (a i).point) ↔ J ≤ RingHom.ker φ.hom := by
    simpa [← naturality_apply] using
      hX.exists_ideal (a i).coordRing (c.app (a i).coordRing (a i).point)
        (u.app (a i).coordRing (a i).point)
  choose J hJ using h_ideal
  have h_point ⦃i : ι⦄ ⦃p : Ideal (a i).coordRing⦄ (hp : p ∈ (J i).minimalPrimes) :
      ∃ o : (a i).coordRing →ₐ[k] k, p ≤ RingHom.ker o :=
        nullstellensatz_exists_le_ker hp.isPrime.ne_top
  choose o ho using h_point
  have h_fin (i : ι) : (J i).minimalPrimes.Finite :=
    have : IsNoetherianRing (a i).coordRing := FiniteType.isNoetherianRing k (a i).coordRing
    finite_minimalPrimes_of_isNoetherianRing (a i).coordRing (J i)
  -- `s` is the finite set of these points, over all charts and all minimal primes.
  let s : Finset (W.obj (CommAlgCat.of k k)) := (finite_iUnion fun i ↦
    (h_fin i).dependent_image fun p hp ↦ W.map (ofHom (o hp)) (a i).point).toFinset
  have h_mem (w : W.obj (CommAlgCat.of k k)) : w ∈ s ↔ ∃ (i : ι) (p : Ideal (a i).coordRing)
      (hp : p ∈ (J i).minimalPrimes), W.map (ofHom (o hp)) (a i).point = w := by
    simp [s]
  refine ⟨s, h_red, ?_, ?_⟩
  · -- The point `o hp` kills `J i`, so it is a coincidence.
    intro w hw
    obtain ⟨i, p, hp, rfl⟩ := (h_mem w).mp hw
    exact (hJ i (CommAlgCat.of k k) (ofHom (o hp))).mpr (hp.le.trans (ho hp))
  · -- A coincidence `x` with values in a field comes from a map `φ` out of the ring of a chart.
    intro K hK x hx
    obtain ⟨i, ⟨φ : (a i).coordRing ⟶ K⟩, (rfl : W.map φ (a i).point = x)⟩ := h_cover K hK x hx
    -- The kernel of `φ` is a prime containing `J i`, so it contains a minimal prime `p` of `J i`.
    have : IsDomain K := hK.isDomain
    have : (RingHom.ker φ.hom).IsPrime := RingHom.ker_isPrime φ.hom
    obtain ⟨p, hp, hp_ker⟩ := exists_minimalPrimes_le ((hJ i K φ).mp hx)
    -- A tangent vector at the point `o hp` that kills `J i` is a coincidence, hence constant: its
    -- `ε`-coordinates vanish.
    have h_tangent : ∀ v : (a i).coordRing →ₐ[k] k[ε], (∀ r : (a i).coordRing, (v r).fst = o hp r) →
        J i ≤ RingHom.ker v → ∀ r : (a i).coordRing, (v r).snd = 0 := by
      rintro v - hv_ker r
      have h_const : ofHom v = ofHom v ≫ SqZeroExt.fst ≫ structureMap :=
        (a i).eq_comp_of_map_point_eq _ (h_red _ ((hJ i _ (ofHom v)).mpr hv_ker))
      have h_const_r : v r = algebraMap k k[ε] (v r).fst := ConcreteCategory.congr_hom h_const r
      rw [h_const_r, algebraMap_eq_inl', snd_inl]
    -- So by Nakayama some `b` with `o hp b ≠ 0` multiplies the ideal of that point into `J i`.
    obtain ⟨b, hb, hb_ne⟩ : ∃ b ∈ (J i).colon (RingHom.ker (o hp)), o hp b ≠ 0 :=
      exists_mem_colon_of_tangent (k := k) rfl (hp.le.trans (ho hp)) h_tangent
    -- Since `b ∉ p`, that ideal lies in `p`, so `φ` factors through the point.
    have h_ker : RingHom.ker (o hp) ≤ p := fun r hr ↦
      (hp.isPrime.mem_or_mem (hp.le (Submodule.mem_colon.mp hb r hr))).resolve_left
        fun hb_mem ↦ hb_ne (RingHom.mem_ker.mp (ho hp hb_mem))
    obtain rfl : φ = ofHom (o hp) ≫ structureMap :=
      eq_comp_structureMap_of_ker_le (h_ker.trans hp_ker)
    exact ⟨_, (h_mem _).mpr ⟨i, p, hp, rfl⟩, W.map_comp_apply (ofHom (o hp)) structureMap _⟩

/-- For a scalar `t` of `k`, the number `n` is `det ((t du - dc) (du - dc)⁻¹)` at `w`: in every
chart `A` of `X` that contains `c w` there is a matrix `N` of determinant `n` with
`t du v - dc v = N (du v - dc v)` for all tangent vectors `v` at `w`, where `ξ` gives the
coordinates of a tangent vector in `A`. Here `X` is a functor on `E`-algebras, and `u`, `c` map
`W` to `X` read on `k`-algebras (`restrictAlg E k ⋙ X`). -/
def HasJacobianRatio {X : CommAlg E ⥤ Type 1} (u c : W ⟶ restrictAlg E k ⋙ X) (d : ℕ) (t n : k)
    (w : W.obj (CommAlgCat.of k k)) : Prop :=
  ∀ A : EtaleChart d X,
    c.app (CommAlgCat.of k k) w ∈ A.locus.obj ((restrictAlg E k).obj (CommAlgCat.of k k)) →
    let ξ (γ : A.coordRing ⟶ (restrictAlg E k).obj (CommAlgCat.of k k[ε])) (i : Fin d) : k :=
      (γ (A.coordinate i)).snd
    ∃ N : Matrix (Fin d) (Fin d) k, N.det = n ∧
      ∀ (v : W.obj (CommAlgCat.of k k[ε]))
        (α γ : A.coordRing ⟶ (restrictAlg E k).obj (CommAlgCat.of k k[ε])),
        W.map SqZeroExt.fst v = w →
        X.map α A.point = u.app (CommAlgCat.of k k[ε]) v →
        X.map γ A.point = c.app (CommAlgCat.of k k[ε]) v →
        t • ξ α - ξ γ = N *ᵥ (ξ α - ξ γ)

/-- The tangent vector of a jet `v`, a point of `W` with values in `k ⊕ T*`, in the direction
`φ ∈ T`: the image of `v` under the map `k ⊕ T* → k[ε]` given by evaluation at `φ`. -/
abbrev jetTangent {T : FGModuleCat k} (v : W.obj (CommAlgCat.of k (TrivSqZeroExt k (Dual k T))))
    (φ : T) : W.obj (CommAlgCat.of k k[ε]) :=
  W.map (ofHom (TrivSqZeroExt.map (Dual.eval k T φ))) v

/-- Let `v` be a jet of `X` with values in `k ⊕ T*`, where `T` has dimension `d`, whose base point
lies in a chart `A` with `d` coordinates, and whose tangent vectors in distinct directions are
distinct. Then every tangent vector at the base point is one of these, and the coordinates of the
tangent vector in the direction `φ` are `D φ` for a linear isomorphism `D : T ≃ kᵈ`. Here `X` is
a functor on `E`-algebras, read on `k`-algebras through `restrictAlg E k`. -/
lemma EtaleChart.tangent_mem_range_of_jet {X : CommAlg E ⥤ Type 1} (A : EtaleChart d X)
    {T : FGModuleCat k} (hT : finrank k T = d)
    (v : (restrictAlg E k ⋙ X).obj (CommAlgCat.of k (TrivSqZeroExt k (Dual k T))))
    (hv : (restrictAlg E k ⋙ X).map SqZeroExt.fst v ∈
      A.locus.obj ((restrictAlg E k).obj (CommAlgCat.of k k)))
    (h_inj : Function.Injective (jetTangent v)) :
    (∀ w : (restrictAlg E k ⋙ X).obj (CommAlgCat.of k k[ε]),
      (restrictAlg E k ⋙ X).map SqZeroExt.fst w = (restrictAlg E k ⋙ X).map SqZeroExt.fst v →
        w ∈ range (jetTangent v)) ∧
    ∃ D : T ≃ₗ[k] (Fin d → k), ∀ (φ : T) (α :
      A.coordRing ⟶ (restrictAlg E k).obj (CommAlgCat.of k k[ε])),
      X.map α A.point = jetTangent v φ → (fun i : Fin d ↦ (α (A.coordinate i)).snd) = D φ := by
  -- By definition, `IsSquareZero` of the projection `k ⊕ M → k` is the statement of
  -- `fst_surjective_and_kerIdeal_sq_eq_bot`.
  have h_sq {M : Type} [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M] [IsCentralScalar k M] :
      IsSquareZero ((restrictAlg E k).map (fst (M := M))) :=
    fst_surjective_and_kerIdeal_sq_eq_bot (k := k) (M := M)
  -- The chart is open and contains the base point of `v`, so it contains `v`: `v` is given by a
  -- map `γ` from the ring of the chart.
  obtain ⟨⟨γ : A.coordRing ⟶ (restrictAlg E k).obj (.of k (TrivSqZeroExt k (Dual k T)))⟩,
    (rfl : X.map γ A.point = v)⟩ := A.isOpenSubfunctor.mem_of_isSquareZero _ h_sq v hv
  -- The coordinates being étale, a tangent vector is determined by its base point and its
  -- coordinates.
  have h_uniq {α β : A.coordRing ⟶ (restrictAlg E k).obj (.of k k[ε])}
      (h_base : α ≫ (restrictAlg E k).map fst = β ≫ (restrictAlg E k).map fst)
      (h_coord : (fun i : Fin d ↦ (α (A.coordinate i)).snd) =
        fun i : Fin d ↦ (β (A.coordinate i)).snd) :
      α = β := by
    exact A.lift_unique h_sq h_base fun i ↦
      TrivSqZeroExt.ext (ConcreteCategory.congr_hom h_base (A.coordinate i)) (congrFun h_coord i)
  -- The tangent vector of `v` in the direction `φ` is given by the map `g φ`; all of them have the
  -- base point of `v`.
  let g (φ : T) : A.coordRing ⟶ (restrictAlg E k).obj (.of k k[ε]) :=
    γ ≫ (restrictAlg E k).map (ofHom (map (Dual.eval k T φ)))
  have h_jet_eq (φ : T) :
      jetTangent (W := restrictAlg E k ⋙ X) (X.map γ A.point) φ = X.map (g φ) A.point :=
    (X.map_comp_apply γ _ _).symm
  have hg_base (φ : T) : g φ ≫ (restrictAlg E k).map fst = γ ≫ (restrictAlg E k).map fst := by
    have h_fst_map : ofHom (map (Dual.eval k T φ)) ≫ SqZeroExt.fst = SqZeroExt.fst := by
      ext r
      simp [SqZeroExt.fst]
    simp only [g, Category.assoc, ← Functor.map_comp, h_fst_map]
  -- The coordinates of the tangent vector in the direction `φ` are linear in `φ` and
  -- injective, hence bijective by dimension.
  let L : T →ₗ[k] Fin d → k := .pi fun i ↦ (γ (A.coordinate i)).snd
  have hL_coord (φ : T) : (fun i : Fin d ↦ (g φ (A.coordinate i)).snd) = L φ := by
    ext i
    show (TrivSqZeroExt.map (Dual.eval k T φ) (γ (A.coordinate i))).snd = (γ (A.coordinate i)).snd φ
    exact snd_map (Dual.eval k T φ) _
  have hL : Function.Injective L := by
    intro φ ψ h_eq
    have hg : g φ = g ψ := h_uniq ((hg_base φ).trans (hg_base ψ).symm)
      (by rw [hL_coord, hL_coord, h_eq])
    apply h_inj
    rw [h_jet_eq φ, h_jet_eq ψ, hg]
  let D : T ≃ₗ[k] (Fin d → k) :=
    L.linearEquivOfInjective hL (hT.trans (Module.finrank_fin_fun k).symm)
  refine ⟨fun w hw ↦ ?_, D, fun φ α hα ↦ ?_⟩
  · -- A tangent vector `w` at the base point is given by a map `α`; it is `g φ` for the `φ` with
    -- the coordinates of `α`.
    obtain ⟨⟨α : A.coordRing ⟶ (restrictAlg E k).obj (.of k k[ε])⟩, (rfl : X.map α A.point = w)⟩ :=
      A.isOpenSubfunctor.mem_of_isSquareZero _ h_sq w (mem_of_eq_of_mem hw hv)
    obtain ⟨φ, hφ⟩ := D.surjective fun i : Fin d ↦ (α (A.coordinate i)).snd
    have h_base_eq : α ≫ (restrictAlg E k).map fst = γ ≫ (restrictAlg E k).map fst := by
      apply A.injective
      show X.map (α ≫ (restrictAlg E k).map fst) A.point =
        X.map (γ ≫ (restrictAlg E k).map fst) A.point
      rw [X.map_comp_apply, X.map_comp_apply]
      exact hw
    obtain rfl : g φ = α := h_uniq ((hg_base φ).trans h_base_eq.symm) ((hL_coord φ).trans hφ)
    exact ⟨φ, h_jet_eq φ⟩
  · obtain rfl : α = g φ := A.injective _ (hα.trans (h_jet_eq φ))
    exact hL_coord φ

/-- Let `v` be a jet of `X` with values in `k ⊕ T*`, where `T` has dimension `d`, whose base point
lies in a chart `A` and whose tangent vectors in distinct directions are distinct. Then every
`k[ε]`-point `w` of `X` with the base point of `v` is a tangent vector `jetTangent v φ` of `v`. -/
lemma EtaleChart.mem_range_jetTangent_of_injective {X : CommAlg E ⥤ Type 1} (A : EtaleChart d X)
    {T : FGModuleCat k} (hT : finrank k T = d)
    (v : (restrictAlg E k ⋙ X).obj (CommAlgCat.of k (TrivSqZeroExt k (Dual k T))))
    (hv : (restrictAlg E k ⋙ X).map SqZeroExt.fst v ∈
      A.locus.obj ((restrictAlg E k).obj (CommAlgCat.of k k)))
    (h_inj : Function.Injective (jetTangent v))
    (w : (restrictAlg E k ⋙ X).obj (CommAlgCat.of k k[ε]))
    (hw : (restrictAlg E k ⋙ X).map SqZeroExt.fst w = (restrictAlg E k ⋙ X).map SqZeroExt.fst v) :
    w ∈ range (jetTangent v) := by
  exact (A.tangent_mem_range_of_jet hT v hv h_inj).left w hw

/-- Let `v` be a jet of `X` with values in `k ⊕ T*`, where `T` has dimension `d`, whose base point
lies in a chart `A` and whose tangent vectors in distinct directions are distinct. Then there is a
linear isomorphism `D : T ≃ kᵈ` such that every `α` representing `jetTangent v φ` in the chart has
`ε`-parts of its coordinates equal to `D φ`. -/
lemma EtaleChart.exists_linearEquiv_coordinate_jetTangent {X : CommAlg E ⥤ Type 1}
    (A : EtaleChart d X) {T : FGModuleCat k} (hT : finrank k T = d)
    (v : (restrictAlg E k ⋙ X).obj (CommAlgCat.of k (TrivSqZeroExt k (Dual k T))))
    (hv : (restrictAlg E k ⋙ X).map SqZeroExt.fst v ∈
      A.locus.obj ((restrictAlg E k).obj (CommAlgCat.of k k)))
    (h_inj : Function.Injective (jetTangent v)) :
    ∃ D : T ≃ₗ[k] (Fin d → k), ∀ (φ : T) (α :
      A.coordRing ⟶ (restrictAlg E k).obj (CommAlgCat.of k k[ε])),
      X.map α A.point = jetTangent v φ → (fun i : Fin d ↦ (α (A.coordinate i)).snd) = D φ := by
  exact (A.tangent_mem_range_of_jet hT v hv h_inj).right

/-- Let every field-valued point of `W` lie in a chart with `d` coordinates. Let `P` be a tangent
polynomial of `c`, `u` at `w`, that is `P t = P 0 * det (1 - t (dc)⁻¹ du)`, with `P 1 ≠ 0`. Then for
every `t : k`, `HasJacobianRatio u c d t (P t / P 1) w` holds: in every chart of `X` containing
`c w` there is a matrix `N` of determinant `P t / P 1` with `t du v - dc v = N (du v - dc v)` for
all tangent vectors `v` at `w`. -/
lemma IsTangentPoly.hasJacobianRatio_eval_div {X : CommAlg E ⥤ Type 1}
    {c u : W ⟶ restrictAlg E k ⋙ X} {w : W.obj (CommAlgCat.of k k)} {P : Polynomial k}
    (hP : IsTangentPoly d c u w P) (hW : IsChartCovered d W) (hP_one : P.eval 1 ≠ 0) (t : k) :
    HasJacobianRatio u c d t (P.eval t / P.eval 1) w := by
  -- The tangent vectors at `w` are the `jetTangent v φ`, `φ ∈ T`, with `dc` injective and
  -- `du = dc ∘ B`. As `P 1 ≠ 0`, `S = 1 - B` is invertible, and
  -- `t du - dc = (1 - t B) S⁻¹ (du - dc)` when `dc` identifies `T` with the coordinates of a chart.
  obtain ⟨T, v, B, hT, rfl, hc_inj, hu, hP_eval⟩ := hP
  have hB_det : (1 - B).det ≠ 0 := fun h_zero ↦
    hP_one (by rw [hP_eval 1, one_smul, h_zero, mul_zero])
  obtain ⟨S, rfl⟩ : ∃ S : T ≃ₗ[k] T, 1 - S.toLinearMap = B :=
    ⟨(1 - B).equivOfDetNeZero hB_det, by simp⟩
  have hu_sub (φ : T) : u.app _ (jetTangent v φ) = c.app _ (jetTangent v (φ - S φ)) := hu φ
  have h_tangent : ∀ x : W.obj (CommAlgCat.of k k[ε]), W.map fst x = W.map fst v →
      x ∈ range (jetTangent v) := by
    obtain ⟨A, hA⟩ := hW.exists_chart _ (Field.toIsField k) (W.map fst v)
    exact EtaleChart.mem_range_jetTangent_of_injective (E := k) A hT v hA hc_inj.of_comp
  -- In a chart `A` around `c w` the tangent vector `c (jetTangent v φ)` has coordinates `D φ`.
  intro A hw ξ
  have hc_nat (φ : T) : jetTangent (c.app _ v) φ = c.app _ (jetTangent v φ) :=
    (naturality_apply c _ v).symm
  have hv_chart : (restrictAlg E k ⋙ X).map fst (c.app _ v) ∈ A.locus.obj _ :=
    mem_of_eq_of_mem (naturality_apply c _ v).symm hw
  have hcv_inj : Function.Injective (jetTangent (c.app _ v)) := fun φ ψ h_eq ↦
    hc_inj (((hc_nat φ).symm.trans h_eq).trans (hc_nat ψ))
  obtain ⟨D, hD⟩ : ∃ D : T ≃ₗ[k] (Fin d → k), ∀ (φ : T)
      (α : A.coordRing ⟶ (restrictAlg E k).obj (CommAlgCat.of k k[ε])),
      X.map α A.point = jetTangent (c.app _ v) φ → ξ α = D φ :=
    A.exists_linearEquiv_coordinate_jetTangent hT (c.app _ v) hv_chart hcv_inj
  let N : Module.End k T := (1 - t • (1 - S.toLinearMap)) ∘ₗ S.symm.toLinearMap
  refine ⟨(D.toLinearMap ∘ₗ N ∘ₗ D.symm.toLinearMap).toMatrix', ?_, fun x α γ hx hα hγ ↦ ?_⟩
  · -- The determinant is `det (1 - t B) / det S = P t / P 1`.
    have hP_one_eq : P.eval 1 = P.eval 0 * S.toLinearMap.det := by
      rw [hP_eval 1, one_smul, sub_sub_cancel]
    have hP_zero : P.eval 0 ≠ 0 := left_ne_zero_of_mul (hP_one_eq.symm.trans_ne hP_one)
    have hN_det : N.det = (1 - t • (1 - S.toLinearMap)).det / S.toLinearMap.det := by
      rw [LinearMap.det_comp, S.det_coe_symm, div_eq_mul_inv]
    rw [LinearMap.det_toMatrix', LinearMap.det_conj, hN_det, hP_eval t, hP_one_eq,
      mul_div_mul_left _ _ hP_zero]
  · -- For `x = jetTangent v φ` the coordinates of `u x` and `c x` are `D (φ - S φ)` and `D φ`.
    obtain ⟨φ, rfl⟩ := h_tangent x hx
    have hγ_coord : ξ γ = D φ := hD φ γ (hγ.trans (hc_nat φ).symm)
    have hα_coord : ξ α = D (φ - S φ) := hD _ α (hα.trans ((hu_sub φ).trans (hc_nat _).symm))
    have h_N : N (-S φ) = t • (φ - S φ) - φ := by
      simp only [N, LinearMap.comp_apply, LinearEquiv.coe_coe, map_neg,
        LinearEquiv.symm_apply_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        Module.End.one_apply]
      module
    calc
      t • ξ α - ξ γ = D (t • (φ - S φ) - φ) := by
        rw [hα_coord, hγ_coord, map_sub D (t • (φ - S φ)) φ, map_smul]
      _ = D (N (-S φ)) := by rw [h_N]
      _ = (D.toLinearMap ∘ₗ N ∘ₗ D.symm.toLinearMap).toMatrix' *ᵥ (ξ α - ξ γ) := by
        rw [LinearMap.toMatrix'_mulVec, hα_coord, hγ_coord, ← map_sub, sub_sub_cancel_left]
        simp

/-- Let every field-valued point of `W` lie in a chart with `d` étale coordinates. Let `P` be a
tangent polynomial of `c`, `u` at the `k`-point `w`, that is, the algebraic form of
`P t = P 0 * det (1 - t (dc)⁻¹ du)` on the tangent space at `w`, and suppose `P 1 ≠ 0`. Then every
`k[ε]`-valued point `x` of `W` above `w` that is a coincidence of `u` and `c` is constant. -/
lemma IsTangentPoly.constIfCoincident {c u : W ⟶ X} {w : W.obj (CommAlgCat.of k k)}
    {P : Polynomial k} (hP : IsTangentPoly d c u w P) (hW : IsChartCovered d W)
    (hP_one : P.eval 1 ≠ 0) {x : W.obj (CommAlgCat.of k k[ε])} (hx : W.map SqZeroExt.fst x = w) :
    ConstIfCoincident u c x := by
  -- The tangent vectors at `w` are the `jetTangent v φ`, `φ ∈ T`, with `dc` injective and
  -- `du = dc ∘ B`. As `P 1 ≠ 0`, the map `1 - B` is injective.
  obtain ⟨T, v, B, hT, rfl, hc_inj, hu, hP_eval⟩ := hP
  have hB_det : (1 - B).det ≠ 0 := fun h_zero ↦
    hP_one (by rw [hP_eval 1, one_smul, h_zero, mul_zero])
  have hB_inj : Function.Injective (1 - B : Module.End k T) :=
    ((1 - B).equivOfDetNeZero hB_det).injective
  obtain ⟨A, hA⟩ := hW.exists_chart _ (Field.toIsField k) (W.map fst v)
  obtain ⟨φ, rfl⟩ := EtaleChart.mem_range_jetTangent_of_injective (E := k) A hT v hA hc_inj.of_comp
    x hx
  -- A coincidence `jetTangent v φ` has `φ = B φ` by injectivity of `dc`, so `φ = 0`.
  intro (h_coin : c.app _ (jetTangent v φ) = u.app _ (jetTangent v φ))
  have h_fixed : φ = B φ := hc_inj (h_coin.trans (hu φ))
  have h_ker : (1 - B) φ = (1 - B) 0 := by simpa [sub_eq_zero] using h_fixed
  obtain rfl : φ = 0 := hB_inj h_ker
  -- `jetTangent v 0` is constant: both sides are images of `v` under the same map
  -- `k ⊕ T* → k → k[ε]`.
  have h_map : ofHom (TrivSqZeroExt.map (Dual.eval k T 0)) =
      ofHom (TrivSqZeroExt.map (Dual.eval k T 0)) ≫ SqZeroExt.fst ≫ structureMap := by
    ext r <;> simp
  show W.map (ofHom (TrivSqZeroExt.map (Dual.eval k T 0))) v =
    W.map (SqZeroExt.fst ≫ structureMap) (W.map (ofHom (TrivSqZeroExt.map (Dual.eval k T 0))) v)
  rw [← W.map_comp_apply, ← h_map]

end IsolatedCoincidences

end Existence.Variety
