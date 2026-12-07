module

public import Representations.UnitaryGroups.Adelic.Unitary.Defs
public import GaloisRepresentations.Existence.Cohomology.Hodge.DiagonalClass
public import GaloisRepresentations.Existence.Cohomology.Hodge.Kunneth
public import Foundations.PowerSeries.General.Algebra.MultivariatePolynomials
public import GaloisRepresentations.Existence.Cohomology.Hodge.GrothendieckSymbol
public import GaloisRepresentations.Existence.Cohomology.Hodge.GrothendieckSymbolProduct
public import GaloisRepresentations.Existence.Cohomology.Hodge.PointClasses
public import GaloisRepresentations.Existence.Cohomology.Hodge.FixedPointFormula
public import GaloisRepresentations.Existence.Cohomology.Etale.AdditiveYoneda
public import GaloisRepresentations.Existence.Cohomology.Etale.CohomologyAsExt
public import GaloisRepresentations.Existence.Cohomology.Etale.CohomologyFunctoriality

/-!
# Products of point classes in Hodge cohomology

Use the product formula for the symbol and excision to multiply a point class by a point class of a curve.

## Relation to the literature

Source: variant of known. V. Srinivas, *Gysin maps and cycle classes for Hodge cohomology* (1993). The characteristic-zero cohomology here is Ext of functors on test rings.
-/

open Analysis ClassField Existence FormalSeries MatrixAlgebra NumberFields PadicHodge UnitaryGroups

@[expose] public section

/-!
## The product of a point class with a point class of a curve

`Existence.Variety.IsPointSum.cup_pointClass`: in Hodge cohomology (`Existence.Variety.HodgeH`) the external
product (`Existence.Variety.cup`) of the classes `Existence.Variety.pointClass` of a point of `X` and a point of
a curve `Y` is the class of the product point. On a product chart this is
`Existence.Variety.symbolClass_succ`, the product rule for the symbols `[dT / T]`; excision carries it to
`X × Y`.
-/

section PointClassProduct

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Functor Existence.Variety.relFreeAb

set_option backward.isDefEq.respectTransparency false

open FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety in
/-- Let `x` be a class of degree `d` on `X` relative to `U`, `y` a class of degree `1` on `Y`
relative to `W`, and `s`, `t` points of `X` and `Y` with values in `R` that map `T` into `U` and
`S` into `W`. The pull-back of the external product of `x` and `y` along the point `(s, t)` of
`X × Y` is the external product of the pull-backs of `x` along `s` and `y` along `t`, pulled back
along the diagonal of `Spec R` (`lift (𝟙 _) (𝟙 _)`). -/
lemma Existence.Variety.pull_cup_along_pair {k : Type} [Field k] [CharZero k] {d : ℕ} {R : CommAlg k}
    {X Y : CommAlg k ⥤ Type 1} {U : Subfunctor X} {W : Subfunctor Y} {T S : Subfunctor (reprBy R)}
    (s : X.obj R) (t : Y.obj R) (hT : T ≤ U.preimage (pointMap s))
    (hS : S ≤ W.preimage (pointMap t)) (x : HodgeH (relFreeAb U) d) (y : HodgeH (relFreeAb W) 1) :
    HodgeH.map (relFreeAb.map (pointMap (Y := X ⊗ Y) (A := R) (s, t)) (sup_le_sup hT hS))
        (HodgeH.map (relFreeAb.prod U W) (cup exteriorAlg.mulPairing x y (add_comm 1 d) :)) =
      HodgeH.map (relFreeAb.map (lift (𝟙 (reprBy R)) (𝟙 (reprBy R))) le_rfl ≫ relFreeAb.prod T S)
        (cup exteriorAlg.mulPairing (x.map (relFreeAb.map (pointMap s) hT))
          (y.map (relFreeAb.map (pointMap t) hS)) (add_comm 1 d) :) := by
  rw [← HodgeH.map_comp]
  exact cup_map _ x y _ (whiskerLeft _ (relFreeAb.map _ hT)) (whiskerLeft _ (relFreeAb.map _ hS))
    (hom_ext (U := (T ⊔ S).whisker _))

open FormalSeries.Variety MatrixAlgebra.Variety NumberFields.Variety PadicHodge.Variety in
/-- Over a field `k` of characteristic `0`, let `X` and `Y` have atlases of dimensions `d` and `1`.
Let `z` be a `k`-point of `X × Y`. Take the classes of `z.1` and `z.2` and multiply them with the
wedge product of coefficients. Pull the product back along `ℤ[X × Y] → ℤ[X] ⊗ ℤ[Y]`. The result is
the class of `z`, in degree `d + 1` of the Hodge cohomology of `X × Y`. -/
lemma Existence.Variety.IsPointSum.cup_pointClass {k : Type} [Field k] [CharZero k] {d : ℕ}
    {X Y : CommAlg k ⥤ Type 1} [HasAtlas d X] [HasAtlas 1 Y] (z : (X ⊗ Y).obj (CommAlgCat.of k k)) :
    HodgeH.map (freeAb.prod X Y)
        (cup (exteriorAlg (k := k)).mulPairing (pointClass d z.1) (pointClass 1 z.2)
          (add_comm 1 d)) =
      pointClass (d + 1) z := by
  -- The product of the local classes `x`, `y` of `z.1`, `z.2` is a class relative to
  -- `U = (X ∖ z.1) × Y ∪ X × (Y ∖ z.2)`. By excision we compare it with a local class `ξ` of `z` on
  -- the product chart, where both come from the universal symbol `symbolClass`, by
  -- `symbolClass_succ`. By `exists_isPointSum_singleton` local classes exist, and `pointClass` is
  -- the image of any of them.
  obtain ⟨x, x_pt⟩ : ∃ x : HodgeH (relFreeAb (offPoints {z.1})) d, IsPointSum {z.1} 1 x :=
    exists_isPointSum_singleton z.1
  obtain ⟨y, y_pt⟩ : ∃ y : HodgeH (relFreeAb (offPoints {z.2})) 1, IsPointSum {z.2} 1 y :=
    exists_isPointSum_singleton z.2
  have cl_fst : pointClass d z.1 = .map (π _) x := x_pt.map_eq_pointClass.symm
  have cl_snd : pointClass 1 z.2 = .map (π _) y := y_pt.map_eq_pointClass.symm
  -- Charts `a ∋ z.1`, `b ∋ z.2` and functions `g`, `g'` on them that cut out these points, with
  -- `x = [dg / g]` on `a` and `y = [dg' / g']` on `b`.
  obtain ⟨a, g, ha, hx⟩ := x_pt z.1 rfl
  obtain ⟨b, g', hb, hy⟩ := y_pt z.2 rfl
  let G : Fin (d + 1) → (a.prod b).coordRing := Fin.snoc (g · ⊗ₜ 1) (1 ⊗ₜ g' 0)
  -- The equations `g` and `g'` together cut out `z` in the product chart.
  have cut : CutsOutLocus (X ⊗ Y) (ComesFromPoints {z}) (a.prod b).point G := fun _ α ↦ by
    refine .symm (exists_eq_left.trans (Prod.ext_iff.trans ?_))
    simpa -dsimp [G, ComesFromPoints, Ideal.span_le, Set.subset_def, and_comm] using!
      ((hx.1 _ (_ ≫ α)).and (hy.1 _ (_ ≫ α))).symm
  obtain ⟨ξ, ξ_local, ξ_pt⟩ :=
    (a.prod b).exists_isLocalSymbol cut ((range_pointMap_prod ..).ge _ ⟨ha, hb⟩)
  let U : Subfunctor (X ⊗ Y) :=
    (offPoints {z.1}).preimage (fst X Y) ⊔ (offPoints {z.2}).preimage (snd X Y)
  -- A point that avoids `z.1` or `z.2` in its coordinate avoids `z`.
  have hU : U ≤ (offPoints (X := X ⊗ Y) {z}).preimage (𝟙 _) := by
    rintro _ _ (h | h) _ _ hK ⟨_, ⟨⟩, e⟩ <;> exact h _ _ hK ⟨_, rfl, by injections⟩
  let η : HodgeH (relFreeAb U) (d + 1) :=
    HodgeH.map (relFreeAb.prod ..) (cup exteriorAlg.mulPairing x y (add_comm 1 d) :)
  have η_eq : η = ξ.map (relFreeAb.map (𝟙 _) hU) := by
    -- A point off the product chart is off `a` or off `b`, so it has a neighbourhood in `U`.
    have near (K) (hK : IsField K.1) (q) (hq : q ∉ (a.prod b).locus.obj K) :
        ∃ O, IsOpenSubfunctor O ∧ q ∈ O.obj K ∧ O ≤ U := by
      obtain hq | hq := not_and_or.1 fun h ↦ hq ((range_pointMap_prod a b).ge K h)
      · obtain ⟨O, hO_open, hqO, hO_le⟩ := exists_isOpenSubfunctor_le_offPoints ha hK hq
        exact ⟨_, hO_open.preimage _, hqO, fun _ _ h ↦ .inl (hO_le _ h)⟩
      · obtain ⟨O, hO_open, hqO, hO_le⟩ := exists_isOpenSubfunctor_le_offPoints hb hK hq
        exact ⟨_, hO_open.preimage _, hqO, fun _ _ h ↦ .inr (hO_le _ h)⟩
    -- By excision it suffices to compare pull-backs to the product chart. That of `η` is the
    -- product of the symbols of `g ⊗ 1` and `1 ⊗ g'` (`pull_cup_along_pair`, `hx`, `hy`).
    refine (hodge_excision (a.prod b).isOpenSubfunctor near (by rfl) _).1
      ((pull_cup_along_pair ..).trans
        ((congrArg _ (congrArg₂ (fun u v ↦ cup _ u v _) (hx.map _).2.2 (hy.map _).2.2)).trans ?_))
    change _ =
      (ξ.map (relFreeAb.map (𝟙 _) hU)).map (relFreeAb.map (pointMap (a.prod b).point) le_rfl)
    -- Read `pull_cup_along_pair` backwards: this is the pull-back, along `(g ⊗ 1, 1 ⊗ g')`, of the
    -- product of the universal symbols on `𝔸^d × 𝔸^1`.
    erw [one_smul, one_smul, ← pull_cup_along_pair]
    -- `symbolClass_succ` turns the product into `[dG / G]`, the pull-back of `ξ` by `ξ_local`.
    simpa -dsimp [G, (symbolClass_succ ..).2, ← HodgeH.map_comp, pointMap_comp] using!
      congr($(ξ_local.2.2).map (relFreeAb.map (𝟙 (reprBy _)) fun K _ h ↦ hU K h)).symm
  rw [cl_fst, cl_snd]
  -- The left side is the image of `η`, hence of `ξ`, in the cohomology of `X ⊗ Y`.
  refine (cup_map _ _ _ _ (whiskerLeft _ (π _)) (whiskerLeft _ (π _)) rfl).symm.trans
    ((HodgeH.map_comp (π U) (relFreeAb.prod ..) _).trans ((congrArg _ η_eq).trans ?_))
  simp [← HodgeH.map_comp, π_map, ξ_pt.map_eq_smul_pointClass]

end PointClassProduct
