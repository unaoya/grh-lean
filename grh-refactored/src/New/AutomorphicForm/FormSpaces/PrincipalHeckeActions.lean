module

public import New.AutomorphicForm.FormSpaces.HeckeAlgebra

/-!
# The Hecke action on good forms

The group algebra of the chosen residue groups acts on principal forms through any section of
reduction. Hecke operators away from the level commute with this action, so they act on the image
of the good idempotent.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace New

open Submodule MonoidAlgebra Representation Gf Module ComplexOrder

section General

variable {E n : Type} [Field E] [NumberField E] [NumberField.IsCMField E] [Fintype n]
  [DecidableEq n] {S : Set (FinPlace E)}

/-- On a vector fixed by the kernel of reduction, a group-ring element acts in the same way through
any section of reduction as through the fixed lift `liftResidue`. The section is only a function. -/
lemma asAlgebraHom_mapDomain_liftResidue_eq {ι W : Type*} [Finite ι]
    {w : ι → FinPlace E} [IsConjApart w] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (Gf E n) W}
    (r : (∀ i : ι, GL n (ResField (w i))) → stdLevel E n)
    (hr : Function.RightInverse r (stdLevel.reduceFamily w))
    (x : ℂ[∀ i : ι, GL n (ResField (w i))])
    (y : levelSpace ρ (levelOf w (⊥ : Subgroup (∀ i : ι, GL n (ResField (w i)))))) :
    ρ.asAlgebraHom (mapDomain (fun g ↦ (liftResidue g).val) x) y =
      ρ.asAlgebraHom (mapDomain (fun g ↦ (r g).val) x) y := by
  induction x using induction_linear with
  | zero => simp
  | add x x' hx hx' => simp [mapDomain_add, hx, hx']
  | single g c =>
    have h := apply_liftResidue_eq
      (χ := (1 : (⊥ : Subgroup (∀ i : ι, GL n (ResField (w i)))) →* ℂ)) y (r g) (hr g)
    simpa using congrArg (c • ·) h

end General

namespace Data

variable {P : Parameters} (D : Data P) {s : D.RowIndex → ℤˣ} (V : Space D.E D.RowIndex s)

/-- An element `g` of `D.chosenGL` acts on forms of principal level through its integral lift
`liftResidue g` to `G_f`. -/
lemma coe_principalRep_apply (g : D.chosenGL) (y : D.PrincipalForm V) :
    (D.principalRep V g y).val = V.formRep (FormKernel.ofHC D.paramW s) (liftResidue g).val y := rfl

/-- The lift to the group algebra of `G_f` of an element of the group algebra of the finite group
`D.chosenGL`: each group element is replaced by an integral lift that is `1` off `M`. -/
def liftGroupAlgebra (x : ℂ[D.chosenGL]) : ℂ[Gf D.E D.RowIndex] :=
  mapDomain (fun g ↦ (liftResidue g).val) x

/-- Lifting the group algebra along the chosen section commutes with addition. -/
lemma liftGroupAlgebra_add (x x' : ℂ[D.chosenGL]) :
    D.liftGroupAlgebra (x + x') = D.liftGroupAlgebra x + D.liftGroupAlgebra x' := mapDomain_add ..

/-- An element `x` of the group algebra of `D.chosenGL` acts on forms of principal level through its
lift to the group algebra of `G_f`. -/
lemma coe_principalRep_asAlgebraHom_apply (x : ℂ[D.chosenGL]) (y : D.PrincipalForm V) :
    ((D.principalRep V).asAlgebraHom x y).val =
      (V.formRep (FormKernel.ofHC D.paramW s)).asAlgebraHom (D.liftGroupAlgebra x) y := by
  induction x using induction_linear with
  | zero => simp [liftGroupAlgebra]
  | add x x' hx hx' => simp [liftGroupAlgebra_add, hx, hx']
  | single g c => simp [liftGroupAlgebra, coe_principalRep_apply]

/-- Any section `r` of reduction induces the same group-ring action on principal forms. -/
lemma coe_principalRep_asAlgebraHom_apply_of_reduction_eq
    (r : D.chosenGL → stdLevel D.E D.RowIndex)
    (hr : Function.RightInverse r (stdLevel.reduceFamily D.chosenPlace))
    (x : ℂ[D.chosenGL]) (y : D.PrincipalForm V) :
    ((D.principalRep V).asAlgebraHom x y).val =
      (V.formRep (FormKernel.ofHC D.paramW s)).asAlgebraHom
        (mapDomain (fun g ↦ (r g).val) x) y := by
  rw [D.coe_principalRep_asAlgebraHom_apply V]
  exact asAlgebraHom_mapDomain_liftResidue_eq (w := D.chosenPlace) r hr x y

/-- The integral lift `liftResidue g` of `g : D.chosenGL` normalises the principal level
`D.chosenLevel`. So in every representation `ρ` of `G_f` it maps `levelSpace ρ D.chosenLevel`, the
vectors fixed by that level, into itself. -/
lemma liftResidue_apply_mem_levelSpace {M : Type} [AddCommGroup M] [Module ℂ M]
    {ρ : Representation ℂ (Gf D.E D.RowIndex) M} (g : D.chosenGL) {y : M}
    (hy : y ∈ levelSpace ρ D.chosenLevel) :
    ρ (liftResidue g).val y ∈ levelSpace ρ D.chosenLevel := by
  -- The representation `levelRep` of `D.chosenGL` on these vectors lets `g` act by
  -- `ρ (liftResidue g)`.
  let π : Representation ℂ D.chosenGL (levelSpace ρ D.chosenLevel) :=
    levelRep ρ (1 : (⊥ : Subgroup D.chosenGL) →* ℂ) (.id D.chosenGL) (by simp)
  exact (π g ⟨y, hy⟩).prop

/-- The lift to `G_f` of an element of the group algebra of `D.chosenGL` keeps the vectors fixed by
the principal level `D.chosenLevel` in every representation. -/
lemma liftGroupAlgebra_mem_universalLevelAlgebra (x : ℂ[D.chosenGL]) :
    D.liftGroupAlgebra x ∈ universalLevelAlgebra D.chosenLevel := by
  induction x using induction_linear with
  | zero => simp [liftGroupAlgebra]
  | add x x' hx hx' => simpa only [liftGroupAlgebra_add] using add_mem hx hx'
  | single g c =>
    refine mem_universalLevelAlgebra.2 fun M _ _ ρ ↦ mem_levelAlgebra.2 fun y hy ↦ ?_
    simpa [liftGroupAlgebra] using smul_mem _ c (D.liftResidue_apply_mem_levelSpace g hy)

/-- Let `D.chosenGL` be the finite group `∏ GL(𝔽_w)` over the chosen places `w` above the two primes
of the level `M`, with `𝔽_w` the residue field and rows indexed by `D.RowIndex`. The action of every
`x` of its group algebra commutes with every member `T` of `D.heckeAlgebra`, the spherical Hecke
operators away from `M`, which are given by elements of `G_f` that are `1` at the chosen places. -/
lemma commute_heckeAlgebra_principalRep (T : D.heckeAlgebra) (x : ℂ[D.chosenGL]) :
    Commute (T.val V) ((D.principalRep V).asAlgebraHom x) := by
  obtain ⟨a, -, ha⟩ := D.mem_heckeAlgebra.1 T.prop
  refine commute_asAlgebraHom (fun g : D.chosenGL ↦ ?_) x
  -- `T` acts as `A`, from `G^M`, and `g` as `ρ (liftResidue g).val`, whose lift `liftResidue g` is
  -- `1` off `M`; these commute.
  set ρ := V.formRep (typeKernel D.paramW s)
  let A : End ℂ (V.Form (typeKernel D.paramW s)) :=
    ρ.asAlgebraHom (mapDomain D.offLevelGroup.subtype a)
  have h_comm : Commute (ρ (liftResidue g).val) A :=
    commute_asAlgebraHom_mapDomain_trivialOn ρ (liftResidue_mem_supportedOn g) a
  ext y : 2
  calc ((T.val V * D.principalRep V g) y).val = A (ρ (liftResidue g).val y) := by
        rw [End.mul_apply, ha, D.coe_principalRep_apply]
    _ = ρ (liftResidue g).val (A y) := by rw [← End.mul_apply, ← h_comm.eq, End.mul_apply]
    _ = ((D.principalRep V g * T.val V) y).val := by
        rw [End.mul_apply, D.coe_principalRep_apply, ha]

/-- A spherical Hecke operator away from `M` preserves the good forms of `V`, the image of the
idempotent `D.e₀` in the forms of principal level. This is the resulting action of the Hecke
algebra on the good forms. -/
def heckeOnGood : D.heckeAlgebra →* End ℂ (D.GoodForm V) where
  toFun T := (T.val V).restrict <| by
    -- The good forms are the range of `e₀`, which commutes with `T`.
    rintro _ ⟨y, rfl⟩
    exact ⟨T.val V y, LinearMap.congr_fun (D.commute_heckeAlgebra_principalRep V T D.e₀).eq.symm y⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- On good forms a member of the Hecke algebra acts as it does on the forms of principal level. -/
lemma coe_heckeOnGood_apply (T : D.heckeAlgebra) (y : D.GoodForm V) :
    (D.heckeOnGood V T y).val = T.val V y := rfl


end Data

end New

end
