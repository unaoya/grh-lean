module

public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.DiagonalPoints
public import AutomorphicTheory.ThetaLift.Chains.Gluing
public import AutomorphicTheory.ThetaLift.Chains.GluingTranslations
public import AutomorphicTheory.ThetaLift.Chains.LiftLawsModuloN
public import AutomorphicTheory.ThetaLift.Chains.SchrodingerAtSplitLevel
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs

/-! # Direct lifts at a split level -/

open AutomorphicForm ClassField CyclotomicTower DiscreteSeries FormalSeries MatrixAlgebra
  NumberFields PadicHodge SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section


open Exchange

namespace ThetaLift.Kernel

open Exchange IsSplitLevel SemilocalField Space

variable {E n n' : Type} [Field E] [CMType E] [WeilData E]
  [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e e' : NumberField.InfinitePlace E → ℤ}
  {J : Subgroup (Gf E n)} [IsLevel J] {S : Finset (FinPlace E)} {N : ℕ} [Fact N.Prime]
  [IsSplitLevel S N]
  (k : Kernel n n' κ e e' J ((stdSpace E n).hom (stdSpace E n')).finitePart)

/-- Attach the matrix function at `S`, then apply the finite Weil action of `(g, g')`. -/
noncomputable abbrev translatedSchrodingerOpAt (g : Gf E n) (g' : Gf E n') :
    (Matrix n' n (LocProd S) → ℂ) →ₗ[ℂ]
      Module.End ℂ ((stdSpace E n).hom (stdSpace E n')).finitePart :=
  LinearMap.llcomp ℂ _ _ _ (k.ω (g, g')) ∘ₗ schrodingerOpAt (N := N)

/-- The lift formed by attaching the matrix function at the split places `S` to the datum `v`
and translating it by the finite points `g`, `g'`. The earlier name `AdmissibleData.liftAtN` refers
to its use at the level prime with the points that change the bases of the lattices. -/
noncomputable def liftAtSplitPlaces (g : Gf E n) (g' : Gf E n')
    (v : ((stdSpace E n).hom (stdSpace E n')).finitePart) :
    (Matrix n' n (LocProd S) → ℂ) →ₗ[ℂ] AlgForm n κ e →ₗ[ℂ] AlgForm n' κ e' :=
  k.lift ∘ₗ LinearMap.applyₗ v ∘ₗ k.translatedSchrodingerOpAt (N := N) g g'

omit [Fact N.Prime] in
/-- Translation of the datum by `(g, g')` translates the source form by `g⁻¹` before the lift
and the result by `g'` after the lift. -/
private lemma liftAtSplitPlaces_apply (g : Gf E n) (g' : Gf E n')
    (v : ((stdSpace E n).hom (stdSpace E n')).finitePart)
    (Ψ : Matrix n' n (LocProd S) → ℂ) (φ : AlgForm n κ e) :
    k.liftAtSplitPlaces (N := N) g g' v Ψ φ =
      algFormRep κ e' g' (k.lift (schrodingerOpAt (N := N) Ψ v) (algFormRep κ e g⁻¹ φ)) := by
  simp [← k.lift_equivariant g, liftAtSplitPlaces, translatedSchrodingerOpAt]

/-- A change of variables in the matrix argument of the datum at split places acts on the theta
lift by translation of its source and target and the corresponding quotient of determinant
characters. -/
private lemma lift_schrodingerOpAt_comp_of_weilAction {a b : AutChar E}
    (h_ω : k.ω = pairWeilFinite (stdSpace E n) (stdSpace E n') a b)
    (v : ((stdSpace E n).hom (stdSpace E n')).finitePart)
    (f : Matrix n' n (S → ZMod N) → ℂ)
    (g : GL n (LocProd S)) (g' : GL n' (LocProd S)) (φ : AlgForm n κ e) :
    k.lift (schrodingerOpAt (P := S) (fun T ↦ liftFn f (g'⁻¹.val * T * g.val)) v) φ =
      (detCharAt (P := S) (b.spaceChar (Fintype.card n')) (Fintype.card n') g /
        detCharAt (P := S) (a.spaceChar (Fintype.card n)) (Fintype.card n) g') •
        algFormRep κ e' (embedGL g')
          (k.lift (schrodingerOpAt (liftFn f) v) (algFormRep κ e (embedGL g)⁻¹ φ)) := by
  have h_datum : schrodingerOpAt (P := S) (fun T ↦ liftFn f (g'⁻¹.val * T * g.val)) v =
      (detCharAt (P := S) (b.spaceChar (Fintype.card n')) (Fintype.card n') g /
        detCharAt (P := S) (a.spaceChar (Fintype.card n)) (Fintype.card n) g') •
        k.ω (embedGL g, embedGL g') (schrodingerOpAt (liftFn f) v) := by
    simp [h_ω, pairWeilFinite_schrodingerOpAt, smul_smul]
  rw [h_datum, ← k.lift_equivariant (embedGL g)]
  simp [Units.smul_def]

section DirectDatum

open Matrix GeneralLinearGroup Gf

variable {E n m : Type} [Field E] [CMType E] [WeilData E]
  [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e e' : NumberField.InfinitePlace E → ℤ}
  {J : Subgroup (Gf E (n ⊕ Unit))} {S : Finset (FinPlace E)} {N : ℕ}
  [Fact N.Prime] [IsSplitLevel S N]

/-- At split places the direct datum, read in the two lattices changed by `δ` and `δ'`,
commutes with the Weil action of integral points that are mirabolic in those lattices. -/
theorem omega_schrodingerOp_directDatum_of_conj_mem_mirabolic
    (k : Kernel (n ⊕ Unit) (m ⊕ Unit) κ e e' J
      ((stdSpace E (n ⊕ Unit)).hom (stdSpace E (m ⊕ Unit))).finitePart)
    {χ χ' : AutChar E}
    (h_ω : k.ω = pairWeilFinite (stdSpace E (n ⊕ Unit)) (stdSpace E (m ⊕ Unit)) χ χ')
    (δ : GL (n ⊕ Unit) (LocProd S)) (δ' : GL (m ⊕ Unit) (LocProd S))
    {a : Gf E (n ⊕ Unit)} {b : Gf E (m ⊕ Unit)}
    (ha : a ∈ stdLevel E (n ⊕ Unit)) (hb : b ∈ stdLevel E (m ⊕ Unit))
    (ha' : atPlaces S ((embedGL δ)⁻¹ * a * embedGL δ) ∈ mirabolic)
    (hb' : atPlaces S ((embedGL δ')⁻¹ * b * embedGL δ') ∈ mirabolic)
    (v : ((stdSpace E (n ⊕ Unit)).hom (stdSpace E (m ⊕ Unit))).finitePart) :
    k.ω (a, b) (k.ω (embedGL δ, embedGL δ') (schrodingerOpAt (P := S) directDatum v)) =
      k.ω (embedGL δ, embedGL δ') (schrodingerOpAt (P := S) directDatum (k.ω (a, b) v)) := by
  let A := atPlaces S ((embedGL δ)⁻¹ * a * embedGL δ)
  let B := atPlaces S ((embedGL δ')⁻¹ * b * embedGL δ')
  have h_fix (M : Matrix (m ⊕ Unit) (n ⊕ Unit) (LocProd S)) :
      directDatum (B⁻¹.val * M * A.val) = directDatum M :=
    directDatum_mul_mul_of_mem_mirabolic ha' hb' M
  ext1
  simp [h_ω, directDatum, lastColDatum, pairWeilFinite_schrodingerOpAt, smul_left_cancel_iff, -coe_units_inv]
  dsimp [schrodingerOpAt, Function.comp_def]
  rw [pairWeil_schrodingerOp_of_mem isConjDisjoint (hΨ := isSchwartzBruhat_liftFn_mul ..) ha hb]
  refine congrArg (Space.schrodingerOp _ _ · _)
    (funext fun x ↦ .trans (congrArg directDatum ?_) (h_fix _))
  have h_left : (b.val.val)⁻¹.map (evalPlaces S) = (atPlaces S b).val⁻¹ := by
    rw [← coe_units_inv (atPlaces _ _), ← map_inv, ← coe_units_inv b.val]
    rfl
  have h_right : a.val.val.map (evalPlaces S) = (atPlaces S a).val := rfl
  simp [A, B, h_left, h_right, Matrix.mul_assoc, -val_map_apply]

/-- At split places, a finite Weil action whose two determinant characters are trivial on integral
matrices yields the integral and diagonal change-of-lattice laws for the lift. -/
theorem liftLaw_liftAtSplitPlaces [IsLevel J]
    (k : Kernel (n ⊕ Unit) (m ⊕ Unit) κ e e' J
      ((stdSpace E (n ⊕ Unit)).hom (stdSpace E (m ⊕ Unit))).finitePart)
    {χ χ' : AutChar E}
    (h_ω : k.ω = pairWeilFinite (stdSpace E (n ⊕ Unit)) (stdSpace E (m ⊕ Unit)) χ χ')
    (δ : Gf E (n ⊕ Unit)) (δ' : Gf E (m ⊕ Unit))
    (v : ((stdSpace E (n ⊕ Unit)).hom (stdSpace E (m ⊕ Unit))).finitePart)
    (h_source : ∀ a : GL (n ⊕ Unit) (O (F := LocProd S)),
      detCharAt (P := S) (χ'.spaceChar (Fintype.card (m ⊕ Unit))) (Fintype.card (m ⊕ Unit)) (inclGL a) = 1)
    (h_target : ∀ b : GL (m ⊕ Unit) (O (F := LocProd S)),
      detCharAt (P := S) (χ.spaceChar (Fintype.card (n ⊕ Unit))) (Fintype.card (n ⊕ Unit)) (inclGL b) = 1) :
    LiftLaw
      (Rep.of (X := AlgForm (n ⊕ Unit) κ e) ((algFormRep κ e).comp (conjugatedLevelEmbedding S δ)))
      (Rep.of (X := AlgForm (m ⊕ Unit) κ e') ((algFormRep κ e').comp (conjugatedLevelEmbedding S δ')))
      (k.liftAtSplitPlaces (N := N) δ δ' v)
      ((detCharAt (P := S) (χ'.spaceChar (Fintype.card (m ⊕ Unit))) (Fintype.card (m ⊕ Unit)) (diagN n S) /
        detCharAt (P := S) (χ.spaceChar (Fintype.card (n ⊕ Unit))) (Fintype.card (n ⊕ Unit)) (diagN m S)) : ℂˣ) where
  integral_equivariant a b f φ := by
    rw [Kernel.liftAtSplitPlaces_apply, Kernel.liftAtSplitPlaces_apply, liftFn_comp_mul,
      ← inv_inv (inclGL b), k.lift_schrodingerOpAt_comp_of_weilAction h_ω]
    rw [h_source a, map_inv
      (detCharAt (P := S) (χ.spaceChar (Fintype.card (n ⊕ Unit))) (Fintype.card (n ⊕ Unit))),
      h_target b]
    simp
  diagNInv_lastRowDatum φ := by
    rw [Kernel.liftAtSplitPlaces_apply, Kernel.liftAtSplitPlaces_apply, ← funext lastRowDatum_conj_diagNInv]
    simp only [lastRowDatum, k.lift_schrodingerOpAt_comp_of_weilAction h_ω]
    simp [Units.smul_def, smul_smul, div_mul_eq_mul_div]

end DirectDatum

end ThetaLift.Kernel

namespace AutomorphicForm.IsSplitLevel

open Finset

/-- The norm of the scalar of the glued chain is bounded by the product of the norms of its gluing
factors `d` when each commutation factor `γ` has norm at most one. The primitive-vector counts
are natural numbers, so their norms are at most one. -/
private lemma norm_gluedDoubleLiftChainFactor_le_prod {E : Type} [Field E] [NumberField E]
    (S : Finset (FinPlace E)) (N : ℕ) [Fact N.Prime] [PadicPlace N] (n : ℕ → Type)
    [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)] (d γ : ℕ → ℂ) (k : ℕ)
    (h_γ : ∀ j, ‖ιₚ (γ j)‖ ≤ 1) :
    ‖ιₚ (gluedDoubleLiftChainFactor S N n d γ k)‖ ≤ ∏ i ∈ range k, ‖ιₚ (d i)‖ := by
  unfold gluedDoubleLiftChainFactor
  simp only [map_prod, map_mul, norm_prod, norm_mul, nsmul_eq_mul, map_natCast]
  grw [IsUltrametricDist.norm_natCast_le_one, h_γ]
  simp

/-- A bound by a power of `N` for each gluing factor gives the bound with the sum of
the powers for the composite factor, provided the Up commutation factors are integral. -/
lemma norm_gluedDoubleLiftChainFactor_le_pow_sum {E : Type} [Field E] [NumberField E]
    (S : Finset (FinPlace E)) (N : ℕ) [Fact N.Prime] [PadicPlace N] (n : ℕ → Type)
    [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)] (d γ : ℕ → ℂ) (k : ℕ)
    (a : ℕ → ℕ) (h_γ : ∀ j, ‖ιₚ (γ j)‖ ≤ 1)
    (h_d : ∀ i ∈ range k, ‖ιₚ (d i)‖ ≤ (N : ℝ) ^ a i) :
    ‖ιₚ (gluedDoubleLiftChainFactor S N n d γ k)‖ ≤ (N : ℝ) ^ (∑ i ∈ range k, a i) := by
  calc ‖ιₚ (gluedDoubleLiftChainFactor S N n d γ k)‖ ≤ ∏ i ∈ range k, ‖ιₚ (d i)‖ :=
      norm_gluedDoubleLiftChainFactor_le_prod S N n d γ k h_γ
    _ ≤ ∏ i ∈ range k, (N : ℝ) ^ a i := prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) h_d
    _ = _ := by rw [prod_pow_eq_pow_sum]

end AutomorphicForm.IsSplitLevel

namespace ThetaLift.Seesaw

open Exchange IsSplitLevel SemilocalField Space

variable {E : Type} [Field E] [CMType E] [WeilData E]
  {I : ℕ → Type} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e : ℕ → NumberField.InfinitePlace E → ℤ}
  {J : ∀ j, Subgroup (Gf E (I j ⊕ Unit))} [∀ j, IsLevel (J j)]
  {P S : Finset (FinPlace E)} {N : ℕ} [Fact N.Prime] [IsSplitLevel P N]

local notation "stage" j => (I j ⊕ Unit)
local notation "edge" j => Space.hom (stdSpace E (stage j)) (stdSpace E (stage (j + 1)))
local notation "δ" j => levelDiagonalPoint (N := N) P (I j) S

open scoped Classical TensorProduct

/-- The scalar for moving the two diagonal matrices through the two kernels of a glued pair.
The determinants are on the initial space at the gluing places and on the terminal space at the
remaining split places. -/
noncomputable def gluedDoubleLiftFactor
    (P S : Finset (FinPlace E)) [IsSplitLevel P N]
    (n₀ n₂ : Type) [Fintype n₀] [DecidableEq n₀] [Fintype n₂] [DecidableEq n₂]
    (middleRank : ℕ) (b₀ a₁ : AutChar E) : ℂˣ :=
  detCharAt (a₁.spaceChar middleRank) middleRank (diagN (P := P) n₂ (P \ S)) *
    detCharAt (b₀.spaceChar middleRank) middleRank (diagN (P := P) n₀ S)

/-- A pair of projected data at a split level, glued along the middle space and then lifted,
is a character factor times the sum of the lifts with a fixed last column and its paired
last-row character. The diagonal action on the final form uses the modified lattice. -/
theorem liftInPairs_doubleLiftGluingAt
    (k : ∀ j, Kernel (stage j) (stage (j + 1)) κ (e j) (e (j + 1)) (J j) (edge j).finitePart)
    (hS : IsSplitLevel S N) (i : ℕ) {a₀ b₀ a₁ b₁ : AutChar E}
    (h₀ : (k (2 * i)).ω = pairWeilFinite (stdSpace E (stage (2 * i)))
      (stdSpace E (stage (2 * i + 1))) a₀ b₀)
    (h₁ : (k (2 * i + 1)).ω = pairWeilFinite (stdSpace E (stage (2 * i + 1)))
      (stdSpace E (stage (2 * i + 2))) a₁ b₁)
    (v₀ : (edge (2 * i)).finitePart) (v₁ : (edge (2 * i + 1)).finitePart) :
    TensorChain.liftInPairs (fun j : ℕ ↦ (k j).lift) i
      (doubleLiftGluingAt I S N i
        ((edge (2 * i)).vacuumProjFinPart S v₀ ⊗ₜ (edge (2 * i + 1)).vacuumProjFinPart S v₁)) =
      (gluedDoubleLiftFactor (N := N) P S (I (2 * i)) (I (2 * i + 2))
        (Fintype.card (stage (2 * i + 1))) b₀ a₁ : ℂ) •
        algFormRep κ (e (2 * i + 2)) (conjugatedLevelEmbedding P (δ (2 * i + 2)) diagNInv) ∘ₗ
          ∑ y : (stage (2 * i + 1)) → P → ZMod N,
            (k (2 * i + 1)).liftAtSplitPlaces (N := N) (δ (2 * i + 1)) (δ (2 * i + 2)) v₁ (charDatum y) ∘ₗ
              (k (2 * i)).liftAtSplitPlaces (N := N) (δ (2 * i)) (δ (2 * i + 1)) v₀ (lastColDatum y) := by
  let ρ := algFormRep κ (e (2 * i + 1)) (n := stage (2 * i + 1))
  let ρ₂ := algFormRep κ (e (2 * i + 2)) (n := stage (2 * i + 2))
  let r := Fintype.card (stage (2 * i + 1))
  have h_first (f : Matrix (stage (2 * i + 1)) (stage (2 * i)) (P → ZMod N) → ℂ)
      (φ : AlgForm (stage (2 * i)) κ (e (2 * i))) :
      (k (2 * i)).lift (schrodingerOpAt (P := P) (fun T ↦ liftFn f
          (T * (diagN (P := P) (I (2 * i)) S).val)) v₀) φ =
        detCharAt (P := P) (b₀.spaceChar r) r (diagN (I (2 * i)) S) • ρ (δ (2 * i + 1))⁻¹
          ((k (2 * i)).liftAtSplitPlaces (N := N) (δ (2 * i)) (δ (2 * i + 1)) v₀ (liftFn f) φ) := by
    simpa [ρ, r, Kernel.liftAtSplitPlaces_apply] using
      (k (2 * i)).lift_schrodingerOpAt_comp_of_weilAction h₀ v₀ f (diagN _ S) 1 φ
  have h_second (f : Matrix (stage (2 * i + 2)) (stage (2 * i + 1)) (P → ZMod N) → ℂ)
      (ψ : AlgForm (stage (2 * i + 1)) κ (e (2 * i + 1))) :
      (k (2 * i + 1)).lift (schrodingerOpAt (P := P) (fun T ↦ liftFn f
          ((diagN (P := P) (I (2 * i + 2)) (P \ S)).val * T)) v₁) ψ =
        detCharAt (P := P) (a₁.spaceChar r) r (diagN (I (2 * i + 2)) (P \ S)) •
          ρ₂ (conjugatedLevelEmbedding P (δ (2 * i + 2)) diagNInv)
            ((k (2 * i + 1)).liftAtSplitPlaces (N := N) (δ (2 * i + 1)) (δ (2 * i + 2)) v₁
              (liftFn f) (ρ (δ (2 * i + 1)) ψ)) := by
    simpa [ρ, ρ₂, r, Kernel.liftAtSplitPlaces_apply, diagN_eq_sdiff_mul S] using
      (k (2 * i + 1)).lift_schrodingerOpAt_comp_of_weilAction h₁ v₁ f 1 (diagN _ (P \ S))⁻¹ ψ
  refine LinearMap.ext fun φ ↦ ?_
  rw [doubleLiftGluingAt, IsSplitLevel.doubleLiftGluing_eq_sum_schrodingerOpAt (P := P) hS]
  simp only [map_sum, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, Finset.smul_sum,
    TensorChain.liftInPairs_tmul, lastColDatum, charDatum, h_first, h_second]
  simp [ρ.self_inv_apply, ρ₂, r, gluedDoubleLiftFactor, smul_smul, Units.smul_def]

end ThetaLift.Seesaw
