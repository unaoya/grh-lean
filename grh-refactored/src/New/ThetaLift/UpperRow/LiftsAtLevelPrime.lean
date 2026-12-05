module

public import New.NumberTheory.PrimeSums.PrimeLossBounds
public import New.NumberTheory.Twists.LevelPrimeCharacters
public import New.AutomorphicForm.SourceForms.LevelPrimeSourceForms
public import New.ThetaLift.UpperRow.ChainValuation
public import New.ThetaLift.UpperRow.ChainDatumExpansion
public import New.ThetaLift.UpperRow.RankTwistSpaceCharacter
public import New.ThetaLift.UpperRow.RamifiedLiftVanishing

/-!
# Direct lifts and the Up operator at the level prime
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

namespace ThetaLift.Kernel

open Exchange IsSplitLevel SemilocalField Space

variable {E n n' : Type} [Field E] [CMType E] [WeilData E]
  [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e e' : NumberField.InfinitePlace E → ℤ}
  {J : Subgroup (Gf E n)} [IsLevel J] {S : Finset (FinPlace E)} {N : ℕ} [Fact N.Prime]
  [IsSplitLevel S N]
  (k : Kernel n n' κ e e' J ((stdSpace E n).hom (stdSpace E n')).finitePart)

/-- The lift formed by attaching the matrix function at the split places `S` to the datum `v`
and translating it by the finite points `g`, `g'`. The earlier name `New.Data.liftAtN` refers
to its use at the level prime with the points that change the bases of the lattices. -/
noncomputable def liftAtSplitPlaces (g : Gf E n) (g' : Gf E n')
    (v : ((stdSpace E n).hom (stdSpace E n')).finitePart) :
    (Matrix n' n (LocProd S) → ℂ) →ₗ[ℂ] AlgForm n κ e →ₗ[ℂ] AlgForm n' κ e' :=
  k.lift ∘ₗ LinearMap.applyₗ v ∘ₗ
    (LinearMap.llcomp ℂ _ _ _ (k.ω (g, g')) ∘ₗ schrodingerOpAt (N := N))

omit [Fact N.Prime] in
/-- Translation of the datum by `(g, g')` translates the source form by `g⁻¹` before the lift
and the result by `g'` after the lift. -/
lemma liftAtSplitPlaces_apply (g : Gf E n) (g' : Gf E n')
    (v : ((stdSpace E n).hom (stdSpace E n')).finitePart)
    (Ψ : Matrix n' n (LocProd S) → ℂ) (φ : AlgForm n κ e) :
    k.liftAtSplitPlaces (N := N) g g' v Ψ φ =
      algFormRep κ e' g' (k.lift (schrodingerOpAt (N := N) Ψ v) (algFormRep κ e g⁻¹ φ)) := by
  simp [← k.lift_equivariant g, liftAtSplitPlaces]

/-- A change of variables in the matrix argument of the datum at split places acts on the theta
lift by translation of its source and target and the corresponding quotient of determinant
characters. -/
lemma lift_schrodingerOpAt_comp_of_weilAction {a b : AutChar E}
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
lemma norm_gluedDoubleLiftChainFactor_le_prod {E : Type} [Field E] [NumberField E]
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

local instance {P : Parameters} (D : Data P) [PadicPlace D.N] :
    IsSplitLevel (P.conjugateInducedPlaces D.towerExp D.N) D.N :=
  P.isSplitLevel_conjugateInducedPlaces D.towerExp D.N (Parameters.modEq_one_of_q₂_sq (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq)

namespace New.Data

open scoped TensorProduct

/-! ## Reduction of all lifts to direct lifts at N -/

section ChainAtLevel

open Finset Real IsSplitLevel SemilocalField

variable {P : Parameters} (D : Data P) (ϑ : ClassField.TameChar D.E (D.M * D.N)) [PadicPlace D.N]

local notation "Σ_N" => P.conjugateInducedPlaces D.towerExp D.N

local notation "placesDividingPiN" => placesDividingLevelGenerator D.piN
  (left_ne_zero_of_mul (D.piN_mul_star.trans_ne (NeZero.natCast_ne _ _)))

/-! ## Standard data -/

/-- Let `φ` be an algebraic form on the definite space `X_j` of rank `n_j = D.n j`, and let `v` be a
vector of the finite part of the Weil representation of `Hom (X_j, X_{j+1})`. For a function `Ψ` of
matrices over `LocProd Σ_N`, the product of the completions at the conjugate induced places, write
`θ Ψ` for the theta lift (`D.liftKernel ϑ j`) from `X_j` to `X_{j+1}` by `schrodingerOpAt Ψ v`. Let
`Ψ = liftFn f` be a function `f` of matrices modulo `N`, read on integral matrices and extended by
zero. Let `g`, `k` act on forms by right translation (`algFormRep`) through `embedGL`. Then `θ
(T ↦ Ψ (k⁻¹ T g)) φ = (χ_{n_{j+1}} g / χ_{n_j} k) • k (θ Ψ (g⁻¹ φ))`, where
`χ_r` is `χ (det ·) |det ·| ^ (-r / 2)` for the base change `χ` of the
character of this lift. -/
lemma lift_schrodingerOpAt_comp (j : ℕ) (v : (D.homX j).finitePart)
    (f : Matrix (D.X (j + 1)) (D.X j) (Σ_N → ZMod D.N) → ℂ)
    (g : GL (D.X j) (LocProd Σ_N))
    (k : GL (D.X (j + 1)) (LocProd Σ_N)) (φ : D.FormX j) :
    (D.liftKernel ϑ j).lift (schrodingerOpAt (P := Σ_N)
        (fun T : Matrix (D.X (j + 1)) (D.X j) (LocProd Σ_N) ↦
          liftFn f (k⁻¹.val * T * g.val)) v) φ =
      (detCharAt (P := Σ_N) (ThetaLift.chainChar D.chiZero D.chiM D.gap ϑ (j + 1)).baseChange (D.n (j + 1)) g /
        detCharAt (P := Σ_N) (ThetaLift.chainChar D.chiZero D.chiM D.gap ϑ (j + 1)).baseChange (D.n j) k) •
        algFormRep (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) (D.lastEntry (j + 1)) (embedGL k)
          ((D.liftKernel ϑ j).lift (schrodingerOpAt (liftFn f) v)
            (algFormRep (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) (D.lastEntry j) (embedGL g)⁻¹ φ)) := by
  have h_even (i : ℕ) : Even (Fintype.card (D.X i)) := by grind [card_X, n_apply]
  have h_space (i : ℕ) := Weil.Exchange.spaceChar_rankTwist
    (ν := D.liftChar (ϑ.pow (j + 1)) (j + 1)) (h_even i).two_dvd
  simpa only [↓h_space, ↓card_X, ThetaLift.chainChar] using
    (D.liftKernel ϑ j).lift_schrodingerOpAt_comp_of_weilAction (liftKernel_ω ..) v f g k φ

/-- Put a function `Ψ` of matrices at `Σ_N`, written in bases of `L_j` and `L_{j+1}`, on a finite
datum. -/
noncomputable def schrodingerOpAtN (j : ℕ) :
    (Matrix (D.X (j + 1)) (D.X j) (LocProd Σ_N) → ℂ) →ₗ[ℂ]
      Module.End ℂ (D.homX j).finitePart :=
  LinearMap.llcomp ℂ _ _ _ ((D.liftKernel ϑ j).ω
    (levelDiagonalPoint (N := D.N) Σ_N (D.InitIndex j) D.piNPlaces,
      levelDiagonalPoint (N := D.N) Σ_N (D.InitIndex (j + 1)) D.piNPlaces)) ∘ₗ
    schrodingerOpAt

/-- At the auxiliary split level the standard chain character is trivial on the
determinants of integral invertible matrices. -/
private lemma detCharAt_chainChar_inclGL_eq_one (j : ℕ)
    {n : Type} [Fintype n] [DecidableEq n] (r : ℕ) (g : GL n O) :
    detCharAt (P := Σ_N) (D.liftChar (ϑ.pow (j + 1)) (j + 1)).baseChange r (inclGL g) = 1 := by
  have h_even : Even (Fintype.card (D.X 0)) := by grind [card_X, n_apply]
  rw [← Weil.Exchange.spaceChar_rankTwist
    (ν := D.liftChar (ϑ.pow (j + 1)) (j + 1)) h_even.two_dvd]
  refine detCharAt_inclGL _ (fun w hw ↦ ?_) ..
  have hwN := natCast_level_mem _ hw
  obtain ⟨hw_off, hstar_off⟩ := D.not_isChosen_of_N_mem hwN
  exact ThetaLift.charUnramifiedAt_rankTwist_of_natCast_mem
    (ϑ.pow (j + 1))
    (ThetaLift.liftChar_hasWeight D.chiZero_hasWeight D.chiM_hasWeight D.gap
      (ϑ.pow (j + 1)) (j + 1)) _ (dvd_mul_left ..) hwN
    (D.chiMLocal_eq_one_of_not_isChosen hw_off) (D.chiMLocal_eq_one_of_not_isChosen hstar_off)

/-- Let `v` be in the finite part of the Weil representation of `Hom (X_j, X_{j+1})`, and let
`L Ψ` be the theta lift, for the tame character `ϑ`, from forms on `X_j` to
forms on `X_{j+1}` by `v` with the function `Ψ` of matrices at `Σ_N`. Then the
two rules of `LiftLaw` hold:
* `b ∘ L (liftFn (T ↦ f (b T a))) ∘ a = L (liftFn f)` for integral invertible `a`, `b` and every
  function `f` of matrices modulo `N`;
* `d ∘ L lastRowDatum = γ • L directDatum ∘ d`, where `d = diagNInv = diag (1, …, 1, N⁻¹)`,
  `γ = D.upCommutationFactor ϑ j`, and the two data are the indicators of the integral matrices
  whose last row, respectively last column, is the last basis vector modulo `N`. -/
lemma liftLaw_liftAtN (j : ℕ) (v : (D.homX j).finitePart) :
    LiftLaw (D.formRepAtN j) (D.formRepAtN (j + 1))
      ((D.liftKernel ϑ j).liftAtSplitPlaces (S := Σ_N) (N := D.N)
        (levelDiagonalPoint (N := D.N) Σ_N (D.InitIndex j) D.piNPlaces)
        (levelDiagonalPoint (N := D.N) Σ_N (D.InitIndex (j + 1)) D.piNPlaces) v)
      (D.upCommutationFactor ϑ j) := by
  have h_even (i : ℕ) : Even (Fintype.card (D.X i)) := by grind [card_X, n_apply]
  have h_space (i : ℕ) := Weil.Exchange.spaceChar_rankTwist
    (ν := D.liftChar (ϑ.pow (j + 1)) (j + 1)) (h_even i).two_dvd
  simpa only [↓h_space, ↓card_X, upCommutationFactor, liftCharAtN, formRepAtN, conjEmbedGL,
    chainChar, ThetaLift.chainChar, liftChar] using
    (D.liftKernel ϑ j).liftLaw_liftAtSplitPlaces (liftKernel_ω ..)
      (levelDiagonalPoint (N := D.N) Σ_N (D.InitIndex j) D.piNPlaces)
      (levelDiagonalPoint (N := D.N) Σ_N (D.InitIndex (j + 1)) D.piNPlaces) v
      (fun a ↦ by simpa only [↓h_space, ↓card_X] using
        D.detCharAt_chainChar_inclGL_eq_one ϑ j (D.n (j + 1)) a)
      (fun b ↦ by simpa only [↓h_space, ↓card_X] using
        D.detCharAt_chainChar_inclGL_eq_one ϑ j (D.n j) b)

attribute [local irreducible] IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers

-- Keeps definitional checks from unfolding the finite sums.
open scoped Classical in
/-- Let `D.liftKernel ϑ j` be the theta kernel from `X_j` to `X_{j+1}` for the tame character `ϑ`,
and let `v j` be in the finite part of the Weil representation of `Hom (X_j, X_{j+1})`. Let `π` be
the integer of `E` with `π π̄ = N`. The places dividing `π`, like those of
`Σ_N`, give with their conjugates all places above `N`. Project the `v j` on
the vacuum at these places (`vacuumProjFinPart`), glue `v (2 i)` and `v (2 i + 1)` to one tensor
(`ThetaLift.Seesaw.doubleLiftGluingAt`), and take the double lift `X_{2i} → X_{2i+1} → X_{2i+2}`: `liftInPairs`
sends a pure tensor to the composite of the two lifts. The result is `gluedFactor`, a product of two
values of the lift characters at matrices `diag (1, …, 1, N)`, times a sum over the vectors `y`
modulo `N` at `Σ_N`, followed by the action of `diagNInv = diag (1, …, 1, N⁻¹)`. The term for `y` is
the lift `Kernel.liftAtSplitPlaces` by `lastColDatum y`, the indicator of the integral matrices
with last column `y` modulo `N`, followed by the lift by `charDatum y`, the character `ψ_N` of
the last row paired with `y`. -/
lemma liftInPairs_gluedDoubleLiftDatum (v : ∀ j : ℕ, (D.homX j).finitePart) (i : ℕ) :
    TensorChain.liftInPairs (fun j : ℕ ↦ (D.liftKernel ϑ j).lift) i
        (ThetaLift.Seesaw.doubleLiftGluingAt D.InitIndex placesDividingPiN D.N i
          ((D.homX (2 * i)).vacuumProjFinPart placesDividingPiN (v (2 * i)) ⊗ₜ
            (D.homX (2 * i + 1)).vacuumProjFinPart placesDividingPiN (v (2 * i + 1)))) =
      (D.gluedFactor ϑ i : ℂ) • (D.formRepAtN (2 * i + 1 + 1)).ρ diagNInv ∘ₗ
        ∑ y : D.X (2 * i + 1) → Σ_N → ZMod D.N,
          (D.liftKernel ϑ (2 * i + 1)).liftAtSplitPlaces (S := Σ_N) (N := D.N)
              (levelDiagonalPoint (N := D.N) Σ_N (D.InitIndex (2 * i + 1)) D.piNPlaces)
              (levelDiagonalPoint (N := D.N) Σ_N (D.InitIndex (2 * i + 2)) D.piNPlaces)
              (v (2 * i + 1)) (charDatum y) ∘ₗ
            (D.liftKernel ϑ (2 * i)).liftAtSplitPlaces (S := Σ_N) (N := D.N)
              (levelDiagonalPoint (N := D.N) Σ_N (D.InitIndex (2 * i)) D.piNPlaces)
              (levelDiagonalPoint (N := D.N) Σ_N (D.InitIndex (2 * i + 1)) D.piNPlaces) (v (2 * i)) (lastColDatum y) := by
  have h_split : IsSplitLevel placesDividingPiN D.N :=
    isSplitLevel_placesDividingLevelGenerator (Parameters.modEq_one_of_q₂_sq (P := P)
      (s := D.towerExp) D.N_modEq_one_q₂_sq) D.piN_mul_star
  have h_even : Even (Fintype.card (D.X (2 * i + 1))) := by grind [card_X, n_apply]
  have h_space (ν : AutChar D.E) := Weil.Exchange.spaceChar_rankTwist
    (ν := ν) h_even.two_dvd
  simpa only [Seesaw.gluedDoubleLiftFactor, gluedFactor, liftCharAtN, formRepAtN, conjEmbedGL,
    ↓h_space, ↓card_X, MonoidHom.comp_apply, chainChar, ThetaLift.chainChar, liftChar, piNPlaces,
    homX, X, InitIndex] using
    Seesaw.liftInPairs_doubleLiftGluingAt (P := Σ_N) (D.liftKernel ϑ) h_split i
      (liftKernel_ω ..) (liftKernel_ω ..) (v (2 * i)) (v (2 * i + 1))

local notation "gluedChainFactor" =>
  IsSplitLevel.gluedDoubleLiftChainFactor Σ_N D.N D.X
    (fun i ↦ (D.gluedFactor ϑ i : ℂ)) (fun j ↦ (D.upCommutationFactor ϑ j : ℂ)) (D.ϱ + 1)

/-- On a ramified source form, the chain with glued data is the direct chain after the indicated
power of `Up`, multiplied by the product of the scalar factors. -/
lemma doubleLiftChain_eq_smul_chain
    (v : ∀ j : ℕ, (D.homX j).finitePart) (φ : D.SourceForm) (h_ram : φ ∈ D.RamifiedSourceForm) :
    doubleLiftChain (D.liftKernel ϑ)
        (fun i ↦ ThetaLift.Seesaw.doubleLiftGluingAt D.InitIndex placesDividingPiN D.N i
          ((D.homX (2 * i)).vacuumProjFinPart placesDividingPiN (v (2 * i)) ⊗ₜ
            (D.homX (2 * i + 1)).vacuumProjFinPart placesDividingPiN (v (2 * i + 1))))
          (D.ϱ + 1) φ =
      gluedChainFactor •
        chain (D.liftKernel ϑ) (fun j : ℕ ↦ D.schrodingerOpAtN ϑ j directDatum (v j))
          (2 * (D.ϱ + 1)) ((upOperator (D.formRepAtN 0) ^ (D.ϱ + 1)) φ) := by
  let L (j : ℕ) := (D.liftKernel ϑ j).liftAtSplitPlaces (S := Σ_N) (N := D.N)
    (levelDiagonalPoint (N := D.N) Σ_N (D.InitIndex j) D.piNPlaces)
    (levelDiagonalPoint (N := D.N) Σ_N (D.InitIndex (j + 1)) D.piNPlaces) (v j)
  let d (i : ℕ) : ℂ := D.gluedFactor ϑ i
  have h_glue (i : ℕ) :
      TensorChain.liftInPairs (fun j ↦ (D.liftKernel ϑ j).lift) i
          (ThetaLift.Seesaw.doubleLiftGluingAt D.InitIndex placesDividingPiN D.N i
            ((D.homX (2 * i)).vacuumProjFinPart placesDividingPiN (v (2 * i)) ⊗ₜ
              (D.homX (2 * i + 1)).vacuumProjFinPart placesDividingPiN (v (2 * i + 1)))) =
        IsSplitLevel.gluedLift D.formRepAtN L d i :=
    D.liftInPairs_gluedDoubleLiftDatum ϑ v i
  have h_direct (j : ℕ) :
      (D.liftKernel ϑ j).lift (D.schrodingerOpAtN ϑ j directDatum (v j)) = L j directDatum := rfl
  have h_comp := compUpTo_gluedLift_eq_smul (P := Σ_N) (N := D.N) (X := D.InitIndex)
    (L := L) (d := d) (γ := fun j ↦ (D.upCommutationFactor ϑ j : ℂ)) (φ := φ) D.formRepAtN
    (fun j ↦ D.liftLaw_liftAtN ϑ j (v j))
    (D.mem_scalarDifferenceVectors_of_mem_ramifiedSourceForm h_ram) (D.ϱ + 1)
  rw [doubleLiftChain, funext h_glue, chain, funext h_direct]
  exact h_comp

section WeightBound

open Matrix NumberField

open scoped Classical in
private lemma norm_detCharAt_diagN_le_liftWeights (i k j : ℕ) (S : Finset (FinPlace D.E)) :
    ‖ιₚ (detCharAt (D.chainChar ϑ i).baseChange k
      (diagN (P := Σ_N) (D.InitIndex j) S))‖ ≤
      ∏ τ : D.Φ, (D.N : ℝ) ^ (if star (inducedPlace τ) ∈ S then D.liftWeight i τ else 0) := by
  have h_place (τ : D.Φ) :
      ‖adeleExtension (ιₚ.comp (Φ τ)) (G.det (s := 1) (1, D.diagPoint j S)).1.2‖ ^
        (D.liftWeight i τ : ℤ) =
        (D.N : ℝ) ^ (if star (inducedPlace τ) ∈ S then D.liftWeight i τ else 0) := by
    have h_det : adeleExtension (ιₚ.comp (Φ τ)) (G.det (s := 1) (1, D.diagPoint j S)).1.2 =
        ((diagGL fun l : D.X j ↦ if l.isLeft then 1
          else if star (inducedPlace τ) ∈ S then .mk0 ↑D.N NeZero.out else 1)⁻¹).1.det := by
      erw [G.det_snd, ← star_star (det _), adeleExtension_star, ← det_conjTranspose,
        ← U.inv_val_eq_conjTranspose, RingHom.map_det]
      exact congrArg (fun g : GL (D.X j) ℂ_[D.N] ↦ g⁻¹.1.det)
        (D.map_adeleExtension_diagPoint j S τ)
    rw [h_det]
    split <;> simp [norm_p_eq_inv]
  grw [norm_detCharAt_diagN_anti (n' := D.InitIndex j) bot_le, ← atPlaces_embedGL (diagN ..)]
  suffices ‖ιₚ ((D.chainChar ϑ i).baseChange.1 (detOn Σ_N (D.diagPoint j S).1))‖ ≤
      ∏ τ : D.Φ, (D.N : ℝ) ^ (if star (inducedPlace τ) ∈ S then D.liftWeight i τ else 0) by
    simpa [detCharAt, -atPlaces_embedGL] using this
  erw [D.hasWeight_liftChar.norm_padic_eq_prod ιₚ _ (unitary _).one_mem.2,
    ← G.detFin_of_mem_supportedOn (s := 1) isConjDisjoint (embedGL_mem_supportedOn _)]
  exact (prod_congr rfl fun τ _ ↦ by simpa using h_place τ).le

private lemma norm_gluedFactor_le_liftWeights (i : ℕ) :
    ‖ιₚ (D.gluedFactor ϑ i)‖ ≤ (D.N : ℝ) ^ D.gluedPairLiftWeightSum i := by
  classical
  grw [gluedFactor, Units.val_mul, map_mul, norm_mul,
    D.norm_detCharAt_diagN_le_liftWeights ϑ, D.norm_detCharAt_diagN_le_liftWeights ϑ,
    ← prod_mul_distrib]
  calc
    _ = ∏ τ : D.Φ, (D.N : ℝ) ^ (if star (inducedPlace τ) ∈ placesDividingPiN
        then D.liftWeight (2 * i + 1) τ else D.liftWeight (2 * i + 2) τ) := by
      refine prod_congr rfl fun τ _ ↦ ?_
      by_cases hτ : star (inducedPlace τ) ∈ placesDividingPiN <;>
        simp [Parameters.conjugateInducedPlaces, hτ]
    _ ≤ (D.N : ℝ) ^ D.gluedPairLiftWeightSum i := by
      unfold gluedPairLiftWeightSum
      rw [prod_pow_eq_pow_sum]

/-- A bound for the scalar of the direct chain at the level prime, with the actual weights of
each glued pair in the exponent. -/
lemma norm_gluedDoubleLiftChainFactor_le_liftWeights :
    ‖ιₚ gluedChainFactor‖ ≤
      (D.N : ℝ) ^ (∑ i ∈ range (D.ϱ + 1), D.gluedPairLiftWeightSum i) := by
  have h_up (j : ℕ) : ‖ιₚ (D.upCommutationFactor ϑ j)‖ ≤ 1 := by
    simpa [upCommutationFactor, div_le_one₀, field] using
      norm_detCharAt_diagN_anti (D.n_mono j.le_succ)
  exact IsSplitLevel.norm_gluedDoubleLiftChainFactor_le_pow_sum Σ_N D.N D.X
    (fun i ↦ (D.gluedFactor ϑ i : ℂ)) (fun j ↦ (D.upCommutationFactor ϑ j : ℂ))
    (D.ϱ + 1) D.gluedPairLiftWeightSum h_up (fun i _ ↦ D.norm_gluedFactor_le_liftWeights ϑ i)

end WeightBound

/-- The composite double lift on a ramified source form equals the direct chain on
`Up ^ (ϱ + 1) φ`, multiplied by a scalar bounded by `N` to the sum of the glued lift weights. -/
lemma gluedDoubleLiftChainFactor_spec :
    let c := gluedChainFactor
    ‖ιₚ c‖ ≤ (D.N : ℝ) ^ D.gluedLiftExponent ∧
    ∀ (v : ∀ j : ℕ, (D.homX j).finitePart) (φ : D.SourceForm), φ ∈ D.RamifiedSourceForm →
      doubleLiftChain (D.liftKernel ϑ)
          (fun i ↦ ThetaLift.Seesaw.doubleLiftGluingAt D.InitIndex placesDividingPiN D.N i
            ((D.homX (2 * i)).vacuumProjFinPart placesDividingPiN (v (2 * i)) ⊗ₜ
              (D.homX (2 * i + 1)).vacuumProjFinPart placesDividingPiN (v (2 * i + 1))))
            (D.ϱ + 1) φ =
        c • chain (D.liftKernel ϑ) (fun j : ℕ ↦ D.schrodingerOpAtN ϑ j directDatum (v j))
          (2 * (D.ϱ + 1))
          ((upOperator (D.formRepAtN 0) ^ (D.ϱ + 1)) φ) :=
  ⟨D.norm_gluedDoubleLiftChainFactor_le_liftWeights ϑ, D.doubleLiftChain_eq_smul_chain ϑ⟩

end ChainAtLevel

section ValuationAtLevel

open Real Matrix GeneralLinearGroup IsSplitLevel Function

variable {P : Parameters} (D : Data P) [PadicPlace D.N]

local notation "Σ_N" => P.conjugateInducedPlaces D.towerExp D.N

/-- Let `π` be the integer of `E` with `π π̄ = N`, and let `ω` be the Weil action of the finite
unitary groups of `X_j` and `X_{j+1}` on the finite data `v` of the theta kernel
`D.liftKernel ϑ j`. The operator `D.schrodingerOpAtN ϑ j directDatum` puts on `v`, at
`Σ_N`, the indicator of the integral matrices whose last column is the last
basis vector modulo `N`, in bases of the lattices `L_j`, `L_{j+1}` of integral vectors with last
coordinate divisible by `π`. It commutes with `ω (a, b)` for `a`, `b` in the levels `levelX` of
`X_j` and `X_{j+1}`, whose elements have last row congruent to `(0, …, 0, 1)` modulo `π`. -/
lemma omega_schrodingerOpAtN_directDatum
    (ϑ : ClassField.TameChar D.E (D.M * D.N)) (j : ℕ) (v : (D.homX j).finitePart)
    (a : D.levelX j) (b : D.levelX (j + 1)) :
    (D.liftKernel ϑ j).ω (a, b) (D.schrodingerOpAtN ϑ j directDatum v) =
      D.schrodingerOpAtN ϑ j directDatum ((D.liftKernel ϑ j).ω (a, b) v) := by
  exact (D.liftKernel ϑ j).omega_schrodingerOp_directDatum_of_conj_mem_mirabolic
    (liftKernel_ω ..)
    (diagN (P := Σ_N) (D.InitIndex j) D.piNPlaces)
    (diagN (P := Σ_N) (D.InitIndex (j + 1)) D.piNPlaces)
    (IsLevel.le (K := D.levelX j) a.2) (IsLevel.le (K := D.levelX (j + 1)) b.2)
    (D.atPlaces_conj_mem_mirabolic a) (D.atPlaces_conj_mem_mirabolic b) v

end ValuationAtLevel

end New.Data

end
