module

public import KeyTheorems.ChainVolume.AuxiliaryForms.LastPathData
public import KeyTheorems.ChainVolume.GridPaths.PathData
public import KeyTheorems.Exchange.Squares.InvertibleCompletions
public import AutomorphicTheory.AutomorphicForm.General.StandardLevelBlocks
public import AutomorphicTheory.ThetaLift.Chains.PairedClassSums

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil ThetaLift

@[expose] public section


open Exchange

open Exchange

open Rows

open Exchange

noncomputable section

namespace AutomorphicForm.IsBranchingPairing

open Matrix Subgroup

/-- The pairing of two algebraic forms with a fixed finite point on the added line is
smooth and invariant under the lower rational group. -/
private lemma pairedAlgForm_mem_smoothInvariants {E n n' : Type} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {s : n → ℤˣ} {t : n' → ℤˣ} {r : Unit → ℤˣ} {σ : n ⊕ Unit ≃ n'}
    {hσ : (s ⊕ᵥ r) ∘ σ.symm = t}
    {κ κ' : NumberField.InfinitePlace E → ℕ → ℕ}
    {e e' : NumberField.InfinitePlace E → ℤ}
    {l : NumberField.InfinitePlace E → n → ℤ}
    {l' : NumberField.InfinitePlace E → n' → ℤ}
    {B : Matrix (WeylIndex n κ') (WeylIndex n' κ) ℤ} {C : GInf E t → ℂ}
    (hB : IsBranchingPairing hσ e e' l l' B C)
    (η : AlgForm n κ' e') (φ : AlgForm n' κ e) (u : Gf E Unit) :
    (fun g : Gf E n ↦ η.val g ⬝ᵥ B.map (↑) *ᵥ φ.val (U.block σ (g, u))) ∈
      smoothInvariants stdRatPoints := by
  obtain ⟨h_open, h_aut⟩ := η.2
  obtain ⟨h_open', h_aut'⟩ := φ.2
  constructor
  · rintro _ ⟨γ, rfl⟩ g
    have h_block : U.block σ ((stdSpace E n).embFin γ * g, u) =
        (stdSpace E n').embFin (U.block σ (γ, 1)) * U.block σ (g, u) := by
      simp [← map_mul, ← block_embFin]
    have h_left := (h_aut γ g).trans (stdSpace_weightRep_apply ..)
    have h_right := (h_aut' (U.block σ (γ, 1)) (U.block σ (g, u))).trans
      (stdSpace_weightRep_apply ..)
    dsimp only
    rw [h_block, h_left, h_right]
    exact (hB.equivariant_spec.1 E ℂ _ γ 1 _ _).trans (by simp)
  · let incl : Gf E n →* Gf E n' := (U.block σ).comp (.inl _ _)
    have h_block_continuous : Continuous (fun a : Gf E n ↦
        (G.blockEmb (e := σ) (s := 1) Sum.elim_one_one.symm ⟨⟨1, a⟩, 1⟩).2) := by
      fun_prop
    have h_cont : Continuous incl := h_block_continuous
    refine Subgroup.isOpen_mono (H₁ := rightStabilizer η.val ⊓
      comap incl (rightStabilizer φ.val)) ?_ (.and h_open (h_open'.preimage h_cont))
    rintro a ⟨ha_left, ha_right⟩ g
    have h_right : φ.val (U.block σ (g * a, u)) = φ.val (U.block σ (g, u)) := by
      simpa [incl, ← map_mul] using ha_right (U.block σ (g, u))
    simp [ha_left g, h_right]

end AutomorphicForm.IsBranchingPairing

namespace ThetaLift

open Finset Matrix

/-- The branching class period `∑ S ∈ support, Ψ S * classIntegral stdRatPoints K (pairing S)`
is the class integral of `∑ S ∈ support, Ψ S * pairing S` when the two parameters interlace
and the upper point is the block embedding with a fixed finite point on the line. -/
private lemma branchingClassPeriod_eq_classIntegral_sum
    {E α : Type} [Field E] [CMType E] {n : Bool → Type}
    [∀ z, Fintype (n z)] [∀ z, DecidableEq (n z)] [Nonempty (n false)]
    {κ : Bool → NumberField.InfinitePlace E → ℕ → ℕ}
    {e : Bool → NumberField.InfinitePlace E → ℤ}
    {l : NumberField.InfinitePlace E → n false → ℤ}
    {l' : NumberField.InfinitePlace E → n true → ℤ}
    (support : Finset α) (Ψ : α → ℂ) (K : Subgroup (Gf E (n false)))
    [HasFiniteType stdRatPoints K]
    (σ : n false ⊕ Unit ≃ n true) (hl : IsHCParam (κ false) (e false) (-l))
    (hl' : IsHCParam (κ true) (e true) l')
    (h_interlace : ∀ (w : NumberField.InfinitePlace E) (x : ℤ),
      (#{j : n true | x < l' w j} - #{i : n false | x < l w i} : ℤ) ∈ Icc 0 1)
    (u : Gf E Unit) (terminal : α → (z : Bool) → AlgForm (n z) (κ z) (e z)) :
    branchingClassPeriod (n := n) (κ := κ) (e := e) support Ψ K σ hl
        (fun g ↦ U.block σ (g, u)) terminal =
      classIntegral stdRatPoints K fun g ↦ ∑ S ∈ support, Ψ S *
        branchingPairingBilin σ (κ true) (e true) hl ((terminal S false).val g)
          ((terminal S true).val (U.block σ (g, u))) := by
  have h_signs : ((1 : n false → ℤˣ) ⊕ᵥ (1 : Unit → ℤˣ)) ∘ σ.symm =
      (1 : n true → ℤˣ) := by simp
  have h_branch := branchingPairingMatrix_spec h_signs rfl hl' hl h_interlace
  unfold branchingClassPeriod
  exact (classIntegral_sum support (fun S ↦ .mulLeft (Ψ S)) 1
    (fun S ↦ h_branch.pairedAlgForm_mem_smoothInvariants (terminal S false) (terminal S true) u)
    (by simp [branchingPairingBilin])).symm

/-- On the last two rows the edge index `(z, j)` gives the direction `z`
and stage `j` of `HasGridTameCharacters`. -/
abbrev HasLastPathCharacterData {E : Type} [Field E] [CMType E] (M : Modulus E)
    (source target : Bool → ℕ → AutChar E)
    (base twist : ∀ w : FinPlace E, MulChar (ResField w) ℂ)
    (chosen Q : Set (FinPlace E))
    (sourceWeight targetWeight : Bool → ℕ → NumberField.InfinitePlace E → ℤ) : Prop :=
  HasGridTameCharacters M (ι := Bool × ℕ) Prod.fst Prod.snd
    (fun p ↦ source p.1 p.2) (fun p ↦ target p.1 p.2) base twist chosen Q
    (fun p ↦ sourceWeight p.1 p.2) (fun p ↦ targetWeight p.1 p.2)

open NumberField ClassField in
/-- The grid lift characters at the two ends of each last-path edge have
the required weights and residue characters over a CM field. -/
lemma hasLastPathCharacterData_gridLiftChar
    {E : Type} [Field E] [CMType E] [WeilData E] {level gap : ℕ}
    (M : Modulus E) (ϑ : TameChar E level)
    {χ₀ χ : AutChar E} {base : ∀ w : FinPlace E, MulChar (ResField w) ℂ}
    (weight : ℕ → InfinitePlace E → ℕ) (rank : Bool → ℕ → ℕ)
    (h₀ : χ₀.HasWeight (fun τ ↦ -(weight 0 τ : ℤ)) 1) (hχ : χ.HasWeight 0 base)
    (h_weight : ∀ j τ, weight (j + 1) τ = weight 0 τ + (j + 1) * gap)
    {chosen : Set (FinPlace E)} (h_places : chosen ∪ (ϑ.Q : Set (FinPlace E)) ⊆ M.places)
    (h_base : ∀ w ∉ chosen, base w = 1) :
    HasLastPathCharacterData M
      (fun z j ↦ gridLiftChar χ₀ χ gap ϑ z j (rank z j))
      (fun z j ↦ gridLiftChar χ₀ χ gap ϑ z j (rank z (j + 1))) base ϑ.tamePart
      chosen ↑ϑ.Q
      (fun z j τ ↦ gridWeightAt z (rank z j) (weight (j + 1) τ))
      (fun z j τ ↦ gridWeightAt z (rank z (j + 1)) (weight (j + 1) τ)) := by
  have h_char (z : Bool) (j r : ℕ) :
      (gridLiftChar χ₀ χ gap ϑ z j r).HasWeight
        (fun τ ↦ gridWeightAt z r (weight (j + 1) τ)) (gridLiftTamePart base ϑ.tamePart z j) := by
    simpa only [h_weight] using gridLiftChar_hasWeight h₀ hχ gap ϑ z j r
  exact ⟨fun p ↦ (Set.union_subset_union_right _ (by cases p.1 <;> simp)).trans h_places,
    h_base, ϑ.tamePart_eq_one, fun p ↦ h_char p.1 p.2 (rank p.1 p.2),
    fun p ↦ h_char p.1 p.2 (rank p.1 (p.2 + 1))⟩

end ThetaLift

namespace ThetaLift.IsGridPathDatum

open Finset Subgroup AutomorphicForm.Rows MatrixAlgebra.Exchange TensorChain

/-- The sum of a bilinear pairing of the two chains of finite vacuum data is invariant
under the column levels when the terminal integral matrices are related by block inclusion.
At each edge the Weil action contributes the residue determinant character. -/
private lemma sum_lastColumnPairing_omega_invariant
    {E : Type} [Field E] [CMType E] [WeilData E]
    {ι : GridNode → Type} [∀ v, Fintype (ι v)] [∀ v, DecidableEq (ι v)]
    {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    (M : Modulus E) (vacuum : ℂ) {m N : ℕ}
    (level : ∀ (z : Bool) (j : ℕ), Subgroup (GL (ι (z, j, m)) M.ResidueRing))
    (σ : ∀ j, ι (false, j, j) ⊕ Unit ≃ ι (true, j, j))
    (source target : Bool → ℕ → AutChar E)
    {base twist : ∀ w : FinPlace E, MulChar (ResField w) ℂ}
    {chosen Q : Set (FinPlace E)}
    {sourceWeight targetWeight : Bool → ℕ → NumberField.InfinitePlace E → ℤ}
    (h_chars : HasLastPathCharacterData M source target base twist chosen Q sourceWeight targetWeight)
    {Ψ : GridEdgeTuple M.ResidueRing ι → ℂ}
    (hΨ : IsGridPathDatum
      (gridLevelAndDiagonalGroup m (fun z ↦ level z 0) (fun j ↦ blockInlGL (σ j)))
      (gridEdgeResidueCharacter M (gridLiftTamePart base twist)) N (TwoGridPath.last m).edges Ψ)
    (a : ∀ (z : Bool) (j : ℕ), M.levelOfSubgroup (level z j))
    (ha : (a true m).val = U.block (σ m) ((a false m).val, 1))
    (pair : V →ₗ[ℂ] V' →ₗ[ℂ] ℂ)
    (β : TensorChain (fun i ↦ ((stdSpace E (ι (false, i, m))).hom
      (stdSpace E (ι (false, i + 1, m)))).finitePart) m →ₗ[ℂ] V)
    (β' : TensorChain (fun i ↦ ((stdSpace E (ι (true, i, m))).hom
      (stdSpace E (ι (true, i + 1, m)))).finitePart) m →ₗ[ℂ] V') :
    ∑ S ∈ gridTuplesOn M.ResidueRing ι (TwoGridPath.last m).edges, Ψ S * pair
        (β (pure (fun j ↦ (pairWeilFinite (stdSpace E (ι (false, j, m)))
            (stdSpace E (ι (false, j + 1, m))) (source false j) (target false j))
            ((a false j).val, (a false (j + 1)).val)
            (gridEdgeVacuumDatum M vacuum S (rowEdge false j m))) m))
        (β' (pure (fun j ↦ (pairWeilFinite (stdSpace E (ι (true, j, m)))
            (stdSpace E (ι (true, j + 1, m))) (source true j) (target true j))
            ((a true j).val, (a true (j + 1)).val)
            (gridEdgeVacuumDatum M vacuum S (rowEdge true j m))) m)) =
      ∑ S ∈ gridTuplesOn M.ResidueRing ι (TwoGridPath.last m).edges, Ψ S * pair
        (β (pure (fun j ↦ gridEdgeVacuumDatum M vacuum S (rowEdge false j m)) m))
        (β' (pure (fun j ↦ gridEdgeVacuumDatum M vacuum S (rowEdge true j m)) m)) := by
  have h_mem (z : Bool) (j : ℕ) : ∃ u : stdLevel E (ι (z, j, m)),
      M.reductionGL u ∈ level z j ∧ u.1 = (a z j).1 := (a z j).2
  choose u hu h_val using h_mem
  simp_rw [← h_val] at *
  -- Form the family on both grids by reducing along the last column and using identity elsewhere.
  let g : GridNodeFamily M.ResidueRing ι := fun ⟨z, j, b⟩ ↦
    Pi.mulSingle (M := fun b : ℕ ↦ GL (ι (z, j, b)) _) m (M.reductionGL (u z j)) b
  have hg (z : Bool) (j : ℕ) : g (z, j, m) = M.reductionGL (u z j) :=
    Pi.mulSingle_eq_same ..
  have h_adm : g ∈ gridLevelAndDiagonalGroup m (fun z ↦ level z 0)
      (fun j ↦ blockInlGL (σ j)) := by
    refine ⟨fun z ↦ by simpa [hg] using hu z 0, fun j ↦ ?_⟩
    obtain rfl | hj := eq_or_ne m j
    · have h_int := block_mem_stdLevel (σ m) (u false m) 1
      have h_red := map_stdLevel_block M.reduction (σ m) (u false m) 1
      rw [hg, hg, (Subtype.ext ha : u true m = ⟨_, h_int⟩)]
      simpa using! h_red
    · simp [g, hj, Prod.mk_one_one]
  -- On a moved tuple each vacuum is scaled by the corresponding residue character.
  have h_pure (z : Bool) (S : GridEdgeTuple M.ResidueRing ι) :
      pure (fun j ↦ (pairWeilFinite (stdSpace E (ι (z, j, m)))
          (stdSpace E (ι (z, j + 1, m))) (source z j) (target z j))
          ((u z j).val, (u z (j + 1)).val)
          (gridEdgeVacuumDatum M vacuum (gridTupleAction g S) (rowEdge z j m))) m =
        (∏ j ∈ range m, gridEdgeCharProd
          (gridEdgeResidueCharacter M (gridLiftTamePart base twist)) g {rowEdge z j m}) •
          pure (fun j ↦ gridEdgeVacuumDatum M vacuum S (rowEdge z j m)) m :=
    pure_smul (fun j ↦ gridEdgeVacuumDatum M vacuum S (rowEdge z j m)) _ m fun j _ ↦ by
      have h_char : gridEdgeCharProd
          (gridEdgeResidueCharacter M (gridLiftTamePart base twist)) g {rowEdge z j m} =
        pairChar (s := 1) (s' := 1) (source z j) (target z j)
          ((1, (u z j).val), 1, (u z (j + 1)).val) := by
        have h_places : chosen ∪ Q ⊆ M.places := by
          simpa only [Prod.fst, ite_true] using h_chars.places_subset (true, 0)
        have hs := gridLiftChar_apply_det M h_places (h_chars.source_hasWeight (z, j))
          h_chars.base_eq_one h_chars.twist_eq_one 1 (u z (j + 1))
        have ht := gridLiftChar_apply_det M h_places (h_chars.target_hasWeight (z, j))
          h_chars.base_eq_one h_chars.twist_eq_one 1 (u z j)
        simp [hs, ht, gridEdgeCharProd, gridEdgeResidueCharacter, hg, div_eq_mul_inv]
      rw [h_char]
      exact pairWeilFinite_gridEdgeVacuumDatum M vacuum S (rowEdge z j m) (source z j) (target z j)
        g (u z j) (u z (j + 1)) (hg z j) (hg z (j + 1))
  have h_char_ne_zero : gridEdgeCharProd
    (gridEdgeResidueCharacter M (gridLiftTamePart base twist)) g (TwoGridPath.last m).edges ≠ 0 :=
    (isOfFinOrder_gridEdgeCharProd
      (gridEdgeResidueCharacter M (gridLiftTamePart base twist)) g (TwoGridPath.last m).edges).isUnit.ne_zero
  refine mul_left_cancel₀ h_char_ne_zero ?_
  rw [← hΨ.sum_gridTupleAction (g := g) h_adm, mul_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  have h_edgeChars : gridEdgeCharProd
      (gridEdgeResidueCharacter M (gridLiftTamePart base twist)) g (TwoGridPath.last m).edges =
      ∏ z : Bool, ∏ j ∈ range m, gridEdgeCharProd
        (gridEdgeResidueCharacter M (gridLiftTamePart base twist)) g {rowEdge z j m} := by
    simp only [gridEdgeCharProd, prod_singleton, TwoGridPath.prod_edges_last]
  simp only [h_pure, h_edgeChars, Fintype.prod_bool, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

end ThetaLift.IsGridPathDatum

namespace ThetaLift.IsGridPathDatum

open Finset Subgroup Matrix AutomorphicForm.Rows MatrixAlgebra.Exchange TensorChain

/-- The sum of pairings of two algebraic chains is invariant under right translation
by the terminal level on the smaller group. -/
private lemma sum_lastColumnAlgebraicPairing_mul_level
    {E A : Type} [Field E] [CMType E] [WeilData E] [CommRing A]
    {ι : GridNode → Type} [∀ v, Fintype (ι v)] [∀ v, DecidableEq (ι v)]
    (M : Modulus E) (ρ : M.ResidueRing →+* A) (vacuum : ℂ) {m N : ℕ}
    (σ : ∀ j, ι (false, j, j) ⊕ Unit ≃ ι (true, j, j))
    (source target : Bool → ℕ → AutChar E)
    {base twist : ∀ w : FinPlace E, MulChar (ResField w) ℂ}
    {chosen Q : Set (FinPlace E)}
    {sourceWeight targetWeight : Bool → ℕ → NumberField.InfinitePlace E → ℤ}
    (h_chars : HasLastPathCharacterData M source target base twist chosen Q sourceWeight targetWeight)
    {Ψ : GridEdgeTuple M.ResidueRing ι → ℂ}
    (hΨ : IsGridPathDatum
      (gridLevelAndDiagonalGroup (ι := ι) m (fun z ↦ gridNodeResidueLevel ρ (z, 0, m))
        (fun j ↦ blockInlGL (σ j)))
      (gridEdgeResidueCharacter M (gridLiftTamePart base twist)) N (TwoGridPath.last m).edges Ψ)
    {κ : Bool → NumberField.InfinitePlace E → ℕ → ℕ}
    {e : Bool → ℕ → NumberField.InfinitePlace E → ℤ}
    (k : ∀ (z : Bool) (j : ℕ), Kernel (ι (z, j, m)) (ι (z, j + 1, m)) (κ z)
      (e z j) (e z (j + 1)) (gridNodeLevel (ι := ι) M ρ (z, j, m))
      ((stdSpace E (ι (z, j, m))).hom (stdSpace E (ι (z, j + 1, m)))).finitePart)
    (h_action : ∀ z j, (k z j).ω =
      pairWeilFinite (stdSpace E (ι (z, j, m)))
        (stdSpace E (ι (z, j + 1, m))) (source z j) (target z j))
    (φ : ∀ z : Bool, AlgForm (ι (z, 0, m)) (κ z) (e z 0))
    (hφ : ∀ z : Bool, φ z ∈ levelSpace (algFormRep (κ z) (e z 0))
      (gridNodeLevel (ι := ι) M ρ (z, 0, m)))
    (pair : (WeylIndex (ι (false, m, m)) (κ false) → ℂ) →ₗ[ℂ]
      (WeylIndex (ι (true, m, m)) (κ true) → ℂ) →ₗ[ℂ] ℂ)
    (v : Gf E Unit) (u : stdLevel E (ι (false, m, m)))
    (hu : M.reductionGL u ∈ gridNodeResidueLevel (ι := ι) ρ (false, m, m))
    (g : Gf E (ι (false, m, m))) :
    let value (z : Bool) (S : GridEdgeTuple M.ResidueRing ι) :=
      (chain (k z) (fun i ↦ gridEdgeVacuumDatum M vacuum S (rowEdge z i m)) m (φ z)).val
    ∑ S ∈ gridTuplesOn M.ResidueRing ι (TwoGridPath.last m).edges, Ψ S * pair
        (value false S (g * u.val)) (value true S (U.block (σ m) (g * u.val, v))) =
      ∑ S ∈ gridTuplesOn M.ResidueRing ι (TwoGridPath.last m).edges, Ψ S * pair
        (value false S g) (value true S (U.block (σ m) (g, v))) := by
  dsimp only
  -- Reduce the block matrix at the terminal node.
  have h_int := block_mem_stdLevel (σ m) u 1
  have h_red := map_stdLevel_block M.reduction (σ m) u 1
  have h_ker := gridNodeResidueLevel_le_ker (ι := ι) ρ (false, m, m) hu
  have h_level : U.block (σ m) (u.val, 1) ∈ gridNodeLevel (ι := ι) M ρ (true, m, m) := by
    refine ⟨⟨_, h_int⟩, ?_, rfl⟩
    simp_all [Modulus.reductionGL, gridNodeResidueLevel, Units.ext_iff,
      ← submatrix_map, fromBlocks_map]
  let a : ∀ (z : Bool) (j : ℕ), gridNodeLevel (ι := ι) M ρ (z, j, m)
    | false => Pi.mulSingle m ⟨u.val, u, hu, rfl⟩
    | true => Pi.mulSingle m ⟨U.block (σ m) (u.val, 1), h_level⟩
  have ha : (a true m).val = U.block (σ m) ((a false m).val, 1) := by simp [a]
  -- The evaluations of the chains are linear in their tensors of finite data.
  have hβ := tensorChainEvaluation_spec (k false) m (φ false) g
  set β := tensorChainEvaluation (k false) m (φ false) g
  have hβ' := tensorChainEvaluation_spec (k true) m (φ true) (U.block (σ m) (g, v))
  set β' := tensorChainEvaluation (k true) m (φ true) (U.block (σ m) (g, v))
  convert sum_lastColumnPairing_omega_invariant M vacuum
      (fun z j ↦ gridNodeResidueLevel (ι := ι) ρ (z, j, m))
      σ source target h_chars hΨ a ha pair β β' <;>
    simp [a, ← hβ, ← hβ', ← h_action false, ← h_action true, chain_equivariant, hφ, ← map_mul]

end ThetaLift.IsGridPathDatum

namespace ThetaLift.IsGridPathDatum

open Finset Subgroup Pointwise Matrix AutomorphicForm.Rows MatrixAlgebra.Exchange TensorChain

/-- Bound the number of reached pairings in the last-column period. The free
class sums contribute a class count at each internal node and at the lower terminal
node. The tuple count and the order bound on each coefficient give the remaining factors. -/
lemma lastColumnPeriodTermCount_spec
    {E A F : Type} [Field E] [CMType E] [WeilData E] [CommRing A] [NormedField F]
    {ι : GridNode → Type} [∀ v, Fintype (ι v)] [∀ v, DecidableEq (ι v)]
    (M : Modulus E) (ρ : M.ResidueRing →+* A) (vacuum : ℂ) {m N rank : ℕ}
    (σ : ∀ j, ι (false, j, j) ⊕ Unit ≃ ι (true, j, j))
    (source target : Bool → ℕ → AutChar E)
    {base twist : ∀ w : FinPlace E, MulChar (ResField w) ℂ}
    {chosen Q : Set (FinPlace E)}
    {sourceWeight targetWeight : Bool → ℕ → NumberField.InfinitePlace E → ℤ}
    (h_chars : HasLastPathCharacterData M source target base twist chosen Q sourceWeight targetWeight)
    {Ψ : GridEdgeTuple M.ResidueRing ι → ℂ}
    (h_datum : IsGridPathDatum
      (gridLevelAndDiagonalGroup (ι := ι) m (fun z ↦ gridNodeResidueLevel ρ (z, 0, m))
        (fun j ↦ blockInlGL (σ j)))
      (gridEdgeResidueCharacter M (gridLiftTamePart base twist)) N (TwoGridPath.last m).edges Ψ)
    {κ : Bool → NumberField.InfinitePlace E → ℕ → ℕ}
    {e : Bool → ℕ → NumberField.InfinitePlace E → ℤ}
    (k : ∀ (z : Bool) (j : ℕ), Kernel (ι (z, j, m)) (ι (z, j + 1, m)) (κ z)
      (e z j) (e z (j + 1)) (gridNodeLevel (ι := ι) M ρ (z, j, m))
      ((stdSpace E (ι (z, j, m))).hom (stdSpace E (ι (z, j + 1, m)))).finitePart)
    (h_action : ∀ z j, (k z j).ω =
      pairWeilFinite (stdSpace E (ι (z, j, m)))
        (stdSpace E (ι (z, j + 1, m))) (source z j) (target z j))
    (φ : ∀ z : Bool, AlgForm (ι (z, 0, m)) (κ z) (e z 0))
    (h_initial : ∀ z : Bool, φ z ∈ levelSpace (algFormRep (κ z) (e z 0))
      (gridNodeLevel (ι := ι) M ρ (z, 0, m)))
    [Nonempty (ι (false, m, m))]
    {l : NumberField.InfinitePlace E → ι (false, m, m) → ℤ}
    {l' : NumberField.InfinitePlace E → ι (true, m, m) → ℤ}
    (hl : IsHCParam (κ false) (e false m) (-l))
    (hl' : IsHCParam (κ true) (e true m) l')
    (h_interlace : ∀ (w : NumberField.InfinitePlace E) (x : ℤ),
      (#{j : ι (true, m, m) | x < l' w j} - #{i : ι (false, m, m) | x < l w i} : ℤ) ∈ Icc 0 1)
    (h_free : ∀ (z : Bool) (j : ℕ), j ≤ m → ∀ g : Gf E (ι (z, j, m)),
      classAut stdRatPoints (gridNodeLevel (ι := ι) M ρ (z, j, m)) g = ⊥)
    (h_rank : ∀ p : GridNode, p.2 ≤ (m, m) → Fintype.card (ι p) ≤ rank)
    (reached : ∀ (z : Bool) (j : ℕ), Gf E (ι (z, j, m)) →
      (WeylIndex (ι (z, j, m)) (κ z) → ℂ) → Prop)
    {a : ℂ} {B : ℝ} (embedding : ℂ →+* F)
    (h_step : ∀ (S : GridEdgeTuple M.ResidueRing ι) (z : Bool), ∀ j < m,
      ∀ (g : Gf E (ι (z, j, m))) (h : Gf E (ι (z, j + 1, m)))
        (x : WeylIndex (ι (z, j, m)) (κ z) → ℂ), reached z j g x →
        reached z (j + 1) h ((k z j).jetMap
          ((k z j).ω (g, h) (gridEdgeVacuumDatum M vacuum S (rowEdge z j m))) x))
    (h_start : ∀ (z : Bool) (g : Gf E (ι (z, 0, m))), reached z 0 g ((φ z).val g))
    (h_bound : ∀ {g : Gf E (ι (false, m, m))}
      {x : WeylIndex (ι (false, m, m)) (κ false) → ℂ}
      {y : WeylIndex (ι (true, m, m)) (κ true) → ℂ}, reached false m g x →
      reached true m (branchingFlipPoint M (σ m) m g) y →
      ‖embedding (a * branchingPairingBilin (σ m) (κ true) (e true m) hl x y)‖ ≤ B) :
    let L := lastPathPeriodTermCount M.ResidueRing ι m N
    let terminal (S : GridEdgeTuple M.ResidueRing ι) (z : Bool) :=
      chain (k z) (fun j ↦ gridEdgeVacuumDatum M vacuum S (rowEdge z j m)) m (φ z)
    L ≤ N * edgeMatrixCountBound M.ResidueRing rank ^ (2 * m) ∧
      branchingClassPeriod (n := fun z ↦ ι (z, m, m)) (κ := κ) (e := fun z ↦ e z m)
        (gridTuplesOn M.ResidueRing ι (TwoGridPath.last m).edges) Ψ
        (gridNodeLevel (ι := ι) M ρ (false, m, m)) (σ m) hl
        (branchingFlipPoint M (σ m) m) terminal ∈
      (L * ∏ z : Bool, ∏ j ∈ range (m + (!z).toNat),
        Nat.card (StdClasses (gridNodeLevel (ι := ι) M ρ (z, j, m)))) •
        {x : ℂ | ‖embedding (a * x)‖ ≤ B} := by
  let pair := branchingPairingBilin (σ m) (κ true) (e true m) hl
  let W := gridTuplesOn M.ResidueRing ι (TwoGridPath.last m).edges
  let bounded : Set ℂ := {x : ℂ | ‖embedding (a * x)‖ ≤ B}
  let classes (z : Bool) := ∏ j ∈ range m,
    Nat.card (StdClasses (gridNodeLevel (ι := ι) M ρ (z, j, m)))
  let terminal (S : GridEdgeTuple M.ResidueRing ι) (z : Bool) :=
    chain (k z) (fun j ↦ gridEdgeVacuumDatum M vacuum S (rowEdge z j m)) m (φ z)
  let value (z : Bool) (S : GridEdgeTuple M.ResidueRing ι) := (terminal S z).val
  -- Each tuple contributes at most N terms because its coefficient is a sum of roots of unity.
  have h_tuples {g : Gf E (ι (false, m, m))}
      {x : GridEdgeTuple M.ResidueRing ι → (WeylIndex (ι (false, m, m)) (κ false) → ℂ)}
      {y : GridEdgeTuple M.ResidueRing ι → (WeylIndex (ι (true, m, m)) (κ true) → ℂ)}
      (hx : ∀ S ∈ W, reached false m g (x S))
      (hy : ∀ S ∈ W, reached true m (branchingFlipPoint M (σ m) m g) (y S)) :
      ∑ S ∈ W, Ψ S * pair (x S) (y S) ∈ #W • N • bounded := by
    rw [← sum_const]
    refine Set.finsetSum_mem_finsetSum _ _ _ fun S hS ↦ ?_
    have h_pair : ‖embedding (a * pair (x S) (y S))‖ ≤ B := h_bound (hx S hS) (hy S hS)
    have h_zero : 0 ∈ bounded := by simpa [bounded] using (norm_nonneg _).trans h_pair
    refine (h_datum.isSumOfRootsOfUnity S).mul_mem_nsmul h_zero fun c hc ↦ ?_
    have h_norm : ‖embedding c‖ = 1 := (embedding.isOfFinOrder hc).norm_eq_one
    rwa [Set.mem_ofPred_eq, mul_left_comm, map_mul, norm_mul, h_norm, one_mul]
  have h_sum_both_chains (g : Gf E (ι (false, m, m))) :
      ∑ S ∈ W, Ψ S * pair (value false S g) (value true S (branchingFlipPoint M (σ m) m g)) ∈
        classes false • classes true • #W • N • bounded := by
    let point : (z : Bool) → Gf E (ι (z, m, m)) :=
      fun z ↦ z.rec g (branchingFlipPoint M (σ m) m g)
    have h_omega := sum_lastColumnPairing_omega_invariant
      (ι := ι) (m := m)
      (V := WeylIndex (ι (false, m, m)) (κ false) → ℂ)
      (V' := WeylIndex (ι (true, m, m)) (κ true) → ℂ)
      M vacuum (fun z j ↦ gridNodeResidueLevel (ι := ι) ρ (z, j, m))
      σ source target h_chars h_datum
    refine sum_pairing_chain_mem_nsmul
      (k := k) (Φ := fun z S j ↦ gridEdgeVacuumDatum M vacuum S (rowEdge z j m))
      (φ := φ) (c := Ψ) (p := point) (pair := pair) ?_ ?_
      (fun z j hj ↦ h_free z j hj.le) h_initial reached (fun z S _ ↦ h_step S z) h_start ?_
    · intro β u hu β'
      have h_ends : (1 : gridNodeLevel (ι := ι) M ρ (true, m, m)).val =
          U.block (σ m) ((u m).val, 1) := by
        simp [hu, Prod.mk_one_one]
      have h_move := h_omega (Bool.rec u 1) h_ends pair β' β
      simp [pair, Prod.mk_one_one, ← h_action false] at h_move
      exact h_move
    · intro β u hu β'
      have h_ends : (u m).val =
          U.block (σ m) ((1 : gridNodeLevel (ι := ι) M ρ (false, m, m)).val, 1) := by
        simp [hu, Prod.mk_one_one]
      have h_move := h_omega (Bool.rec 1 u) h_ends pair β β'
      simp [pair, Prod.mk_one_one, ← h_action true] at h_move
      exact h_move
    · intro β hβ
      exact h_tuples (hβ false) (hβ true)
  have h_swap : branchingClassPeriod (n := fun z ↦ ι (z, m, m)) (κ := κ) (e := fun z ↦ e z m)
      W Ψ (gridNodeLevel (ι := ι) M ρ (false, m, m)) (σ m) hl
      (branchingFlipPoint M (σ m) m) terminal =
      classIntegral stdRatPoints (gridNodeLevel (ι := ι) M ρ (false, m, m)) fun g ↦
        ∑ S ∈ W, Ψ S * pair (value false S g) (value true S (branchingFlipPoint M (σ m) m g)) := by
    have h_point : branchingFlipPoint M (σ m) m = fun g ↦ U.block (σ m) (g, M.flipScalar Unit ^ m) :=
      rfl
    simp only [h_point, pair, value]
    exact branchingClassPeriod_eq_classIntegral_sum (n := fun z ↦ ι (z, m, m)) (κ := κ) (e := fun z ↦ e z m)
      W Ψ (gridNodeLevel (ι := ι) M ρ (false, m, m)) (σ m) hl hl' h_interlace (M.flipScalar Unit ^ m) terminal
  have h_count : ∏ z : Bool, ∏ j ∈ range (m + (!z).toNat),
      Nat.card (StdClasses (gridNodeLevel (ι := ι) M ρ (z, j, m))) =
        classes true * classes false * Nat.card (StdClasses (gridNodeLevel (ι := ι) M ρ (false, m, m))) := by
    simp [classes, prod_range_succ, mul_assoc]
  have h_tuple_count : W.card ≤ edgeMatrixCountBound M.ResidueRing rank ^ (2 * m) :=
    card_gridTuplesOn_path_le (R := M.ResidueRing) (ι := ι) (TwoGridPath.last m) h_rank
  refine ⟨Nat.mul_le_mul_left N h_tuple_count, ?_⟩
  rw [h_swap, h_count, lastPathPeriodTermCount, mul_nsmul, mul_nsmul, mul_nsmul, mul_nsmul]
  refine classIntegral_mem_nsmul (h_free false m le_rfl) ?_ h_sum_both_chains
  rintro _ ⟨u, hu, rfl⟩ g
  exact sum_lastColumnAlgebraicPairing_mul_level M ρ vacuum σ source target
    h_chars h_datum k h_action φ h_initial pair (M.flipScalar Unit ^ m) u hu g

end ThetaLift.IsGridPathDatum

end
