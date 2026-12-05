module

public import AutomorphicTheory.ThetaLift.Grid.GridPeriodTransfer
public import New.LowerBound.AuxiliaryForms.LastPathPeriods
public import New.AutomorphicForm.Levels.FirstFactorModulus
public import New.NumberTheory.Twists.TrivialTwist
public import New.ThetaLift.Kernels.DefiniteKernelSize -- shake: keep
public import New.AutomorphicForm.FormSpaces.ClassNumberBounds
public import AutomorphicTheory.AutomorphicForm.General.ClassCount
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.BranchingPairingBounds
public import Representations.DiscreteSeries.YoungDiagram.General.ColumnBasis

/-!
# Denominator and norm bounds for the last-path period

The last-path period is a finite sum of branching pairings. Away from the primes
of the twist modulus its denominators are cleared by one explicit product.
For the trivial twist, the number of terms, the class numbers, the norms of the
two chains of lifts and the branching pairing bound control its conjugates.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open GoodTwists

noncomputable section

namespace CyclotomicTower.Parameters

open Matrix NumberField Fintype Finset

/-- The common lift denominator makes the normalized indicator datum of a residue matrix
preserve the (p)-adic gauge. Its two factors clear the finite vacuum and the Schur jet. -/
lemma smul_vacuumDatum_indicator_mem_raises_of_rank_le
    {P : Parameters} {s : ℕ} {n n' : Type}
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {κ : P.Φ s → ℕ → ℕ} {ea eb e : P.Φ s → ℤ} {a b : AutChar (P.E s)}
    {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    {p A depth columnRank rowRank q : ℕ} [Fact p.Prime] [PadicPlace p] [NeZero A]
    {𝔪 : Modulus (P.E s)} (hκ : IsLiftWeight n n' κ eb e)
    (ha : a.HasWeight ea ψ) (hb : b.HasWeight eb ψ')
    (K : Subgroup (Gf (P.E s) n)) (x : Matrix n' n 𝔪.ResidueRing)
    (h_modulus : ((q * A ^ depth : ℕ) : 𝓞 (P.E s)) ∈ 𝔪.ideal) (hp : p.Coprime q)
    (h_source : card n ≤ 2 * columnRank) (h_target : card n' ≤ 2 * columnRank)
    (h_boxes : boxes κ (card n') ≤ depth * rowRank ^ 4) :
    (ThetaLift.liftDenominator A depth (Core.numInfPlaces (P.E s)) columnRank P.d rowRank : ℂ) •
        (P.vacuumScale s ^ card (n' × n) •
          vacuumDatum (stdSpace (P.E s) n) (stdSpace (P.E s) n') 𝔪 (Pi.single x 1)) ∈
      (thetaKernel hκ (1 * P.jetScale s) ha hb K).raises 1 1 1 := by
  have h_dvd : (A ^ depth) ^ (2 * Core.numInfPlaces (P.E s) * card (n' × n)) *
      (A ^ depth * P.d) ^ boxes κ (card n') ∣
      ThetaLift.liftDenominator A depth (Core.numInfPlaces (P.E s)) columnRank P.d rowRank := by
    grw [card_prod, h_boxes, h_target, h_source, ThetaLift.liftDenominator]
  exact P.smul_mem_raises_of_dvd _
    (P.smul_vacuumDatum_mem_standardData h_modulus (by simp [ite_mem, Pi.single_apply]) hp)
    embValRing.one_mem h_dvd

/-- Bound the conjugate norm of a lift from an indicator at the residue level.
Every row length is at most the total number of boxes, which gives a common
Schur growth bound for the jet. -/
lemma sqrt_weylNormSq_vacuumDatum_indicator_le_of_boxes_le
    {P : Parameters} {s : ℕ} {n n' : Type}
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {κ : P.Φ s → ℕ → ℕ} {ea eb e : P.Φ s → ℤ} {a b : AutChar (P.E s)}
    {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    [ha : a.HasWeight ea ψ] [hb : b.HasWeight eb ψ']
    {𝔪 : Modulus (P.E s)} (hκ : IsLiftWeight n n' κ eb e)
    (K : Subgroup (Gf (P.E s) n)) (x : Matrix n' n 𝔪.ResidueRing)
    (σ : ℂ ≃+* ℂ) {L : ℕ} {G : ℝ} (h_boxes : boxes κ (card n') ≤ L)
    (h_size : P.jetSizeBound s n n' 1 1
      (card (P.Φ s × Fin (card n)) *
        ((L : ℝ) / 1 + Real.log L.factorial + L * |Real.log (‖σ 1‖ ^ 2 / P.bigOmega s)|) / 2) ≤ G)
    (g : Gf (P.E s) n) (h : Gf (P.E s) n') (v : WeylIndex n κ → ℂ) :
    let k := thetaKernel hκ (1 * P.jetScale s) ha hb K
    let f := P.vacuumScale s ^ card (n' × n) •
      vacuumDatum (stdSpace (P.E s) n) (stdSpace (P.E s) n') 𝔪 (Pi.single x 1)
    √(weylNormSq (σ ∘ k.jetMap (k.ω (g, h) f) v)) ≤ G * √(weylNormSq (σ ∘ v)) := by
  apply (P.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination (a := a) (b := b)
    (σ := σ) (c := 1) (P.isVacuumCombination_of_isAdmissibleCombination
      (P.isAdmissibleCombination_vacuumDatum_indicator x)) g h 1 hκ v).trans
  let u := Real.log (‖σ 1‖ ^ 2 / P.bigOmega s)
  have h_row (r : P.Φ s × Fin (card n)) :
      diagramWeight (rankAt fun _ : P.Φ s ↦ n') κ (r.1, r.2.val) ≤ L :=
    (Finset.single_le_sum (by simp) (Finset.mem_univ r)).trans
      (hκ.1.sum_diagramWeight_eq_boxes.trans_le h_boxes)
  let w : ℝ := card (P.Φ s × Fin (card n)) *
    ((L : ℝ) / 1 + Real.log L.factorial + L * |u|) / 2
  have h_growth : schurGrowthExponent n n' κ 1 u ≤ w := by
    rw [schurGrowthExponent]
    simp_rw [sum_range, ← sum_prod_type']
    calc
      _ ≤ (∑ _r : P.Φ s × Fin (card n),
          ((L : ℝ) / 1 + Real.log L.factorial + L * |u|)) / 2 := by
          grw [le_abs_self u, h_row]
          simp
      _ = w := by simp only [sum_const, card_univ, nsmul_eq_mul, w]
  have h_jet : P.jetSizeBound s n n' 1 1 (schurGrowthExponent n n' κ 1 u) ≤
      P.jetSizeBound s n n' 1 1 w := by
    unfold Parameters.jetSizeBound
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (add_le_add le_rfl h_growth))
      zero_le_one
  exact mul_le_mul_of_nonneg_right (h_jet.trans h_size) (Real.sqrt_nonneg _)

end CyclotomicTower.Parameters

namespace ThetaLift.IsGridPathDatum

open Real Finset Matrix NumberField Subgroup Pointwise AutomorphicForm.Rows MatrixAlgebra.Exchange TensorChain

/-- Clear the denominators of the two lift chains and of their branching pairing before summing
the reached values over the last column. -/
lemma mul_branchingClassPeriod_mem_embValRing
    {E A : Type} [Field E] [CMType E] [WeilData E] [CommRing A]
    {ι : GridNode → Type} [∀ v, Fintype (ι v)] [∀ v, DecidableEq (ι v)]
    (M : Modulus E) (ρ : M.ResidueRing →+* A) (vacuum : ℂ) {m N rank : ℕ}
    (σ : ∀ j, ι (false, j, j) ⊕ Unit ≃ ι (true, j, j))
    (source target : Bool → ℕ → AutChar E)
    {base twist : ∀ w : FinPlace E, MulChar (ResField w) ℂ}
    {chosen Q : Set (FinPlace E)} (h_places : chosen ∪ Q ⊆ M.places)
    (h_base : ∀ w ∉ chosen, base w = 1) (h_twist : ∀ w ∉ Q, twist w = 1)
    {sourceWeight targetWeight : Bool → ℕ → NumberField.InfinitePlace E → ℤ}
    (h_source : ∀ z j, (source z j).HasWeight (sourceWeight z j) (gridLiftTamePart base twist z j))
    (h_target : ∀ z j, (target z j).HasWeight (targetWeight z j) (gridLiftTamePart base twist z j))
    {Ψ : GridEdgeTuple M.ResidueRing ι → ℂ}
    (hΨ : IsGridPathDatum
      (gridLevelAndDiagonalGroup (ι := ι) m (fun z ↦ gridNodeResidueLevel ρ (z, 0, m))
        (fun j ↦ Exchange.blockInlGL (σ j)))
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
    {p q d modulusScale lineScale : ℕ} [Fact p.Prime] [PadicPlace p]
    (hp : p.Coprime q) (h_modulus : ((q * modulusScale : ℕ) : 𝓞 E) ∈ M.ideal)
    (hα : (lineScale : 𝔸f E) * (WeilData.α (E := E)).val ∈ Ô E)
    (hα_inv : (WeilData.α (E := E))⁻¹.val ∈ Ô E)
    (h_local : ∀ (S : GridEdgeTuple M.ResidueRing ι) (z : Bool) (j : ℕ), j < m →
      (d : ℂ) • gridEdgeVacuumDatum M vacuum S (rowEdge z j m) ∈ (k z j).raises 1 1 1)
    (h_int : ∀ (z : Bool) (g : Gf E (ι (z, 0, m))),
      weylGauge (κ z) (e z 0) g ((φ z).val g) ≤ 1) :
    let pairingDenominator := branchingPairingDenominator (ι (true, m, m))
      (κ true) (e true m) l modulusScale lineScale m
    let denominator := gridPathPeriodDenominator (TwoGridPath.last m) pairingDenominator (fun _ ↦ d)
    let terminal (S : GridEdgeTuple M.ResidueRing ι) (z : Bool) :=
      chain (k z) (fun j ↦ gridEdgeVacuumDatum M vacuum S (rowEdge z j m)) m (φ z)
    denominator * branchingClassPeriod (n := fun z ↦ ι (z, m, m)) (κ := κ) (e := fun z ↦ e z m)
      (gridTuplesOn M.ResidueRing ι (TwoGridPath.last m).edges) Ψ
      (gridNodeLevel (ι := ι) M ρ (false, m, m)) (σ m) hl
      (branchingFlipPoint M (σ m) m) terminal ∈ embValRing := by
  let pairingDenominator := branchingPairingDenominator (ι (true, m, m))
    (κ true) (e true m) l modulusScale lineScale m
  let denominator : ℕ := pairingDenominator * (d ^ m * d ^ m)
  let cleared (z : Bool) (j : ℕ) (g : Gf E (ι (z, j, m)))
      (v : WeylIndex (ι (z, j, m)) (κ z) → ℂ) :=
    weylGauge (κ z) (e z j) g ((d : ℂ) ^ j • v) ≤ 1
  have h_step (S : GridEdgeTuple M.ResidueRing ι) (z : Bool) (j : ℕ) (hj : j < m)
      (g : Gf E (ι (z, j, m))) (h : Gf E (ι (z, j + 1, m)))
      (v : WeylIndex (ι (z, j, m)) (κ z) → ℂ) (hv : cleared z j g v) :
      cleared z (j + 1) h ((k z j).jetMap
        ((k z j).ω (g, h) (gridEdgeVacuumDatum M vacuum S (rowEdge z j m))) v) := by
    have h_raise := h_local S z j hj g h ((d : ℂ) ^ j • v)
    exact le_trans (by simpa [pow_succ, mul_smul] using h_raise) hv
  have h_signs : ((1 : ι (false, m, m) → ℤˣ) ⊕ᵥ (1 : Unit → ℤˣ)) ∘ (σ m).symm =
      (1 : ι (true, m, m) → ℤˣ) := by simp
  have h_branch := branchingPairingMatrix_spec h_signs rfl hl' hl h_interlace
  have h_end {g : Gf E (ι (false, m, m))}
      {x : WeylIndex (ι (false, m, m)) (κ false) → ℂ}
      {y : WeylIndex (ι (true, m, m)) (κ true) → ℂ}
      (hx : cleared false m g x) (hy : cleared true m (branchingFlipPoint M (σ m) m g) y) :
      ‖ιₚ ((denominator : ℂ) * branchingPairingBilin (σ m) (κ true) (e true m) hl x y)‖ ≤ 1 := by
    have h_pair : ‖ιₚ ((pairingDenominator : ℂ) *
        branchingPairingBilin (σ m) (κ true) (e true m) hl
          ((d : ℂ) ^ m • x) ((d : ℂ) ^ m • y))‖ ≤ 1 :=
      h_branch.norm_mul_flipScalar_pairing_le_one M hp h_modulus hα hα_inv m hx hy
    simpa [denominator, mul_assoc] using h_pair
  obtain ⟨-, h_sum⟩ := lastColumnPeriodTermCount_spec
    (ι := ι) (κ := κ) (e := e) M ρ vacuum σ source target ⟨h_places, h_base, h_twist, h_source, h_target⟩
    hΨ k h_action φ hφ hl hl' h_interlace h_free h_rank cleared ιₚ h_step
    (fun z g ↦ by simpa [cleared] using h_int z g) h_end
  let integralMultiples : AddSubgroup ℂ := embValRing.toAddSubgroup.comap
    (AddMonoidHom.mulLeft (denominator : ℂ))
  dsimp only
  rw [gridPathPeriodDenominator_last_const]
  exact integralMultiples.nsmul_subset .rfl h_sum

/-- The common lift denominator clears the indicator vacua of both last-row
chains and the branching denominator clears the terminal pairing. -/
lemma mul_branchingClassPeriod_mem_embValRing_of_vacuumDatum
    {P : Parameters} {tower : ℕ} {A I : Type} [CommRing A]
    [Fintype I] [Nontrivial (InfinitePlace (P.E tower))]
    {ι : GridNode → Type} [∀ v, Fintype (ι v)] [∀ v, DecidableEq (ι v)]
    (M : Modulus (P.E tower)) (ρ : M.ResidueRing →+* A) {m N rank : ℕ}
    (σ : ∀ j, ι (false, j, j) ⊕ Unit ≃ ι (true, j, j))
    (source target : Bool → ℕ → AutChar (P.E tower))
    {base twist : ∀ w : FinPlace (P.E tower), MulChar (ResField w) ℂ}
    {chosen Q : Set (FinPlace (P.E tower))} (h_places : chosen ∪ Q ⊆ M.places)
    (h_base : ∀ w ∉ chosen, base w = 1) (h_twist : ∀ w ∉ Q, twist w = 1)
    {sourceWeight targetWeight : Bool → ℕ → NumberField.InfinitePlace (P.E tower) → ℤ}
    (h_source : ∀ z j, (source z j).HasWeight (sourceWeight z j) (gridLiftTamePart base twist z j))
    (h_target : ∀ z j, (target z j).HasWeight (targetWeight z j) (gridLiftTamePart base twist z j))
    {Ψ : GridEdgeTuple M.ResidueRing ι → ℂ}
    (hΨ : IsGridPathDatum
      (gridLevelAndDiagonalGroup (ι := ι) m (fun z ↦ gridNodeResidueLevel ρ (z, 0, m))
        (fun j ↦ Exchange.blockInlGL (σ j)))
      (gridEdgeResidueCharacter M (gridLiftTamePart base twist)) N (TwoGridPath.last m).edges Ψ)
    {κ : Bool → NumberField.InfinitePlace (P.E tower) → ℕ → ℕ}
    {e : Bool → ℕ → NumberField.InfinitePlace (P.E tower) → ℤ}
    (h_weight : ∀ z j, sourceWeight z j = e z (j + 1))
    (h_lift : ∀ z j, IsLiftWeight (ι (z, j, m)) (ι (z, j + 1, m)) (κ z) (targetWeight z j) (e z j))
    (φ : ∀ z : Bool, AlgForm (ι (z, 0, m)) (κ z) (e z 0))
    (hφ : ∀ z : Bool, φ z ∈ levelSpace (algFormRep (κ z) (e z 0))
      (gridNodeLevel (ι := ι) M ρ (z, 0, m)))
    [Nonempty (ι (false, m, m))]
    {l : NumberField.InfinitePlace (P.E tower) → ι (false, m, m) → ℤ}
    {l' : NumberField.InfinitePlace (P.E tower) → ι (true, m, m) → ℤ}
    (hl : IsHCParam (κ false) (e false m) (-l))
    (hl' : IsHCParam (κ true) (e true m) l')
    (h_interlace : ∀ (w : NumberField.InfinitePlace (P.E tower)) (x : ℤ),
      (#{j : ι (true, m, m) | x < l' w j} - #{i : ι (false, m, m) | x < l w i} : ℤ) ∈ Icc 0 1)
    (w : I → FinPlace (P.E tower)) (hw : w.Injective)
    (h_card : Fintype.card I = Core.numInfPlaces (P.E tower)) {qPlaces : ℕ}
    (h_q : ∀ i, (w i).q = qPlaces)
    (h_size_places : ∀ (z : Bool) (j : ℕ), j ≤ m → (2 * Fintype.card (ι (z, j, m))) ^ 2 < qPlaces)
    (h_chosenLevel : ∀ (z : Bool) (j : ℕ), j ≤ m →
      gridNodeLevel (ι := ι) M ρ (z, j, m) ≤ levelOf w ⊥)
    (h_rank : ∀ p : GridNode, p.2 ≤ (m, m) → Fintype.card (ι p) ≤ rank)
    {p q A₀ depth columnRank rowRank lineScale : ℕ} [Fact p.Prime] [PadicPlace p] [NeZero A₀]
    (hp : p.Coprime q) (h_modulus : ((q * A₀ ^ depth : ℕ) : 𝓞 (P.E tower)) ∈ M.ideal)
    (hα : (lineScale : 𝔸f (P.E tower)) * (WeilData.α (E := P.E tower)).val ∈ Ô (P.E tower))
    (hα_inv : (WeilData.α (E := P.E tower))⁻¹.val ∈ Ô (P.E tower))
    (h_column : ∀ z j, j ≤ m → Fintype.card (ι (z, j, m)) ≤ 2 * columnRank)
    (h_boxes : ∀ z j, j < m → boxes (κ z) (Fintype.card (ι (z, j + 1, m))) ≤ depth * rowRank ^ 4)
    (h_int : ∀ (z : Bool) (g : Gf (P.E tower) (ι (z, 0, m))),
      weylGauge (κ z) (e z 0) g ((φ z).val g) ≤ 1) :
    let d := liftDenominator A₀ depth (Core.numInfPlaces (P.E tower)) columnRank P.d rowRank
    let k (z : Bool) (j : ℕ) := thetaKernel (h_lift z j) (1 * P.jetScale tower)
      (h_weight z j ▸ h_source z j) (h_target z j) (gridNodeLevel (ι := ι) M ρ (z, j, m))
    let pairingDenominator := branchingPairingDenominator (ι (true, m, m))
      (κ true) (e true m) l (A₀ ^ depth) lineScale m
    let denominator := gridPathPeriodDenominator (TwoGridPath.last m) pairingDenominator (fun _ ↦ d)
    let terminal (S : GridEdgeTuple M.ResidueRing ι) (z : Bool) :=
      chain (k z) (fun j ↦ gridEdgeVacuumDatum M (P.vacuumScale tower) S (rowEdge z j m)) m (φ z)
    denominator * branchingClassPeriod (n := fun z ↦ ι (z, m, m)) (κ := κ) (e := fun z ↦ e z m)
      (gridTuplesOn M.ResidueRing ι (TwoGridPath.last m).edges) Ψ
      (gridNodeLevel (ι := ι) M ρ (false, m, m)) (σ m) hl
      (branchingFlipPoint M (σ m) m) terminal ∈ embValRing := by
  intro d k pairingDenominator denominator terminal
  have h_free (z : Bool) (j : ℕ) (hj : j ≤ m) (g : Gf (P.E tower) (ι (z, j, m))) :
      classAut stdRatPoints (gridNodeLevel (ι := ι) M ρ (z, j, m)) g = ⊥ :=
    AutomorphicForm.classAut_eq_bot_of_sq_lt_common_residueCard hw h_card h_q
      (h_size_places z j hj) (h_chosenLevel z j hj) g
  refine mul_branchingClassPeriod_mem_embValRing M ρ (P.vacuumScale tower) σ source target
    h_places h_base h_twist h_source h_target hΨ k (fun _ _ ↦ rfl) φ hφ hl hl'
    h_interlace h_free h_rank hp h_modulus hα hα_inv ?_ h_int
  intro S z j hj
  exact P.smul_vacuumDatum_indicator_mem_raises_of_rank_le
    (columnRank := columnRank) (rowRank := rowRank) (h_lift z j)
    (h_weight z j ▸ h_source z j) (h_target z j) (gridNodeLevel (ι := ι) M ρ (z, j, m))
    (S (rowEdge z j m)) h_modulus hp (h_column z j hj.le)
    (h_column z (j + 1) hj) (h_boxes z j hj)

/-- Count the terms in the last-column period and bound each term by propagating the
edge norm bound and evaluating the terminal branching pairing. -/
lemma norm_branchingClassPeriod_le_of_classCount_le
    {E A : Type} [Field E] [CMType E] [WeilData E] [CommRing A]
    {ι : GridNode → Type} [∀ v, Fintype (ι v)] [∀ v, DecidableEq (ι v)]
    (M : Modulus E) (ρ : M.ResidueRing →+* A) (vacuum : ℂ) {m N rank : ℕ}
    (diag : ∀ j, ι (false, j, j) ⊕ Unit ≃ ι (true, j, j))
    (source target : Bool → ℕ → AutChar E)
    {base twist : ∀ w : FinPlace E, MulChar (ResField w) ℂ}
    {chosen Q : Set (FinPlace E)} (h_places : chosen ∪ Q ⊆ M.places)
    (h_base : ∀ w ∉ chosen, base w = 1) (h_twist : ∀ w ∉ Q, twist w = 1)
    {sourceWeight targetWeight : Bool → ℕ → NumberField.InfinitePlace E → ℤ}
    (h_source : ∀ z j, (source z j).HasWeight (sourceWeight z j) (gridLiftTamePart base twist z j))
    (h_target : ∀ z j, (target z j).HasWeight (targetWeight z j) (gridLiftTamePart base twist z j))
    {Ψ : GridEdgeTuple M.ResidueRing ι → ℂ}
    (hΨ : IsGridPathDatum
      (gridLevelAndDiagonalGroup (ι := ι) m (fun z ↦ gridNodeResidueLevel ρ (z, 0, m))
        (fun j ↦ Exchange.blockInlGL (diag j)))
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
    (σ : ℂ ≃+* ℂ) {B : Bool → ℝ} {G H : ℝ} {boxBound : ℕ}
    (hG : 0 ≤ G) (hH : 0 ≤ H)
    (h_boxes : boxes (κ true) (Fintype.card (ι (true, m, m))) ≤ boxBound)
    (h_class : ∀ z : Bool, ∀ j ≤ m,
      (Nat.card (StdClasses (gridNodeLevel (ι := ι) M ρ (z, j, m))) : ℝ) ≤ H)
    (h_local : ∀ (S : GridEdgeTuple M.ResidueRing ι) (z : Bool), ∀ j < m,
      ∀ (g : Gf E (ι (z, j, m))) (h : Gf E (ι (z, j + 1, m)))
        (x : WeylIndex (ι (z, j, m)) (κ z) → ℂ),
        √(weylNormSq (σ ∘ (k z j).jetMap
          ((k z j).ω (g, h) (gridEdgeVacuumDatum M vacuum S (rowEdge z j m))) x)) ≤
          G * √(weylNormSq (σ ∘ x)))
    (h_init : ∀ (z : Bool) (g : Gf E (ι (z, 0, m))),
      weylNormSq (σ ∘ (φ z).val g) ≤ B z) :
    let terminal (S : GridEdgeTuple M.ResidueRing ι) (z : Bool) :=
      chain (k z) (fun j ↦ gridEdgeVacuumDatum M vacuum S (rowEdge z j m)) m (φ z)
    let terms := N * edgeMatrixCountBound M.ResidueRing rank ^ (2 * m)
    let branchBound : ℕ := (boxBound ^ boxBound) ^ 3
    ‖σ (branchingClassPeriod (n := fun z ↦ ι (z, m, m)) (κ := κ) (e := fun z ↦ e z m)
      (gridTuplesOn M.ResidueRing ι (TwoGridPath.last m).edges) Ψ
      (gridNodeLevel (ι := ι) M ρ (false, m, m)) (diag m) hl
      (branchingFlipPoint M (diag m) m) terminal)‖ ≤
      (terms * (H ^ m * H ^ (m + 1)) * (branchBound * G ^ m * G ^ m)) *
        √(B false) * √(B true) := by
  let reached (z : Bool) (j : ℕ) (v : WeylIndex (ι (z, j, m)) (κ z) → ℂ) :=
    √(weylNormSq (σ ∘ v)) ≤ G ^ j * √(B z)
  have h_step (S : GridEdgeTuple M.ResidueRing ι) (z : Bool) (j : ℕ) (hj : j < m)
      (g : Gf E (ι (z, j, m))) (h : Gf E (ι (z, j + 1, m)))
      (x : WeylIndex (ι (z, j, m)) (κ z) → ℂ) (hx : reached z j x) :
      reached z (j + 1) ((k z j).jetMap
        ((k z j).ω (g, h) (gridEdgeVacuumDatum M vacuum S (rowEdge z j m))) x) := by
    calc
      _ ≤ G * √(weylNormSq (σ ∘ x)) := h_local S z j hj g h x
      _ ≤ G * (G ^ j * √(B z)) := mul_le_mul_of_nonneg_left hx hG
      _ = G ^ (j + 1) * √(B z) := by ring
  let C : ℕ := (boxBound ^ boxBound) ^ 3
  let R : ℝ := C * (G ^ m * √(B false)) * (G ^ m * √(B true))
  have h_signs : ((1 : ι (false, m, m) → ℤˣ) ⊕ᵥ (1 : Unit → ℤˣ)) ∘ (diag m).symm =
      (1 : ι (true, m, m) → ℤˣ) := by simp
  have h_branch := branchingPairingMatrix_spec h_signs rfl hl' hl h_interlace
  let branch := branchingPairingMatrix (diag m) (κ true) (e true m) hl
  have h_end {x : WeylIndex (ι (false, m, m)) (κ false) → ℂ}
      {y : WeylIndex (ι (true, m, m)) (κ true) → ℂ}
      (hx : reached false m x) (hy : reached true m y) :
      ‖σ (1 * branchingPairingBilin (diag m) (κ true) (e true m) hl x y)‖ ≤ R := by
    have hx' : √(weylNormSq (σ ∘ x)) ≤ G ^ m * √(B false) := hx
    have hy' : √(weylNormSq (σ ∘ y)) ≤ G ^ m * √(B true) := hy
    calc
      _ = ‖(σ ∘ x) ⬝ᵥ branch.map (↑) *ᵥ (σ ∘ y)‖ := by
        simp [branch, dotProduct, mulVec]
      _ ≤ _ := h_branch.norm_le _ h_boxes _ _
      _ ≤ R := by grw [hx', hy']
  obtain ⟨hL, h_sum⟩ := lastColumnPeriodTermCount_spec
    (ι := ι) (κ := κ) (e := e) M ρ vacuum diag source target ⟨h_places, h_base, h_twist, h_source, h_target⟩
    hΨ k h_action φ hφ hl hl' h_interlace h_free h_rank (fun z j _ ↦ reached z j)
    (a := 1) (B := R) σ.toRingHom h_step
    (fun z g ↦ by simpa [reached] using Real.sqrt_le_sqrt (h_init z g)) h_end
  let L := lastPathPeriodTermCount M.ResidueRing ι m N
  let n : ℕ := L * ∏ z : Bool, ∏ j ∈ range (m + (!z).toNat),
    Nat.card (StdClasses (gridNodeLevel (ι := ι) M ρ (z, j, m)))
  have h_prod (z : Bool) (k : ℕ) (hk : k ≤ m + 1) :
      ∏ j ∈ range k, (Nat.card (StdClasses (gridNodeLevel (ι := ι) M ρ (z, j, m))) : ℝ) ≤ H ^ k := by
    calc
      _ ≤ ∏ _j ∈ range k, H := Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _)
        (fun j hj ↦ h_class z j (by have := Finset.mem_range.mp hj; omega))
      _ = H ^ k := by rw [prod_const, card_range]
  have hn_le : (n : ℝ) ≤ (↑(N * edgeMatrixCountBound M.ResidueRing rank ^ (2 * m)) : ℝ) *
      (H ^ m * H ^ (m + 1)) := by
    have h_tuple : (L : ℝ) ≤ (↑(N * edgeMatrixCountBound M.ResidueRing rank ^ (2 * m)) : ℝ) :=
      Nat.cast_le.mpr hL
    calc
      _ ≤ L * (H ^ m * H ^ (m + 1)) := by
        grw [← h_prod true m (by simp), ← h_prod false (m + 1) le_rfl]
        simp [n, -Nat.card_eq_fintype_card]
      _ ≤ _ := by gcongr
  obtain ⟨a, ha, ha_sum⟩ := Set.mem_nsmul_iff_sum.1 h_sum
  dsimp only
  calc
    _ = ‖∑ i, σ (a i)‖ := by rw [← ha_sum, map_sum]
    _ ≤ n * R := by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
        norm_sum_le_of_le (univ : Finset (Fin n)) (fun i _ ↦
          (by simpa using ha i : ‖σ (a i)‖ ≤ R))
    _ = n * (C * G ^ m * G ^ m) * √(B false) * √(B true) := by ring
    _ ≤ _ := by grw [hn_le]

/-- The short-basis class count, normalized indicator vacua and terminal branching
pairing bound the conjugate norm of the last-row class period. -/
lemma norm_branchingClassPeriod_le_of_vacuumDatum
    {P : Parameters} {tower : ℕ} {A I : Type} [CommRing A]
    [Fintype I] [Nontrivial (InfinitePlace (P.E tower))]
    {ι : GridNode → Type} [∀ v, Fintype (ι v)] [∀ v, DecidableEq (ι v)]
    (M : Modulus (P.E tower)) (ρ : M.ResidueRing →+* A) {m N rank : ℕ}
    (diag : ∀ j, ι (false, j, j) ⊕ Unit ≃ ι (true, j, j))
    (source target : Bool → ℕ → AutChar (P.E tower))
    {base twist : ∀ w : FinPlace (P.E tower), MulChar (ResField w) ℂ}
    {chosen Q : Set (FinPlace (P.E tower))} (h_places : chosen ∪ Q ⊆ M.places)
    (h_base : ∀ w ∉ chosen, base w = 1) (h_twist : ∀ w ∉ Q, twist w = 1)
    {sourceWeight targetWeight : Bool → ℕ → NumberField.InfinitePlace (P.E tower) → ℤ}
    (h_source : ∀ z j, (source z j).HasWeight (sourceWeight z j) (gridLiftTamePart base twist z j))
    (h_target : ∀ z j, (target z j).HasWeight (targetWeight z j) (gridLiftTamePart base twist z j))
    {Ψ : GridEdgeTuple M.ResidueRing ι → ℂ}
    (hΨ : IsGridPathDatum
      (gridLevelAndDiagonalGroup (ι := ι) m (fun z ↦ gridNodeResidueLevel ρ (z, 0, m))
        (fun j ↦ Exchange.blockInlGL (diag j)))
      (gridEdgeResidueCharacter M (gridLiftTamePart base twist)) N (TwoGridPath.last m).edges Ψ)
    {κ : Bool → NumberField.InfinitePlace (P.E tower) → ℕ → ℕ}
    {e : Bool → ℕ → NumberField.InfinitePlace (P.E tower) → ℤ}
    (h_weight : ∀ z j, sourceWeight z j = e z (j + 1))
    (h_lift : ∀ z j, IsLiftWeight (ι (z, j, m)) (ι (z, j + 1, m)) (κ z) (targetWeight z j) (e z j))
    (φ : ∀ z : Bool, AlgForm (ι (z, 0, m)) (κ z) (e z 0))
    (hφ : ∀ z : Bool, φ z ∈ levelSpace (algFormRep (κ z) (e z 0))
      (gridNodeLevel (ι := ι) M ρ (z, 0, m)))
    [Nonempty (ι (false, m, m))]
    {l : NumberField.InfinitePlace (P.E tower) → ι (false, m, m) → ℤ}
    {l' : NumberField.InfinitePlace (P.E tower) → ι (true, m, m) → ℤ}
    (hl : IsHCParam (κ false) (e false m) (-l))
    (hl' : IsHCParam (κ true) (e true m) l')
    (h_interlace : ∀ (w : NumberField.InfinitePlace (P.E tower)) (x : ℤ),
      (#{j : ι (true, m, m) | x < l' w j} - #{i : ι (false, m, m) | x < l w i} : ℤ) ∈ Icc 0 1)
    (w : I → FinPlace (P.E tower)) (hw : w.Injective)
    (h_card : Fintype.card I = Core.numInfPlaces (P.E tower)) {q : ℕ}
    (h_q : ∀ i, (w i).q = q)
    (h_size_places : ∀ (z : Bool) (j : ℕ), j ≤ m → (2 * Fintype.card (ι (z, j, m))) ^ 2 < q)
    (h_chosenLevel : ∀ (z : Bool) (j : ℕ), j ≤ m →
      gridNodeLevel (ι := ι) M ρ (z, j, m) ≤ levelOf w ⊥)
    (h_rank : ∀ p : GridNode, p.2 ≤ (m, m) → Fintype.card (ι p) ≤ rank)
    (σ : ℂ ≃+* ℂ) {B : Bool → ℝ} {G H : ℝ} {boxBound : ℕ}
    (hG : 0 ≤ G) (hH : 0 ≤ H)
    (h_terminal : boxes (κ true) (Fintype.card (ι (true, m, m))) ≤ boxBound)
    (indexBound : ℕ) [NeZero indexBound]
    (h_level : (indexBound : RingOfIntegers (P.E tower)) ∈ M.ideal)
    {d : ℕ} [NeZero d] (hd : (d : RingOfIntegers (P.E tower)) ∈ differentIdeal ℤ (RingOfIntegers (P.E tower)))
    {B₀ B₁ : ℝ}
    (h_basis : let f := Core.numInfPlaces (P.E tower)
      let c : ℕ := 1 + 2 * (6 * d * (f * rank) ^ 2) ^ 3
      (4 * f * rank ^ 2 : ℕ) * Real.log c ≤ B₀)
    (h_index : (2 * Core.numInfPlaces (P.E tower) * rank ^ 2 : ℕ) ≤ B₁)
    (h_count : Real.exp (B₀ + B₁ * Real.log indexBound) ≤ H)
    (h_boxes : ∀ z j, j < m → boxes (κ z) (Fintype.card (ι (z, j + 1, m))) ≤ boxBound)
    (h_size : ∀ z j, j < m →
      P.jetSizeBound tower (ι (z, j, m)) (ι (z, j + 1, m)) 1 1
        (Fintype.card (P.Φ tower × Fin (Fintype.card (ι (z, j, m)))) *
          ((boxBound : ℝ) / 1 + Real.log boxBound.factorial +
            boxBound * |Real.log (‖σ 1‖ ^ 2 / P.bigOmega tower)|) / 2) ≤ G)
    (h_init : ∀ (z : Bool) (g : Gf (P.E tower) (ι (z, 0, m))),
      weylNormSq (σ ∘ (φ z).val g) ≤ B z) :
    let k (z : Bool) (j : ℕ) := thetaKernel (h_lift z j) (1 * P.jetScale tower)
      (h_weight z j ▸ h_source z j) (h_target z j) (gridNodeLevel (ι := ι) M ρ (z, j, m))
    let terminal (S : GridEdgeTuple M.ResidueRing ι) (z : Bool) :=
      chain (k z) (fun j ↦ gridEdgeVacuumDatum M (P.vacuumScale tower) S (rowEdge z j m)) m (φ z)
    let terms := N * edgeMatrixCountBound M.ResidueRing rank ^ (2 * m)
    let branchBound : ℕ := (boxBound ^ boxBound) ^ 3
    ‖σ (branchingClassPeriod (n := fun z ↦ ι (z, m, m)) (κ := κ) (e := fun z ↦ e z m)
      (gridTuplesOn M.ResidueRing ι (TwoGridPath.last m).edges) Ψ
      (gridNodeLevel (ι := ι) M ρ (false, m, m)) (diag m) hl
      (branchingFlipPoint M (diag m) m) terminal)‖ ≤
      (terms * (H ^ m * H ^ (m + 1)) * (branchBound * G ^ m * G ^ m)) *
        √(B false) * √(B true) := by
  intro k terminal terms branchBound
  have h_free (z : Bool) (j : ℕ) (hj : j ≤ m) (g : Gf (P.E tower) (ι (z, j, m))) :
      classAut stdRatPoints (gridNodeLevel (ι := ι) M ρ (z, j, m)) g = ⊥ :=
    AutomorphicForm.classAut_eq_bot_of_sq_lt_common_residueCard hw h_card h_q
      (h_size_places z j hj) (h_chosenLevel z j hj) g
  have h_class (z : Bool) (j : ℕ) (hj : j ≤ m) :
      (Nat.card (StdClasses (gridNodeLevel (ι := ι) M ρ (z, j, m))) : ℝ) ≤ H := by
    have hK : principalLevel (ι (z, j, m)) (indexBound : RingOfIntegers (P.E tower)) ≤
        gridNodeLevel (ι := ι) M ρ (z, j, m) := by
      unfold gridNodeLevel
      exact Modulus.principalLevel_le_levelOfSubgroup h_level
    exact (UnitaryGroups.Space.card_stdClasses_le_exp_add_log_of_shortBasis
      hd indexBound rank (h_rank (z, j, m) ⟨hj, le_rfl⟩) hK h_basis h_index).trans h_count
  refine norm_branchingClassPeriod_le_of_classCount_le M ρ (P.vacuumScale tower) diag source target
    h_places h_base h_twist h_source h_target hΨ k (fun _ _ ↦ rfl) φ hφ hl hl'
    h_interlace h_free h_rank σ hG hH h_terminal h_class ?_ h_init
  intro S z j hj g h x
  exact P.sqrt_weylNormSq_vacuumDatum_indicator_le_of_boxes_le
    (ha := h_weight z j ▸ h_source z j) (hb := h_target z j)
    (h_lift z j) (gridNodeLevel (ι := ι) M ρ (z, j, m)) (S (rowEdge z j m))
    σ (h_boxes z j hj) (h_size z j hj) g h x

end ThetaLift.IsGridPathDatum

end
