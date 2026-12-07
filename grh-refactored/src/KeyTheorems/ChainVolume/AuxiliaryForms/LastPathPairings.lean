module

public import KeyTheorems.ChainVolume.AuxiliaryForms.RowChainBranchingPairings
public import KeyTheorems.ChainVolume.AuxiliaryForms.GridLevelFactors
public import KeyTheorems.ChainVolume.AuxiliaryForms.LastPathData
public import KeyTheorems.ChainVolume.GridPaths.PathData
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.BranchingPairingBounds
public import AutomorphicTheory.ThetaLift.Grid.EdgeVacuumData
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.DefiniteThetaLift
public import AutomorphicTheory.ThetaLift.Chains.LiftChains
public import Representations.FiniteGL.FiniteRingCounts
import all KeyTheorems.ChainVolume.AuxiliaryForms.RowChainBranchingPairings

/-!
# Pairing the forms on the last grid path

Analytic lifts on the two terminal rows agree with algebraic chains at their vacuum data.
The resulting branching period is normalized using the reference residue level.

## Relation to the literature

Source: undetermined.
-/

open LinearMap

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil ThetaLift Weil

@[expose] public section


open Exchange

open Rows

noncomputable section

namespace ThetaLift

open NumberField MatrixAlgebra Fintype

/-- Compare the analytic chain with the algebraic chain after normalizing each finite
vacuum datum. The ratio of the terminal and initial level indices telescopes. -/
private lemma compUpTo_eq_ofAlgForm_smul_chain
    {E R : Type} [Field E] [CMType E] [CommRing R]
    {n S : ℕ → Type} [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]
    [∀ j, AddCommGroup (S j)] [∀ j, Module ℂ (S j)]
    {s : ∀ j, n j → ℤˣ} (forms : ℕ → Type)
    [∀ j, AddCommGroup (forms j)] [∀ j, Module ℂ (forms j)]
    (evaluate : ∀ j, forms j → G E (s j) → ℂ)
    {κ : InfinitePlace E → ℕ → ℕ} {e : ℕ → InfinitePlace E → ℤ}
    {l : ∀ j, InfinitePlace E → n j → ℤ}
    (K : ∀ j, Subgroup (Gf E (n j))) [∀ j, IsLevel (K j)]
    (ref : ∀ j, Subgroup (GL (n j) R))
    (k : ∀ j, Kernel (n j) (n (j + 1)) κ (e j) (e (j + 1)) (K j) (S j))
    (vacuum : ℂ) (h_vacuum : vacuum ≠ 0) (coeff : ℕ → ℂ)
    (f : ∀ j, S j)
    (L : ∀ j, forms j →ₗ[ℂ] forms (j + 1))
    {m : ℕ}
    (h_index : ∀ j, j + 1 ≤ m → stdLevelIndex (K (j + 1)) = (ref (j + 1)).index)
    (h_edge : ∀ j < m, ∀ (y : forms j)
      (φ : AlgForm (n j) κ (e j)), evaluate j y = ofAlgForm (l j) (s j) φ →
      evaluate (j + 1) (L j y) = (coeff j / stdLevelIndex (K j)) •
        ofAlgForm (l (j + 1)) (s (j + 1)) ((k j).lift (f j) φ))
    (y : forms 0) (φ₀ : AlgForm (n 0) κ (e 0))
    (h_start : evaluate 0 y = ofAlgForm (l 0) (s 0) φ₀) {j : ℕ} (hj : j ≤ m) :
    evaluate j (compUpTo L j y) =
      ofAlgForm (l j) (s j)
        ((lastPathLiftCoeff n vacuum coeff ref j * stdLevelIndex (K j) / stdLevelIndex (K 0)) •
          chain k (fun i ↦ edgeVacuumScale vacuum (n i) (n (i + 1)) • f i) j
            φ₀) := by
  let index (i : ℕ) : ℂ := stdLevelIndex (K i)
  have h_nonzero (i : ℕ) : index i ≠ 0 :=
    Nat.cast_ne_zero.2 (isCompact_stdLevel.relIndex_ne_zero (inferInstance : IsLevel (K i)).isOpen)
  induction j with
  | zero =>
    have h_index_zero : (stdLevelIndex (K 0) : ℂ) ≠ 0 := h_nonzero 0
    simpa [lastPathLiftCoeff, chain, compUpTo_zero_apply, h_index_zero] using h_start
  | succ j ih =>
    let c (i : ℕ) := lastPathLiftCoeff n vacuum coeff ref i * index i / index 0
    let scale := edgeVacuumScale vacuum (n j) (n (j + 1))
    let value := chain k (fun i ↦ edgeVacuumScale vacuum (n i) (n (i + 1)) • f i) j
      φ₀
    have h_previous : evaluate j (compUpTo L j y) = ofAlgForm (l j) (s j) (c j • value) :=
      ih (Nat.le_of_succ_le hj)
    have h_scale : scale ≠ 0 := pow_ne_zero _ h_vacuum
    have h_same : index (j + 1) = ((ref (j + 1)).index : ℂ) :=
      congrArg Nat.cast (h_index j hj)
    have h_c : coeff j / index j * c j = c (j + 1) * scale := by
      simp only [c, lastPathLiftCoeff, ← h_same]
      field_simp [h_nonzero, h_scale, scale]
      rfl
    rw [compUpTo_succ_apply]
    refine (h_edge j hj (compUpTo L j y) (c j • value) h_previous).trans ?_
    have h_value : chain k (fun i ↦ edgeVacuumScale vacuum (n i) (n (i + 1)) • f i)
        (j + 1) φ₀ = scale • (k j).lift (f j) value := by
      simp only [chain, compUpTo_succ_apply, value, scale, map_smul, LinearMap.smul_apply]
    rw [h_value, map_smul, map_smul, smul_smul, h_c, smul_smul, map_smul]

end ThetaLift

namespace ThetaLift.GridPath

open Matrix MatrixAlgebra

/-- Along a row, the form map composes only the rightward maps of that row. -/
private lemma row_formMap_eq_compUpTo
    {E R : Type} [Field E] [CMType E] {ι : GridNode → Type}
    [∀ p, Fintype (ι p)] [∀ p, DecidableEq (ι p)]
    {sign : ∀ z i j, ι (z, i, j) → ℤˣ}
    (m j : ℕ) (S : GridEdgeTuple R ι) (z : Bool)
    (V : ∀ i j, Space E (ι (z, i, j)) (sign z i j))
    (κ : ∀ i j, GInf E (sign z i j) → ℂ)
    (down : ∀ i j, Matrix (ι (z, i, j + 1)) (ι (z, i, j)) R →
      (V i (j + 1)).Form (κ i (j + 1)) →ₗ[ℂ] (V i j).Form (κ i j))
    (right : ∀ i j, Matrix (ι (z, i + 1, j)) (ι (z, i, j)) R →
      (V i j).Form (κ i j) →ₗ[ℂ] (V (i + 1) j).Form (κ (i + 1) j)) :
    (GridPath.row m j).formMap S z V κ down right =
      compUpTo (fun i ↦ right i m (S (rowEdge z i m))) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [GridPath.formMap] at ih ⊢
    simp only [GridPath.row, gridPathFormMap, compUpTo, ih]

/-- The row form map composes precisely the lifts indexed by the matrices on that row. -/
lemma row_formMap_eq_compUpToWithMatrices
    {E R : Type} [Field E] [CMType E] [CommRing R] {ι : GridNode → Type}
    [∀ p, Fintype (ι p)] [∀ p, DecidableEq (ι p)]
    {sign : ∀ z i j, ι (z, i, j) → ℤˣ}
    (m j : ℕ) (S : GridEdgeTuple R ι) (z : Bool)
    (V : ∀ i j, Space E (ι (z, i, j)) (sign z i j))
    (k : ∀ i j, GInf E (sign z i j) → ℂ)
    (down : ∀ i j, Matrix (ι (z, i, j + 1)) (ι (z, i, j)) R →
      (V i (j + 1)).Form (k i (j + 1)) →ₗ[ℂ] (V i j).Form (k i j))
    (right : ∀ i j, Matrix (ι (z, i + 1, j)) (ι (z, i, j)) R →
      (V i j).Form (k i j) →ₗ[ℂ] (V (i + 1) j).Form (k (i + 1) j)) :
  (GridPath.row m j).formMap S z V k down right =
    compUpToWithMatrices (n := fun i ↦ ι (z, i, m))
      (F := fun i ↦ (V i m).Form (k i m)) (fun i ↦ right i m)
      (fun i : ↥(Finset.Ico 0 j) ↦ S (rowEdge z i.val m)) := by
  rw [row_formMap_eq_compUpTo]
  exact (compUpToWithMatrices_eq_compUpTo (n := fun i ↦ ι (z, i, m))
    (F := fun i ↦ (V i m).Form (k i m)) (m := j) (fun i ↦ right i m)
    (fun i ↦ S (rowEdge z i m))).symm

open NumberField in
/-- Compare the row form map with the algebraic chain. The indices at positive
row stages depend only on the common target modulus. -/
lemma row_formMap_eq_ofAlgForm_smul_chain
    {E : Type} [Field E] [CMType E] {ι : GridNode → Type}
    [∀ p, Fintype (ι p)] [∀ p, DecidableEq (ι p)]
    {sign : ∀ z i j, ι (z, i, j) → ℤˣ}
    {M M₀ T : Modulus E} (h : M.ideal ≤ T.ideal) (h₀ : M₀.ideal ≤ T.ideal)
    (m j : ℕ) (S : GridEdgeTuple M.ResidueRing ι) (z : Bool)
    (V : ∀ i j, Space E (ι (z, i, j)) (sign z i j))
    (k : ∀ i j, GInf E (sign z i j) → ℂ)
    (down : ∀ i j, Matrix (ι (z, i, j + 1)) (ι (z, i, j)) M.ResidueRing →
      (V i (j + 1)).Form (k i (j + 1)) →ₗ[ℂ] (V i j).Form (k i j))
    (right : ∀ i j, Matrix (ι (z, i + 1, j)) (ι (z, i, j)) M.ResidueRing →
      (V i j).Form (k i j) →ₗ[ℂ] (V (i + 1) j).Form (k (i + 1) j))
    {κ : InfinitePlace E → ℕ → ℕ} {e : ℕ → InfinitePlace E → ℤ}
    {l : ∀ i, InfinitePlace E → ι (z, i, m) → ℤ}
    {F : ℕ → Type} [∀ i, AddCommGroup (F i)] [∀ i, Module ℂ (F i)]
    (kernel : ∀ i, Kernel (ι (z, i, m)) (ι (z, i + 1, m)) κ (e i) (e (i + 1))
      (gridNodeLevel (ι := ι) M (Ideal.Quotient.factor h) (z, i, m)) (F i))
    (vacuum : ℂ) (h_vacuum : vacuum ≠ 0) (coeff : ℕ → ℂ) (f : ∀ i, F i)
    (h_edge : ∀ i < j, ∀ (y : (V i m).Form (k i m)) (ψ : AlgForm (ι (z, i, m)) κ (e i)),
      y.val = ofAlgForm (l i) (sign z i m) ψ →
      (right i m (S (rowEdge z i m)) y).val =
        (coeff i / stdLevelIndex (gridNodeLevel (ι := ι) M (Ideal.Quotient.factor h) (z, i, m))) •
          ofAlgForm (l (i + 1)) (sign z (i + 1) m) ((kernel i).lift (f i) ψ))
    (y : (V 0 m).Form (k 0 m)) (ψ : AlgForm (ι (z, 0, m)) κ (e 0))
    (h_start : y.val = ofAlgForm (l 0) (sign z 0 m) ψ) :
    let ref (i : ℕ) := gridNodeResidueLevel (ι := ι) (Ideal.Quotient.factor h₀) (z, i, m)
    ((GridPath.row m j).formMap S z V k down right y).val =
      ofAlgForm (l j) (sign z j m)
        ((lastPathLiftCoeff (fun i ↦ ι (z, i, m)) vacuum coeff ref j *
            gridNodeResidueLevelIndex (ι := ι) (Ideal.Quotient.factor h) (z, j, m) /
            gridNodeResidueLevelIndex (ι := ι) (Ideal.Quotient.factor h) (z, 0, m)) •
          chain kernel (fun i ↦ edgeVacuumScale vacuum (ι (z, i, m)) (ι (z, i + 1, m)) • f i) j ψ) := by
  intro ref
  have h_index (i : ℕ) :
      stdLevelIndex (gridNodeLevel (ι := ι) M (Ideal.Quotient.factor h) (z, i + 1, m)) =
        (ref (i + 1)).index :=
    Modulus.stdLevelIndex_levelOfSubgroup.trans
      (index_gridNodeResidueLevel_eq_of_same_target (ι := ι) h h₀ (.inr i.succ_ne_zero))
  have h_value := compUpTo_eq_ofAlgForm_smul_chain
    (E := E) (n := fun i ↦ ι (z, i, m)) (κ := κ) (e := e) (l := l) (s := fun i ↦ sign z i m)
    (fun i ↦ (V i m).Form (k i m)) (fun _ y ↦ y.val)
    (fun i ↦ gridNodeLevel (ι := ι) M (Ideal.Quotient.factor h) (z, i, m)) ref kernel
    vacuum h_vacuum coeff f (fun i ↦ right i m (S (rowEdge z i m)))
    (fun i _ ↦ h_index i) h_edge y ψ h_start le_rfl
  rw [row_formMap_eq_compUpTo]
  simpa only [gridNodeLevel, Modulus.stdLevelIndex_levelOfSubgroup] using h_value

end ThetaLift.GridPath


namespace ThetaLift

open NumberField Space Matrix Fintype


section Chain

variable {E R : Type} [Field E] [CMType E] [WeilData E] [CommRing R]
    {n : ℕ → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    {s : ∀ i, n i → ℤˣ} (V : ∀ i, Space E (n i) (s i))
    (k : ∀ i, GInf E (s i) → ℂ) (M : Modulus E)
    (α : ℕ → (N : Type) → [Fintype N] → AutChar E)
    {κ : InfinitePlace E → ℕ → ℕ} {e weight : ℕ → InfinitePlace E → ℤ}
    {l : ∀ i, InfinitePlace E → n i → ℤ}
    {ψa ψb : ℕ → (w : FinPlace E) → MulChar (ResField w) ℂ}
    (ha : ∀ i, (α i (n i)).HasWeight (e (i + 1)) (ψa i))
    (hb : ∀ i, (α i (n (i + 1))).HasWeight (weight i) (ψb i))
    (h_lift : ∀ i, IsLiftWeight (n i) (n (i + 1)) κ (weight i) (e i))
    (K : ∀ i, Subgroup (Gf E (n i))) [∀ i, IsLevel (K i)]
    (vacuum scale : ℂ)

local notation "harmonic" i =>
  jointHarmonic (e (i + 1)) (weight i) (l i) (l (i + 1)) (s i) (s (i + 1))

local notation "advance" =>
  (fun (i : ℕ) (Y : Matrix (n (i + 1)) (n i) M.ResidueRing) ↦
    modLift (V i) (V (i + 1)) (α i) (harmonic i) (Pi.single Y 1) (k i) (k (i + 1)))

local notation "vacuumStep" =>
  (fun (i : ℕ) (Y : Matrix (n (i + 1)) (n i) M.ResidueRing) ↦
    Kernel.lift (thetaKernel (h_lift i) scale (ha i) (hb i) (K i))
      (edgeVacuumScale vacuum (n i) (n (i + 1)) •
        vacuumDatum (stdSpace E (n i)) (stdSpace E (n (i + 1))) M (Pi.single Y 1)))

/-- Compose the analytic lifts with finite point data and compare them with the algebraic
lifts of the corresponding vacuum data. The normalization uses the two endpoint indices. -/
lemma compUpToWithMatrices_eq_ofAlgForm_smul_chain_of_vacuumDatum
    (ref : ∀ i, Subgroup (GL (n i) R)) {m : ℕ}
    (X : (i : ↥(Finset.Ico 0 m)) → Matrix (n (i.val + 1)) (n i.val) M.ResidueRing)
    (h_vacuum : vacuum ≠ 0) (h_scale : scale ≠ 0)
    (h_std : ∀ i, (V i).IsStd)
    (h_param : ∀ i ≤ m, IsHCParam κ (e i) (l i))
    (h_index : ∀ i, i + 1 ≤ m → stdLevelIndex (K (i + 1)) = (ref (i + 1)).index)
    (h_arrow : ∀ i : ↥(Finset.Ico 0 m), IsArrow
      (pairThetaKer (V i.val) (V (i.val + 1)) (α i.val (n i.val)) (α i.val (n (i.val + 1))))
      (k i.val) (k (i.val + 1))
      (modDatum (V i.val) (V (i.val + 1)) M (Pi.single (X i) 1)
        (Fock.polyVector (realSigns E (homSigns (s i.val) (s (i.val + 1)))) (harmonic i.val))))
    (y : (V 0).Form (k 0)) (φ : AlgForm (n 0) κ (e 0))
    (h_start : y.val = ofAlgForm (l 0) (s 0) φ) :
  (compUpToWithMatrices advance X y).val =
    ofAlgForm (l m) (s m)
      ((lastPathLiftCoeff n vacuum
          (fun i ↦ harmonicThetaLiftCoeff κ (e (i + 1)) (weight i) (l i) (l (i + 1)) scale) ref m *
        stdLevelIndex (K m) / stdLevelIndex (K 0)) •
        compUpToWithMatrices vacuumStep X φ) := by
  let entry (i : ℕ) : Matrix (n (i + 1)) (n i) M.ResidueRing :=
    if hi : i ∈ Finset.Ico 0 m then X ⟨i, hi⟩ else 0
  let kernel (i : ℕ) := thetaKernel (h_lift i) scale (ha i) (hb i) (K i)
  let datum (i : ℕ) := vacuumDatum (stdSpace E (n i)) (stdSpace E (n (i + 1))) M
    (Pi.single (entry i) 1)
  let coeff (i : ℕ) := harmonicThetaLiftCoeff κ (e (i + 1)) (weight i) (l i) (l (i + 1)) scale
  have h_edge (i : ℕ) (hi : i < m) (F : (V i).Form (k i)) (ψ : AlgForm (n i) κ (e i))
      (hF : F.val = ofAlgForm (l i) (s i) ψ) :
      (advance i (entry i) F).val =
        (coeff i / stdLevelIndex (K i)) • ofAlgForm (l (i + 1)) (s (i + 1))
          ((kernel i).lift (datum i) ψ) := by
    have hmem : i ∈ Finset.Ico 0 m := Finset.mem_Ico.mpr ⟨Nat.zero_le i, hi⟩
    simp only [datum, entry, dite_eq_left hmem]
    refine (h_arrow ⟨i, hmem⟩).coe_formLift F |>.trans ?_
    rw [hF]
    exact lift_modDatum_ofAlgForm_eq_smul_of_isStd (h_std i) (h_std (i + 1))
      (h_param i hi.le) (h_param (i + 1) hi) (h_lift i) h_scale (ha i) (hb i)
      (K i) M (Pi.single (X ⟨i, hmem⟩) 1) ψ
  exact compUpTo_eq_ofAlgForm_smul_chain
    (E := E) (n := n) (κ := κ) (e := e) (l := l) (s := s)
    (fun i ↦ (V i).Form (k i)) (fun _ F ↦ F.val) K ref kernel vacuum h_vacuum
    coeff datum (fun i ↦ advance i (entry i)) h_index h_edge y φ h_start le_rfl

end Chain

open ThetaLift.Exchange in
/-- The analytic path along the last row agrees with the algebraic chain of
normalized indicator vacua, with the ratio of the endpoint level indices. -/
lemma GridPath.row_formMap_eq_ofAlgForm_smul_chain_of_vacuumDatum
    {E : Type} [Field E] [CMType E] [WeilData E] {ι : GridNode → Type}
    [∀ p, Fintype (ι p)] [∀ p, DecidableEq (ι p)]
    {sign : ∀ z i j, ι (z, i, j) → ℤˣ}
    {M M₀ T : Modulus E} (h : M.ideal ≤ T.ideal) (h₀ : M₀.ideal ≤ T.ideal)
    (m j : ℕ) (S : GridEdgeTuple M.ResidueRing ι) (z : Bool)
    (V : ∀ i j, Space E (ι (z, i, j)) (sign z i j))
    (k : ∀ i j, GInf E (sign z i j) → ℂ)
    (down : ∀ i j, Matrix (ι (z, i, j + 1)) (ι (z, i, j)) M.ResidueRing →
      (V i (j + 1)).Form (k i (j + 1)) →ₗ[ℂ] (V i j).Form (k i j))
    (α : ℕ → ℕ → (N : Type) → [Fintype N] → AutChar E)
    (poly : ∀ i j, MvPolynomial (InfinitePlace E × ι (z, i + 1, j) × ι (z, i, j)) ℂ)
    {κ : InfinitePlace E → ℕ → ℕ} {e : ℕ → InfinitePlace E → ℤ}
    {l : ∀ i, InfinitePlace E → ι (z, i, m) → ℤ}
    {weight : ℕ → InfinitePlace E → ℤ}
    {ψa ψb : ℕ → (w : FinPlace E) → MulChar (ResField w) ℂ}
    (ha : ∀ i, (α i m (ι (z, i, m))).HasWeight (e (i + 1)) (ψa i))
    (hb : ∀ i, (α i m (ι (z, i + 1, m))).HasWeight (weight i) (ψb i))
    (h_lift : ∀ i, IsLiftWeight (ι (z, i, m)) (ι (z, i + 1, m)) κ (weight i) (e i))
    (h_std : ∀ i, (V i m).IsStd)
    (h_param : ∀ i ≤ j, IsHCParam κ (e i) (l i))
    (vacuum : ℂ) (h_vacuum : vacuum ≠ 0) (scale : ℂ) (h_scale : scale ≠ 0)
    (h_poly : ∀ i < j, poly i m =
      jointHarmonic (e (i + 1)) (weight i) (l i) (l (i + 1)) (sign z i m) (sign z (i + 1) m))
    (h_arrow : ∀ i < j, IsArrow (pairThetaKer (V i m) (V (i + 1) m)
      (α i m (ι (z, i, m))) (α i m (ι (z, i + 1, m)))) (k i m) (k (i + 1) m)
      (modDatum (V i m) (V (i + 1) m) M (Pi.single (S (rowEdge z i m)) 1)
        (Fock.polyVector (realSigns E (homSigns (sign z i m) (sign z (i + 1) m))) (poly i m))))
    (y : (V 0 m).Form (k 0 m)) (ψ : AlgForm (ι (z, 0, m)) κ (e 0))
    (h_start : y.val = ofAlgForm (l 0) (sign z 0 m) ψ) :
    let right (i j : ℕ) (X : Matrix (ι (z, i + 1, j)) (ι (z, i, j)) M.ResidueRing) :=
      modLift (V i j) (V (i + 1) j) (α i j) (poly i j) (Pi.single X 1) (k i j) (k (i + 1) j)
    let kernel (i : ℕ) := thetaKernel (h_lift i) scale (ha i) (hb i)
      (gridNodeLevel (ι := ι) M (Ideal.Quotient.factor h) (z, i, m))
    let coeff (i : ℕ) := harmonicThetaLiftCoeff κ (e (i + 1)) (weight i) (l i) (l (i + 1)) scale
    let f (i : ℕ) := vacuumDatum (stdSpace E (ι (z, i, m))) (stdSpace E (ι (z, i + 1, m)))
      M (Pi.single (S (rowEdge z i m)) 1)
    let ref (i : ℕ) := gridNodeResidueLevel (ι := ι) (Ideal.Quotient.factor h₀) (z, i, m)
    ((GridPath.row m j).formMap S z V k down right y).val =
      ofAlgForm (l j) (sign z j m)
        ((lastPathLiftCoeff (fun i ↦ ι (z, i, m)) vacuum coeff ref j *
            gridNodeResidueLevelIndex (ι := ι) (Ideal.Quotient.factor h) (z, j, m) /
            gridNodeResidueLevelIndex (ι := ι) (Ideal.Quotient.factor h) (z, 0, m)) •
          chain kernel (fun i ↦ edgeVacuumScale vacuum (ι (z, i, m)) (ι (z, i + 1, m)) • f i) j ψ) := by
  intro right kernel coeff f ref
  let K (i : ℕ) := gridNodeLevel (ι := ι) M (Ideal.Quotient.factor h) (z, i, m)
  let harmonic (i : ℕ) := jointHarmonic (e (i + 1)) (weight i) (l i) (l (i + 1))
    (sign z i m) (sign z (i + 1) m)
  let advance (i : ℕ) (Y : Matrix (ι (z, i + 1, m)) (ι (z, i, m)) M.ResidueRing) :=
    modLift (V i m) (V (i + 1) m) (α i m) (harmonic i) (Pi.single Y 1) (k i m) (k (i + 1) m)
  let lift (i : ℕ) (Y : Matrix (ι (z, i + 1, m)) (ι (z, i, m)) M.ResidueRing) :=
    (kernel i).lift (edgeVacuumScale vacuum (ι (z, i, m)) (ι (z, i + 1, m)) •
      vacuumDatum (stdSpace E (ι (z, i, m))) (stdSpace E (ι (z, i + 1, m))) M (Pi.single Y 1))
  have h_index (i : ℕ) (_ : i + 1 ≤ j) : stdLevelIndex (K (i + 1)) = (ref (i + 1)).index :=
    Modulus.stdLevelIndex_levelOfSubgroup.trans
      (index_gridNodeResidueLevel_eq_of_same_target (ι := ι) h h₀ (.inr i.succ_ne_zero))
  have h_chain := compUpToWithMatrices_eq_ofAlgForm_smul_chain_of_vacuumDatum
    (V := fun i ↦ V i m) (k := fun i ↦ k i m) (M := M) (α := fun i ↦ α i m)
    (ha := ha) (hb := hb) (h_lift := h_lift) (K := K) (vacuum := vacuum) (scale := scale)
    ref (fun i : ↥(Finset.Ico 0 j) ↦ S (rowEdge z i.val m)) h_vacuum h_scale h_std h_param h_index
    (fun i ↦ by
      have hi := (Finset.mem_Ico.mp i.property).2
      simpa only [h_poly i.val hi] using h_arrow i.val hi)
    y ψ h_start
  let matrices (i : ℕ) : Matrix (ι (z, i + 1, m)) (ι (z, i, m)) M.ResidueRing :=
    S (rowEdge z i m)
  have h_advance := compUpToWithMatrices_eq_compUpTo (n := fun i ↦ ι (z, i, m))
    (F := fun i ↦ (V i m).Form (k i m)) (m := j) advance matrices
  have h_right := compUpToWithMatrices_eq_compUpTo (n := fun i ↦ ι (z, i, m))
    (F := fun i ↦ (V i m).Form (k i m)) (m := j) (fun i ↦ right i m) matrices
  have h_lift_chain := compUpToWithMatrices_eq_compUpTo (n := fun i ↦ ι (z, i, m))
    (F := fun i ↦ AlgForm (ι (z, i, m)) κ (e i)) (m := j) lift matrices
  have h_steps :
      compUpTo (fun i ↦ right i m (matrices i)) j =
        compUpTo (fun i ↦ advance i (matrices i)) j :=
    compUpTo_congr_before _ _ j fun i hi ↦ by simp only [right, advance, harmonic, h_poly i hi]
  let c := lastPathLiftCoeff (fun i ↦ ι (z, i, m)) vacuum coeff ref j *
    stdLevelIndex (K j) / stdLevelIndex (K 0)
  change (compUpToWithMatrices (n := fun i ↦ ι (z, i, m))
      (F := fun i ↦ (V i m).Form (k i m)) (m := j) advance (fun i ↦ matrices i.val) y).val =
    ofAlgForm (l j) (sign z j m)
      (c • compUpToWithMatrices (n := fun i ↦ ι (z, i, m))
        (F := fun i ↦ AlgForm (ι (z, i, m)) κ (e i)) (m := j) lift (fun i ↦ matrices i.val) ψ) at h_chain
  rw [h_lift_chain] at h_chain
  rw [GridPath.row_formMap_eq_compUpToWithMatrices, h_right.trans (h_steps.trans h_advance.symm)]
  simpa only [c, K, gridNodeLevel, gridNodeResidueLevelIndex, Modulus.stdLevelIndex_levelOfSubgroup,
    lift, f, chain, matrices] using h_chain

/-- The level ratios on the two last rows give a twist-independent coefficient
after normalizing by the order of the lower triangle's residue group. -/
private lemma lastPathScale_eq_proportionalFactor_div_card
    {E : Type} [Field E] [CMType E] {ι : GridNode → Type}
    [∀ p, Fintype (ι p)] [∀ p, DecidableEq (ι p)]
    {M M₀ T T₀ N : Modulus E}
    (h : M.ideal ≤ N.ideal) (h₀ : M₀.ideal ≤ N.ideal) (hT : M.ideal ≤ T.ideal)
    (h_local : IsLocalHom (Ideal.Quotient.factor hT))
    (h_ratio : (card T₀.ResidueRing : ℂ) / card M₀.ResidueRing =
      (card T.ResidueRing : ℂ) / card M.ResidueRing)
    (m : ℕ) (β : ℂ) (c : Bool → ℂ) :
    let index z i := gridNodeResidueLevelIndex (ι := ι) (Ideal.Quotient.factor h) (z, i, m)
    β * (c false * index false m / index false 0) *
        (c true * index true m / index true 0) /
        stdLevelIndex (gridNodeLevel (ι := ι) M (Ideal.Quotient.factor h) (false, m, m)) =
      lastPathProportionalFactor T₀ M₀ (ι (false, 0, m))
        (gridNodeResidueLevel (ι := ι) (Ideal.Quotient.factor h₀) (true, 0, m))
        (gridNodeResidueLevel (ι := ι) (Ideal.Quotient.factor h₀) (true, m, m)) β c /
        card (GL (ι (false, 0, m)) T.ResidueRing) := by
  intro index
  let κ := triangleLevelFactor T₀ M₀ (ι (false, 0, m))
  let ref (i : ℕ) := gridNodeResidueLevel (ι := ι) (Ideal.Quotient.factor h₀) (true, i, m)
  let order : ℂ := card (GL (ι (false, 0, m)) T.ResidueRing)
  have h_order : order = κ * index false 0 :=
    card_GL_eq_triangleLevelFactor_mul_gridNodeResidueLevelIndex (ι := ι) h hT h_local h_ratio m
  have h_upper (i : ℕ) : index true i = ((ref i).index : ℂ) :=
    congrArg Nat.cast (index_gridNodeResidueLevel_eq_of_same_target (ι := ι) h h₀ (.inl rfl))
  have h_lower :
      (stdLevelIndex (gridNodeLevel (ι := ι) M (Ideal.Quotient.factor h) (false, m, m)) : ℂ) =
        index false m :=
    congrArg Nat.cast Modulus.stdLevelIndex_levelOfSubgroup
  have h_lower_ne (i : ℕ) : index false i ≠ 0 :=
    Nat.cast_ne_zero.2 Subgroup.index_ne_zero_of_finite
  have h_upper_ne : index true 0 ≠ 0 :=
    Nat.cast_ne_zero.2 Subgroup.index_ne_zero_of_finite
  have h_order_ne : order ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hκ_ne : κ ≠ 0 := left_ne_zero_of_mul (h_order ▸ h_order_ne)
  have h_cancel (b c₀ c₁ s₀ t₀ s₁ t₁ : ℂ) (hs₀ : s₀ ≠ 0) (ht₀ : t₀ ≠ 0) (hs₁ : s₁ ≠ 0) :
      b * (c₀ * t₀ / s₀) * (c₁ * t₁ / s₁) / t₀ = b * (c₁ * c₀) * t₁ / s₁ / s₀ := by
    field_simp [hs₀, ht₀, hs₁]
  calc
    _ = β * (c true * c false) * index true m / index true 0 / index false 0 := by
      rw [h_lower]
      exact h_cancel β (c false) (c true) _ _ _ _ (h_lower_ne 0) (h_lower_ne m) h_upper_ne
    _ = β * (c true * c false) * index true m / index true 0 * κ / order := by
      rw [h_order, mul_comm κ (index false 0), mul_div_mul_right _ _ hκ_ne]
    _ = _ := by
      rw [h_upper m, h_upper 0]
      simp only [lastPathProportionalFactor, Fintype.prod_bool, κ, order, ref]

/-- Keeping the chosen places fixed gives the same last-path normalization for
different twist-place sets. The reduction and residue-order comparison come
from the corresponding level moduli. -/
private lemma lastPathScale_eq_proportionalFactor_div_card_of_twistPlaces
    {E I : Type} [Field E] [CMType E] [Fintype I] {ι : GridNode → Type}
    [∀ p, Fintype (ι p)] [∀ p, DecidableEq (ι p)]
    (w : I → FinPlace E) {Q₀ Q : Finset (FinPlace E)}
    (apart₀ : IsConjApart (Sum.elim w (Subtype.val : ↥Q₀ → FinPlace E)))
    (apart : IsConjApart (Sum.elim w (Subtype.val : ↥Q → FinPlace E)))
    (depth : ℕ) [NeZero depth] {M M₀ T T₀ N : Modulus E}
    (h : M.ideal ≤ N.ideal) (h₀ : M₀.ideal ≤ N.ideal) (hT : M.ideal ≤ T.ideal)
    (hM : M = (LevelPlaces.ofFamilyAndFinset w Q apart).levelModulus depth)
    (hM₀ : M₀ = (LevelPlaces.ofFamilyAndFinset w Q₀ apart₀).levelModulus depth)
    (hT₁ : T = (LevelPlaces.ofFamilyAndFinset w Q apart).levelModulus 1)
    (hT₀ : T₀ = (LevelPlaces.ofFamilyAndFinset w Q₀ apart₀).levelModulus 1)
    (m : ℕ) (β : ℂ) (c : Bool → ℂ) :
    let index z i := gridNodeResidueLevelIndex (ι := ι) (Ideal.Quotient.factor h) (z, i, m)
    β * (c false * index false m / index false 0) *
        (c true * index true m / index true 0) /
        stdLevelIndex (gridNodeLevel (ι := ι) M (Ideal.Quotient.factor h) (false, m, m)) =
      lastPathProportionalFactor T₀ M₀ (ι (false, 0, m))
        (gridNodeResidueLevel (ι := ι) (Ideal.Quotient.factor h₀) (true, 0, m))
        (gridNodeResidueLevel (ι := ι) (Ideal.Quotient.factor h₀) (true, m, m)) β c /
        card (GL (ι (false, 0, m)) T.ResidueRing) := by
  subst M M₀ T T₀
  exact lastPathScale_eq_proportionalFactor_div_card (ι := ι) h h₀ hT
    (LevelPlaces.isLocalHom_factor_levelModulus_one
      (LevelPlaces.ofFamilyAndFinset w Q apart) depth hT)
    (LevelPlaces.card_levelModulus_div_eq_of_same_chosen_places w apart₀ apart 1 depth) m β c

/-- When the terminal forms come from algebraic forms, the weighted sum of their
diagonal line periods is the branching class period with the two terminal scales. -/
private lemma sum_diagonalLinePeriod_eq_mul_branchingClassPeriod
    {E X : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E] {n : Bool → Type}
    [∀ z, Fintype (n z)] [∀ z, DecidableEq (n z)] [Nonempty (n false)]
    {s : ∀ z, n z → ℤˣ} {r : Unit → ℤˣ} {σ : n false ⊕ Unit ≃ n true}
    {hσ : (s false ⊕ᵥ r) ∘ σ.symm = s true}
    {κ : Bool → InfinitePlace E → ℕ → ℕ} {e : Bool → InfinitePlace E → ℤ}
    {l : InfinitePlace E → n false → ℤ} {l' : InfinitePlace E → n true → ℤ}
    (hl : IsHCParam (κ false) (e false) (-l))
    {C : GInf E (s true) → ℂ}
    (hB : IsBranchingPairing hσ (e true) (e false) l l'
      (branchingPairingMatrix σ (κ true) (e true) hl) C)
    (V : Space E (n false) (s false)) [V.IsStd] {W : Space E (n true) (s true)}
    (h_sum : W = (V.sum (signedSpace E r)).reindex σ hσ)
    {k : Bool → GInf E (s false) → ℂ} {k' : GInf E (s true) → ℂ} {d : Bool}
    (hK : ThetaLift.Exchange.IsConjKernelPair k)
    (K : Subgroup (Gf E (n false))) [IsLevel K] (g : GInf E (s true)) (u : Gf E Unit)
    (support : Finset X) (Ψ : X → ℂ)
    (terminal : X → (z : Bool) → AlgForm (n z) (κ z) (e z))
    (f : X → V.Form (k d)) (f' : X → W.Form k') (scale : Bool → ℂ)
    (h_left : ∀ S ∈ support, (f S).val = ofAlgForm (-l) (s false) (scale false • terminal S false))
    (h_right : ∀ S ∈ support, (f' S).val = ofAlgForm l' (s true) (scale true • terminal S true)) :
    (∑ S ∈ support, Ψ S * diagonalLinePeriod hK r σ hσ h_sum u g (f S) (f' S)) =
      (C g * scale false * scale true / stdLevelIndex K) *
        branchingClassPeriod (n := n) (κ := κ) (e := e)
          support Ψ K σ hl (fun h ↦ U.block σ (h, u)) terminal := by
  let value (z : Bool) (S : X) : G E (s z) → ℂ := z.rec (f S).val (f' S).val
  have h_integral := AutomorphicForm.IsBranchingPairing.sum_integral_eq_mul_branchingClassPeriod
    hl hB V K g u support Ψ terminal value scale h_left h_right
  refine (Finset.sum_congr rfl fun S _ ↦ ?_).trans h_integral
  exact congrArg (Ψ S * ·) (diagonalLinePeriod_apply hK r σ hσ h_sum u g (f S) (f' S))

open Finset in
/-- If the two analytic chains end in scaled algebraic forms, their summed diagonal
period is the branching class period times the product of the terminal factors. -/
lemma sum_chainPairings_eq_mul_branchingClassPeriod
    {E R : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
    [CommRing R] [Fintype R]
    {n : Bool → ℕ → Type} [∀ z i, Fintype (n z i)] [∀ z i, DecidableEq (n z i)]
    {m : ℕ} [Nonempty (n false m)]
    {s : ∀ z i, n z i → ℤˣ} {line : Unit → ℤˣ}
    {σ : n false m ⊕ Unit ≃ n true m}
    {hσ : (s false m ⊕ᵥ line) ∘ σ.symm = s true m}
    {V : ∀ z i, Space E (n z i) (s z i)} [(V false m).IsStd]
    (h_sum : V true m = ((V false m).sum (signedSpace E line)).reindex σ hσ)
    (kernel : ∀ z i, GInf E (s z i) → ℂ)
    (opposite : GInf E (s false m) → ℂ)
    (hK : ThetaLift.Exchange.IsConjKernelPair (fun d ↦ bif d then opposite else kernel false m))
    {κ : Bool → InfinitePlace E → ℕ → ℕ} {e : Bool → ℕ → InfinitePlace E → ℤ}
    {l : InfinitePlace E → n false m → ℤ} {l' : InfinitePlace E → n true m → ℤ}
    (hl : IsHCParam (κ false) (e false m) (-l))
    {C : GInf E (s true m) → ℂ}
    (hB : IsBranchingPairing hσ (e true m) (e false m) l l'
      (branchingPairingMatrix σ (κ true) (e true m) hl) C)
    (advance : ∀ z i, Matrix (n z (i + 1)) (n z i) R →
      (V z i).Form (kernel z i) →ₗ[ℂ] (V z (i + 1)).Form (kernel z (i + 1)))
    (lift : ∀ z i, Matrix (n z (i + 1)) (n z i) R →
      AlgForm (n z i) (κ z) (e z i) →ₗ[ℂ] AlgForm (n z (i + 1)) (κ z) (e z (i + 1)))
    (start : ∀ z, (V z 0).Form (kernel z 0))
    (startAlg : ∀ z, AlgForm (n z 0) (κ z) (e z 0))
    (K : Subgroup (Gf E (n false m))) [IsLevel K]
    (g : GInf E (s true m)) (u : Gf E Unit)
    (Ψ : (∀ z (i : ↥(Finset.Ico 0 m)), Matrix (n z (i.val + 1)) (n z i.val) R) → ℂ)
    (scale : Bool → ℂ)
    (h_arrive_false : ∀ (X : (i : ↥(Finset.Ico 0 m)) → Matrix (n false (i.val + 1)) (n false i.val) R),
      (compUpToWithMatrices (advance false) X (start false)).val =
        ofAlgForm (-l) (s false m) (scale false • compUpToWithMatrices (lift false) X (startAlg false)))
    (h_arrive_true : ∀ (X : (i : ↥(Finset.Ico 0 m)) → Matrix (n true (i.val + 1)) (n true i.val) R),
      (compUpToWithMatrices (advance true) X (start true)).val =
        ofAlgForm l' (s true m) (scale true • compUpToWithMatrices (lift true) X (startAlg true))) :
    (∑ X, Ψ X * diagonalLinePeriod (d := false) hK line σ hσ h_sum u g
      (compUpToWithMatrices (advance false) (X false) (start false))
      (compUpToWithMatrices (advance true) (X true) (start true))) =
      (C g * scale false * scale true / stdLevelIndex K) *
        branchingClassPeriod Finset.univ Ψ K σ hl (fun y ↦ U.block σ (y, u))
          (fun X z ↦ compUpToWithMatrices (lift z) (X z) (startAlg z)) := by
  exact sum_diagonalLinePeriod_eq_mul_branchingClassPeriod
    (X := ∀ z (i : ↥(Finset.Ico 0 m)), Matrix (n z (i.val + 1)) (n z i.val) R)
    (n := fun z ↦ n z m) (s := fun z ↦ s z m) (κ := κ) (e := fun z ↦ e z m)
    (k := fun d ↦ bif d then opposite else kernel false m) (k' := kernel true m) (d := false)
    hl hB (V false m) h_sum hK K g u
    Finset.univ Ψ (fun X z ↦ compUpToWithMatrices (lift z) (X z) (startAlg z))
    (fun X ↦ compUpToWithMatrices (advance false) (X false) (start false))
    (fun X ↦ compUpToWithMatrices (advance true) (X true) (start true))
    scale (fun X _ ↦ h_arrive_false (X false)) (fun X _ ↦ h_arrive_true (X true))

open Finset in
/-- The weighted sum of diagonal periods equals `β₀ * (period / |GL(T)|)`, where
`β₀` is the branching coefficient at the reference level. -/
lemma sum_diagonalLinePeriod_eq_mul_normalizedBranchingClassPeriod_of_gridNodeLevel
    {E I X : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E] [Fintype I]
    {ι : GridNode → Type} [∀ p, Fintype (ι p)] [∀ p, DecidableEq (ι p)] {m : ℕ}
    [Nonempty (ι (false, m, m))]
    (w : I → FinPlace E) {Q₀ Q : Finset (FinPlace E)}
    (apart₀ : IsConjApart (Sum.elim w (Subtype.val : ↥Q₀ → FinPlace E)))
    (apart : IsConjApart (Sum.elim w (Subtype.val : ↥Q → FinPlace E)))
    (depth : ℕ) [NeZero depth] {M M₀ T T₀ N : Modulus E}
    (h : M.ideal ≤ N.ideal) (h₀ : M₀.ideal ≤ N.ideal) (hT : M.ideal ≤ T.ideal)
    (hM : M = (LevelPlaces.ofFamilyAndFinset w Q apart).levelModulus depth)
    (hM₀ : M₀ = (LevelPlaces.ofFamilyAndFinset w Q₀ apart₀).levelModulus depth)
    (hT₁ : T = (LevelPlaces.ofFamilyAndFinset w Q apart).levelModulus 1)
    (hT₀ : T₀ = (LevelPlaces.ofFamilyAndFinset w Q₀ apart₀).levelModulus 1)
    {s : ∀ z, ι (z, m, m) → ℤˣ} {r : Unit → ℤˣ} {σ : ι (false, m, m) ⊕ Unit ≃ ι (true, m, m)}
    {hσ : (s false ⊕ᵥ r) ∘ σ.symm = s true}
    {κ : Bool → InfinitePlace E → ℕ → ℕ} {e : Bool → InfinitePlace E → ℤ}
    {l : InfinitePlace E → ι (false, m, m) → ℤ} {l' : InfinitePlace E → ι (true, m, m) → ℤ}
    (hl : IsHCParam (κ false) (e false) (-l))
    (hl' : IsHCParam (κ true) (e true) l') (h_definite : s true = 1)
    (h_interlace : ∀ (w : InfinitePlace E) (x : ℤ),
      (#{j : ι (true, m, m) | x < l' w j} - #{i : ι (false, m, m) | x < l w i} : ℤ) ∈ Icc 0 1)
    (V : Space E (ι (false, m, m)) (s false)) [V.IsStd] {W : Space E (ι (true, m, m)) (s true)}
    (h_sum : W = (V.sum (signedSpace E r)).reindex σ hσ)
    {k : Bool → GInf E (s false) → ℂ} {k' : GInf E (s true) → ℂ} {d : Bool}
    (hK : ThetaLift.Exchange.IsConjKernelPair k)
    (K : Subgroup (Gf E (ι (false, m, m)))) [IsLevel K]
    (h_level : K = gridNodeLevel (ι := ι) M (Ideal.Quotient.factor h) (false, m, m))
    (g : GInf E (s true)) (u : Gf E Unit)
    (support : Finset X) (Ψ : X → ℂ)
    (terminal : X → (z : Bool) → AlgForm (ι (z, m, m)) (κ z) (e z))
    (f : X → V.Form (k d)) (f' : X → W.Form k') (c : Bool → ℂ) :
    let index z i := gridNodeResidueLevelIndex (ι := ι) (Ideal.Quotient.factor h) (z, i, m)
    let reference i := gridNodeResidueLevel (ι := ι) (Ideal.Quotient.factor h₀) (true, i, m)
    let scale z := c z * index z m / index z 0
    let β := branchingPairingPeriodFactor σ (κ true) (e true) l l' (h_definite ▸ g)
    (∀ S ∈ support, (f S).val = ofAlgForm (-l) (s false) (scale false • terminal S false)) →
    (∀ S ∈ support, (f' S).val = ofAlgForm l' (s true) (scale true • terminal S true)) →
    (∑ S ∈ support, Ψ S * diagonalLinePeriod hK r σ hσ h_sum u g (f S) (f' S)) =
      lastPathProportionalFactor T₀ M₀ (ι (false, 0, m)) (reference 0) (reference m) β c *
        (branchingClassPeriod (n := fun z ↦ ι (z, m, m)) (κ := κ) (e := e)
          support Ψ K σ hl (fun x ↦ U.block σ (x, u)) terminal /
          card (GL (ι (false, 0, m)) T.ResidueRing)) := by
  intro index reference scale β h_left h_right
  have h_period := sum_diagonalLinePeriod_eq_mul_branchingClassPeriod hl
    (branchingPairingMatrix_spec hσ h_definite hl' hl h_interlace) V h_sum hK K g u support Ψ
    terminal f f' scale h_left h_right
  have h_scale :
      β * scale false * scale true / stdLevelIndex K =
        lastPathProportionalFactor T₀ M₀ (ι (false, 0, m)) (reference 0) (reference m) β c /
          card (GL (ι (false, 0, m)) T.ResidueRing) := by
    rw [h_level]
    exact lastPathScale_eq_proportionalFactor_div_card_of_twistPlaces (ι := ι)
      w apart₀ apart depth h h₀ hT hM hM₀ hT₁ hT₀ m β c
  refine h_period.trans ?_
  rw [h_scale, div_mul_eq_mul_div, ← mul_div_assoc]

end ThetaLift

end
