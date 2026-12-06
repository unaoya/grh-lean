module

public import AutomorphicTheory.ThetaLift.Chains.GluingCoefficients
public import AutomorphicTheory.ThetaLift.EdgePairs.GluedVacuumTensors
public import AutomorphicTheory.ThetaFunction.SpaceTheta.VacuumData
public import Representations.UnitaryGroups.Adelic.UnitaryArithmetic.ComponentsAndBlockSums
public import AutomorphicTheory.ThetaLift.UpperRow.TranslationSupport
public import AutomorphicTheory.Weil.DualPair.FiniteAction

/-! # Expansion of glued chain data -/

open AutomorphicForm ClassField CyclotomicTower DiscreteSeries FormalSeries MatrixAlgebra
  NumberFields PadicHodge SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section


open Exchange

open scoped TensorProduct

namespace ThetaLift

open TensorProduct TensorChain NumberField

variable {E : Type} [Field E] [CMType E] {n S : ℕ → Type}
  [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]
  [∀ j, AddCommGroup (S j)] [∀ j, Module ℂ (S j)]
  {κ : InfinitePlace E → ℕ → ℕ} {e : ℕ → InfinitePlace E → ℤ}
  {K : (j : ℕ) → Subgroup (Gf E (n j))}
  {k : ∀ j : ℕ, Kernel (n j) (n (j + 1)) κ (e j) (e (j + 1)) (K j) (S j)}

/-- Applying endomorphisms that commute with the level actions to the individual factors
preserves invariance of a sum of pure paired tensors. -/
private theorem IsPairedTensorInvariant.map_sum_pure
    {X : Type*} {m : ℕ} {Ψ : X →₀ ℂ}
    {F : X → ∀ i : ℕ, S (2 * i) ⊗[ℂ] S (2 * i + 1)}
    (h_inv : IsPairedTensorInvariant k m (Ψ.sum fun x c ↦ c • TensorChain.pure (F x) m))
    (t : ∀ j, Module.End ℂ (S j))
    (h_comm : ∀ j (a : K j) (b : K (j + 1)),
      (k j).ω (a, b) ∘ₗ t j = t j ∘ₗ (k j).ω (a, b)) :
    IsPairedTensorInvariant k m
      (TensorChain.map (fun i ↦ map (t (2 * i)) (t (2 * i + 1))) m
        (Ψ.sum fun x c ↦ c • TensorChain.pure (F x) m)) := by
  let z := Ψ.sum fun x c ↦ c • TensorChain.pure (F x) m
  let pr := TensorChain.map (fun i ↦ map (t (2 * i)) (t (2 * i + 1))) m
  intro b hb
  calc
    TensorChain.map (twoKernelAction k fun j ↦ b j) m (pr z) =
      pr (TensorChain.map (twoKernelAction k fun j ↦ b j) m z) := by
      simp only [z, pr, Finsupp.sum, map_sum, map_smul, TensorChain.map_pure, twoKernelAction,
        TensorProduct.map_map, h_comm]
    _ = pr z := congrArg pr (h_inv b hb)

end ThetaLift

namespace ThetaLift.Kernel

open Space NumberField

/-- For the finite Weil action, the projection onto vacua commutes with the
action of pairs of integral finite points. -/
private lemma omega_comp_vacuumProjFinPart_eq
    {E n m : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {κ : InfinitePlace E → ℕ → ℕ} {e e' : InfinitePlace E → ℤ}
    {K : Subgroup (Gf E n)}
    (k : Kernel n m κ e e' K ((stdSpace E n).hom (stdSpace E m)).finitePart)
    {χ ψ : AutChar E} (h_omega : k.ω = pairWeilFinite (stdSpace E n) (stdSpace E m) χ ψ)
    (S : Set (FinPlace E)) {a : Gf E n} {b : Gf E m}
    (ha : a ∈ stdLevel E n) (hb : b ∈ stdLevel E m) :
    k.ω (a, b) ∘ₗ ((stdSpace E n).hom (stdSpace E m)).vacuumProjFinPart S =
      ((stdSpace E n).hom (stdSpace E m)).vacuumProjFinPart S ∘ₗ k.ω (a, b) := by
  ext v : 2
  simp [h_omega, pairWeil_apply, omega_projOn, mem_stdLevel_iff.1 ha, mem_stdLevel_iff.1 hb]

end ThetaLift.Kernel

namespace ThetaLift.Seesaw

open TensorProduct TensorChain Space NumberField

variable {E : Type} [Field E] [CMType E] [WeilData E]
  {I : ℕ → Type} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  {κ : InfinitePlace E → ℕ → ℕ} {e : ℕ → InfinitePlace E → ℤ}
  {K : ∀ j, Subgroup (Gf E (I j ⊕ Unit))}

local notation "stageSpace" => fun j : ℕ ↦ stdSpace E (I j ⊕ Unit)
local notation "edgeSpace" => fun j : ℕ ↦ Space.hom (stageSpace j) (stageSpace (j + 1))

/-- Projection onto the integral vacuum fixes a translated vacuum at the places
whose conjugate closure avoids the modulus and the level generator. -/
lemma vacuumProjFinPart_translateIntVacuum_of_mem_weightedChainTranslations
    {P : Parameters} {s j : ℕ} {I : ℕ → Type}
    [Fintype (I (j + 1) × I j)] [DecidableEq (I (j + 1) × I j)]
    {ε : I (j + 1) × I j → ℤˣ}
    (V : Space (P.E s) (I (j + 1) × I j) ε) (π : 𝓞 P.K) (S : Set (FinPlace (P.E s)))
    {q : ℕ} {t : ∀ i, I (i + 1) × I i → 𝔸f (P.E s)}
    (ht : t ∈ weightedChainTranslations I q
      (star ((star (algebraMap (𝓞 P.K) (𝓞 (P.E s)) π) : 𝓞 (P.E s)) : 𝔸f (P.E s))))
    (h_avoid : ∀ w ∈ S.conjClosure, ↑q ∉ w.asIdeal ∧
      ¬FinPlace.Divides (star w) (star (algebraMap (𝓞 P.K) (𝓞 (P.E s)) π))) :
    let f : V.finitePart := ⟨P.intVacuum V, SMulMemClass.smul_mem _ (by simp)⟩
    V.vacuumProjFinPart S (V.heisenbergFinPart (t j) f) = V.heisenbergFinPart (t j) f := by
  intro f
  refine Subtype.ext ?_
  rw [heisenbergFinPart_apply_coe]
  exact P.projOn_finHeisenbergOp_intVacuum_of_integral V
    (mem_integralAfter_of_mem_weightedChainTranslations π (j := j) ht (fun w hw ↦
      ⟨(h_avoid w hw).1, .inr (h_avoid w hw).2⟩))

section IntegralVacuumInvariance

variable {P : Parameters} {s : ℕ}
  {I : ℕ → Type} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  {κ : InfinitePlace (P.E s) → ℕ → ℕ} {e : ℕ → InfinitePlace (P.E s) → ℤ}
  {K : ∀ j, Subgroup (Gf (P.E s) (I j ⊕ Unit))}

local notation "chainSpace" => fun j : ℕ ↦ stdSpace (P.E s) (I j ⊕ Unit)
local notation "chainEdge" => fun j : ℕ ↦ Space.hom (chainSpace j) (chainSpace (j + 1))

/-- At a split level away from the moduli of the translations, projecting the glued
sum of translated integral vacua preserves joint invariance under the integral levels. -/
theorem _root_.ThetaLift.IsJointlyInvariant.of_gluedScaledVacuumTensorSum
    (k : ∀ j, Kernel (I j ⊕ Unit) (I (j + 1) ⊕ Unit) κ (e j) (e (j + 1)) (K j)
      (chainEdge j).finitePart)
    {S : Finset (FinPlace (P.E s))} {N : ℕ} [Fact N.Prime] (hS : IsSplitLevel S N)
    (π : 𝓞 P.K) {q m : ℕ}
    {Ψ : (∀ j, (I (j + 1) ⊕ Unit) × (I j ⊕ Unit) → 𝔸f (P.E s)) →₀ ℂ}
    (h_support : ∀ t ∈ Ψ.support, t ∈ weightedChainTranslations (fun j ↦ I j ⊕ Unit) q
      (star ((star (algebraMap (𝓞 P.K) (𝓞 (P.E s)) π) : 𝓞 (P.E s)) : 𝔸f (P.E s))))
    (h_avoid : ∀ w ∈ (S : Set (FinPlace (P.E s))).conjClosure, ↑q ∉ w.asIdeal ∧
      ¬FinPlace.Divides (star w) (star (algebraMap (𝓞 P.K) (𝓞 (P.E s)) π)))
    {χ ψ : ℕ → AutChar (P.E s)}
    (h_action : ∀ j, (k j).ω = pairWeilFinite (chainSpace j) (chainSpace (j + 1)) (χ j) (ψ j))
    (h_level : ∀ j, K j ≤ stdLevel (P.E s) (I j ⊕ Unit))
    (h_inv : IsPairedTensorInvariant k m
      (gluedScaledVacuumTensorSum chainSpace (doubleLiftGluingAt I S N) (P.vacuumScale s) m Ψ)) :
    IsJointlyInvariant k (2 * m) Ψ.support (fun t ↦ Ψ t • .id)
      (fun t j ↦ translatedScaledVacuum chainSpace (P.vacuumScale s) j (t j)) := by
  have h_fixed (t) (ht : t ∈ Ψ.support) (j : ℕ) :
      (chainEdge j).vacuumProjFinPart S
        (translatedScaledVacuum chainSpace (P.vacuumScale s) j (t j)) =
      translatedScaledVacuum chainSpace (P.vacuumScale s) j (t j) :=
    vacuumProjFinPart_translateIntVacuum_of_mem_weightedChainTranslations
      (P := P) (s := s) (j := j) (I := fun i ↦ I i ⊕ Unit) (chainEdge j) π S
      (h_support t ht) h_avoid
  have h_comm (j) (a : K j) (b : K (j + 1)) :
      (k j).ω (a, b) ∘ₗ (chainEdge j).vacuumProjFinPart S =
        (chainEdge j).vacuumProjFinPart S ∘ₗ (k j).ω (a, b) :=
    (k j).omega_comp_vacuumProjFinPart_eq (h_action j) S (h_level j a.property)
      (h_level (j + 1) b.property)
  let proj (j : ℕ) := (chainEdge j).vacuumProjFinPart S
  let pr := TensorChain.map (fun i ↦ map (proj (2 * i)) (proj (2 * i + 1))) m
  have h_pair (t : ∀ j, (I (j + 1) ⊕ Unit) × (I j ⊕ Unit) → 𝔸f (P.E s))
      (ht : t ∈ Ψ.support) (i : ℕ) :
      map (proj (2 * i)) (proj (2 * i + 1)) (doubleLiftGluingAt I S N i
        (translatedScaledVacuum chainSpace (P.vacuumScale s) (2 * i) (t (2 * i)) ⊗ₜ
          translatedScaledVacuum chainSpace (P.vacuumScale s) (2 * i + 1) (t (2 * i + 1)))) =
      translatedScaledVacuum chainSpace (P.vacuumScale s) (2 * i) (t (2 * i)) ⊗ₜ
        translatedScaledVacuum chainSpace (P.vacuumScale s) (2 * i + 1) (t (2 * i + 1)) :=
    vacuumProjFinPart_doubleLiftGluing hS _ _ (h_fixed t ht _) (h_fixed t ht _)
  have h_pr : pr (gluedScaledVacuumTensorSum chainSpace (doubleLiftGluingAt I S N) (P.vacuumScale s) m Ψ) =
      ungluedScaledVacuumTensorSum chainSpace (P.vacuumScale s) m Ψ := by
    simp [pr, gluedScaledVacuumTensorSum, ungluedScaledVacuumTensorSum, ungluedScaledVacuumTensor,
      gluedScaledVacuumTensor, Finsupp.sum]
    exact Finset.sum_congr rfl fun t ht ↦
      congrArg (fun v ↦ Ψ t • TensorChain.pure v m) (funext (h_pair t ht))
  simp only [gluedScaledVacuumTensorSum, gluedScaledVacuumTensor] at h_inv
  have h_projected : IsPairedTensorInvariant k m
      (pr (gluedScaledVacuumTensorSum chainSpace (doubleLiftGluingAt I S N) (P.vacuumScale s) m Ψ)) :=
    h_inv.map_sum_pure proj h_comm
  rw [h_pr] at h_projected
  exact IsJointlyInvariant.of_pairedTensor_sum_fixed k m Ψ
    (fun t j ↦ translatedScaledVacuum chainSpace (P.vacuumScale s) j (t j)) h_projected

end IntegralVacuumInvariance

open scoped Classical in
/-- Expanding the gluing classes of jointly invariant paired data gives admissible coefficients
for single lifts, with the coefficient bound multiplied by any upper bound on the number of
classes. The expansion also preserves the lift on every initial form. -/
private theorem expandGluedChainDatum_spec [∀ j, IsLevel (K j)]
    (k : ∀ j, Kernel (I j ⊕ Unit) (I (j + 1) ⊕ Unit) κ (e j) (e (j + 1)) (K j)
      (edgeSpace j).finitePart)
    {S : Finset (FinPlace E)} {N : ℕ} [Fact N.Prime] (hS : IsSplitLevel S N)
    {z : ℂ} {m q : ℕ} {d : 𝔸f E} {condition : Prop} {bound count : ℝ}
    {Ψ : (∀ j, (I (j + 1) ⊕ Unit) × (I j ⊕ Unit) → 𝔸f E) →₀ ℂ}
    (h_count : (Fintype.card (GluingClasses I S N m) : ℝ) ≤ count)
    (h_admissible : IsAdmissibleCoeffs
      (weightedChainTranslations (fun j ↦ I j ⊕ Unit) q d ∩
        translationsSupportedOn (fun j ↦ I j ⊕ Unit) ((S : Set (FinPlace E)).conjClosure)ᶜ)
      q 1 condition bound Ψ)
    (h_inv : IsPairedTensorInvariant k m
      (gluedScaledVacuumTensorSum stageSpace (doubleLiftGluingAt I S N) z m Ψ)) :
    let Ψ' := expandGluedChainDatum I S N m Ψ
    IsAdmissibleCoeffs (weightedChainTranslations (fun j ↦ I j ⊕ Unit) (q * N) d)
      q 1 condition (bound * count) Ψ' ∧
    IsJointlyInvariant k (2 * m) Ψ'.support (fun t ↦ Ψ' t • .id)
      (fun t j ↦ translatedScaledVacuum stageSpace z j (t j)) ∧
    ∀ φ : AlgForm (I 0 ⊕ Unit) κ (e 0),
      pairedTensorLift k m φ (gluedScaledVacuumTensorSum stageSpace (doubleLiftGluingAt I S N) z m Ψ) =
        weightedChainSum k Ψ' (fun t j ↦ translatedScaledVacuum stageSpace z j (t j)) (2 * m) φ := by
  dsimp only
  let Ψ' := expandGluedChainDatum I S N m Ψ
  have h_inner (x) (hx : x ∈ Ψ.support) :=
    gluingClassCoeffs_spec I S N m (ungluedScaledVacuumTensor stageSpace z m) (q := q) (p := condition)
      (A := weightedChainTranslations (fun j ↦ I j ⊕ Unit) (q * N) d) (t := x) fun y j ↦ by
        refine add_mem_weightedTranslations_mul_of_eq_zero ((h_admissible.support_subset x hx).1 j) ?_
        intro a w hw
        have h_away := not_or.mp (mt (hS.natCast_mem_iff w).2 hw)
        exact gluingTuple_apply_eq_zero_of_notMem I y j a w h_away.1 h_away.2
  obtain ⟨h_expanded, _⟩ := IsAdmissibleCombination.bindCoeffs_spec
    (r := gluingClassCoeffs I S N m) h_admissible
    (fun x hx ↦
      have h := (h_inner x hx).1
      ⟨h.support_subset, h.integral, fun hp σ ↦ (h.sum_norm_le hp σ).trans h_count⟩)
    (fun x hx ↦ (h_inner x hx).2)
    (e := 1) (by simp) (C := bound * count)
    (fun _ ↦ by rw [abs_of_nonneg ((Nat.cast_nonneg _).trans h_count)])
  have h_vanish (x) (hx : x ∈ Ψ.support) (j a w)
      (hw : w ∈ (S : Set (FinPlace E)).conjClosure) : x j a w = 0 :=
    mem_translationsSupportedOn.mp (h_admissible.support_subset x hx).2 j a w (fun h ↦ h hw)
  have h_eq := gluedScaledVacuumTensorSum_eq_unglued_expanded I S N z m Ψ h_vanish
  have h_unglued : IsPairedTensorInvariant k m (ungluedScaledVacuumTensorSum stageSpace z m Ψ') := by
    rw [← h_eq]
    exact h_inv
  exact ⟨h_expanded, IsJointlyInvariant.of_pairedTensor_sum_fixed k m Ψ'
    (fun t j ↦ translatedScaledVacuum stageSpace z j (t j)) h_unglued,
    fun φ ↦ pairedTensorLift_gluedScaledVacuumTensorSum I S N z m k φ Ψ h_vanish⟩


open scoped Classical in
/-- If translations are supported above `M * q` and its places avoid the
split gluing level, the expansion preserves the lift and joint invariance.
A rank bound `r` on the middle stages gives the coefficient factor
`N ^ (S.card * r * m)`. -/
theorem expandGluedChainDatum_spec_of_support_and_rank [∀ j, IsLevel (K j)]
    (k : ∀ j, Kernel (I j ⊕ Unit) (I (j + 1) ⊕ Unit) κ (e j) (e (j + 1)) (K j)
      (edgeSpace j).finitePart)
    {S : Finset (FinPlace E)} {N : ℕ} [Fact N.Prime] (hS : IsSplitLevel S N)
    {z : ℂ} {m q M r : ℕ} {d : 𝔸f E} {condition : Prop} {bound : ℝ}
    {Ψ : (∀ j, (I (j + 1) ⊕ Unit) × (I j ⊕ Unit) → 𝔸f E) →₀ ℂ}
    (h_rank : ∀ i : Fin m, Fintype.card (I (2 * (i : ℕ) + 1) ⊕ Unit) ≤ r)
    (h_M : ∀ w : FinPlace E, ↑N ∈ w.asIdeal → ↑M ∉ w.asIdeal)
    (h_q : N.Coprime q)
    (h_admissible : IsAdmissibleCoeffs
      (weightedChainTranslations (fun j ↦ I j ⊕ Unit) q d ∩
        translationsSupportedOn (fun j ↦ I j ⊕ Unit) {w : FinPlace E | ↑(M * q) ∈ w.asIdeal})
      q 1 condition bound Ψ)
    (h_inv : IsPairedTensorInvariant k m
      (gluedScaledVacuumTensorSum stageSpace (doubleLiftGluingAt I S N) z m Ψ)) :
    let Ψ' := expandGluedChainDatum I S N m Ψ
    IsAdmissibleCoeffs (weightedChainTranslations (fun j ↦ I j ⊕ Unit) (q * N) d)
      q 1 condition (bound * (N : ℝ) ^ (S.card * r * m)) Ψ' ∧
    IsJointlyInvariant k (2 * m) Ψ'.support (fun t ↦ Ψ' t • .id)
      (fun t j ↦ translatedScaledVacuum stageSpace z j (t j)) ∧
    ∀ φ : AlgForm (I 0 ⊕ Unit) κ (e 0),
      pairedTensorLift k m φ (gluedScaledVacuumTensorSum stageSpace (doubleLiftGluingAt I S N) z m Ψ) =
        weightedChainSum k Ψ' (fun t j ↦ translatedScaledVacuum stageSpace z j (t j)) (2 * m) φ := by
  have h_classes : (Fintype.card (GluingClasses I S N m) : ℝ) ≤
      (N : ℝ) ^ (S.card * r * m) := by
    exact_mod_cast card_gluingClasses_le I S N m h_rank
  refine expandGluedChainDatum_spec k hS h_classes
    ⟨fun x hx ↦ ?_, h_admissible.integral, h_admissible.sum_norm_le⟩ h_inv
  refine ⟨(h_admissible.support_subset x hx).1, mem_translationsSupportedOn.2 fun j a w hw ↦ ?_⟩
  have hN : ↑N ∈ w.asIdeal := (hS.natCast_mem_iff w).2 (not_not.mp hw)
  have h_off : ↑(M * q) ∉ w.asIdeal := by
    rw [Nat.cast_mul, w.isPrime.mul_mem_iff_mem_or_mem, not_or]
    exact ⟨h_M w hN, w.isPrime.notMem_of_isCoprime_of_mem h_q.cast hN⟩
  exact mem_translationsSupportedOn.1 (h_admissible.support_subset x hx).2 j a w h_off

end ThetaLift.Seesaw
