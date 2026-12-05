module

public import New.NumberTheory.Sizes.LevelPrimes
public import New.AutomorphicForm.SourceForms.RamificationProjection
public import New.ThetaLift.UpperRow.TranslationSupport
public import New.ThetaLift.UpperRow.ColumnLiftData
public import AutomorphicTheory.ThetaLift.Chains.GluingCoefficients

/-!
# Two invariant sums of translates attached to a chain datum

A chain datum `Ψ` has a plain tensor `φ♭` and a glued tensor `Glue φ♭`, and the latter is jointly
invariant. Expanding the gluing writes `Glue φ♭` as a double sum of translates of the vacuum
(`Seesaw.gluedScaledVacuumTensorSum_eq_unglued_expanded`), and collecting its terms gives a weak
chain datum (`IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq`) with the
coefficient bound from gluing. The projection on vacua above `N` takes `Glue φ♭` to `φ♭`, so `φ♭`
is jointly invariant too (`IsChainDatum.isWeakChainDatum`).

Notions from other files:
* `D : Data P`: a CM field `E` with `f` infinite places, spaces `X_0, …, X_m` over it in a chain of
  `m` theta lifts, `X_j` of rank `n_j`, and a prime level `N = π π̄` with `π = D.piN`.
* The places dividing `π` are used to glue adjacent lifts.
* `D.X j = D.InitIndex j ⊕ Unit`: the basis indices of `X_j`; the last one is the `Unit` summand.
* A tuple of translations `t`: a finite adelic matrix `t j` for each `j`, with rows indexed by
  `X_{j+1}` and columns by `X_j`. It is admissible for `q` if each `t j`, times the conjugate of
  `D.piM`, is integral at the places prime to `q`.
* `D.translateDatum t j`: the integral vacuum of `Hom(X_j, X_{j+1})` translated by the matrix `t j`.
* `Seesaw.doubleLiftGluingAt`: the gluing operator, the sum over `y` modulo `N` of the translates of
  `v (2 i) ⊗ v (2 i + 1)` by the last column `-y / N` and the last row `-ȳ / N`.
* `Seesaw.ungluedScaledVacuumTensorSum` and `Seesaw.gluedScaledVacuumTensorSum`:
  the tensors `φ♭ = ∑ x, Ψ x • ⊗ⱼ translateDatum x j` and
  `Glue φ♭`.
* `IsAdmissibleCombination v A q d p B z`: `z = ∑ x, r x • v x` with `r` supported in `A`, each
  `d * r x` integral away from `q` and, if `p` holds, all conjugates of `r` of `ℓ¹`-norm at most
  `B`.
* `IsChainDatum ϑ Ψ B`, `IsWeakChainDatum ϑ Ψ B`: admissible coefficients whose glued, respectively
  plain, tensor is jointly invariant under the levels `D.levelX j`; the conditions on support and
  sum of norms are weaker for a weak chain datum.

## Relation to the literature

See `New.UpperBound.Divisibility.LocalDivisibility` for related work.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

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
preserves invariance of a sum of pure paired tensors. The former name
`isInvariant_ungluedScaledVacuumTensorSum` applied this to projection onto the unglued tensor. -/
theorem IsPairedTensorInvariant.map_sum_pure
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
lemma omega_comp_vacuumProjFinPart_eq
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
theorem isJointlyInvariant_of_gluedScaledVacuumTensorSum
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

/-- Projecting the glued sum of admissible translated vacua to the vacua above `N`
gives joint invariance of the unglued sum. The same coefficients are admissible
for translations weighted by `q * N`, with their original denominator and bound. -/
theorem admissibleCoeffs_and_isJointlyInvariant_of_gluedScaledVacuumTensorSum
    (k : ∀ j, Kernel (I j ⊕ Unit) (I (j + 1) ⊕ Unit) κ (e j) (e (j + 1)) (K j)
      (chainEdge j).finitePart)
    {S : Finset (FinPlace (P.E s))} {N : ℕ} [Fact N.Prime] (hS : IsSplitLevel S N)
    (π : 𝓞 P.K) {q d m : ℕ} {condition : Prop} {bound : ℝ}
    {A : Set (∀ j, (I (j + 1) ⊕ Unit) × (I j ⊕ Unit) → 𝔸f (P.E s))}
    {Ψ : (∀ j, (I (j + 1) ⊕ Unit) × (I j ⊕ Unit) → 𝔸f (P.E s)) →₀ ℂ}
    (h_admissible : IsAdmissibleCoeffs A q d condition bound Ψ)
    (h_support : A ⊆ weightedChainTranslations (fun j ↦ I j ⊕ Unit) q
      (star ((star (algebraMap (𝓞 P.K) (𝓞 (P.E s)) π) : 𝓞 (P.E s)) : 𝔸f (P.E s))))
    (h_q : N.Coprime q)
    (h_π : ∀ w : FinPlace (P.E s), ↑N ∈ w.asIdeal →
      ¬FinPlace.Divides (star w) (star (algebraMap (𝓞 P.K) (𝓞 (P.E s)) π)))
    {χ ψ : ℕ → AutChar (P.E s)}
    (h_action : ∀ j, (k j).ω = pairWeilFinite (chainSpace j) (chainSpace (j + 1)) (χ j) (ψ j))
    (h_level : ∀ j, K j ≤ stdLevel (P.E s) (I j ⊕ Unit))
    (h_inv : IsPairedTensorInvariant k m
      (gluedScaledVacuumTensorSum chainSpace (doubleLiftGluingAt I S N) (P.vacuumScale s) m Ψ)) :
    IsAdmissibleCoeffs
      (weightedChainTranslations (fun j ↦ I j ⊕ Unit) (q * N)
        (star ((star (algebraMap (𝓞 P.K) (𝓞 (P.E s)) π) : 𝓞 (P.E s)) : 𝔸f (P.E s))))
      q d condition bound Ψ ∧
    IsJointlyInvariant k (2 * m) Ψ.support (fun t ↦ Ψ t • .id)
      (fun t j ↦ translatedScaledVacuum chainSpace (P.vacuumScale s) j (t j)) := by
  have h_weighted (t) (ht : t ∈ Ψ.support) := h_support (h_admissible.support_subset t ht)
  refine ⟨⟨fun t ht ↦ weightedChainTranslations_subset_mul (h_weighted t ht),
    h_admissible.integral, h_admissible.sum_norm_le⟩, ?_⟩
  refine isJointlyInvariant_of_gluedScaledVacuumTensorSum k hS π h_weighted
    (fun w hw ↦ ?_) h_action h_level h_inv
  have hN : ↑N ∈ w.asIdeal := (hS.natCast_mem_iff w).2 hw
  exact ⟨w.isPrime.notMem_of_isCoprime_of_mem h_q.cast hN, h_π w hN⟩

end IntegralVacuumInvariance

open scoped Classical in
/-- Expanding the gluing classes of jointly invariant paired data gives admissible coefficients
for single lifts, with the coefficient bound multiplied by any upper bound on the number of
classes. The expansion also preserves the lift on every initial form. -/
theorem expandGluedChainDatum_spec [∀ j, IsLevel (K j)]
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

namespace New.Data

open TensorProduct Seesaw Space TensorChain

variable {P : Parameters} (D : Data P)

local notation "placesDividingPiN" => placesDividingLevelGenerator D.piN
  (left_ne_zero_of_mul (D.piN_mul_star.trans_ne (NeZero.natCast_ne _ _)))

local notation "GluingClass" => Seesaw.GluingClasses D.InitIndex placesDividingPiN D.N (D.ϱ + 1)

variable {D}

/-! ## Standard data -/

variable (D) in
/-- Let `ϑ` be a tame character and `ϑ.normQ = q` the product of the norms of the places in its
finite set `ϑ.Q`. Let the tuple of translations `t` be admissible for `q`: each matrix `t j`, times
the conjugate of `D.piM`, is integral at the places prime to `q`. Then the projection on the vacuum
at the places dividing `D.piN` and their conjugates fixes the translate `D.translateDatum t j` of
the integral vacuum by `t j`. -/
lemma vacuumProjFinPart_translateDatum
    (ϑ : ClassField.TameChar D.E (D.M * D.N)) {t : D.Translations}
    (ht : t ∈ Seesaw.weightedChainTranslations D.X ϑ.normQ (star (D.piM : 𝔸f D.E))) (j : ℕ) :
    vacuumProjFinPart (D.homX j) placesDividingPiN (D.translateDatum t j) =
      D.translateDatum t j := by
  refine ThetaLift.Seesaw.vacuumProjFinPart_translateIntVacuum_of_mem_weightedChainTranslations
    (s := D.towerExp) (I := D.X) (D.homX j) D.piMBar placesDividingPiN (q := ϑ.normQ) (by simpa only [piM] using ht) ?_
  intro w hw
  have h_split : IsSplitLevel placesDividingPiN D.N :=
    isSplitLevel_placesDividingLevelGenerator
      (Parameters.modEq_one_of_q₂_sq (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq) D.piN_mul_star
  have hN : ↑D.N ∈ w.asIdeal := (h_split.natCast_mem_iff w).2 hw
  exact ⟨w.isPrime.notMem_of_isCoprime_of_mem ϑ.coprime.coprime_mul_left.cast hN,
    (FinPlace.not_mem_and_star_not_mem_of_q_eq (S := {u | D.IsChosen u})
      (P.q_eq_of_modEq_one (Parameters.modEq_one_of_q₂_sq (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq) hN)
      (fun u hu ↦ by
        obtain ⟨i, -, hi⟩ := D.isChosen_iff.1 hu
        rw [D.q_eq_levelPrime hi]
        exact D.nat_lt_of_hasLogBound)).2⟩

open scoped Classical in
/-- Every chain datum `Ψ` has a weak chain datum `Ψ'`, obtained by expanding the gluing, such that
on every source form `φ` (a form on `X_0` of level `D.levelX 0`) the two composite lifts agree:
`compositeLift ϑ Ψ φ`, which lifts `φ` through the double lifts with the glued tensor of `Ψ` as data
and restricts the result from `X_m` to its subspace `Y_m`, equals the combination `Ψ'` of chains of
`m` single lifts, restricted in the same way by `ThetaLift.restrictWeightedChainSum`. -/
lemma IsChainDatum.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq
    {ϑ : ClassField.TameChar D.E (D.M * D.N)}
    {Ψ : D.Translations →₀ ℂ} {bound : ℝ} (hΨ : IsChainDatum ϑ Ψ bound) :
    let Ψ' := ThetaLift.Seesaw.expandGluedChainDatum D.InitIndex placesDividingPiN D.N (D.ϱ + 1) Ψ
    IsWeakChainDatum ϑ Ψ' (bound * (D.N : ℝ) ^ (D.f * D.m * D.n D.m)) ∧
      ∀ φ : D.SourceForm, compositeLift ϑ Ψ φ =
        ThetaLift.restrictWeightedChainSum (D.liftKernel ϑ) Ψ' D.translateDatum D.m
          D.SourceForm D.restrictToY φ := by
  classical
  have h_mod := Parameters.modEq_one_of_q₂_sq (P := P)
    (s := D.towerExp) D.N_modEq_one_q₂_sq
  have h_split : IsSplitLevel placesDividingPiN D.N :=
    isSplitLevel_placesDividingLevelGenerator h_mod D.piN_mul_star
  have h_m := D.m_eq_two_mul_varrho_add_two
  have h_rank (i : Fin (D.ϱ + 1)) :
      Fintype.card (D.InitIndex (2 * (i : ℕ) + 1) ⊕ Unit) ≤ D.n D.m :=
    (D.card_X (2 * (i : ℕ) + 1)).le.trans (D.n_mono (by omega))
  have h_places : Finset.card placesDividingPiN = D.f :=
    card_placesDividingLevelGenerator (P := P) (s := D.towerExp)
      h_mod D.piN_mul_star
  have h_exp : Finset.card placesDividingPiN * D.n D.m * (D.ϱ + 1) ≤ D.f * D.m * D.n D.m := by
    rw [h_places]
    calc
      _ = D.f * (D.ϱ + 1) * D.n D.m := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have h_M (w : FinPlace D.E) (hw : ↑D.N ∈ w.asIdeal) : ↑D.M ∉ w.asIdeal := by
    simpa [← piM_mul_star, FinPlace.Divides, w.isPrime.mul_mem_iff_mem_or_mem] using
      (FinPlace.not_mem_and_star_not_mem_of_q_eq (S := {u | D.IsChosen u})
        (P.q_eq_of_modEq_one h_mod hw) (fun u hu ↦ by
            obtain ⟨i, -, hi⟩ := D.isChosen_iff.1 hu
            rw [D.q_eq_levelPrime hi]
            exact D.nat_lt_of_hasLogBound))
  obtain ⟨h_coeff, h_inv, h_lift⟩ :=
    Seesaw.expandGluedChainDatum_spec_of_support_and_rank (D.liftKernel ϑ) h_split
      h_rank h_M ϑ.coprime.coprime_mul_left hΨ.toIsAdmissibleCoeffs hΨ.isInvariant
  refine ⟨⟨⟨h_coeff.support_subset, h_coeff.integral, ?_⟩, ?_⟩, fun φ ↦ ?_⟩
  · intro hp σ
    have h_bound : 0 ≤ bound :=
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _).trans (hΨ.sum_norm_le hp σ)
    have h_power : (D.N : ℝ) ^ (Finset.card placesDividingPiN * D.n D.m * (D.ϱ + 1)) ≤
        (D.N : ℝ) ^ (D.f * D.m * D.n D.m) := by
      exact_mod_cast Nat.pow_le_pow_right (NeZero.one_le (n := D.N)) h_exp
    exact (h_coeff.sum_norm_le hp σ).trans (mul_le_mul_of_nonneg_left h_power h_bound)
  · rw [D.m_eq_two_mul_varrho_add_two, ← Nat.mul_succ 2 D.ϱ]
    exact h_inv
  rw [compositeLift, h_lift]
  let forms (j : ℕ) := AlgForm (D.X j)
    (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a))
    (fun τ ↦ lastWeightEntryAt j (D.n (j - 1)) (D.liftWeight j τ))
  have h_stage {l : ℕ} (hl : l = D.m) (F : ∀ j : ℕ, forms j) :
      LinearEquiv.cast (R := ℂ) (M := fun j ↦ ↥(forms j)) hl (F l) = F D.m := by
    subst l
    rfl
  exact congrArg D.restrictToY (h_stage _ fun j ↦
    ThetaLift.weightedChainSum (D.liftKernel ϑ)
      (Seesaw.expandGluedChainDatum D.InitIndex placesDividingPiN D.N (D.ϱ + 1) Ψ)
      D.translateDatum j φ)

/-- Here `D` is admissible data with scale `x = D.x` and prime level `N`. `ϑ` is a twist: a
weight-`0` character whose tame part is non-trivial exactly at the places of the finite set `ϑ.Q`.
Also `q = ϑ.normQ`, the product of their norms. A chain datum `Ψ` for `ϑ` is a weak chain datum.
That is: the tuples of translations in its support are admissible for `q N`, its values are integral
away from `q`, their conjugates have `ℓ¹`-norm at most `bound` if `ϑ.Q` is empty, and its
plain tensor `∑ x, Ψ x • ⊗ⱼ translateDatum x j`, with no gluing, is invariant under all the levels
`D.levelX j` at once. -/
lemma IsChainDatum.isWeakChainDatum
    {ϑ : ClassField.TameChar D.E (D.M * D.N)} {Ψ : D.Translations →₀ ℂ}
    {bound : ℝ} (hΨ : IsChainDatum ϑ Ψ bound) :
    IsWeakChainDatum ϑ Ψ bound := by
  have h_mod := Parameters.modEq_one_of_q₂_sq (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq
  have h_split : IsSplitLevel placesDividingPiN D.N :=
    isSplitLevel_placesDividingLevelGenerator h_mod D.piN_mul_star
  have h_piN : D.piN ≠ 0 := left_ne_zero_of_mul (D.piN_mul_star.trans_ne (NeZero.natCast_ne _ _))
  have h_integral (j : ℕ) : D.levelX j ≤ stdLevel D.E (D.X j) :=
    (isLevel_lastRowCongruenceLevel (n := D.InitIndex j) D.chosenLevel h_piN).le
  have h_π (w : FinPlace D.E) (hN : ↑D.N ∈ w.asIdeal) : ¬D.IsChosen (star w) :=
    (FinPlace.not_mem_and_star_not_mem_of_q_eq (S := {u | D.IsChosen u})
      (P.q_eq_of_modEq_one h_mod hN) (fun u hu ↦ by
        obtain ⟨i, -, hi⟩ := D.isChosen_iff.1 hu
        rw [D.q_eq_levelPrime hi]
        exact D.nat_lt_of_hasLogBound)).2
  obtain ⟨h_coeff, h_invariant⟩ :=
    Seesaw.admissibleCoeffs_and_isJointlyInvariant_of_gluedScaledVacuumTensorSum
      (P := P) (s := D.towerExp) (D.liftKernel ϑ) h_split D.piMBar
      hΨ.toIsAdmissibleCoeffs (by simpa only [piM] using Set.inter_subset_left)
      ϑ.coprime.coprime_mul_left h_π (fun j ↦ liftKernel_ω ..) h_integral hΨ.isInvariant
  refine ⟨h_coeff, ?_⟩
  rw [D.m_eq_two_mul_varrho_add_two, ← Nat.mul_succ 2 D.ϱ]
  exact h_invariant

end New.Data
