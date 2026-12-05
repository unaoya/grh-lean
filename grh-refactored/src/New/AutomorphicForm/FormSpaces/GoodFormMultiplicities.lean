module

public import AutomorphicTheory.AutomorphicForm.General.TraceTupleIdempotent
public import Foundations.LinearAlgebra.TraceEigenspaceProjection
public import New.AutomorphicForm.FormSpaces.HeckeEigensystems

/-!
# Multiplicities of good forms

Cuspidal comparison identifies the Hecke multiplicities of the good form spaces.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open FiniteGL

namespace AutomorphicForm

open Module Submodule LinearMap Gf MonoidAlgebra Representation

open scoped Classical in
/-- The product of a spherical Hecke operator and the tuple idempotent has equal traces
when one residue-field label is irreducible. Rewritten from `New.Data.trace_mul_tupleIdem_eq`. -/
lemma trace_sphericalHeckeActionOnForms_mul_tupleIdem_eq
    {E n I : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
    [Fintype n] [DecidableEq n] [Fintype I] [DecidableEq I]
    (w : I → FinPlace E) [IsConjApart w]
    (h_even : Even (Core.numInfPlaces E)) (h_rank : 2 ≤ Fintype.card n)
    {s s' : n → ℤˣ} (V : Space E n s) (V' : Space E n s')
    (l : NumberField.InfinitePlace E → n → ℤ)
    (h_gap : ∀ v, (toHCParam s (l v)).HasLargeGap (10 * Fintype.card n ^ 5))
    (h_gap' : ∀ v, (toHCParam s' (l v)).HasLargeGap (10 * Fintype.card n ^ 5))
    (T : (sphericalHeckeActionOnForms (trivialOn n (Set.range w)) (levelOf w ⊥) l).range)
    {c : ∀ i, Polynomial (ResField (w i))} {x : I}
    (h_label : IsLabel (Fintype.card n) (c x)) (h_irr : Irreducible (c x)) :
    let rep {t : n → ℤˣ} (W : Space E n t) := levelRep (W.formRep (typeKernel l t))
      (1 : (⊥ : Subgroup (∀ i : I, GL n (ResField (w i)))) →* ℂ) (MonoidHom.id _) (by simp)
    trace ℂ _ (T.val V * (rep V).asAlgebraHom (tupleIdem n c)) =
      trace ℂ _ (T.val V' * (rep V').asAlgebraHom (tupleIdem n c)) := by
  intro rep
  let K := levelOf w (⊥ : Subgroup (∀ i : I, GL n (ResField (w i))))
  let offLevel := Gf.trivialOn n (Set.range w)
  obtain ⟨a, ha, hT⟩ :=
    (mem_range_sphericalHeckeActionOnForms offLevel K l (T := T.val)).1 T.prop
  -- The element `f` of the group algebra of the finite points acts as `T e_c` on every space.
  let e := mapDomain (fun g : ∀ i : I, GL n (ResField (w i)) ↦ (liftResidue g).val) (tupleIdem n c)
  let f : ℂ[Gf E n] := mapDomain offLevel.subtype a * e
  have hf_mem : f ∈ universalLevelAlgebra K :=
    mul_mem ha (mapDomain_liftResidue_mem_universalLevelAlgebra (w := w) _)
  have hf_acts {t : n → ℤˣ} (W : Space E n t) (y : levelSpace (W.formRep (typeKernel l t)) K) :
      ((T.val W * (rep W).asAlgebraHom (tupleIdem n c)) y).val =
        (W.formRep (typeKernel l t)).asAlgebraHom f y := by
    have h_lift : ((rep W).asAlgebraHom (tupleIdem n c) y).val =
        (W.formRep (typeKernel l t)).asAlgebraHom e y :=
      coe_levelRep_bot_asAlgebraHom_apply (W.formRep (typeKernel l t)) _ y
    rw [End.mul_apply, hT, h_lift, map_mul, End.mul_apply]
  exact trace_eq_of_mul_lift_tupleIdem (w := w) (l := l) (x := x)
    h_even h_rank V V' h_gap h_gap' (mapDomain offLevel.subtype a) h_label h_irr
    hf_mem (hf_acts V) (hf_acts V')

open scoped Classical in
/-- A good tuple at each residue block supplies an irreducible label in
any specified block, which suffices for equality of the two traces. -/
lemma trace_sphericalHeckeActionOnForms_mul_tupleIdem_eq_of_mem_goodTupleFamilies
    {E n I : Type} {C : I → Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
    [Fintype n] [DecidableEq n] [Fintype I] [DecidableEq I]
    [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    (w : Sigma C → FinPlace E) [IsConjApart w]
    (h_even : Even (Core.numInfPlaces E)) (h_rank : 2 ≤ Fintype.card n)
    {s s' : n → ℤˣ} (V : Space E n s) (V' : Space E n s')
    (l : NumberField.InfinitePlace E → n → ℤ)
    (h_gap : ∀ v, (toHCParam s (l v)).HasLargeGap (10 * Fintype.card n ^ 5))
    (h_gap' : ∀ v, (toHCParam s' (l v)).HasLargeGap (10 * Fintype.card n ^ 5))
    (T : (sphericalHeckeActionOnForms (trivialOn n (Set.range w)) (levelOf w ⊥) l).range)
    {c : ∀ i, Polynomial (ResField (w i))} (q₂ : ℕ) (i : I)
    (hc : c ∈ (Fintype.piFinset fun _ ↦ goodTuples q₂ (Fintype.card n)).map
      (Equiv.piCurry fun j k ↦ Polynomial (ResField (w ⟨j, k⟩))).symm.toEmbedding) :
    let rep {t : n → ℤˣ} (W : Space E n t) := levelRep (W.formRep (typeKernel l t))
      (1 : (⊥ : Subgroup (∀ j : Sigma C, GL n (ResField (w j)))) →* ℂ) (MonoidHom.id _) (by simp)
    trace ℂ _ (T.val V * (rep V).asAlgebraHom (tupleIdem n c)) =
      trace ℂ _ (T.val V' * (rep V').asAlgebraHom (tupleIdem n c)) := by
  have h_tuple := (Fintype.mem_piFinset_map_piCurry_symm
    (A := fun j k ↦ Polynomial (ResField (w ⟨j, k⟩)))
    (fun _ ↦ goodTuples q₂ (Fintype.card n)) (c := c)).1 hc i
  obtain ⟨j, h_label, h_irr, -⟩ := (FiniteGL.mem_goodTuples.1 h_tuple).2
  exact trace_sphericalHeckeActionOnForms_mul_tupleIdem_eq
    w h_even h_rank V V' l h_gap h_gap' T (x := ⟨i, j⟩) h_label h_irr

/-- A spherical operator away from the chosen places preserves the range of
the action of any element of the chosen residue group algebra. -/
lemma sphericalHeckeActionOnForms_mapsTo_range_levelRep_bot
    {E n I : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    [Fintype I] [DecidableEq I] (w : I → FinPlace E) [IsConjApart w]
    {s : n → ℤˣ} (V : Space E n s) (l : NumberField.InfinitePlace E → n → ℤ)
    (T : (sphericalHeckeActionOnForms (trivialOn n (Set.range w)) (levelOf w ⊥) l).range)
    (f : ℂ[∀ i : I, GL n (ResField (w i))]) :
    let rep := levelRep (V.formRep (typeKernel l s))
      (1 : (⊥ : Subgroup (∀ i : I, GL n (ResField (w i)))) →* ℂ) (MonoidHom.id _) (by simp)
    ∀ y ∈ (rep.asAlgebraHom f).range, T.val V y ∈ (rep.asAlgebraHom f).range := by
  intro rep y hy
  obtain ⟨x, rfl⟩ := hy
  exact ⟨T.val V x, LinearMap.congr_fun
    (commute_sphericalHeckeActionOnForms_levelRep_bot w l T V f).eq.symm x⟩

open scoped Classical in
/-- The trace of a spherical operator on the range of a sum of tuple
idempotents is the sum of the traces of its products with those idempotents. -/
lemma trace_restrict_sphericalHeckeActionOnForms_eq_sum_tupleIdem
    {E n I : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype I] [DecidableEq I] (w : I → FinPlace E) [IsConjApart w]
    {s : n → ℤˣ} {B : ℕ} (V : Space E n s) (l : NumberField.InfinitePlace E → n → ℤ)
    (h_size : 500 * Fintype.card n ^ 3 ≤ B) (h_gap : ∀ v, (toHCParam s (l v)).HasGap (2 * B))
    (T : (sphericalHeckeActionOnForms (trivialOn n (Set.range w)) (levelOf w ⊥) l).range)
    (S : Finset (∀ i : I, Polynomial (ResField (w i)))) :
    let rep := levelRep (V.formRep (typeKernel l s))
      (1 : (⊥ : Subgroup (∀ i : I, GL n (ResField (w i)))) →* ℂ) (MonoidHom.id _) (by simp)
    let f := ∑ c ∈ S, tupleIdem n c
    let e := rep.asAlgebraHom f
    trace ℂ e.range
        ((T.val V).restrict (sphericalHeckeActionOnForms_mapsTo_range_levelRep_bot w V l T f)) =
      ∑ c ∈ S, trace ℂ _ (T.val V * rep.asAlgebraHom (tupleIdem n c)) := by
  intro rep f e
  let : Module.Finite ℂ (V.levelFormSubmodule (typeKernel l s) (levelOf w ⊥) 1) :=
    finite_levelFormSubmodule_of_hasGap_two_mul V l ⟨levelOf w ⊥, isOpen_levelOf⟩ h_size h_gap
  have he : IsIdempotentElem e :=
    (isCentralProj_sum_tupleIdem (n := n) (s := S)).1.map rep.asAlgebraHom
  rw [trace_restrict_range_eq_trace_mul_of_isIdempotentElem he]
  simp [e, f, Finset.mul_sum]

open scoped Classical in
/-- The good-form restrictions of a spherical Hecke operator have equal
traces at two signatures whose parameters satisfy the gap bounds. -/
lemma trace_restrict_sphericalHeckeActionOnForms_eq_of_goodTupleFamilies
    {E n I : Type} {C : I → Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
    [Fintype n] [DecidableEq n] [Fintype I] [DecidableEq I]
    [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    (w : Sigma C → FinPlace E) [IsConjApart w]
    (h_even : Even (Core.numInfPlaces E)) (h_rank : 2 ≤ Fintype.card n)
    {s s' : n → ℤˣ} (V : Space E n s) (V' : Space E n s')
    (l : NumberField.InfinitePlace E → n → ℤ) {B : ℕ}
    (h_size : 500 * Fintype.card n ^ 3 ≤ B)
    (h_large : gapThreshold n (10 * Fintype.card n ^ 5) ≤ 2 * B)
    (h_gap : ∀ v, (toHCParam s (l v)).HasGap (2 * B))
    (h_gap' : ∀ v, (toHCParam s' (l v)).HasGap (2 * B))
    (q₂ : ℕ) (b : I)
    (T : (sphericalHeckeActionOnForms (trivialOn n (Set.range w)) (levelOf w ⊥) l).range) :
    let S := (Fintype.piFinset fun _ ↦ goodTuples q₂ (Fintype.card n)).map
      (Equiv.piCurry fun j k ↦ Polynomial (ResField (w ⟨j, k⟩))).symm.toEmbedding
    let f := ∑ c ∈ S, tupleIdem n c
    let rep {t : n → ℤˣ} (W : Space E n t) := levelRep (W.formRep (typeKernel l t))
      (1 : (⊥ : Subgroup (∀ j : Sigma C, GL n (ResField (w j)))) →* ℂ) (MonoidHom.id _) (by simp)
    trace ℂ ((rep V).asAlgebraHom f).range
      ((T.val V).restrict (sphericalHeckeActionOnForms_mapsTo_range_levelRep_bot w V l T f)) =
    trace ℂ ((rep V').asAlgebraHom f).range
      ((T.val V').restrict (sphericalHeckeActionOnForms_mapsTo_range_levelRep_bot w V' l T f)) := by
  intro S f rep
  let : Nonempty n := Fintype.card_pos_iff.mp (zero_lt_two.trans_le h_rank)
  calc
    _ = ∑ c ∈ S, trace ℂ _ (T.val V * (rep V).asAlgebraHom (tupleIdem n c)) :=
      trace_restrict_sphericalHeckeActionOnForms_eq_sum_tupleIdem w V l h_size h_gap T S
    _ = ∑ c ∈ S, trace ℂ _ (T.val V' * (rep V').asAlgebraHom (tupleIdem n c)) := by
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      exact trace_sphericalHeckeActionOnForms_mul_tupleIdem_eq_of_mem_goodTupleFamilies
        w h_even h_rank V V' l (fun v ↦ (h_gap v).mono h_large)
        (fun v ↦ (h_gap' v).mono h_large) T q₂ b hc
    _ = _ := (trace_restrict_sphericalHeckeActionOnForms_eq_sum_tupleIdem w V' l h_size h_gap' T S).symm

open scoped Classical in
/-- The spherical Hecke actions on good forms have the same characteristic
polynomial at two signatures, since the traces of every power agree. -/
lemma charpoly_restrict_sphericalHeckeActionOnForms_eq_of_goodTupleFamilies
    {E n I : Type} {C : I → Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
    [Fintype n] [DecidableEq n] [Fintype I] [DecidableEq I]
    [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    (w : Sigma C → FinPlace E) [IsConjApart w]
    (h_even : Even (Core.numInfPlaces E)) (h_rank : 2 ≤ Fintype.card n)
    {s s' : n → ℤˣ} (V : Space E n s) (V' : Space E n s')
    (l : NumberField.InfinitePlace E → n → ℤ) {B : ℕ}
    (h_size : 500 * Fintype.card n ^ 3 ≤ B)
    (h_large : gapThreshold n (10 * Fintype.card n ^ 5) ≤ 2 * B)
    (h_gap : ∀ v, (toHCParam s (l v)).HasGap (2 * B))
    (h_gap' : ∀ v, (toHCParam s' (l v)).HasGap (2 * B))
    (q₂ : ℕ) (b : I)
    (T : (sphericalHeckeActionOnForms (trivialOn n (Set.range w)) (levelOf w ⊥) l).range) :
    let S := (Fintype.piFinset fun _ ↦ goodTuples q₂ (Fintype.card n)).map
      (Equiv.piCurry fun j k ↦ Polynomial (ResField (w ⟨j, k⟩))).symm.toEmbedding
    let f := ∑ c ∈ S, tupleIdem n c
    letI : Nonempty n := Fintype.card_pos_iff.mp (zero_lt_two.trans_le h_rank)
    letI : Module.Finite ℂ (V.levelFormSubmodule (typeKernel l s) (levelOf w ⊥) 1) :=
      finite_levelFormSubmodule_of_hasGap_two_mul V l ⟨levelOf w ⊥, isOpen_levelOf⟩ h_size h_gap
    letI : Module.Finite ℂ (V'.levelFormSubmodule (typeKernel l s') (levelOf w ⊥) 1) :=
      finite_levelFormSubmodule_of_hasGap_two_mul V' l ⟨levelOf w ⊥, isOpen_levelOf⟩ h_size h_gap'
    ((T.val V).restrict (sphericalHeckeActionOnForms_mapsTo_range_levelRep_bot w V l T f)).charpoly =
      ((T.val V').restrict (sphericalHeckeActionOnForms_mapsTo_range_levelRep_bot w V' l T f)).charpoly := by
  intro S f
  let rep {t : n → ℤˣ} (W : Space E n t) := levelRep (W.formRep (typeKernel l t))
    (1 : (⊥ : Subgroup (∀ j : Sigma C, GL n (ResField (w j)))) →* ℂ) (MonoidHom.id _) (by simp)
  let : Nonempty n := Fintype.card_pos_iff.mp (zero_lt_two.trans_le h_rank)
  let : Module.Finite ℂ (V.levelFormSubmodule (typeKernel l s) (levelOf w ⊥) 1) :=
    finite_levelFormSubmodule_of_hasGap_two_mul V l ⟨levelOf w ⊥, isOpen_levelOf⟩ h_size h_gap
  let : Module.Finite ℂ (V'.levelFormSubmodule (typeKernel l s') (levelOf w ⊥) 1) :=
    finite_levelFormSubmodule_of_hasGap_two_mul V' l ⟨levelOf w ⊥, isOpen_levelOf⟩ h_size h_gap'
  let act {t : n → ℤˣ} (W : Space E n t) :
      (sphericalHeckeActionOnForms (trivialOn n (Set.range w)) (levelOf w ⊥) l).range →*
        End ℂ ((rep W).asAlgebraHom f).range :=
    { toFun := fun A ↦
        (A.val W).restrict (sphericalHeckeActionOnForms_mapsTo_range_levelRep_bot w W l A f)
      map_one' := rfl
      map_mul' _ _ := rfl }
  have h_charpoly : (act V T).charpoly = (act V' T).charpoly := by
    refine charpoly_eq_of_trace_pow_eq fun i ↦ ?_
    rw [← map_pow (act V), ← map_pow (act V')]
    exact trace_restrict_sphericalHeckeActionOnForms_eq_of_goodTupleFamilies
      w h_even h_rank V V' l h_size h_large h_gap h_gap' q₂ b (T ^ i)
  exact h_charpoly

open scoped Classical in
/-- At any row stage, the good forms with the descent signs have the same
dimension as the good forms with the initial grid signs. -/
lemma finrank_goodTupleFamilies_grid_eq_rowStage
    {E n I : Type} {C : I → Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
    [Fintype n] [DecidableEq n] [Fintype I] [DecidableEq I]
    [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    (w : Sigma C → FinPlace E) [IsConjApart w]
    (h_even : Even (Core.numInfPlaces E)) (h_rank : 2 ≤ Fintype.card n)
    {r k t B j : ℕ} (number : n ≃ Fin r) (weight : NumberField.InfinitePlace E → ℕ)
    (h_k : 0 < k) (h_sizes : k + t + 1 ≤ B) (h_r : Odd r) (h_t : Odd t)
    (h_weight : ∀ v, 2 * (2 * B) ≤ liftWeightAt (weight v) B 1)
    (h_lift : ∀ v, 2 * B ≤ liftWeightAt (weight v) B j)
    (h_size : 500 * Fintype.card n ^ 3 ≤ B)
    (h_large : gapThreshold n (10 * Fintype.card n ^ 5) ≤ 2 * B)
    (V : Space E n (gridSignsAt number k t 0 false 0 0))
    (V' : Space E n (signsWAt number k j))
    (q₂ : ℕ) (b : I) :
    let l := fun v ↦ paramWAt number (targetParameterAt k (weight v) B)
    let S := (Fintype.piFinset fun _ ↦ goodTuples q₂ (Fintype.card n)).map
      (Equiv.piCurry fun a c ↦ Polynomial (ResField (w ⟨a, c⟩))).symm.toEmbedding
    let f := ∑ c ∈ S, tupleIdem n c
    let rep {s : n → ℤˣ} (W : Space E n s) := levelRep (W.formRep (typeKernel l s))
      (1 : (⊥ : Subgroup (∀ a : Sigma C, GL n (ResField (w a)))) →* ℂ) (MonoidHom.id _) (by simp)
    finrank ℂ ((rep V).asAlgebraHom f).range = finrank ℂ ((rep V').asAlgebraHom f).range := by
  intro l S f rep
  let : Nonempty n := Fintype.card_pos_iff.mp (zero_lt_two.trans_le h_rank)
  have h_gap : ∀ v, (toHCParam (gridSignsAt number k t 0 false 0 0) (l v)).HasGap (2 * B) :=
    fun v ↦ hasGap_gridParamAt (z := false) (o := 0) (i := 0) (j := 0)
      number h_k h_sizes h_r h_t (h_weight v)
  have h_gap' : ∀ v, (toHCParam (signsWAt number k j) (l v)).HasGap (2 * B) :=
    fun v ↦ hasGap_paramWAt (t := t) (weight := weight v)
      number h_k h_sizes h_r h_t (h_weight v) j (h_lift v)
  let : Module.Finite ℂ (V.levelFormSubmodule (typeKernel l _) (levelOf w ⊥) 1) :=
    finite_levelFormSubmodule_of_hasGap_two_mul V l ⟨levelOf w ⊥, isOpen_levelOf⟩ h_size h_gap
  let : Module.Finite ℂ (V'.levelFormSubmodule (typeKernel l _) (levelOf w ⊥) 1) :=
    finite_levelFormSubmodule_of_hasGap_two_mul V' l ⟨levelOf w ⊥, isOpen_levelOf⟩ h_size h_gap'
  let T : (sphericalHeckeActionOnForms (trivialOn n (Set.range w)) (levelOf w ⊥) l).range := 1
  have h_one {s : n → ℤˣ} (W : Space E n s) :
      (T.val W).restrict (sphericalHeckeActionOnForms_mapsTo_range_levelRep_bot w W l T f) =
        (1 : End ℂ ((rep W).asAlgebraHom f).range) := rfl
  have h_trace :
      trace ℂ ((rep V).asAlgebraHom f).range
        ((T.val V).restrict (sphericalHeckeActionOnForms_mapsTo_range_levelRep_bot w V l T f)) =
      trace ℂ ((rep V').asAlgebraHom f).range
        ((T.val V').restrict (sphericalHeckeActionOnForms_mapsTo_range_levelRep_bot w V' l T f)) :=
    trace_restrict_sphericalHeckeActionOnForms_eq_of_goodTupleFamilies
      w h_even h_rank V V' l h_size h_large h_gap h_gap' q₂ b T
  rw [h_one V, h_one V', trace_one, trace_one] at h_trace
  exact_mod_cast h_trace

open scoped Classical in
/-- The determinant on good forms agrees at the two signatures, as it is
determined by the characteristic polynomial. -/
lemma det_restrict_sphericalHeckeActionOnForms_eq_of_goodTupleFamilies
    {E n I : Type} {C : I → Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
    [Fintype n] [DecidableEq n] [Fintype I] [DecidableEq I]
    [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    (w : Sigma C → FinPlace E) [IsConjApart w]
    (h_even : Even (Core.numInfPlaces E)) (h_rank : 2 ≤ Fintype.card n)
    {s s' : n → ℤˣ} (V : Space E n s) (V' : Space E n s')
    (l : NumberField.InfinitePlace E → n → ℤ) {B : ℕ}
    (h_size : 500 * Fintype.card n ^ 3 ≤ B)
    (h_large : gapThreshold n (10 * Fintype.card n ^ 5) ≤ 2 * B)
    (h_gap : ∀ v, (toHCParam s (l v)).HasGap (2 * B))
    (h_gap' : ∀ v, (toHCParam s' (l v)).HasGap (2 * B))
    (q₂ : ℕ) (b : I)
    (T : (sphericalHeckeActionOnForms (trivialOn n (Set.range w)) (levelOf w ⊥) l).range) :
    let S := (Fintype.piFinset fun _ ↦ goodTuples q₂ (Fintype.card n)).map
      (Equiv.piCurry fun j k ↦ Polynomial (ResField (w ⟨j, k⟩))).symm.toEmbedding
    let f := ∑ c ∈ S, tupleIdem n c
    ((T.val V).restrict (sphericalHeckeActionOnForms_mapsTo_range_levelRep_bot w V l T f)).det =
      ((T.val V').restrict (sphericalHeckeActionOnForms_mapsTo_range_levelRep_bot w V' l T f)).det := by
  intro S f
  let : Nonempty n := Fintype.card_pos_iff.mp (zero_lt_two.trans_le h_rank)
  let : Module.Finite ℂ (V.levelFormSubmodule (typeKernel l s) (levelOf w ⊥) 1) :=
    finite_levelFormSubmodule_of_hasGap_two_mul V l ⟨levelOf w ⊥, isOpen_levelOf⟩ h_size h_gap
  let : Module.Finite ℂ (V'.levelFormSubmodule (typeKernel l s') (levelOf w ⊥) 1) :=
    finite_levelFormSubmodule_of_hasGap_two_mul V' l ⟨levelOf w ⊥, isOpen_levelOf⟩ h_size h_gap'
  rw [det_eq_sign_charpoly_coeff, det_eq_sign_charpoly_coeff, ← charpoly_natDegree,
    ← charpoly_natDegree, charpoly_restrict_sphericalHeckeActionOnForms_eq_of_goodTupleFamilies
      w h_even h_rank V V' l h_size h_large h_gap h_gap' q₂ b T]

end AutomorphicForm

namespace MatrixAlgebra

open Module Submodule LinearMap

/-- Equal traces on two invariant subspaces give equal multiplicities if one
operator separates the chosen eigenspace in each space from the other eigenspaces. -/
theorem finrank_inf_eq_of_trace_eq_of_finite_eigenspaceProjections
    {I A W W' : Type} [DecidableEq I]
    [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    [AddCommGroup W'] [Module ℂ W'] [Module.Finite ℂ W']
    (eigenspace : I → Submodule ℂ W) (eigenspace' : I → Submodule ℂ W')
    (h_indep : iSupIndep eigenspace) (h_indep' : iSupIndep eigenspace')
    (h_span : ⨆ i, eigenspace i = ⊤) (h_span' : ⨆ i, eigenspace' i = ⊤)
    (S : Submodule ℂ W) (S' : Submodule ℂ W')
    (T : A → End ℂ W) (T' : A → End ℂ W')
    (h_stable : ∀ a, ∀ y ∈ S, T a y ∈ S)
    (h_stable' : ∀ a, ∀ y ∈ S', T' a y ∈ S')
    (h_trace : ∀ a, trace ℂ S ((T a).restrict (h_stable a)) =
      trace ℂ S' ((T' a).restrict (h_stable' a)))
    (q : I)
    (h_choose : ∀ F : Finset I, ∃ a : A, ∀ i ∈ F,
      (∀ y ∈ eigenspace i, T a y = if i = q then y else 0) ∧
        (∀ y ∈ eigenspace' i, T' a y = if i = q then y else 0)) :
    finrank ℂ (S ⊓ eigenspace q : Submodule ℂ W) =
      finrank ℂ (S' ⊓ eigenspace' q : Submodule ℂ W') := by
  classical
  let F := ((finite_ne_bot_of_iSupIndep h_indep).union
    (finite_ne_bot_of_iSupIndep h_indep')).toFinset
  obtain ⟨a, ha⟩ := h_choose F
  have h_proj (i : I) (y : W) (hy : y ∈ eigenspace i) : T a y = if i = q then y else 0 := by
    by_cases hi : i ∈ F
    · exact (ha i hi).1 y hy
    · have h_bot : eigenspace i = ⊥ := by
        by_contra h_ne
        exact hi (by simp [F, h_ne])
      simp [(Submodule.mem_bot ℂ).1 (h_bot.le hy)]
  have h_proj' (i : I) (y : W') (hy : y ∈ eigenspace' i) : T' a y = if i = q then y else 0 := by
    by_cases hi : i ∈ F
    · exact (ha i hi).2 y hy
    · have h_bot : eigenspace' i = ⊥ := by
        by_contra h_ne
        exact hi (by simp [F, h_ne])
      simp [(Submodule.mem_bot ℂ).1 (h_bot.le hy)]
  have h_eq := h_trace a
  rw [trace_restrict_eq_finrank_inf_of_eigenspaceProjection eigenspace h_span S
      (T a) (h_stable a) q h_proj,
    trace_restrict_eq_finrank_inf_of_eigenspaceProjection eigenspace' h_span' S'
      (T' a) (h_stable' a) q h_proj'] at h_eq
  exact_mod_cast h_eq

end MatrixAlgebra

namespace AutomorphicForm

open Module Submodule LinearMap Gf MonoidAlgebra Representation

open scoped Classical in
/-- The good eigenspace for a fixed system has equal dimension at two
signatures with the same chosen places and sufficiently large gaps. -/
lemma finrank_goodTupleFamilies_inf_iInf_eigenspace_eq_and_eq_bot
    {E n I : Type} {C : I → Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
    [Fintype n] [DecidableEq n] [Fintype I] [DecidableEq I]
    [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    (w : Sigma C → FinPlace E) [IsConjApart w]
    (h_even : Even (Core.numInfPlaces E)) (h_rank : 2 ≤ Fintype.card n)
    {s s' : n → ℤˣ} (V : Space E n s) (V' : Space E n s')
    (l : NumberField.InfinitePlace E → n → ℤ) {B : ℕ}
    (h_size : 500 * Fintype.card n ^ 3 ≤ B)
    (h_large : gapThreshold n (10 * Fintype.card n ^ 5) ≤ 2 * B)
    (h_gap : ∀ v, (toHCParam s (l v)).HasGap (2 * B))
    (h_gap' : ∀ v, (toHCParam s' (l v)).HasGap (2 * B))
    (q₂ : ℕ) (b : I) (q : FinPlace E × ℕ → ℂ) :
    let S := (Fintype.piFinset fun _ ↦ goodTuples q₂ (Fintype.card n)).map
      (Equiv.piCurry fun j k ↦ Polynomial (ResField (w ⟨j, k⟩))).symm.toEmbedding
    let f := ∑ c ∈ S, tupleIdem n c
    let rep {t : n → ℤˣ} (W : Space E n t) := levelRep (W.formRep (typeKernel l t))
      (1 : (⊥ : Subgroup (∀ j : Sigma C, GL n (ResField (w j)))) →* ℂ) (MonoidHom.id _) (by simp)
    let eig {t : n → ℤˣ} (W : Space E n t) (d : FinPlace E × ℕ → ℂ) :=
      ⨅ x : FinPlace E × ℕ, ((heckeOperatorAtChosenLevel w l x).val W).eigenspace (d x)
    let part {t : n → ℤˣ} (W : Space E n t) :
        Submodule ℂ (W.levelFormSubmodule (typeKernel l t) (levelOf w ⊥) 1) :=
      ((rep W).asAlgebraHom f).range ⊓ eig W q
    finrank ℂ (part V) = finrank ℂ (part V') ∧ (part V' = ⊥ → part V = ⊥) := by
  intro S f rep eig part
  classical
  let : Nonempty n := Fintype.card_pos_iff.mp (zero_lt_two.trans_le h_rank)
  let : Module.Finite ℂ (V.levelFormSubmodule (typeKernel l s) (levelOf w ⊥) 1) :=
    finite_levelFormSubmodule_of_hasGap_two_mul V l ⟨levelOf w ⊥, isOpen_levelOf⟩ h_size h_gap
  let : Module.Finite ℂ (V'.levelFormSubmodule (typeKernel l s') (levelOf w ⊥) 1) :=
    finite_levelFormSubmodule_of_hasGap_two_mul V' l ⟨levelOf w ⊥, isOpen_levelOf⟩ h_size h_gap'
  have h_indep {t : n → ℤˣ} (W : Space E n t) : iSupIndep (eig W) :=
    iSupIndep.iInf _ fun x ↦ ((heckeOperatorAtChosenLevel w l x).val W).eigenspaces_iSupIndep
  have h_dim : finrank ℂ (part V) = finrank ℂ (part V') := by
    refine MatrixAlgebra.finrank_inf_eq_of_trace_eq_of_finite_eigenspaceProjections
      (eig V) (eig V') (h_indep V) (h_indep V')
      (iSup_iInf_eigenspace_heckeOperatorAtChosenLevel_eq_top w l V)
      (iSup_iInf_eigenspace_heckeOperatorAtChosenLevel_eq_top w l V')
      ((rep V).asAlgebraHom f).range ((rep V').asAlgebraHom f).range
      (fun T : (sphericalHeckeActionOnForms (trivialOn n (Set.range w)) (levelOf w ⊥) l).range ↦ T.val V)
      (fun T ↦ T.val V')
      (fun T ↦ sphericalHeckeActionOnForms_mapsTo_range_levelRep_bot w V l T f)
      (fun T ↦ sphericalHeckeActionOnForms_mapsTo_range_levelRep_bot w V' l T f) ?_ q ?_
    · intro T
      exact trace_restrict_sphericalHeckeActionOnForms_eq_of_goodTupleFamilies
        w h_even h_rank V V' l h_size h_large h_gap h_gap' q₂ b T
    · intro F
      obtain ⟨coordinates, h_coordinates⟩ := exists_heckeSeparatingProduct_coordinates_atChosenLevel w l q F
      let T := coordinates.foldr (fun (e, x) T ↦
        (q x - e x)⁻¹ • (T * heckeOperatorAtChosenLevel w l x - e x • T)) 1
      exact ⟨T, fun d hd ↦
        ⟨fun y hy ↦ h_coordinates d (Finset.mem_insert_of_mem hd) y hy,
         fun y hy ↦ h_coordinates d (Finset.mem_insert_of_mem hd) y hy⟩⟩
  refine ⟨h_dim, ?_⟩
  intro h_bot
  rw [← finrank_eq_zero, h_dim, h_bot, finrank_bot]

end AutomorphicForm

/-! ## Standard data -/

namespace New

namespace Data

open Module Submodule LinearMap Gf MonoidAlgebra Representation

variable {P : Parameters} (D : Data P) {s s' : D.RowIndex → ℤˣ}

variable (V : Space D.E D.RowIndex s) (V' : Space D.E D.RowIndex s')

/-- Let the parameter `D.paramW` have gap `D.gap` for the signs of `V` and of `V'`. Then a spherical
Hecke operator away from `M` has the same determinant on the good forms of `V` and of `V'`. -/
theorem det_heckeOnGood_eq [hs : ∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap]
    [hs' : ∀ v : D.Φ, (toHCParam s' (D.paramW v)).HasGap D.gap] (T : D.heckeAlgebra) :
    (D.heckeOnGood V T).det = (D.heckeOnGood V' T).det := by
  classical
  exact AutomorphicForm.det_restrict_sphericalHeckeActionOnForms_eq_of_goodTupleFamilies
    (C := D.ChosenPlace) (B := D.halfGap) (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime)
    D.f_even D.nat_le_of_hasLogBound V V' D.paramW
    (by simpa only [D.card_rowIndex] using (D.nat_le_of_hasLogBound : 500 * D.r ^ 3 ≤ D.halfGap))
    (D.nat_le_of_hasLogBound : gapThreshold D.RowIndex (10 * Fintype.card D.RowIndex ^ 5) ≤ D.gap)
    hs hs' (P.q₂ D.towerExp) (0 : Fin 2) T

/-- Let the parameter `D.paramW` have gap `D.gap` for the signs of `V` and of `V'`. An eigensystem
`q` that does not occur in the good forms of `V'` does not occur in those of `V`. -/
lemma goodForm_inf_eigenPart_eq_bot_of_eq_bot
    [hs : ∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap]
    [hs' : ∀ v : D.Φ, (toHCParam s' (D.paramW v)).HasGap D.gap] {q : FinPlace D.E × ℕ → ℂ}
    (h_bot : D.GoodForm V' ⊓ D.eigenPart V' q = ⊥) : D.GoodForm V ⊓ D.eigenPart V q = ⊥ := by
  classical
  exact (AutomorphicForm.finrank_goodTupleFamilies_inf_iInf_eigenspace_eq_and_eq_bot
    (C := D.ChosenPlace) (B := D.halfGap) (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime)
    D.f_even D.nat_le_of_hasLogBound V V' D.paramW
    (by simpa only [D.card_rowIndex] using (D.nat_le_of_hasLogBound : 500 * D.r ^ 3 ≤ D.halfGap))
    (D.nat_le_of_hasLogBound : gapThreshold D.RowIndex (10 * Fintype.card D.RowIndex ^ 5) ≤ D.gap)
    hs hs' (P.q₂ D.towerExp) (0 : Fin 2) q).2 h_bot

/-- For `1 ≤ j ≤ m` the good forms on `W_j = D.spaceW j` have dimension `D.targetDim`, which is the
dimension of the good forms on `Y_0 = D.spaceY 0`: the identity has the same trace on both. -/
theorem targetDim_eq_finrank_goodForm_spaceW (j : D.LiftIndex) :
    D.targetDim = finrank ℂ (D.GoodForm (D.spaceW j)) := by
  classical
  exact AutomorphicForm.finrank_goodTupleFamilies_grid_eq_rowStage
    (C := D.ChosenPlace) (t := D.t) (B := D.halfGap) (j := (j : ℕ))
    (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) D.f_even D.nat_le_of_hasLogBound
    D.basisNumber D.weight D.k_pos D.k_add_t_add_one_le_halfGap D.r_odd D.t_odd
    (fun v ↦ (D.nat_le_of_hasLogBound : 2 * D.gap ≤ D.liftWeight 1 v))
    (fun v ↦ (D.nat_le_of_hasLogBound : D.gap ≤ D.liftWeight j v))
    (by simpa only [D.card_rowIndex] using (D.nat_le_of_hasLogBound : 500 * D.r ^ 3 ≤ D.halfGap))
    (D.nat_le_of_hasLogBound : gapThreshold D.RowIndex (10 * Fintype.card D.RowIndex ^ 5) ≤ D.gap)
    (D.spaceY 0) (D.spaceW j) (P.q₂ D.towerExp) (0 : Fin 2)

end Data

end New
