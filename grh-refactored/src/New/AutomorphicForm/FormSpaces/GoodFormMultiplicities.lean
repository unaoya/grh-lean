module

public import Lib.Adelic.TraceFormula.CuspidalComparison
public import Lib.Adelic.TraceFormula.CuspidalType
public import New.AutomorphicForm.FormSpaces.HeckeEigensystems

/-!
# Multiplicities of good forms

Cuspidal comparison identifies the Hecke multiplicities of the good form spaces.
-/

@[expose] public section

namespace New

namespace Data

open Module Submodule LinearMap Gf MonoidAlgebra Representation

variable {P : Parameters} (D : Data P) {s s' : D.RowIndex → ℤˣ}

/-- A family `c` in `D.goodTupleFamilies` consists of a polynomial `c x` over the residue field of
each chosen place `x`. Above each of the primes `p₀`, `p₁` these polynomials are monic of degree
`r = card D.RowIndex`, all allowed (`New.IsAllowedPolynomial`), and one of them is primitive. In
particular, some `c x` is primitive: irreducible, with a root that generates the units of the
extension of degree `r` of the residue field. -/
lemma exists_isPrimitivePolynomial
    {c : ∀ x : (i : Fin 2) × D.ChosenPlace i, Polynomial (ResField (D.chosenPlace x))}
    (hc : c ∈ D.goodTupleFamilies) :
    ∃ x : (i : Fin 2) × D.ChosenPlace i, IsPrimitivePolynomial (Fintype.card D.RowIndex) (c x) := by
  classical
  rw [goodTupleFamilies, Finset.mem_map_equiv, Fintype.mem_piFinset] at hc
  obtain ⟨-, -, w, h_prim⟩ := Finset.mem_filter.1 (hc 0)
  exact ⟨⟨0, w⟩, h_prim⟩

variable (V : Space D.E D.RowIndex s) (V' : Space D.E D.RowIndex s')

open scoped Classical in
/-- Let the parameter `D.paramW` have gap `D.gap` for the signs of `V`. As `e₀` projects onto the
good forms and is the sum of the idempotents `e_c = tupleIdem D.RowIndex c` of the good families `c`
of labels, the trace of a spherical Hecke operator `T` on good forms is the sum of the traces of
`T e_c` on all forms of principal level. -/
lemma trace_heckeOnGood_eq_sum [hs : ∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap]
    (T : D.heckeAlgebra) :
    trace ℂ (D.GoodForm V) (D.heckeOnGood V T) = ∑ c ∈ D.goodTupleFamilies,
      trace ℂ (D.PrincipalForm V)
        (T.val V * (D.principalRep V).asAlgebraHom (tupleIdem D.RowIndex c)) := by
  set e : End ℂ (D.PrincipalForm V) := (D.principalRep V).asAlgebraHom D.e₀ with he
  have he_idem : IsIdempotentElem e := D.isCentralProj_e₀.1.map (D.principalRep V).asAlgebraHom
  -- The good forms are the range of `e`, so `T e` agrees with `T` on them.
  have h_maps (y : D.PrincipalForm V) : (T.val V * e) y ∈ D.GoodForm V :=
    (D.heckeOnGood V T ⟨e y, mem_range_self e y⟩).prop
  have h_restrict : D.heckeOnGood V T = (T.val V * e).restrict fun y _ ↦ h_maps y := by
    ext y : 2
    simp [coe_heckeOnGood_apply, he_idem.mem_range_iff.mp y.prop]
  rw [h_restrict, trace_restrict_eq_of_forall_mem _ _ h_maps]
  simp [he, e₀, Finset.mul_sum]

open scoped Classical in
/-- Let the doubled parameter `D.paramW` have gap `D.gap` for the signs of `V` and of `V'`: at each
infinite place its entries are distinct and have the parity of `card D.RowIndex - 1`, and entries
with different signs are at least `2 * D.gap` apart. Let `c` be a good family of
labels: a polynomial `c x` of degree `r = card D.RowIndex` over the residue field of each chosen
place `x`, subject to the conditions of `D.goodTupleFamilies`. The product of the label idempotents
of the `c x` is an idempotent `e_c = tupleIdem D.RowIndex c` in the group algebra of the product of
the finite groups `GL_r`. For a spherical Hecke operator `T`, the operator `T e_c` has the same
trace on the forms of principal level of `V` and of `V'`: its test function is cuspidal at a place
`x` where the polynomial `c x` is primitive. -/
lemma trace_mul_tupleIdem_eq [hs : ∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap]
    [hs' : ∀ v : D.Φ, (toHCParam s' (D.paramW v)).HasGap D.gap] (T : D.heckeAlgebra)
    {c : ∀ x : (i : Fin 2) × D.ChosenPlace i, Polynomial (ResField (D.chosenPlace x))}
    (hc : c ∈ D.goodTupleFamilies) :
    trace ℂ (D.PrincipalForm V)
        (T.val V * (D.principalRep V).asAlgebraHom (tupleIdem D.RowIndex c)) =
      trace ℂ (D.PrincipalForm V')
        (T.val V' * (D.principalRep V').asAlgebraHom (tupleIdem D.RowIndex c)) := by
  obtain ⟨a, ha, hT⟩ : ∃ a ∈ D.sphericalAlgebra,
      ∀ {s : D.RowIndex → ℤˣ} (W : Space D.E D.RowIndex s) (y : D.PrincipalForm W),
        (T.val W y).val = (W.formRep (typeKernel D.paramW s)).asAlgebraHom
          (mapDomain D.offLevelGroup.subtype a) y := D.mem_heckeAlgebra.1 T.prop
  obtain ⟨x, h_label, h_irr, -⟩ := D.exists_isPrimitivePolynomial hc
  -- The element `f` of the group algebra of the finite points acts as `T e_c` on every space.
  let f : ℂ[Gf D.E D.RowIndex] :=
    mapDomain D.offLevelGroup.subtype a * D.liftGroupAlgebra (tupleIdem D.RowIndex c)
  have hf_mem : f ∈ universalLevelAlgebra D.chosenLevel :=
    mul_mem (D.mem_sphericalAlgebra.1 ha) (D.liftGroupAlgebra_mem_universalLevelAlgebra _)
  have hf_acts {s : D.RowIndex → ℤˣ} (W : Space D.E D.RowIndex s) (y : D.PrincipalForm W) :
      ((T.val W * (D.principalRep W).asAlgebraHom (tupleIdem D.RowIndex c)) y).val =
        (W.formRep (typeKernel D.paramW s)).asAlgebraHom f y := by
    rw [End.mul_apply, hT, coe_principalRep_asAlgebraHom_apply, map_mul, End.mul_apply]
  have h_rank : 2 ≤ Fintype.card D.RowIndex := D.nat_le_of_hasLogBound
  have h_gap : gapThreshold D.RowIndex (10 * Fintype.card D.RowIndex ^ 5) ≤ D.gap :=
    D.nat_le_of_hasLogBound
  have h_cusp : IsCuspidalAt (D.isConjApart_chosenPlace.star_ne x x)
      (convIndicator isOpen_levelOf (IsLevel.isCompact (K := D.chosenLevel)) f) :=
    isCuspidalAt_convIndicator_tupleIdem h_label h_irr _
  exact trace_eq_of_isCuspidalAt D.f_even h_rank V V' (fun v ↦ (hs v).mono h_gap)
    (fun v ↦ (hs' v).mono h_gap) hf_mem _ h_cusp (hf_acts V) (hf_acts V')

/-- Let the parameter `D.paramW` have gap `D.gap` for the signs of `V` and of `V'`. Then a spherical
Hecke operator away from `M` has the same trace on the good forms of `V` and of `V'`. -/
theorem trace_heckeOnGood_eq [hs : ∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap]
    [hs' : ∀ v : D.Φ, (toHCParam s' (D.paramW v)).HasGap D.gap] (T : D.heckeAlgebra) :
    trace ℂ (D.GoodForm V) (D.heckeOnGood V T) =
      trace ℂ (D.GoodForm V') (D.heckeOnGood V' T) := by
  simp only [trace_heckeOnGood_eq_sum]
  exact Finset.sum_congr rfl fun c hc ↦ D.trace_mul_tupleIdem_eq V V' T hc

/-- Let the parameter `D.paramW` have gap `D.gap` for the signs of `V` and of `V'`. Then a spherical
Hecke operator away from `M` has the same characteristic polynomial on the good forms of `V` and of
`V'`, as the traces of all its powers agree. -/
theorem charpoly_heckeOnGood_eq [hs : ∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap]
    [hs' : ∀ v : D.Φ, (toHCParam s' (D.paramW v)).HasGap D.gap] (T : D.heckeAlgebra) :
    (D.heckeOnGood V T).charpoly = (D.heckeOnGood V' T).charpoly := by
  exact charpoly_eq_of_trace_pow_eq fun l ↦ by
    rw [← map_pow, ← map_pow, D.trace_heckeOnGood_eq V V']

/-- Let the parameter `D.paramW` have gap `D.gap` for the signs of `V` and of `V'`. Then a spherical
Hecke operator away from `M` has the same determinant on the good forms of `V` and of `V'`. -/
theorem det_heckeOnGood_eq [hs : ∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap]
    [hs' : ∀ v : D.Φ, (toHCParam s' (D.paramW v)).HasGap D.gap] (T : D.heckeAlgebra) :
    (D.heckeOnGood V T).det = (D.heckeOnGood V' T).det := by
  rw [det_eq_sign_charpoly_coeff, det_eq_sign_charpoly_coeff, ← charpoly_natDegree,
    ← charpoly_natDegree, D.charpoly_heckeOnGood_eq V V']

open scoped Classical in
/-- Let `V` be a hermitian space with signs `s`, such that for each `v : D.Φ` the doubled parameter
`toHCParam s (D.paramW v)` has gap `D.gap` (`HasGap`). If `T` in `D.heckeAlgebra`, a spherical Hecke
operator away from the level, is `1` on `D.eigenPart V q` and `0` on `D.eigenPart V d` for `d ≠ q`,
then its trace on the good forms is the dimension of the good forms in `D.eigenPart V q`. -/
lemma trace_heckeOnGood_eq_finrank [hs : ∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap]
    {T : D.heckeAlgebra} {q : FinPlace D.E × ℕ → ℂ}
    (hT : ∀ d : FinPlace D.E × ℕ → ℂ, ∀ y ∈ D.eigenPart V d, T.val V y = if d = q then y else 0) :
    trace ℂ (D.GoodForm V) (D.heckeOnGood V T) =
      finrank ℂ (D.GoodForm V ⊓ D.eigenPart V q : Submodule ℂ (D.PrincipalForm V)) := by
  -- `T` maps each eigenpart into the `q`-part, and the eigenparts span.
  have h_le : ⨆ d, D.eigenPart V d ≤ (D.eigenPart V q).comap (T.val V) := by
    refine iSup_le fun d y hy ↦ ?_
    rw [mem_comap, hT d y hy]
    aesop
  have h_proj : IsProj ((D.GoodForm V ⊓ D.eigenPart V q).comap (D.GoodForm V).subtype)
      (D.heckeOnGood V T) := by
    refine ⟨fun y ↦ mem_inf.2 ⟨(D.heckeOnGood V T y).prop,
      h_le ((D.iSup_eigenPart_eq_top V).ge mem_top)⟩,
      fun y ⟨_, hy_eigen⟩ ↦ Subtype.ext ?_⟩
    rw [coe_heckeOnGood_apply, hT q y hy_eigen, ite_eq_left rfl]
  rw [h_proj.trace, (comapSubtypeEquivOfLe inf_le_left).finrank_eq]

/-- Let `V`, `V'` be hermitian spaces with signs `s`, `s'`, which may differ, and let the parameter
`D.paramW` have gap `D.gap` for both. For each eigensystem `q`, the good forms with eigensystem `q`
on `V` and on `V'` make up spaces of the same dimension. -/
theorem finrank_goodForm_inf_eigenPart_eq
    [hs : ∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap]
    [hs' : ∀ v : D.Φ, (toHCParam s' (D.paramW v)).HasGap D.gap] (q : FinPlace D.E × ℕ → ℂ) :
    finrank ℂ (D.GoodForm V ⊓ D.eigenPart V q : Submodule ℂ (D.PrincipalForm V)) =
      finrank ℂ (D.GoodForm V' ⊓ D.eigenPart V' q : Submodule ℂ (D.PrincipalForm V')) := by
  classical
  -- Finitely many eigensystems occur for `V` or `V'`, and one Hecke operator projects both spaces
  -- of forms onto their `q`-parts.
  let F : Finset (FinPlace D.E × ℕ → ℂ) :=
    ((D.finite_setOf_inf_eigenPart_ne_bot V ⊤).union
      (D.finite_setOf_inf_eigenPart_ne_bot V' ⊤)).toFinset
  obtain ⟨coordinates, hT⟩ := D.exists_heckeProjection_coordinates q F
  let T := D.heckeProjection q coordinates
  -- `T` acts as the projection also on the eigenparts outside `F`, as these are zero.
  have h_proj {s : D.RowIndex → ℤˣ} (W : Space D.E D.RowIndex s)
      (hF : ∀ d ∉ F, D.eigenPart W d = ⊥) (d : FinPlace D.E × ℕ → ℂ) :
      ∀ y ∈ D.eigenPart W d, T.val W y = if d = q then y else 0 := fun y hy ↦ by
    by_cases hd : d ∈ F
    · exact hT d (Finset.mem_insert_of_mem hd) y hy
    · simp [(Submodule.mem_bot ℂ).1 ((hF d hd).le hy)]
  have h_trace := D.trace_heckeOnGood_eq V V' T
  rw [D.trace_heckeOnGood_eq_finrank V (h_proj V (by simp +contextual [F, top_inf_eq])),
    D.trace_heckeOnGood_eq_finrank V' (h_proj V' (by simp +contextual [F, top_inf_eq]))] at h_trace
  exact_mod_cast h_trace

/-- Let the parameter `D.paramW` have gap `D.gap` for the signs of `V` and of `V'`. An eigensystem
`q` that does not occur in the good forms of `V'` does not occur in those of `V`. -/
lemma goodForm_inf_eigenPart_eq_bot_of_eq_bot
    [hs : ∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap]
    [hs' : ∀ v : D.Φ, (toHCParam s' (D.paramW v)).HasGap D.gap] {q : FinPlace D.E × ℕ → ℂ}
    (h_bot : D.GoodForm V' ⊓ D.eigenPart V' q = ⊥) : D.GoodForm V ⊓ D.eigenPart V q = ⊥ := by
  rw [← finrank_eq_zero, D.finrank_goodForm_inf_eigenPart_eq V V', h_bot, finrank_bot]

/-- For `1 ≤ j ≤ m` the good forms on `W_j = D.spaceW j` have dimension `D.targetDim`, which is the
dimension of the good forms on `Y_0 = D.spaceY 0`: the identity has the same trace on both. -/
theorem targetDim_eq_finrank_goodForm_spaceW (j : D.LiftIndex) :
    D.targetDim = finrank ℂ (D.GoodForm (D.spaceW j)) := by
  simpa [trace_one] using D.trace_heckeOnGood_eq (D.spaceY 0) (D.spaceW j) 1

end Data

end New
