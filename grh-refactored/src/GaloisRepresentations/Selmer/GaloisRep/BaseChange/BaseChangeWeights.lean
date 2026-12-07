module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.HeckeEigenforms
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.Landherr
public import GaloisRepresentations.Selmer.GaloisRep.BaseChange.GlobalRoot
public import GaloisRepresentations.Selmer.GaloisRep.BaseChange.UnitaryRootQuotients
public import GaloisRepresentations.Existence.Shimura.TraceFormula.DefiniteTrace
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.DeterminantTwistedSchur
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.SchurMatrix

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule Selmer ThetaFunction UnitaryGroups Weil

@[expose] public section

open Exchange

/-!
## Base change of weights and twisted characters at the norm

A weight `κ` (`MatrixAlgebra.Weight`) is a Young diagram `κ.fst` and a power `κ.snd` of the determinant at
each infinite place, and `UnitaryGroups.Space.weightRep` is the representation of the rational unitary
group that it defines.
-/

section BaseChangeWeight

open NumberField Matrix ComplexEmbedding ComplexConjugate Finset Module Fin RingHom Equiv Function

variable {E E' n : Type} [Field E] [Field E'] [Algebra E E'] [IsGalois E E'] [Fintype n]
    {σ : Gal(E'/E)}

/-- The base change of a weight: at an infinite place of `E'`, the diagram and the power of the
determinant that `κ` has at the place of `E` below it. -/
noncomputable def MatrixAlgebra.Weight.baseChange (κ : Weight E) : Weight E' :=
  (fun u ↦ κ.1 (u.comap (algebraMap E E')), fun u ↦ κ.2 (u.comap (algebraMap E E')))

/-- Twisted characters of a base changed weight. For `E'/E` Galois of prime degree `p` with
compatible CM types and `σ ≠ 1` in its Galois group, let `ω` apply `σ` to entries and `ρ` be the
representation of the base change of `κ`. Some `s` satisfies `s * ρ δ = ρ (ω δ) * s`, and when the
twisted norm `δ * ω δ * ⋯ * ω^[p - 1] δ` is the image `j γ` of `γ` over `E`, the trace of `s * ρ δ`
is the character of `κ` at `γ`. -/
lemma Selmer.exists_trace_mul_weightRep_eq_of_twistedNorm_eq [DecidableEq n] (hσ : σ ≠ 1)
    [hp : Fact (finrank E E').Prime] [CMType E] [hCM : CMTypeOver E E'] (κ : Weight E) :
    let j : U (1 : Matrix n n E) →* U (1 : Matrix n n E') :=
      U.map (algebraMap E E') (map_star_CM (algebraMap E E')) (map_one (algebraMap E E').mapMatrix)
    let ω : U (1 : Matrix n n E') →* U (1 : Matrix n n E') := U.mapEnd (map_star_CM σ)
    let ρ : Representation ℂ (U (stdSpace E' n).J) (WeylIndex n κ.baseChange.fst → ℂ) :=
      (stdSpace E' n).weightRep κ.baseChange.fst κ.baseChange.snd
    ∃ s : (WeylIndex n κ.baseChange.fst → ℂ) →ₗ[ℂ] WeylIndex n κ.baseChange.fst → ℂ,
      -- (a) `s` intertwines `ρ` and its twist by `σ`
      (∀ δ : U (stdSpace E' n).J, s * ρ δ = ρ (ω δ) * s) ∧
      -- (b) the twisted character at `δ` is the character of the weight at the norm of `δ`
      ∀ (δ : U (1 : Matrix n n E')) (γ : U (1 : Matrix n n E)),
        twistedNorm ω (Module.finrank E E') δ = j γ →
        (s * ρ δ).trace ℂ (WeylIndex n κ.baseChange.fst → ℂ) =
          ((stdSpace E n).weightRep κ.fst κ.snd γ).trace ℂ (WeylIndex n κ.fst → ℂ) := by
  -- The places of `E'` are pairs (power of `σ`, place of `E`), so `ρ` is the tensor product of the
  -- twists `G l` of the weight `κ` by `σ ^ l`. The operator `s` rotates the factors, and the trace
  -- of `s * ρ δ` is a sum over cycles, the trace of the product of the `G l δ`.
  obtain ⟨k, hE⟩ : ∃ k : ℕ, finrank E E' = k + 1 := Nat.exists_eq_add_one.2 hp.out.pos
  intro j ω ρ
  -- `φ v` extends `(Φ v).comp conj` to `E'`; so does `(Φ u).comp conj` for `u` above `v`.
  let φ (v : InfinitePlace E) : E' →+* ℂ := lift E' ((Φ v).comp conj)
  have h_agree (u : InfinitePlace E') : (φ (u.comap (algebraMap E E'))).comp (algebraMap E E') =
      ((Φ u).comp conj).comp (algebraMap E E') := by
    have hΦ : ∀ x : E, Φ u (algebraMap E E' x) = Φ (u.comap (algebraMap E E')) x := by
      simpa [RingHom.ext_iff] using hCM.eq_chosen_iff (Φ u)
    ext x
    simp [φ, hΦ, starRingEnd_apply (R := E), starRingEnd_apply (R := E')]
  -- Two embeddings that agree on `E` differ by a power of `σ`: `(Φ u).comp conj = φ v ∘ σ ^ i u`.
  have h_pow_bij : Bijective fun l : Fin (k + 1) ↦ σ ^ (l : ℕ) := by
    simpa [← hE] using bijective_pow_of_ne_one_of_prime_finrank hσ
  have h_exists (u : InfinitePlace E') : ∃ l : Fin (k + 1),
      (φ (u.comap (algebraMap E E'))).comp ((σ ^ (l : ℕ) : Gal(E'/E)) : E' →+* E') =
        (Φ u).comp conj :=
    (AlgEquiv.symm_bijective.comp h_pow_bij).surjective.exists.mp
      (exists_comp_symm_eq_of_comp_eq _ _ (h_agree u))
  choose i hi using h_exists
  -- `u ↦ (i u, v)` is injective, so bijective by counting: the infinite places are unramified.
  have h_unram : IsUnramifiedAtInfinitePlaces E E' := ⟨by simp [InfinitePlace.IsUnramified]⟩
  have h_bij : Bijective fun u ↦
      (⟨i u, u.comap (algebraMap E E')⟩ : Σ _ : Fin (k + 1), InfinitePlace E) := by
    refine (Nat.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
    · -- equal pairs give `(Φ u).comp conj = (Φ u').comp conj` by `hi`; cancel `conj`, then `mk_Φ`
      intro u u' h_pair
      grind [mk_Φ, cancel_right, surjective]
    · simp [mul_comm, hE, h_unram.card_infinitePlace]
  let e : InfinitePlace E' ≃ Σ _ : Fin (k + 1), InfinitePlace E := ofBijective _ h_bij
  -- A basis index of `ρ` is a family of `k + 1` basis indices of the weight `κ`.
  let A : WeylIndex n (κ.baseChange : Weight E').fst ≃ (Fin (k + 1) → WeylIndex n κ.fst) :=
    .trans (.symm (.piCongrLeft' _ e.symm)) (.piCurry _)
  -- `G l` is the weight `κ` at the embeddings `φ v ∘ σ ^ l`.
  let G (l : ℕ) : GL n E' →* Matrix (WeylIndex n κ.fst) (WeylIndex n κ.fst) ℂ :=
    (weylRep κ.fst κ.snd).comp (.pi fun v ↦ GeneralLinearGroup.map ((φ v).comp (σ ^ l).toRingHom))
  have h_G_succ (l : ℕ) (δ : U (1 : Matrix n n E')) : G l (ω δ) = G (l + 1) δ := rfl
  have h_tensor (δ : U (1 : Matrix n n E')) :
      ρ δ = toLin' (of fun a b ↦ ∏ l : Fin (k + 1), G l δ (A a l) (A b l)) := by
    refine (LinearMap.ext (stdSpace_weightRep_apply δ)).trans (congrArg _ (ext ?_))
    -- Schur matrices and determinants are products over the places, reindexed by `e`; the two
    -- sides then agree entrywise by the definitions of `e`, `A` and `κ.baseChange`.
    simp [A.forall_congr_left, ← hi, G, weylRep, schur_apply_eq_prod (Φ := InfinitePlace _),
      prod_smul, ← Fintype.prod_sigma', ← e.prod_comp]
    exact fun _ _ ↦ rfl
  have h_norm (m : ℕ) (δ : U (1 : Matrix n n E')) :
      twistedNorm ω (m + 1) δ = δ * twistedNorm ω m (ω δ) := by simp [twistedNorm]
  -- Summing over the inner vertices of a cycle multiplies the matrices.
  have h_cycle (m : ℕ) (δ : U (1 : Matrix n n E'))
      (M : Matrix (WeylIndex n κ.fst) (WeylIndex n κ.fst) ℂ) :
      trace (M * G 0 ((twistedNorm ω m (ω δ) : U (1 : Matrix n n E')) : GL n E')) =
        ∑ x : Fin (m + 1) → WeylIndex n κ.fst,
          M (x (last m)) (x 0) * ∏ l : Fin m, G (l + 1) δ (x l.castSucc) (x l.succ) := by
    induction m generalizing δ M with
    | zero =>
      simp [twistedNorm, trace, reindex_equiv (consEquiv _), Fintype.sum_prod_type_right,
        univ_eq_empty]
    | succ m ih =>
      -- Use `ih` for `ω δ` and `M * G 0 (ω δ)`; by definition `G l (ω δ) = G (l + 1) δ`.
      simp [h_norm, ← (consEquiv fun _ : Fin (m + 2) ↦ _).sum_comp, ← mul_assoc, mul_apply, sum_mul,
        Fintype.sum_prod_type_right, prod_univ_succ, ih]
      rfl
  -- `s` permutes the basis by rotating the index `Fin (k + 1)`.
  refine ⟨(submatrix 1 (A.trans ((finRotate _).piCongrLeft' _)) A).toLin',
    fun (δ : U (1 : Matrix n n E')) ↦ ?_, fun δ γ h_norm_eq ↦ ?_⟩
  · -- Rotate the product; the last factor returns to the first because `σ ^ (k + 1) = 1`.
    simp_rw [h_tensor, End.mul_eq_comp, ← toLin'_mul, mul_submatrix_one, one_submatrix_mul]
    refine congrArg _ (ext fun a b ↦ (Equiv.prod_comp (finRotate _) _).symm.trans ?_)
    simp only [h_G_succ]
    simp [G, val_add, ← hE, ← IsGalois.card_aut_eq_finrank]
  · -- Both traces are the sum of `h_cycle` for `M = G 0 δ`.
    have h_char : ((stdSpace E n).weightRep κ.fst κ.snd γ).trace ℂ (WeylIndex n κ.fst → ℂ) =
        trace (G 0 (j γ)) := by
      simp [LinearMap.ext (g := toLin' _) (stdSpace_weightRep_apply γ), G, φ, j, U.map, weylRep,
        Units.smul_def, comp_def]
    -- by `h_norm_eq`, `j γ = δ * twistedNorm ω k (ω δ)`
    rw [h_char, ← h_norm_eq, hE, h_norm, Subgroup.coe_mul, (G 0).map_mul, h_cycle k δ (G 0 δ)]
    -- the trace of `s * ρ δ` unfolds to the same cycle sum
    simp_rw [h_tensor, End.mul_eq_comp, ← toLin'_mul, trace_toLin'_eq, one_submatrix_mul]
    simp [trace, ← A.symm.sum_comp, prod_univ_succ, ← cycleRange_last]

end BaseChangeWeight
