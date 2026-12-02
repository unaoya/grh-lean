module

public import New.ThetaLift.Characters.LevelPrimeCharacters
public import New.AutomorphicForm.SourceForms.LevelPrimeSourceForms
public import New.ThetaLift.UpperRow.ChainValuation
public import New.ThetaLift.UpperRow.ChainDatumExpansion
public import New.ThetaLift.UpperRow.RankTwistSpaceCharacter
public import New.ThetaLift.UpperRow.RamifiedLiftVanishing

/-!
# Direct lifts and the Up operator at the level prime
-/

@[expose] public section

namespace New.Data

/-! ## Reduction of all lifts to direct lifts at N -/

section ChainAtLevel

open Finset Real IsSplitLevel SemilocalField

variable {P : Parameters} (D : Data P) (ϑ : D.TameChar) [PadicPlace D.N]

/-- Let `φ` be an algebraic form on the definite space `X_j` of rank `n_j = D.n j`, and let `v` be a
vector of the finite part of the Weil representation of `Hom (X_j, X_{j+1})`. For a function `Ψ` of
matrices over `LocProd Σ_N`, the product of the completions at `Σ_N = D.nonInducedPlaces`, write
`θ Ψ` for the theta lift (`D.liftKernel ϑ j`) from `X_j` to `X_{j+1}` by `schrodingerOpAt Ψ v`. Let
`Ψ = liftFn f` be a function `f` of matrices modulo `N`, read on integral matrices and extended by
zero. Let `g`, `k` act on forms by right translation (`algFormRep`) through `embedGL`. Then `θ
(T ↦ Ψ (k⁻¹ T g)) φ = (χ_{n_{j+1}} g / χ_{n_j} k) • k (θ Ψ (g⁻¹ φ))`, where
`χ_r = D.liftCharAtN ϑ (j + 1) r` is `χ (det ·) |det ·| ^ (-r / 2)` for the base change `χ` of the
character of this lift. -/
lemma lift_schrodingerOpAt_comp (j : ℕ) (v : (D.homX j).finitePart)
    (f : Matrix (D.X (j + 1)) (D.X j) (D.nonInducedPlaces → ZMod D.N) → ℂ)
    (g : GL (D.X j) (LocProd D.nonInducedPlaces))
    (k : GL (D.X (j + 1)) (LocProd D.nonInducedPlaces)) (φ : D.FormX j) :
    (D.liftKernel ϑ j).lift (schrodingerOpAt (P := D.nonInducedPlaces)
        (fun T : Matrix (D.X (j + 1)) (D.X j) (LocProd D.nonInducedPlaces) ↦
          liftFn f (k⁻¹.val * T * g.val)) v) φ =
      (D.liftCharAtN ϑ (j + 1) (D.n (j + 1)) g / D.liftCharAtN ϑ (j + 1) (D.n j) k) •
        algFormRep D.columnCount (D.lastEntry (j + 1)) (embedGL k)
          ((D.liftKernel ϑ j).lift (schrodingerOpAt (liftFn f) v)
            (algFormRep D.columnCount (D.lastEntry j) (embedGL g)⁻¹ φ)) := by
  have h_datum : schrodingerOpAt (P := D.nonInducedPlaces)
      (fun T ↦ liftFn f (k⁻¹.val * T * g.val)) v =
      (D.liftCharAtN ϑ (j + 1) (D.n (j + 1)) g / D.liftCharAtN ϑ (j + 1) (D.n j) k) •
        (D.liftKernel ϑ j).ω (embedGL g, embedGL k) (schrodingerOpAt (liftFn f) v) := by
    -- The two `↓` lemmas have to apply before `simp` unfolds the characters and the index types.
    simp [liftKernel_ω, pairWeilFinite_schrodingerOpAt, ↓spaceChar_rankTwist, ↓card_X, smul_smul]
  rw [h_datum, ← (D.liftKernel ϑ j).lift_equivariant (embedGL g)]
  simp [Units.smul_def]

/-- Put a function `Ψ` of matrices at `Σ_N`, written in bases of `L_j` and `L_{j+1}`, on a finite
datum. -/
noncomputable def schrodingerOpAtN (j : ℕ) :
    (Matrix (D.X (j + 1)) (D.X j) (LocProd D.nonInducedPlaces) → ℂ) →ₗ[ℂ]
      Module.End ℂ (D.homX j).finitePart :=
  LinearMap.llcomp ℂ _ _ _ ((D.liftKernel ϑ j).ω (D.diagPointN j, D.diagPointN (j + 1))) ∘ₗ
    schrodingerOpAt

/-- Complex scalars on forms commute. A shortcut for instance search. -/
local instance smulCommClass_formX (j : ℕ) : SMulCommClass ℂ ℂ (D.FormX j) :=
  ⟨fun a b φ ↦ Subtype.ext (smul_comm a b φ.1)⟩

/-- The lift from `X_j` to `X_{j+1}` by `v` with the function `Ψ` at `Σ_N`, written in bases of
`L_j` and `L_{j+1}`, as a linear map in `Ψ`. -/
noncomputable def liftAtN (j : ℕ) (v : (D.homX j).finitePart) :
    (Matrix (D.X (j + 1)) (D.X j) (LocProd D.nonInducedPlaces) → ℂ) →ₗ[ℂ]
      D.FormX j →ₗ[ℂ] D.FormX (j + 1) :=
  (D.liftKernel ϑ j).lift ∘ₗ LinearMap.applyₗ v ∘ₗ D.schrodingerOpAtN ϑ j

/-- `D.liftAtN ϑ j v Ψ φ` is computed in three steps. First translate `φ` on the right
(`algFormRep`) by `δ_j⁻¹`. Then apply the lift of the kernel `D.liftKernel ϑ j` by
`schrodingerOpAt Ψ v`. Finally translate on the right by `δ_{j+1} = D.diagPointN (j + 1)`. -/
lemma liftAtN_apply (j : ℕ) (v : (D.homX j).finitePart)
    (Ψ : Matrix (D.X (j + 1)) (D.X j) (LocProd D.nonInducedPlaces) → ℂ) (φ : D.FormX j) :
    D.liftAtN ϑ j v Ψ φ =
      algFormRep D.columnCount (D.lastEntry (j + 1)) (D.diagPointN (j + 1))
      ((D.liftKernel ϑ j).lift (schrodingerOpAt Ψ v)
        (algFormRep D.columnCount (D.lastEntry j) (D.diagPointN j)⁻¹ φ)) := by
  simp [← (D.liftKernel ϑ j).lift_equivariant (D.diagPointN j), liftAtN, schrodingerOpAtN]

/-- Let `v` be in the finite part of the Weil representation of `Hom (X_j, X_{j+1})`, and let
`L Ψ = D.liftAtN ϑ j v Ψ` be the theta lift, for the tame character `ϑ`, from forms on `X_j` to
forms on `X_{j+1}` by `v` with the function `Ψ` of matrices at `Σ_N = D.nonInducedPlaces`. Then the
two rules of `LiftLaw` hold:
* `b ∘ L (liftFn (T ↦ f (b T a))) ∘ a = L (liftFn f)` for integral invertible `a`, `b` and every
  function `f` of matrices modulo `N`;
* `d ∘ L lastRowDatum = γ • L directDatum ∘ d`, where `d = diagNInv = diag (1, …, 1, N⁻¹)`,
  `γ = D.upCommutationFactor ϑ j`, and the two data are the indicators of the integral matrices
  whose last row, respectively last column, is the last basis vector modulo `N`. -/
lemma liftLaw_liftAtN (j : ℕ) (v : (D.homX j).finitePart) :
    LiftLaw (D.formRepAtN j) (D.formRepAtN (j + 1)) (D.liftAtN ϑ j v)
      (D.upCommutationFactor ϑ j) where
  integral_equivariant a b f φ := by
    -- The characters are unramified above `N`, so trivial on integral matrices.
    have h_unr {n : Type} [Fintype n] [DecidableEq n] (r : ℕ) (g : GL n O) :
        D.liftCharAtN ϑ (j + 1) r (inclGL g) = 1 := by
      rw [liftCharAtN, ← D.spaceChar_rankTwist ϑ 0]
      exact detCharAt_inclGL _ (fun w hw ↦
        D.charUnramifiedAt_rankTwist_of_N_mem _ _ _ w (natCast_level_mem _ hw)) ..
    rw [liftAtN_apply, liftAtN_apply, liftFn_comp_mul, ← inv_inv (inclGL b),
      D.lift_schrodingerOpAt_comp]
    simp [conjEmbedGL, h_unr]
  diagNInv_lastRowDatum φ := by
    rw [liftAtN_apply, liftAtN_apply, ← funext lastRowDatum_conj_diagNInv]
    simp only [lastRowDatum, D.lift_schrodingerOpAt_comp]
    simp [upCommutationFactor, conjEmbedGL, Units.smul_def, smul_smul, div_mul_eq_mul_div]

attribute [local irreducible] IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
open scoped Classical in
/-- Let `D.liftKernel ϑ j` be the theta kernel from `X_j` to `X_{j+1}` for the tame character `ϑ`,
and let `v j` be in the finite part of the Weil representation of `Hom (X_j, X_{j+1})`. Let `π` be
the integer of `E` with `π π̄ = N`. The places `D.piNPlaces` dividing `π`, like those of
`Σ_N = D.nonInducedPlaces`, give with their conjugates all places above `N`. Project the `v j` on
the vacuum at these places (`vacuumProjFinPart`), glue `v (2 i)` and `v (2 i + 1)` to one tensor
(`gluedDoubleLiftDatum`), and take the double lift `X_{2i} → X_{2i+1} → X_{2i+2}`: `liftInPairs`
sends a pure tensor to the composite of the two lifts. The result is `gluedFactor`, a product of two
values of the lift characters at matrices `diag (1, …, 1, N)`, times a sum over the vectors `y`
modulo `N` at `Σ_N`, followed by the action of `diagNInv = diag (1, …, 1, N⁻¹)`. The term for `y` is
the lift `liftAtN` by `lastColDatum y`, the indicator of the integral matrices with last column `y`
modulo `N`, followed by the lift by `charDatum y`, the character `ψ_N` of the last row paired with
`y`. -/
lemma liftInPairs_gluedDoubleLiftDatum (v : ∀ j : ℕ, (D.homX j).finitePart) (i : ℕ) :
    TensorChain.liftInPairs (fun j : ℕ ↦ (D.liftKernel ϑ j).lift) i
        (D.gluedDoubleLiftDatum (fun j : ℕ ↦ (D.homX j).vacuumProjFinPart D.piNPlaces (v j)) i) =
      (D.gluedFactor ϑ i : ℂ) • (D.formRepAtN (2 * i + 1 + 1)).ρ diagNInv ∘ₗ
        ∑ y : D.X (2 * i + 1) → D.nonInducedPlaces → ZMod D.N,
          D.liftAtN ϑ (2 * i + 1) (v (2 * i + 1)) (charDatum y) ∘ₗ
          D.liftAtN ϑ (2 * i) (v (2 * i)) (lastColDatum y) := by
  -- Move the two matrices `diagN` out of the data, at the cost of one character value each. The
  -- points `δ_{2i+1}` then cancel between the two lifts.
  let ρ : Representation ℂ (Gf D.E (D.X (2 * i + 1))) (D.FormX (2 * i + 1)) :=
    algFormRep D.columnCount (D.lastEntry (2 * i + 1))
  have h_first (f : Matrix (D.X (2 * i + 1)) (D.X (2 * i)) (D.nonInducedPlaces → ZMod D.N) → ℂ)
      (φ : D.FormX (2 * i)) :
      (D.liftKernel ϑ (2 * i)).lift (schrodingerOpAt (P := D.nonInducedPlaces) (fun T ↦ liftFn f
          (T * (diagN (P := D.nonInducedPlaces) (D.InitIndex (2 * i)) D.piNPlaces).val)) (v _)) φ =
        D.liftCharAtN ϑ (2 * i + 1) (D.n (2 * i + 1)) (diagN (D.InitIndex (2 * i)) D.piNPlaces) •
          ρ (D.diagPointN (2 * i + 1))⁻¹ (D.liftAtN ϑ (2 * i) (v (2 * i)) (liftFn f) φ) := by
    simpa [ρ, liftAtN_apply] using D.lift_schrodingerOpAt_comp ϑ _ _ f (diagN _ D.piNPlaces) 1 φ
  have h_second
      (f : Matrix (D.X (2 * i + 1 + 1)) (D.X (2 * i + 1)) (D.nonInducedPlaces → ZMod D.N) → ℂ)
      (ψ : D.FormX (2 * i + 1)) :
      (D.liftKernel ϑ (2 * i + 1)).lift (schrodingerOpAt (P := D.nonInducedPlaces)
          (fun R ↦ liftFn f ((diagN (P := D.nonInducedPlaces) (D.InitIndex (2 * i + 1 + 1))
            (D.nonInducedPlaces \ D.piNPlaces)).val * R)) (v (2 * i + 1))) ψ =
        D.liftCharAtN ϑ (2 * i + 2) (D.n (2 * i + 1))
            (diagN (D.InitIndex (2 * i + 2)) (D.nonInducedPlaces \ D.piNPlaces)) •
          (D.formRepAtN (2 * i + 1 + 1)).ρ diagNInv (D.liftAtN ϑ (2 * i + 1) (v (2 * i + 1))
            (liftFn f) (ρ (D.diagPointN (2 * i + 1)) ψ)) := by
    -- The matrix `diagN` for all of `Σ_N` is the one moved here times the one of `δ_{2i+2}`.
    simpa [ρ, liftAtN_apply, conjEmbedGL, diagN_eq_sdiff_mul D.piNPlaces] using
      D.lift_schrodingerOpAt_comp ϑ _ _ f 1 (diagN _ (D.nonInducedPlaces \ D.piNPlaces))⁻¹ ψ
  -- The glued datum is a sum over `y` of tensors of the two kinds of data treated above.
  refine LinearMap.ext fun φ ↦ ?_
  rw [gluedDoubleLiftDatum,
    D.isSplitLevel_nonInducedPlaces.doubleLiftGluing_eq_sum_schrodingerOpAt
      D.isSplitLevel_piNPlaces]
  simp only [map_sum, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, smul_sum,
    TensorChain.liftInPairs_tmul, lastColDatum, charDatum, h_first, h_second]
  simp [ρ.self_inv_apply, gluedFactor, smul_smul, Units.smul_def]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
/-- The product of the scalar factors in the double lifts and the commutations of Up. -/
noncomputable def gluedDoubleLiftChainFactor : ℂ :=
  ∏ i ∈ range (D.ϱ + 1), D.gluedFactor ϑ i *
    #(primitiveVectors (P := D.nonInducedPlaces) (N := D.N) (D.X (2 * i + 1))) •
      ∏ l ∈ range (2 * i + 2), (D.upCommutationFactor ϑ l : ℂ)

/-- The norm of the scalar for the whole chain is at most the product of the norms of its
gluing factors. The integer counts and the commutation factors of `Up` have norm at most one. -/
lemma norm_gluedDoubleLiftChainFactor_le_prod :
    ‖ιₚ (D.gluedDoubleLiftChainFactor ϑ)‖ ≤
      ∏ i ∈ range (D.ϱ + 1), ‖ιₚ (D.gluedFactor ϑ i)‖ := by
  have h_up (j : ℕ) : ‖ιₚ (D.upCommutationFactor ϑ j)‖ ≤ 1 := by
    simpa [upCommutationFactor, div_le_one₀, field] using
      norm_detCharAt_diagN_anti (D.n_mono j.le_succ)
  unfold gluedDoubleLiftChainFactor
  simp only [map_prod, map_mul, norm_prod, norm_mul, nsmul_eq_mul, map_natCast]
  grw [IsUltrametricDist.norm_natCast_le_one, h_up]
  simp

/-- On a ramified source form, the chain with glued data is the direct chain after the indicated
power of `Up`, multiplied by the product of the scalar factors. -/
lemma doubleLiftChain_eq_smul_chain
    (v : ∀ j : ℕ, (D.homX j).finitePart) (φ : D.SourceForm) (h_ram : φ ∈ D.RamifiedSourceForm) :
    doubleLiftChain (D.liftKernel ϑ)
        (D.gluedDoubleLiftDatum fun j : ℕ ↦ Space.vacuumProjFinPart (homX j) D.piNPlaces (v j))
          (D.ϱ + 1) φ =
      D.gluedDoubleLiftChainFactor ϑ •
        chain (D.liftKernel ϑ) (fun j : ℕ ↦ D.schrodingerOpAtN ϑ j directDatum (v j))
          (2 * (D.ϱ + 1)) ((upOperator (D.formRepAtN 0) ^ (D.ϱ + 1)) φ) := by
  unfold gluedDoubleLiftChainFactor
  rw [doubleLiftChain, funext (D.liftInPairs_gluedDoubleLiftDatum ϑ v)]
  exact compUpTo_gluedLift_eq_smul D.formRepAtN (fun j ↦ D.liftLaw_liftAtN ϑ j (v j))
    (D.mem_ramified_of_mem_ramifiedSourceForm h_ram) (D.ϱ + 1)

section WeightBound

open Matrix NumberField

seal Finset.univ in
open scoped Classical in
private lemma norm_detCharAt_diagN_le_liftWeights (i k j : ℕ) (S : Finset (FinPlace D.E)) :
    ‖ιₚ (detCharAt (D.chainChar ϑ i).baseChange k
      (diagN (P := D.nonInducedPlaces) (D.InitIndex j) S))‖ ≤
      ∏ τ : D.Φ, (D.N : ℝ) ^ (if star (D.inducedPlace τ) ∈ S then D.liftWeight i τ else 0) := by
  have h_place (τ : D.Φ) :
      ‖adeleExtension (ιₚ.comp (Φ τ)) (G.det (s := 1) (1, D.diagPoint j S)).1.2‖ ^
        (D.liftWeight i τ : ℤ) =
        (D.N : ℝ) ^ (if star (D.inducedPlace τ) ∈ S then D.liftWeight i τ else 0) := by
    have h_det : adeleExtension (ιₚ.comp (Φ τ)) (G.det (s := 1) (1, D.diagPoint j S)).1.2 =
        ((diagGL fun l : D.X j ↦ if l.isLeft then 1
          else if star (D.inducedPlace τ) ∈ S then .mk0 ↑D.N NeZero.out else 1)⁻¹).1.det := by
      erw [G.det_snd, ← star_star (det _), adeleExtension_star, ← det_conjTranspose,
        ← U.inv_val_eq_conjTranspose, RingHom.map_det]
      exact congrArg (fun g : GL (D.X j) ℂ_[D.N] ↦ g⁻¹.1.det)
        (D.map_adeleExtension_diagPoint j S τ)
    rw [h_det]
    split <;> simp [norm_p_eq_inv]
  grw [norm_detCharAt_diagN_anti (n' := D.InitIndex j) bot_le, ← atPlaces_embedGL (diagN ..)]
  suffices ‖ιₚ ((D.chainChar ϑ i).baseChange.1 (detOn D.nonInducedPlaces (D.diagPoint j S).1))‖ ≤
      ∏ τ : D.Φ, (D.N : ℝ) ^ (if star (D.inducedPlace τ) ∈ S then D.liftWeight i τ else 0) by
    simpa [detCharAt, -atPlaces_embedGL] using this
  erw [D.hasWeight_liftChar.norm_padic_eq_prod ιₚ _ (unitary _).one_mem.2,
    ← G.detFin_of_mem_supportedOn (s := 1) isConjDisjoint (embedGL_mem_supportedOn _)]
  exact (prod_congr rfl fun τ _ ↦ by simpa using h_place τ).le

open scoped Classical in
/-- The exponent for a glued pair of lifts. At each conjugate induced place, use the weight of
the first lift on `piNPlaces` and the weight of the second lift on its complement. -/
noncomputable def gluedPairLiftWeightSum (i : ℕ) : ℕ :=
  ∑ τ : D.Φ, if star (D.inducedPlace τ) ∈ D.piNPlaces then D.liftWeight (2 * i + 1) τ
    else D.liftWeight (2 * i + 2) τ

private lemma norm_gluedFactor_le_liftWeights (i : ℕ) :
    ‖ιₚ (D.gluedFactor ϑ i)‖ ≤ (D.N : ℝ) ^ D.gluedPairLiftWeightSum i := by
  classical
  grw [gluedFactor, Units.val_mul, map_mul, norm_mul,
    D.norm_detCharAt_diagN_le_liftWeights ϑ, D.norm_detCharAt_diagN_le_liftWeights ϑ,
    ← prod_mul_distrib]
  calc
    _ = ∏ τ : D.Φ, (D.N : ℝ) ^ (if star (D.inducedPlace τ) ∈ D.piNPlaces
        then D.liftWeight (2 * i + 1) τ else D.liftWeight (2 * i + 2) τ) := by
      refine prod_congr rfl fun τ _ ↦ ?_
      by_cases hτ : star (D.inducedPlace τ) ∈ D.piNPlaces <;> simp [nonInducedPlaces, hτ]
    _ ≤ (D.N : ℝ) ^ D.gluedPairLiftWeightSum i := by
      unfold gluedPairLiftWeightSum
      rw [prod_pow_eq_pow_sum]

/-- A bound for the scalar of the direct chain at the level prime, with the actual weights of
each glued pair in the exponent. -/
lemma norm_gluedDoubleLiftChainFactor_le_liftWeights :
    ‖ιₚ (D.gluedDoubleLiftChainFactor ϑ)‖ ≤
      (D.N : ℝ) ^ (∑ i ∈ range (D.ϱ + 1), D.gluedPairLiftWeightSum i) := by
  calc
    _ ≤ ∏ i ∈ range (D.ϱ + 1), ‖ιₚ (D.gluedFactor ϑ i)‖ :=
      D.norm_gluedDoubleLiftChainFactor_le_prod ϑ
    _ ≤ ∏ i ∈ range (D.ϱ + 1), (D.N : ℝ) ^ D.gluedPairLiftWeightSum i :=
      prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ D.norm_gluedFactor_le_liftWeights ϑ i
    _ = _ := by rw [prod_pow_eq_pow_sum]

end WeightBound

/-- **All lifts become direct.** Let `m = 2 (ϱ + 1)` be the number of lifts, `f` the number of
infinite places of `E` and `b` the weight of the data `D`. There is a scalar `c` with
`‖ιₚ c‖ ≤ N ^ (m f b)` such that the following holds for all finite data `v j` of
`Hom (X_j, X_{j+1})` and all forms `φ` on `X_0` of level `levelX 0` that are ramified. The composite
`doubleLiftChain` of the `ϱ + 1` double lifts, whose data are glued from the projections of the
`v j` on the vacuum above `N`, sends `φ` to `c` times the image of `Up ^ (ϱ + 1) φ` under the
composite `chain` of the `m` direct lifts. -/
lemma gluedDoubleLiftChainFactor_spec :
    let c := D.gluedDoubleLiftChainFactor ϑ
    ‖ιₚ c‖ ≤ D.N ^ (D.m * D.f * D.b) ∧
    ∀ (v : ∀ j : ℕ, (D.homX j).finitePart) (φ : D.SourceForm), φ ∈ D.RamifiedSourceForm →
      doubleLiftChain (D.liftKernel ϑ)
          (D.gluedDoubleLiftDatum fun j : ℕ ↦ Space.vacuumProjFinPart (homX j) D.piNPlaces (v j))
            (D.ϱ + 1) φ =
        c • chain (D.liftKernel ϑ) (fun j : ℕ ↦ D.schrodingerOpAtN ϑ j directDatum (v j))
          (2 * (D.ϱ + 1))
          ((upOperator (D.formRepAtN 0) ^ (D.ϱ + 1)) φ) := by
  refine ⟨?_, D.doubleLiftChain_eq_smul_chain ϑ⟩
  have h_m := D.m_eq_two_mul_varrho_add_two
  have h_pair (i : ℕ) (hi : i ∈ range (D.ϱ + 1)) :
      (D.gluedPairLiftWeightSum i : ℝ) ≤ D.f * (2 * D.b) := by
    classical
    have hi' := mem_range_succ_iff.1 hi
    simp only [gluedPairLiftWeightSum, Nat.cast_sum, Nat.cast_ite]
    calc
      _ ≤ ∑ _τ : D.Φ, 2 * D.b := by
        refine sum_le_sum fun τ _ ↦ ?_
        split
        · exact D.liftWeight_le_two_mul_b (by omega) τ
        · exact D.liftWeight_le_two_mul_b (by omega) τ
      _ = _ := by simp
  have h_exp : (↑(∑ i ∈ range (D.ϱ + 1), D.gluedPairLiftWeightSum i) : ℝ) ≤ D.m * D.f * D.b := by
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ _i ∈ range (D.ϱ + 1), (D.f : ℝ) * (2 * D.b) := sum_le_sum h_pair
      _ = _ := by
        simp [h_m]
        ring
  refine (D.norm_gluedDoubleLiftChainFactor_le_liftWeights ϑ).trans ?_
  rw [← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le (by exact_mod_cast NeZero.one_le (n := D.N)) h_exp

end ChainAtLevel

section ValuationAtLevel

open Real Matrix GeneralLinearGroup IsSplitLevel Function

variable {P : Parameters} (D : Data P) [PadicPlace D.N]

/-- Let `π` be the integer of `E` with `π π̄ = N`, and let `ω` be the Weil action of the finite
unitary groups of `X_j` and `X_{j+1}` on the finite data `v` of the theta kernel
`D.liftKernel ϑ j`. The operator `D.schrodingerOpAtN ϑ j directDatum` puts on `v`, at
`Σ_N = D.nonInducedPlaces`, the indicator of the integral matrices whose last column is the last
basis vector modulo `N`, in bases of the lattices `L_j`, `L_{j+1}` of integral vectors with last
coordinate divisible by `π`. It commutes with `ω (a, b)` for `a`, `b` in the levels `levelX` of
`X_j` and `X_{j+1}`, whose elements have last row congruent to `(0, …, 0, 1)` modulo `π`. -/
lemma omega_schrodingerOpAtN_directDatum (ϑ : D.TameChar) (j : ℕ) (v : (D.homX j).finitePart)
    (a : D.levelX j) (b : D.levelX (j + 1)) :
    (D.liftKernel ϑ j).ω (a, b) (D.schrodingerOpAtN ϑ j directDatum v) =
      D.schrodingerOpAtN ϑ j directDatum ((D.liftKernel ϑ j).ω (a, b) v) := by
  -- In bases of `L_j` and `L_{j+1}`, the parts `part a` and `part b` of `a` and `b` at `Σ_N`
  -- stabilise the standard marked lattices, so they fix the direct datum.
  let part {i : ℕ} (k : D.levelX i) : GL (D.X i) (LocProd D.nonInducedPlaces) :=
    atPlaces D.nonInducedPlaces ((D.diagPointN i)⁻¹ * k.1 * D.diagPointN i)
  have h_fix (S : Matrix (D.X (j + 1)) (D.X j) (LocProd D.nonInducedPlaces)) :
      directDatum ((part b)⁻¹.1 * S * (part a).1) = directDatum S :=
    directDatum_mul_mul_of_mem_mirabolic (D.atPlaces_conj_mem_mirabolic a)
      (D.atPlaces_conj_mem_mirabolic b) S
  -- Move the points `δ_j = diagPointN j` and `δ_{j+1}` into the function; the factor is the same
  -- on both sides. After `simp` the goal is an equation of two operators applied to `v`.
  ext1
  simp [schrodingerOpAtN, liftKernel_ω, directDatum, lastColDatum, pairWeilFinite_schrodingerOpAt,
    smul_left_cancel_iff, -coe_units_inv]
  dsimp [schrodingerOpAt, comp_def]
  -- The integral pair `(a, b)` passes through the operator and acts on its function.
  have h_int {i : ℕ} (k : D.levelX i) : k.1 ∈ stdLevel D.E (D.X i) :=
    levelOf_le_stdLevel (D.mem_levelX.1 k.2).1
  rw [pairWeil_schrodingerOp_of_mem isConjDisjoint (hΨ := isSchwartzBruhat_liftFn_mul ..) (h_int a)
    (h_int b)]
  refine congrArg (Space.schrodingerOp _ _ · _)
    (funext fun x ↦ .trans (congrArg directDatum ?_) (h_fix _))
  have h_left : (b.1.1.1)⁻¹.map (evalPlaces D.nonInducedPlaces) =
      (atPlaces D.nonInducedPlaces b.1).1⁻¹ := by
    rw [← coe_units_inv (atPlaces _ _), ← map_inv, ← coe_units_inv b.1.1]
    rfl
  have h_right : a.1.1.1.map (evalPlaces _) = (atPlaces D.nonInducedPlaces a.1).1 := rfl
  simp [part, h_left, h_right, Matrix.mul_assoc, -val_map_apply]

end ValuationAtLevel

end New.Data

end
