module

public import KeyTheorems.Exchange.TopOfTower.ParabolicThetaTerms
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.IntegralHyperbolicFrames
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.IsotropicLeviRadical
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.IsotropicSplitting
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.AdelicWittExtension

/-!
# Parabolic theta data and standard terms

Equal-rank theta integrals and finite-level coordinates give the standard row and column
terms used in parabolic periods. ParabolicThetaTerms supplies the pointwise local datum identity.
-/

open Analysis ClassField MatrixAlgebra NumberFields UnitaryGroups Weil DiscreteSeries

@[expose] public section

namespace Exchange
open Analysis.Exchange DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange UnitaryGroups.Exchange Weil.Exchange

open Matrix WeilData MeasureTheory SemilocalField Fintype Space Splitting RingHom

variable {E : Type} [Field E] [CMType E] [WeilData E] {n a b m : Type} [Fintype n]
  [DecidableEq n] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype m]
  [DecidableEq m] {s : n → ℤˣ} {t : a → ℤˣ} {t' : b → ℤˣ} {r : m → ℤˣ} (X : Space E m r)
  {W₁ : Space E n s} {W : Space E a t} (D : X.Splitting W₁ b) (D₁ : W₁.Splitting W Unit)
  [IsBaseAdapted D] (V : Space E a t) (V' : Space E b t') {μ : NumberField.InfinitePlace E → ℤ}
  (𝔠 : SplitTameChar E μ)

/-- Equal ranks: let `W₁` have even rank and let the adapted splitting `D₁` split a hyperbolic plane
off `W₁`. For a tame character `𝔠`, the theta integral `ramifiedThetaIntegral` with both spaces equal to `W₁`,
on a real Schwartz vector `v` and the datum `χ⁻¹ ∘ det` at the ramified places
(`stdColDatum 𝔠.semilocalChar 1`), is constant on `U(W₁)`.
Its constant term along `D₁` is independent of the scalar variable, so it is evaluated at the identity. -/
theorem equalRankRamifiedThetaIntegral_isConstant [IsBaseAdapted D₁] {v : PairFock E s s}
    (hn : 2 ∣ card n) (hv : IsSchwartzVector v) (g : G E s) :
    ramifiedThetaIntegral W₁ W₁ 𝔠 v (stdColDatum 𝔠.semilocalChar 1) g = ramifiedThetaIntegral W₁ W₁ 𝔠 v
      (stdColDatum 𝔠.semilocalChar 1) 1 := by
  -- The theta integral `F` is automorphic and right invariant at `𝔠.ramifiedPlaces` and under
  -- `stdLevel` off `𝔠.ramifiedPlaces`. Its constant term along `D₁` at `D₁.levi (u, x)` does not
  -- depend on `u`, so it is constant by `IsAutFunction.apply_eq_apply_one`.
  let d := card a / 2
  have hd : card a = 2 * d := by grind [D₁.card_eq]
  let σ : Empty ⊕ n ≃ n := .emptySum Empty n
  let F₀ := planeConstantTerm 𝔠 W₁ D₁ σ v (0 : Matrix Empty a (LocProd 𝔠.ramifiedPlaces)) 1
  have hF₀ (u : (𝔸 E)ˣ) (x : G E t) :
      planeConstantTerm 𝔠 W₁ D₁ σ v (0 : Matrix Empty a (LocProd 𝔠.ramifiedPlaces)) u x = F₀ x := by
    obtain ⟨f₀, hf₀, h₀, h_top⟩ := exists_lineStabilizerTest (E := E) (t' := s)
    have h_plane := planeConstantTerm_eq_thetaLarge_cone_of_test D₁ D₁ σ (.emptySum Empty a)
      ⟨d, hd⟩ μ (z := d) (by dsimp [d]; omega) f₀ hf₀ h₀ h_top
    have h_value := (h_plane.2 𝔠).2 v hv 0 nofun
    exact (h_value u x (.inr rfl)).trans (h_value 1 x (.inl rfl)).symm
  let M := sameSectionSecondProjection 𝔠 σ
  obtain ⟨𝒟, h𝒟, h_diff⟩ :=
    exists_equivariantLift_for_ramifiedThetaDifference W₁ W₁ (stdSpace E Empty) 𝔠 σ hn hv
      Fock.isSchwartzVector_vacVector 0
  set F : G E s → ℂ := ramifiedThetaIntegral W₁ W₁ 𝔠 v (stdRowDatum σ 𝔠.semilocalChar 0) with hF
  obtain ⟨h_mem, h_val⟩ : stdColDatum 𝔠.semilocalChar 0 ∈ M ∧ 𝒟 (stdColDatum 𝔠.semilocalChar 0) =
    F := by
    simpa using h_diff (.of_discrete _) (areMatched_stdRowDatum_stdColDatum (s := 0) σ nofun)
  -- At `𝔠.ramifiedPlaces`, matrices with no column are all equal, and the factor is `1`.
  have h_on (k : Gf E n) (hk : k ∈ Gf.supportedOn n 𝔠.ramifiedPlaces) (x : G E s) :
    F (x * (1, k)) = F x := by
    obtain ⟨-, h_law⟩ := h𝒟.map_translate h_mem k hk
    simpa [h_val, fun y : Matrix n Empty (LocProd 𝔠.ramifiedPlaces) ↦
      Subsingleton.elim ((atPlaces 𝔠.ramifiedPlaces k).val * y) y] using h_law x
  have h_off : HasLevel F (stdLevel E n ⊓ Gf.trivialOn n 𝔠.ramifiedPlaces) := by
    simpa only [h_val] using h𝒟.invariant_off _ h_mem
  have h_aut : IsAutFunction W₁ F := by simpa only [h_val] using h𝒟.isAutFunction h_mem
  have h_datum : stdRowDatum σ 𝔠.semilocalChar (0 : Matrix Empty n (LocProd 𝔠.ramifiedPlaces)) =
      stdColDatum 𝔠.semilocalChar (1 : Matrix n n (LocProd 𝔠.ramifiedPlaces)) := rfl
  rw [← h_datum, ← hF]
  refine h_aut.apply_eq_apply_one D₁ 𝔠.nonempty h_on h_off (fun h_left ↦ ⟨F₀, fun u x ↦ ?_⟩) g
  -- If `F` is invariant under the radical, it equals its constant term.
  have h_scalar : GeneralLinearGroup.scalar Unit u.det = u := by ext : 2; simp
  simp [← hF₀ u.det x, planeConstantTerm, ← hF, h_left, h_scalar]

omit [WeilData E] in
/-- The image in `U(V' ⊕ W₁)` of the group `W₁.Γ` of rational points of the second summand consists
of the rational points of the sum that fix the first block of columns `(1; 0)`. -/
lemma mem_map_sum_iff_fixes_cols (k : G E (t' ⊕ᵥ s)) :
    k ∈ W₁.Γ.map (G.sum.comp (MonoidHom.inr (G E t') (G E s))) ↔
      ∃ γ : U (V'.sum W₁).J,
        γ.val.val * fromRows (1 : Matrix b b E) (0 : Matrix n b E) = fromRows 1 0 ∧
        (V'.sum W₁).ratEmbed γ = k := by
  have h_fixes (γ : U (fromBlocks V'.J 0 0 W₁.J)) : (∃ w : U W₁.J, U.sum rfl (1, w) = γ) ↔
      γ.val.val * fromRows (1 : Matrix b b E) (0 : Matrix n b E) = fromRows 1 0 := by
    have h_cols : γ.val.val * fromRows (1 : Matrix b b E) (0 : Matrix n b E) =
        γ.val.val.toCols₁ := by ext; simp [Matrix.mul_apply, Matrix.one_apply]
    simpa only [h_cols] using (MatrixAlgebra.U.exists_sum_eq_iff_toCols_eq rfl).2 V'.isUnit_J
  -- the form of `V'.sum W₁` is `fromBlocks V'.J 0 0 W₁.J` by definition
  erw [← exists_congr fun γ ↦ and_congr_left' (h_fixes γ)]
  simp [Γ, sum_ratEmbed, -Subtype.exists]

omit [WeilData E] [Fintype b] [DecidableEq b] in
/-- The finite part of `k⁻¹ Y` is the inverse of the finite component of `k` times the finite part
of `Y`. -/
lemma map_snd_adeleMatrix_inv_mul (k : G E t) (Y : Matrix a b (𝔸 E)) :
    (k⁻¹.adeleMatrix * Y).map Prod.snd =
      ((k.2⁻¹ : GL a (𝔸f E)) : Matrix a a (𝔸f E)) * Y.map Prod.snd :=
  Matrix.map_mul (f := RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E))

/-- Let `Y k` be unitary at the finite places, with `k` in `GL_b(Ô E)`. Suppose that the finite part
of the inverse of `(y ⊕ y') (h, u)` maps the columns `(Y, 0)` to integral ones. Then some block
diagonal translate of `u` lies in `stdLevel`, the stabiliser of the standard lattice. -/
lemma exists_blockSumOne_mul_mem_stdLevel {Y : GL b (𝔸 E)} {k : GL b (𝔸f E)}
    (hk : k ∈ intGL b (Ô E))
    (hY : Y.map (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E)) * k ∈ U 1) {y : G E t'}
    {y' : G E s} {h : GInf E (t' ⊕ᵥ s)} {u : U (1 : Matrix (b ⊕ n) (b ⊕ n) (𝔸f E))}
    (h_int : IsIntMatrix (Ô E) (((G.sum (y, y') * (h, u))⁻¹.adeleMatrix *
      fromRows Y.val (0 : Matrix n b (𝔸 E))).map Prod.snd)) :
    ∃ u₀ : U (1 : Matrix b b (𝔸f E)) × U (1 : Matrix n n (𝔸f E)),
      U.blockSumOne u₀ * u ∈ stdLevel E (b ⊕ n) := by
  -- Witt's theorem over `Ô E`: some `g₀ ∈ stdLevel` moves the first columns `Z` of `u⁻¹ w` to
  -- those of `1`, so `g₀ u⁻¹ w` lies in the second block.
  rw [map_snd_adeleMatrix_inv_mul] at h_int
  let Yk : Gf E b := ⟨Y.map (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E)) * k, hY⟩
  let w : Gf E b × Gf E n := (y.2⁻¹ * Yk, y'.2⁻¹)
  let Z : Matrix (b ⊕ n) b (𝔸f E) := fun j i ↦ (u⁻¹ * U.blockSumOne w).val.val j (Sum.inl i)
  let Z₀ : Matrix (b ⊕ n) b (𝔸f E) := fromRows 1 0
  have hZ_int : IsIntMatrix (Ô E) Z := by
    simpa [Z, w, Yk, G.sum, U.sum, blockGL, IsIntMatrix, ← fromCols_fromRows_eq_fromBlocks,
      Matrix.mul_assoc, fromRows_map, fromCols_mul_fromRows] using h_int.mul hk.isIntMatrix
  have hZ_orth : Zᴴ * (1 : Matrix (b ⊕ n) (b ⊕ n) (𝔸f E)) * Z = 1 :=
    (congrArg toBlocks₁₁ (u⁻¹ * U.blockSumOne w).prop).trans (by simp [← fromBlocks_one])
  have hZ₀_int : IsIntMatrix (Ô E) Z₀ := by simp [Z₀, IsIntMatrix, ite_mem, Matrix.one_apply]
  have hZ₀_orth : Z₀ᴴ * (1 : Matrix (b ⊕ n) (b ⊕ n) (𝔸f E)) * Z₀ = 1 := by
    simp [Z₀, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
  obtain ⟨g₀, hg₀, h_cols⟩ : ∃ g₀ ∈ stdLevel E (b ⊕ n), g₀.val.val * Z = Z₀ :=
    witt_Ô_of_orthonormal hZ_orth hZ₀_orth hZ_int hZ₀_int
  obtain ⟨w', hw'⟩ : ∃ w' : Gf E n, U.blockSumOne (1, w') = g₀ * (u⁻¹ * U.blockSumOne w) :=
    ((MatrixAlgebra.U.exists_sum_eq_iff_toCols_eq fromBlocks_one).2 isUnit_one).mpr h_cols
  have h_eq : U.blockSumOne ((1, w') / w) * u = g₀ := by
    rw [map_div, hw', ← mul_assoc, mul_div_cancel_right, inv_mul_cancel_right]
  exact ⟨(1, w') / w, by rwa [h_eq]⟩

open scoped Classical in
/-- Let `x` in `GL_b(𝔸_f)` have integral entries. The vector of `𝒮(Hom(W₁, V' ⊕ W₁))` given at the
places `𝔠.ramifiedPlaces` by `y ↦ ε χ⁻¹(det ((x; 0) | y))` on integral `y` is `ε χ⁻¹(det x)` times
the product of the vacuum of `(W₁, V')` with the vector of the datum `χ⁻¹ ∘ det` of `(W₁, W₁)`. Here
`χ⁻¹` is `invOnUnits 𝔠.semilocalChar`, which vanishes off the units of `O`. -/
lemma namedVector_det_fromCols_eq_boxProd (ε : ℂ) {x : GL b (𝔸f E)} (hx : IsIntMatrix (Ô E) x.val) :
    namedVector W₁ (V'.sum W₁) (fun y : Matrix (b ⊕ n) n (LocProd 𝔠.ramifiedPlaces) ↦
      if IsIntMatrix O y then
        ε * invOnUnits 𝔠.semilocalChar (fromCols
          ((fromRows x.val 0).map (evalPlaces 𝔠.ramifiedPlaces)) y).det
        else 0) 𝔠.readsAt =
      (ε * invOnUnits 𝔠.semilocalChar (evalPlaces 𝔠.ramifiedPlaces x.det)) •
        Space.boxProd (homSigns_sum_target signs_comp_refl) (W₁.hom V').vacElem
          (namedVector W₁ W₁ (stdColDatum 𝔠.semilocalChar 1) 𝔠.readsAt) := by
  -- the determinant is block triangular and `invOnUnits 𝔠.semilocalChar` is multiplicative on `O`
  have h_det (y : Matrix (b ⊕ n) n (LocProd 𝔠.ramifiedPlaces)) (hy : IsIntMatrix O y.toRows₂) :
      invOnUnits 𝔠.semilocalChar (fromCols ((fromRows x.val 0).map (evalPlaces 𝔠.ramifiedPlaces))
        y).det =
        invOnUnits 𝔠.semilocalChar (evalPlaces 𝔠.ramifiedPlaces x.val.det) * invOnUnits
          𝔠.semilocalChar y.toRows₂.det := by
    have h_blocks : fromCols ((fromRows x.val 0).map (evalPlaces 𝔠.ramifiedPlaces)) y =
        fromBlocks (x.val.map (evalPlaces 𝔠.ramifiedPlaces)) y.toRows₁ 0 y.toRows₂ := by
      ext (i | i) (j | j) <;> simp
    rw [h_blocks, det_fromBlocks_zero₂₁, ← invOnUnits_mul (evalPlaces_mem_O _ hx.det_mem)
      hy.det_mem, RingHom.map_det, RingHom.mapMatrix_apply]
  rw [← (W₁.hom V').projOn_vacElem, ← schrodingerOp_boxIndicator 𝔠.readsAt.disjoint_star,
    boxProd_schrodingerOp _ 𝔠.readsAt.disjoint_star
      (hΨ' := 𝔠.readsAt.isSchwartzBruhat (stdColDatum_mem_schwartzBruhat _ .one)) rfl,
    smul_schrodingerOp, namedVector]
  congr with y
  -- both sides vanish unless the two blocks of rows of `y` are integral
  simp [mem_integralBox, IsIntMatrix, ← 𝔠.readsAt.mem_iff, stdColDatum, ← ite_and, mul_assoc]
  exact if_ctx_congr and_comm (fun ⟨h_int, _⟩ ↦ congrArg (ε * ·) (h_det _ h_int)) fun _ ↦ rfl

open scoped Classical in
/-- For `x` in `GL_b(𝔸f E)`, the vector named at the conjugates of the places `𝔠.ramifiedPlaces` by
the constant `χ⁻¹ (det x̄)` on integral matrices is that constant times the vacuum of `Hom(W₁, V')`.
This is the finite slice of the datum of the small side. -/
lemma namedVector_det_star_eq_vacElem (x : GL b (𝔸f E)) :
    namedVector W₁ V' (fun y : Matrix b n (LocProd 𝔠.ramifiedPlaces) ↦ if IsIntMatrix O y then
        invOnUnits 𝔠.semilocalChar (x.val.map
          ((evalPlaces 𝔠.ramifiedPlaces).comp (starRingEnd (𝔸f E)))).det
        else 0) 𝔠.readsAt.star =
      invOnUnits 𝔠.semilocalChar (evalPlaces 𝔠.ramifiedPlaces (star x.det)) •
        (W₁.hom V').vacElem := by
  set π : 𝔸f E →+* LocProd 𝔠.ramifiedPlaces :=
    (evalPlaces 𝔠.ramifiedPlaces).comp (starRingEnd (𝔸f E))
  have h_reads : ReadsAt (star ⁻¹' 𝔠.ramifiedPlaces) π := 𝔠.readsAt.star
  have h_det : (x.val.map π).det = evalPlaces 𝔠.ramifiedPlaces (star x.det) :=
    (π.map_det x.val).symm
  -- both sides are named by the same multiple of the indicator of the integral matrices
  rw [h_det, ← projOn_vacElem, ← schrodingerOp_boxIndicator h_reads.disjoint_star,
    smul_schrodingerOp, namedVector]
  congr with y
  have h_box : IsIntMatrix O ((vecToMatrix y).map π) ↔ y ∈ integralBox (b × n)
    (star ⁻¹' 𝔠.ramifiedPlaces) := by
    simp [IsIntMatrix, mem_integralBox, h_reads.mem_iff, vecToMatrix]
  simp only [Pi.smul_apply, boxIndicator, smul_eq_mul, mul_ite, mul_one, mul_zero]
  exact if_congr h_box rfl rfl

omit [WeilData E] in
/-- If `x` is integral and `x * k` is unitary for some `k` in `GL_b(Ô E)`, then `det x` is a unit at
every finite place. -/
lemma det_mem_idelesUnitOff_of_mul_mem {x k : GL b (𝔸f E)} (hk : k ∈ intGL b (Ô E))
    (hx : IsIntMatrix (Ô E) x.val) (hxk : x * k ∈ U 1) : x.det ∈ idelesUnitOff ∅ := by
  have h_mem : (⟨x * k, hxk⟩ : Gf E b) ∈ stdLevel E b := mem_stdLevel.2 (hx.mul hk.isIntMatrix)
  exact idelesUnitOff_empty.ge
    ⟨hx.det_mem, ((mul_mem_cancel_right hk).1 h_mem).isIntMatrix_inv.det_mem⟩

omit [WeilData E] in
/-- Let `𝔠` be a tame character, `χ` its component `semilocalChar` on the product `LocProd` of the
fields at its ramified places, read by `readsAt` there and by `readsAt.star`, through conjugation,
at the conjugate places. Let `D` be an adapted splitting; `adaptedFrame` is the image of its frames
(K I L) at these places, with `dualL` the L-block of the dual frame. Then the transpose of
`y ↦ χ⁻¹ (det (dualL y))` on integral `y` equals the datum `stdDatum` of the conjugate frame:
integral `y ↦ χ⁻¹ ∘ det` of the first block of columns of `y (K|I)`. -/
lemma stdColDatum_transpose_eq_stdDatum :
    (fun y : Matrix b m (LocProd 𝔠.ramifiedPlaces) ↦
      stdColDatum 𝔠.semilocalChar (adaptedFrame 𝔠.readsAt D).dualL yᵀ) =
      (adaptedFrame 𝔠.readsAt.star D).stdDatum fun y : Matrix b (b ⊕ n) (LocProd 𝔠.ramifiedPlaces) ↦
        1 * invOnUnits 𝔠.semilocalChar
          (y * fromRows (1 : Matrix b b (LocProd 𝔠.ramifiedPlaces))
            (0 : Matrix n b (LocProd 𝔠.ramifiedPlaces))).det := by
  classical
  -- the finite part of `stdForm E r` is `1`, so `dualL` is the conjugate transpose of the block `K`
  have h_block : (adaptedFrame 𝔠.readsAt D).dualLᵀ = (adaptedFrame 𝔠.readsAt.star D).K :=
    Matrix.ext fun i j ↦ congrArg (evalPlaces 𝔠.ramifiedPlaces)
      (show (D.lCoord j i).2 = star (D.kAdelic i j).2 by simp [lCoord, stdForm])
  funext y
  have h_det : ((adaptedFrame 𝔠.readsAt D).dualL * yᵀ).det =
      (y * (adaptedFrame 𝔠.readsAt.star D).K).det := by
    rw [← det_transpose, transpose_mul, transpose_transpose, h_block]
  rw [stdColDatum, IntegralFrame.stdDatum, h_det]
  exact if_congr forall_comm (by simp [fromCols_mul_fromRows]) rfl

omit [WeilData E] in
/-- The first block of columns of `V' ⊕ W₁` has Gram matrix the form of `V'`. -/
lemma gram_sum_fromRows_one_zero :
    (fromRows (1 : Matrix b b E) (0 : Matrix n b E))ᴴ * (V'.sum W₁).J *
      fromRows (1 : Matrix b b E) (0 : Matrix n b E) = V'.J := by
  simp [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromBlocks,
    fromCols_mul_fromRows]

omit [IsBaseAdapted D] in
/-- Let `𝔠` be a tame character, `χ` its component `semilocalChar` at the places `𝔠.ramifiedPlaces`,
read through `𝔠.readsAt`. Let the splitting `D` split `X` as `W₁` plus a hyperbolic space, and let
`σ` order the rows of a square matrix made of `b` and `a` rows. Unfolded along `D`, the theta kernel
of `(X, V)` has one term `thetaTerm` for each rational matrix `x`, a function of `P` in `G E r` and
`k` in `G E t`. Take the characters `rankTwist 𝔠.character⁻¹ m = ν⁻¹ υ ^ ⌊rk X / 2⌋`
(`ν = 𝔠.character`, `υ` the splitting character of the Weil data) and any `γ`, and the datum
(`localDatum`) with real part `v` in the Fock space `PairFock`, the row datum `stdRowDatum` of an
integral matrix `z₀` at the ramified places, and the vacuum elsewhere. Then the term does not change
when `k` is multiplied on the right by a finite point `u` in `stdLevel`, the stabiliser of the
standard lattice. -/
lemma thetaTerm_stdRowDatum_mul_of_mem_stdLevel (σ : b ⊕ a ≃ m) {v : PairFock E r t} {γ : AutChar E}
    {z₀ : Matrix b m (LocProd 𝔠.ramifiedPlaces)} (hz₀ : IsIntMatrix O z₀) {u : Gf E a}
    (hu : u ∈ stdLevel E a) (P : G E r) (x : Matrix a b E) (k : G E t) :
    D.thetaTerm V (rankTwist 𝔠.character⁻¹ m) γ
      (localDatum X V v (stdRowDatum σ 𝔠.semilocalChar z₀) 𝔠.readsAt) P x
        (k * (1, u)) =
      D.thetaTerm V (rankTwist 𝔠.character⁻¹ m) γ
        (localDatum X V v (stdRowDatum σ 𝔠.semilocalChar z₀) 𝔠.readsAt) P x
        k := by
  have h_split : ((P, k * (1, u)) : G E r × G E t) = (P, k) * (1, (u : G E t)) := by simp
  rw [Splitting.thetaTerm, Splitting.thetaTerm, h_split, ← rep_apply_apply,
    pairWeil_stdRowDatum_eq_self σ hz₀ hu rfl]

open scoped Classical in
/-- The term at the rational matrix `(1; 0)` of the theta kernel of `(X, V' ⊕ W₁)` for the row
datum, assumed to be `ε` times the standard datum of the frame adapted to `D`. Let
`q = scaleIdele • V'.x * Y` and `γ = ν⁻¹ υ ^ ⌊rk X / 2⌋` (`rankTwist`, with `ν = 𝔠.character` and
`υ` the splitting character of the Weil data), and let `a` be the rank `card (b ⊕ n)` of `V' ⊕ W₁`.
At `(radicalElement c z * levi (q, g), k)`, whose first entry is the point n(c, z) m(q, g) of the
parabolic subgroup, the term is the product of
* `ψ(½ tr(z V'.J)) (γ.spaceChar a)(det q)⁻¹ |det q| ^ (a / 2)`;
* `vacuumFactor` if the finite part `y` of `k⁻¹ (Y; 0)` is integral at all finite places, and `0`
  otherwise;
* `thetaOnRealData`, the theta functional of `(W₁, V' ⊕ W₁)` for the finite slice of the datum at
  `y` with vacuum elsewhere (`namedVector`), moved by `(g, k)` and the translation by
  `(V'.x⁻¹; 0) cᴴ J_s`, evaluated at the real slice of `v` at `k⁻¹ (Y; 0)`. -/
lemma thetaTerm_stdRowDatum_eq {σ' : b ⊕ b ⊕ n ≃ m} (v : PairFock E r (t' ⊕ᵥ s)) {ε : ℂ}
    (h_std : stdRowDatum σ' 𝔠.semilocalChar (adaptedFrame 𝔠.readsAt D).dualL =
      (adaptedFrame 𝔠.readsAt D).stdDatum fun x :
        Matrix (b ⊕ n) (b ⊕ n) (LocProd 𝔠.ramifiedPlaces) ↦
        ε * invOnUnits 𝔠.semilocalChar x.det)
    (c : Matrix n b (𝔸 E)) (z : Matrix b b (𝔸 E)) (g : G E s) (Y : GL b (𝔸 E))
    (k : G E (t' ⊕ᵥ s)) {y : Matrix (b ⊕ n) b (𝔸f E)}
    (hy : (k⁻¹.adeleMatrix * fromRows Y.val (0 : Matrix n b (𝔸 E))).map Prod.snd = y) :
    let q : GL b (𝔸 E) := scaleIdele E • V'.x * Y
    let γ : AutChar E := rankTwist 𝔠.character⁻¹ m
    D.thetaTerm (V'.sum W₁) γ γ
        (localDatum X (V'.sum W₁) v (stdRowDatum σ' 𝔠.semilocalChar
          (adaptedFrame 𝔠.readsAt D).dualL) 𝔠.readsAt)
        (D.radicalElement c z * D.levi (q, g)) (fromRows 1 0) k =
      stdAddChar E (toAdele 2⁻¹ * (z * V'.J.map toAdele).trace) *
        (parabolicLeviFactor γ (card (b ⊕ n)) q *
          (finiteVacuumSlice D (V'.sum W₁) y *
            thetaOnRealData W₁ (V'.sum W₁) (rankTwist 𝔠.character⁻¹ n) γ
              (namedVector W₁ (V'.sum W₁)
                (fun y' : Matrix (b ⊕ n) n (LocProd 𝔠.ramifiedPlaces) ↦ if IsIntMatrix O y' then
                  ε * invOnUnits 𝔠.semilocalChar
                    (fromCols (y.map (evalPlaces 𝔠.ramifiedPlaces)) y').det else 0) 𝔠.readsAt)
              (fromRows V'.x.inv 0 * cᴴ * stdForm E s) (g, k)
              (realSlice D (V'.sum W₁) (k⁻¹.adeleMatrix * fromRows (m₂ := n) Y.val 0) v))) := by
  intro q γ
  subst hy
  -- the standard coordinates of the columns `(1, 0)`
  have h_coord : (V'.sum W₁).x⁻¹.val *
      (fromRows (1 : Matrix b b E) (0 : Matrix n b E)).map toAdele = fromRows V'.x.inv 0 := by
    simp [sum, blockGL, fromRows_map, fromBlocks_mul_fromRows]
  have h_scale : fromRows V'.x.inv (0 : Matrix n b (𝔸 E)) * q.val =
      scaleIdele E • fromRows Y.val (0 : Matrix n b (𝔸 E)) := by simp [q]
  simpa only [gram_sum_fromRows_one_zero, mul_one] using
    thetaTerm_localDatum_of_eq_stdDatum W₁ D (V'.sum W₁) 𝔠.readsAt γ (v := v) (N := 1) (β' := γ)
      (stdRowDatum_mem σ' 𝔠.semilocalChar) (by simpa using h_std) (rankTwist_eq_mul_of_splitting D)
        c z g
      h_coord h_scale k

open scoped Classical in
/-- The term at `1` of the small theta kernel, that of `(X, V')`. Its datum is the standard column
datum of the frame adapted to `D`, transposed, as `V'` indexes rows here, and read at the conjugates
of the ramified places through conjugation (`readsAt.star`). Let `q = scaleIdele E • V'.x * Y`, with
`scaleIdele E` the normalising idele of the Weil data. Let `υ` be the splitting Hecke character of
the Weil data and `upsilonU1` its restriction to the norm-one ideles, so that
`rankTwist ν m = ν upsilonU1 ^ ⌊card m / 2⌋`, and put `γ = upsilonU1 ^ b` with `b` the rank of `V'`.
The term at `(radicalElement c z * levi (q, g), k)` is the product of
* `ψ(½ tr(z V'.J)) χ_{V'}(det q)⁻¹ |det q| ^ (b / 2)`, where `χ_{V'} = γ.spaceChar b` is the Hecke
  character `u ↦ γ(u / ū) υ(u) ^ (-b)`;
* `vacuumFactor`, the non-zero constant in the formula for the slices of the vacuum, or `0`, as the
  finite part `y` of `k⁻¹ Y` is integral or not; `thetaOnRealData`, the theta functional of
  `(W₁, V')` moved by `(g, k)` and by the translation `V'.x⁻¹ cᴴ J_s`, for the finite slice of the
  datum at `y` with vacuum elsewhere (`namedVector`; on the slice variable `y₂` it is constant where
  `y₂` is integral), evaluated at the real slice of `v'` at `k⁻¹ Y`. -/
lemma thetaTerm_stdColDatum_eq (v' : PairFock E r t')
    (c : Matrix n b (𝔸 E)) (z : Matrix b b (𝔸 E)) (g : G E s) (Y : GL b (𝔸 E)) (k : G E t')
    {y : Matrix b b (𝔸f E)} (hy : (k⁻¹.adeleMatrix * Y.val).map Prod.snd = y) :
    let q : GL b (𝔸 E) := scaleIdele E • V'.x * Y
    let γ : AutChar E := upsilonU1 ^ card b
    D.thetaTerm V' (rankTwist 𝔠.character m) γ
        (localDatum X V' v' (fun w : Matrix b m (LocProd 𝔠.ramifiedPlaces) ↦
          stdColDatum 𝔠.semilocalChar (adaptedFrame 𝔠.readsAt D).dualL wᵀ) 𝔠.readsAt.star)
        (D.radicalElement c z * D.levi (q, g)) 1 k =
      stdAddChar E (toAdele 2⁻¹ * (z * V'.J.map toAdele).trace) *
        (parabolicLeviFactor γ (card b) q *
          (finiteVacuumSlice D V' y *
            thetaOnRealData W₁ V' (rankTwist 𝔠.character n) γ
              (namedVector W₁ V'
                (fun y₂ : Matrix b n (LocProd 𝔠.ramifiedPlaces) ↦ if IsIntMatrix O y₂ then
                  invOnUnits 𝔠.semilocalChar
                    (y.map ((evalPlaces 𝔠.ramifiedPlaces).comp (starRingEnd (𝔸f E)))).det else 0)
                𝔠.readsAt.star)
              (V'.x⁻¹.val * cᴴ * stdForm E s) (g, k)
              (realSlice D V' (k⁻¹.adeleMatrix * Y.val) v'))) := by
  intro q γ
  subst hy
  have h_coord : V'.x⁻¹.val * (1 : Matrix b b E).map toAdele = V'.x⁻¹.val := by simp
  have h_scale : V'.x⁻¹.val * q.val = scaleIdele E • Y.val := by simp [q]
  simpa only [mul_one, conjTranspose_one, one_mul, fromCols_mul_fromRows, Matrix.mul_zero,
    add_zero] using
    thetaTerm_localDatum_of_eq_stdDatum W₁ D V' 𝔠.readsAt.star γ (v := v')
      (β' := rankTwist 𝔠.character m)
      (stdColDatum_mem_schwartzBruhat 𝔠.semilocalChar
        (adaptedFrame 𝔠.readsAt D).blockRelations.isIntMatrix_dualL).transpose_mem_schwartzBruhat
      (stdColDatum_transpose_eq_stdDatum X D 𝔠) (rankTwist_eq_mul_of_splitting D) c z g
      h_coord h_scale k

end Exchange
