module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.DefiniteDeltaForms
public import AutomorphicTheory.ThetaLift.Grid.PeriodFactors
public import New.LowerBound.AuxiliaryForms.LastPathBounds
public import New.LowerBound.AuxiliaryForms.DiagonalTurns
public import New.LowerBound.AuxiliaryForms.FirstPath
public import AutomorphicTheory.AutomorphicForm.GLn.DualPairingBounds
public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair
public import Representations.DiscreteSeries.YoungDiagram.General.RowBasis
public import Representations.DiscreteSeries.YoungDiagram.General.ColumnBasis

/-!
# Lower-chain pairings from the last-path period

The transfers along the grid turn the first-path period into a multiple of the
last-path period. Pairing a lifted form with a delta form reads its value at a
finite point. The resulting formula expresses this value against a test vector
by the last-path period, with one coefficient for all twists, forms and points.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open GoodTwists

noncomputable section

namespace UnitaryGroups.Space

open NumberField Rows

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
  {l : InfinitePlace E → n → ℤ} {s : n → ℤˣ}

/-- The algebraic delta form is fixed by any subgroup of the level used to construct it. -/
lemma toAlgForm_automorphicDeltaForm_mem_levelSpace
    (V : Space E n s) [V.IsStd] (h : IsHCParam κ e l) (K : Subgroup (Gf E n))
    [HasFiniteType (stdEmbFin (E := E) (n := n)).range K]
    (x : Gf E n) (v : WeylIndex n κ → ℂ) {K' : Subgroup (Gf E n)} (hK : K' ≤ K) :
    V.toAlgForm h (V.automorphicDeltaForm h K x v) ∈ levelSpace (algFormRep κ e) K' := by
  let δ := deltaForm (K := K) stdEmbFin ((stdSpace E n).weightRep κ e) 1 x v
  erw [V.toAlgForm_automorphicDeltaForm h K x v]
  exact levelSpace_anti hK δ.2

/-- For an integral point and an integer vector the delta form has local gauge at most one. -/
lemma weylGauge_toAlgForm_automorphicDeltaForm_le_one
    (V : Space E n s) [V.IsStd] (h : IsHCParam κ e l) (K : Subgroup (Gf E n))
    [IsLevel K] [HasFiniteType (stdEmbFin (E := E) (n := n)).range K]
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (x : Gf E n) (hx : x ∈ integralAbove n p)
    (v : WeylIndex n κ → ℤ) (g : Gf E n) :
    weylGauge κ e g ((V.toAlgForm h (V.automorphicDeltaForm h K x (fun i ↦ v i))).val g) ≤ 1 := by
  erw [V.toAlgForm_automorphicDeltaForm h K x (fun i ↦ v i)]
  refine (weylGauge_deltaForm_le (n := n) (by simp)).trans ?_
  simp [IsUltrametricDist.norm_intCast_le_one, weylGauge_le_one_iff, hx]

/-- At a class with trivial stabilizer the delta form has conjugate norm at most that of its vector. -/
lemma weylNormSq_toAlgForm_automorphicDeltaForm_le
    (V : Space E n s) [V.IsStd] (h : IsHCParam κ e l) (K : Subgroup (Gf E n))
    [HasFiniteType (stdEmbFin (E := E) (n := n)).range K]
    (x : Gf E n) (h_free : classAut stdRatPoints K x = ⊥)
    (v : WeylIndex n κ → ℂ) (σ : ℂ ≃+* ℂ) (g : Gf E n) :
    weylNormSq (σ ∘ (V.toAlgForm h (V.automorphicDeltaForm h K x v)).val g) ≤ weylNormSq (σ ∘ v) := by
  erw [V.toAlgForm_automorphicDeltaForm h K x v]
  refine (weylNormSq_deltaForm_le (n := n) (by simp) σ x v g).trans ?_
  simp [h_free]

/-- The delta form has conjugate Weyl norm bounded by that of its vector when
the level has sufficiently large residue fields at a subfamily of chosen places. -/
lemma weylNormSq_toAlgForm_automorphicDeltaForm_le_of_chosenPlaces
    {E n I : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    [Fintype I] [Nontrivial (InfinitePlace E)]
    {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
    {l : InfinitePlace E → n → ℤ} {s : n → ℤˣ}
    (V : Space E n s) [V.IsStd] (h : IsHCParam κ e l)
    (S : LevelPlaces E) (f : I → S.ChosenIndex)
    (h_inj : (S.chosenPlace ∘ f).Injective)
    (h_card : Fintype.card I = Core.numInfPlaces E) {q : ℕ}
    (h_q : ∀ i, (S.chosenPlace (f i)).q = q) (h_size : (2 * Fintype.card n) ^ 2 < q)
    (x : Gf E n) (v : WeylIndex n κ → ℂ) (σ : ℂ ≃+* ℂ) (g : Gf E n) :
    weylNormSq (σ ∘ (V.toAlgForm h (V.automorphicDeltaForm h
      (levelOf (n := n) S.placeAt ⊥) x v)).val g) ≤ weylNormSq (σ ∘ v) := by
  have h_level : levelOf (n := n) S.placeAt ⊥ ≤ levelOf (S.chosenPlace ∘ f) ⊥ := by
    intro k hk
    obtain ⟨h_int, h_red⟩ := mem_levelOf.1 hk
    exact mem_levelOf.2 ⟨h_int, Subgroup.mem_bot.2
      (funext fun i ↦ congrFun (Subgroup.mem_bot.1 h_red) (.inl (f i)))⟩
  exact V.weylNormSq_toAlgForm_automorphicDeltaForm_le h _ x
    (AutomorphicForm.classAut_eq_bot_of_sq_lt_common_residueCard h_inj h_card h_q h_size h_level x) v σ g

end UnitaryGroups.Space

namespace UnitaryGroups.Space

open NumberField Rows Fintype Matrix

-- Keep the analytic type kernel sealed while comparing the two form models.
seal HCParam.dsKernel in
/-- Integrating an automorphic delta form against a form of the dual weight reads
the value at its finite point, with the dimension from compact orthogonality. -/
lemma stdLevelIndex_mul_integral_automorphicDeltaForm_mul_ofAlgForm
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Nonempty n]
    {κ κ' : InfinitePlace E → ℕ → ℕ} {e e' : InfinitePlace E → ℤ}
    {l : InfinitePlace E → n → ℤ} {s : n → ℤˣ}
    (V : Space E n s) [V.IsStd] (hl : IsHCParam κ e l) (hl' : IsHCParam κ' e' (-l))
    (K : Subgroup (Gf E n)) [IsLevel K] [HasFiniteType (stdEmbFin (E := E) (n := n)).range K]
    (x : Gf E n) (v : WeylIndex n κ' → ℂ) (φ : levelSpace (algFormRep κ e) K) :
    stdLevelIndex K *
        ∫ g : G E s, (V.automorphicDeltaForm hl' K x v).val g * ofAlgForm l s φ.val g ∂V.quotMeasure =
      (v ⬝ᵥ (dualPairingMatrix hl hl').map (↑) *ᵥ φ.val.val x) / card (WeylIndex n κ) := by
  let pair := (dualPairingMatrix hl hl').map (Int.cast : ℤ → ℂ)
  have h_pair := dualPairingMatrix_spec hl hl'
  let L (g : Gf E n) : (WeylIndex n κ' → ℂ) →+ ℂ :=
    .mk' (fun w ↦ w ⬝ᵥ pair *ᵥ φ.val.val g) fun w w' ↦ add_dotProduct w w' _
  let δ₀ := deltaForm (K := K) stdEmbFin ((stdSpace E n).weightRep κ' e') 1 x v
  let δ := δ₀.val
  let form := V.automorphicDeltaForm hl' K x v
  let f (g : Gf E n) : ℂ := L g (δ.val g)
  have h_integral : ∫ g : G E s, form.val g * ofAlgForm l s φ.val g ∂V.quotMeasure =
      (card (WeylIndex n κ) * stdLevelIndex K : ℂ)⁻¹ * NumberFields.classIntegral stdRatPoints K f := by
    let B (g : Gf E n) :=
      (dotProductBilin ℂ ℂ).compl₂ pair.mulVecLin (δ.val g)
    have h_readback : V.toAlgForm hl' form = δ := V.toAlgForm_automorphicDeltaForm hl' K x v
    have h_delta : ofAlgForm (-l) s δ = form.val :=
      (congrArg (ofAlgForm (-l) s) h_readback).symm.trans (ofAlgForm_toAlgForm hl' form)
    have h_auto : V.IsAutomorphic (ofAlgForm (-l) s δ) :=
      isAutomorphic_algFormCoeff (L := gramForm (highestVector κ' (-l))) δ
    have h_class := integral_mul_eq_classIntegral (V := V) (φ := φ.val)
      hl K h_auto B (h_pair.ofAlgForm_eq_bilin s δ)
    exact (congrArg (fun a : G E s → ℂ ↦ ∫ g, a g * ofAlgForm l s φ.val g ∂V.quotMeasure)
      h_delta).symm.trans h_class
  have h_fix (k : Gf E n) (hk : k ∈ K) : algFormRep κ e k φ.val = φ.val :=
    by simpa using φ.property ⟨k, hk⟩
  have h_sum : NumberFields.classSum stdRatPoints K f = L x v := by
    refine classSum_deltaForm L fun γ k ↦ ?_
    have h_right : φ.val.val (stdEmbFin γ * x * k.val) = φ.val.val (stdEmbFin γ * x) :=
      congrFun (congrArg Subtype.val (h_fix k.val k.prop)) _
    have h_value : φ.val.val (stdEmbFin γ * x * k.val) =
        (stdSpace E n).weightRep κ e γ (φ.val.val x) :=
      h_right.trans (φ.val.property.2 γ x)
    simpa [L, pair, h_value] using! h_pair.invariant ..
  erw [h_integral, NumberFields.classIntegral_eq_classSum, h_sum]
  · simp [L, pair, field, -Fintype.card_pi]
  · intro k hk g
    have h_left : δ.val (g * k) = δ.val g := by
      simpa [δ] using! congrFun (congrArg Subtype.val (δ₀.2 ⟨k, hk⟩)) g
    have h_right : φ.val.val (g * k) = φ.val.val g :=
      congrFun (congrArg Subtype.val (h_fix k hk)) g
    simp only [f, L, AddMonoidHom.mk'_apply, h_left, h_right]

end UnitaryGroups.Space

namespace ThetaLift

open NumberField Space Matrix Fintype

/-- For standard spaces, the joint-harmonic lift with a residue datum agrees with the
algebraic lift at its vacuum datum, up to the harmonic scalar and the level index. -/
lemma lift_modDatum_ofAlgForm_eq_smul_of_isStd
    {E n n' : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {s : n → ℤˣ} {t : n' → ℤˣ} {V : Space E n s} {W : Space E n' t}
    (hV : V.IsStd) (hW : W.IsStd)
    {κ : InfinitePlace E → ℕ → ℕ} {l : InfinitePlace E → n → ℤ}
    {l' : InfinitePlace E → n' → ℤ} {ea eb ec : InfinitePlace E → ℤ}
    (hl : IsHCParam κ ec l) (hl' : IsHCParam κ ea l') (hw : IsLiftWeight n n' κ eb ec)
    {c : ℂ} (hc : c ≠ 0) {a b : AutChar E}
    {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (ha : a.HasWeight ea ψ) (hb : b.HasWeight eb ψ')
    (K : Subgroup (Gf E n)) [IsLevel K] (𝔪 : Modulus E)
    (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ) (φ : AlgForm n κ ec) :
    Space.lift (pairThetaKer V W a b)
        (modDatum V W 𝔪 Ψ
          (Fock.polyVector (realSigns E (homSigns s t)) (jointHarmonic ea eb l l' s t)))
        (ofAlgForm l s φ) =
      (harmonicThetaLiftCoeff κ ea eb l l' c / stdLevelIndex K) •
        ofAlgForm l' t ((thetaKernel hw c ha hb K).lift
          (vacuumDatum (stdSpace E n) (stdSpace E n') 𝔪 Ψ) φ) := by
  refine hV.std_induction ?_
  refine hW.std_induction ?_
  exact lift_ofAlgForm_eq_smul hl hl' hw hc ha hb K
    (vacuumDatum (stdSpace E n) (stdSpace E n') 𝔪 Ψ) φ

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
  refine GridPath.row_formMap_eq_ofAlgForm_smul_chain h h₀ m j S z V k down right
    kernel vacuum h_vacuum coeff f ?_ y ψ h_start
  intro i hi F φ hF
  refine (h_arrow i hi).coe_formLift F |>.trans ?_
  rw [hF, h_poly i hi]
  exact lift_modDatum_ofAlgForm_eq_smul_of_isStd (h_std i) (h_std (i + 1))
    (h_param i hi.le) (h_param (i + 1) hi) (h_lift i) h_scale (ha i) (hb i)
    (gridNodeLevel (ι := ι) M (Ideal.Quotient.factor h) (z, i, m)) M
    (Pi.single (S (rowEdge z i m)) 1) φ

/-- The level ratios on the two last rows give a twist-independent coefficient
after normalizing by the order of the lower triangle's residue group. -/
lemma lastPathScale_eq_proportionalFactor_div_card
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
lemma lastPathScale_eq_proportionalFactor_div_card_of_twistPlaces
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
lemma sum_diagonalLinePeriod_eq_mul_branchingClassPeriod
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
/-- For interlacing parameters, `∑ S ∈ support, Ψ S * diagonalLinePeriod …` equals
the branching class period scaled by the explicit branching factor and the two row scales. -/
lemma sum_diagonalLinePeriod_eq_mul_branchingClassPeriod_of_interlacing
    {E X : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E] {n : Bool → Type}
    [∀ z, Fintype (n z)] [∀ z, DecidableEq (n z)] [Nonempty (n false)]
    {s : ∀ z, n z → ℤˣ} {r : Unit → ℤˣ} {σ : n false ⊕ Unit ≃ n true}
    {hσ : (s false ⊕ᵥ r) ∘ σ.symm = s true}
    {κ : Bool → InfinitePlace E → ℕ → ℕ} {e : Bool → InfinitePlace E → ℤ}
    {l : InfinitePlace E → n false → ℤ} {l' : InfinitePlace E → n true → ℤ}
    (hl : IsHCParam (κ false) (e false) (-l))
    (hl' : IsHCParam (κ true) (e true) l') (h_definite : s true = 1)
    (h_interlace : ∀ (w : InfinitePlace E) (x : ℤ),
      (#{j : n true | x < l' w j} - #{i : n false | x < l w i} : ℤ) ∈ Icc 0 1)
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
      (branchingPairingPeriodFactor σ (κ true) (e true) l l' (h_definite ▸ g) *
        scale false * scale true / stdLevelIndex K) *
        branchingClassPeriod (n := n) (κ := κ) (e := e)
          support Ψ K σ hl (fun h ↦ U.block σ (h, u)) terminal := by
  exact sum_diagonalLinePeriod_eq_mul_branchingClassPeriod hl
    (branchingPairingMatrix_spec hσ h_definite hl' hl h_interlace) V h_sum hK K g u support Ψ
    terminal f f' scale h_left h_right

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
  have h_period := sum_diagonalLinePeriod_eq_mul_branchingClassPeriod_of_interlacing
    hl hl' h_definite h_interlace V h_sum hK K g u support Ψ terminal f f' scale h_left h_right
  have h_scale :
      β * scale false * scale true / stdLevelIndex K =
        lastPathProportionalFactor T₀ M₀ (ι (false, 0, m)) (reference 0) (reference m) β c /
          card (GL (ι (false, 0, m)) T.ResidueRing) := by
    rw [h_level]
    exact lastPathScale_eq_proportionalFactor_div_card_of_twistPlaces (ι := ι)
      w apart₀ apart depth h h₀ hT hM hM₀ hT₁ hT₀ m β c
  refine h_period.trans ?_
  rw [h_scale, div_mul_eq_mul_div, ← mul_div_assoc]

/-- Carry the initial datum through all the turns of a numbered grid. -/
def numberedLastPathDatum {I Θ : Type} [Fintype I] [DecidableEq I]
    {R : Θ → Type} [∀ θ, CommRing (R θ)] [∀ θ, Fintype (R θ)] {r m : ℕ}
    (number : I ≃ Fin r) (t : ℕ)
    (diagonalCorner : ∀ j : ℕ, GridCorner (fun p ↦ GridNodeIndex I t p.1 p.2.1 p.2.2)
      (GridNodeIndex I t false (j + 1) j) Unit)
    (diagonalNumbering : ∀ j, (diagonalCorner j).OppositeVerticesEquiv)
    (χ : ∀ θ, GridNode × GridNode → MulChar (R θ) ℂ) (ψ : ℕ → ∀ θ, AddChar (R θ) ℂ)
    (initial : ∀ θ, GridEdgeTuple (R θ) (fun p ↦ GridNodeIndex I t p.1 p.2.1 p.2.2) → ℂ) :
    ∀ θ, GridEdgeTuple (R θ) (fun p ↦ GridNodeIndex I t p.1 p.2.1 p.2.2) → ℂ :=
  applyGridPathTurns (numberedGridTurnDatum number t diagonalCorner diagonalNumbering χ ψ)
    (m ^ 2) (.first m) initial

/-- A transfer at a fixed real point expresses the first-path period in terms of the
normalized last-path period and the transfer scalar of the twist. -/
def IsFirstPathPeriodTransfer {T X : Type*}
    (first last : X → ℂ) (twist : X → T) (scalar : T → ℂˣ) (β : ℂ) : Prop :=
  ∀ x, first x = β * (last x / scalar (twist x))

open Finset NumberFields.Exchange ThetaLift.Exchange in
/-- Construct the first-path datum from the triangle reductions and transport
its periods along the numbered turns to the last path. -/
theorem exists_firstLastPathGridTransfer_of_diagonalSpaces
    {E I A : Type} [Field E] [CMType E] [WeilData E]
    [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A]
    {levelModulus m t finalRank halfGap depth r : ℕ} [NeZero depth]
    (number : I ≃ Fin r) {sgn : ∀ z i j, GridNodeIndex I t z i j → ℤˣ}
    (V : ∀ z i j, Space E (GridNodeIndex I t z i j) (sgn z i j))
    (κ : ∀ z i j, Bool → GInf E (sgn z i j) → ℂ)
    (chosen : A → FinPlace E)
    (apart : ∀ ϑ : MFoldTwist E levelModulus m,
      IsConjApart (Sum.elim chosen (Subtype.val : ϑ.Q → FinPlace E)))
    {χ₀ χ : AutChar E} {weight : NumberField.InfinitePlace E → ℕ}
    {ω : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (B : ℝ)
    (h₀ : χ₀.HasWeight (fun v ↦ -(liftWeightAt (weight v) halfGap 0 : ℤ)) 1)
    (hχ : χ.HasWeight 0 ω) (hOff : ∀ w ∉ Set.range chosen, ω w = 1)
    (h_ram : ∀ a b, a ≤ b → b < m → ∀ w, (ω ^ (a + 1 + (b + 1) : ℤ)) w ≠ 1 ↔ w ∈ Set.range chosen)
    (ht : 0 < t) (h_half : t ≤ halfGap)
    (h_weight : ∀ i ≤ m, ∀ v, (liftWeightAt (weight v) halfGap i : ℝ) ≤ 2 * B)
    (h_neg : ∀ z i j, negCount (sgn z i j) = (m - j + z.toNat) / 2)
    (h_baseRank : m ≤ r) (h_odd : Odd r)
    (h_card_le : ∀ z i j, i ≤ m → j ≤ m → card (GridNodeIndex I t z i j) ≤ 2 * finalRank)
    (h_finalRank : finalRank ≤ halfGap)
    (matching : ∀ i, GridNodeIndex I t false (i + 1) i ≃ GridNodeIndex I t true i (i + 1))
    (diagonal : ∀ i, GridNodeIndex I t false i i ⊕ Unit ≃ GridNodeIndex I t true i i)
    (hm_sign : ∀ i, sgn false (i + 1) i ∘ (matching i).symm = sgn true i (i + 1))
    (hm_space : ∀ i, V true i (i + 1) = (V false (i + 1) i).reindex (matching i) (hm_sign i))
    (hd_sign : ∀ i, i ≤ m → Sum.elim (sgn false i i) (fun _ : Unit ↦ (-1) ^ i) ∘
      (diagonal i).symm = sgn true i i)
    (hd_space : ∀ i (hi : i ≤ m), V true i i = ((V false i i).sum
      (signedSpace E fun _ : Unit ↦ (-1) ^ i)).reindex (diagonal i) (hd_sign i hi))
    (hκ : ∀ i ≤ m, IsConjKernelPair (κ false i i)) :
    let Θ := MFoldTwist E levelModulus m
    let levels (ϑ : Θ) := LevelPlaces.ofFamilyAndFinset chosen ϑ.Q (apart ϑ)
    let M (ϑ : Θ) := (levels ϑ).levelModulus depth
    let tame (ϑ : Θ) := gridLiftTamePart ω ϑ.tamePart
    let char (ϑ : Θ) (z : Bool) (i : ℕ) (n : Type) [Fintype n] :=
      gridLiftChar χ₀ χ (2 * halfGap) ϑ.toTameChar z i (card n)
    let T (ϑ : Θ) (z : Bool) := bif z then (levels ϑ).levelModulus depth false else (levels ϑ).levelModulus 1
    let h_le (ϑ : Θ) := gridModulusIdeal_le_triangleIdeal (levels ϑ) (depth := depth) NeZero.one_le
      (T ϑ) rfl rfl
    let ρ (ϑ : Θ) (z : Bool) := Ideal.Quotient.factor (h_le ϑ z)
    let level (ϑ : Θ) (z : Bool) (i : ℕ) :=
      gridNodeResidueLevel (ι := fun p ↦ GridNodeIndex I t p.1 p.2.1 p.2.2) (ρ ϑ true) (z, 0, i)
    ∀ (pDown : ∀ z i j, MvPolynomial (NumberField.InfinitePlace E × GridNodeIndex I t z i (j + 1) × GridNodeIndex I t z i j) ℂ)
      (pRight : ∀ z i j, MvPolynomial (NumberField.InfinitePlace E × GridNodeIndex I t z (i + 1) j × GridNodeIndex I t z i j) ℂ),
    (∀ z i j, i ≤ m → j < m →
      IsEdgeFamily (fun ϑ ↦ char ϑ (!z) j) (κ z i j) (κ z i (j + 1)) false (pDown z i j)) →
    (∀ z i j, i < m → j ≤ m →
      IsEdgeFamily (fun ϑ ↦ char ϑ z i) (κ z i j) (κ z (i + 1) j) true (pRight z i j)) →
    let down (ϑ : Θ) (z : Bool) (i j : ℕ) (X : Matrix (GridNodeIndex I t z i (j + 1)) (GridNodeIndex I t z i j) (M ϑ).ResidueRing) :=
      modTransposedLift (V z i j) (V z i (j + 1)) (char ϑ (!z) j) (pDown z i j) (Pi.single X 1)
        (κ z i (j + 1) true) (κ z i j true)
    let right (ϑ : Θ) (z : Bool) (i j : ℕ) (X : Matrix (GridNodeIndex I t z (i + 1) j) (GridNodeIndex I t z i j) (M ϑ).ResidueRing) :=
      modLift (V z i j) (V z (i + 1) j) (char ϑ z i) (pRight z i j) (Pi.single X 1)
        (κ z i j true) (κ z (i + 1) j true)
    let P (ϑ : Θ) (i : ℕ) (hi : i ≤ m) :=
      diagonalLinePeriod (hκ i hi) (fun _ ↦ (-1) ^ i) (diagonal i) (hd_sign i hi)
        (hd_space i hi) ((M ϑ).flipScalar ^ i)
    let corner (j : ℕ) := GridCorner.atDiagonal matching diagonal j
    let ε (j : ℕ) := gridSquareEquivAt number t false j j
    let ψ (j : ℕ) (ϑ : Θ) := Weil.lineFlipChar ((-1) ^ (j + 1)) (M ϑ)
    let bound (ϑ : Θ) := vectorCountBound (M ϑ).ResidueRing (2 * finalRank)
    let admissible (ϑ : Θ) (Γ : TwoGridPath m) (N : ℕ) (Ψ : GridEdgeTuple (M ϑ).ResidueRing (fun p ↦ GridNodeIndex I t p.1 p.2.1 p.2.2) → ℂ) :=
      IsGridPathDatum (gridLevelAndDiagonalGroup m (fun z ↦ level ϑ z m) (fun j ↦ Exchange.blockInlGL (diagonal j)))
        (gridEdgeResidueCharacter (M ϑ) (tame ϑ)) N Γ.edges Ψ
    let period := periodOnGrid (m := m) M V (fun z i j ↦ κ z i j true) down right P
    let χM (ϑ : Θ) := gridEdgeResidueCharacter (M ϑ) (tame ϑ)
    let I₀ (ϑ : Θ) := firstPathDatum m (level ϑ) (Exchange.blockInlGL (diagonal 0)) (χM ϑ)
      (firstPointDatum (ρ ϑ) m (fun _ _ ↦ MatrixAlgebra.inclMatrix _ .inl))
    let I₁ := numberedLastPathDatum (m := m) number t corner ε χM ψ I₀
    let ratio (i j : ℕ) := turnRatio (levelModulus := levelModulus) (m := m) χ₀ χ (2 * halfGap) (Set.range chosen) t i j
    (∀ ϑ, admissible ϑ (.last m) (gridPathDatumRootCountBound (.last m) (bound ϑ)
      (edgeMatrixCountBound (M ϑ).ResidueRing (2 * finalRank) ^ (2 * m))) (I₁ ϑ)) ∧
    ∃ c : Θ → ℂˣ,
      ClassField.HasAbsUpToSomeNormPower (fun ϑ : Θ ↦ ϑ.normQ) (fun ϑ ↦ c ϑ)
        (∏ i ∈ range m, ∏ j ∈ range m, ratio i j) ∧
      ∀ Ξ, GridPeriodProportionalTo period (.last m) I₁ Ξ →
        GridPeriodProportionalTo period (.first m) I₀ (fun x ↦ Ξ x / c x.1) := by
  intro Θ levels M tame char T h_le ρ level pDown pRight h_down h_right down right P corner ε ψ bound
    admissible period χM I₀ I₁ ratio
  let ι (p : GridNode) := GridNodeIndex I t p.1 p.2.1 p.2.2
  obtain ⟨c, hc, h_turn⟩ := exists_transfersGridPeriods_along_numberedTurns_of_diagonalSpaces
    (finalRank := finalRank) (depth := depth) number V κ chosen apart B h₀ hχ hOff h_ram ht h_half h_weight
    h_neg h_baseRank h_odd h_card_le h_finalRank matching diagonal hm_sign hm_space hd_sign hd_space hκ
    (fun ϑ z ↦ level ϑ z m) pDown pRight h_down h_right
  have h_initial (ϑ : Θ) :
      admissible ϑ (.first m) (edgeMatrixCountBound (M ϑ).ResidueRing (2 * finalRank) ^ (2 * m)) (I₀ ϑ) := by
    have h_M : Set.range chosen ⊆ (M ϑ).places := by
      rw [Weil.Rows.places_levelModulus (S := levels ϑ)]
      rintro w ⟨i, rfl⟩
      exact ⟨.inl i, rfl⟩
    have h_T : Set.range chosen ⊆ (T ϑ true).places :=
      (New.Rows.places_levelModulus_false (S := levels ϑ) (c := depth)).ge
    exact isGridPathDatum_firstPathDatum_of_tame_columns (ι := ι) (m := m) (M ϑ) (T ϑ) (h_le ϑ)
      (LevelPlaces.isLocalHom_factor_levelModulus_one (levels ϑ) depth (h_le ϑ false))
      (fun i ↦ Exchange.blockInlGL (diagonal i)) ω ϑ.tamePart hOff h_M h_T
      (fun b ↦ gridLiftChar_hasWeight h₀ hχ (2 * halfGap) ϑ.toTameChar false b (card Unit))
      (fun _ _ ↦ MatrixAlgebra.inclMatrix _ .inl) (fun _ ↦ MatrixAlgebra.inclMatrix _ .inl)
      (fun _ _ ↦ ⟨MatrixAlgebra.map_inclMatrix _ _,
        ⟨(MatrixAlgebra.inclMatrix _ .inl)ᵀ, MatrixAlgebra.inclMatrix_transpose_mul_self .inl⟩⟩)
      (edgeMatrixCountBound (M ϑ).ResidueRing (2 * finalRank))
      (fun p ↦ card_matrix_le_edgeMatrixCountBound
        (h_card_le p.1 0 p.2 zero_le p.2.isLt.le) (h_card_le p.1 0 p.2 zero_le p.2.isLt.le))
  have h_transfer := h_turn _ I₀ h_initial
  rw [prod_product' (range m) (range m) ratio] at hc
  refine ⟨fun ϑ ↦ ?_, c, hc, h_transfer.2⟩
  rw [gridPathDatumRootCountBound_last]
  exact h_transfer.1 ϑ

end ThetaLift

namespace New.Data

open Real Matrix Fintype Submodule LevelPlaces.LevelForm Space Rows Finset Function Modulus

variable {P : Parameters} (D : Data P)

/-! ## Standard data -/

/-- Apply the numbered turns to the first-path datum. The resulting datum
satisfies the last-path support condition and transfers the periods back. -/
lemma exists_firstLastPathGridTransfer (D : Data P) :
  let initial (ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m) :
      GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex → ℂ :=
    ThetaLift.firstPathDatum D.m
        (fun z i ↦ ThetaLift.gridNodeResidueLevel (ι := D.NodeIndex) (reduceToTriangle ϑ true) (z, 0, i))
        (Exchange.blockInlGL (D.gridDiagEquiv 0))
        (ThetaLift.gridEdgeResidueCharacter (gridModulus ϑ)
          (ThetaLift.gridLiftTamePart D.chiMLocal ϑ.tamePart))
        (ThetaLift.firstPointDatum (reduceToTriangle ϑ) D.m (fun _ _ ↦ MatrixAlgebra.inclMatrix _ .inl))
  let Ψ (ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m) :
      GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex → ℂ :=
    ThetaLift.numberedLastPathDatum (m := D.m) (R := fun ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m ↦ (gridModulus ϑ).ResidueRing)
      ((rowBasisNumber (D.n 0) D.m).trans (finCongr D.card_rowIndex)) D.t
        (ThetaLift.GridCorner.atDiagonal (ι := D.NodeIndex)
          (fun i ↦ (orderedGridSubdiagonalMatching D.basisNumber D.k D.t D.m
            D.r_add_one D.t_odd i).symm) D.gridDiagEquiv)
      (fun j ↦
        ThetaLift.gridSquareEquivAt ((rowBasisNumber (D.n 0) D.m).trans (finCongr D.card_rowIndex)) D.t false j j)
      (fun ϑ ↦ gridEdgeResidueCharacter (gridModulus ϑ)
        (gridLiftTamePart D.chiMLocal ϑ.tamePart))
      (fun j (ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m) ↦
        Weil.lineFlipChar ((-1) ^ (j + 1)) (gridModulus ϑ)) initial ϑ
  (∀ ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m,
      ThetaLift.IsGridPathDatum
        (ThetaLift.gridLevelAndDiagonalGroup (ι := D.NodeIndex) D.m
          (fun z ↦ ThetaLift.gridNodeResidueLevel (ι := D.NodeIndex) (reduceToTriangle ϑ true) (z, 0, D.m))
          (fun a ↦ Exchange.blockInlGL (D.gridDiagEquiv a)))
        (ThetaLift.gridEdgeResidueCharacter (gridModulus ϑ) (ThetaLift.gridLiftTamePart D.chiMLocal ϑ.tamePart))
        (ThetaLift.gridPathDatumRootCountBound (TwoGridPath.last D.m)
          (ThetaLift.vectorCountBound (gridModulus ϑ).ResidueRing (2 * D.n D.m))
          (ThetaLift.edgeMatrixCountBound (gridModulus ϑ).ResidueRing (2 * D.n D.m) ^ (2 * D.m)))
        (TwoGridPath.last D.m).edges (Ψ ϑ)) ∧
  ∃ c : ClassField.MFoldTwist D.E (D.M * D.N) D.m → ℂˣ,
    ClassField.HasAbsUpToSomeNormPower
      (fun ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m ↦ ϑ.normQ) (fun ϑ ↦ c ϑ)
      (∏ i ∈ range D.m, ∏ j ∈ range D.m,
        ThetaLift.turnRatio (levelModulus := D.M * D.N) (m := D.m) D.chiZero D.chiM D.gap
          {w | w.Divides D.piM} D.t i j) ∧
    ∀ Ξ : D.PeriodTriple → ℂ,
      ThetaLift.GridPeriodProportionalTo (gridPeriod (D := D)) (.last D.m) Ψ Ξ →
        ThetaLift.GridPeriodProportionalTo (gridPeriod (D := D)) (.first D.m) initial
          (fun x ↦ Ξ x / c x.1) := by
  intro initial Ψ
  let chosen := FinPlace.ofAbovePrimeDividing D.piM D.levelPrime
  let : Nonempty ((i : Fin 2) × FinPlace.AbovePrimeDividing D.piM (D.levelPrime i)) :=
    D.levelPlacesChosenIndexNonempty ClassField.TameChar.one
  let matching (i : ℕ) := (orderedGridSubdiagonalMatching D.basisNumber D.k D.t D.m
    D.r_add_one D.t_odd i).symm
  have h_sign (i : ℕ) := orderedGridSubdiagonalMatching_spec D.basisNumber D.k D.t D.m
    D.r_add_one D.t_odd i
  obtain ⟨h_datum, c, hc, h_period⟩ := ThetaLift.exists_firstLastPathGridTransfer_of_diagonalSpaces
    (t := D.t) (finalRank := columnStageRank D.k D.t D.m)
    (halfGap := D.halfGap) (depth := D.natB)
    ((rowBasisNumber (D.n 0) D.m).trans (finCongr D.card_rowIndex)) (D.gridSpace 0)
    (fun z i j ↦ ThetaLift.Exchange.kernelPair (D.gridParam z 0 i j) (D.gridSigns z 0 i j))
    chosen (fun ϑ ↦ (D.levelPlaces ϑ.toTameChar).apart) D.b D.chiZero_hasWeight D.chiM_hasWeight
    (fun w hw ↦ D.chiMLocal_eq_one_of_not_isChosen (by rwa [D.range_chosenPlace] at hw))
    (fun a b hab hb ↦ by
      simp only [chosen, D.range_chosenPlace, Set.mem_ofPred_eq]
      exact D.chiMLocal_zpow_ne_one_iff_isChosen (a + 1 + (b + 1)) (by omega) (by omega))
    (by have := D.r_add_six_le_t; omega) (by have := D.k_add_t_add_one_le_halfGap; omega)
    (fun i hi v ↦ D.liftWeight_le_two_mul_b (j := i) (by omega) v) D.negCount_gridSigns
    (by have := D.r_add_one; have := D.k_pos; omega) D.r_odd
    (fun z i j hi hj ↦ D.card_gridIndex_le (z := z) hi hj) D.nat_le_of_hasLogBound
    matching D.gridDiagEquiv h_sign
    (fun j ↦ ThetaLift.gridNodeSpace_subdiagonal_eq_reindex (ι := D.GridIndex) D.gridSigns D.spaceY
      (fun _ _ ↦ rfl) (D.gridSpace 0 true 0 0) j (matching j).symm (h_sign j))
    (fun i hi ↦ D.sumElim_gridSigns_comp_gridDiagEquiv_symm hi)
    (fun i hi ↦ ThetaLift.gridNodeSpace_diagonal_eq_sum (ι := D.GridIndex) D.gridSigns D.spaceY
      (fun _ _ ↦ rfl) i hi D.gridDiagEquiv (fun _ h ↦ D.sumElim_gridSigns_comp_gridDiagEquiv_symm h))
    (fun i hi ↦ isConjKernelPair_gridKernel ⟨hi, hi⟩)
    (fun z i j ↦ D.gridHarmonic 0 false (!z) j z i j i (j + 1))
    (fun z i j ↦ D.gridHarmonic 0 true z i z i j (i + 1) j)
    (fun z i j hi hj ↦ gridLiftChar_isEdgeFamily (n := D.GridIndex z i j) (n' := D.GridIndex z i (j + 1))
      D.chiZero_hasWeight D.chiM_hasWeight D.gap
      (fun ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m ↦ ϑ.toTameChar) (!z) false j
      (fun τ ↦ by simpa only [Nat.zero_add] using D.liftWeight_add 0 τ (j + 1))
      (D.paramsCorrespond_grid_succ_right z 0 i j hi hj (.inl rfl)))
    (fun z i j hi hj ↦ gridLiftChar_isEdgeFamily (n := D.GridIndex z i j) (n' := D.GridIndex z (i + 1) j)
      D.chiZero_hasWeight D.chiM_hasWeight D.gap
      (fun ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m ↦ ϑ.toTameChar) z true i
      (fun τ ↦ by simpa only [Nat.zero_add] using D.liftWeight_add 0 τ (i + 1))
      (D.paramsCorrespond_grid_succ_left z i j hi hj))
  rw [D.range_chosenPlace] at hc
  exact ⟨h_datum, c, hc, h_period⟩

/-- The analytic period transfer provides the factors and the proportionality at the restriction
point. -/
lemma exists_firstPathPeriodTransfer (D : Data P) :
  letI isStdLast (z : Bool) (i : ℕ) : (D.gridSpace 0 z i D.m).IsStd := by
    have hm : D.m = 2 * D.ϱ + 2 := D.m_eq_two_mul_varrho_add_two
    have h_col : (D.spaceY (2 * D.ϱ + 2)).IsStd := by
      rw [← hm]
      exact D.isStd_spaceY_last
    rw [hm]
    exact ThetaLift.isStd_gridNodeSpace_succ (ι := D.GridIndex) D.gridSigns D.spaceY
      (((D.spaceY 0).sum (signedSpace D.E 1)).reindex (Equiv.refl (D.Y 0 ⊕ Unit))
        D.gridSigns_true_zero.symm) (fun _ _ ↦ rfl) h_col (D.gridSigns_eq_one hm.le)
  let columnsOfLastPath (z : Bool) : D.Φ → ℕ → ℕ :=
    ThetaLift.lastPathColumnsFromHalves (fun j ↦ D.GridIndex z j D.m)
      (D.gap - D.t - z.toNat)
      (fun τ : D.Φ ↦ gridWeightAt z (Fintype.card (D.GridIndex z 1 D.m))
        (liftWeightAt (D.weight τ) D.halfGap 1))
      (-(fun (τ : D.Φ) (x : D.GridIndex z 0 D.m) ↦
        gridParamAt ((rowBasisNumber (D.n 0) D.m).trans (finCongr D.card_rowIndex)) D.t 0 z 0 D.m
          (targetParameterAt D.k (D.weight τ) D.halfGap) (liftWeightAt (D.weight τ) D.halfGap) x))
  let pathWeights (z : Bool) :=
    ThetaLift.lastPathWeights_of_gridStages (n := fun j ↦ D.GridIndex z j D.m)
      (s := D.gridSigns z 0 0 D.m) z D.t D.gap D.m
      (fun j τ ↦ liftWeightAt (D.weight τ) D.halfGap (j + 1))
      (fun j ↦ -(fun (τ : D.Φ) (x : D.GridIndex z j D.m) ↦
        gridParamAt ((rowBasisNumber (D.n 0) D.m).trans (finCongr D.card_rowIndex)) D.t 0 z j D.m
          (targetParameterAt D.k (D.weight τ) D.halfGap) (liftWeightAt (D.weight τ) D.halfGap) x))
      D.t_odd.pos D.nat_le_of_hasLogBound (fun j ↦ by
        simp only [card_gridIndex]
        ring)
      (by
        have h_half := D.k_add_t_add_one_le_halfGap
        have h_gap : D.gap = 2 * D.halfGap := rfl
        have h_z := z.toNat_le
        omega)
      (fun j τ ↦ D.liftWeight_succ (j + 1) τ)
      (fun w ↦ (D.hasGap_gridParam w z 0 0 D.m).neg)
      (fun j hj ↦ by
        simpa [gridSigns_eq_one] using! D.paramsCorrespond_grid_succ_left z j D.m hj le_rfl)
  let initial (ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m) :
      GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex → ℂ :=
    ThetaLift.firstPathDatum D.m
        (fun z i ↦ ThetaLift.gridNodeResidueLevel (ι := D.NodeIndex) (reduceToTriangle ϑ true) (z, 0, i))
        (Exchange.blockInlGL (D.gridDiagEquiv 0))
        (ThetaLift.gridEdgeResidueCharacter (gridModulus ϑ)
          (ThetaLift.gridLiftTamePart D.chiMLocal ϑ.tamePart))
        (ThetaLift.firstPointDatum (reduceToTriangle ϑ) D.m (fun _ _ ↦ MatrixAlgebra.inclMatrix _ .inl))
  let Ψ (ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m) :
      GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex → ℂ :=
    ThetaLift.numberedLastPathDatum (m := D.m) (R := fun ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m ↦ (gridModulus ϑ).ResidueRing)
      ((rowBasisNumber (D.n 0) D.m).trans (finCongr D.card_rowIndex)) D.t
        (ThetaLift.GridCorner.atDiagonal (ι := D.NodeIndex)
          (fun i ↦ (orderedGridSubdiagonalMatching D.basisNumber D.k D.t D.m
            D.r_add_one D.t_odd i).symm) D.gridDiagEquiv)
      (fun j ↦
        ThetaLift.gridSquareEquivAt ((rowBasisNumber (D.n 0) D.m).trans (finCongr D.card_rowIndex)) D.t false j j)
      (fun ϑ ↦ gridEdgeResidueCharacter (gridModulus ϑ)
        (gridLiftTamePart D.chiMLocal ϑ.tamePart))
      (fun j (ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m) ↦
        Weil.lineFlipChar ((-1) ^ (j + 1)) (gridModulus ϑ)) initial ϑ
  let g :=
    let l' (w : D.Φ) : HCParam (Sum.elim (D.signsY 0) (1 : Unit → ℤˣ)) :=
      D.gridParam true 0 0 0 w
    reindexedStationaryRestrictionPoint (n := RowBasisIndex (D.n 0) D.m) (s := D.signsY 0)
      (l' := fun w ↦ -(l' w)) (e := D.steepNumbering false) (e' := D.steepNumbering true)
      (B := fun w : D.Φ ↦ (D.liftWeight 0 w : ℝ))
      (h := D.r ^ 7) D.gridSigns_true_zero.symm (by grind : Even (2 * D.ϱ + 2))
      (D.steepNumbering_spec false)
      (fun w ↦ by
        have hs : DiscreteSeries.IsSteep (l' w) (D.liftWeight 0 w) (D.steepNumbering true) :=
          D.gridSigns_true_zero ▸ D.steepNumbering_spec true w
        have hss : DiscreteSeries.IsSteep (-(-(l' w))) (D.liftWeight 0 w) (D.steepNumbering true) := by
          simpa only [neg_neg] using hs
        exact hss)
      (fun w ↦ D.le_of_hasLogBound (G := (D.liftWeight 0 w : ℝ)))
      (fun w ↦ by
        have rank_ub : D.HasLogUpper (Fintype.card (RowBasisIndex (D.n 0) D.m)) (5 * D.logX + 3) :=
          D.hasLogUpper_of_le_of_nonneg (F := D.r) (by exact_mod_cast D.card_rowIndex.le) (Nat.cast_nonneg _)
        have h_real : (gapThreshold (RowBasisIndex (D.n 0) D.m) (D.r ^ 7) : ℝ) ≤ D.gap := by
          simp only [gapThreshold, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          exact D.le_of_hasLogBound
        exact (D.hasGap_signsY_paramW w).mono (Nat.cast_le.mp h_real))
  let terminalPeriod (x : D.PeriodTriple) : ℂ :=
    branchingClassPeriod (n := fun z ↦ D.GridIndex z D.m D.m) (κ := columnsOfLastPath)
      (e := fun z ↦ liftSourceDetExp (D.GridIndex z D.m D.m) (columnsOfLastPath z)
        (fun τ : D.Φ ↦ gridWeightAt z (Fintype.card (D.GridIndex z (D.m + 1) D.m))
          (liftWeightAt (D.weight τ) D.halfGap (D.m + 1))))
      (gridTuplesOn (gridModulus x.1).ResidueRing D.NodeIndex (TwoGridPath.last D.m).edges)
      (Ψ x.1) (gridNodeLevel (ι := D.NodeIndex) (gridModulus x.1)
        (reduceToTriangle x.1 true) (false, D.m, D.m))
      (D.gridDiagEquiv D.m) ((pathWeights false).2.2 D.m le_rfl)
      (branchingFlipPoint (gridModulus x.1) (D.gridDiagEquiv D.m) D.m)
      (fun S z ↦ ThetaLift.chain (fun i ↦ ThetaLift.thetaKernel ((pathWeights z).1 i) (1 * P.jetScale D.towerExp)
          (Eq.subst (motive := fun e ↦ (gridChar x.1 z i (D.GridIndex z i D.m)).HasWeight e _)
            ((pathWeights z).2.1 i) (gridChar_hasWeight x.1 z i (D.GridIndex z i D.m)))
          (gridChar_hasWeight x.1 z i (D.GridIndex z (i + 1) D.m))
          (gridNodeLevel (ι := D.NodeIndex) (gridModulus x.1) (reduceToTriangle x.1 true) (z, i, D.m))) (fun j ↦
        gridEdgeVacuumDatum (ι := D.NodeIndex) (gridModulus x.1)
          (P.vacuumScale D.towerExp) S (rowEdge z j D.m)) D.m
        ((D.gridSpace 0 z 0 D.m).toAlgForm ((pathWeights z).2.2 0 zero_le)
          (z.rec x.2.1 x.2.2))) /
      card (GL (D.GridIndex false 0 D.m) (D.triangleModulus false x.1).ResidueRing)
  ∃ c : ClassField.MFoldTwist D.E (D.M * D.N) D.m → ℂˣ,
    ClassField.HasAbsUpToSomeNormPower (fun ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m ↦ ϑ.normQ) (fun ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m ↦ c ϑ)
      (∏ i ∈ range D.m, ∏ j ∈ range D.m, ThetaLift.turnRatio (levelModulus := D.M * D.N) (m := D.m) D.chiZero D.chiM D.gap {w | w.Divides D.piM} D.t i j) ∧
    ∃ β : ℂ,
      ThetaLift.IsFirstPathPeriodTransfer
        (fun x : D.PeriodTriple ↦ gridPeriod (.first D.m) initial g x)
        terminalPeriod
        (fun x ↦ x.1) c β := by
  intro columnsOfLastPath pathWeights initial Ψ g terminalPeriod
  let isStdLast (z : Bool) (i : ℕ) : (D.gridSpace 0 z i D.m).IsStd := by
    have hm : D.m = 2 * D.ϱ + 2 := D.m_eq_two_mul_varrho_add_two
    have h_col : (D.spaceY (2 * D.ϱ + 2)).IsStd := by
      rw [← hm]
      exact D.isStd_spaceY_last
    rw [hm]
    exact ThetaLift.isStd_gridNodeSpace_succ (ι := D.GridIndex) D.gridSigns D.spaceY
      (((D.spaceY 0).sum (signedSpace D.E 1)).reindex (Equiv.refl (D.Y 0 ⊕ Unit))
        D.gridSigns_true_zero.symm) (fun _ _ ↦ rfl) h_col (D.gridSigns_eq_one hm.le)
  obtain ⟨-, c, hc, h_back⟩ := D.exists_firstLastPathGridTransfer
  let expAt (z : Bool) (i : ℕ) := liftSourceDetExp (D.GridIndex z i D.m) (columnsOfLastPath z)
    (fun τ : D.Φ ↦ gridWeightAt z (Fintype.card (D.GridIndex z (i + 1) D.m))
      (liftWeightAt (D.weight τ) D.halfGap (i + 1)))
  let param (z : Bool) (i : ℕ) := -(fun (τ : D.Φ) (x : D.GridIndex z i D.m) ↦
    gridParamAt ((rowBasisNumber (D.n 0) D.m).trans (finCongr D.card_rowIndex)) D.t 0 z i D.m
      (targetParameterAt D.k (D.weight τ) D.halfGap) (liftWeightAt (D.weight τ) D.halfGap) x)
  let harmonic (z : Bool) (i : ℕ) := harmonicThetaLiftCoeff (columnsOfLastPath z) (expAt z (i + 1))
    (fun τ : D.Φ ↦ gridWeightAt z (Fintype.card (D.GridIndex z (i + 1) D.m))
      (liftWeightAt (D.weight τ) D.halfGap (i + 1)))
    (param z i) (param z (i + 1)) (1 * P.jetScale D.towerExp)
  let reference (z : Bool) (i : ℕ) := gridNodeResidueLevel (ι := D.NodeIndex)
    (reduceToTriangle (D := D) 1 true) (z, i, D.m)
  let rowCoeff (z : Bool) := ThetaLift.lastPathLiftCoeff (fun i ↦ D.GridIndex z i D.m) (P.vacuumScale D.towerExp)
    (harmonic z) (reference z) D.m
  let branch (g : GInf D.E (D.gridSigns true 0 D.m D.m)) : ℂ := branchingPairingPeriodFactor (D.gridDiagEquiv D.m) (columnsOfLastPath true)
    (liftSourceDetExp (D.GridIndex true D.m D.m) (columnsOfLastPath true)
      (fun τ : D.Φ ↦ gridWeightAt true (Fintype.card (D.GridIndex true (D.m + 1) D.m))
        (liftWeightAt (D.weight τ) D.halfGap (D.m + 1)))) (fun (τ : D.Φ) (x : D.GridIndex false D.m D.m) ↦
          gridParamAt ((rowBasisNumber (D.n 0) D.m).trans (finCongr D.card_rowIndex)) D.t 0 false D.m D.m
            (targetParameterAt D.k (D.weight τ) D.halfGap) (liftWeightAt (D.weight τ) D.halfGap) x) (-(fun (τ : D.Φ) (x : D.GridIndex true D.m D.m) ↦
          gridParamAt ((rowBasisNumber (D.n 0) D.m).trans (finCongr D.card_rowIndex)) D.t 0 true D.m D.m
            (targetParameterAt D.k (D.weight τ) D.halfGap) (liftWeightAt (D.weight τ) D.halfGap) x))
    (D.gridSigns_eq_one le_rfl ▸ g)
  have h_last (g : GInf D.E (D.gridSigns true 0 D.m D.m)) (x : D.PeriodTriple) :
      gridPeriod (.last D.m) Ψ g x = ThetaLift.lastPathProportionalFactor
        (D.triangleModulus false 1) (D.gridModulus 1) (RowStageIndex (D.n 0) D.t D.m D.m)
        (reference true 0) (reference true D.m) (branch g) rowCoeff * terminalPeriod x := by
    obtain ⟨ϑ, y, φ⟩ := x
    let level (z : Bool) (i : ℕ) := gridNodeLevel (ι := D.NodeIndex)
      (gridModulus ϑ) (reduceToTriangle ϑ true) (z, i, D.m)
    let sourceChar (z : Bool) (i : ℕ) :
        (gridChar ϑ z i (D.GridIndex z i D.m)).HasWeight (expAt z (i + 1))
          (gridLiftTamePart D.chiMLocal ϑ.tamePart z i) :=
      Eq.subst (motive := fun weight ↦ (gridChar ϑ z i (D.GridIndex z i D.m)).HasWeight weight _)
        ((pathWeights z).2.1 i) (gridChar_hasWeight ϑ z i (D.GridIndex z i D.m))
    let kernels (z : Bool) (i : ℕ) := ThetaLift.thetaKernel ((pathWeights z).1 i)
      (1 * P.jetScale D.towerExp) (sourceChar z i)
      (gridChar_hasWeight ϑ z i (D.GridIndex z (i + 1) D.m)) (level z i)
    let algebraicChain (z : Bool) (S : ThetaLift.GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex)
        (F : D.GridForm z 0 D.m) :=
      chain (kernels z) (fun i ↦ gridEdgeVacuumDatum (ι := D.NodeIndex) (gridModulus ϑ)
        (P.vacuumScale D.towerExp) S (rowEdge z i D.m)) D.m
        ((D.gridSpace 0 z 0 D.m).toAlgForm ((pathWeights z).2.2 0 zero_le) F)
    have hc (z : Bool) (S : ThetaLift.GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex)
        (F : D.GridForm z 0 D.m) :
        ((GridPath.row D.m D.m).formMap S z (D.gridSpace 0 z)
          (fun a i ↦ ThetaLift.Exchange.kernelPair (D.gridParam z 0 a i) (D.gridSigns z 0 a i) true)
          (fun a i ↦ transposedMove (D := D) (ϑ := ϑ) (z := z) (a := a) (b := i))
          (fun a i ↦ liftMove (D := D) (ϑ := ϑ) (z := z) (a := a) (b := i)) F).val =
          ofAlgForm (param z D.m) (D.gridSigns z 0 D.m D.m)
            ((rowCoeff z * gridNodeResidueLevelIndex (ι := D.NodeIndex) (reduceToTriangle ϑ true) (z, D.m, D.m) /
              gridNodeResidueLevelIndex (ι := D.NodeIndex) (reduceToTriangle ϑ true) (z, 0, D.m)) •
              algebraicChain z S F) := by
      exact GridPath.row_formMap_eq_ofAlgForm_smul_chain_of_vacuumDatum (ι := D.NodeIndex)
        (sign := fun z a i ↦ D.gridSigns z 0 a i) (κ := columnsOfLastPath z) (e := expAt z) (l := param z)
        (ThetaLift.gridModulusIdeal_le_triangleIdeal (D.levelPlaces ϑ.toTameChar)
          (depth := D.natB) NeZero.one_le (fun z ↦ triangleModulus z ϑ) rfl rfl true)
        (ThetaLift.gridModulusIdeal_le_triangleIdeal (D.levelPlaces ClassField.TameChar.one)
          (depth := D.natB) NeZero.one_le (fun z ↦ triangleModulus (D := D) z 1) rfl rfl true)
        D.m D.m S z (D.gridSpace 0 z)
        (fun a i ↦ ThetaLift.Exchange.kernelPair (D.gridParam z 0 a i) (D.gridSigns z 0 a i) true)
        (fun a i ↦ transposedMove (D := D) (ϑ := ϑ) (z := z) (a := a) (b := i))
        (fun i _ ↦ gridChar ϑ z i)
        (fun i b ↦ D.gridHarmonic 0 true z i z i b (i + 1) b)
        (sourceChar z) (fun i ↦ gridChar_hasWeight ϑ z i (D.GridIndex z (i + 1) D.m))
        ((pathWeights z).1) (isStdLast z) ((pathWeights z).2.2)
        (P.vacuumScale D.towerExp) (P.vacuumScale_ne_zero D.towerExp) (1 * P.jetScale D.towerExp) (by simp)
        (fun i _ ↦ by
          have h_weight : D.gridWeight z i (D.GridIndex z i D.m) = expAt z (i + 1) :=
            (pathWeights z).2.1 i
          rw [New.Data.gridHarmonic, h_weight]
          rfl)
        (fun i hi ↦
          ((gridLiftChar_isEdgeFamily D.chiZero_hasWeight D.chiM_hasWeight D.gap
            (fun ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m ↦ ϑ.toTameChar) z true i
            (fun τ ↦ by simpa only [Nat.zero_add] using D.liftWeight_add 0 τ (i + 1))
            (D.paramsCorrespond_grid_succ_left z i D.m hi le_rfl)).isArrow_modDatum
            (i := ϑ) (S := D.gridSpace 0 z i D.m) (T := D.gridSpace 0 z (i + 1) D.m)
            (Ψ := Pi.single (S (rowEdge z i D.m)) 1)).1) F
        ((D.gridSpace 0 z 0 D.m).toAlgForm ((pathWeights z).2.2 0 zero_le) F)
        (ofAlgForm_toAlgForm ((pathWeights z).2.2 0 zero_le) F).symm
    let W := gridTuplesOn (gridModulus ϑ).ResidueRing D.NodeIndex (TwoGridPath.last D.m).edges
    let initial (z : Bool) : D.GridForm z 0 D.m := z.rec y φ
    let terminalAlg (S : ThetaLift.GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex) (z : Bool) :=
      algebraicChain z S (initial z)
    let terminalForm (S : ThetaLift.GridEdgeTuple (gridModulus ϑ).ResidueRing D.NodeIndex) (z : Bool) :
        D.GridForm z 0 D.m →ₗ[ℂ] D.GridForm z D.m D.m :=
      (GridPath.row D.m D.m).formMap S z (D.gridSpace 0 z)
        (fun a i ↦ ThetaLift.Exchange.kernelPair (D.gridParam z 0 a i) (D.gridSigns z 0 a i) true)
        (fun a i ↦ transposedMove (D := D) (ϑ := ϑ) (z := z) (a := a) (b := i))
        (fun a i ↦ liftMove (D := D) (ϑ := ϑ) (z := z) (a := a) (b := i))
    let index (z : Bool) (i : ℕ) := gridNodeResidueLevelIndex (ι := D.NodeIndex)
      (reduceToTriangle ϑ true) (z, i, D.m)
    let scale (z : Bool) : ℂ := rowCoeff z * index z D.m / index z 0
    have h_left (S) : (terminalForm S false y).val =
        ofAlgForm (param false D.m) (D.gridSigns false 0 D.m D.m) (scale false • terminalAlg S false) :=
      hc false S y
    have h_right (S) : (terminalForm S true φ).val =
        ofAlgForm (param true D.m) (D.gridSigns true 0 D.m D.m) (scale true • terminalAlg S true) :=
      hc true S φ
    have h_integral := sum_diagonalLinePeriod_eq_mul_normalizedBranchingClassPeriod_of_gridNodeLevel
      (ι := D.NodeIndex) (m := D.m) (κ := columnsOfLastPath) (e := fun z ↦ expAt z D.m)
      (s := fun z ↦ D.gridSigns z 0 D.m D.m) (σ := D.gridDiagEquiv D.m) (d := true)
      (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime)
      (D.levelPlaces ClassField.TameChar.one).apart (D.levelPlaces ϑ.toTameChar).apart D.natB
      (ThetaLift.gridModulusIdeal_le_triangleIdeal (D.levelPlaces ϑ.toTameChar)
        (depth := D.natB) NeZero.one_le (fun z ↦ triangleModulus z ϑ) rfl rfl true)
      (ThetaLift.gridModulusIdeal_le_triangleIdeal (D.levelPlaces ClassField.TameChar.one)
        (depth := D.natB) NeZero.one_le (fun z ↦ triangleModulus (D := D) z 1) rfl rfl true)
      (ThetaLift.gridModulusIdeal_le_triangleIdeal (D.levelPlaces ϑ.toTameChar)
        (depth := D.natB) NeZero.one_le (fun z ↦ triangleModulus z ϑ) rfl rfl false)
      rfl rfl rfl rfl
      ((pathWeights false).2.2 D.m le_rfl) ((pathWeights true).2.2 D.m le_rfl)
      (D.gridSigns_eq_one le_rfl) D.gridParam_interlace (D.gridSpace 0 false D.m D.m)
      (ThetaLift.gridNodeSpace_diagonal_eq_sum (ι := D.GridIndex) D.gridSigns D.spaceY
        (fun _ _ ↦ rfl) D.m le_rfl D.gridDiagEquiv
        (fun _ h ↦ D.sumElim_gridSigns_comp_gridDiagEquiv_symm h))
      (isConjKernelPair_gridKernel ⟨le_rfl, le_rfl⟩) (level false D.m) rfl g
      ((gridModulus ϑ).flipScalar Unit ^ D.m) W (Ψ ϑ) terminalAlg
      (fun S ↦ terminalForm S false y) (fun S ↦ terminalForm S true φ) rowCoeff
      (fun S _ ↦ h_left S) (fun S _ ↦ h_right S)
    exact h_integral
  exact ⟨c, hc, h_back _ (fun point ↦ ⟨_, h_last point⟩) g⟩

end New.Data

end
