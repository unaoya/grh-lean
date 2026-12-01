module

public import New.ThetaLift.AuxiliaryPair
public import New.ThetaLift.HeckeValues.CharacterLiftCore
public import New.YoungDiagram.RegularParameters.KernelsRegularParameters
public import New.JetEstimates.Kernels.JetConjugateBounds
public import Lib.ClassField.HeckeCharacter.SplitTameCharacters
public import Lib.Weil.CompactLift.ThetaKernelDefs
public import Lib.Weil.DualPair.GaloisLaw
public import New.ThetaFunction.Vacuum.ShortVectors
public import New.NumberTheory.Fields.SplitLevel.UpperBoundSplitLevel
public import New.Lattice.GradedLattices
public import New.ThetaLift.AdmissibleTranslateCombinations
public import Lib.Weil.Periods.Grading
public import Lib.Adelic.AutomorphicForms.PAdicGauge
public import Lib.Adelic.Unitary.NegativeSignCounts
public import Lib.ClassField.HeckeCharacter.AlgebraicValues
public import Lib.General.LinearAlgebra.TensorChains
public import Lib.Weil.DualPair.WeilAction

/-!
# Conjugation of the pair lift

The pair lift commutes with conjugation of its character data.
-/

@[expose] public section

noncomputable section

namespace New

open NumberField (InfinitePlace)

/-!
## Galois conjugates of the lift

With no places of the twist and even rank, a conjugate of the lift is, up to simple factors, the
lift of the conjugate character. The semilinear map that conjugates Taylor series of theta
functions is moved past the Weil operators; on the block datum it acts by a central element, which
only permutes the classes of `U(1)`.
-/

section CharacterLiftGalois

open Matrix Finset Fintype Space Prod G Rows Parameters

/-- Conjugates of the lift. The parameters `P` and the natural number `s` give the CM field `P.E s`
over the imaginary quadratic field `K P`, the positive number `P.bigOmega s` and the scale
`P.jetScale s` at which Taylor series of theta functions are taken. Fix places `S` of `P.E s` with
no places of the twist (`S.TwistIndex` is empty), and `σ ∈ Gal(ℂ/K P)`. Data `X : LValueData` on
`S` add row lengths `X.rowLength τ` at the infinite places and a character `X.u1Char` of adelic
`U(1)`. The lift `X.pairLift` is the class sum over `U(1)` of the theta kernel of `X`; its value
at a finite point `h` of `U(n)` is a vector of the Weyl module of the one-row weight, with
coordinates `i` indexed by a basis tableau `i τ` at each `τ`.

There are constants `t`, `l` and `u` with `‖t‖ = (√(P.bigOmega s))⁻¹` and `l ≠ 0` such that the
following holds for all data `X` on `S` with `card n = 2 * m`. Let `e = placePerm s σ`, the
permutation of the infinite places by `σ`, and let `Y = X.conj σ` with character `μ`. Put
`D = ∑ τ, X.rowLength τ`. The conjugate under `σ` of
the `i`-th coordinate of `X.jetScaledPairLift` at `h` is the product of `t ^ D`, `l`
and three more factors. The first is the value at `u` of `Y.descentPair.charV`, which is `μ` times
the `m`-th power of the character `WeilData.upsilonU1`. The second is
`multiplierRatio σ = σ Δ / Δ`, for the multiplier `Δ` of the Weil representation, at the finite
component of the map `x ↦ h x` on columns, the image of `(1, 1, h)` under `G.onHom`. The third is
the coordinate of the lift of `Y` at `h` with index `τ ↦ i (e⁻¹ τ)`.
The conjugate data are now supplied by `LValueData.conj`. -/
lemma LValueData.map_pairLift {P : Parameters} {s : ℕ} (n : Type) [Fintype n] [DecidableEq n]
    (S : LevelPlaces (P.E s)) (h_no_twist : IsEmpty S.TwistIndex) (σ : Gal(ℂ/K P)) :
    ∃ (t l : ℂ) (u : unitary (𝔸 (P.E s))),
      ‖t‖ = (√(P.bigOmega s))⁻¹ ∧
      l ≠ 0 ∧
      ∀ {X : LValueData (P.E s) n} {m : ℕ},
        X.toLevelPlaces = S →
        let e := placePerm s σ
        let Y := X.conj σ
        ∀ (_hm : Fintype.card n = 2 * m)
          (h : Gf (P.E s) n) (i : WeylIndex n X.descentPair.columnCount),
          σ (X.jetScaledPairLift h i) =
            (t ^ ∑ τ : NumberField.InfinitePlace (P.E s), X.rowLength τ) *
              (l * Y.descentPair.charV.val u) *
              multiplierRatio σ (G.onHom (s := X.descentPair.signs) (s' := 1) (1, 1, h)).snd *
              Y.pairLift h fun τ : NumberField.InfinitePlace (P.E s) ↦ i (e.symm τ) := by
  -- Both sides are class sums over `U(1)`, the right one after translation by `z⁻¹`; compare them
  -- term by term. The kernels are jets of data, and the semilinear map `L` of
  -- `exists_isJetConjugation` carries one datum to a multiple of the other.
  obtain ⟨t, b, L, hL⟩ := exists_isJetConjugation (stdLineHom (P.E s) n) σ
  have hS_disjoint : S.places.IsConjDisjoint := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    exact S.apart.star_ne i j hj.symm
  obtain ⟨z, a, rfl, ha⟩ := hL.scalesTranslations.exists_eq_unitary_mul_unit hS_disjoint
  let l := Space.ScalesTranslations.schrodingerVacuumCoeff L z
  obtain ⟨h_vac, hL_schrodinger⟩ := hL.scalesTranslations.map_schrodingerOp_of_factors hS_disjoint ha
  have hl : l ≠ 0 := by
    intro hl_zero
    dsimp only [l] at hl_zero
    have h_zero : (stdLineHom (P.E s) n).vacElem = 0 :=
      hL.eq_zero_of_map_eq_zero vacElem_mem_finitePart (by rw [h_vac, hl_zero, zero_smul])
    simpa [h_zero] using (stdLineHom (P.E s) n).dataInner_vacElem_vacElem
  obtain ⟨ht_sq : ‖t‖ ^ 2 = (P.bigOmega s)⁻¹, hL_scale, hL_jet⟩ := hL
  refine ⟨t, l, detFin 1 (scalarFin Unit z⁻¹), ?_, hl, ?_⟩
  · rw [← Real.sqrt_sq (norm_nonneg t), ht_sq, Real.sqrt_inv]
  rintro X m rfl e Y hm h i
  have hμ := (X.hasWeight.conjChar_spec (σ := σ) apply_Phi_eq_Phi_placePerm).2
  set D : ℕ := ∑ τ : InfinitePlace (P.E s), X.rowLength τ
  set c : ℂ := t ^ D * (l * Y.descentPair.charV.val (detFin 1 (scalarFin Unit z⁻¹))) *
    multiplierRatio σ (G.onHom (s := X.descentPair.signs) (s' := 1) (1, 1, h)).snd
  set i' : WeylIndex n Y.descentPair.columnCount := fun τ : InfinitePlace (P.E s) ↦ i (e.symm τ)
  suffices h_term : ∀ g : Gf (P.E s) Unit, σ (P.jetScale s) ^ D * σ (X.kernelForm g h i) =
      c * Y.kernelForm (g * scalarFin Unit z⁻¹) h i' by
    have hX_sum : X.jetScaledPairLift h i =
        P.jetScale s ^ D * stdClassSum X.chosenLevel fun g ↦ X.kernelForm g h i :=
      congrArg (P.jetScale s ^ D * ·) (map_classSum (LinearMap.proj i ∘ₗ evalForm h) X.kernelForm)
    have hY_sum : Y.pairLift h i' =
        stdClassSum X.chosenLevel fun g ↦ Y.kernelForm (g * scalarFin Unit z⁻¹) h i' := by
      rw [Y.pairLift_eq_stdClassSum_translate (scalarFin Unit z⁻¹)]
      exact map_classSum (LinearMap.proj i' ∘ₗ evalForm h) _
    rw [hX_sum, hY_sum, map_mul, map_pow, map_classSum, mul_classSum, mul_classSum]
    exact congrArg (stdClassSum X.chosenLevel) (funext h_term)
  intro g
  -- The jets of `f = ω(g, h) blockDatum` are the kernel of `X`; its image under `L` is a multiple
  -- of the datum of `Y` at `(g z⁻¹, h)`.
  let V : Space (P.E s) (n × Unit) (homSigns 1 1) := stdLineHom (P.E s) n
  let f : V.finitePart := pairWeilFinite (stdSpace (P.E s) Unit) (stdSpace (P.E s) n)
    X.descentPair.charW X.descentPair.charV (g, h) X.descentPair.blockDatum
  calc σ (P.jetScale s) ^ D * σ (X.kernelForm g h i)
    _ = σ ((schurJet X.descentPair.columnCount (jetSeries V (P.jetScale s) f) *ᵥ 1) i) := by
      rw [← map_pow, ← map_mul, ← X.schurJet_jetSeries_eq_kernelForm]
      rfl
    _ = (schurJet X.descentPair.columnCount
          ((jetSeries V (P.jetScale s) f).map (σ : ℂ →+* ℂ)) *ᵥ 1) i := by
      simp [mulVec, dotProduct, ← map_schurJet X.isLiftWeight]
    _ = (schurJet Y.descentPair.columnCount (jetSeries V t (L f)) *ᵥ 1) i' := by
      rw [hL_jet f f.prop, schurJet_rename_perm X.isLiftWeight.1 e, submatrix_mulVec_equiv]
      rfl
    _ = c * Y.kernelForm (g * scalarFin Unit z⁻¹) h i' := by
      rw [X.map_pairWeilFinite_blockDatum hL_scale h_no_twist hL_schrodinger hm Y rfl hμ g h]
      simp only [map_smul, smul_mulVec, Pi.smul_apply, smul_eq_mul]
      have h_degree : (∑ τ, Y.rowLength τ) = D := Equiv.sum_comp e.symm X.rowLength
      rw [Y.schurJet_jetSeries_eq_kernelForm, h_degree]
      ring

end CharacterLiftGalois

end New

end
