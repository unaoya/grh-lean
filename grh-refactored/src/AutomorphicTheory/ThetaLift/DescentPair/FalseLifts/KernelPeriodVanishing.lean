module

public import AutomorphicTheory.ThetaLift.DescentPair.FalseLifts.DescentTowerVanishing
public import AutomorphicTheory.AutomorphicForm.General.StandardLevelBlocks
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.IntegralHyperbolicFrames
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.IsotropicSplitting

/-!
# Vanishing theta kernel periods of a false lift

Complete the datum on the second block by a translated vacuum on the first block. Vanishing in
the hyperbolic tower then gives the vanishing of each theta kernel period on the second block.
Class sums of invariant pairings are linear combinations of these periods.

## Relation to the literature

Source: undetermined. The proof passes from vanishing of the descents to vanishing of theta kernel periods.

Let V=V₁⊕V₂ with V₁ of small rank, and take a form on a definite U(V) that is killed by theta
descent, by the hyperplane sums at the chosen places (as good forms are), and by a Hecke polynomial
at one split place at the smallest root of lifts. Then it has zero theta periods over U(V₂), so the
forms built from these kernels are orthogonal to it. It is known that vanishing of lifts in a theta
tower kills theta periods on a subgroup. Related work: C. Wu, Poles of Eisenstein series and theta
lifts for unitary groups, arXiv 2104.11954, 2021; Ginzburg–Jiang–Soudry, Poles of L-functions and
theta liftings for orthogonal groups, 2009; Jiang–Wu, On (χ,b)-factors of cuspidal automorphic
representations of unitary groups I, 2016; Rallis, On the Howe duality conjecture, 1984.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil Weil

@[expose] public section

open ThetaLift

open Exchange

open Exchange


section MemberOrthogonality

namespace ThetaLift.Rows
open AutomorphicForm.Rows MatrixAlgebra.Rows ThetaLift.Rows UnitaryGroups.Rows Weil.Rows

open Matrix MeasureTheory ComplexConjugate Sum Fintype SiegelWeil Exchange Space DescentPair
  WeilData Fock Gf G ThetaKernel AutChar Prod

variable {E r n N ι l : Type} [Field E] [CMType E] [Fintype r] [DecidableEq r] [Fintype n]
  [DecidableEq n] [Fintype N] [DecidableEq N] [Fintype l] [DecidableEq l] [WeilData E]
  {O : DescentPair E r n}

variable {l₀ : NumberField.InfinitePlace E → r → ℤ} [Nonempty r]

open NumberField (InfinitePlace RingOfIntegers)

/-- Real translation of the vacuum transported back by the adelic point. -/
noncomputable def realShiftedVacuum {s : r → ℤˣ} {t : n → ℤˣ} (W : Space E r s)
    (V : Space E n t) (p : G E s × G E t) (x : InfinitePlace E × (n × r) → ℂ) : 𝒮 (W.hom V) :=
  (W.hom V).ϱ (matrixToVec (p.2⁻¹.adeleMatrix * vecToMatrix (realVec x) * p.1.adeleMatrix)) (vacElem _)

omit [Nonempty r] in
/-- A nonzero Weil translate has a nonvanishing real evaluation. -/
lemma exists_realVec_pairWeil_vacuum_ne_zero {s : r → ℤˣ} {t : n → ℤˣ} (W : Space E r s)
    (V : Space E n t) (a b : AutChar E) (p : G E s × G E t) :
    ∃ x, pairWeil W V a b p (vacElem _) (realVec x) ≠ 0 := by
  have hφ : pairWeil W V a b p (vacElem _) ≠ 0 := fun h_zero ↦ by
    simpa using congrArg (fun φ ↦ dataInner (W.hom V) φ φ) h_zero
  exact not_forall.1 (mt eq_zero_of_apply_realVec_eq_zero hφ)

omit [Nonempty r] in
/-- Projecting the translated vacuum fixes it, and its theta kernel reads the given nonzero value. -/
lemma realShiftedVacuum_spec {s : r → ℤˣ} {t : n → ℤˣ} (W : Space E r s)
    (V : Space E n t) (a b : AutChar E) (T : Set (FinPlace E)) (p : G E s × G E t)
    (x : InfinitePlace E × (n × r) → ℂ) (hx : pairWeil W V a b p (vacElem _) (realVec x) ≠ 0) :
    let φ := realShiftedVacuum W V p x
    projOn (W.hom V) T φ = φ ∧ pairTheta W V a b φ p ≠ 0 := by
  let x' : n × r → 𝔸 E := matrixToVec (p.2⁻¹.adeleMatrix * vecToMatrix (realVec x) *
    p.1.adeleMatrix)
  have hx' (i : n × r) (v : FinPlace E) : (x' i).2 v = 0 := by
    simp [x', realVec, mul_apply, snd_sum]
  dsimp only [realShiftedVacuum]
  constructor
  · rw [projOn_rho _ fun i v _ ↦ hx' i v, projOn_vacElem]
  · rwa [pairTheta, ← rho_pairWeil, theta_rho]

open scoped Classical in
/-- Let the archimedean parameter `l₀` on `W` correspond to the parameter `O.paramV` on `I_n`
(`O.FitsParams`), and let the residue characters `O.tamePart` be nontrivial at the twist places. A
false lift is here an algebraic form `Ξ` on the definite group `U(I_n)` with three properties. It is
killed by the hyperplane sums at the chosen places. It is killed by the theta descent
`O.normalizedDescent` to `W`. It is killed by the Hecke polynomial at a split place `w` off the
level, taken at the number `O.liftHeckeRoot w` of modulus `q^(1 - n + r / 2)`, `q` the norm of `w`.
Let `ε` split `I_n = I_N ⊕ I_l` with `2 r + 2 N + 3 < n`. Then the integral over `h₂` in the adelic
quotient of `U(I_l)` of the conjugate theta kernel of the pair `O.W, I_l` times the matrix
coefficient `algFormCoeff 1 (gramForm ζ) Ξ` at `(h₁, h₂) γ` is zero. This holds for every vector
`ζ`, every character `b` of `U(1)` twisting the kernel, all `g` and `h₁`, every finite `γ` supported
on `O.places`, and all data `φ` that are the vacuum off these places and their conjugates. -/
theorem integral_conj_pairTheta_mul_algFormCoeff_eq_zero (hO_fits : O.FitsParams l₀)
    (h_twist : ∀ i : O.TwistIndex, O.tamePart (O.twistPlace i) ≠ 1) {Ξ : O.FormV}
    (h_reflect : O.HyperplaneSumsAnnihilate Ξ) (hθ : O.normalizedDescent Ξ = 0)
    {w : FinPlace E} {hw : star w ≠ w} {hw_off : w ∉ O.places.conjClosure}
    (h_hecke : O.heckePolyOnForms hw hw_off (O.liftHeckeRoot w) Ξ = 0)
    (h_rank : 2 * card r + 2 * card N + 3 < card n) (ε : N ⊕ l ≃ n)
    (ζ : WeylIndex n O.columnCount → ℂ) (b : AutChar E) (g : G E O.signs) (h₁ : G E (1 : N → ℤˣ))
    {γ : Gf E n} (hγ : γ ∈ supportedOn n O.places) {φ : 𝒮 (O.W.hom (stdSpace E l))}
    (hφ : projOn (O.W.hom (stdSpace E l)) O.places.conjClosureᶜ φ = φ) :
    ∫ h₂ : G E (1 : l → ℤˣ), conj (pairTheta O.W (stdSpace E l) O.charW b φ (g, h₂)) *
      algFormCoeff 1 (gramForm ζ) Ξ.val (blockEmb (e := ε) elim_one_one.symm (h₁, h₂) * (1, γ))
      ∂(stdSpace E l).quotMeasure = 0 := by
  -- Absorb the theta kernel of `W` into the matrix coefficient and apply
  -- `integral_blockEmb_eq_zero_of_descentsVanish`. All functions are conjugated, as in
  -- `DescentsVanish`.
  let T : Set (FinPlace E) := O.places.conjClosureᶜ
  let diag : G E 1 × G E 1 →* G E 1 := blockEmb (e := ε) elim_one_one.symm
  let y : G E 1 → ℂ := star (algFormCoeff 1 (gramForm ζ) Ξ.val)
  have hy : (stdSpace E n).IsAutomorphic y := isAutomorphic_star_algFormCoeff _ Ξ
  -- The descents of the translate `y₁` to `W ⊕ ℍ^N` vanish, as `γ` is `1` off `O.places`.
  let y₁ (h : G E 1) : ℂ := y (h * (1, γ))
  have hy₁ : (stdSpace E n).IsAutomorphic y₁ := hy.comp_mul_right (1, γ)
  have hy₁_desc : DescentsVanish (hyperbolicSum N O.W) (stdSpace E n)
      (O.charW * upsilonU1 ^ card N) T y₁ :=
    (descentsVanish_hyperbolicSum hO_fits h_twist h_reflect hθ h_hecke h_rank ζ).comp_mul_right hy
      fun v hv ↦ by simp [mem_supportedOn.1 hγ v (hv ∘ .inl) (hv ∘ .inr)]
  -- Complete `φ` by a datum `φ''` on the first block whose kernel is not zero at `(g, h₁)`.
  obtain ⟨x, hx⟩ := exists_realVec_pairWeil_vacuum_ne_zero O.W (stdSpace E N) O.charW b⁻¹ (g, h₁)
  let φ'' := realShiftedVacuum O.W (stdSpace E N) (g, h₁) x
  obtain ⟨hφ'', hc''⟩ := realShiftedVacuum_spec O.W (stdSpace E N) O.charW b⁻¹ T (g, h₁) x hx
  change pairTheta O.W (stdSpace E N) O.charW b⁻¹ φ'' (g, h₁) ≠ 0 at hc''
  let Φ : 𝒮 (O.W.hom (stdSpace E n)) := boxProd (homSigns_sum_target (e := ε) (by simp)) φ'' φ
  have hΦ : projOn _ T Φ = Φ := by rw [← boxProd_projOn, hφ'', hφ]
  let ϑ (h : G E 1) : ℂ := pairTheta O.W (stdSpace E n) O.charW 1 Φ (g, h)
  let y₂ (h : G E 1) : ℂ := ϑ h * y₁ h
  have hy₂_rat : (stdSpace E n).Γ.FixesLeft y₂ := fun δ hδ h ↦
    congrArg₂ (· * ·) ((pairThetaKer O.W (stdSpace E n) O.charW 1).swap.theta_rat_mul δ hδ h)
      (hy₁.rat_mul δ hδ h)
  -- The level off the places of `O.places` fixes `y₂`: it fixes `Φ`, as the character of `W` is
  -- unramified, and it fixes `Ξ` and commutes with `γ`.
  have hy₂_level : HasLevel y₂ (stdLevel E n ⊓ supportedOn n T) := by
    intro k hk h
    have hk_off : k ∈ Gf.trivialOn n O.places := supportedOn_compl.le hk.2
    have h_datum : pairWeil O.W (stdSpace E n) O.charW 1 ((1, 1), (1, k)) Φ = Φ := by
      rw [pairWeil_eq_smul_of_projOn_eq _ hΦ (one_mem _) hk]
      simp [upsilonU1_detFin_eq_one_of_mem_stdLevel hk.1]
    have h_kernel : ϑ (h * (1, k)) = ϑ h := by
      simp only [ϑ]
      rw [← mul_one g, ← mk_mul_mk, pairTheta_mul, mul_one]
      exact congrArg (pairTheta O.W (stdSpace E n) O.charW 1 · (g, h)) h_datum
    have h_form : algFormRep O.columnCount O.detExp k Ξ.val = Ξ.val :=
      Ξ.algFormRep_eq_self_of_mem (inf_trivialOn_le_levelOf ⟨hk.1, hk_off⟩)
    have h_comm : h * (1, k) * (1, γ) = h * (1, γ) * (1, k) := by
      simp [mul_assoc h, (commute_supportedOn_trivialOn hγ hk_off).eq]
    simp only [y₂, y₁, y, h_kernel, h_comm, Pi.star_apply, ← algFormCoeff_algFormRep _ k, h_form]
  -- Kernels multiply in the sum `W ⊕ ℍ^N`, so a descent of `y₂` to `ℍ^N` is a descent of `y₁`.
  have hy₂_desc :
      DescentsVanish (hyperbolicSpace E N) (stdSpace E n) (1 * upsilonU1 ^ card N) T y₂ := by
    refine fun φ' hφ' ↦ funext fun g' ↦ ?_
    let Φ' : 𝒮 ((hyperbolicSum N O.W).hom (stdSpace E n)) := boxProd homSigns_sum_source φ' Φ
    have hΦ' : projOn _ T Φ' = Φ' := (boxProd_projOn ..).symm.trans (by rw [hφ', hΦ])
    have h_kernel (h : G E 1) :
        pairTheta (hyperbolicSum N O.W) (stdSpace E n) (O.charW * upsilonU1 ^ card N) 1 Φ'
          (.sum (g', g), h) =
          pairTheta (hyperbolicSpace E N) (stdSpace E n) (1 * upsilonU1 ^ card N) 1 φ' (g', h) * ϑ
            h := by
      rw [mul_comm O.charW, one_mul]
      exact (congrArg _ (pairWeil_boxProd_source ..)).trans (theta_boxProd_source ..)
    refine (integral_congr_ae (.of_forall fun h ↦ ?_)).trans
      (congrFun (hy₁_desc Φ' hΦ') (.sum (g', g)))
    change pairTheta (hyperbolicSpace E N) _ _ 1 φ' (g', h) * y₂ h =
      pairTheta (hyperbolicSum N O.W) _ _ 1 Φ' (.sum (g', g), h) * y₁ h
    rw [h_kernel, mul_assoc]
  have h_period : ∫ h₂, y₂ (diag (h₁, h₂)) ∂(stdSpace E l).quotMeasure = 0 :=
    integral_blockEmb_eq_zero_of_descentsVanish (.mul (by fun_prop) hy₁.continuous) hy₂_rat
      hy₂_level ε _ hy₂_desc h₁
  -- Kernels multiply in the sum `I_n = I_N ⊕ I_l` too.
  have h_factor (h₂ : G E 1) : ϑ (diag (h₁, h₂)) =
      pairTheta O.W (stdSpace E N) O.charW b⁻¹ φ'' (g, h₁) *
        pairTheta O.W (stdSpace E l) O.charW b φ (g, h₂) := by
    have h_mat : (diag (h₁, h₂)).adeleMatrix.submatrix ε ε = fromBlocks h₁.adeleMatrix 0 0
      h₂.adeleMatrix := by
      simp [diag, blockEmb]
    simp only [← inv_mul_cancel b, ϑ, pairTheta, Φ]
    rw [pairWeil_boxProd_target (by simp) _ _ _ _ h_mat, theta_boxProd_target (by simp) _ (by simp)]
  simp only [y₂, h_factor, mul_assoc, integral_const_mul, mul_eq_zero, hc'', false_or] at h_period
  rw [← star_eq_zero, ← starRingEnd_apply, ← integral_conj, ← h_period]
  simp [y₁, y, diag]

/-- Embed a real unitary point in the second block of `I_n = I_N ⊕ I_l`. -/
noncomputable def secondBlockReal (ε : N ⊕ l ≃ n) (u : GInf E (1 : l → ℤˣ)) : GInf E (1 : n → ℤˣ) :=
  let block : G E (1 : N → ℤˣ) × G E (1 : l → ℤˣ) →* G E (1 : n → ℤˣ) :=
    G.blockEmb (e := ε) elim_one_one.symm
  (block (1, (u, 1))).1

open scoped Classical in
/-- Let the archimedean parameter `l₀` on `W` correspond to the parameter `O.paramV` on `I_n`
(`O.FitsParams`), and let the residue characters `O.tamePart` be nontrivial at the twist places. Let
the algebraic form `Ξ` on `U(I_n)` be killed by the hyperplane sums at the chosen places. Let `Ξ`
also be killed by the theta descent `O.normalizedDescent` to `W`, and by the Hecke polynomial at the
number `O.liftHeckeRoot w` for a split place `w` off the level. Let `ε` split `I_n = I_N ⊕ I_l` with
`2 #r + 2 #N + 3 < #n`, and let `x` be supported on `O.places`. Let `ϑ` be a function on the finite
points of `U(I_l)` whose coordinates, moved by the real points, are multiples of conjugate theta
kernels of the pair `O.W, I_l` with data that are the vacuum off `O.places` and their conjugates.
Let the conjugate-linear map `C` carry its values to the space of values of `Ξ`, equivariantly for
the real points of `U(I_l)` acting by `conjWeylRep`, the representation of the given weight. Then
the invariant inner product `gramForm` of `C (ϑ h)` with `Ξ ((h₁, h) x)`, the block point being
`U.block ε (h₁, h)`, is left invariant under the rational points. Its class sum `stdClassSum` is
zero at every level `K` that fixes it. -/
theorem stdClassSum_gramForm_eq_zero (hO_fits : O.FitsParams l₀)
    (h_twist : ∀ i : O.TwistIndex, O.tamePart (O.twistPlace i) ≠ 1) {Ξ : O.FormV}
    (h_reflect : O.HyperplaneSumsAnnihilate Ξ) (hθ : O.normalizedDescent Ξ = 0)
    {w : FinPlace E} {hw : star w ≠ w} {hw_off : w ∉ O.places.conjClosure}
    (h_hecke : O.heckePolyOnForms hw hw_off (O.liftHeckeRoot w) Ξ = 0)
    (h_rank : 2 * card r + 2 * card N + 3 < card n) (ε : N ⊕ l ≃ n) {κ : InfinitePlace E → ℕ → ℕ}
    (C : (WeylIndex l κ → ℂ) →ₗ⋆[ℂ] WeylIndex n O.columnCount → ℂ)
    (hC : ∀ (u : GInf E (1 : l → ℤˣ)) (ζ : WeylIndex l κ → ℂ),
      conjWeylRep O.columnCount O.detExp (secondBlockReal ε u) (C ζ) =
        C (conjWeylRep κ 0 u ζ))
    (ϑ : Gf E l → WeylIndex l κ → ℂ)
    (c : WeylIndex l κ → ℂ) (g : WeylIndex l κ → G E O.signs)
    (b : WeylIndex l κ → AutChar E) (φ : WeylIndex l κ → 𝒮 (O.W.hom (stdSpace E l)))
    (hφ : ∀ j, projOn (O.W.hom (stdSpace E l)) O.places.conjClosureᶜ (φ j) = φ j)
    (h_coord : ∀ (j : WeylIndex l κ) (u : GInf E (1 : l → ℤˣ)) (h : Gf E l),
      conjWeylRep κ 0 u⁻¹ (ϑ h) j =
        c j * conj (pairTheta O.W (stdSpace E l) O.charW (b j) (φ j) (g j, u, h)))
    (h₁ : Gf E N) {x : Gf E n} (hx : x ∈ supportedOn n O.places) :
    let f (h : Gf E l) : ℂ := gramForm (C (ϑ h)) (Ξ (U.block ε (h₁, h) * x))
    (∀ δ ∈ (stdSpace E l).Γ, ∀ h : Gf E l, f (δ.2 * h) = f h) ∧
      ∀ (K : Subgroup (Gf E l)) [IsLevel K], K ≤ rightStabilizer f → stdClassSum K f = 0 := by
  intro f
  let diag : G E 1 × G E 1 →* G E 1 := blockEmb (e := ε) elim_one_one.symm
  -- One kernel and one matrix coefficient `y j` for each coordinate of `ϑ`.
  let y (j : WeylIndex l κ) : G E 1 → ℂ := algFormCoeff 1 (gramForm (C (Pi.single j 1))) Ξ.val
  let F (j : WeylIndex l κ) (h₂ : G E 1) : ℂ :=
    conj (pairTheta O.W (stdSpace E l) O.charW (b j) (φ j) (g j, h₂)) *
      y j (diag ((1, h₁), h₂) * (1, x))
  have hy (j : WeylIndex l κ) : (stdSpace E n).IsAutomorphic (y j) :=
    isAutomorphic_algFormCoeff Ξ.val
  have hF_cont (j : WeylIndex l κ) : Continuous (F j) :=
    .mul (by fun_prop) ((hy j).continuous.comp (by fun_prop))
  have hF_rat (j : WeylIndex l κ) : (stdSpace E l).Γ.FixesLeft (F j) := fun δ hδ h₂ ↦ by
    have h_diag : diag ((1, h₁), δ * h₂) = diag (1, δ) * diag ((1, h₁), h₂) := by
      rw [← map_mul diag, mk_mul_mk 1, one_mul]
    refine congrArg₂ (conj · * ·)
      ((pairThetaKer O.W (stdSpace E l) O.charW (b j)).swap.theta_rat_mul δ hδ h₂) ?_
    rw [h_diag, mul_assoc, (hy j).rat_mul (diag (1, δ)) (by simpa [diag])]
  have hF_int (j : WeylIndex l κ) : Integrable (F j) (stdSpace E l).quotMeasure :=
    (isRapid_of_isCocompact (hF_cont j) (hF_rat j)
      ((stdSpace E l).isCocompact_of_definite (by simp))).integrable (hF_cont j)
  -- The sum of the `c j * F j` is `f` at the finite part, since `C` is equivariant.
  have h_sum (u : GInf E (1 : l → ℤˣ)) (h : Gf E l) : ∑ j, c j * F j (u, h) = f h := by
    let k : GInf E (1 : n → ℤˣ) := (diag ((1, h₁), u, h)).1⁻¹
    have h_move : f h = gramForm (C (conjWeylRep κ 0 u⁻¹ (ϑ h)))
        (conjWeylRep O.columnCount O.detExp k (Ξ (U.block ε (h₁, h) * x))) := by
      have hk : k = secondBlockReal ε u⁻¹ := funext fun _ ↦ Subtype.ext rfl
      rw [← hC u⁻¹ (ϑ h), ← hk, gramForm_conjWeylRep]
    simp only [F, ← mul_assoc (c _), ← h_coord, h_move]
    generalize conjWeylRep κ 0 u⁻¹ (ϑ h) = v
    conv_rhs => rw [pi_eq_sum_univ' v]
    simp [y, algFormCoeff_apply, -map_inv]
    rfl
  refine ⟨fun δ hδ h ↦ ?_, fun K _ hK ↦ ?_⟩
  · rw [← h_sum (δ.1 * 1) (δ.2 * h), ← h_sum 1 h]
    exact Finset.sum_congr rfl fun j _ ↦ congrArg (c j * ·) (hF_rat j δ hδ (1, h))
  -- The class sum of `f` is a linear combination of the periods of the `F j`.
  have h_class : ∫ h₂, ∑ j, c j * F j h₂ ∂(stdSpace E l).quotMeasure =
      (stdLevelIndex K : ℂ)⁻¹ * stdClassSum K f :=
    integral_quotMeasure_eq_classSum (fun δ hδ h₂ ↦ by simp only [hF_rat _ δ hδ h₂])
      (by simp [h_sum]) K hK (continuous_finsetSum _ fun j _ ↦ (hF_cont j).const_mul _)
  have h_period (j : WeylIndex l κ) : ∫ h₂, F j h₂ ∂(stdSpace E l).quotMeasure = 0 :=
    integral_conj_pairTheta_mul_algFormCoeff_eq_zero hO_fits h_twist h_reflect hθ h_hecke h_rank
      ε _ (b j) (g j) (1, h₁) hx (hφ j)
  simpa [integral_finsetSum _ fun j _ ↦ (hF_int j).const_mul _, integral_const_mul, h_period]
    using h_class

end ThetaLift.Rows

end MemberOrthogonality
