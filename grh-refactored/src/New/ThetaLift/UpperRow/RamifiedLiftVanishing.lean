module

public import New.NumberTheory.Sizes.LevelPrimes
public import AutomorphicTheory.ThetaLift.Weil.Unramified.HeckeTransfer
public import New.AutomorphicForm.SourceForms.ScalingPrimitives
public import New.NumberTheory.Twists.TwistConductorPlaces
public import New.ThetaLift.UpperRow.ColumnLiftData

/-!
# Vanishing of lifts on ramified source forms

When the data are fixed by the indicated local scaling, the chain of lifts
annihilates the ramified source forms.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

namespace New.Data

variable {P : Parameters} (D : Data P) (ϑ : D.TameChar) (j : ℕ)

/-- Let `ν_j = D.chainChar ϑ j` be the character of `U(1)(𝔸)` used, for `j ≥ 1`, by the lift from
`X_{j-1}` to `X_j`. At a place `w` of `E` above the level `N`, the twist `rankTwist ν_j n`
(`ν_j` times `upsilonU1 ^ ⌊#n / 2⌋`) has a base change whose finite part is trivial on the local
units at `w`. -/
lemma charUnramifiedAt_rankTwist_of_N_mem (n : Type*) [Fintype n] (w : FinPlace D.E)
    (hw_N : ↑D.N ∈ w.asIdeal) :
    CharUnramifiedAt (rankTwist (D.chainChar ϑ j) n).baseChange.finPart w := by
  -- The tame part `D.liftTamePart` is trivial at `w` and `star w`, as places above `N` are neither
  -- chosen places (`not_isChosen_of_N_mem`) nor in `ϑ.Q`.
  have hQ (v : FinPlace D.E) (hv : ↑D.N ∈ v.asIdeal) : v ∉ ϑ.Q := fun hvQ ↦
    (D.normQ_mem_and_notMem_of_mem_Q ϑ (.inl hvQ)).right.right hv
  apply D.hasWeight_liftChar.hasWeight_rankTwist.charUnramifiedAt <;>
    simp [liftTamePart, not_isChosen_of_N_mem, ϑ.tamePart_eq_one, hQ, hw_N, TameChar.pow]

section Scalings

open TensorProduct

variable (w : D.piNPlaces)

/-- The finite adelic unitary groups of the definite spaces `X_j` and `X_{j+1}` act by the twisted
Weil action `ω` on the data of the theta lift `D.liftKernel ϑ j` from forms on `X_j` to forms on
`X_{j+1}`, twisted by the tame character `ϑ`. Let `w` be a prime dividing `π = D.piN`, the integer
of `E` with `π π̄ = N` for the level `N = D.N`, and `z` a scaling at `w`. Then the pair of scalars
`(z, z)` acts trivially. -/
lemma liftKernel_omega_scaling {z : unitary (𝔸f D.E)} (hz : D.IsScalingAt w z) :
    (D.liftKernel ϑ j).ω (scalarFin (D.X j) z, scalarFin (D.X (j + 1)) z) = 1 := by
  -- The pair fixes every linear map from `X_j` to `X_{j+1}`, and the characters of the lift are
  -- unramified above `N`.
  have h_split : star w.val ≠ w.val :=
    (ne_of_mem_of_not_mem w.property ((isSplitLevel_placesDividingLevelGenerator (P := P) (s := D.towerExp) D.N_modEq_one D.piN_mul_star).star_notMem _ w.property)).symm
  have hN_mem : ↑D.N ∈ w.val.asIdeal := (isSplitLevel_placesDividingLevelGenerator (P := P) (s := D.towerExp) D.N_modEq_one D.piN_mul_star).natCast_level_mem _ w.property
  have h_det (n m : Type) [Fintype n] [Fintype m] [DecidableEq m] (s : m → ℤˣ) :
      (rankTwist (D.chainChar ϑ (j + 1)) n).val (detFin s (scalarFin m z)) = 1 :=
    (D.charUnramifiedAt_rankTwist_of_N_mem ϑ (j + 1) n w hN_mem).det_maxCompactAt_eq_one h_split
      (D.scalarFin_mem_maxCompactAt_of_isScalingAt w m hz)
  simp [liftKernel_ω, Seesaw.pairWeilFinite_scalarFin, Prod.mk_one_one, h_det]

/-- Let `t` be a tensor of data of the first `m` lifts, so that `TensorChain.lift` is the composite
of these lifts, extended linearly in `t`. Let `z` be a scaling at a prime `w` dividing `π = D.piN`,
the integer of `E` with `π π̄ = N` for the level `N = D.N`, and let `j < m`. If `ω(1, z)`, acting on
factor `j` alone, fixes `t`, then the chain with data `t` sends `ψ - z ψ` to `0` for every algebraic
form `ψ` on `X_0`. -/
theorem tensorChainLift_sub_scaling_eq_zero {m j : ℕ} (hj : j < m)
    (t : TensorChain (fun i : ℕ ↦ (D.homX i).finitePart) m) {z : unitary (𝔸f D.E)}
    (hz : D.IsScalingAt w z)
    (h_fix : TensorChain.map (fun i : ℕ ↦
      if i = j then (D.liftKernel ϑ i).ω (1, scalarFin (D.X (i + 1)) z) else 1) m t = t)
    (ψ : D.FormX 0) :
    TensorChain.lift (fun i : ℕ ↦ (D.liftKernel ϑ i).lift)
      (ψ - algFormRep D.columnCount (D.lastEntry 0) (scalarFin (D.X 0) z) ψ) m t = 0 := by
  -- `ω(1, z)` on factor `j` inserts `z` after lift `j`; move it to the source.
  have h_moved : TensorChain.lift (fun i : ℕ ↦ (D.liftKernel ϑ i).lift)
        (algFormRep D.columnCount (D.lastEntry 0) (scalarFin (D.X 0) z) ψ) m t =
      TensorChain.lift (fun i : ℕ ↦ (D.liftKernel ϑ i).lift) ψ m t :=
    TensorChain.lift_algFormRep_of_map_eq (D.liftKernel ϑ)
      (z := fun i : ℕ ↦ scalarFin (D.X i) z) (fun i ↦ D.liftKernel_omega_scaling ϑ i w hz) hj h_fix
        ψ
  rw [TensorChain.lift_sub, h_moved, sub_self]

/-- Let `w` be a prime dividing `π = D.piN`, the integer of `E` with `π π̄ = N` for the level
`N = D.N`, let `t` be a tensor of data of the first `m` lifts, and let `j < m`. If `ω(1, z_w)`,
acting on factor `j` alone, fixes `t`, then the chain of lifts with data `t` annihilates the
ramified source forms: the forms on `X_0` of level `D.levelX 0` whose translates by `z_v ^ k`,
`0 ≤ k < N - 1`, have sum `0` for each prime `v` dividing `π`, where `z_v = D.scalingGenerator v` is
the chosen scaling at `v` (integral, `1` off `v` and `v̄`, of order `N - 1` modulo `v`). -/
theorem tensorChainLift_eq_zero_of_ramified {m j : ℕ} (hj : j < m)
    (t : TensorChain (fun i : ℕ ↦ (D.homX i).finitePart) m)
    (h_fix : TensorChain.map (fun i : ℕ ↦ if i = j then
      (D.liftKernel ϑ i).ω (1, scalarFin (D.X (i + 1)) (D.scalingGenerator w)) else 1) m t = t)
    {φ : D.SourceForm} (hφ : φ ∈ D.RamifiedSourceForm) :
    TensorChain.lift (fun i : ℕ ↦ (D.liftKernel ϑ i).lift) φ.val m t = 0 := by
  let ψ := D.scalingPrimitive w φ
  have hψ : φ.val =
      ψ.val - algFormRep D.columnCount (D.lastEntry 0) (scalarFin (D.X 0) (D.scalingGenerator w))
        ψ.val := D.scalingPrimitive_spec w hφ
  rw [hψ]
  exact D.tensorChainLift_sub_scaling_eq_zero ϑ w hj t (D.isScalingAt_scalingGenerator w) h_fix ψ

/-- For each `l`, the finite adelic unitary groups of the definite spaces `X_l` and `X_{l+1}` act
by the twisted Weil action `ω` on the data (Schwartz functions in `(D.homX l).finitePart`) of the
theta lift `D.liftKernel ϑ l` from forms on `X_l` to forms on `X_{l+1}`, twisted by the tame
character `ϑ`.
Let `τ i` lie in the tensor product of the data for `l = 2 i` and `l = 2 i + 1`, so that it gives a
map from forms on `X_{2i}` to forms on `X_{2i+2}`; `doubleLiftChain` is the composite of the first
`p` of these maps. Let `w` be a prime dividing `π = D.piN`, the integer of `E` with `π π̄ = N` for
the level `N = D.N`. If for some `i < p` the operator `ω(1, z_w)` on the second tensor factor fixes
`τ i`, then the composite annihilates the ramified source forms: the forms on `X_0` of level
`D.levelX 0` whose translates by `z_v ^ k`, `0 ≤ k < N - 1`, have sum `0` for each prime `v`
dividing `π`, where `z_v = D.scalingGenerator v` is the chosen scaling at `v` (integral, `1` off
`v` and `v̄`, of order `N - 1` modulo `v`). -/
theorem doubleLiftChain_eq_zero_of_ramified
    {τ : ∀ i : ℕ, (D.homX (2 * i)).finitePart ⊗[ℂ] (D.homX (2 * i + 1)).finitePart} {i p : ℕ}
    (hi : i < p)
    (h_fix : map LinearMap.id ((D.liftKernel ϑ (2 * i + 1)).ω
      (1, scalarFin (D.X (2 * i + 1 + 1)) (D.scalingGenerator w))) (τ i) = τ i)
    {φ : D.SourceForm} (hφ : φ ∈ D.RamifiedSourceForm) :
    doubleLiftChain (D.liftKernel ϑ) τ p φ.val = 0 := by
  -- Regroup the data into `2 * p` single factors; `ω(1, z_w)` on factor `2 * i + 1` fixes them.
  have h_regrouped : TensorChain.map (fun l : ℕ ↦ if l = 2 * i + 1 then
        (D.liftKernel ϑ l).ω (1, scalarFin (D.X (l + 1)) (D.scalingGenerator w)) else 1) (2 * p)
      (TensorChain.ofPairs τ p) = TensorChain.ofPairs τ p := by
    rw [TensorChain.map_ofPairs]
    congr! with l
    obtain rfl | h_ne := eq_or_ne l i
    · rw [ite_eq_right (by omega), ite_eq_left rfl]
      exact h_fix
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), TensorProduct.map_one,
        Module.End.one_apply]
  rw [doubleLiftChain, ← TensorChain.lift_ofPairs]
  exact D.tensorChainLift_eq_zero_of_ramified ϑ w (by omega) _ h_regrouped hφ

end Scalings

end New.Data
