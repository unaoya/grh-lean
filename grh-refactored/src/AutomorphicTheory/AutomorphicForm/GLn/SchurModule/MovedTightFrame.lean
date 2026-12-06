module

public import AutomorphicTheory.AutomorphicForm.GLn.SchurModule.SchurNorm
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.WeylValueSpace

/-!
# Transport of the integral Weyl frame by a rational unitary matrix

## Relation to the literature

Source: undetermined.
-/

open ComplexConjugate DiscreteSeries FormalSeries MatrixAlgebra NumberFields SchurModule UnitaryGroups

@[expose] public section


namespace AutomorphicForm

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]

open scoped Classical in
/-- Move the integral Weyl frame by the conjugate of the action of `γ⁻¹` at weight `(κ, e)`. -/
noncomputable def movedTightFrameVector (κ : NumberField.InfinitePlace E → ℕ → ℕ)
    (e : NumberField.InfinitePlace E → ℤ) (γ : U (stdSpace E n).J)
    (T : ColumnFilling (fun _ ↦ n) κ) : WeylIndex n κ → ℂ :=
  star ((stdSpace E n).weightRep κ e γ⁻¹ (star (Int.cast ∘ GL.tightFrameVector T)))

/-- The transported frame reconstructs Weyl coordinates up to the squared hook number.
Acting by `γ` on the conjugate of a frame vector recovers its integral coordinates.
The squared norm after any automorphism of `ℂ` is bounded by the squared hook number. -/
lemma movedTightFrameVector_spec (κ : NumberField.InfinitePlace E → ℕ → ℕ)
    (e : NumberField.InfinitePlace E → ℤ)
    (γ : U (stdSpace E n).J) :
    let η := movedTightFrameVector κ e γ;
      (∀ ξ : WeylIndex n κ → ℂ,
        ∑ T : ColumnFilling (fun _ ↦ n) κ,
          gramForm (η T) ξ • η T = (hookNumber κ (rankAt fun _ ↦ n) : ℂ) ^ 2 • ξ) ∧
      (∀ T : ColumnFilling (fun _ ↦ n) κ,
        (stdSpace E n).weightRep κ e γ
          (star (η T)) = Int.cast ∘ GL.tightFrameVector T) ∧
      ∀ (T : ColumnFilling (fun _ ↦ n) κ)
        (σ : ℂ ≃+* ℂ),
        weylNormSq (σ ∘ η T) ≤ (hookNumber κ (rankAt fun _ ↦ n) : ℝ) ^ 2 := by
  -- Move the integral frame of `GL.tightFrameVector` by the unitary map `ξ ↦ star (γ⁻¹ (star ξ))`.
  classical
  let W : Type := WeylIndex n κ → ℂ
  let η := GL.tightFrameVector (n := fun _ ↦ n)
    (κ := κ)
  obtain ⟨h_sum, h_norm⟩ := GL.tightFrameVector_spec (n := fun _ ↦ n)
    (κ := κ)
  have h_frame (ξ : W) :
      ∑ T, gramForm (Int.cast ∘ η T) ξ • (Int.cast ∘ η T : W) =
        (hookNumber κ (rankAt fun _ ↦ n) : ℂ) ^ 2 • ξ := h_sum ξ
  let ρ : Representation ℂ (U (stdSpace E n).J) W :=
    (stdSpace E n).weightRep κ e
  let u (δ : U (stdSpace E n).J) : W →ₗ[ℂ] W :=
    { toFun := fun ξ ↦ star (ρ δ (star ξ))
      map_add' ξ ξ' := by rw [star_add, map_add, star_add]
      map_smul' := by simp }
  have h_inv (δ : U (stdSpace E n).J) (ξ : W) : u δ⁻¹ (u δ ξ) = ξ := by simp [u]
  have h_move (T : ColumnFilling (fun _ ↦ n) κ) :
      movedTightFrameVector κ e γ T = u γ⁻¹ (Int.cast ∘ η T) := rfl
  dsimp only
  simp only [h_move]
  refine ⟨fun ξ ↦ ?_, fun T ↦ ?_, fun T σ ↦ ?_⟩
  · have h_unitary (ξ' : W) : gramForm (u γ⁻¹ ξ') ξ = gramForm ξ' (u γ ξ) := by
      have h_conj : gramForm (u γ⁻¹ ξ') (u γ⁻¹ (u γ ξ)) =
          gramForm (star (star ξ')) (star (star (u γ ξ))) :=
        gramForm_map_weightRep (e := e) conj γ⁻¹ (star ξ') (star (u γ ξ))
      rwa [h_inv, star_star, star_star] at h_conj
    calc ∑ T, gramForm (u γ⁻¹ (Int.cast ∘ η T)) ξ • u γ⁻¹ (Int.cast ∘ η T)
      _ = u γ⁻¹ (∑ T, gramForm (Int.cast ∘ η T) (u γ ξ) • Int.cast ∘ η T) := by simp [h_unitary]
      _ = (hookNumber κ (rankAt fun _ ↦ n) : ℂ) ^ 2 • ξ := by rw [h_frame, map_smul, h_inv]
  · have h_real : star (Int.cast ∘ η T : W) = Int.cast ∘ η T := funext fun _ ↦ by simp
    simp [u, ρ, h_real]
    rfl
  · -- After `σ` the map `u` is still unitary, and `σ` fixes the integer vector `ξ`.
    let ξ : W := Int.cast ∘ η T
    have h_fix : σ ∘ ξ = ξ := funext fun i ↦ map_intCast σ (η T i)
    have h_value : (weylNormSq (σ ∘ u γ⁻¹ ξ) : ℂ) = weylNormSq (σ ∘ star (star ξ)) := by
      rw [SchurModule.GL.coe_weylNormSq, SchurModule.GL.coe_weylNormSq]
      exact gramForm_map_weightRep (e := e) (σ.toRingHom.comp conj) γ⁻¹ (star ξ) (star ξ)
    rw [star_star, h_fix] at h_value
    exact (Complex.ofReal_injective h_value).le.trans (h_norm T)

section Tuple

variable {I : Type} {κ : NumberField.InfinitePlace E → ℕ → ℕ}
  {e : NumberField.InfinitePlace E → ℤ}

open scoped Classical in
/-- Place a transported frame vector at the indicated component of a tuple of Weyl values. -/
noncomputable def tightFrameFormTuple (κ : NumberField.InfinitePlace E → ℕ → ℕ)
    (e : NumberField.InfinitePlace E → ℤ) (δ : I → U (stdSpace E n).J)
    (a : I × ColumnFilling (fun _ ↦ n) κ) : PiLp 2 fun _ : I ↦ WeylValueSpace n κ :=
  .toLp 2 (Pi.single a.1 (movedTightFrameVector κ e (δ a.1) a.2))

open scoped Classical in
/-- The original integral frame coordinates at the indicated component, zero at all others. -/
noncomputable def tightFrameIntegralCoords {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {κ : Φ → ℕ → ℕ} (a : I × ColumnFilling (fun _ ↦ n) κ) (b : I) : WeylIndex n κ → ℤ :=
  if b = a.1 then GL.tightFrameVector a.2 else 0

/-- Placing a transported frame at every component yields a tight frame of tuples.
The original coordinates are recovered componentwise, and the sum of the squared norms after
any automorphism of `ℂ` is bounded by the squared hook number. -/
lemma tightFrameFormTuple_spec [Fintype I] (δ : I → U (stdSpace E n).J) :
    let f := tightFrameFormTuple κ e δ
    (∀ ζ : PiLp 2 fun _ : I ↦ WeylValueSpace n κ,
      ∑ a : I × ColumnFilling (fun _ ↦ n) κ,
        inner ℂ (f a) ζ • f a = (hookNumber κ (rankAt fun _ ↦ n) : ℂ) ^ 2 • ζ) ∧
    (∀ (a : I × ColumnFilling (fun _ ↦ n) κ) (b : I),
      (stdSpace E n).weightRep κ e (δ b) (star (f a b)) = Int.cast ∘ tightFrameIntegralCoords a b) ∧
    ∀ (a : I × ColumnFilling (fun _ ↦ n) κ) (σ : ℂ ≃+* ℂ),
      WeylValueSpace.mappedNormSqSum σ (f a) ≤ (hookNumber κ (rankAt fun _ ↦ n) : ℝ) ^ 2 := by
  -- The tuple `f (b, T)` is the vector `η b T` of the moved frame at `b`, and `0` elsewhere.
  classical
  intro f
  let η (b : I) := movedTightFrameVector κ e (δ b)
  have h_frame (b : I) := (movedTightFrameVector_spec κ e (δ b)).1
  have h_coord (b : I) :=
    (movedTightFrameVector_spec κ e (δ b)).2.1
  have h_norm (b : I) := (movedTightFrameVector_spec κ e (δ b)).2.2
  -- The metric of `WeylValueSpace` is the form of the Gram matrix.
  have h_inner (ξ ξ' : WeylValueSpace n κ) : inner ℂ ξ ξ' = gramForm ξ ξ' :=
    dotProduct_comm ..
  refine ⟨fun ζ ↦ ?_, fun a b ↦ ?_, fun a σ ↦ ?_⟩
  · have h_coeff (a : I × ColumnFilling (fun _ ↦ n) κ) : inner ℂ (f a) ζ = gramForm (η a.1 a.2) (ζ a.1) := by
      rw [← h_inner, PiLp.inner_apply, Fintype.sum_eq_single a.1 fun b hb ↦ by simp [f, tightFrameFormTuple, hb]]
      simp [f, tightFrameFormTuple, η]
    ext1 b
    calc (∑ a : I × ColumnFilling (fun _ ↦ n) κ, inner ℂ (f a) ζ • f a) b
      _ = ∑ T, gramForm (η b T) (ζ b) • η b T := by
        simp only [h_coeff]
        simp [Fintype.sum_prod_type (α₁ := I), f,
          tightFrameFormTuple, η, Pi.single_apply]
      _ = ((hookNumber κ (rankAt fun _ ↦ n) : ℂ) ^ 2 • ζ) b := h_frame b (ζ b)
  · rcases eq_or_ne b a.1 with hb | hb
    · simpa [f, tightFrameFormTuple, tightFrameIntegralCoords, ← hb] using h_coord b a.2
    · simp [f, tightFrameFormTuple, tightFrameIntegralCoords, hb]
  · rw [WeylValueSpace.mappedNormSqSum, Fintype.sum_eq_single a.1 fun b hb ↦ by simp [f, tightFrameFormTuple, hb, weylNormSq]]
    simpa [f, tightFrameFormTuple, η] using h_norm a.1 a.2 σ

end Tuple

end AutomorphicForm
