module

public import GaloisRepresentations.PadicHodge.GaloisRep.Main.LocalConditions

/-!
# Good reduction and inertia for p-adic representations

A representation is good at a place precisely when it is of finite type there and
the polynomial `X - 1` kills every element of inertia.
-/

open Analysis AutomorphicForm ClassField Existence FormalSeries MatrixAlgebra NumberFields PadicHodge ThetaFunction UnitaryGroups

@[expose] public section

namespace PadicHodge.GaloisRep
open ClassField.GaloisRep Existence.GaloisRep NumberFields.GaloisRep

open Polynomial Period IsCrystalline PadicPlaceEmbedding

variable {ℓ : ℕ} {E m : Type} {A : ClosurePlace} [ThePrime ℓ] [Field E] [EmbeddedNumberField E]
  [Fintype m] [DecidableEq m] {r : GalRep ℓ E m}

/-- At a place `A`, `r` is good (unramified away from `ℓ`, crystalline above `ℓ`) exactly when it is
of finite type (trivial on inertia near `1` away from `ℓ`, potentially crystalline above `ℓ`) and
`X - 1` kills every element of inertia.

A case of the Weil–Deligne criterion for unramified, resp. crystalline, representations (Fontaine;
Brinon–Conrad). Here finite type replaces vanishing monodromy, and `X - 1` killing each inertial
element replaces trivial inertia action. -/
lemma isGoodAt_iff : IsGoodAt r A ↔
    IsFiniteTypeAt r A ∧ ∀ s ∈ inertiaGroup Gal(Ω/E) A, PolyKillsAt r A s (X - 1) := by
  refine ⟨fun ⟨h_unr, h_crys⟩ ↦ ?_, fun ⟨h_fin, h_kill⟩ ↦ ?_⟩
  · refine ⟨⟨fun hℓ ↦ .of_forall (h_unr hℓ), h_crys.isPotentiallyCrystalline⟩, fun s hs ↦ ?_⟩
    refine ⟨fun hℓ ↦ by simp [h_unr hℓ s hs], fun {L} hsD k hk ↦
      ⟨h_crys.isPotentiallyCrystalline, ?_⟩⟩
    -- An element of inertia has degree `0`, where `linearFrob` is the identity on a crystalline
    -- `r`.
    have h_pow : ℓ ^ 0 = ℓ ^ k := hk.eq_pow_of_isFrob (isWeilPair_zero_iff.2 hs)
    obtain rfl : 0 = k := (ℓ.pow_right_inj Fact.out).1 h_pow
    have h_frob : linearFrob (decompRep r A) ⟨s, hsD⟩ 0 = 1 := h_crys.linearFrob_eq_one hk
    simp [h_frob]
  · refine ⟨fun hℓ s hs ↦ ?_, h_fin.2.isCrystalline_of_inertia_fixes fun s hs ↦ ?_⟩
    · have h_eval : aeval (r s).val (X - 1 : (PadicAlgCl ℓ)[X]) = 0 := (h_kill s hs).1 hℓ
      exact Units.ext (by simpa [sub_eq_zero] using h_eval)
    · -- Descent: a potentially crystalline `r` with `linearFrob = 1` on inertia is crystalline.
      obtain ⟨-, h_eval⟩ : IsKilledBy (decompRep r A) s 0 (X - 1) :=
        (h_kill _ (isWeilPair_zero_iff.1 hs)).2 hs
      simpa [sub_eq_zero] using h_eval

end PadicHodge.GaloisRep
