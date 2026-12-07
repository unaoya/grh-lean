module

public import GaloisRepresentations.PadicHodge.PeriodRings.AinfThetaKernel
public import GaloisRepresentations.PadicHodge.PeriodRings.AinfAdicCompleteness
public import GaloisRepresentations.PadicHodge.PeriodRings.Ainf
public import GaloisRepresentations.PadicHodge.PeriodRings.CrystallineRings
public import GaloisRepresentations.PadicHodge.PeriodRings.CrystallineDivisibility
public import GaloisRepresentations.PadicHodge.PeriodRings.PeriodRingDomains

open ClassField Existence FormalSeries MatrixAlgebra NumberFields PadicHodge

namespace PadicHodge.Period.Amax
end PadicHodge.Period.Amax
namespace PadicHodge.Period.BPlus
end PadicHodge.Period.BPlus
namespace PadicHodge.Period.BdRPlus
end PadicHodge.Period.BdRPlus

@[expose] public section

noncomputable section

/-! ## The contraction lemma -/

section Contraction

open algebraMap Ideal PadicHodge.Period.Amax IsScalarTower Algebra

open NumberFields.Period in
/-- Divisibility by `ξ ^ n` in `B⁺` of an element `a` of `A_inf` descends to `A_inf`, since in both
rings the multiples of `ξ` are the kernel of `θ`. -/
lemma PadicHodge.Period.xi_pow_dvd_of_algebraMap_BPlus_dvd {p : ℕ} [ThePrime p] {a : Ainf} {n : ℕ}
    (h_dvd : (xi : BPlus) ^ n ∣ a) : xi ^ n ∣ a := by
  have hξ_reg : (xi : BPlus) ∈ nonZeroDivisors BPlus := by simpa using Ainf.prime_xi.ne_zero
  have h_one (b : Ainf) (hb : (xi : BPlus) ∣ b) : xi ∣ b := by
    rw [← thetaBPlus_eq_zero_iff, thetaBPlus_ainf] at hb
    exact theta_eq_zero_iff_xi_dvd.mp (by simpa using hb)
  exact pow_dvd_of_map (map_mul (algebraMap Ainf BPlus) xi) hξ_reg h_one h_dvd

open NumberFields.Period in
/-- Contraction: let `B⁺ = A[1/p]`, where `A` is the period ring `Amax`, and let `V ⊆ B⁺` lie in
`amaxImage`, the image of `A` in `B⁺`. Let `u` be in `A_inf`, and suppose every `v` in `V` satisfies
`ξ ^ n • v = u • φ w` for some `w` in `V`. Here `ξ = ∑_{i<p} [ε^{1/p}]^i ∈ A_inf`, and `φ`
(`frobEnd`) is the Frobenius of `B⁺` given by the generator of `ℕ` in its `ℕ × G_p` action. Then for
every `v` in `V`, `p ^ (n + 1) * v` is the image in `B⁺` of an element of `A_inf`. -/
lemma PadicHodge.Period.exists_Ainf_eq_of_contraction {p : ℕ} [ThePrime p] (V : Set BPlus) (n : ℕ)
    (u : Ainf) (hV : ∀ v ∈ V, v ∈ amaxImage)
    (h_phi : ∀ v ∈ V, ∃ w ∈ V, xi ^ n • v = u • frobEnd w) (v : BPlus) (hv : v ∈ V) :
    ∃ a : Ainf, ↑a = p ^ n.succ * v := by
  -- By induction on `k`, `p ^ (n + 1) * v` is congruent modulo `τ ^ (n + 1) * p ^ k * Amax` to some
  -- `a k ∈ A_inf`. The `a k` converge `(p, ξ)`-adically, and the limit is `p ^ (n + 1) * v`.
  -- Here `y v ∈ Amax` is a preimage of `v ∈ V`.
  have h_preimage : ∀ v ∈ V, ∃ y : Amax, (y : BPlus) = v := hV
  choose! y hy using h_preimage
  have h_approx (k : ℕ) :
      ∃ (a : Ainf) (z : Amax), a = p ^ n.succ * y v - tau ^ n.succ * z * p ^ k := by
    induction k generalizing v with
    | zero =>
      simpa [eq_sub_iff_add_eq, eq_comm] using
        (y v).exists_p_pow_mul_eq_add exists_tau_dvd_xi_sub_p_mul n.succ
    | succ k ih =>
      obtain ⟨w, hw, hvw⟩ : ∃ w ∈ V, xi ^ n • v = u • frobEnd w := h_phi v hv
      obtain ⟨c, z, hc⟩ := ih w hw
      -- Apply `φ` to `hc` and map to `B⁺`; here `φ τ = μ = ξ τ`.
      have h_frob : ((frobEnd c : Ainf) : BPlus) =
          p ^ n.succ * frobEnd w - (xi * tau) ^ n.succ * (frobEnd z : Amax) * p ^ k := by
        have h_w : algebraMap Amax BPlus (frobEnd (y w)) = frobEnd w :=
          (frobEnd_algebraMap (y w)).symm.trans (congrArg frobEnd (hy w hw))
        simpa [h_w, ← xi_mul_tau, ← IsScalarTower.algebraMap_apply, -p_mul_X] using
          congrArg (fun x : Amax ↦ algebraMap Amax BPlus (frobEnd x)) hc
      -- Multiply by `u`. On the first term `u φ w = ξ ^ n v`. On the second, one of the `n + 1`
      -- factors `ξ = p X` gains a power of `p`.
      have h_uw : (u : BPlus) * frobEnd w = xi ^ n * v := by simpa [smul_def] using hvw.symm
      have h_pX : (xi : BPlus) = p * (xiDivP : Amax) := by
        simp [IsScalarTower.algebraMap_apply Ainf Amax BPlus]
      let z' : Amax := u * xiDivP * frobEnd z
      have h_mul : ((u * frobEnd c : Ainf) : BPlus) =
          xi ^ n * (p ^ n.succ * y v - tau ^ n.succ * z' * p ^ (k + 1) : Amax) :=
        calc ((u * frobEnd c : Ainf) : BPlus)
            = p ^ n.succ * (u * frobEnd w) -
                xi ^ n * xi * tau ^ n.succ * u * (frobEnd z : Amax) * p ^ k := by
              rw [algebraMap.coe_mul, h_frob, mul_pow, pow_succ (xi : BPlus)]
              ring
          _ = xi ^ n * (p ^ n.succ * v -
                tau ^ n.succ * (u * (xiDivP : Amax) * (frobEnd z : Amax)) * p ^ (k + 1)) := by
              rw [h_uw, h_pX]
              ring
          _ = _ := by simp [z', hy v hv, ← IsScalarTower.algebraMap_apply]
      -- So `u φ c = ξ ^ n d` with `d` in `A_inf`; cancel `ξ ^ n`.
      obtain ⟨d, hd⟩ : xi ^ n ∣ u * frobEnd c := xi_pow_dvd_of_algebraMap_BPlus_dvd ⟨_, h_mul⟩
      have hξ_ne : (xi : BPlus) ^ n ≠ 0 := pow_ne_zero n (by simpa using Ainf.prime_xi.ne_zero)
      rw [hd, algebraMap.coe_mul, algebraMap.coe_pow, mul_right_inj' hξ_ne] at h_mul
      exact ⟨d, z', injective_Amax_BPlus h_mul⟩
  choose a z ha using h_approx
  -- For `k ≤ l`, `p ^ k` divides `a k - a l` in `Amax`, which puts it in `(p, ξ) ^ k`.
  have h_cauchy {k l : ℕ} (hk : k ≤ l) : a k - a l ∈ span {↑p, xi} ^ k := by
    have h_dvd : (p : Amax) ^ k ∣ ((a k - a l : Ainf) : Amax) := by
      simp [ha, dvd_sub, (pow_dvd_pow _ hk).trans]
    exact mem_span_pow_of_p_pow_dvd h_dvd
  -- `A_inf` is `(p, ξ)`-adically complete, so the sequence `a` has a limit `b`.
  have h_smod {k l : ℕ} (hk : k ≤ l) :
      a k ≡ a l [SMOD (span {↑p, xi} ^ k • ⊤ : Submodule Ainf Ainf)] :=
    SModEq.sub_mem.mpr ((mul_top _).ge (h_cauchy hk))
  obtain ⟨b, hb⟩ : ∃ b : Ainf, ∀ k : ℕ, a k - b ∈ span {↑p, xi} ^ k := by
    simpa [SModEq.sub_mem] using IsPrecomplete.prec' a h_smod
  -- `Amax` is `p`-adically separated, and `(p, ξ) ^ k` maps into `p ^ k * Amax`.
  have h_lim : p ^ n.succ * y v = b := by
    refine eq_of_forall_pow_dvd_sub (p : Amax) fun k ↦ ?_
    have h_dvd : (p : Amax) ^ k ∣ ((a k - b : Ainf) : Amax) := p_pow_dvd_of_mem_pow (hb k)
    simpa [ha, sub_right_comm, dvd_sub_left] using h_dvd
  refine ⟨b, ?_⟩
  simpa [hy v hv, ← IsScalarTower.algebraMap_apply] using
    congrArg (algebraMap Amax BPlus) h_lim.symm

end Contraction

end
