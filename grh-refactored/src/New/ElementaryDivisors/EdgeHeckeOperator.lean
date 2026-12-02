module

public import New.ElementaryDivisors.EdgeCoordinates
public import New.ElementaryDivisors.Edges

/-!
# The Hecke operator on edge coordinates

The edge restriction and the pairing with dual coordinates give a matrix factorization.
-/

@[expose] public section

noncomputable section

namespace New

open Matrix IsLocalRing Function Module Finset Kronecker Pointwise Submodule

namespace FrobeniusCycle

open MvPolynomial Ideal

section ValuationRing

variable {N k n : ℕ} {W O : Type} [NeZero N] [CommRing W] [IsLocalRing W] [CommRing O]
  (T : FrobeniusCycle N W O) [IsDomain O] [ValuationRing O] [CharZero O]

/-! ### The operator and its factorization -/

section Operator

variable {r : ℕ} {X H I : Type*} [Fintype (ParahoricCosets W k r)] [Fintype H] [DecidableEq H]
  [Fintype I]

omit [IsDomain O] [ValuationRing O] [CharZero O]

/-- The diagonal matrix that multiplies the coefficient of a monomial by `p ^ depth`. -/
abbrev depthPower (k n r : ℕ) : Matrix (Exponents N k n) (Exponents N k n) O :=
  diagonal fun β : Exponents N k n ↦ (T.p : O) ^ T.depth k n r β

/-- The edge Hecke operator on functions `F : X → O ^ I`, in coordinates. Here `J` identifies `I`
with (exponents) × `H`, and the values of `F` are coefficients in the basis `(n! ^ N / β!) z ^ β`,
in which the substitution `h ↦ h ∘ g` has the matrix `ρ(g)ᵀ`, `ρ = T.letterRep n`. The value at `x`
is the sum over the edges `e = (x, b)` into `x` of the matrix `(ρ(originBasisChange e) p ^ depth
ρ(terminusBasisChange b))ᵀ ⊗ transition e` applied to `F (origin e)`. In terms of forms this is
`p ^ (N n / 2)` times the sum of the values at the origins of the edges, each carried to `x` by the
element `δ` of its edge. -/
def edgeHeckeOperator (n : ℕ) (J : I ≃ Exponents N k n × H) (𝓔 : EdgeCoordinates W O k r X H) :
    End O (X → I → O) :=
  LinearMap.pi fun x : X ↦ ∑ b : ParahoricCosets W k r,
    (((T.letterRep n (𝓔.originBasisChange (x, b)) * T.depthPower k n r *
        T.letterRep n (𝓔.terminusBasisChange b))ᵀ ⊗ₖ
      (𝓔.transition (x, b)).val).submatrix J J).mulVecLin ∘ₗ LinearMap.proj (𝓔.origin (x, b))

/-- The edge Hecke operator entry by entry: at `x`, `i` it is the sum over `b`, `j` of
`𝓔.transition (x, b)` at `(J i).2`, `(J j).2`, times the `((J j).1, (J i).1)` entry of the matrix
product, times `F (𝓔.origin (x, b)) j`. -/
lemma edgeHeckeOperator_apply (n : ℕ) (J : I ≃ Exponents N k n × H)
    (𝓔 : EdgeCoordinates W O k r X H) (F : X → I → O) :
    T.edgeHeckeOperator n J 𝓔 F = fun (x : X) (i : I) ↦ ∑ b : ParahoricCosets W k r, ∑ j : I,
      𝓔.transition (x, b) (J i).2 (J j).2 *
        (T.letterRep n (𝓔.originBasisChange (x, b)) * T.depthPower k n r *
          T.letterRep n (𝓔.terminusBasisChange b)) (J j).1 (J i).1 * F (𝓔.origin (x, b)) j := by
  ext x i
  -- `-transpose_mul` keeps the product of the three matrices under one transpose.
  simp [edgeHeckeOperator, mul_comm (𝓔.transition _ _ _), -transpose_mul, mulVec, dotProduct]

variable {T} in
omit [Fintype (ParahoricCosets W k r)] in
/-- Let `T` be a Frobenius cycle with `N` letters (ring maps `W → O`) and prime `p = w ^ 2`,
`w = T.sqrtPrime`. Let `ρ = T.letterRep n` be the representation of `GL_k(W)` on the forms with `k`
variables and degree `n` in each letter, and let `ρ(g)` and `ρ(gᵀ)` be adjoint for the pairing with
weights `b` (`hb`). Let `D = T.depthScaling k n r` be diagonal with entries `w ^ depth β`, where
`depth β` is the degree of the monomial `β` in the deep variables: those after the first `r` in an
even letter, and the first `r` in an odd letter. So `D ^ 2 = T.depthPower k n r` has entries
`p ^ depth β`. Then `(D ρ(γ))ᵀ diag(b) D ρ(gᵀ) = (ρ(g) D ^ 2 ρ(γ))ᵀ diag(b)`. -/
lemma IsEdgePairing.transpose_mul_diagonal_mul {b b' : Exponents N k n → O}
    (hb : T.IsEdgePairing b b') (g γ : GL (Fin k) W) :
    (T.depthScaling k n r * T.letterRep n γ)ᵀ * diagonal b *
        (T.depthScaling k n r * T.letterRep n (transposeGL g)) =
      (T.letterRep n g * T.depthPower k n r * T.letterRep n γ)ᵀ * diagonal b := by
  set D : Matrix (Exponents N k n) (Exponents N k n) O := T.depthScaling k n r
  have h_adjoint := hb.adjoint.diagonal_mul_letterRep_transpose g
  have h_square : D * diagonal b * D = T.depthPower k n r * diagonal b := by
    simp [D, depthScaling, ← T.sqrtPrime_sq, ← pow_mul, two_mul, pow_add, mul_right_comm]
  calc (D * T.letterRep n γ)ᵀ * diagonal b * (D * T.letterRep n (transposeGL g))
      = (T.letterRep n γ)ᵀ * (D * diagonal b * D) * T.letterRep n (transposeGL g) := by
        simp only [D, depthScaling, transpose_mul, diagonal_transpose, Matrix.mul_assoc]
    _ = (T.letterRep n g * T.depthPower k n r * T.letterRep n γ)ᵀ * diagonal b := by
        simp only [h_square, h_adjoint, transpose_mul, diagonal_transpose, Matrix.mul_assoc]

variable {T} in
/-- Let `T` be a Frobenius cycle with `N` letters, and let forms have `k` variables and degree `n`
in each letter. The points of `X` represent lattices of rank `k`, each with a free `O`-module with
basis indexed by `H`. An edge is a pair `e = (x, q)` of its terminus `x ∈ X` and a coset `q` of the
parahoric subgroup of `GL_k(W)` with blocks `r` and `k - r`. The coordinates `𝓔` give the origin of
`e`, bases adapted to `e` at both ends, and the matrix `𝓔.transition e` on `O ^ H`. The bijection
`J` splits the index set `I` into exponents and `H`, and `regroup J` reads a vector indexed by
`(H × X) × exponents` as a function `X → I → O`. The operator sums, over the edges into `x`, the
values at their origins carried to `x`. Let `b` be the weights of a pairing of forms for which `g`
and `gᵀ` act adjointly (`hb`). On vectors multiplied by `b` the operator is the restriction to
edges, which gives an edge the value at its origin in the adapted basis (`T.edgeRestriction`),
followed by the pairing with the functions restricted to the dual edges from their origins, which
are dual to the termini of the edges. -/
lemma IsEdgePairing.edgeHeckeOperator_regroup [Fintype X] [DecidableEq X]
    [DecidableEq (ParahoricCosets W k r)] {b b' : Exponents N k n → O} (hb : T.IsEdgePairing b b')
    (J : I ≃ Exponents N k n × H) (𝓔 : EdgeCoordinates W O k r X H)
    (F : (H × X) × Exponents N k n → O) :
    T.edgeHeckeOperator n J 𝓔 (regroup J fun y : (H × X) × Exponents N k n ↦ b y.2 * F y) =
      regroup J
        ((pairingMap 𝓔.transition b (T.edgeRestriction n r (Prod.map id Prod.fst)
            (𝓔.terminusBasisChange ∘ Prod.snd ∘ Prod.snd)) *
          T.edgeRestriction n r (Prod.map id 𝓔.origin)
            fun e : H × X × ParahoricCosets W k r ↦
              transposeGL (𝓔.originBasisChange e.2)) *ᵥ F) := by
  -- At `(x, i)` both sides are sums over the edges `(x, q)` into `x`, and they agree term by term
  -- because `ρ(g)` and `ρ(gᵀ)` are adjoint for the pairing.
  ext x i
  let ψ : (H × X × ParahoricCosets W k r) × Exponents N k n → O :=
    T.edgeRestriction n r (Prod.map id 𝓔.origin)
      (fun e : H × X × ParahoricCosets W k r ↦ transposeGL (𝓔.originBasisChange e.2)) *ᵥ F
  let φ : (H × X × ParahoricCosets W k r) × Exponents N k n → O :=
    edgewise (fun e : X × ParahoricCosets W k r ↦ (𝓔.transition e).val) (diagonal b) *ᵥ ψ
  let A (q : ParahoricCosets W k r) : Matrix (Exponents N k n) (Exponents N k n) O :=
    T.letterRep n (𝓔.originBasisChange (x, q)) * T.depthPower k n r *
      T.letterRep n (𝓔.terminusBasisChange q)
  have hψ_value (h : H) (q : ParahoricCosets W k r) :
      (fun β : Exponents N k n ↦ ψ ((h, x, q), β)) =
        (T.depthScaling k n r * T.letterRep n (transposeGL (𝓔.originBasisChange (x, q)))) *ᵥ
          fun α : Exponents N k n ↦ F ((h, 𝓔.origin (x, q)), α) := by
    simp only [ψ, edgeRestriction_mulVec_apply, mulVec_mulVec, Prod.map_apply, id_eq]
  have h_term (h : H) (q : ParahoricCosets W k r) :
      (T.depthScaling k n r * T.letterRep n (𝓔.terminusBasisChange q))ᵀ *ᵥ
          (fun β : Exponents N k n ↦ φ ((h, x, q), β)) =
        ∑ h' : H, 𝓔.transition (x, q) h h' • ((A q)ᵀ * diagonal b) *ᵥ
          fun α : Exponents N k n ↦ F ((h', 𝓔.origin (x, q)), α) := by
    simp only [φ, A, edgewise_mulVec, hψ_value, mulVec_sum, mulVec_smul, mulVec_mulVec,
      ← Matrix.mul_assoc _ (diagonal b), hb.transpose_mul_diagonal_mul]
  -- The edges whose dual has the origin `(h, x)` are the `(h, x, q)`.
  have h_edges (h : H) (f : H × X × ParahoricCosets W k r → O) :
      ∑ e : H × X × ParahoricCosets W k r with Prod.map id Prod.fst e = (h, x), f e =
        ∑ q : ParahoricCosets W k r, f (h, x, q) := by
    simp [sum_filter, Fintype.sum_prod_type, ite_and, sum_comm (γ := X)]
  calc T.edgeHeckeOperator n J 𝓔 (regroup J fun y ↦ b y.2 * F y) x i
      = ∑ q : ParahoricCosets W k r, ∑ h' : H, ∑ α : Exponents N k n,
          𝓔.transition (x, q) (J i).2 h' * A q α (J i).1 *
            (b α * F ((h', 𝓔.origin (x, q)), α)) := by
        rw [edgeHeckeOperator_apply]
        refine sum_congr rfl fun q _ ↦ ?_
        rw [← J.symm.sum_comp, Fintype.sum_prod_type_right]
        simp only [A, regroup_apply, Equiv.apply_symm_apply]
    _ = ∑ q : ParahoricCosets W k r,
          ((T.depthScaling k n r * T.letterRep n (𝓔.terminusBasisChange q))ᵀ *ᵥ
            fun β : Exponents N k n ↦ φ (((J i).2, x, q), β)) (J i).1 := by
        refine sum_congr rfl fun q _ ↦ ?_
        rw [h_term]
        simp [mulVec, dotProduct, mul_sum, mul_assoc]
    _ = ((T.edgeRestriction n r (Prod.map id Prod.fst)
          (𝓔.terminusBasisChange ∘ Prod.snd ∘ Prod.snd))ᵀ *ᵥ φ) (((J i).2, x), (J i).1) := by
        simp only [transpose_edgeRestriction_mulVec, h_edges, Function.comp_apply]
    _ = _ := by simp only [regroup_apply, pairingMap, ← mulVec_mulVec, φ, ψ]

end Operator

end ValuationRing

end FrobeniusCycle

end New

end
