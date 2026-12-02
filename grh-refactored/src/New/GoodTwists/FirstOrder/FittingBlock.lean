module

public import New.GoodTwists.FirstOrder.TriangleFitting

/-!
# Trace ideals and coefficient matrices in Ribet's method

`New.Selmer.IsTraceIdeal` specifies the trace relations, and
`New.Selmer.IsCommonRibetElement` specifies a polynomial multiplier that works for the
whole family. Evaluating the relation matrices at the characters gives their block
determinants.
-/

@[expose] public section

section RibetFirstOrder

namespace New.Selmer

open IsDiscreteValuationRing Matrix Module Submodule Polynomial MonoidAlgebra Finset Sum
  CompleteLattice
open Finsupp (linearCombination)
open MvPolynomial hiding X C aeval eval funext comap ext

section Definitions

variable {O L Y G J σ W : Type} [CommRing O] [CommRing L] [Algebra O L] [Fintype σ] [DecidableEq σ]
  {S : Subalgebra O (Y → MvPolynomial J L)}

/-- Elements of `S` and `𝒥` are families, indexed by `x : Y`, of polynomials over `L` in the
variables `X j`. The algebra `S` contains the variables and the coefficients of the characteristic
polynomials of `u`. The `S`-module `𝒥` contains `p` times the traces of the `u x g` and, for each
relation that ties `τ i` to `φ i`, the traces of its products with the `u x g` on the right. -/
structure IsTraceIdeal (𝒥 : Submodule S (Y → MvPolynomial J L)) {A : Type*} {K : Sort*}
    [CommRing A] [Algebra O A] [Algebra A L] (u : Y → G → Matrix σ σ A) (p : O) (τ φ : K → G)
    (k : K → J) (ε : J → O[X]) : Prop where
  /-- The algebra `S` contains the constant families `X j`. -/
  X_mem (j : J) : (fun _ : Y ↦ MvPolynomial.X j) ∈ S
  /-- The algebra `S` contains the coefficients of the characteristic polynomials of the `u x g`,
  as families of constants. -/
  charpoly_coeff_mem (g : G) (n : ℕ) :
    (fun x : Y ↦ MvPolynomial.C (algebraMap A L ((u x g).charpoly.coeff n))) ∈ S
  /-- The `S`-module `𝒥` contains `p` times the trace of `u x g`. -/
  smul_trace_mem (g : G) :
    (fun x : Y ↦ MvPolynomial.C (algebraMap A L (p • (u x g).trace))) ∈ 𝒥
  /-- The `S`-module `𝒥` contains the trace of
  `(τ i - 1 - X (k i) * (φ i - 1) * ε (k i) (φ i)) * g` under `u x`. -/
  trace_relation_mem (g : G) (i : K) :
    (fun x : Y ↦
      MvPolynomial.C (algebraMap A L ((u x (τ i) - 1) * u x g).trace) -
        MvPolynomial.X (k i) *
          MvPolynomial.C
            (algebraMap A L (((X - 1) * ε (k i)).aeval (u x (φ i)) * u x g).trace)) ∈ 𝒥

variable [Group G] (u : Y → G →* Matrix σ σ O) (𝒥 : Submodule S (Y → MvPolynomial J L))

/-- The cocycles `c : G → B ^ r` for `ρ` that obey the linear relations among the families
`(u x g - 1)_x` (`ribetCocyclesIn u ρ B`) and vanish on the set `T` and at `γ`. -/
noncomputable def ribetCocyclesVanishingOn {r : Type} [Fintype r] [DecidableEq r]
    (ρ : G →* Matrix r r O) (B : Type) [AddCommGroup B] [Module O B] (T : Set G) (γ : G) :
    Submodule O (G → r → B) :=
  ribetCocyclesIn u ρ B ⊓ Submodule.pi T ⊥ ⊓ (LinearMap.proj γ).ker

/-- Membership in `ribetCocyclesVanishingOn`, clause by clause: `c` lies in
`ribetCocyclesVanishingOn u ρ B T γ` iff `c` lies in `ribetCocyclesIn u ρ B`, `c g = 0` for all
`g ∈ T`, and `c γ = 0`. -/
lemma mem_ribetCocyclesVanishingOn {r : Type} [Fintype r] [DecidableEq r] {ρ : G →* Matrix r r O}
    {B : Type} [AddCommGroup B] [Module O B] {T : Set G} {γ : G} {c : G → r → B} :
    c ∈ ribetCocyclesVanishingOn u ρ B T γ ↔
      c ∈ ribetCocyclesIn u ρ B ∧ (∀ g ∈ T, c g = 0) ∧ c γ = 0 :=
  by simp only [ribetCocyclesVanishingOn, Submodule.mem_inf, Submodule.mem_pi, Pi.bot_apply,
    Submodule.mem_bot, LinearMap.mem_ker, LinearMap.proj_apply, and_assoc]

/-- A character `χ` as a representation by `1 × 1` matrices. -/
noncomputable abbrev rankOneRep (χ : G →* O) : G →* Matrix Unit Unit O :=
  (scalar Unit).toMonoidHom.comp χ

/-- The function `c : G → O / p` is a cocycle for the character `χ` that obeys the linear relations
among the families `(u x g - 1)_x` and vanishes at the `δ v`; if `c γ = 0`, then every `χ g - 1`
kills `c a`. -/
def IsCharacterCocycle (χ : G →* O) (δ : W → G) (γ a : G) {p : O} (c : G → Unit → QuotSpan p) :
    Prop :=
  -- (a) a cocycle for `χ` that obeys the relations
  c ∈ ribetCocycles u (rankOneRep χ) p ∧
  -- (b) zero at the `δ v`
  (∀ v : W, c (δ v) = 0) ∧
  -- (c) if `c γ = 0`, every `χ g - 1` kills `c a`
  (c γ = 0 → ∀ g : G, (χ g - 1) • c a = 0)

/-- The finite set `s` detects the module `Z` of functions: an element of `Z` that vanishes on `s`
is zero. -/
def IsDetectedBy {B : Type*} [AddCommGroup B] [Module O B] (Z : Submodule O (G → B))
    (s : Finset G) : Prop :=
  ∀ c ∈ Z, (∀ g ∈ s, c g = 0) → c = 0

/-- One Ribet element for a family `β` of functions `β i : Y → L`. Here `S` is an algebra of
families, indexed by `x : Y`, of polynomials over `L` in the variables `X j`, and `𝒥` is an
`S`-module of such families. Every family of constant polynomials `x ↦ C (β i x)` lies in `S` and
vanishes on `𝓧`. One `f : S` multiplies all of them into `𝒥`; for `x ∈ 𝓧`, `f x` has no monomial
properly dividing `∏ X j`; and the coefficient of `∏ X j` in `f π` is `c`. -/
def IsCommonRibetElement [Fintype J] {I : Type*} (β : I → Y → L) {𝓧 : Set Y} (π : 𝓧) (c : L) :
    Prop :=
  (∀ i : I, (fun x : Y ↦ MvPolynomial.C (β i x)) ∈ S) ∧
  (∀ (i : I) (x : 𝓧), β i x = 0) ∧
  ∃ f : S,
    -- (a) `f` multiplies every `β i` into `𝒥`
    (∀ i : I, f.1 * (fun x : Y ↦ MvPolynomial.C (β i x)) ∈ 𝒥) ∧
    -- (b) on `𝓧`, `f` has no term below `∏ X j`
    (∀ x : 𝓧, ∀ d < ∑ j : J, Finsupp.single j 1, (f.1 x).coeff d = 0) ∧
    -- (c) the coefficient of `∏ X j` at `π`
    (f.1 π).coeff (∑ j : J, Finsupp.single j 1) = c

end Definitions

-- The coefficientwise map makes `MvPolynomial J L` an algebra over `MvPolynomial J O`.
attribute [local instance] algebraMvPolynomial

section SmallLemmas

variable {O L Y G J σ W : Type} [CommRing O] [CommRing L] [Algebra O L] [Fintype σ] [DecidableEq σ]
  [Group G] (u : Y → G →* Matrix σ σ O) {S : Subalgebra O (Y → MvPolynomial J L)}
  (𝒥 : Submodule S (Y → MvPolynomial J L))

/-- Correct the row one character at a time using the supplied order and unit rows. -/
def commonUnitRow {A E ι κ : Type} [Ring A] [Fintype κ] [DecidableEq κ]
    (c : κ → ι) (l : List E) (m : E → κ → ι → A) (i : κ) : ι → A :=
  l.foldr (fun e w ↦ w + ∑ j : κ, ((if j = i then 1 else 0) - w (c j)) • m e j) 0

/-- The corrections preserve module membership and give the unit row for each listed character. -/
lemma commonUnitRow_spec {Λ A E ι κ : Type} [CommRing Λ] [Ring A] [Algebra Λ A]
    [Fintype κ] [DecidableEq κ] (η : E → A →ₐ[Λ] Λ) (N : Submodule A (ι → A)) (c : κ → ι)
    (l : List E) (m : E → κ → ι → A) (hm : ∀ e j, m e j ∈ N)
    (hm_eq : ∀ e i j, η e (m e i (c j)) = if j = i then 1 else 0) (i : κ) :
    commonUnitRow c l m i ∈ N ∧
      ∀ e ∈ l, ∀ j : κ, η e (commonUnitRow c l m i (c j)) = if j = i then 1 else 0 := by
  induction l with
  | nil => simp [commonUnitRow]
  | cons e l ih =>
    obtain ⟨hw, hw_eq⟩ := ih
    let w := commonUnitRow c l m i
    let w' : ι → A := w + ∑ j : κ, ((if j = i then 1 else 0) - w (c j)) • m e j
    change w' ∈ N ∧ ∀ e' ∈ e :: l, ∀ j : κ, η e' (w' (c j)) = if j = i then 1 else 0
    refine ⟨add_mem hw (sum_mem fun j _ ↦ N.smul_mem _ (hm e j)), ?_⟩
    intro e' he' j
    rcases List.mem_cons.mp he' with rfl | he'
    · simp [w', hm_eq]
    · simp [w', w, hw_eq e' he']

/-- Let `N` be a module of vectors over `A`, let `η e` be finitely many characters of `A`, and let
`c j` be finitely many coordinates. If for each `e` and each `i` some `w ∈ N` has coordinates
`w (c j)` that `η e` sends to the unit vector `i`, then for each `i` one `w ∈ N` does so for all `e`
at once. -/
lemma exists_common_unit_row {Λ A E ι κ : Type} [CommRing Λ] [Ring A] [Algebra Λ A] [Fintype E]
    [Fintype κ] [DecidableEq κ] (η : E → A →ₐ[Λ] Λ) (N : Submodule A (ι → A)) (c : κ → ι)
    (h_unit : ∀ (e : E) (i : κ), ∃ w ∈ N, ∀ j : κ, η e (w (c j)) = if j = i then 1 else 0) (i : κ) :
    ∃ w ∈ N, ∀ (e : E) (j : κ), η e (w (c j)) = if j = i then 1 else 0 := by
  classical
  choose m hm hm_eq using h_unit
  refine (Fintype.truncEquivFin E).recOnSubsingleton fun e ↦ ?_
  let l := List.ofFn e.symm
  obtain ⟨hw, hw_eq⟩ := commonUnitRow_spec η N c l m hm hm_eq i
  exact ⟨commonUnitRow c l m i, hw, fun x ↦ hw_eq x
    ((List.mem_ofFn' e.symm x).2 ⟨e x, e.symm_apply_apply x⟩)⟩

/-- Keep the supplied unit rows and use the character-weighted sum for the other rows. -/
noncomputable def blockRowsFromCharacterRelations {R E ι₀ ι : Type} [Ring R]
    [Fintype E]
    (π : E → R) (v : ι₀ → ι₀ ⊕ ι → R) (w : E → ι → ι₀ ⊕ ι → R) :
    Matrix (ι₀ ⊕ ι) (ι₀ ⊕ ι) R :=
  Sum.elim v fun l ↦ ∑ e, π e • w e l

/-- Evaluating the supplied rows at `χ e` gives diagonal blocks `1` and `μ e • B e`.
Consequently the determinant is `μ e ^ #ι * det (B e)`. -/
lemma blockRowsFromCharacterRelations_spec {Λ R E ι₀ ι : Type} [CommRing Λ] [Ring R] [Algebra Λ R]
    [Fintype E] [DecidableEq E] [Fintype ι₀] [DecidableEq ι₀] [Fintype ι] [DecidableEq ι]
    (χ : E → R →ₐ[Λ] Λ) {π : E → R} {μ : E → Λ}
    (hπ : ∀ e e' : E, χ e' (π e) = if e' = e then μ e else 0) (N : Submodule R (ι₀ ⊕ ι → R))
    (v : ι₀ → ι₀ ⊕ ι → R) (hv : ∀ i, v i ∈ N)
    (hv_eq : ∀ (i : ι₀) (e : E) (j : ι₀), χ e (v i (.inl j)) = if j = i then 1 else 0)
    (w : E → ι → ι₀ ⊕ ι → R) (hw : ∀ e l, w e l ∈ N)
    (hw_zero : ∀ (e : E) (l : ι) (j : ι₀), χ e (w e l (.inl j)) = 0)
    (B : E → Matrix ι ι Λ)
    (hw_eq : ∀ (e : E) (l : ι) (i : ι), χ e (w e l (.inr i)) = B e l i) :
    let M := blockRowsFromCharacterRelations π v w
    (∀ k : ι₀ ⊕ ι, M k ∈ N) ∧
      ∀ e : E, (M.map (χ e)).det = μ e ^ Fintype.card ι * (B e).det := by
  intro M
  have h_first (e : E) (i j : ι₀) : χ e (M (.inl i) (.inl j)) = if j = i then 1 else 0 :=
    hv_eq i e j
  have h_last (e : E) (l : ι) (k : ι₀ ⊕ ι) :
      χ e (M (.inr l) k) = μ e * χ e (w e l k) := by
    simp [M, blockRowsFromCharacterRelations, Finset.sum_apply, hπ]
  refine ⟨fun k ↦ ?_, fun e ↦ ?_⟩
  · rcases k with i | l
    · exact hv i
    · exact sum_mem fun e' _ ↦ N.smul_mem _ (hw e' l)
  -- On `χ e` the matrix is block triangular, with `1` and `μ e • B e` on the diagonal.
  have h_blocks : M.map (χ e) = fromBlocks 1 ((M.map (χ e)).toBlocks₁₂) 0 (μ e • B e) := by
    ext (i | l) (j | j)
    · simp [h_first, one_apply, eq_comm (a := i)]
    · rfl
    · simp [h_last, hw_zero]
    · simp [h_last, hw_eq]
  rw [h_blocks, det_fromBlocks_zero₂₁, det_one, one_mul, det_smul]
/-- Let `R` be a `Λ`-algebra with characters `χ e : R →ₐ[Λ] Λ`, and let `π e` have `χ e (π e) = μ e`
and `χ e' (π e) = 0` for `e' ≠ e`. Let `N` be a module of relations among generators indexed by
`ι₀ ⊕ ι`. Suppose that the generators in `ι` suffice modulo the kernel of each `χ e`: for each `e`
and `i : ι₀` some `w ∈ N` is, under `χ e`, the unit vector `i` on `ι₀`. Let each row of `B e` be
`χ e` of the `ι`-part of some `w ∈ N` whose `ι₀`-part `χ e` kills. Then there is a square matrix `M`
with rows in `N` such that `det (χ e M) = μ e ^ #ι det (B e)` for all `e`. -/
lemma exists_rows_det_eq_pow_mul_det {Λ R E ι₀ ι : Type} [CommRing Λ] [Ring R] [Algebra Λ R]
    [Fintype E] [DecidableEq E] [Fintype ι₀] [DecidableEq ι₀] [Fintype ι] [DecidableEq ι]
    (χ : E → R →ₐ[Λ] Λ) {π : E → R} {μ : E → Λ}
    (hπ : ∀ e e' : E, χ e' (π e) = if e' = e then μ e else 0) (N : Submodule R (ι₀ ⊕ ι → R))
    (h_gen : ∀ (e : E) (i : ι₀), ∃ w ∈ N, ∀ j : ι₀, χ e (w (.inl j)) = if j = i then 1 else 0)
    (B : E → Matrix ι ι Λ)
    (hB : ∀ (e : E) (l : ι), ∃ w ∈ N,
      (∀ j : ι₀, χ e (w (.inl j)) = 0) ∧ ∀ i : ι, χ e (w (.inr i)) = B e l i) :
    ∃ M : Matrix (ι₀ ⊕ ι) (ι₀ ⊕ ι) R,
      (∀ k : ι₀ ⊕ ι, M k ∈ N) ∧
      ∀ e : E, (M.map (χ e)).det = μ e ^ Fintype.card ι * (B e).det := by
  classical
  -- The rows of `ι₀`: one relation that is the unit vector on every character at once
  -- (`exists_common_unit_row`). The rows of `ι`: `∑ e π e w e l` with `w e l` from `hB`, which is
  -- `μ e` times row `l` of `B e` on `χ e`, and zero on `ι₀`.
  choose w hw hw_zero hw_eq using hB
  have unit_row (i : ι₀) :
      ∃ v ∈ N, ∀ (e : E) (j : ι₀), χ e (v (.inl j)) = if j = i then 1 else 0 :=
    exists_common_unit_row χ N Sum.inl h_gen i
  choose v hv hv_eq using unit_row
  exact ⟨blockRowsFromCharacterRelations π v w,
    blockRowsFromCharacterRelations_spec χ hπ N v hv hv_eq w hw hw_zero B hw_eq⟩

/-- Let `R` be a `Λ`-algebra with characters `χ e : R →ₐ[Λ] Λ`, of kernels `𝔨 e`, let `π e` have
`χ e (π e) = μ e` and `χ e' (π e) = 0` for `e' ≠ e`, and let `y` span a left `R`-module `C`. If the
`y (inr i)` generate `C` modulo `𝔨 e • C` for every `e`, and each row of `B e` is a relation among
them modulo `𝔨 e • C`, then there is a square matrix `M` over `R`, whose rows are relations among
the `y k`, such that `det (χ e M) = μ e ^ #ι det (B e)` for all `e`. -/
lemma exists_relations_det_eq_pow_mul_det {Λ R C E ι₀ ι : Type} [CommRing Λ] [Ring R]
    [Algebra Λ R] [AddCommGroup C] [Module R C] [Fintype E] [DecidableEq E] [Fintype ι₀]
    [DecidableEq ι₀] [Fintype ι] [DecidableEq ι] (χ : E → R →ₐ[Λ] Λ) {π : E → R} {μ : E → Λ}
    (hπ : ∀ e e' : E, χ e' (π e) = if e' = e then μ e else 0) {y : ι₀ ⊕ ι → C}
    (hy : Submodule.span R (Set.range y) = ⊤)
    (h_gen : ∀ e : E, Submodule.span R (Set.range (y ∘ Sum.inr)) ⊔ RingHom.ker (χ e) • ⊤ = ⊤)
    (B : E → Matrix ι ι Λ)
    (hB : ∀ (e : E) (l : ι), ∑ i : ι, algebraMap Λ R (B e l i) • y (.inr i) ∈
      RingHom.ker (χ e) • (⊤ : Submodule R C)) :
    ∃ M : Matrix (ι₀ ⊕ ι) (ι₀ ⊕ ι) R,
      (∀ l : ι₀ ⊕ ι, ∑ k : ι₀ ⊕ ι, M l k • y k = 0) ∧
      ∀ e : E, (M.map (χ e)).det = μ e ^ Fintype.card ι * (B e).det := by
  -- The relations are the kernel of `f ↦ ∑ f k • y k`; an element of `𝔨 e • C` is such a sum
  -- with all coefficients in `𝔨 e`, as `y` spans `C`.
  let N : Submodule R (ι₀ ⊕ ι → R) := LinearMap.ker (Fintype.linearCombination R y)
  have mem_N (w : ι₀ ⊕ ι → R) : w ∈ N ↔ ∑ k, w k • y k = 0 := by
    simp [N, Fintype.linearCombination_apply]
  have h_ker (e : E) {m : C} (hm : m ∈ RingHom.ker (χ e) • (⊤ : Submodule R C)) :
      ∃ κ : ι₀ ⊕ ι → R, (∀ k, χ e (κ k) = 0) ∧ ∑ k, κ k • y k = m := by
    rw [← hy] at hm
    refine Submodule.smul_induction_on (p := fun m ↦ ∃ κ : ι₀ ⊕ ι → R,
      (∀ k, χ e (κ k) = 0) ∧ ∑ k, κ k • y k = m) hm (fun a ha c hc ↦ ?_) fun m₁ m₂ h₁ h₂ ↦ ?_
    · obtain ⟨f, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hc
      refine ⟨fun k ↦ a * f k, fun k ↦ ?_, by simp [Finset.smul_sum, mul_smul]⟩
      rw [map_mul, RingHom.mem_ker.1 ha, zero_mul]
    · obtain ⟨κ₁, hκ₁, rfl⟩ := h₁
      obtain ⟨κ₂, hκ₂, rfl⟩ := h₂
      exact ⟨κ₁ + κ₂, fun k ↦ by simp [hκ₁, hκ₂], by simp [add_smul, Finset.sum_add_distrib]⟩
  suffices h_rows : ∃ M : Matrix (ι₀ ⊕ ι) (ι₀ ⊕ ι) R, (∀ l, M l ∈ N) ∧
      ∀ e : E, (M.map (χ e)).det = μ e ^ Fintype.card ι * (B e).det by
    simpa only [mem_N] using h_rows
  refine exists_rows_det_eq_pow_mul_det χ hπ N (fun e i ↦ ?_) B fun e l ↦ ?_
  · -- `y (inl i)` is a combination of the `y (inr i')` plus an element of `𝔨 e • C`.
    have h_top : y (.inl i) ∈ Submodule.span R (Set.range (y ∘ Sum.inr)) ⊔
        RingHom.ker (χ e) • (⊤ : Submodule R C) := by
      rw [h_gen e]
      exact Submodule.mem_top
    obtain ⟨a, ha, m, hm, h_sum⟩ := Submodule.mem_sup.1 h_top
    obtain ⟨f, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 ha
    obtain ⟨κ, hκ, rfl⟩ := h_ker e hm
    refine ⟨Pi.single (.inl i) 1 - Sum.elim (fun _ ↦ 0) f - κ, (mem_N _).2 ?_, fun j ↦ ?_⟩
    · simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, Fintype.sum_sum_type,
        Sum.elim_inl, Sum.elim_inr, zero_smul, Finset.sum_const_zero, zero_add,
        Function.comp_apply] at h_sum ⊢
      simp [Pi.single_apply, ← h_sum]
    · simp [hκ, Pi.single_apply, eq_comm]
  · obtain ⟨κ, hκ, h_sum⟩ := h_ker e (hB e l)
    refine ⟨Sum.elim (fun _ ↦ 0) (fun i ↦ algebraMap Λ R (B e l i)) - κ, (mem_N _).2 ?_, fun j ↦ ?_,
      fun i ↦ ?_⟩
    · simp [sub_smul, Finset.sum_sub_distrib, Fintype.sum_sum_type, h_sum]
    · simp [hκ]
    · simp [hκ]

/-- Multiply a family of factors in the supplied list order. -/
def orderedFactorProduct {A I : Type} [Monoid A] (l : List I) (k : I → A) : A :=
  (l.map k).prod

/-- The product is one on each `η e` and zero on the block of each index occurring in `l`. -/
lemma orderedFactorProduct_spec {Λ A B E I : Type} [CommRing Λ] [Ring A] [Ring B]
    [Algebra Λ A] [Algebra Λ B] (η : E → A →ₐ[Λ] Λ) (ψ : I → A →ₐ[Λ] B)
    (l : List I) (k : I → A) (hη : ∀ x e, η e (k x) = 1) (hψ : ∀ x, ψ x (k x) = 0) :
    (∀ e, η e (orderedFactorProduct l k) = 1) ∧
      ∀ x ∈ l, ψ x (orderedFactorProduct l k) = 0 := by
  constructor
  · intro e
    induction l with
    | nil => simp [orderedFactorProduct]
    | cons x l ih =>
      simpa [orderedFactorProduct, hη] using ih
  · intro x hx
    rw [orderedFactorProduct, map_list_prod]
    apply List.prod_eq_zero
    rw [List.map_map]
    exact List.mem_map.mpr ⟨x, hx, hψ x⟩

/-- Evaluate the product that vanishes on all characters except `η e`, then scale by `w`. -/
noncomputable def characterIsolator {Λ A E : Type} [CommRing Λ] [Ring A] [Algebra Λ A]
    [Fintype E] [DecidableEq E] (η : E → A →ₐ[Λ] Λ) (a : A) (e : E) (w : Λ) : A :=
  w • aeval a (∏ k ∈ ({e}ᶜ : Finset E), (X - Polynomial.C (η k a)))

/-- The isolator has the prescribed value if `w` is the given quotient. -/
lemma characterIsolator_spec {Λ A E : Type} [CommRing Λ] [Ring A] [Algebra Λ A]
    [Fintype E] [DecidableEq E] (η : E → A →ₐ[Λ] Λ) (a : A) {e : E} {c w : Λ}
    (hw : c = (∏ k ∈ ({e}ᶜ : Finset E), (η e a - η k a)) * w) (e' : E) :
    η e' (characterIsolator η a e w) = if e' = e then c else 0 := by
  have h_value : η e' (characterIsolator η a e w) =
      w * ∏ k ∈ {e}ᶜ, (η e' a - η k a) := by
    rw [characterIsolator, map_smul, ← aeval_algHom_apply]
    simp
  rw [h_value]
  split_ifs with he
  · rw [he, hw, mul_comm]
  · rw [prod_eq_zero (i := e') (by simpa using he) (sub_self _), mul_zero]

/-- An element of the Fitting ideal of the image `f N` is a linear combination of determinants of
matrices `B i` whose rows are the images of elements `B' i j` of `N`. -/
lemma exists_sum_mul_det_of_mem_fittingIdeal_map {R ι M : Type} [CommRing R] [Fintype ι]
    [DecidableEq ι] [AddCommGroup M] [Module R M] {N : Submodule R M} {f : M →ₗ[R] ι → R} {d : R}
    (hd : d ∈ fittingIdeal (N.map f)) :
    ∃ (l : ℕ) (w : Fin l → R) (B : Fin l → Matrix ι ι R) (B' : Fin l → ι → M),
      (∀ (i : Fin l) (j : ι), B' i j ∈ N) ∧
      (∀ (i : Fin l) (j : ι), f (B' i j) = B i j) ∧
      ∑ i : Fin l, w i * (B i).det = d := by
  rw [fittingIdeal] at hd
  obtain ⟨l, w, D, hw⟩ :
      ∃ (l : ℕ) (w : Fin l → R) (D : Fin l → det '' {B : Matrix ι ι R | ∀ j : ι, B j ∈ N.map f}),
        ∑ i : Fin l, w i • (D i : R) = d :=
    mem_span_set'.1 hd
  have h_det (i : Fin l) :
      ∃ B : Matrix ι ι R, (∀ j : ι, ∃ b ∈ N, f b = B j) ∧ B.det = D i := (D i).prop
  choose B hB hB_det using h_det
  choose B' hB' hB'_eq using hB
  exact ⟨l, w, B, B', hB', hB'_eq, by simp [hB_det, ← hw]⟩

/-- The ideal spanned by the monomials that do not divide `∏ X j`. -/
noncomputable abbrev nonDivisorIdeal (O J : Type) [CommRing O] [Fintype J] :
    Ideal (MvPolynomial J O) :=
  restrictSupportIdeal O (Set.Iic (∑ j : J, Finsupp.single j 1))ᶜ (isLowerSet_Iic _).compl

/-- A polynomial lies in `nonDivisorIdeal O J` if and only if none of its monomials divides
`∏ X j`. -/
lemma mem_nonDivisorIdeal [Fintype J] {f : MvPolynomial J O} :
    f ∈ nonDivisorIdeal O J ↔ ∀ d ∈ f.support, ¬d ≤ ∑ j : J, Finsupp.single j 1 :=
  Iff.rfl

/-- Let `X j` (`j : J`) be finitely many variables over the commutative ring `O`, each with a type
`ty j`. If `ty i < e`, the product of `X i` with `∏ j with ty j < e, X j` is divisible by `X i ^ 2`,
so it lies in `nonDivisorIdeal O J`, the ideal spanned by the monomials that do not divide
`∏ X j`. -/
lemma X_mem_colon_nonDivisorIdeal [Fintype J] {t : ℕ} {ty : J → Fin t} {i : J} {e : Fin t}
    (h_lt : ty i < e) :
    MvPolynomial.X i ∈ (nonDivisorIdeal O J).colon {∏ j : J with ty j < e, MvPolynomial.X j} := by
  classical
  let d : J →₀ ℕ := Finsupp.single i 1 + ∑ j : J with ty j < e, Finsupp.single j 1
  have h_monomial : MvPolynomial.X i * ∏ j : J with ty j < e, MvPolynomial.X j =
      monomial d (1 : O) := by
    simp [d, MvPolynomial.X, ← monomial_sum_one]
  have h_not_le : ¬d ≤ ∑ j : J, Finsupp.single j 1 := fun h_le ↦ by
    simpa [d, h_lt, Finsupp.single_apply] using h_le i
  rw [mem_colon_singleton, smul_eq_mul, h_monomial, mem_nonDivisorIdeal]
  intro d' hd'
  rwa [mem_singleton.1 (support_monomial_subset hd')]

/-- Let the variables `X j` of polynomials over the commutative ring `O` be indexed by a finite
linear order `J`, and let `ty : J →o Fin t` be a monotone map that gives each variable a type.
Suppose that `d e` is `Γ e * ∏ j with ty j = e, X j` up to an error `ζ e` that
`∏ j with ty j < e, X j` multiplies into `nonDivisorIdeal O J`, the ideal spanned by the monomials
that do not divide `∏ X j`. Then `F * ∏ d e` has no monomial properly dividing `∏ X j`, and the
coefficient of `∏ X j` is the constant term of `F * ∏ Γ e`. -/
lemma coeff_mul_prod_of_mem_colon [Fintype J] [LinearOrder J] {t : ℕ} (ty : J →o Fin t)
    {d ζ Γ : Fin t → MvPolynomial J O}
    (hζ : ∀ e : Fin t, ζ e ∈ (nonDivisorIdeal O J).colon {∏ j : J with ty j < e, MvPolynomial.X j})
    (hdζ : ∀ e : Fin t, d e + ζ e = Γ e * ∏ j : J with ty j = e, MvPolynomial.X j)
    (F : MvPolynomial J O) {i : J →₀ ℕ} (hi : i ≤ ∑ j : J, Finsupp.single j 1) :
    (F * ∏ e : Fin t, d e).coeff i =
      if ∑ j : J, Finsupp.single j 1 = i then constantCoeff (F * ∏ e : Fin t, Γ e) else 0 := by
  set 𝔫 : Ideal (MvPolynomial J O) := nonDivisorIdeal O J
  let error : MvPolynomial J O :=
    ∑ e : Fin t, ζ e * (∏ k : Fin t with k < e, (d k + ζ k)) * ∏ k : Fin t with e < k, d k
  -- The factor `∏ k < e, (d k + ζ k)` is a multiple of `∏ j with ty j < e, X j`, which
  -- multiplies `ζ e` into `𝔫`.
  have h_dvd (e : Fin t) :
      ∏ j : J with ty j < e, MvPolynomial.X j ∣ ∏ k : Fin t with k < e, (d k + ζ k) := by
    simp [hdζ, prod_fiberwise_eq_prod_filter, prod_mul_distrib]
  have h_error : error ∈ 𝔫 := by
    refine sum_mem fun e _ ↦ 𝔫.mem_of_dvd ?_ (mem_colon_singleton.1 (hζ e))
    exact (mul_dvd_mul_left (ζ e) (h_dvd e)).mul_right _
  have h_prod : ∏ e : Fin t, d e = ∏ e : Fin t, (d e + ζ e) - error :=
    eq_sub_of_add_eq (prod_add_ordered univ d ζ).symm
  have h_zero : (F * error).coeff i = 0 :=
    notMem_support_iff.1 fun h ↦ mem_nonDivisorIdeal.1 (𝔫.mul_mem_left F h_error) i h hi
  have h_main : F * ∏ e : Fin t, (d e + ζ e) =
      (F * ∏ e : Fin t, Γ e) * monomial (∑ j : J, Finsupp.single j 1) 1 := by
    simp [hdζ, sum_fiberwise, MvPolynomial.X, ← mul_assoc, ← monomial_sum_one, prod_mul_distrib]
  rw [h_prod, mul_sub, MvPolynomial.coeff_sub, h_zero, sub_zero, h_main, coeff_mul_monomial']
  simp +contextual [hi.ge_iff_eq', ← constantCoeff_eq]

/-- Extend the supplied group-ring coordinates by their finite coefficient sum. -/
noncomputable def spanCoordinateCombination {Λ : Type} [CommRing Λ]
    (f : G → Λ[G]) : Λ[G] →ₗ[Λ] Λ[G] :=
  (Finsupp.linearCombination Λ f).comp (MonoidAlgebra.coeffLinearEquiv Λ).toLinearMap

/-- The supplied coordinates split the augmented term and leave its trace contribution unchanged. -/
lemma spanCoordinateCombination_spec {S : Subalgebra O (Y → MvPolynomial J L)}
    (𝒥 : Submodule S (Y → MvPolynomial J L)) {Λ ι : Type} [CommRing Λ]
    [Algebra Λ (MvPolynomial J L)] (χ : Y → Λ[G] →ₐ[Λ] Matrix σ σ Λ) (η₀ : Λ[G] →ₐ[Λ] Λ)
    (hη₀ : ∀ g : G, η₀ (.single g 1) = 1) (y : ι → Λ[G]) (f : G → Λ[G])
    (hf_mem : ∀ g, f g ∈ span Λ[G] (Set.range y))
    (hf_eval : ∀ g x, χ x (.single g 1) = χ x (f g) + 1)
    (ρ₀ : Λ[G]) {b m : Λ[G]}
    (hb : b ∈ span Λ[G] {w : Λ[G] | ∀ g : G,
      (fun x : Y ↦ algebraMap Λ (MvPolynomial J L) (χ x w * χ x (.single g 1)).trace) ∈ 𝒥})
    (hm : η₀ m = 0) :
    let m' := spanCoordinateCombination f m
    let b' := b + (m - m') * ρ₀
    b' ∈ span Λ[G] {w : Λ[G] | ∀ g : G,
      (fun x : Y ↦ algebraMap Λ (MvPolynomial J L) (χ x w * χ x (.single g 1)).trace) ∈ 𝒥} ∧
      m' ∈ span Λ[G] (Set.range y) ∧ b + m * ρ₀ = b' + m' * ρ₀ := by
  let F := spanCoordinateCombination f
  have h_eval (l : Λ[G]) (x : Y) :
      χ x l = χ x (F l) + algebraMap Λ (Matrix σ σ Λ) (η₀ l) := by
    induction l using MonoidAlgebra.induction_on with
    | of g =>
      change χ x (.single g 1) = χ x (linearCombination Λ f (.single g 1)) +
        algebraMap Λ (Matrix σ σ Λ) (η₀ (.single g 1))
      simpa only [Finsupp.linearCombination_single, one_smul, hη₀, map_one] using hf_eval g x
    | add l₁ l₂ ih₁ ih₂ =>
      simp only [map_add, ih₁, ih₂]
      abel
    | smul c l ih =>
      rw [map_smul F c l]
      simp only [ih, map_mul, Algebra.smul_def, mul_add, AlgHom.commutes,
        Algebra.algebraMap_self_apply]
  have hm'_eq (x : Y) : χ x m = χ x (F m) := by
    simpa [hm] using h_eval m x
  have hm'_mem : F m ∈ span Λ[G] (Set.range y) := by
    simp only [F, spanCoordinateCombination, LinearMap.comp_apply, Finsupp.linearCombination_apply]
    exact sum_mem fun g _ ↦ smul_of_tower_mem _ _ (hf_mem g)
  have h_kill : (m - F m) * ρ₀ ∈ span Λ[G] {w : Λ[G] | ∀ g : G,
      (fun x : Y ↦ algebraMap Λ (MvPolynomial J L) (χ x w * χ x (.single g 1)).trace) ∈ 𝒥} :=
    subset_span fun g ↦ by simp [hm'_eq, ← Pi.zero_def]
  exact ⟨add_mem hb h_kill, hm'_mem, by rw [sub_mul, add_assoc, sub_add_cancel]⟩

/-- Rows with a determinant of bounded valuation under a representation `ρ` whose matrices span. Let
`O` be a discrete valuation ring and `u x` (`x : Y`) matrix representations of `G` over `O`. Let
`ψ₀` be a representation of `A` by matrices over `O` that is `ρ` on the group elements `ofGroup g`,
and let `v` send vectors over `O` to rows over `A`, with `ψ₀ (v m j) = m j • 1`. Let `N` be a module
of rows that holds, for the vectors `z g`, the cocycle rule, the equations `z (gen i) = eᵢ`, the
linear relations among the families `(u x g - 1)_x`, and, through `ψ₀`, the equations `z (τ k) = 0`
and `z γ = 0`. If the cocycles of `ρ` with values in `DivisibleQuot O = Frac(O) / O` that obey those
linear relations and vanish at the `τ k` and at `γ` have length at most `b₀`, then for some square
matrix `B₀` with rows in `N` the determinant of the block matrix `ψ₀(B₀)` has valuation at most
`b₀`. -/
lemma exists_block_rows (u : Y → G →* Matrix σ σ O) [DVR O] {r ι A K : Type} [Fintype r]
    [DecidableEq r] [Fintype ι] [DecidableEq ι] [Ring A] [Algebra O A]
    (ρ : G →* Matrix r r O) (hρ_span : span O (Set.range ρ) = ⊤) (ψ₀ : A →ₐ[O] Matrix r r O)
    (ofGroup : G →* A) (hψ₀ : ∀ g : G, ψ₀ (ofGroup g) = ρ g) (v : (ι → O) →ₗ[O] ι → A)
    (hψ₀v : ∀ (m : ι → O) (j : ι), ψ₀ (v m j) = m j • 1) (gen : ι → G) (z : G → ι → O)
    (N : Submodule A (ι → A)) (τ : K → G) (γ : G) {b₀ : ℕ}
    (hb₀ : length O (ribetCocyclesVanishingOn u ρ (DivisibleQuot O) (Set.range τ) γ) ≤ b₀)
    (h_cocycle : ∀ g h : G, v (z (g * h) - z g) - ofGroup g • v (z h) ∈ N)
    (h_gen : ∀ i : ι, v (z (gen i)) - Pi.single i 1 ∈ N)
    (h_rel : ∀ θ : G →₀ O, linearCombination O (fun (g : G) (x : Y) ↦ u x g - 1) θ = 0 →
      v (linearCombination O z θ) ∈ N)
    (h_τ : ∀ k : K, ∃ t ∈ N, ∀ j : ι, ψ₀ (t j) = ψ₀ (v (z (τ k)) j))
    (h_γ : ∃ t ∈ N, ∀ j : ι, ψ₀ (t j) = ψ₀ (v (z γ) j)) :
    ∃ B₀ : Matrix ι ι A,
      (∀ i : ι, B₀ i ∈ N) ∧
      addVal O (Matrix.comp ι ι r r O (B₀.map ψ₀)).det ≤ b₀ := by
  -- A vector `w` with entries in `Frac(O) / O` that `ψ₀ N` kills is `Ψ ∘ z` on the generators, for
  -- the form `Ψ` that `w` defines, and `Ψ ∘ z` is a cocycle in the module `V` of `hb₀`.
  let V : Submodule O (G → r → DivisibleQuot O) :=
    ribetCocyclesVanishingOn u ρ (DivisibleQuot O) (Set.range τ) γ
  have h_span_le : span O (Set.range ρ) ≤ LinearMap.range ψ₀.toLinearMap := by
    simp [span_le, ← hψ₀, Set.subset_def]
  have h_surj : Function.Surjective ψ₀ :=
    ψ₀.toLinearMap.range_eq_top.1 (eq_top_mono h_span_le hρ_span)
  have h_length : length O (V.map (LinearMap.funLeft O (r → DivisibleQuot O) gen)) ≤ b₀ :=
    (length_le_of_le_map _ V le_rfl).trans hb₀
  refine exists_rows_addVal_det_le_of_divisible ψ₀ h_surj N h_length fun w hw ↦ ?_
  let Ψ : (ι → O) →ₗ[O] r → DivisibleQuot O := Fintype.linearCombination O w
  have hΨ (m : ι → O) : ∑ j : ι, ψ₀ (v m j) • w j = Ψ m := by
    simp [Ψ, hψ₀v, Fintype.linearCombination]
  -- A row in `N` with the image of `v m` under `ψ₀` gives `Ψ m = 0`.
  have h_zero (m : ι → O) (h_row : ∃ t ∈ N, ∀ j : ι, ψ₀ (t j) = ψ₀ (v m j)) : Ψ m = 0 := by
    obtain ⟨t, ht, ht_eq⟩ := h_row
    simpa [ht_eq, hΨ] using hw t ht
  have h_coc (g h : G) : Ψ (z (g * h)) = Ψ (z g) + ρ g • Ψ (z h) := by
    simpa [hΨ, hψ₀, mul_smul, ← smul_sum, sub_smul, sub_eq_iff_eq_add'] using hw _ (h_cocycle g h)
  have h_gen_eq (i : ι) : Ψ (z (gen i)) = w i := by
    simpa [hΨ, sub_smul, Pi.single_apply, sub_eq_iff_eq_add'] using hw _ (h_gen i)
  have h_rel_eq (θ : G →₀ O) (hθ : linearCombination O (fun (g : G) (x : Y) ↦ u x g - 1) θ = 0) :
      linearCombination O (Ψ ∘ z) θ = 0 := by
    rw [← Finsupp.apply_linearCombination, ← hΨ]
    exact hw _ (h_rel θ hθ)
  have h_obey : Ψ ∘ z ∈ ribetCocyclesIn u ρ (DivisibleQuot O) :=
    ⟨mem_obeying_cocycleRelations.2 h_coc, h_rel_eq⟩
  have h_mem : Ψ ∘ z ∈ V :=
    (mem_ribetCocyclesVanishingOn u).2
      ⟨h_obey, Set.forall_mem_range.2 fun k ↦ h_zero _ (h_τ k), h_zero _ h_γ⟩
  exact mem_map.2 ⟨Ψ ∘ z, h_mem, funext h_gen_eq⟩

/-- The character step. Let `u x` (`x : Y`) be matrix representations of `G` over `O`. Let `Φ` send
vectors over `O` to rows, and let `N` hold the images under `Φ` of the cocycle rule of the vectors
`z g` for the character `ξ`, of the `z (δ w)`, of the linear relations among the families
`(u x g - 1)_x`, and of the multiples `(ξ g - 1) (c₁ z γ + z a)`. Then every `c` in
`formsMod Φ z N p`, that is, `c = Ψ ∘ z` for a linear form `Ψ` modulo `p` that vanishes on `Φ⁻¹ N`,
is a cocycle for `ξ` that obeys the linear relations and vanishes at the `δ w`; and if `c γ = 0`,
then every `ξ g - 1` kills `c a`. -/
lemma isCharacterCocycle_of_mem_formsMod [DVR O] {n ι R : Type} [CommRing R] [Algebra O R]
    (Φ : (n → O) →ₗ[O] ι → R) (z : G → n → O) (N : Submodule R (ι → R)) {p : O} (ξ : G →* O)
    (δ : W → G) (a γ : G) (c₁ : O) (h_cocycle : ∀ g h : G, Φ (z (g * h) - z g - ξ g • z h) ∈ N)
    (h_δ : ∀ w : W, Φ (z (δ w)) ∈ N)
    (h_rel : ∀ θ : G →₀ O, linearCombination O (fun (g : G) (x : Y) ↦ u x g - 1) θ = 0 →
      Φ (linearCombination O z θ) ∈ N)
    (h_fix : ∀ g : G, Φ ((ξ g - 1) • (c₁ • z γ + z a)) ∈ N) :
    ∀ c ∈ formsMod Φ z N p, IsCharacterCocycle u ξ δ γ a c := by
  intro c hc
  obtain ⟨Ψ, hΨ, rfl⟩ := mem_formsMod.1 hc
  have h_coc (g h : G) : Ψ (z (g * h)) = Ψ (z g) + rankOneRep ξ g • Ψ (z h) := by
    have h_smul : rankOneRep ξ g • Ψ (z h) = ξ g • Ψ (z h) := by simp
    rw [h_smul, ← sub_eq_iff_eq_add', ← sub_eq_zero, ← map_sub, ← map_smul, ← map_sub]
    exact hΨ (h_cocycle g h)
  have h_rel_eq (θ : G →₀ O) (hθ : linearCombination O (fun (g : G) (x : Y) ↦ u x g - 1) θ = 0) :
      linearCombination O (Ψ ∘ z) θ = 0 := by
    rw [← Finsupp.apply_linearCombination]
    exact hΨ (h_rel θ hθ)
  have h_obey : Ψ ∘ z ∈ ribetCocycles u (rankOneRep ξ) p :=
    mem_ribetCocycles.2 ⟨h_coc, h_rel_eq⟩
  have h_kill (hγ : Ψ (z γ) = 0) (g : G) : (ξ g - 1) • Ψ (z a) = 0 := by
    have h_fix_eq : Ψ ((ξ g - 1) • (c₁ • z γ + z a)) = 0 := hΨ (h_fix g)
    rwa [map_smul, map_add, map_smul, hγ, smul_zero, zero_add] at h_fix_eq
  exact ⟨h_obey, fun w ↦ hΨ (h_δ w), h_kill⟩

/-- Let `η` be a character of `A` and `p ≠ 0`. Let `N` hold `p` times every row and, for each
generator `gen i`, the row `v (z (gen i)) - eᵢ`, where `gen` is the identity on `s`. Let `E` read
rows under `η` on the `S₀`-coordinates only, and take the linear forms `Ψ` modulo `p` that kill
every `m` with `E (v m)` in the image of `N` under `E`. Suppose that every function `Ψ ∘ z` that
vanishes on `s` is zero. Then for each `i : S₀` some row in `N` is, under `η`, the unit vector `i`
on the `S₀`-coordinates. -/
lemma exists_unit_row {O G : Type} [CommRing O] [DVR O] {Λ A W S₀ : Type} [CommRing Λ]
    [Algebra O Λ] [Ring A] [Algebra Λ A] [Algebra O A] [IsScalarTower O Λ A] [Fintype W]
    [DecidableEq W] [Fintype S₀] [DecidableEq S₀] [DecidableEq G] {s : Finset G} (η : A →ₐ[Λ] Λ)
    (N : Submodule A (W ⊕ S₀ ⊕ s → A)) (v : (W ⊕ S₀ ⊕ s → O) →ₗ[O] W ⊕ S₀ ⊕ s → A)
    (gen : W ⊕ S₀ ⊕ s → G) (z : G → W ⊕ S₀ ⊕ s → O) {p : O} (hp : p ≠ 0)
    (h_p : ∀ w : W ⊕ S₀ ⊕ s → A, p • w ∈ N)
    (h_gen : ∀ i : W ⊕ S₀ ⊕ s, v (z (gen i)) - Pi.single i 1 ∈ N)
    (h_gen_s : ∀ j : s, gen (inr (inr j)) = j)
    (E : (W ⊕ S₀ ⊕ s → A) →ₗ[Λ] S₀ → Λ)
    (hE : ∀ (w : W ⊕ S₀ ⊕ s → A) (j : S₀), E w j = η (w (inr (inl j))))
    (h_detect :
      IsDetectedBy (formsMod (E.restrictScalars O ∘ₗ v) z ((N.restrictScalars Λ).map E) p) s)
    (i : S₀) :
    ∃ w ∈ N, ∀ j : S₀, η (w (inr (inl j))) = if j = i then 1 else 0 := by
  -- By duality (`mem_of_forall_form_eq_zero`), the image of `v (z (gen i))` lies in that of `N`;
  -- modulo `N` this row is the unit row `eᵢ`.
  let K : Submodule Λ (S₀ → Λ) := (N.restrictScalars Λ).map E
  have hK {w : W ⊕ S₀ ⊕ s → A} (hw : w ∈ N) : E w ∈ K := mem_map_of_mem hw
  have hK_p (m : W ⊕ S₀ ⊕ s → O) : E (v (p • m)) ∈ K := hK (by simpa using h_p (v m))
  -- The unit row at `g ∈ s` has no `S₀`-coordinates.
  have hK_s (g : s) : E (v (z g)) ∈ K := by
    have h_unit : E (Pi.single (inr (inr g)) 1) = 0 := funext fun j ↦ by simp [hE]
    simpa [h_gen_s, h_unit] using hK (h_gen (inr (inr g)))
  have hK_i : E (v (z (gen (inr (inl i))))) ∈ K := by
    refine mem_of_forall_form_eq_zero (Φ := E.restrictScalars O ∘ₗ v) hp hK_p fun Ψ hΨ ↦ ?_
    have h_zero : Ψ ∘ z = 0 :=
      h_detect _ (mem_formsMod.2 ⟨Ψ, hΨ, rfl⟩) fun g hg ↦ hΨ (hK_s ⟨g, hg⟩)
    exact congrFun h_zero (gen (inr (inl i)))
  have hK_unit : E (Pi.single (inr (inl i)) 1) ∈ K := by
    simpa using K.sub_mem hK_i (hK (h_gen (inr (inl i))))
  obtain ⟨w, hw, hw_eq⟩ : ∃ w ∈ N, E w = E (Pi.single (inr (inl i)) 1) := mem_map.1 hK_unit
  exact ⟨w, hw, fun j ↦ by simpa [hE, Pi.single_apply] using congrFun hw_eq j⟩

/-- Clear the middle block of a row by subtracting its coordinates times the pivot rows.
Extracted from the row-elimination proof. -/
def clearPivotRow {A W S₀ S : Type} [Ring A] [Fintype S₀]
    (ν : S₀ → W ⊕ S₀ ⊕ S → A) (w : W ⊕ S₀ ⊕ S → A) : W ⊕ S₀ ⊕ S → A :=
  w - ∑ i : S₀, w (inr (inl i)) • ν i

/-- Clearing the `S₀`-coordinates. Let the rows `ν i ∈ N` be, under the character `η`, the unit
vectors on the `S₀`-coordinates. Subtracting multiples of them turns a row `w ∈ N` into a row of `N`
that is zero under `η` on the `S₀`-coordinates; on the `S`-coordinates it is the result of
eliminating the `S₀`-coordinates of `w` by the `ν i`. -/
lemma clearPivotRow_spec {Λ A W S₀ S : Type} [CommRing Λ] [Ring A] [Algebra Λ A]
    [Fintype S₀] [DecidableEq S₀] [Fintype S] [DecidableEq S] (η : A →ₐ[Λ] Λ)
    {N : Submodule A (W ⊕ S₀ ⊕ S → A)} {ν : S₀ → W ⊕ S₀ ⊕ S → A} (hν : ∀ i : S₀, ν i ∈ N)
    (hν_eq : ∀ i j : S₀, η (ν i (inr (inl j))) = if j = i then 1 else 0)
    {w : W ⊕ S₀ ⊕ S → A} (hw : w ∈ N) :
    let w' := clearPivotRow ν w
    w' ∈ N ∧ (∀ i : S₀, η (w' (inr (inl i))) = 0) ∧
      (fun j : S ↦ η (w' (inr (inr j)))) =
        vecMulLinear
          (fromRows (-of fun (i : S₀) (j : S) ↦ η (ν i (inr (inr j)))) (1 : Matrix S S Λ))
          fun l : S₀ ⊕ S ↦ η (w (inr l)) := by
  dsimp only [clearPivotRow]
  refine ⟨sub_mem hw (sum_mem fun i _ ↦ N.smul_mem _ (hν i)), fun i ↦ ?_, funext fun j ↦ ?_⟩
  · simp [hν_eq]
  · simp [vecMul_eq_sum, one_apply, sub_eq_neg_add]

end SmallLemmas

end New.Selmer

end RibetFirstOrder
