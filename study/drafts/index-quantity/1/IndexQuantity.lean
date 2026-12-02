/-
# 指数を量として定義する（ひねり一つ、素点一つ）（案）

何の案か
  ι、ひねり ξ を固定。行き先の格子 Λ = `L.lattice ξ ι` が「枠」（座標 c : Space ξ ≃ ℂ^J で
  Λ = c⁻¹(O_ι^J)）を持つ時、族 w = Θ_ξ(y)（n 個）について

      pluckerNorm(w) := max_{s : Fin n → J} ‖ι det (c(w_i)_{s k})_{i,k}‖      （n 次の小行列式の最大）
      ind_{ι,ξ}(y)   := log_p pluckerNorm(Θ_ξ y)                              （w が一次独立の時）

  と定義する。存在を含まない。

well-defined であること
  * 枠の取り方によらない：`pluckerNorm_le_iff`（下）の右辺は枠を含まない。
    すべての r > 0 で「pluckerNorm ≤ r ⟺ 右辺(r)」なので、pluckerNorm は枠によらない。
  * 一次独立でない族：pluckerNorm = 0。量 ind は定義しない（log 0）。不等式
    `pluckerNorm ≤ p^e` は、そのまま意味を持ち、`le_of_matrix`（易しい向き）は一次独立を使わない。
    だから、定理 A(b) の出口は、一次独立を仮定せずに `pluckerNorm ≤ p^e` の形で述べられる。
  * 値：ι の値群は p^ℚ なので、一次独立なら ind ∈ ℚ。最小は実現される（`exists_matrix`、u = g⁻¹）。
  * 有限生成でない場合：ここには出ない（ひねり一つの Λ は自由）。全部のひねりの共通部分 𝒯_ι では
    枠が取れないので、この定義は使えない。

コンパイルしていない。参考の材料。

依存する既存の宣言
  * `New.TwistedLattice`、`integralVectors`、`mem_integralVectors`、`SignedIndexAtLe`
      New/Lattice/TwistedLatticeIndex.lean:86、:123、:127、:140
  * `New.TwistedLattice.norm_pow_mul_det_gram_le_of_complex_matrix`、
    `covolume_add_index_nonneg_of_signedIndexAtLe`  New/Lattice/TwistedLattice.lean:179、:231
  * `New.IsValuationPair.exists_isPrimitiveMatrix_mul`（主張 B、ClaimB.lean）
  * `New.Data.signedIndexAtLe_projectedPoincare`  New/UpperBound/ProjectedPoincareIndex.lean:110
  * `New.Data.targetLattice`  New/ThetaLift/TargetLattice.lean:53

`sorry` の所と理由
  * `le_of_matrix`：det(u * C_s) = det u * det C_s と、整な行列の小行列式が整であること。易しい。
  * `exists_matrix`：主張 B（行列の形）を Cᵀ に当てる。u = bᵀ。中くらい。
  * `pluckerNorm_le_iff`：上の二つ。
  * `norm_det_gram_le`：`exists_matrix` を ι と ῑ で使い、既存の補題に渡す。
  * `targetFrame`：IntegralFormFree.lean の `integralFrame` を目標の格子に当てる。
  * `pluckerNorm_projectedPoincare_le`：いまの定理 A(b) と `le_of_matrix` から。数行のはず。
-/
import New.Lattice.TwistedLattice

namespace New.IndexDraft

open Matrix Module Real

variable {V T : Type} [AddCommGroup V] [Module ℂ V] [One T] (L : TwistedLattice V T)

/-- 格子の枠：座標 `coord` で、格子が「全部の座標が O_ι に入るベクトル」になる。
目標の格子では、整な代表での値の座標（IntegralFormFree.lean）。 -/
structure Frame (ξ : T) (ι : PrimePadicIso) where
  J : Type
  [fintype : Fintype J]
  coord : L.Space ξ ≃ₗ[ℂ] (J → ℂ)
  mem_lattice_iff (φ : L.Space ξ) : φ ∈ L.lattice ξ ι ↔ ∀ j, ‖ι.iso (coord φ j)‖ ≤ 1

attribute [instance] Frame.fintype

variable {L} {ξ : T} {ι : PrimePadicIso}

/-- 族 w の、枠 F についての n 次の小行列式の、ι での大きさの最大。
`s` は単射に限らなくてよい（単射でなければ行列式は 0）。J が空で n > 0 の時は 0。 -/
noncomputable def pluckerNorm (F : Frame L ξ ι) {n : ℕ} (w : Fin n → L.Space ξ) : ℝ :=
  ⨆ s : Fin n → F.J, ‖ι.iso (Matrix.of fun i k ↦ F.coord (w i) (s k)).det‖

/-- 易しい向き。一次独立は要らない。u * w が格子に入れば、‖det u‖ * pluckerNorm ≤ 1。 -/
theorem le_of_matrix (F : Frame L ξ ι) {n : ℕ} {w : Fin n → L.Space ξ}
    {u : Matrix (Fin n) (Fin n) ℂ} (hu : ∀ i, ∑ k, u i k • w k ∈ L.lattice ξ ι) :
    ‖ι.iso u.det‖ * pluckerNorm F w ≤ 1 := by
  sorry

/-- 実現。w が一次独立なら、u * w が格子に入り、‖det u‖ * pluckerNorm = 1 となる u がある
（u = g⁻¹。g は、格子と span(w) の共通部分の基底から w への行列）。主張 B を使う。 -/
theorem exists_matrix (F : Frame L ξ ι) {n : ℕ} {w : Fin n → L.Space ξ}
    (hw : LinearIndependent ℂ w) :
    ∃ u : Matrix (Fin n) (Fin n) ℂ, (∀ i, ∑ k, u i k • w k ∈ L.lattice ξ ι) ∧
      ‖ι.iso u.det‖ * pluckerNorm F w = 1 := by
  sorry

/-- 述語との同値。右辺は枠を含まないので、pluckerNorm は枠によらない。
左から右は一次独立が要る（`exists_matrix`）。右から左は要らない。 -/
theorem pluckerNorm_le_iff (F : Frame L ξ ι) {n : ℕ} {w : Fin n → L.Space ξ}
    (hw : LinearIndependent ℂ w) (a : ℝ) :
    pluckerNorm F w ≤ ((ι.prime : ℕ) : ℝ) ^ a ↔
      ∃ u : Matrix (Fin n) (Fin n) ℂ, ((ι.prime : ℕ) : ℝ) ^ (-a) ≤ ‖ι.iso u.det‖ ∧
        ∀ i, ∑ k, u i k • w k ∈ L.lattice ξ ι := by
  sorry

/-- 量としての指数。一次独立な族にだけ使う（そうでなければ値に意味は無い：logb p 0 = 0）。 -/
noncomputable def index (F : Frame L ξ ι) {n : ℕ} (y : Fin n → V) : ℝ :=
  Real.logb (ι.prime : ℕ) (pluckerNorm F (L.lift ξ ∘ y))

/-- いまの述語（全部のひねりの共通部分）から、ひねりごとの量の評価が出る。一次独立は要らない。 -/
theorem pluckerNorm_le_of_signedIndexAtLe (F : Frame L ξ ι) (hξ : L.IsAllowed ι.prime ξ)
    {n : ℕ} {y : Fin n → V} {a : ℝ} (hy : L.SignedIndexAtLe ι y a) :
    pluckerNorm F (L.lift ξ ∘ y) ≤ ((ι.prime : ℕ) : ℝ) ^ a := by
  -- hy から u を取り、`mem_integralVectors` で Θ_ξ(u y) ∈ lattice ξ ι、`le_of_matrix`。
  sorry

/-- グラム行列式の不等式（積公式の補題の段 3 の量の形）。
‖ι(|γ|^{2n'} det Gram(Θ_ξ(y ⊔ z)))‖ ≤ pluckerNorm_ι(Θ_ξ y) * pluckerNorm_ῑ(Θ_ξ y)。
`Fbar` は ῑ = ι.conj での枠。y 一次独立、Θ_ξ 単射を使う（`exists_matrix`）。 -/
theorem norm_det_gram_le {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {L : TwistedLattice V T} {ξ : T} {ι : PrimePadicIso}
    (F : Frame L ξ ι) (Fbar : Frame L ξ ι.conj) (hξ : L.IsAllowed ι.prime ξ)
    (h_inj : Function.Injective (L.lift ξ)) {n n' : ℕ} {y : Fin n → V} {z : Fin n' → V}
    (hy : LinearIndependent ℂ y) {γ : ℂ}
    (hz : ∀ i, γ • L.lift ξ (z i) ∈ L.lattice ξ ι)
    (hz' : ∀ i, γ • L.lift ξ (z i) ∈ L.lattice ξ ι.conj) :
    ‖ι.iso (((‖γ‖ : ℂ) ^ 2) ^ n' * (gram ℂ (L.lift ξ ∘ Sum.elim y z)).det)‖ ≤
      pluckerNorm F (L.lift ξ ∘ y) * pluckerNorm Fbar (L.lift ξ ∘ y) := by
  -- `exists_matrix` で u（ι）、u'（ῑ）を取り、`norm_pow_mul_det_gram_le_of_complex_matrix` の
  -- 証明と同じ計算（a を二つに分けた形）。
  sorry

/-!
## 積公式の補題の仮定の案

いまの仮定
    (he : ∀ ι, L.SignedIndexAtLe ι y (e ι.prime))
を、次に替える（θ ι は ι ごとに選んだひねり。枠は ι と ῑ の両方で要る）：

    (F : ∀ ι μ, Frame L (θ ι) μ)      -- 使うのは μ = ι と μ = ι.conj だけ
    (he : ∀ ι, pluckerNorm (F ι ι) (L.lift (θ ι) ∘ y) ≤ (ι.prime : ℝ) ^ e ι.prime)
    (he' : ∀ ι, pluckerNorm (F ι ι.conj) (L.lift (θ ι) ∘ y) ≤ (ι.prime : ℝ) ^ e ι.prime)

注意：he' は「ῑ での、ι のひねり θ ι についての量」。「ῑ での、ῑ のひねり θ ῑ」ではない。
証明の `h_local` は `norm_det_gram_le` の一行になり、残り（h_factor、hY、h_ne、h_conj、h_total）は
そのまま。`h_indep`（y ⊔ z 一次独立）から y の一次独立、`h_inj` から Θ_ξ y の一次独立が出る。

## 定理 A(b) の出口の案（目標の格子）
-/

end New.IndexDraft

namespace New.Data.IndexDraft

open New.IndexDraft Finset

variable {P : Parameters} (D : Data P)

/-- 目標の格子の枠。p ∤ q_ϑ でなくても定義できる（安定化群はどの ϑ でも自明）。 -/
noncomputable def targetFrame (ϑ : D.MFoldTwist) (ι : PrimePadicIso) :
    Frame D.targetLattice ϑ ι :=
  sorry

/-- 定理 A(b)、量の形。いまの定理の系。一次独立は仮定しない。
y が一次独立で Θ_ϑ が単射なら、`index (targetFrame ϑ ι) y ≤ #t * colen_p - n * g_p` と同じ。 -/
theorem pluckerNorm_projectedPoincare_le {scale : ℂˣ} {g₀ : GInf D.E (D.signsY 0)}
    {t₀ : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ} (h_scale : IsSeesawScale t₀ g₀ scale)
    (ι : PrimePadicIso) (t : Finset D.chosenGL) {n : ℕ} {y : Fin n → D.TargetForm}
    (hy : ∀ i, ∃ s ∈ t,
      y i ∈ D.projectedPoincareAt g₀ t₀ scale s '' (D.integralRamifiedAt ι : Set _))
    (ϑ : D.MFoldTwist) (hϑ : Nat.Coprime ι.prime ϑ.normQ) :
    pluckerNorm (targetFrame D ϑ ι) (D.Θ ϑ ∘ y) ≤
      ((ι.prime : ℕ) : ℝ) ^
        ((#t : ℝ) * D.localSourceColengthExponent ι.prime - n * (D.gainExponent ι.prime : ℝ)) :=
  pluckerNorm_le_of_signedIndexAtLe _ hϑ (D.signedIndexAtLe_projectedPoincare h_scale ι t hy)

end New.Data.IndexDraft
