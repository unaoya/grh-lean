/-
案（調査 2）：ひねり一つ分の指数を、量として定義する。

  ind_{ι,ξ}(y) := log_p  max_I ‖ι (det (c (Θ_ξ y_i)_j)_{i, j ∈ I})‖

c は、整な格子 Λ_{ξ,ι} を切り出す座標（Λ = {φ | c φ の成分がすべて ι で整}）、I は座標の n 個組。
つまり「Θ_ξ y の座標の行列の、n 次の小行列式の、ι での絶対値の最大」。行列の存在を含まない式。

* コンパイルしていない。名前・引数の順・`Fin n ↪ J` の扱いなどは確かめていない。材料。
* 依存する既存の宣言（grh-snapshot）：
  - `New.PrimePadicIso`、`PrimePadicIso.integers`、`PrimePadicIso.conj`
      （New/Lattice/TwistedLatticeIndex.lean:23-34。`PrimePadicIso` の定義は Heights の側）
  - `New.TwistedLattice`、`.lattice`、`.lift`、`.IsAllowed`、`.norm_inner_le_one`、
    `.SignedIndexAtLe`（同 :86、:140）
  - `New.TwistedLattice.norm_pow_mul_det_gram_le_of_complex_matrix`
      （New/Lattice/TwistedLattice.lean:179）。行列 u、u' を受け取る形。これはそのまま使う。
  - `New.TwistedLattice.covolume_add_index_nonneg_of_signedIndexAtLe`（同 :231）
  - `New.Data.signedIndexAtLe_projectedPoincare`（New/UpperBound/ProjectedPoincareIndex.lean:110）
  - `New.Data.targetLattice`（New/ThetaLift/TargetLattice.lean:53）
  - 座標：IntegralFormCoordinates.lean の `repCoord`、`mem_integralForm_iff_repCoord`（案）
  - Mathlib：`Matrix.det_mul`、`Matrix.cramer`、`Matrix.mulVec_cramer`、`Matrix.submatrix_mul`
* `sorry` の所と理由：
  - `minorNorm_mul`：小行列式の計算だけ（(uG) の列 I の部分 = u * (G の列 I の部分)。両方とも
    正方なので `det_mul`。コーシー・ビネは要らない）。書いていない。
  - `exists_det_mul_minorNorm_eq_one`：最大の小行列式を与える I を取り、u = (G_I)⁻¹。
    u G の成分は、クラメルの公式で（小行列式）/（最大の小行列式）なので整。書いていない。
  - 残りは、この二つからの帰結。書いていない。

## 仮定と、well-defined であること

* 範囲：一次独立な有限の族 y（`Fin n → V`）と、単射な Θ_ξ。この時 minorNorm ≠ 0 で、
  ind は実数。一次独立でない族では minorNorm = 0（`Real.logb p 0 = 0` は意味のない値）。
  だから、主な量は乗法的な `indexNorm`（ℝ≥0 の元）にして、`ind` はその対数とする。
  `indexNorm` は、どんな族にも定義されていて、補題 1・2（下）は一次独立を仮定しない。
* 座標の取り方によらない：`indexNorm` は、座標 c を使って定義するが、
  `indexNorm ≠ 0` の時
     (indexNorm)⁻¹ = max {‖ι (det u)‖ | u ∈ M_n(ℂ)、∀ i、∑ u_ik • Θ_ξ y_k ∈ Λ}
  が成り立つ（`le` は補題 1、等号を与える u は補題 2）。右辺は Λ と y だけで決まり、c を含まない。
  代表系の取り方、Λ の基底の取り方によらないことは、ここから出る。
* 有限生成でない時：この定義は、Λ が「単射な座標で切り出される」（Λ = c⁻¹(𝒪^J)）ことを
  仮定する。この時 Λ は自由な格子 𝒪^J と部分空間の共通部分で、主張 B により有限階数の自由加群。
  無限個の格子の共通部分 𝒯_ι = `integralVectors` には、この形の座標があるとは限らないので、
  定義しない（ひねり ξ ごとに定義する）。
* 値：‖ι ·‖ の値は p^ℚ ∪ {0} に入るので、ind は有理数。Lean では実数として持てば足りる。
-/
import New.Lattice.TwistedLattice

noncomputable section

namespace New

open Matrix Finset NNReal

/-! ### 行列の、小行列式の最大 -/

variable (ι : PrimePadicIso) {n : ℕ} {J : Type*} [Fintype J] [DecidableEq J]

/-- n × J の行列 G の、n 次の小行列式の、ι での絶対値の最大。n > #J なら 0。 -/
def minorNorm (G : Matrix (Fin n) J ℂ) : ℝ≥0 :=
  (univ : Finset (Fin n ↪ J)).sup fun e ↦ ‖ι.iso (G.submatrix id e).det‖₊

/-- 補題 1 の元：左から正方行列を掛けると、行列式の絶対値だけ変わる。 -/
lemma minorNorm_mul (u : Matrix (Fin n) (Fin n) ℂ) (G : Matrix (Fin n) J ℂ) :
    minorNorm ι (u * G) = ‖ι.iso u.det‖₊ * minorNorm ι G := by
  -- (u * G).submatrix id e = u * G.submatrix id e、`det_mul`、`NNReal.mul_finset_sup`
  sorry

/-- 成分がすべて ι で整なら、小行列式も整。 -/
lemma minorNorm_le_one {G : Matrix (Fin n) J ℂ} (hG : ∀ i j, ‖ι.iso (G i j)‖ ≤ 1) :
    minorNorm ι G ≤ 1 := by
  -- 行列式は成分の多項式（整数係数）。𝒪_ι は部分環。
  sorry

/-- 補題 1：u G の成分が整なら ‖ι det u‖ · minorNorm G ≤ 1。一次独立は要らない。 -/
lemma norm_det_mul_minorNorm_le_one {u : Matrix (Fin n) (Fin n) ℂ} {G : Matrix (Fin n) J ℂ}
    (h : ∀ i j, ‖ι.iso ((u * G) i j)‖ ≤ 1) : ‖ι.iso u.det‖₊ * minorNorm ι G ≤ 1 :=
  (minorNorm_mul ι u G).symm.trans_le (minorNorm_le_one ι h)

/-- 補題 2：minorNorm G ≠ 0 なら、等号を与える u がある（最小値は実現される）。
u は、最大の小行列式を与える列の組 e についての (G_e)⁻¹。 -/
lemma exists_det_mul_minorNorm_eq_one {G : Matrix (Fin n) J ℂ} (hG : minorNorm ι G ≠ 0) :
    ∃ u : Matrix (Fin n) (Fin n) ℂ,
      ‖ι.iso u.det‖₊ * minorNorm ι G = 1 ∧ ∀ i j, ‖ι.iso ((u * G) i j)‖ ≤ 1 := by
  -- e を最大を与えるものに取る（`Finset.exists_mem_eq_sup`。hG から univ は空でない）。
  -- A := G.submatrix id e、det A ≠ 0。u := A⁻¹。det u = (det A)⁻¹。
  -- (u * G) i j = (A.cramer (G の列 j)) i / det A
  --            = det (A の列 i を G の列 j に替えたもの) / det A。
  -- 分子は、G の別の n 次の小行列式（符号を除く）か 0。最大性から、比の絶対値は 1 以下。
  sorry

/-- minorNorm G ≠ 0 ⟺ G の行が一次独立。 -/
lemma minorNorm_ne_zero_iff {G : Matrix (Fin n) J ℂ} :
    minorNorm ι G ≠ 0 ↔ LinearIndependent ℂ G.row := by
  -- 階数 n ⟺ 0 でない n 次の小行列式がある。Lib に同じ形の補題があるかは、確かめていない。
  sorry

/-! ### 座標つきの格子と、族の指数 -/

/-- ℂ 上の空間 W の中の 𝒪_ι 加群 Λ を切り出す座標：単射で、Λ ⟺ 座標がすべて整。 -/
structure LatticeCoord {W : Type*} [AddCommGroup W] [Module ℂ W]
    (Λ : Submodule ι.integers W) where
  /-- 座標の添字 -/
  Index : Type
  [fintype : Fintype Index]
  [decEq : DecidableEq Index]
  /-- 座標 -/
  coord : W →ₗ[ℂ] Index → ℂ
  injective : Function.Injective coord
  mem_iff (φ : W) : φ ∈ Λ ↔ ∀ j, ‖ι.iso (coord φ j)‖ ≤ 1

attribute [instance] LatticeCoord.fintype LatticeCoord.decEq

variable {ι} {W : Type*} [AddCommGroup W] [Module ℂ W] {Λ : Submodule ι.integers W}

/-- 族 w の、格子 Λ についての指数（乗法的な形）。 -/
def LatticeCoord.indexNorm (c : LatticeCoord ι Λ) (w : Fin n → W) : ℝ≥0 :=
  minorNorm ι (of fun i j ↦ c.coord (w i) j)

/-- 補題 1（格子の形）：u w ⊂ Λ なら ‖ι det u‖ · indexNorm w ≤ 1。 -/
lemma LatticeCoord.norm_det_mul_indexNorm_le_one (c : LatticeCoord ι Λ) {w : Fin n → W}
    {u : Matrix (Fin n) (Fin n) ℂ} (hu : ∀ i, ∑ k, u i k • w k ∈ Λ) :
    ‖ι.iso u.det‖₊ * c.indexNorm w ≤ 1 := by
  -- `c.mem_iff` と、c.coord の線形性：(u * G) i j = c.coord (∑ k, u i k • w k) j
  sorry

/-- 補題 2（格子の形）：w が一次独立なら、等号を与える u がある。 -/
lemma LatticeCoord.exists_matrix (c : LatticeCoord ι Λ) {w : Fin n → W}
    (hw : LinearIndependent ℂ w) :
    ∃ u : Matrix (Fin n) (Fin n) ℂ,
      ‖ι.iso u.det‖₊ * c.indexNorm w = 1 ∧ ∀ i, ∑ k, u i k • w k ∈ Λ := by
  -- c.injective から座標の行も一次独立。`minorNorm_ne_zero_iff`、
  -- `exists_det_mul_minorNorm_eq_one`。
  sorry

/-- 座標によらない：二つの座標が同じ Λ を切り出すなら、一次独立な族の指数は等しい。 -/
lemma LatticeCoord.indexNorm_eq (c c' : LatticeCoord ι Λ) {w : Fin n → W}
    (hw : LinearIndependent ℂ w) : c.indexNorm w = c'.indexNorm w := by
  -- 補題 2 を c に、補題 1 を c' に（とその逆）。両方 ≠ 0 なので、逆数を比べる。
  sorry

/-- 述語との関係：w が一次独立なら、
「行列 u があって p^(-a) ≤ ‖ι det u‖、u w ⊂ Λ」⟺ indexNorm w ≤ p^a。 -/
lemma LatticeCoord.exists_matrix_iff_indexNorm_le (c : LatticeCoord ι Λ) {w : Fin n → W}
    (hw : LinearIndependent ℂ w) (a : ℝ) :
    (∃ u : Matrix (Fin n) (Fin n) ℂ, ((ι.prime : ℕ) : ℝ) ^ (-a) ≤ ‖ι.iso u.det‖ ∧
        ∀ i, ∑ k, u i k • w k ∈ Λ) ↔
      (c.indexNorm w : ℝ) ≤ ((ι.prime : ℕ) : ℝ) ^ a := by
  -- ⇒ は補題 1（一次独立は要らない）。⇐ は補題 2。
  sorry

/-! ### ひねった格子への当てはめ -/

namespace TwistedLattice

variable {V T : Type} [AddCommGroup V] [Module ℂ V] [One T] (L : TwistedLattice V T)

/-- 座標つきのひねった格子：どの ξ、ι でも、`L.lattice ξ ι` を切り出す座標がある。
`TwistedLattice` の構造体にフィールドとして足す案もある（足すと、`targetLattice` の定義で
p ごとに整な代表を選ぶことになる）。ここでは、別の構造体として外に置く。 -/
structure Coords where
  coords (ξ : T) (ι : PrimePadicIso) : LatticeCoord ι (L.lattice ξ ι)

variable {L} (C : L.Coords)

/-- ひねり ξ、素点 ι での、族 y の指数（乗法的な形）。 -/
def Coords.indexNorm (ι : PrimePadicIso) (ξ : T) (y : Fin n → V) : ℝ≥0 :=
  (C.coords ξ ι).indexNorm (L.lift ξ ∘ y)

/-- ひねり ξ、素点 ι での、族 y の（符号つきの）指数。y が一次独立で Θ_ξ が単射の時に意味を持つ。
= min {v_p(ι det u) | u y が ξ について ι で整}。 -/
def Coords.ind (ι : PrimePadicIso) (ξ : T) (y : Fin n → V) : ℝ :=
  Real.logb (ι.prime : ℕ) (C.indexNorm ι ξ y)

/-- 定理 A(b) の出口を量に直す橋：いまの述語から、許されるすべてのひねりで、量の評価が出る。
一次独立は要らない（補題 1 だけ）。 -/
lemma SignedIndexAtLe.indexNorm_le {ι : PrimePadicIso} {y : Fin n → V} {a : ℝ}
    (hy : L.SignedIndexAtLe ι y a) {ξ : T} (hξ : L.IsAllowed ι.prime ξ) :
    (C.indexNorm ι ξ y : ℝ) ≤ ((ι.prime : ℕ) : ℝ) ^ a := by
  -- u を取り出す。`mem_integralVectors` で Θ_ξ (∑ u_ik • y_k) ∈ L.lattice ξ ι。
  -- `norm_det_mul_indexNorm_le_one` と p^(-a) ≤ ‖ι det u‖。
  sorry

/-- 積公式の補題の、量で述べた版。仮定 `he` だけが違う。
注意：ῑ の側も、ι に合わせて選んだひねり θ ι で測る（θ ῑ ではない）。 -/
theorem covolume_add_index_nonneg_of_indexNorm_le
    {V T : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V] [One T]
    {L : TwistedLattice V T} (C : L.Coords) {n n' : ℕ} {y : Fin n → V} {z : Fin n' → V}
    (h_inj : ∀ ξ : T, Function.Injective (L.lift ξ))
    (h_indep : LinearIndependent ℂ (Sum.elim y z)) (h_card : Module.finrank ℂ V = n + n')
    {θ : PrimePadicIso → T} (hθ : ∀ ι : PrimePadicIso, L.IsAllowed ι.prime (θ ι))
    {c δ b_volume b_short b_denom : ℝ} (hc : L.CovolumeLe y c)
    {e : ℕ → ℝ} (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    -- ここが替わる：
    (he : ∀ ι : PrimePadicIso,
      (C.indexNorm ι (θ ι) y : ℝ) ≤ ((ι.prime : ℕ) : ℝ) ^ e ι.prime ∧
      (C.indexNorm ι.conj (θ ι) y : ℝ) ≤ ((ι.prime : ℕ) : ℝ) ^ e ι.prime)
    (h_sum : ∀ U : Finset ℕ, (∀ p ∈ U, p.Prime) → S ⊆ U → ∑ p ∈ U, e p * Real.log p ≤ δ)
    {γ : T → ℂ} (hγ_ne : ∀ ξ : T, γ ξ ≠ 0)
    (hz_int : ∀ (i : Fin n') (ι : PrimePadicIso) (ξ : T), L.IsAllowed ι.prime ξ →
      γ ξ • L.lift ξ (z i) ∈ L.lattice ξ ι)
    (hz_short : ∀ (i : Fin n') (σ : ℂ ≃+* ℂ), L.normSqAt (z i) σ ≤ Real.exp b_short)
    (hγ : HeightLe b_denom fun ι : PrimePadicIso ↦ ((‖γ (θ ι)‖ : ℂ) ^ 2)⁻¹)
    (hZ : HeightLe b_volume fun ι : PrimePadicIso ↦ L.volume 1 / L.volume (θ ι)) :
    0 ≤ c + 2 * δ + n' * (b_short + b_denom) + b_volume := by
  -- いまの証明（TwistedLattice.lean:247-286）と同じ。替わるのは `h_local` の最初の二行だけ：
  --   y は一次独立（h_indep の左半分）、Θ_{θ ι} は単射なので、Θ_{θ ι} ∘ y は一次独立。
  --   `LatticeCoord.exists_matrix_iff_indexNorm_le` の ⇐ で、he ι の二つから u、u' を取り出す。
  --   得られるのは、はじめから「Θ_{θ ι} (u y) ∈ L.lattice (θ ι) ι」の形（`h_int` の段が要らない）。
  --   あとは `norm_pow_mul_det_gram_le_of_complex_matrix` に渡す。そこから先は一字も変わらない。
  sorry

end TwistedLattice

/-! ### 定理 A(b) の出口（量の形）

```
theorem indexNorm_projectedPoincare_le (ι : PrimePadicIso) (t : Finset D.chosenGL)
    {n : ℕ} {y : Fin n → D.TargetForm}
    (hy : ∀ i, ∃ s ∈ t, y i ∈ D.projectedPoincareAt g₀ t₀ scale s '' (D.integralRamifiedAt ι : Set _))
    (ϑ : D.MFoldTwist) (hϑ : Nat.Coprime ι.prime ϑ.normQ) :
    (D.targetCoords.indexNorm ι ϑ y : ℝ) ≤
      (ι.prime : ℝ) ^ (#t * D.localSourceColengthExponent ι.prime - n * (D.gainExponent ι.prime : ℝ)) :=
  (D.signedIndexAtLe_projectedPoincare h_scale ι t hy).indexNorm_le D.targetCoords hϑ
```

`D.targetCoords : D.targetLattice.Coords` は、IntegralFormCoordinates.lean の `repCoord` と
`mem_integralForm_iff_repCoord`、`exists_reps_integralAbove` から作る（ϑ と p ごとに、p の上で
整な代表系を選ぶ）。いまの定理は、そのまま残る。途中の段（`indexAtLe_of_colengthDvd`、
`indexAtLe_card_mul`、`signedIndexAtLe_of_zpow_smul`）は、述語のまま。
-/

end New
