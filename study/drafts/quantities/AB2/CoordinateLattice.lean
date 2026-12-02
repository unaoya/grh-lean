/-
案（量への書き換え、定理 A・B の側、調査 2）：座標で切り出した加群と、族の指数、余長。

「座標」`c : W →ₗ[ℂ] (J → ℂ)`（単射でなくてよい）について
  Λ_c := {φ | c φ の成分が全部 𝒪_ι}                 （𝒪_ι 加群。ker c を含む）
  N_c(w) := minorNorm (c ∘ w)      ＝「族 w の、Λ_c についての符号つきの指数」の乗法的な形
  ν_c(w) := allMinorNorm (c ∘ w)   ＝「族 w の、Λ_c についての（整な行列での）指数」
  κ(M, c) := sup {N_c(φ) : n、φ ∈ Mⁿ}  ＝「Λ_c の、M の中での余長」の乗法的な形（ℝ≥0∞ の元）

述語との関係（下の橋の補題）。どれも、M に有限生成も自由も仮定しない。要るのは N の側の座標だけ。
  (∃ u ∈ M_n(ℂ)、p^(-a) ≤ ‖det u‖、u w ⊂ Λ_c)      ⟺  N_c(w) ≤ p^a      （c ∘ w が一次独立の時）
  (∃ u ∈ M_n(𝒪_ι)、p^(-a) ≤ ‖det u‖、u w ⊂ Λ_c)    ⟺  ν_c(w) ≤ p^a      （いつでも）
  `ColengthDvd M Λ_c z`                              ⟺  κ(M, c) ≤ ‖z‖⁻¹   （いつでも）

* コンパイルしていない。
* 依存：MinorNorm.lean（案）、`New.ColengthDvd`（New/Lattice/Colength.lean:39）、
  `PrimePadicIso.integers`（New/Lattice/TwistedLatticeIndex.lean:34）。
* `sorry` の所：橋の補題の中の、`𝒪_ι` の元と `‖ι.iso ·‖ ≤ 1` の読み替え、行列と和の書き換え。
  数学は MinorNorm.lean の二つの実現の補題（クラメル）と、易しい向きだけ。

## 仮定と、well-defined であること
* `Coordinates` は単射を仮定しない。だから、線形写像による引き戻し（`comap`）、部分空間への制限、
  有限個の座標系の合併（共通部分の格子）が、そのまま座標系になる。主張 B（付値環の上で、有限生成で
  ねじれが無ければ自由）は、この道では一度も要らない。
* 同じ加群 Λ を切り出す二つの座標系 c、c' では N_c = N_{c'}、ν_c = ν_{c'}（`indexNorm_congr`）。
  右辺の「行列の行列式の最大」が Λ と w だけで決まるから。
* `κ(M, c)` は sup で、M が有限生成でなければ ∞ になりうる（定義はされる）。M が基底 b を持てば
  `κ(M, c) = ν_c(b)`（有限の最大。`colengthNorm_eq_allMinorNorm_basis`、コーシー・ビネ）。
* 像の形の加群（`A 𝒪^d + a 𝒪^d` など）は、そのままでは座標系でない。階数が全部なら、生成元の行列の
  「最大の小行列式を与える列」`B` が基底になり（クラメル）、座標は `B⁻¹`（TruncatedColength.lean）。
* 無限個の座標（全部のひねりの共通部分 𝒯_ι）：`J` を無限にすると sup が実現されるとは限らない。
  易しい向き（述語 ⇒ 量 ≤）は成り立つ。逆は「量 < p^a ⇒ 述語」（ε だけ損をする）。使わない。
-/
import New.Lattice.Colength
import New.Lattice.TwistedLatticeIndex
-- import MinorNorm（案）

noncomputable section

namespace New

open Matrix Finset NNReal ENNReal

/-- `W` の座標系（有限個の線形形式）。単射は仮定しない。 -/
structure Coordinates (W : Type*) [AddCommGroup W] [Module ℂ W] where
  /-- 座標の添字 -/
  Index : Type
  [fintype : Fintype Index]
  [decEq : DecidableEq Index]
  /-- 座標 -/
  coord : W →ₗ[ℂ] Index → ℂ

attribute [instance] Coordinates.fintype Coordinates.decEq

namespace Coordinates

variable {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
variable (c : Coordinates W) (ι : PrimePadicIso)

/-- 座標が全部 `ι` で整なベクトルの加群。 -/
def lattice : Submodule ι.integers W where
  carrier := {φ | ∀ j, ‖ι.iso (c.coord φ j)‖ ≤ 1}
  add_mem' := by
    -- 超距離不等式
    sorry
  zero_mem' := by simp
  smul_mem' := by
    -- `a ∈ 𝒪_ι` は `‖ι.iso a‖ ≤ 1`（`PrimePadicIso.norm_place`）
    sorry

/-- 線形写像による引き戻し。`(c.comap f).lattice = f⁻¹ (c.lattice)`。 -/
def comap (c : Coordinates W') (f : W →ₗ[ℂ] W') : Coordinates W where
  Index := c.Index
  coord := c.coord ∘ₗ f

/-- 対角行列での取り替え：`j` 番目の座標を `δ j` 倍する。 -/
def scale (δ : c.Index → ℂ) : Coordinates W where
  Index := c.Index
  coord := (LinearMap.pi fun j ↦ δ j • LinearMap.proj j) ∘ₗ c.coord

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- 族 `w` の座標の行列（行が族の元）。 -/
def matrix (w : S → W) : Matrix S c.Index ℂ := of fun i j ↦ c.coord (w i) j

/-- 族 `w` の、`c.lattice ι` についての符号つきの指数（乗法的な形）。 -/
def indexNorm (w : S → W) : ℝ≥0 := minorNorm ι (c.matrix w)

/-- 族 `w` の、`c.lattice ι` についての、整な行列での指数（乗法的な形）。`1` 以上。 -/
def integralIndexNorm (w : S → W) : ℝ≥0 := allMinorNorm ι (c.matrix w)

/-- `c.lattice ι` の、`M` の中での余長（乗法的な形）：`M` の元の有限の族の指数の上限。 -/
def colengthNorm (M : Submodule ι.integers W) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (φ : Fin n → M), (c.indexNorm ι fun i ↦ (φ i : W) : ℝ≥0∞)

variable {c ι}

lemma matrix_sum_smul (u : Matrix S S ℂ) (w : S → W) :
    c.matrix (fun i ↦ ∑ k, u i k • w k) = u * c.matrix w := by
  ext i j; simp [matrix, Matrix.mul_apply]

/-! ### 行列との行き来（橋） -/

/-- 易しい向き：`u w ⊂ Λ_c` なら `‖det u‖ · N_c(w) ≤ 1`。 -/
lemma nnnorm_det_mul_indexNorm_le_one {w : S → W} {u : Matrix S S ℂ}
    (hu : ∀ i, ∑ k, u i k • w k ∈ c.lattice ι) : ‖ι.iso u.det‖₊ * c.indexNorm ι w ≤ 1 := by
  refine nnnorm_det_mul_minorNorm_le_one fun i j ↦ ?_
  simpa [← matrix_sum_smul, matrix] using hu i j

/-- 実現：`N_c(w) ≠ 0` なら、`u w ⊂ Λ_c`、`‖det u‖ · N_c(w) = 1` の `u` がある。 -/
lemma exists_matrix {w : S → W} (hw : c.indexNorm ι w ≠ 0) :
    ∃ u : Matrix S S ℂ, ‖ι.iso u.det‖₊ * c.indexNorm ι w = 1 ∧
      ∀ i, ∑ k, u i k • w k ∈ c.lattice ι := by
  obtain ⟨u, hu_det, hu⟩ := exists_mul_integral hw
  exact ⟨u, hu_det, fun i j ↦ by simpa [← matrix_sum_smul, matrix] using hu i j⟩

/-- 整な行列での実現（仮定なし）。 -/
lemma exists_integral_matrix (w : S → W) :
    ∃ u : Matrix S S ι.integers, ‖ι.iso (u.det : ℂ)‖₊ * c.integralIndexNorm ι w = 1 ∧
      ∀ i, ∑ k, u i k • w k ∈ c.lattice ι := by
  obtain ⟨u, hu_int, hu, hu_det⟩ := exists_integral_mul_integral (ι := ι) (c.matrix w)
  -- `u` の成分を `ι.integers` の元に持ち上げる（`hu_int`）。行列式は `ι.integers.subtype.map_det`。
  sorry

/-- 同じ加群を切り出す座標系では、指数は同じ。 -/
lemma indexNorm_congr {c' : Coordinates W} (h : c.lattice ι = c'.lattice ι) (w : S → W) :
    c.indexNorm ι w = c'.indexNorm ι w := by
  -- 両方 0 でない時：`exists_matrix` を一方に、`nnnorm_det_mul_indexNorm_le_one` をもう一方に。
  -- 一方が 0 の時：`c ∘ w` が従属 ⟹ ある結合 ψ ≠ 0 で `ℂ ψ ⊂ ker c ⊂ Λ_c = Λ_{c'}` ⟹ `c' ψ = 0`
  -- （`𝒪_ι^J` は 0 でない ℂ 部分空間を含まない）⟹ `c' ∘ w` も従属。
  sorry

/-- **送る。** `f` が `Λ_c ∩ U` を `Λ_{c'}` に写すなら、`U` の中の族について
`N_{c'}(f w) ≤ N_c(w)`。定理 A(b) の「元についての主張 (i)」を、指数の不等式に読み替える所。
`U` は ℂ 部分空間（分岐する源の形式）。部分空間と格子の共通部分の基底は取らない。 -/
lemma indexNorm_map_le {c' : Coordinates W'} (f : W →ₗ[ℂ] W') (U : Submodule ℂ W)
    (hf : ∀ φ ∈ U, φ ∈ c.lattice ι → f φ ∈ c'.lattice ι) {w : S → W} (hw : ∀ i, w i ∈ U) :
    c'.indexNorm ι (f ∘ w) ≤ c.indexNorm ι w := by
  by_cases h0 : c.indexNorm ι w = 0
  · -- `c ∘ w` が従属 ⟹ `c' ∘ f ∘ w` も従属（`indexNorm_congr` の注釈と同じ議論を `U` の中で）
    sorry
  obtain ⟨u, hu_det, hu⟩ := exists_matrix h0
  have h_int : ∀ i, ∑ k, u i k • (f ∘ w) k ∈ c'.lattice ι := fun i ↦ by
    have hU : ∑ k, u i k • w k ∈ U := U.sum_mem fun k _ ↦ U.smul_mem _ (hw k)
    simpa using hf _ hU (hu i)
  have := nnnorm_det_mul_indexNorm_le_one h_int
  -- `‖det u‖ = (N_c(w))⁻¹` を入れる
  sorry

/-- 同じことの、整な行列の版（`ν`）。場合分けが要らない。 -/
lemma integralIndexNorm_map_le {c' : Coordinates W'} (f : W →ₗ[ℂ] W') (U : Submodule ℂ W)
    (hf : ∀ φ ∈ U, φ ∈ c.lattice ι → f φ ∈ c'.lattice ι) {w : S → W} (hw : ∀ i, w i ∈ U) :
    c'.integralIndexNorm ι (f ∘ w) ≤ c.integralIndexNorm ι w := by
  obtain ⟨u, hu_det, hu⟩ := exists_integral_matrix (c := c) (ι := ι) w
  -- `u (f w) = f (u w) ⊂ Λ_{c'}`、`u` は整。`nnnorm_det_mul_allMinorNorm_le_one`。
  sorry

/-- ブロック：`N_c(w ⊔ w') ≤ N_c(w) · N_c(w')`。 -/
lemma indexNorm_sumElim_le {S' : Type*} [Fintype S'] [DecidableEq S'] (w : S → W) (w' : S' → W) :
    c.indexNorm ι (Sum.elim w w') ≤ c.indexNorm ι w * c.indexNorm ι w' := by
  -- `c.matrix (Sum.elim w w') = fromRows (c.matrix w) (c.matrix w')`、`minorNorm_fromRows_le`
  sorry

/-- スカラー倍：`N_c(λ w) = ‖λ‖^n N_c(w)`。 -/
lemma indexNorm_smul (a : ℂ) (w : S → W) :
    c.indexNorm ι (fun i ↦ a • w i) = ‖ι.iso a‖₊ ^ Fintype.card S * c.indexNorm ι w := by
  -- `minorNorm_smul`
  sorry

/-- 対角での座標の取り替え：`N_{δ c}(w) ≤ (∏ ‖δ_j‖) · N_c(w)`（`‖δ_j‖ ≥ 1`）。 -/
lemma indexNorm_scale_le {δ : c.Index → ℂ} (hδ : ∀ j, 1 ≤ ‖ι.iso (δ j)‖) (w : S → W) :
    (c.scale δ).indexNorm ι w ≤ (∏ j, ‖ι.iso (δ j)‖₊) * c.indexNorm ι w := by
  -- `(c.scale δ).matrix w = c.matrix w * diagonal δ`、`minorNorm_mul_diagonal_le`
  sorry

/-! ### 余長 -/

/-- 余長の定義から：`M` の中の族の指数は、余長以下。 -/
lemma indexNorm_le_colengthNorm {M : Submodule ι.integers W} {n : ℕ} {φ : Fin n → W}
    (hφ : ∀ i, φ i ∈ M) : (c.indexNorm ι φ : ℝ≥0∞) ≤ c.colengthNorm ι M :=
  le_iSup₂_of_le n (fun i ↦ ⟨φ i, hφ i⟩) le_rfl

/-- `ν` でも同じ：`ν_c(φ)` は、`φ` の部分族の `N_c` の最大だから。 -/
lemma integralIndexNorm_le_colengthNorm {M : Submodule ι.integers W} {n : ℕ} {φ : Fin n → W}
    (hφ : ∀ i, φ i ∈ M) : (c.integralIndexNorm ι φ : ℝ≥0∞) ≤ c.colengthNorm ι M := by
  -- `[1 | C]` の小行列式は、`C` の、行の部分集合についての小行列式（符号を除く）。
  -- 部分族も `M` の中の族。大きさ 0 の族は 1 を与える。
  sorry

/-- **橋：余長の述語は、量の不等式。** `M` に仮定は無い。
⇒：`m φ ⊂ Λ_c`、`det m ∣ z` から `N_c(φ) ≤ ‖det m‖⁻¹ ≤ ‖z‖⁻¹`（易しい向き）。
⇐：`exists_integral_matrix` の `u` は `‖det u‖ = ν_c(φ)⁻¹ ≥ ‖z‖`。付値環では、これは `det u ∣ z`。 -/
theorem colengthDvd_iff_colengthNorm_le {M : Submodule ι.integers W} {z : ι.integers}
    (hz : z ≠ 0) :
    ColengthDvd M (c.lattice ι) z ↔ c.colengthNorm ι M ≤ (‖ι.iso (z : ℂ)‖₊ : ℝ≥0∞)⁻¹ := by
  sorry

/-- `M` が基底 `b` を持てば、余長は有限の最大：基底の座標の行列の、すべての小行列式の最大。
（`φ = X b`、`X` は成分が整。`(X C_b)` の小行列式は、コーシー・ビネで `C_b` の小行列式の整な結合。） -/
theorem colengthNorm_eq_integralIndexNorm_basis {M : Submodule ι.integers W}
    (b : S → W) (hb : Submodule.span ι.integers (Set.range b) = M) :
    c.colengthNorm ι M = c.integralIndexNorm ι b := by
  sorry

/-- 鎖：`κ(M, c'') ≤ κ(M, c') · κ(Λ_{c'}, c'')`。`ColengthDvd.trans` に当たる。
証明は今と同じ（`M` の族を `exists_integral_matrix` で `Λ_{c'}` へ運び、運んだ族に定義を当てる）。 -/
theorem colengthNorm_trans {c' c'' : Coordinates W} (M : Submodule ι.integers W) :
    c''.colengthNorm ι M ≤ c'.colengthNorm ι M * c''.colengthNorm ι (c'.lattice ι) := by
  sorry

/-- 引き戻し：`ColengthDvd.comap` に当たる。`f(M') ⊂ M` なら
`κ(M', c ∘ f) ≤ κ(M, c)`。座標の方は定義から等しい（`(c.comap f).matrix φ = c.matrix (f ∘ φ)`）。 -/
theorem colengthNorm_comap_le (c : Coordinates W') (f : W →ₗ[ℂ] W')
    {M' : Submodule ι.integers W} {M : Submodule ι.integers W'} (hM : ∀ φ ∈ M', f φ ∈ M) :
    (c.comap f).colengthNorm ι M' ≤ c.colengthNorm ι M := by
  refine iSup₂_le fun n φ ↦ ?_
  exact indexNorm_le_colengthNorm (φ := fun i ↦ f (φ i)) fun i ↦ hM _ (φ i).2

end Coordinates

/-! ### いまの指数の述語との関係（ひねり一つ分）

`TwistedLattice` に、ひねり `ξ` と素数 `p` ごとの座標系を足す：
  `coords ξ p : Coordinates (L.Space ξ)`、`(coords ξ ι.prime).lattice ι = L.lattice ξ ι`（`ι ∣ p` の全部で）。
目標の格子では、`p` の上で整な代表での値の座標（前の調査の `repCoord`。代表は `p` だけで決まり、
`ι` と `ῑ` に共通）。すると

  `L.SignedIndexAtLe ι y a → ((coords ξ p).comap (L.lift ξ)).indexNorm ι y ≤ p ^ a`（`ξ` が許される時）
  `L.IndexAtLe ι y a       → ((coords ξ p).comap (L.lift ξ)).integralIndexNorm ι y ≤ p ^ a`

（`mem_integralVectors` と、上の易しい向き）。逆は、ひねり一つ分の述語に対して成り立つ（実現）。
`integralVectors`（全部のひねりの共通部分）は、定理 A(b) をひねりごとに述べれば要らなくなる。 -/

end New
