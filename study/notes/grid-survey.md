# グリッドの調査（2026-12-01、印 snap-20261201-3、読むだけ）

対象は `grh-snapshot/src` です。行番号はこのフォルダからの相対パスで書きます。

根拠には次の印を付けます。

- 【主張】Lean の主張を読んだ。
- 【本文】証明の本文まで読んだ。
- 【注釈】注釈だけによる。
- 【解釈】調査した者の解釈。
- 【数】道具で数えた。数え方は第 3 節に書きます。

調べ方：`Parameters.lean` の 1〜670 行と `PathData.lean` の 1〜380 行は、自分で読みました。経路の筋、使われ方の数え上げ、文書と落ちた試しの三つは、サブエージェント（opus）に読ませた報告によります。報告の中の「読んだ」は、そのエージェントが読んだという意味です。

---

## 0. 要点

- **数学として**：グリッドは、ユニタリ群の 2 変数の族 Y^i_j と、それより一つ大きい族 Ỹ^j_i です。
  - 各節点は、決まった符号を持つエルミート空間です。そこに、目標のパラメータに長さ t の塊（Ỹ では t+1 と t−1）を i 個と j 個挿入した離散系列の型が載っています。
  - 辺はテータ持ち上げです。一歩ごとに、パラメータに塊が一つ挿入されます。
  - 二つの族は対角 (l, l) でつながります。そこでは Ỹ = Y ⊕（直線）です。
- **何のため**：定理 C の基底を補う補助の保型形式を作るためです（`exists_span_isAuxiliaryForm_eq_top`）。周期は次のように運ばれます。
  1. 持ち上げの連鎖との対を、最初の経路（第一列）の周期として書く。
  2. 四角形の法則で角を m² 回曲げ、最後の経路（行 m、すべて正定値）へ運ぶ。
  3. 最後の経路で、周期を有限和 Ξ として評価する。
- **不自然さの主な源**：
  - (1) 二つのグリッドと三角形の三つの族を、`(o, z, i, j)` という一つの添字で表していること。
  - (2) 空間を、場合分けで選んだ空間（`spaceY`、角）と標準の空間（`signedSpace`）の継ぎはぎで作っていること。

  どちらも「一つの式で全部を述べる」ための工夫です。下流の証明は、この継ぎはぎを開かないこと（不透明な名前）に頼っています。

---

## 1. グリッドは数学として何か

### 1.1 記号

【主張】`Parameters.lean` の 11〜16、30〜37 行と、関数 `gridParam`・`card_gridIndex`・`negCount_gridSigns` を読みました。

- r は奇数の階数、m は偶数の持ち上げの回数、t = 5r（奇数）、k = r + 1 − m です。
- w_l = κ + (l − 1/2)Δ は無限素点ごとの中心です。Lean では `liftWeight l`。
- λ^Y = ([k−1]; −κ_{1/2}, −κ_{3/2}, …) は目標のパラメータです。
- 節点 `(z, i, j)` と元の記号は次のように対応します。
  - `(false, i, j)` は Y^i_j です。
  - `(true, i, j)` は Ỹ^j_i です。**添字の上下が入れ替わります。**
  - 【主張】`PathData.lean` の 133、198 行にそう書かれています。

### 1.2 節点の表（オフセット o = 0）

| | Y^i_j（`z = false`） | Ỹ^j_i（`z = true`） |
|---|---|---|
| 添字の集合 | RowIndex ⊔ i 個の長さ t の塊 ⊔ j 個の長さ t の塊 | RowIndex ⊔ 1 点 ⊔ i 個の長さ t+1 の塊 ⊔ j 個の長さ t−1 の塊 |
| 階数【主張】 | r + (i+j)t | r + 1 + i(t+1) + j(t−1) |
| 負の符号の数【主張】 | ⌊(m−j)/2⌋（i によらない） | ⌊(m−j+1)/2⌋ |
| j ≥ m のとき【主張】 | 正定値（`gridSigns_eq_one`） | 正定値 |
| 2 倍した HC パラメータ（Lean の値）【主張】 | 基は 2λ^Y。中心 +w_l の長さ t の塊（l ≤ i）と、中心 −w_l の長さ t の塊（l ≤ j）。i+j が奇数なら全体を 1 下げる | `gridParam true` は**本来のものの符号を反転**したもの。基は 2λ^Y + 1。中心 +w_l の長さ t+1 の塊（l ≤ i）と、中心 −w_l の長さ t−1 の塊（l ≤ j） |
| 本来の Ỹ のパラメータ【主張】 | — | `-gridParam true`。基は −2λ^Y − 1。中心 −w_l の長さ t+1 の塊が i 個、中心 +w_l の長さ t−1 の塊が j 個（`neg_gridParam_true`） |

1 下げることについて【解釈】：

- 階数 n の U(n) の HC パラメータは Z + (n−1)/2 に入るので、2 倍した値の偶奇は n−1 の偶奇と同じです。
- Y^i_j の階数 r + (i+j)t は、r と t が奇数なので、i+j が偶数のとき奇数になります。そこで i+j が奇数のときは 1 ずらす必要があります。
- Ỹ の階数はいつも偶数なので、いつも +1 します。
- したがってこれは、人工的な補正ではなく半整数の正規化です。Lean では `CentreSystem.lowering`（`gridParam_add_lowering`）として、一般の言葉でも述べられています。

符号について【主張】：

- 基の n 番目には `entrySign o j (n+1−k)` = (−1)^(o + a + min(a−o, j)) を置きます。足した塊はすべて +1 です。
- 負の符号の数は j とともに 2 歩ごとに一つ減るので、**Y_j は Y_{j+1} に等長には埋め込めません**。
- 【解釈】グリッドは「空間に塊を直和で足していく塔」ではありません。塊はパラメータ（と添字の集合）の上にあり、空間の方は「その階数と符号を持つエルミート空間」にすぎません。この点は第 5 節の案 (ii) に効きます。

### 1.3 辺

【主張】`PathData.lean` の 245〜267 行と 338〜358 行を読みました。

| 辺 | 向き | 指標 | 捻り | 挿入される塊 |
|---|---|---|---|---|
| `liftMove`（持ち上げ） | (a, b) → (a+1, b) | `gridChar ϑ z a` | z = true のとき ϑ^(a+1) | 一種類めの塊（Y では本来の中心 +w、Ỹ では本来の中心 −w） |
| `transposedMove`（転置の持ち上げ） | (a, b+1) → (a, b) | `gridChar ϑ (!z) b` | z = false のとき ϑ^(b+1) | 二種類めの塊を取り除く（Y では本来の中心 −w、Ỹ では本来の中心 +w） |

- どちらの辺でも、有限素点のデータは一つの行列 y mod 𝔪 の指示関数 `Pi.single y 1` です。𝔪 = ϖ^b Q で、`gridModulus` です。
- 無限素点のデータは調和多項式 `gridHarmonic` です。
- 両端の型は、どちらも核の `true` の側です。
- 辺が正しい持ち上げであることは `isEdgeFamily_grid_succ_left`（d = true）と `isEdgeFamily_grid_succ_right`（d = false）で示されます。根拠は `paramsCorrespond_grid_succ_left/right` で、「一歩で塊が一つ挿入される」というブロック則です。
- 【解釈】捻りが付くのは、どちらのグリッドでも「本来のパラメータで中心 −w の塊が動く辺」です。元の平面の図では j 方向にあたり、`IsVerticalEdge` と一致します。Ỹ の添字を入れ替えて記録するのは、この向きを二つのグリッドで揃えるためだと読めます。

### 1.4 図（元の座標、GridPaths の注釈による）

```
 j ↑   (0,m)=Y_m ─── Y 側（i ≤ j） ───  (m,m)
   │     │  ＼                           │
   │   Y_j=(0,j)       対角 (l,l):  Ỹ^l_l = Y^l_l ⊕ 直線(符号 (−1)^l)
   │     │                ＼             │
   │   (0,0)=Y_0 ─── Ỹ 側（i ≥ j） ─── (m,0)=Ỹ^m_0
   └──────────────────────────────────────→ i
 経路：(m,0) から (0,m) へ、上か左の一歩ずつで進み、対角とはちょうど一点で出会う。
   最初の経路：(m,0) → (0,0) → (0,m)。Ỹ の第一列（記録の上で）と Y の第一列を通る。
   最後の経路：(m,0) → (m,m) → (0,m)。行 m を通り、空間はすべて正定値。
```

【注釈・主張】`GridPaths.lean` の 11〜16 行、`TwoGridPath.first/last`。

- Lean では、どちらの半分も (0, m) から (l, l) への道として記録します。
- Y の半分は逆向きに読みます。共役な形式が動く向きだからです。
- Ỹ の半分は添字を入れ替えて読みます。

### 1.5 Y と Ỹ の関係

- **対角**【主張】：`gridSpace_diag`（PathData:271）は、j ≤ m で次が成り立つことを述べます。

  `gridSpace 0 true j j = (gridSpace 0 false j j ⊕ 符号 (−1)^j の直線).reindex (gridDiagEquiv j) …`

  `gridDiagEquiv`（Parameters:265）は、j = 0 では恒等写像で、j ≥ 1 では符号ごとに順序で組み合わせる全単射です。符号が保たれることを証明した部分型として作られています。
- **一つ隣**【主張】：`subdiagonalCardEq`、`subdiagonalNegCountEq`、`orderedSubdiagonalMatching` は、Lean の (true, j, j+1) = Ỹ^{j+1}_j と (false, j+1, j) = Y^{j+1}_j の階数と符号が一致することを述べます。DiagonalTurns の `subdiagEquiv` では、これがシーソーの共通の空間 S になります。
- **交互に並ぶこと**【主張】：`gridParam_interlace`（Parameters:376）は、(m, m) で −`gridParam true` と `gridParam false` の値が交互に並ぶことを述べます。使うのは、最後の経路の分岐対（LastPath:541）だけです（grep で確かめました）。【解釈】GL(n+1) → GL(n) の分岐則（Gelfand–Tsetlin）の前提にあたります。

### 1.6 三角形（オフセット o）

【主張】`TriangleLifts.lean:230`：`TriangleForm z i n` は `gridSpace i z 0 n` の上の形式です。

- 三角形の行 i は、**オフセット o = i** にあたります。
- 節点 (i, n) では、二種類めの塊の中心が w_{i+1}, …, w_{i+n} です。つまり区間 [i+1, i+n] を使います。
- グリッド（o = 0）と三角形が共有するのは、第一列 (z, 0, n) だけです。
- 空間（`gridSpace` の場合分け）は次のとおりです。
  - (o+1, z, 0, 0) は、(o, z, 0, 0) の符号を反転した空間です。
  - o ≥ 1 かつ n ≥ 1 の節点は、標準の対角空間です。
- 三角形の用途は二つです。どちらも、第一列の上の持ち上げの連鎖の性質を示すためのものです。
  - z = false：連鎖 ι_ϑ の単射性と Gram 形式（ChainNorms、NormOfChain）を示し、定理 C の体積の項へ渡します。
  - z = true：FirstPath での Θ^♭ の全射性を示します。

  経路は三角形を通りません。

### 1.7 上界の側の列 Y_0 → … → Y_m との関係

【主張】

- `spaceY j`（UpperBound/Objects/Rows.lean:250）の定義は `if m ≤ j then signedSpace else (exists_space_isStd_of_le_and_gram_eq_of_lt j).choose` です。存在定理から choose で取った、格子の基底つきの空間です。
- `signsY j := gridSigns false 0 0 j`、`paramY j := gridParam false 0 0 j` と定義されています。上界の列は、**グリッド Y の第一列そのもの**です（`gridSpace 0 false 0 j = spaceY j` は定義どおり）。
- `liftY`（RowChain:124）は型 `typeKernel (paramY j)` の上の持ち上げです。これは核の false の側にあたります（`gridFormRep_false_zero` は rfl）。
- `ConjFormY j`（SeesawIdentity:192）は `Form (star (typeKernel (paramY j) …))` です。グリッドの `GridForm false 0 j` は `Form (typeKernel (-paramY j) …)` です。
  - 二つは**定義の上では等しくありません**。隙間の仮定のもとで命題として等しいだけです（落ちた試しで新しく作った `ofHC_neg_paramY` も rfl ではありません）。
- `transposedLiftY` と、グリッドの `pointTransposedLift`／`transposedChain` は、同じ第一列の上の降下です。ただし法（`levelY` と `triangleModulus`）とデータの綴りが別です。
- 【数】依存の向きは片方だけです。グリッド（Determinant）は spaceY（UpperBound）を使いますが、UpperBound の中で、グリッドの定義と spaceY の系統を両方直接使う宣言は 0 件です。

---

## 2. 何のためにあるか：証明の筋

### 2.1 最終の定理

【主張・本文】`Twist/LongForms.lean:63`

```lean
theorem exists_span_isAuxiliaryForm_eq_top :
    ∃ (e : ℤ) (γ : D.MFoldTwist → ℂ), (∀ ϑ, γ ϑ ≠ 0) ∧ γ 1 = 1 ∧
      (∀ ϑ, ‖γ ϑ‖ = (ϑ.normQ : ℝ) ^ (e / 2 : ℝ) *
        ∏ i ∈ range D.m, ∏ j ∈ range D.m, D.turnRatio i j ϑ) ∧
      span ℂ {y : D.TargetForm | D.IsAuxiliaryForm γ y} = ⊤
```

- `IsAuxiliaryForm` は二つの条件から成ります。
  - 整性：γ ϑ • Θ ϑ y が、Nm Q を割らない素数で整であること。
  - 小ささ：Θ 1 y の大きさが exp(2 x₁² b²) 以下であること。
- `integral_forms_long`（:218）は、この定理で独立な族を基底に補い、`TwistedLattice.covolume_add_index_nonneg` に渡します。
- 定理 C は Reduction/MainInequality:138 で使われます。
- 文書の定理 `br:thm:aux` と主張が一致することは、照らし合わせて確かめました。

### 2.2 依存の順

【主張。一部は本文】

```
Parameters：gridParam, gridSigns, paramsCorrespond_grid_succ_*（一歩 = 塊の挿入）
  → PathData：gridSpace, gridKernel, isConjKernelPair_gridKernel, isEdgeFamily_grid_succ_*,
              liftMove / transposedMove, IsPathDatum, gridPeriod, IsProportional
GridPaths：GridPath, TwoGridPath(first/last), Turn, turn_induction（添字だけの組合せ論）
Exchange.SquareLaw ← OneSquare.one_square_identity_of_isEdgeFamily（四本の辺から四角形の法則）
  → Turns：exists_squareLaw_grid_hasAbsUpToNormPower（定数 κ/c、|c| ~ turnRatio）
           → exists_transfersPeriods_off_diagonal
  → DiagonalTurns：シーソー（seesaw_periods、共通の空間 S=Y^{j+1}_j≅Ỹ^{j+1}_j）
           + 線の反転 + 四角形の法則 + シーソー → exists_transfersPeriods_diagonal
  → turn_induction で m² 回合成：exists_transfersPeriods_first_last
GridFirstColumns：firstPathDatum Ψ⁰, diagonalPeriodForm_transposedChain_eq
TriangleLifts/TriangleNorms/ChainNorms(z=true) → FirstPath：gridLevelForm_eq_map_transposedChain（Θ^♭ 全射）
DeepLevelVanishing → FirstPath：flatRestriction_range_eq_top, integral_eq_firstPathPeriod
RegularParameters + gridParam_interlace → LastPath：lastPathBranching, isProportional_lastPathPeriod（Ξ）
SpanningForms：exists_firstPathPeriodTransfer → integral_lowerChainUpTo_eq_lastPathPeriod
   → dualPairing_eq_mul_lastPathPeriod → lowerChain_integral_and_weylNormSq_le
   → span_short_lifts_eq_top → LongForms.exists_span_isAuxiliaryForm_eq_top → integral_forms_long
（別の系統）TriangleNorms/ChainNorms(z=false)/NormOfChain → 定理 C の体積の項と Θ の単射性
```

### 2.3 部品ごとの主張と、次へのつながり

| 部品 | 主張（要約） | 次へ |
|---|---|---|
| `GridPath`, `TwoGridPath` | 単調な道と、対角で出会う二つの半分。first は l=0、last は l=m | 周期を定義する場 |
| `Turn`, `turn_induction` | 曲げ方は二つ。角 down.right を right.down に替える `inner` と、対角で l を l+1 にする `diagonal`。最後の経路から後ろ向きに帰納する【本文】 | first から last への m² 回 |
| `IsPathDatum` | 辺ごとの行列の組 S の関数 Ψ。条件は四つ：内側の節点での不変性、垂直の辺で左逆を持つこと、値が N 個以下の 1 の冪根の和であること、依存する辺 | 周期の被積分関数。冪根の和であることは p 進の評価と大きさの評価に使う |
| `gridPeriod` | Σ_S Ψ(S) · ⟨経路に沿って運んだ二つの形式⟩。(l, l) で U(Y^l_l) → U(Ỹ^l_l) に沿って取る周期 `diagonalPeriodForm` | 比べる量 |
| `IsProportional Γ Ψ Ξ` | 各実の点 g ごとに β があって、gridPeriod = β Ξ | 経路をまたいで運ばれる性質 |
| `TransfersPeriods` | Γ' 上の経路の関数を F で Γ 上へ送る。冪根の数は k 倍、比例の定数は 1/c 倍。`trans` で合成できる | 曲げの合成 |
| `SquareLaw` | 有限環の上で、対応する Φ, Ψ について Σ Ψ L' = c Σ Φ L。L は「持ち上げ → 転置の持ち上げ」、L' は「転置の持ち上げ → 持ち上げ」 | 一つの曲げ |
| `exists_squareLaw_grid_hasAbsUpToNormPower` | グリッドの四角形 (a, b)（a, b < m）で四角形の法則が成り立ち、\|c\| は turnRatio で決まる | 対角を外れた曲げ |
| 対角での曲げ | シーソー、線の反転、四角形の法則、シーソーの順に当てる | 対角での曲げ |
| `exists_transfersPeriods_first_last` | ∃ c, \|c\| ≈ ∏ turnRatio かつ TransfersPeriods first last | SpanningForms |
| FirstPath | 持ち上げの連鎖との対は、最初の経路の周期の定数倍。Θ^♭ は全射 | 始点 |
| LastPath | 最後の経路の周期は Ξ（有限点の類の上の和）に比例する | 終点の評価（分母と共役の大きさ） |

### 2.4 実際に使う節点

【主張と解釈】

- 経路が掃くのは、各グリッドで 0 ≤ a ≤ b ≤ m の三角の部分です（(m+1)² 個すべてではありません）。そこに次が加わります。
  - 曲げの四角形 (i, j)、i, j < m の m² 個
  - 対角での曲げで補助に使う副対角 Y^{j+1}_j（経路の上にはない）
- 特定の点では、(true, 0, m)、(true, 0, 0)、(false, 0, m)、(·, m, m) がよく使われます。

### 2.5 文献

【注釈】グリッドの諸ファイル（GridPaths、PathData、Turns、DiagonalTurns、GridFirstColumns、LastPath、SpanningForms）には **"Relation to the literature" の節がありません**。節があるファイルと、挙がっている文献は次のとおりです。

- ChainNorms:55。連鎖の単射性とノルムについて、Gan–Qiu–Takeda 2014、Bruinier–Funke 2010、He 2005 を挙げています。
- OneSquare:40-47。「転置の持ち上げの後の持ち上げは、持ち上げの後の転置の持ち上げの定数倍（0 もありうる）」と述べ、Kudla 1984（seesaw）、Chan 2020、He 2005 を挙げています。
- Lib/Weil/Seesaw:55-62。周期のシーソーの恒等式について、Kudla を挙げています。
- DeepLevelVanishing:55。深いレベルのポアンカレ級数と Burger–Sarnak 型について、Prasad–Schulze-Pillot、Harris、Muić を挙げています。

「テータ対応の塔」「Kudla の持続原理」「Gan–Ichino」は、これらの注釈には出てきません。**グリッド全体（二重の格子と角の曲げ）を文献の構成に対応させる記述は、どの注釈にもありません。**

【解釈】各辺は、U(n) と U(n+t) の間の、塊を一つ挿入する離散系列のテータ持ち上げです。四角形は、二つの持ち上げの交換（シーソー、階数 1 の交換）です。文献の言葉では「二方向に伸びるテータ持ち上げの網の中で、周期を運ぶ」と言えます。ただし、これにあたる既知の構成を注釈は挙げていません。この部分は New と見るのが妥当です。

---

## 3. どこで、どう使われているか

### 3.1 数え方

【数】`Graph('grh-snapshot', drop_shared_proofs=True)` を全部の view で使いました。

- 材料は `study/data/grh-snapshot/decls.*.tsv`（12/1 13:49 生成。ソースの更新 13:02 より新しいことを確かめました）。
- 「直接」は `g.users()[v]` です。型の依存、証明の依存、定義の値の依存をすべて含みます。内訳は `g.edge_kind` で分けました。
- 「上向き」は、v を推移的に使う宣言の数です（v 自身は除きます）。
- 自動生成の宣言は親に寄せてあります。

### 3.2 直接の利用者と閉包

| 定義 | 直接 | 主張 / 証明 / 定義の値 | 上向きの閉包 |
|---|---:|---|---:|
| gridSpace | 130 | 106/10/14 | 169 |
| gridSigns | 206 | 157/20/29 | 646 |
| gridParam | 103 | 61/23/19 | 462 |
| gridKernel | 75 | 59/9/7 | 106 |
| GridForm | 72 | 52/11/9 | 95 |
| GridLevelForm | 20 | 18/2/0 | 32 |
| GridIndex | 273 | 210/25/38 | 762 |

- 七つのどれかを直接使う宣言は **287** 件です。
- gridSigns と gridParam の閉包が大きいのは、`signsY` と `paramY` を通って上界全体に広がるためです。signsY の直接の利用者は 225 件です。

### 3.3 ファイルごと（直接 / 上向き。主なもの）

| モジュール（New.Determinant.） | gridSpace | gridSigns | gridParam | gridKernel | GridForm | GridLevelForm | GridIndex |
|---|---|---|---|---|---|---|---|
| Chain.TriangleLifts | 26/26 | 35/35 | 31/33 | – | – | – | 44/44 |
| AuxiliaryForms.DiagonalTurns | 18/23 | 24/39 | 0/12 | 7/12 | 7/12 | – | 33/40 |
| Chain.PathData | 16/18 | 25/34 | 4/21 | 18/20 | 12/13 | – | 31/56 |
| Chain.ChainNorms | 16/16 | 19/19 | 13/14 | – | – | – | 25/26 |
| AuxiliaryForms.SpanningForms | 13/16 | 14/31 | 3/30 | 13/16 | 15/16 | 6/6 | 15/32 |
| AuxiliaryForms.FirstPath | 15/15 | 15/15 | 5/14 | 13/13 | 10/12 | 10/10 | 15/15 |
| AuxiliaryForms.LastPath | 8/13 | 24/40 | 18/38 | 7/12 | 10/12 | – | 29/50 |
| AuxiliaryForms.GridFirstColumns | 12/12 | 13/17 | 0/13 | 13/13 | 11/11 | 3/3 | 17/32 |
| AuxiliaryForms.Turns | 3/7 | 4/41 | 0/7 | 3/7 | 7/7 | – | 14/76 |
| Foundation.Objects.Parameters | – | 21/29 | 18/18 | – | – | – | 38/41 |

ほかに NormOfChain、DeepLevel*、UpperBound.Objects.Rows、Spanning.Unfolding.FillingData にも少しずつ出てきます。

### 3.4 使い方の分類

【数】主張の字面を正規表現で読み、機械的に推定しました。目で確かめたのは一部で、数件ずれている可能性があります。

| モジュール | 計 | 族（2 次元以上） | 1 次元（列、行、対角） | 点 | 字面になし |
|---|---:|---:|---:|---:|---:|
| Parameters | 40 | 29 | 7 | 2 | 2 |
| PathData | 32 | 11 | 12 | 4 | 5 |
| Turns | 18 | 10 | 0 | 0 | 8 |
| GridFirstColumns | 17 | 4 | 1 | 8 | 4 |
| TriangleLifts | 44 | 10* | 16 | 12 | 6 |
| ChainNorms | 25 | 17* | 5 | 1 | 2 |
| DiagonalTurns | 33 | 0 | 28 | 0 | 5 |
| LastPath | 30 | 1 | 11 | 16 | 2 |
| FirstPath | 15 | 0 | 4 | 9 | 2 |
| SpanningForms | 18 | 0 | 1 | 9 | 8 |
| その他 | 15 | 0 | 0 | 9 | 6 |
| **計** | **287** | **82** | **85** | **70** | **50** |

\* 三角形の族です（自由なのは o と n で、グリッドの i は 0）。

- **グリッドの (i, j) を両方動かす族**として述べる宣言は、Parameters、PathData、Turns、GridFirstColumns の 4 ファイルに限られます。数はおよそ 50 です。
- 証明の本体（AuxiliaryForms）のほとんどは、特定の点か、列と対角だけを使います。
- **オフセット o ≠ 0** は 60 件です。内訳は TriangleLifts 27、ChainNorms 17、Parameters 15、PathData 1（`gridSpace` の定義）で、AuxiliaryForms と UpperBound には出てきません。
- **核の対**（gridKernel の利用者 75 件）の使い方は次のとおりです。

  | 使い方 | 件数 |
  |---|---:|
  | true の側だけ（GridForm を通すもの 33 と、明示するもの 11） | 44 |
  | 対のまま、または両方 | 7（`isConjKernelPair_gridKernel`、`isEdgeFamily_grid_succ_*`、`gridKernel_zero_true_eq_star`、`diagonalPeterssonFunctional(_spec)`、`IsFlatRestriction.integral_lowerChainUpTo`） |
  | false の側だけ | 2（`gridFormRep_false_zero`、`principalForm_spaceY_zero`） |
  | 字面になし | 22 |

  **false の側は (false, 0, ·) で spaceY とつなぐ所にしか出てきません。** 三角形の `TriangleForm` は、実質的に false の側（`typeKernel (gridParam …)`）です。

### 3.5 移送

【数】ugrep で数え、注釈は除きました。

| ファイル | reindex* | gridDiagEquiv | subdiagEquiv | ▸ | congrArg | show…from |
|---|---:|---:|---:|---:|---:|---:|
| DiagonalTurns | 13 | 19 | 20 | 4 | 1 | 0 |
| LastPath | 4 | 20 | 0 | 2 | 1 | 0 |
| GridFirstColumns | 5 | 16 | 0 | 0 | 3 | 2 |
| Turns | 12 | 0 | 0 | 0 | 1 | 2 |
| PathData | 3 | 3 | 0 | 1 | 2 | 1 |
| DeepLevelVanishing | 3 | 0 | 0 | 2 | 1 | 2 |

- `cast`、`Equiv.cast`、`Eq.mpr`、`Eq.rec` は、どのファイルにも 0 回です。
- 添字の移送にあたる ▸ と subst は、確かめた範囲で 5 か所ほどです（PathData:794、LastPath:537、DeepLevelVanishing:701 など）。
- 【解釈】依存型の移送そのものは少ないです。重さは「対角と副対角で Y と Ỹ を照らし合わせる `reindex (gridDiagEquiv j)`、`subdiagEquiv`」に集中しています。

---

## 4. 今の定義の形の、どこが不自然で、なぜそうなっているか

### (a) 一つの添字 (o, z, i, j) で三つの族を表している

| 工夫 | 得 | 損 |
|---|---|---|
| 旗 z で Y と Ỹ を一つの族にする | 一般の補題（Parameters 29 件、PathData 11 件、Turns 10 件、およそ 50 件）を一度で済ませる。とくに `paramsCorrespond_grid_succ_*`、`isEdgeFamily_grid_succ_*`、`exists_squareLaw_grid_*`、`card_gridIndex`、`negCount_gridSigns` | 型 `GridIndex` が `z.toNat` を中に持つ（`D.t + z.toNat`、`D.t - z.toNat`）。Ỹ の数式が「t+1 と t−1」でなく「t+z と t−z」と書かれ、読みにくい |
| Ỹ のパラメータの符号を逆にして持つ | 二つのグリッドで「一種類めは +w、二種類めは −w」と揃い、一つの式で書ける | `gridParam true` は Ỹ のパラメータではない。`GridForm` は Y では共役な形式、Ỹ では本来の形式になる（`TriangleForm` はその逆）。文書はこの約束を書いていない |
| Ỹ の添字を入れ替える（(true, i, j) = Ỹ^j_i） | 捻りの付く辺の向きが二つのグリッドで揃い、`liftMove` と `transposedMove` が z について一様になる | 記号の上で、文書の Ỹ^j_i、GridPaths の平面の図、Lean の (true, i, j) の三通りが混ざる |
| i+j の偶奇で 1 ずらす | 半整数の正規化。数学的に自然（1.2 節） | 不自然ではない。`gridParam` の定義が `bif`/`if` で書かれているため、目立つだけ |
| オフセット o | 三角形（ChainNorms、TriangleLifts）が、グリッドと同じ `gridParam`、`gridSigns`、`paramsCorrespond_*` の補題を使える | 使うのは 60 件、すべて三角形の系です。グリッドの側（AuxiliaryForms）の全部が `gridSpace 0 …`、`gridParam z 0 …` と 0 を書き続ける。三角形の i が Lean の o であることが、文書でも名前でも分かりにくい |

### (b) `gridSpace` の場合分け

```lean
| 0, true, 0, 0 => ((spaceY 0).sum (signedSpace 1)).reindex (Equiv.refl _) gridSigns_true_zero.symm
| 0, false, 0, j => spaceY j
| o + 1, z, 0, 0 => (gridSpace o z 0 0).neg
| o, z, i, j => signedSpace (gridSigns z o i j)
```

- なぜ混ざるのか【主張と解釈】：
  - 大域の性質（格子、主レベル、上界との接続）が要るのは、Y の第一列 Y_j だけです。具体的には `spaceY` の、格子の基底を選んだ空間です。もう一つは、そこから作る Ỹ の角 Ỹ^0_0 = Y_0 ⊕ 直線です。
  - 他の節点では、正しい符号を持つ空間なら何でもよいので、標準の `signedSpace` を置いています。
  - 三角形の (o+1, 0, 0) は、Y_0（または角）の符号を反転したものが要るので、`.neg` を再帰で取っています。
- 得：一つの名前 `gridSpace o z i j` で、すべての節点の空間が引けます。`liftMove` などの辺は、場合分けを意識せずに一様に書けます。
- 損：
  - `gridSpace` を開くと四つの場合に割れます。
  - `gridSpace_diag` を示すには `cases j` が必要です（j = 0 は `rfl`、j+1 は `signedSpace_eq_reindex`）。
  - **落ちた試しは、まさにこの不透明さを崩しました（第 6 節）。**
  - 【解釈】「第一列だけ選んだ空間、他は標準」は数学として自然な事実です。不自然なのは、それを一つの定義の中の場合分けで表していることです。「標準の空間の族」と「第一列で、選んだ空間に取り替えること」を分けて書く方が、意図が読めます。

### (c) 核を Bool の対で持つ

- `gridKernel z i j : Bool → …` は `kernelPair` で、d = false がパラメータ l、d = true が −l です。
- 得：
  - `IsConjKernelPair`（両方が尖点的で、互いに共役）と `IsEdgeFamily`（辺の両端で対が対応する）を、一つの対として述べられます。
  - 四角形の法則（`one_square_identity_of_isEdgeFamily`）は、四本の辺のうち二本を d で、二本を !d で取ります。
  - 転置の持ち上げ（`isArrow_swap`）は `k (!d) = star (k d)` を使います。このため、どの節点にも両方の型が要ります。
- 損：実際に使われるのは、ほとんど true の側だけです（3.4 節：44 対 2）。読む人は「true の側 = −gridParam = Y では共役、Ỹ では本来」と三段に読み替える必要があります。
- 【解釈】数学としては「各節点に、動かす型 π と、その共役 π̄ がある」です。対で持つのは、上の補題の述べ方に合っています。不自然なのは、Bool の向き（true = −l）と旗 z の符号の約束が重なっていることです。

### (d) 型が添字に依存すること

- 【数】`cast` 系は 0 件です。▸ と subst は 5 か所ほど。重さは `reindex (gridDiagEquiv j)`（58 回）と `subdiagEquiv`（20 回）に集中しています。
- 【解釈】これは、対角で Ỹ^j_j と Y^j_j ⊕ 直線が「同じ空間」でないことから来ます。添字の集合が別に作られていて、全単射は符号ごとに順序で決めています。避けられない部分（二つのユニタリ群の包含）と、添字の作り方による部分（`gridDiagEquiv` が j = 0 で恒等、j ≥ 1 で順序の組み合わせ）が混ざっています。
- 【解釈】節点の値（`a + 1`、`b + 1`、`D.m`）が型に入るので、`TwoGridPath` の等式による ▸（DiagonalTurns:714-723）のような移送も出てきます。ただし数は少ないです。

---

## 5. 数学的に自然な書き方の案（実装はしない）

前提として、落ちた試し（第 6 節）から次のことが分かっています。

- 下流が使う綴り（`gridKernel … true`、`gridSpace 0 z a b`）を変えると、変えた量に比例して費用がかかります。
- 不透明な名前を保ったまま、その名前の意味を補題で与える形が、安く済みます。

### 案 0（最小）：名前と約束を表に出す

- 変えずに足すもの：
  - `abbrev SpaceY (i j) := gridSpace 0 false i j`
  - `abbrev SpaceYt (j i) := gridSpace 0 true i j`（記号の順の Ỹ^j_i）
  - 補題「本来の Ỹ の型は −gridParam true」
  - 「GridForm = 動く型」の注釈
- 下流は触りません。足す宣言は 5〜10 件です。
- 危ない所：abbrev が新しい綴りになって、照合が割れること。対策として、下流では使わず、文書と注釈の入口にだけ使います。

### 案 i：三つの族を分ける

**i-1：三角形とオフセットの分離**

- `triangleSpace o z n` を独立に定義します。o = 0 の場合はグリッドの第一列に一致するという補題を置きます。
- グリッドの側の定義と補題から o を外します（`gridParam z i j τ`、`gridSpace z i j`）。
- 触る宣言は、o を持つ 60 件と、`gridSpace 0`、`gridParam z 0` と書く全部です。後者は機械的な置き換えで、grep の見当で数百か所になります。
- 危ない所：
  - `paramsCorrespond_leftPair` など、三角形とグリッドで共有している補題が二本に増えます。15 件ほど。
  - `gridSpace` の再帰（o+1 → o）は三角形の側へ移ります。

**i-2：Y と Ỹ の分離**

- 塔の抽象として、たとえば次の構造体を置きます。

  ```
  structure Grid where
    ι : ℕ → ℕ → Type
    signs
    space
    kernel
    edge_left / edge_right : IsEdgeFamily …
  ```

  一般の補題（四角形の法則、曲げ、経路の関数）は、この構造体の上で一度だけ述べます。
- `gridY` と `gridYt` は、それぞれの族（Ỹ は本来の符号と、本来の添字の順）で作ります。
- 構造体の欄は不透明なので、**今の証明が頼っている「不透明な名前」が型で保証されます**。これが Lean にとっての利点です。
- 触る宣言：
  - 一般の補題、およそ 50 件（Parameters、PathData、Turns）を抽象へ移します。
  - 点と列を使うおよそ 155 件は名前の置き換えです。
  - 経路と周期（`TwoGridPath`、`gridPeriod`、`IsAdmissibleFamily`、`diagonalPeriodForm`）は「対角で貼り合わせた二つのグリッド」という構造体が要ります。
  - 合わせて、直接の利用者 287 件のほぼ全部に手が入ります。上向きの閉包は 762 件です。
- 危ない所：
  - Ỹ の符号を本来に戻すと、Ỹ の辺では `IsEdgeFamily` の d が入れ替わります。Turns と DiagonalTurns で「z = true なら `turnRatio b a`」としている所が、二つの構造体の間の写像（添字の入れ替え、符号の反転）を通すことになります。
  - 符号を逆に持つ今の工夫は、その写像を不要にするためのものです。これを外すと、反転の補題（`conj_dsKernel_neg` の類）が型の中に入り、第 6 節と同じ種類の照合の費用が出ます。
  - 現実的な案は「抽象の上では向きを一つに決め、Ỹ は向きを揃えた像として入れる」です。これは今と同じ工夫を、名前を付けて表に出すことになります。

### 案 ii：節点を「基 + 塊の列」の構造体にし、空間を直和で作る

- **数学に合いません。**
  - Y_j の負の符号の数は j とともに減るので、Y_{j+1} ≠ Y_j ⊕（正定値の塊）です（1.2 節）。
  - 第一列の空間は、格子の基底を選んだ `spaceY`（choose）で、直和では作れません。
- 塊の列で作れるのは、**添字の集合とパラメータ**だけです。これは既に `BlockIndex` と `CentreSystem`（`gridCentres`、`gridBlocks`）としてあります。
- 案にするなら次の形になります。

  ```
  structure Node where
    base
    blocks : Finset (ℕ ⊕ ℕ)
  ```

  パラメータを `CentreSystem` から作り、空間は「その符号の標準の空間」に、第一列だけ取り替えを付けます。
  - 今の `gridParam_add_lowering` と `gridBlocks_succ_*` は、その方向の部品です。
- 触る宣言：Parameters の 40 件ほどと、`GridIndex` の型が変わることで 273 件。
- 危ない所：`Finset` を添字に持つと、型の等しさが命題になり、移送（▸）が今より増えます。**勧めません。**

### 案 iii：共役な型を「型 λ と、その共役」として持つ

- Bool の対の代わりに、`structure ConjType := (k : kernel) (cusp : IsCuspKernel k) (cusp_star …)` とし、節点に一つの型「動く型」を持たせます。共役は `star` で取ります。
- false の側を使うのは 2 件だけ（spaceY との接続）です。そのため `GridForm` の型は `Form (moving z a b)` という一つの名前になります。
- 触る宣言：`gridKernel` の 75 件と、`IsEdgeFamily` / `IsConjKernelPair` を使う Lib の側（Lib/Weil/Seesaw、OneSquare）。Lib の主張が Bool の対で書かれているので、Lib を変えないなら「`kernelPair` は `moving` とその star から作る」という変換の補題を一つ置くことになります。
- 危ない所：
  - `star (typeKernel l s)` と `typeKernel (−l) s` は定義の上では等しくありません。どちらを正の綴りにするかで、どこかに命題としての運搬が残ります（第 6 節の `ofHC_neg_paramY`）。
  - 上界の `ConjFormY`（star の綴り）とグリッドの `GridForm false 0 j`（−l の綴り）を一つにするなら、**綴りをどちらかに決めて全体で統一すること**が条件です。

### 勧める順【解釈】

1. 案 0（すぐできる。読みやすさに効く）
2. 案 i-1（o の分離。数学的な意味がはっきりし、AuxiliaryForms から 0 が消える）
3. 綴りを決めたうえでの案 iii
4. 案 i-2 は、四角形の法則と曲げを抽象の上で述べ直す大きな書き換えなので、最後に回す

案 ii は勧めません。

---

## 6. 落ちた試しから分かること

【主張】`grh-export/formspaces/results-20261201/` の notes、diff、verified.lean による（サブエージェントが読んだもの）。

- 変えたこと：
  - `GridForm := (gridSpace 0 z a b).FormNegHC (gridParam z 0 a b)`
  - `ConjFormY := (spaceY j).FormNegHC (paramY j)`
  - `gridKernel` はそのまま `def … := kernelPair …` に残した
- 落ちた 6 件：
  - `diagonalPeriodForm_formRep`（型の不一致）
  - `diagonalPeterssonFunctional_spec`
  - `formRep_formMap_column_tupleAction`
  - `pairing_transposedChain_eq_sum`（時間切れ）
  - `sum_firstPathDatum_mul`（時間切れ）
  - `exists_transfersPeriods_off_diagonal`
- 原因を一つずつ外して調べた結果、グリッドの側を −l にしたことだけが原因でした。
- 分かったこと：
  1. **一つの量に綴りを一つだけにします。** 効いたのは、`gridKernel … d` そのものを `ofHC (negIf d …)` への abbrev にして、頭の記号を揃えることでした。これで 4 件が無修正で通りました。
  2. **依存型の中の核には、@[simp] の書き換え補題が効きません**（`gridKernel_true` を simp にしても 0 件）。
  3. **`match` を中に持つ abbrev（`negIf`）は、判別子が決まらないと開きません。** そのため暗黙の引数を明示する必要がありました（FirstPath、`diagonalPeriodForm`）。
  4. **大きな和の上の `simp [mul_left_comm]` は時間切れの引き金になります。** `simp only` に絞り、可換性は引数を指定して当てます。
  5. 恒等の包み（`ofKernel`）は無害でしたが、役にも立ちませんでした。
  6. 試しの最終版で全体のビルドが通ったかどうかは、記録にありません。

  試しの基準 `ba4aacb1` は、手元のどの git にも見つかりませんでした。
- 【解釈】Lean が安いのは、次のどちらかの形です。
  - (a) 不透明な一つの名前を、下流の全部で使い、意味は補題で与える（今の `gridSpace` と `gridKernel`）。
  - (b) 名前を変えるなら、古い名前を新しい名前への reducible な別名にして、頭の記号を一致させる。

  構造体の欄（案 i-2）は (a) を型で保証する形で、試しの失敗とは逆の方向です。ただし、構造体で束ねる形は試されていません。

---

## 7. 文書（mainproof.tex）との食い違い

【確】は照らし合わせて確かめたもの、【推】は推測です。行番号は mainproof.tex です。

1. **3288 行「グリッドは三角形を含む空間の族」は不正確です。** 【確】三角形は (o = i, 0, n)、グリッドは (o = 0, i, j) という、同じ族の二つの切り口で、共有するのは第一列だけです。
2. **3706 行の三角形の節点 (i, n) の i は、Lean のオフセット o です。** 【確】グリッドの i とは別のものですが、文書は断っていません。
3. **3706 行「幹 Y_0 に塊を足した空間」は、符号の水準では成り立ちません。** 【確】基の符号は n で変わります（o = 1、n = 1 で反例があります）。
4. **3706 行の「重さ λ_{i,n} は gridParam」について。** 【確】`gridParam` は 2 倍した値で、Ỹ ではさらに符号が逆です。
5. **符号の約束を書いていません。** 【確】`GridForm` が Y では共役な形式で、Ỹ では本来の形式であること、`TriangleForm` がその逆であることです。たとえば 8499 行の y_− ∈ A(Y_m, κ_−) は、Lean では共役な形式です。3860 行の「レベル 𝔟 の形式の上で単射」の対象は、Ỹ^0_0 の共役な形式です。
6. **3860 行「対角で階数が 1 大きく、一つ隣で一致」（文書は「確かめていない」と断っています）は、Lean で確かめられます。** 【確】
   - 対角は空間の等式です（`gridSpace_diag`、直線の符号は (−1)^j）。
   - 一つ隣は、階数と符号の一致と、符号を保つ対応です（`subdiagonal*`）。
7. **グリッドの辺（`liftMove`、`transposedMove`）、その向き、捻りの付き方（`gridChar`、`IsVerticalEdge`）が、文書に出てきません。** 【確】3286 行の a と d は三角形の矢印です。
8. **8432 行が `\ref{sec:threekinds}` に送っていますが、その節（3383〜3483 行）にはグリッドの説明がありません。** 【確】
9. **用語が揺れています。** 【確】関係の章では「グリッド」、下界の章（8432、8495 行）では「格子」です。「格子」は 𝖫_𝒯 にも使われています。
10. **8510 行「Y^m_m の有限の点の上で対にして」について。** 【確】Lean の `diagonalPeriodForm` は U(Y^l_l) → U(Ỹ^l_l) に沿った周期で、実の点 g と `flipScalar^l` で平行移動します。IsProportional は g ごとに比例の定数を取ります。文書はこの点を述べていません。
11. **3289 行の四角形の法則を「大きい側」「小さい側」と言い換えています。** 【確】これは Lean にない言葉です。3848 行の説明の方が正確です。
12. **一致する所。** 【確】定理 `br:thm:aux` の主張、8495 行の節点の呼び方 Y^i_j と Ỹ^j_i、最後の経路が定値であること、8474 と 8499 行のレベル。

文書の直しに伴う Lean の検討（決まりに従って書きます）：

- 1 と 2 について：Lean の側で `TriangleForm z i n` の引数名 `i` を `o` に揃えるのが自然です。案 i-1 なら、名前の上でも分かれます。
- 5 について：案 0 の abbrev と注釈で、約束を Lean の名前に出せます。
- 6 について：Lean の変更は要りません（既に証明されています）。

---

## 8. 確かめていない所

- 3.4 節の分類の件数は、正規表現による推定です。宣言ごとに目で確かめたのは一部です。
- 次の本文は読んでいません。
  - Turns.lean の 205〜530 行
  - LastPath.lean の分岐対の構成（55〜410 行）と 800〜1095 行
  - TriangleNorms と ChainNorms の帰納
  - DeepLevel* の解析、RegularParameters の本文
- Moduli.lean は、注釈と宣言の一覧だけ読みました。
- 依存グラフの数は、サブエージェントが道具で出したものを写しました。自分では走らせていません。
- 第 5 節の見積もり（触る宣言の数）は、第 3 節の数からの見当です。ビルドで確かめたものではありません。
- 辺を「U(n) と U(n+t) の間のテータ持ち上げで、塊を一つ挿入するもの」と読んだのは解釈です。文献との対応は、注釈にはありません。
- 落ちた試しの最終版で、全体のビルドが通ったかどうかは不明です。

## 9. 利用者に決めてもらうこと

1. 書き換えの範囲：案 0（名前と注釈だけ）、案 i-1（o の分離）、案 iii（共役の型）、案 i-2（Y と Ỹ の分離と抽象化）のどこまで進めるか。
2. 核の綴りを `star (typeKernel l)` と `typeKernel (−l)` のどちらに統一するか。上界の `ConjFormY` とグリッドの `GridForm` を一つにするなら、これを決める必要があります。
3. Ỹ を Lean の中で「本来の符号と本来の添字の順」で持つか、今のように「Y と向きを揃えた像」として持ち、名前と注釈で約束を出すか。
4. 文書の「グリッド」と「格子」の用語をどちらに揃えるか。三角形の添字 i を o と呼び分けるか。
