# 短い版との比べ：上界の側（定理 A と、その道具）

## 1. 結論

- **上界の側では、(ii) 別の議論、(iv) 土台の違い、に当たる大きな簡略化の候補は見つからなかった。**
  - 比が大きい段は、どれも同じ骨組みを詰めて書いたもの (i) である。行数の比は、単因子 6.8、シーソー 6.1、jet の割り切れ方 約 9、A(b) 全体 7.0。
  - ほかに、主張を丸めたりまとめたりした所 (iii) がある。
- compact の短さは Lib への移し替えによるものではない。A の閉包の Lib の宣言は、compact 4,662、snapshot 6,025 で、compact の方が少ない。
- **候補は一つだけ、見込みは小さい（(i) と (ii) の境）。** 正規形と jet の割り切れ方の間の受け渡しの形を変える案。
  - compact は、仮定を「零錐の上で整」`IsIntegralOnNullCone` という性質で受け取る。この性質は、正規形の定理の中で一度だけ示す。
  - そのため、割り切れ方の補題 `norm_schurJet_le` は 2 宣言、約 90 行で済む（閉包は New の 6 宣言）。
  - snapshot は、明示的な因数分解 `HasNormalForm` を仮定に取る。`JetEstimates/Divisibility` は 1,462 行ある。
  - 減るのは数百行と推測する。局所の主張で D を使わないので、いまの書き換えの向きとは両立する。
- **定理 A(b) の素数ごとの場合分けは、二つの版で同じ四つの場合で、同じ閾値を使う。**
  - (1) 分解する素数、または $p \ge x_1$（$p \ne N$）：何もしない。
  - (2) 小さい非分裂の素数で、例外でないもの：$m\cdot\mathrm{collisionSum} \le \mathrm{loss}$ で済む。
  - (3) 例外の素数：印の付いた素点のヘッケ作用素の $m$ 乗の像 $+\,p^{j_p}M$ を取る。
  - (4) $p = N$：作用素 $U$（compact の名前は `fourierOp`）の $(\varrho+1)$ 乗を使う。
- **compact にも、単因子の定理がある**（`TwistingData.hasType_twisted_hecke`）。
  - 別の道ではない。同じ部品でできている：零点の重複度の数え上げ（ステパノフ）、インターレースの錐の体積、レビ部分群の上の平均（シューア代数）、近い逆の作用素、両端の行列式。
  - 規模は、支配する宣言で 79 宣言・1,014 行。snapshot は 491 宣言・6,865 行。
- **jet の評価の合流点は、三つとも両方の版で同じ形の補題に行き着く。** 大きさの評価、標準データの割り切れ方、正規形の三つ（3 節）。
- **余長と指数の定義。**
  - 余長（`IndexDvd`）と、作用素の余長（`HasType`）は、snapshot の `ColengthDvd`・`IsOntoUpToColength` と字句までほぼ同じ。
  - 指数 `IndexLe` だけが違う。存在を含む述語で、全素数の和の上界を中に含む大域の形である (iii)。
- **逆向き（snapshot の方がよい所）。**
  - snapshot の A は、B の解析（ポアンカレ写像の機構）に依存しない。
  - compact の A は、ポアンカレ級数の定義 `Data.poincare := filling_fits.poincareMap …` を通して、Filling・RealPlace・DiscreteSeries（New 約 890 宣言）を閉包に引き込む。

## 2. 段ごとの対応表

数え方（機械の集計。`study/data/<版>/decls.*.tsv` を、作業用フォルダの道具 `counts.py`・`dom.py` で数えた）：
- 「閉包」：出口から依存をたどって届く New の宣言の数と行数。
- 「支配」：主不等式の閉包から、出口を禁じた閉包を引いた残りの New の宣言の数と行数。出口を通らないと届かない宣言で、その段に固有のもの。
- 行数は宣言の始めから終わりまでで、注釈を含む。辺はすべての辺を使った。
- 「存在を除く」で数え直しても、compact と snapshot の数はほとんど変わらない。

| 段 | compact の出口 | snapshot の出口（grh） | 主張の違い | 閉包 c / s（宣言・行） | 支配 c / s | 比（行、支配） |
|---|---|---|---|---|---|---|
| A 全体 | `Data.short_forms`（Endgame/ShortAndEnough:134） | A(a)＋A(b) の三つ | c は (a)(b) を一つの定理にまとめ、主不等式の側では B ともまとめる（`exists_family_covolumeSq_le`） | 1,634・11,114 / 2,564・30,348 | 252・2,498 / 1,169・16,985 | 6.8 |
| A(a) 大きさ | `weylNormSq_Bmu_le`、`span_short_ramifiedColumns`、`normSqAt_goodProjTranslate_le` | `span_setOf_normSqAt_projectedPoincare_le_eq_top`（grh `span_short_integralRamified_eq_top`） | 下の (a) を参照 | 554・2,237 / 1,092・9,988 | 6・77 / 35・682 | 4.5（閉包） |
| A(b) 割り切れ方 | `exists_indexDvd_Bmu_divisible`（Columns/LocalStatement:280） | `targetIndexNorm_projectedPoincare_le`、`exists_targetMinorCoordinates_projectedPoincare`（中身は `localSourceModule_spec`） | 下の (b) を参照 | 699・4,366 / 2,400・27,733 | 224・2,274 / 1,099・15,930 | 7.0 |
| 例外の素数 | `IsMarked.hasType_markOperator` | `IsMarked.isOntoUpToColength_scaledHeckeOperator` | 同じ（$p^{A_l}T_{l,\mathfrak r}$ の余長） | 460・2,422 / 963・10,420 | 98・1,217 / 600・8,255 | 6.8 |
| 単因子 | `TwistingData.hasType_twisted_hecke` | `FrobeniusCycle.elementary_divisors`（grh 同名） | 下の (c) を参照 | 102・1,090 / 535・7,193（grh 487・6,901） | 79・1,014 / 491・6,865（grh 445・6,599） | 6.8 |
| レベルの素数 $p_N$ | `exists_indexDvd_fourierOp_pow`、`gaugeLe_Bmu_at_N` | `upIntegralExponent_spec`、`gaugeLe_compositeLift_at_N` | 同じ（`fourierOp` と `upOperator` は同じ式） | 496・2,200 / 1,007・9,451 | 45・412 / 101・1,669 | 4.1 |
| シーソー恒等式 | `Data.seesaw`（Seesaw/SeesawTheorem:135） | `seesaw_identity`（grh 同名） | 同じ形：$\exists c\ne0\ \forall\vartheta\ \exists\Psi$ 良い、$\iota(\mathcal P(c\varphi)) = B_\mu\varphi$。s はポアンカレ写像を $(t, g)$ について一般にしてある | 1,269・7,502 / 1,355・14,422 | 109・1,245 / 483・7,557（grh 418・7,018） | 6.1 |
| jet の大きさ | `Parameters.norm_jet_le_of_isAdmissibleComb` | `Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`（grh 同名） | 同じ上界の式（下の (d) を参照） | 107・646 / 259・2,919（grh 225・2,577） | ほぼ 0（共有） | 4.5（閉包） |
| jet の割り切れ方（一般の素数） | `Parameters.mem_raises_of_standardData`（＋`mem_raises_of_jet_bound`） | 同名 | 同じ：倍率 $(|\iota c|/|\iota(\bar\delta d)|)^{B(\kappa)}$ | 115・751 / 319・3,376 | ほぼ 0 | 4.5 |
| jet の割り切れ方（小さい非分裂の素数） | `Data.IsGoodDatum.mem_raises` ← `norm_schurJet_le` | `mem_raises_predictedDivisibility` ← `norm_jet_minorProd_le_of_charges` | 同じ予想値。ただし仮定の取り方が違う（下の (e) を参照） | 400・1,887（補題は 6・113）/ 527・6,236（補題は 130・1,359） | — | 約 9（補題の閉包は 12） |
| 正規形 | `Parameters.thetaProducts_normal_form` | `Parameters.hasNormalForm_atRoot` | 同じ中身。c は「零錐の上で整」と、指数関数の形の両方を出す | 81・542 / 193・2,039 | 4・113 / 53・816 | 3.8 |
| 源の形式・レベル・ヤング図形 | Columns、Data、Curve/LiveSum の `κ`・`keptColumns` | AutomorphicForm、YoungDiagram（A の閉包の中で 180・2,448 と 196・1,798） | 同じ量：$\kappa$、`branchExp`、`restrictToY`、`heightPerRow` | 対応が付けにくい。compact の Columns と Data を合わせて 374・1,765 | — | 約 2〜3（推測） |
| テータ持ち上げの一般論 | Seesaw/NamesAtSplitLevel、IndexTypes、Columns/ChainValuation | ThetaLift（A の閉包の中で 276・3,722） | 同じ：`exists_chain_eq_sum` と「部品 1」の和の補題、`chain₂_pairTranslates…` と `LiftsAtLevelPrime` | — | — | — |

主張の違いの詳細（各行の「下の (x)」）：
- **(a) A(a)。**
  - compact：有理数 $q>0$ で $B = q\cdot\mathfrak p$ と取る。$\|\Theta_1(B_s\varphi)\|^2_\sigma \le \exp(h_{\rm main} - m\,\mathrm{rem} + \log b\cdot\mathcal B)$、$\mathcal B = fa(\log b)^3$。利得 $2\sum_p \mathrm{gain}_p\log p$ は、$q$ の中に吸わせてある。
  - snapshot：$\exp(\mathrm{main} - m\,\mathrm{rem} + 2\sum\mathrm{gain}_p\log p + B + E_{\rm comp} + \log K_{\rm cl})$ で、丸めていない。
  - よって compact の方が丸めている (iii)。
- **(b) A(b)。**
  - compact：$\forall t, y,\ \mathrm{IndexLe}(y, \#t\cdot\dim\cdot\mathcal B)$。大域の形で、丸めてあり、存在を含む述語である。
  - snapshot：$\iota$ と $\psi$ ごとに $N_{\iota,\psi}(c; y) \le p^{\#t\,\ell_p - n g_p}$ という量である。
  - よって (iii)。
- **(c) 単因子。**
  - compact：上界は $(z + \kappa m + y)\cdot|X||I|$。$z, \kappa, y$ は、数の仮定の束 `HeckeSizes` で縛った自由な数で、丸めていない。
  - snapshot：$(3c_{\rm div} + \theta m)\cdot|X||I|$ で、丸めてある。丸めない形 `…_edgeHeckeOperator` も別にある。
- **(d) jet の大きさ。**両方とも上界は次の形：
  $B\exp\bigl(C_P(q_1nn'+1)^2 + f nn'\log(2L+2) + \tfrac12\sum(\ell/L + \log\ell! + \ell\log(|\sigma c|^2/\Omega))\bigr)$。
- **(e) jet の割り切れ方（小さい非分裂の素数）。**
  - c は仮定を「零錐の上で整」`IsIntegralOnNullCone` で受け取る。s は `HasNormalForm` で受け取る。
  - 予想値は同じ：c の `couplingCount` と s の `columnBoxOverlapBound` は、どちらも $\min(t/p^e, r'+t') + r/p^e + \min(B/p^e, B')$。

## 3. 深く読んだ段

### 3.1 定理 A(b)：素数ごとの場合分け

- **compact の骨組み**（`exists_indexDvd_Bmu_divisible` の証明を全部読んだ。307 行のファイル）。
  - `allowedLoss` の場合分け：
    - $p = N$：`exists_indexDvd_fourierOp_pow`（$F^{\varrho+1}$ の像が小さい余長）と `gaugeLe_Bmu_at_N`（$N^{3mfb}$）を使う。`chain₂_pairTranslates_eq_smul_chain` が、分母 $N$ のデータの鎖を「スカラー倍 × mod $N$ のデータの鎖 ∘ $F^{\varrho+1}$」に書き換える。
    - 小さい非分裂の素数で、`IsServed`：`exists_isMarked` で印の集合 $\Lambda$ を取る。
      - 部分加群は $M_\Lambda = Y^m M + p^{j_p}M$。
      - 余長は `hasType_prod_markOperator_pow` で $3\,\mathrm{loss}\cdot\dim$ 以下。
      - 二つの部分の付値は、それぞれ `gaugeLe_Bmu_of_isMarked` と `gaugeLe_pow_jetCeil_smul` で抑える。
    - 小さい非分裂の素数で、`IsServed` でない：`mul_collisionSum_le_loss` と `gaugeLe_collisionSum` で済む。部分加群は全体。
    - それ以外：`gaugeLe_one` で、ゲージは増えない。
  - 印の素点のヘッケ作用素が鎖を通り抜けることは、`exists_hecke_transfer`、`exists_move_markOperator`、`mem_raises` が示す。
- **snapshot の骨組み**（`localSourceModule_spec` の証明を全部読んだ）。
  - 同じ四つの場合分けで、同じ定義を使う。
    - `IsExceptional` $= \chi(p)=-1 \wedge \neg(m \mid p\pm1) \wedge o_0$ 奇 $\wedge\ o_0 \le \lceil\log_p m\rceil$ で、compact の `IsServed` と同じ。
    - `collisionExponent` は compact の `jetCeil` と同じ。`loss` も同じ式。
  - 違いは三つ：
    - `allowedLoss` は $2\,\mathrm{loss}$ と $2mfb$。compact は $3\,\mathrm{loss}$ と $4mfb$。
    - 例外の素数では、印 $\Lambda$ を「全部の印」`fullMark` に固定する。
    - その上に、量の形への書き換えの層がある：座標の小行列式（`ExceptionalMinorCoordinates`、`LevelPrimeMinorCoordinates`、`SourceMinorCoordinates`、`CoordinateMinors`、`MinorNorm`、`ProjectedPoincareMinors`）。この層は、A(b) が支配する部分の中で約 1,000 行。
- **違いの種類**：場合分けそのものは (i)。量の層は snapshot が選んだ向きで、compact には無い。compact の指数は存在を含み、大域の形 (iii)。

### 3.2 例外の素数と、単因子の定理

- **compact の骨組み**（`hasType_twisted_hecke`、`exists_projector`、`HeckeSizes` の主張と証明の骨組みを読んだ）。
  - 次の三つを、`of_pairing` で組み合わせる：
    - `index_mul_finrank_excessCond_le`：インターレースの錐の体積 × 旗の数。
    - `sum_finrank_deepForms_le`：深い形式は少ない。`exists_le_weight_of_mem_deepForms`（ステパノフ）による。
    - `exists_projector`：レビ部分群の不変平均 `ClassMean.exists_mean` で作る、近い射影。
  - 両端は `exists_depth_factorization` と `IndexDvd.of_det_dvd` で扱う。
- **snapshot の骨組み**（定理の主張と、ファイルの説明を読んだ）。
  - 三段：近い逆 `nearInverse` で像がほぼ全部、ナカヤマの補題で生成元を足す、両端の余長 `exists_basis_det_dvd`。
  - 部品のフォルダ：`DeepForms`、`Pieri.RootLemma`、`InterlacingGeometry.PieriCone`、`LeviSchur`、`Averaging`、`Factorization`、`Pairing`。
- **違いの種類**：(i)。
  - 組 `TwistingData` と `FrobeniusCycle` の欄は、$p, o_0, \iota_s$、偶奇、$w^2 = p$、$p \mid \iota_{s+1}(x) - \iota_s(x)^{p^{o_0}}$、剰余体の元の数 $= P^N$ で、完全に一致する。
  - 部品の名前も一致する：`deepIndicator`、`root_lemma`、`excessCond`、`stepanov_count`。
  - Lib への依存は、compact 61 宣言、snapshot 88 宣言で、compact の方が少ない。
  - 上界の形だけは、compact の方が丸めていない（2 節の (c)）。

### 3.3 jet の評価（大きさと割り切れ方）

- **大きさ**：主張は同じ式（2 節の (d)）。証明は同じ道である（`norm_jet_le_of_isAdmissibleComb` の証明の骨組みを読んだ）：共役なテータ関数をガウスの重みの積分で表し、`exists_semilinear_isJetConjugate` を使う。(i)。
- **割り切れ方（一般の素数）**：主張は同じ。(i)。
- **割り切れ方（小さい非分裂の素数）**（compact は証明を全部、snapshot は主張とファイルの説明を読んだ）。
  - compact：
    - `exists_null_coupling_frames`（約 40 行）：各素点・各高さに行列 $M_{\sigma,h}$ を取り、相手の素点との結合 $\sum m^{p^j}m'$ を、法 $p$ と $\theta$ で消す。$\prod|\det M| \ge |\theta|^{\sum\mathrm{couplingCount}}$。
    - これに `IsIntegralOnNullCone` と階乗の付値を当てて、`norm_schurJet_le` を得る。
  - snapshot：同じ手順（「安い側を選ぶ」こと、方向の取り替え、ルジャンドル）を、次の 8 ファイル・1,462 行に分けて書く：`CongruenceCover`、`NullFrames`、`MinorDirectionJets`、`SchurEntryBounds`、`MinorJetDivisibility`、`DeductionSum`、`PredictedDivisibility`、`VacuumJetBounds`。
  - 違いの種類：(i)。ただし、正規形との受け渡しの切り方が違う（4 節の候補）。
- **合流点の三つ。**二つの版の補題は、次のように対応する。主張の形は同じ。
  - jet の大きさ：compact `norm_jet_le_of_isAdmissibleComb` ↔ snapshot・grh `sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`。
  - 標準データの割り切れ方：両方の版で `mem_raises_of_standardData`（名前も同じ）。
  - 正規形：compact `thetaProducts_normal_form` ↔ snapshot `hasNormalForm_atRoot`。

### 3.4 シーソー恒等式

- 主張は同じ形である（両方の主張を読んだ）。
- 証明は、どちらも上から下への帰納法で、各段を有限の切り口で切って開く（compact `exists_stage_cut` と `exists_isAdmissibleComb_unfolding`、snapshot `exists_positiveStageCuts`）。
- 証明本体は細部まで読んでいないので、(i) は推定である。

## 4. 簡略化の候補の一覧

| 候補 | 種類 | 減りそうな量 | 障害 | いまの書き換えとの両立 |
|---|---|---|---|---|
| 正規形から jet の割り切れ方への受け渡しを、「零錐の上で整」という性質一つにする。`HasNormalForm` から一度だけ導き、`norm_jet_minorProd_le_of_charges` の仮定をそれに替える | (i) と (ii) の境（主張の切り方） | `JetEstimates/Divisibility` の一部。数百行と推測 | 印の付いた素点と電荷 `w` の版に合わせる必要がある。compact の `norm_schurJet_le` は、電荷 `g` を持つ形で同じことをしているので、障害は小さそう（推測） | 両立する（局所、D なし） |
| 単因子、シーソー、A(b) の量の層 | (i) | — | 書き方の差なので、候補にしない | — |
| $q$ 倍で利得を吸わせる、指数を大域の存在述語にする（`IndexLe`）、`budget` で丸める、A と B をまとめる | (iii) | — | いまの版の向きと逆 | 候補にしない |

## 5. 逆向きと、同じ形で現れる主張

**snapshot（と grh）の方が自然な所。**
- **A が B の解析から独立している。**
  - snapshot は、ポアンカレ写像 `poincareAt g t` を $(t, g)$ について一般に置き、シーソー恒等式をすべての $(t, g)$ で述べる。A の閉包に、PoincareMap・BesselPoincare は 0 宣言。
  - compact の `projectedPoincare` は、`Data.poincare := filling_fits.poincareMap.1 ∘ columnCoords`（Filling/FillingTheorem:13）を通る。このため A の閉包に Filling 309、RealPlace 277、DiscreteSeries 55 宣言が入る（存在の辺を除いても同じ）。
- A(a) の誤差は丸めずに運ぶ。A(b) は素点ごとの量で述べる。素点についての和は主不等式でとる。

**二つの版に同じ形で現れる中間の主張・定義。**
- `IndexDvd` ＝ `ColengthDvd`：$\forall n,\ \forall\Phi\in M^n,\ \exists m,\ \det m \mid z \wedge \sum_k m_{ik}\Phi_k \in N$。
- `HasType` ＝ `IsOntoUpToColength`：$y(M) \subset M$ かつ、$\exists\, l \le c$ で $y(M) + p^nM$ の $M$ の中での余長が $p^l$ を割る。
- `TwistingData` ＝ `FrobeniusCycle`。印の作用素 $p^{A_l}T_{l,\mathfrak r}$（`markOperator` ＝ `scaledHeckeOperator`）。`fourierOp` ＝ `upOperator`（$\pi(D)\sum_{y,\ y_{\rm last}\in(\mathbb Z/N)^\times}\psi_N(y_{\rm last})\,\pi(\cdot)$）。
- 予想の割り切れ方の控除 $\min(t/p^e, r'+t') + r/p^e + \min(B/p^e, B')$。
- `gain`、`loss`、`collisionSum`、$j_p = \lceil 2mfa/p\rceil$。
- A(b) の四つの場合分け。
- 鎖を値の有限和に書く補題を、大きさとゲージに共通に使うこと（compact `exists_chain_eq_sum` は、ノルム関数 $N$ を引数に取る）。

**注意。**名前まで一致する所（`deepIndicator`、`root_lemma`、`IsMarked`）が多い。二つは同じ原型（Alpöge の証明）からの書き直しなので、これらは原型から受け継いだもの、と考えるのが自然である（推測）。「独立に同じ形になった」という証拠としては弱い。

## 6. compact にしか無い、うまい定義や言い換え

- **`IsIntegralOnNullCone`**（Curve/FormalParameter:101）：結合 $\sum_x Z_x^{p^j}Z_{\mathrm{pr}_j x}$ が法 $p, \theta$ で消える置き換えのもとで、$\Theta(\varpi Z)$ が次数 $B$ まで整、という性質。正規形が jet の割り切れ方に渡すものを、そのまま性質として名付けている。
- **`HeckeSizes`**：単因子の定理の数の仮定を一つの束にし、上界 $(z + \kappa m + y)$ の $z, \kappa, y$ を自由に残す。仮定の数から結論の数を出す形で、「不等式は丸めない」の参考になる。
- **`exists_rat_log_eq_and_padic_norm_eq`**：$\log q = \sum g_l\log l$ かつ $|q|_l = l^{g_l}$ となる有理数 $q$。積公式の打ち消しを一行で見せる。いまの版の向き（打ち消しは主不等式で行う）とは逆だが、解釈の節で説明に使える。
- **`IndexLe`**：素数ごとの指数 $e_l$ と、その和の上界 $\forall U,\ \sum_{l\in U} e_l \le \delta$ を一つの述語にしたもの。$e_l$ は $l$ の上のすべての $\iota$ と、すべての $\vartheta$ に共通で、行列 $u$ は $(\iota, \vartheta)$ ごとに取る。いまの版の $\ell_p = \sup_\iota$ と同じ発想を、短く書いている。

## 7. 確かでない所

- 1・2 節の数：機械の集計。支配の数は、辺の見方と、`_proof_N` を親に寄せた扱いに依存する。grh の A の支配が小さい（58 宣言）のは、C が存在の辺で A の道具に届くためで、grh の A の大きさを表していない。
- 3.1：両方の版の証明を全部読んだ。
- 3.2：compact は主張と骨組み（証明の主な `obtain` の列）を読んだ。snapshot は主張とファイルの説明だけ。「同じ部品」は、名前と説明からの判断。
- 3.3：大きさは、compact の主張と骨組み、snapshot の主張（文書の定理 thm:jetsize と照らした）を読んだ。割り切れ方は、compact の証明を全部、snapshot は主張とファイルの説明を読んだ。
- 3.4：主張だけを読んだ。(i) は推測。
- 4 節の「数百行減る」は推測。snapshot の `MinorJetDivisibility` の証明は読んでいない。
- 源の形式・ヤング図形・テータ持ち上げの段の対応（2 節の最後の二行）は、フォルダの単位での粗い対応で、宣言ごとの照合はしていない。
- Lean では何も試していない。ビルドもしていない。

作った道具（すべて作業用フォルダ /private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/compactA/ の中）：
- `counts.py`：段の閉包と支配を、三つの版で数える。
- `dom.py`：出口の組ごとの支配と閉包。
- `breakdown.py`：支配する宣言を、モジュールごとに数える。
- `folders.py`：閉包の差を、フォルダごとに数える。
- `diffcl.py`：二つの閉包の差を、モジュールごとに。
- `libuse.py`：閉包の中の Lib への依存。
- `find.py`：名前の検索。
