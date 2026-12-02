# ヤング図形（YoungDiagram）の構造と配置：下調べ

対象は `grh-snapshot/src/New/YoungDiagram`（印 snap-20261202-10）。25 ファイル、4,140 行、292 宣言（自動生成の補題は親に寄せた数）。そのうち D を取るのは 172 宣言。依存のデータは `study/data/grh-snapshot/decls.*.tsv` を使った。

作ったもの：
- まとまりの表：`/Users/sugakubunka/LEAN_Projects/grh-lean/study/tools/youngdiagram-clusters.json`（Y1〜Y8。`thetalift-clusters.json` と同じ形）。
- 作業用のファイルは `/private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/yd/` に置いた。
  - 宣言の表：`decls.tsv`（D・P、主張に出る D の量、内と外の使い手の数）。出口の一覧：`exports.{md,tsv}`。
  - D への依存：`dd-yd.{md,tsv}`、`dd-yd-logbound.tsv`。spec は `dd-yd.json`。
  - 配置の案：`layout-yd.json`、`layout-yd-indep.json`、`layout-yd-fgl-base.json`。宣言を動かす表：`split-yd.tsv`（43 行）。
  - まとまりの集計：`clusters.md`。
- Lean のソース、git、`study/data`、`study/notes` には書いていない。ビルドもしていない。

文字：$D$ は `Data P`。$\kappa(\tau)$ は `D.weight τ`。$\kappa_j(\tau)$ は `D.liftWeight j τ` $=\kappa(\tau)+(2j+1)\Delta/2$。$\Delta$ は `D.gap` $=2r^8$。$\varsigma_\tau$ は `D.targetParameter τ`。$\kappa_X(\tau,h)$ は `D.columnCount τ h`。$a_\tau$ は `firstRowExcess`。$[n]$ は `twiceBlockEntry n` の塊。$n_j=k+j(t+1)$、$r=k+m-1$、$\varrho=m/2-1$、$t=5r$。

## 結論（30 行以内）

1. **中身は八つの主題に分かれる。ヤング図形らしいのは約 3 分の 1 だけ。**
   - D なしは 120 宣言：一般の図形の勘定、HC パラメータの組み立て、行列の成分の多項式、有限 GL の型。
   - D ありは 172 宣言：添字と符号、$X_j$・$Y_m$ の重さ、図形の大きさ、二つのグリッド。
2. **出口は 163 宣言で、そのうち D を取るのは 94。**
   - 使い手：下界 77 宣言・2,988 辺、ThetaLift 79・1,144、上界 44・1,045、AF 43・685、BesselPoincare 32・324、主不等式 22・57。ほかは少ない。
   - 使われるのは、ほとんど定義である。`RowIndex`（インスタンスを含めて約 2,000 辺）、`GridIndex`、`signsY`、`paramW`、`columnCount`、`lastEntry`、`gridSigns`、`shape`、`signsW`、`chosenGL`、`e₀`。
3. **四種類の空間の定義が、四つのフォルダに散らばっている。**
   - $X_j$ の添字は Setting。重さは YD。空間 `FormX` は AF。
   - $Y_j$ の添字・符号・パラメータは YD。空間は AF。`FormY` は TL。
   - $W_j$ の符号・パラメータは YD。空間は AF。
   - $V_j$ は、添字も列の数も TL（`descentPair`）。
   - 行の列 $\varsigma$ は NumberTheory、$\kappa_j$ と $\Delta$ は Setting にある。
4. **D から実際に使うのは、ほぼ数と関数だけである。**
   - 階数 $(k,t,m)$（$r$、$\varrho$、$n_j$ はここから出る）。
   - 重さ $\kappa:\Phi\to\mathbb N$ と $\Delta/2$。
   - 長い行 $(\Phi_a, a)$。
   - 大きさの不等式。例は $\Delta\le\kappa_j$、$k+t+1\le\Delta/2$、$m\Delta+\Delta/2\le(\Delta/2)^2$。
   - レベルの素数と選んだ素点が要るのは `chosenGL`・`e₀` の系だけ（オの段。6 宣言）。
   - 主張の段は、ウが 162、エが 6、オが 4。証明の段でエが多い（定理 89）のは、`k_even`・`k_pos` などを Setting の大きさの条件から出しているためである。階数の関係を仮定とみなすと、エは 28 に減る。
5. **一般の定義を D に当てはめた形が、もうある所**：`diagramWeight`・`boxes`（Lib）、`heightOneColumns` の系、`CentreSystem.IsParam` と `gridCentres`、`goodTuples`・`tupleIdem` と `e₀`、`Shape` と `RowIndex`、`BlockIndex` と `Y`。
   - **D に直接書いてある所**：`columnCount`、`keptColumns`、`lastEntry`、`paramX`、`weightX`、`liftDiagram`、`sortedParamY`、`weightY`、`branchExponent`、`signsW`、`gridSigns`、`gridParam`、`rowMainLength`、`targetParameter`。
   - どれも、上の数と関数を引数にすれば書ける（推測。4 節の表）。
6. **有限 GL の型・冪等元は、ヤング図形の主題ではない。**
   - ラベル（平方因子を持たない多項式）と `tupleIdem` の話で、分割は出てこない。
   - `e₀` と BP の `goodIdempotentAbove` は、同じものを二度定義している疑いがある。
7. **配置の案**（6 節）。`layout_check.py` で確かめた結果は、逆向きの辺 0、独立の違反 0、分けた後のファイルの輪 0。動かすのは 43 宣言。Lean では試していない。
   - `IsSteep` は DiscreteSeries へ、`e₀` の系は AF へ出す。`targetParameter` は NumberTheory から降ろす。
   - ピエリの錐（候補 126）は、YD に置いても辺の向きには問題が無い。ただし主題の近さは弱い。
8. **丸め**：$x^{60}$（2 か所）、$(\log b)^2$、$\le M$、行の余り $(\Delta/2)^2$、$2a$、$\lceil20b\rceil$、$m\Delta$。
   - **使われていない宣言** 14（`star_inequality` の閉包の外）。
   - **名前**：フォルダ名、`LiftIndicesAndLabels`・`LabelsAndIndexTypes`・`TargetParameter.lean`、名前空間 `Exchange`・`Rows`（使い手のフォルダの名前）、`targetParameter`、`firstRowExcess`、`branchExponent`。
   - **文字**：$\kappa$ が三つの意味で使われている。$\kappa_j$ と $w_j$、$\varsigma$ と $\lambda^Y$ は、同じものが二つの文字で書かれている。

## 読んだ範囲

| 対象 | 読み方 |
|---|---|
| `LiftIndicesAndLabels`、`WeightColumns`、`GridNodes`、`RowSize`、`TruncatedDiagramCounts` | 全部（主張と証明） |
| `WeightParameters` :1–320、:395–415、`GridCentres` :1–130、`InsertBlock` :1–125 | 主張と証明 |
| ほかの 17 ファイル | 冒頭の注釈と import、主な宣言の主張（`show_decl.py`） |
| Setting の `Data` の構造体と `LiftIndices`、NumberTheory の `targetParameter`、AF の `spaceY`・`spaceW`、TL の `descentPair`、BP の `goodIdempotentAbove`、ED の `PieriCone` の冒頭 | 定義 |
| `code-quality.md` 7 節、`refactor-handoff.md`（候補 96、120、123、126、127、129〜132）、`mainInequality.tex` の `sec:MI-m-spaces`、手本の調べ二つ | 該当の節 |

## 1. 定義の一覧（式で）

**読み方：Lean の定義を読んだ。「D から使うもの」は、定義を読んで確かめ、`data_dependence.py` の主張の台と突き合わせた。**

### 1.1 添字

| 定義 | 式 | D から使うもの | 場所 |
|---|---|---|---|
| `D.X j`（Setting） | $\mathrm{Fin}(n_j-1)\sqcup\{*\}$ | $k,t$（$k=r+1-m$） | `Setting/LiftIndices:25` |
| `D.shape`、`D.RowIndex` | $\mathrm{Shape}(\varrho,X_0,*)$ の `BesselIndex`：$e_1..e_\varrho,\ X_0,\ z,\ e^*_1..e^*_\varrho$。元の数は $2\varrho+k+1=r$ | $m,r$ | `LiftIndicesAndLabels:226,233` |
| `D.basisNumber` | 上の順の番号付け $\mathrm{RowIndex}\simeq\mathrm{Fin}\,r$ | $m,r$ | :258 |
| `D.Y j` | `BlockIndex RowIndex (Fin t) j` $=\mathrm{RowIndex}\sqcup(\mathrm{Fin}\,t)^{\sqcup j}$ | $+t$ | :240 |
| `BlockIndex S T j` | $S\sqcup T^{\sqcup j}$（D なし） | — | :176 |
| `D.GridIndex z i j` | $\mathrm{RowIndex}\sqcup\{*\}^{[z]}\sqcup\mathrm{Fin}(t+[z])^{\sqcup i}\sqcup\mathrm{Fin}(t-[z])^{\sqcup j}$。元の数は $r+[z]+i(t+[z])+j(t-[z])$ | $m,r,t$ | `GridNodes:34` |
| $V_j$ の添字（TL） | $\mathrm{RowIndex}\sqcup\mathrm{Fin}\,t$ | — | `ThetaLift/RowLiftData:72` |

### 1.2 符号

| 定義 | 式 | D から使うもの | 場所 |
|---|---|---|---|
| `entrySign o j a` | $(-1)^{o+a+\min(a\dot-o,\,j)}$（D なし。名前空間だけ `Data`） | — | `LiftIndicesAndLabels:303` |
| `gridSigns z o i j` | 番号 $n$ の基の添字には `entrySign o j (n+1-k)`。足した塊はすべて $+1$ | $k,r$（番号） | `GridNodes:62` |
| `signsY j` | `gridSigns false 0 0 j`：$\varepsilon_j(n)=(-1)^{a+\min(a,j)}$、$a=(n+1-k)_+$。負の個数は $\lfloor(m-j)/2\rfloor$（`negCount_gridSigns`） | $k,r,m$ | :117 |
| `signsW j i` | 番号 $\ge k+j-1$ のとき $-1$、それ以外は $+1$ | $k,m,r$ | `LiftIndicesAndLabels:326` |
| $X_j$、$V_j$ | すべて $+$（標準の空間） | — | AF、TL |

### 1.3 パラメータ（2 倍したもの）

| 定義 | 式 | D から使うもの | 場所 |
|---|---|---|---|
| `targetParameter τ i` | $\varsigma_\tau(i)=k/2-1-i$（$i+1<k$ のとき）、それ以外は $\Delta/2-\kappa_{i+2-k}(\tau)$ | $k,\kappa,\Delta$ | **NumberTheory**`/Fields/LiftWeightsLevelsAndTwists:159` |
| `paramW τ i` | $2\varsigma_\tau(\mathrm{num}\,i)$ | $+$番号 | `LiftIndicesAndLabels:295` |
| `gridParam z o i j τ` | 基 $n$ には $2\varsigma_\tau(n)$。上の塊 $l<i$ の位置 $b$ には $2\kappa_{l+1}+t-1-2b$。下の塊 $l<j$ には $t-1-2(\kappa_{l+1+o}+[z])-2b$。そのうえで $z$ なら全体に $+1$、$z$ でなく $i+j$ が奇数なら全体に $-1$ | $k,t,r,\kappa,\Delta$ | `GridNodes:71` |
| `paramY j` | `gridParam false 0 0 j` | 同上 | :121 |
| `gridCentres τ z` | 中心は $\pm\kappa_{l+1}(\tau)$（$l<m$）、長さは $t\pm[z]$、幹は $\{2\varsigma_\tau(n)+[z]\}_{n<r+[z]}$ | $m,t,r,\kappa,\Delta,k$ | `GridCentres:96` |
| `gridWeight c l n τ` | $\lfloor(\lvert n\rvert+[\lnot c])/2\rfloor-\kappa_{l+1}(\tau)$ | $\kappa,\Delta$ | `GridNodes:128` |

### 1.4 重さと列

| 定義 | 式 | D から使うもの | 場所 |
|---|---|---|---|
| `columnCount τ h` | $\kappa_X(\tau,h)=a[\tau\in\Phi_a]$（$h=1$）、$\kappa_1(\tau)-\lfloor(k+t+1)/2\rfloor$（$h=k$）、$\Delta-(t+1)$（$h>k$ かつ $t+1\mid h-k$）、それ以外は $0$ | $\Phi_a$（$q_0$ を法とした類）、$a$、$k,t,\Delta,\kappa$ | `WeightColumns:30` |
| `firstRowExcess τ` | $a_\tau=a[\tau\in\Phi_a]$ | $\Phi_a,a$ | :70 |
| `keptColumns h` | $h\ge k$ かつ $t+1\mid h-k$ のとき $\Delta/2-(t+1)/2$、それ以外は $0$ | $k,t,\Delta$ | :49 |
| `columnsY τ h` | $\mathrm{kept}(h)+(\kappa_X(\tau,h+1)-\mathrm{kept}(h+1))$ | 上の二つ | :54 |
| `lastEntry j τ` | $0$（$j=0$）、それ以外は $\lfloor n_{j-1}/2\rfloor-\kappa_j(\tau)$ | $k,t,\kappa,\Delta$ | `WeightParameters:78` |
| `paramX`、`weightX`、`liftDiagram`、`sortedParamY`、`weightY` | $2\lambda^X=[k]+(2a_\tau,0..)$ と $-2\kappa_i+[t+1]$ を並べたもの、$\mu(X_j)=(2\lambda^X-[n_j])/2$、など。外の使い手は 0〜1 で、中の道具 | 同上 | :83–309 |
| `branchExponent τ` | $\lvert\mu(X_m)\rvert-\lvert\mu(Y_m)\rvert$（$=a_\tau-m\Delta/2$。`branchExponent_eq`） | 同上 | `Weights:27` |

要の等式：`weightX_eq`（$\mu(X_j)_p=\mathrm{lastEntry}+\sum_{p<u<n_j}\kappa_X(\tau,u)$）、`weightY_eq`（同じ形を `columnsY` で）、`liftDiagram_eq_sum_columnCount`。

### 1.5 行の長さと、図形の数え上げ

| 定義 | 式 | D から使うもの | 場所 |
|---|---|---|---|
| `diagramWeight N κ`（Lib） | $(\tau,i)\mapsto\sum_{i<h<N_\tau}\kappa(\tau,h)$ | — | `Lib/Adelic/Hecke/WeightsAndPolynomials:90` |
| `rowMainLength τ i` | $[i=0]\,\kappa_X(\tau,1)+[i<k]\,\kappa(\tau)$ | $k,\kappa,\Phi_a,a$ | `RowSize:42` |
| `rowSizeSum j` | $\sum_\tau\sum_{i<n_j}s_\infty\big(\mathrm{diagramWeight}(n_{j+1},\kappa_X)(\tau,i)\big)$。$s_\infty$ は `jetSize`（$M$、$\Omega$ を使う） | $+M,\Omega$ | :83 |
| `rowSizeBoxCost`、`rowSizeSlack` | $\log(2a+1)+\log(M/\Omega)$ と $m\,f\,\mathrm{cost}\,(b+\lfloor a/x_1\rfloor+n_m(\Delta/2)^2)$ | $+b,x_1,f$ | :113,118 |
| `heightOneColumns κ N τ`、`lowColumnCount`、`lowBoxCount`、`eraseHeightOne` | $\kappa(\tau,1)$、$\sum_{h<N,h\ne1}\kappa(\tau,h)$、$\sum_{h<N,h\ne1}h\kappa(\tau,h)$、$S$ の素点で高さ 1 の列を除く（D なし） | — | `TruncatedDiagramCounts:25–37` |
| `boxes κ N`（Lib） | $\sum_\tau\sum_{h<N}h\,\kappa(\tau,h)$ | — | `Lib/Weil/ThetaExpansions/ThetaJets:110` |

### 1.6 型と冪等元

| 定義 | 式 | D から使うもの | 場所 |
|---|---|---|---|
| `IsPrimitivePolynomial r c`、`IsAllowedPolynomial M r c`、`goodTuples M r` | ラベルで既約、位数 $q^r-1$ の根を持つ／$M$ 乗根を根に持たない／全部が許され、どれか一つが原始的（D なし） | — | `LiftIndicesAndLabels:60–141` |
| `chosenGL` | $\prod_{(i,w)}\mathrm{GL}_{\mathrm{RowIndex}}(\mathbb F_w)$。$w$ は $p_0$、$p_1$ の上の選んだ素点 | $p_i$、$\pi_M$、$E$、$r$ | :333 |
| `e₀` | $\sum_{c\in\mathrm{goodTupleFamilies}}\mathrm{tupleIdem}(c)$。各 $p_i$ で `goodTuples`$(q_2,r)$ | $+q_2$ | :365 |
| `goodIdempotentAbove i`（BP） | $\sum_{c\in\mathrm{goodTuples}(q_2,r)}\mathrm{tupleIdem}(c)$。$p_i$ の上だけ | `D.filling.chosenPlaces` | `BesselPoincare/GoodTypes:23` |

### 1.7 グリッドと番号付け

`gridBlocks o i j` $=\{\mathrm{inl}\,l:l<i\}\cup\{\mathrm{inr}\,l:o\le l<o+j\}$（D なし）。`gridDiagEquiv j : GridIndex false j j ⊔ * ≃ GridIndex true j j`（符号の繊維を順に合わせる）。`steepNumbering z : InitIndex 0 ⊔ Fin(2ϱ+2+[z]) ≃ GridIndex z 0 0`。`gridHarmonic` は $\prod_\tau$ `jointHarmonic`（体 $E$ を使う）。

## 2. 出口

**読み方：機械の集計（`folder_exports.py` と自作の集計。辺は共有の `_proof_N` を除いた）。**

### 2.1 使い手ごとの数

| 使い手 | 宣言 | 辺 | 主に使うもの |
|---|---:|---:|---|
| LowerBound | 77 | 2,988 | `RowIndex`・`GridIndex`（とインスタンス）、`gridSigns`、`signsW`、`gridParam`、`gridDiagEquiv`、`stackedDetProd` |
| ThetaLift | 79 | 1,144 | `RowIndex`、`Y`、`BlockIndex`、`lastEntry`、`columnCount`、`columnsY`、`signsY`、`paramY`、`CentreSystem` |
| UpperBound | 44 | 1,045 | `Y`、`RowIndex`、`columnCount`、`signsY`、`lastEntry`、`lowColumnCount` の系、`rowSizeSum` |
| AutomorphicForm | 43 | 685 | `RowIndex`、`columnCount`、`paramW`、`lastEntry`、`signsY`、`e₀` |
| BesselPoincare | 32 | 324 | `shape`、`paramW`、`signsY`、`columnCount`、`ϱ` の大きさ |
| MainInequality | 22 | 57 | `shape`、`signsY`、`chosenGL`、`paramW`、`hasGap_signsY_paramW` |
| GoodTwists | 16 | 19 | `IsPrimitivePolynomial`、`stackedDet` |
| JetEstimates | 8 | 44 | `eraseHeightOne`、`lowColumnCount`、`lowBoxCount`、`heightOneColumns`、`minorProd`（D なし） |
| Exchange | 7 | 21 | `stackedDetProd`、`detFromCols*`（D なし） |
| DiscreteSeries | 6 | 34 | `IsSteep` の全部 |
| PoincareMap | 1 | 3 | `IsSteep` |

まとまりごと（宣言／辺）：
- Y5 添字：LB 26/1,564、TL 20/802、UB 16/719、AF 22/518、BP 16/237。
- Y8 グリッド：LB 33/1,312、TL 16/99、BP 13/58、UB 4/77。
- Y6 重さ：TL 22/189、UB 5/160、AF 7/109。
- Y7 大きさ：UB 19/89、JetEstimates 6/37。
- Y2：TL 18/51、DiscreteSeries 6/34。
- Y3：LB 7/41、Exchange 7/21。
- Y1：LB 8/24、AF 4/10。
- Y4：2。

### 2.2 四種類の空間が、どこで定義されているか

| 空間 | 添字 | 符号 | 重さ・パラメータ | 空間・形式 |
|---|---|---|---|---|
| $X_j$ | Setting `X`、`InitIndex` | （標準） | YD `columnCount`、`lastEntry`（`weightX_eq`）。TL `isLiftWeight_columnCount` | AF `FormX`（`SourceForms:26`）、`levelX` |
| $Y_j$ | YD `Y`、`RowIndex`（Lib `Shape`）、AF `indexEquivY` | YD `signsY`（GridNodes） | YD `paramY`。$Y_m$ は YD `columnsY`・`weightY`。TL `isHCParam_paramY` | AF `spaceY`（GradedLiftSpaces:121）。TL `FormY`（RowChain:114） |
| $W_j$ | YD `RowIndex` | YD `signsW` | YD `paramW`（$\varsigma$ は NumberTheory） | AF `spaceW`（:205） |
| $V_j$ | TL `descentPair`（$\mathrm{RowIndex}\sqcup\mathrm{Fin}\,t$） | （標準 `stdSpace`） | TL `descentPair.colsPlus`・`colsMinus`（$\varsigma$、$\kappa_j$ から） | TL `DescentPair.FormV` |

材料は 5 フォルダにまたがる：Setting（$n_j$、$\kappa_j$、$\Delta$、$\varrho$）、NumberTheory（$\varsigma$）、YD、AF、TL。

## 3. 主題の切れ目

**読み方：機械の集計（`cluster_deps.py`、自作の集計）。主題の判断は、冒頭の注釈と定義を読んだもの。**

### 3.1 まとまり

| まとまり | ファイル | 行 | 宣言 | D | 外へ | 主題 |
|---|---|---:|---:|---:|---:|---|
| Y1 一般の図形の勘定 | `RegularParameters/*`、`ProductsOfMinors` | 315 | 19 | 0 | 10 | $\kappa$ の関数、HC パラメータから重さ、シューア係数 |
| Y2 パラメータの組み立て | `InsertBlock`、`SteepParameters` | 374 | 47 | 0 | 24 | 中心の系（`CentreSystem`）、急なパラメータ（`IsSteep`）。離散系列の主題 |
| Y3 行列の成分の多項式 | `DeterminantProducts/*` | 252 | 12 | 0 | 10 | 積み重ねた行列式、両側の代入 |
| Y4 有限 GL の悪い型 | `BadTypeCoefficients` | 280 | 6 | 0 | 1 | Green の次数公式、原始多項式の数 |
| Y5 添字・符号・型（D） | `LiftIndicesAndLabels`、`LabelsAndIndexTypes`、`LiftRanks` | 486 | 44 | 26 | 33 | 4 つの主題が混ざる（3.3） |
| Y6 $X_j$・$Y_m$ の重さ（D） | `WeightColumns`、`WeightParameters`、`Weights`、`SourceDiagramBoxes` | 721 | 58 | 56 | 28 | 列の本数、最後の成分、分岐 |
| Y7 図形の大きさ（D） | `RowSize`、`TruncatedDiagramCounts`、`MarkedDiagramCounts` | 446 | 27 | 21 | 19 | 行の長さ、箱の数の上界 |
| Y8 二つのグリッド（D） | `GridNodes`、`GridInterlacing`、`GridCentres`、`Parameters`、`TargetParameter`、`SteepNumbering` | 1,266 | 79 | 69 | 38 | $Y$・$\tilde Y$ の格子の節点、パラメータの対応、交錯 |

### 3.2 まとまりの間の辺（$A\to B$ は「$A$ が $B$ を使う」）

- Y8 → Y2（49）、Y5（54）。Y7 → Y6（27）、Y5（1）。Y6 → Y5（1）。Y4 → Y5（9。`IsPrimitivePolynomial` などが Y5 のファイルにあるため）。
- **Y6・Y7（重さと大きさ）と Y8（グリッド）の間は 0 本。**重さの側は、Y5 もほとんど使わない。Setting と NumberTheory（`targetParameter`）だけで書けている。
- Y1・Y2・Y3 は、YD の中のどれも使わない（Lib だけ）。

### 3.3 混ざったファイル

| ファイル | 中身 |
|---|---|
| `LiftIndicesAndLabels`（44） | 原始・許される多項式と `goodTuples`（D なし 10）、`BlockIndex`（D なし 6）、$Y_0$・$Y_j$・$W_j$ の添字・番号・符号・パラメータ（D 16）、`entrySign`（D なし 2）、`chosenGL`・`e₀`（D、オ 6） |
| `TruncatedDiagramCounts`（16） | 一般の列と箱の数 6 と、`D.columnCount` への当てはめ 10 |
| `GridCentres` | 一般の `gridBlocks` 4 と、D の中心 15 |
| `GridInterlacing` | 一般の算術 3（`sum_ite_lt_*`、`max_min_*`）と D 9 |
| `WeightParameters` | 一般の `twiceBlockEntry` 2 と D 30 |
| `GridNodes` | `entrySign_eq_ite`（D なし）と D |

### 3.4 一般の組合せ論と、D への当てはめ

- **一般（どの図形でも）**：
  - `diagramWeight`・`boxes`・`FitsRanks`（Lib）。
  - Y1：`sum_diagramWeight_eq_boxes`、`weightsOfRegularParameter_spec`、`boxes_le_card_mul_of_isHCParam`、`minorProd_eq_sum`。
  - TruncatedDiagramCounts の 6、`twiceBlockEntry`。
  - `CentreSystem` とその `isBlockRule_insert_of_down`・`_neg_insert_of_up`。
- **当てはめ（このデータの $\kappa_X$、$\varsigma$、添字）**：Y5〜Y8 の全部。
- **有限 GL の型（Y4 と、Y5 の多項式 10）はヤング図形の主題ではない。**
  - 主張に出るのは、ラベル（モニックで平方因子を持たず $c(0)\ne0$ の多項式）と、Lib の `tupleIdem`・`labelChar` である。分割・列・箱は出てこない。
  - 一般の GL$_n(\mathbb F_q)$ の型は、分割に値を取る関数で番号付けられる。しかしここでは「全部が $(1)$」の場合だけを使っている（推測。Lib の `labelChar` の中は読んでいない）。
  - 置き場所の候補は二つ。多項式の数え上げなら NumberTheory/Polynomials。型と冪等元なら、`goodIdempotentAbove` と一緒の場所。

## 4. D なしにできるか

**読み方：定義を読んで、推測した。Lean では書いていない。数は `data_dependence.py` の機械の集計。**

| 定義 | D の代わりに取るもの | 今の形 |
|---|---|---|
| `RowIndex`、`basisNumber`、`shape` | $\varrho$、$X_0$ の添字（$k$ 個） | Lib `Shape` の当てはめ（一般の形あり） |
| `Y j`、`GridIndex` | 基の添字の型、$t$ | `BlockIndex` の当てはめ（一般の形あり） |
| `signsW j` | 番号付け $\mathrm{num}:\iota\simeq\mathrm{Fin}\,r$、$k$ | D に直接 |
| `gridSigns`、`signsY` | 番号付け、$k$（`entrySign` はもう一般） | D に直接（中身は一般の `entrySign`） |
| `targetParameter` $\varsigma$ | $k$、$\kappa(\tau)$、$\Delta/2$ | D に直接 |
| `paramW`、`gridParam`、`paramY`、`gridCentres`、`gridWeight` | 番号付け、$t$、$\varsigma_\tau:\mathbb N\to\mathbb Z$、$w:\mathbb N\to\mathbb N$（$w_l=\kappa_l(\tau)$） | `gridParam` は D に直接。対応は `isParam_gridParam`（一般の `CentreSystem.IsParam` の当てはめ） |
| `columnCount`、`keptColumns`、`columnsY`、`lastEntry`、`firstRowExcess` | $(k,t,\Delta)$、$\kappa:\Phi\to\mathbb N$、$a_\tau:\Phi\to\mathbb N$ | D に直接。ただし外から使われるのは、この 5 つと `branchExponent` だけ |
| `paramX`、`weightX`、`liftDiagram`、`sortedParamY`、`weightY` | 同上 | 中の道具（外の使い手は 0〜1） |
| `rowMainLength`、`rowSizeSum` | $\kappa_X$、$N=n_{j+1}$、$k$、$\kappa$、関数 $s$ | `diagramWeight` の当てはめ（一般の形あり）。$s_\infty$ が D（$M,\Omega$） |
| `lowColumns_le` の系 | $\kappa_X$、$N$、上界の数 | 一般の `lowColumnCount` の当てはめ |
| `e₀`、`chosenGL` | 有限体の族 $k_w$、添字の型 $n$、$M=q_2$ | `goodTuples`・`tupleIdem` の当てはめ（一般の形あり）。D は素点のためだけ |
| `steepNumbering` | $k$、$\varrho$、番号付け | D に直接 |

小さな束の案（7.2 の形。推測）：
- **階数の束**：$k,t,m$。$r=k+m-1$、$n_j$、$\varrho$ はここから定義する。偶奇の条件（$k$ は偶数、$t$ は奇数、$m$ は偶数）を付ける。
- **重さの束**：$\Phi$、$\kappa$、$\Delta/2$。$\kappa_j$ と $\varsigma$ を定義する。
- **長い行の束**：$\Phi_a$、$a$。
- **大きさは、使う定理の仮定に置く**：$k+t+1\le\Delta/2$、$\Delta\le\kappa_{l+1}$、$\Delta^2\le\kappa_0$、$500(N+N')^3+t+2\le\Delta$ など。

主張の段は、ウが 162、エが 6、オが 4。オは `e₀` の系の 4 と `jetSize` の 2（`jetSize_zero`、`sum_range_jetSize_add_eq`。$M$ を通るため）。

## 5. 境目

**読み方：機械の集計。直接の依存が Setting・NumberTheory・YD だけの、上のフォルダの宣言を拾った。行き先の案は推測で、6 節の layout では一部だけ試した。**

### 5.1 ここにあるが、外に置くべきもの

| 宣言 | 数 | 行き先の案 | 理由 |
|---|---:|---|---|
| `DiscreteSeries.IsSteep` と補題 | 6 | `New/DiscreteSeries` | 使い手は DiscreteSeries と PoincareMap。Lib だけを使う（layout で確かめた） |
| `chosenGL`、`goodTupleFamilies`、`mem_*`、`e₀`、`isCentralProj_e₀`、`hyperplaneSum_mul_e₀` | 6 | AF（`goodIdempotentAbove` の隣） | レベルの素数と選んだ素点の話。`e₀` は $\bigotimes_i$ `goodIdempotentAbove i` と同じもの（BP `levelRepresentation_goodIdempotentAbove_eq`）。7.4 の二重の定義の疑い |
| 有限 GL の型（多項式 10 ＋ `BadTypeCoefficients` 6） | 16 | NumberTheory/Polynomials か、型の置き場所 | 3.4。下の層に置いても辺の向きに問題は無い（`layout-yd-fgl-base.json`。逆向き 0）。`BadTypeCoefficients` の NumberTheory の import 2 は使われていない |
| `CentreSystem`（`InsertBlock`） | 41 | YD のサブディレクトリ、または DiscreteSeries | 主題は HC パラメータの塊の挿入（Lib `BlockRule` の上）。ヤング図形ではない |

### 5.2 上から、ここへ降ろすもの

| 宣言 | 今 | 理由 |
|---|---|---|
| `targetParameter`、`_eq`、`_sub_one_add` | NumberTheory `LiftWeightsLevelsAndTwists` | NumberTheory の中の使い手は、この 2 補題だけ。降ろしても逆向き 0（確かめた） |
| `isLiftWeight_columnCount`、`branchingColumnSplit` | TL `ColumnLiftData` | 主張は YD と Lib の `IsLiftWeight` だけ |
| `isHCParam_paramY` ＋ `card_Y_m` | TL `RowLiftData`、AF `LiftTowerGrading` | 主張は `columnsY`・`lastEntry`・`paramY` だけ（重さとグリッドの橋）。候補 127 は AF へとしたが、YD の方が合う（推測） |
| `card_Y_le`、`paramW_lt_iff`、`card_filter_basisNumber`、`card_rowIndex_sum_fin`、`descentCentres`、`inclY` | TL `RowLiftData` | 添字と中心の系だけ |
| `paramsCorrespond_paramY`、`instNonemptyY` | TL `RowChain` | 同上 |
| `negCount_gridSigns_add` ほか 3、`card_gridIndex_square`、`subdiagonal*`、`two_mul_card_gridIndex_zero_lt` | LB | グリッドの符号と階数だけ |
| `sum_card_boxes_le`、`DiagramWeightBounds`、`columnBoxOverlapBound` | UB、JetEstimates | 列と箱の勘定（後の二つは D なし） |
| `columnWeylRank`、`liftWeight_add_columnCount_le`、`abs_paramW_le`、`card_X₀` | AF、BP | 同上 |
| `descentPair.colsPlus`・`colsMinus` の式 | TL | $V_j$ の列の本数。YD に関数として置けば、四つの空間の重さが一か所で読める |

### 5.3 今日の依頼で、ここが受け皿に挙がっているもの

- **ピエリの錐と層の体積（候補 126）**：
  - D なし。`Lib.Base` だけを使う。使い手は ElementaryDivisors だけ。
  - 中身は実数のベクトルの交錯の不等式と、錐の体積である。「交錯」は `gridParam_interlace` と同じ言葉だが、図形は出てこない。
  - YD の General に置いても、逆向き 0（確かめた）。主題として合うのは弱い。ED/General に残す方が自然と見る（推測）。
- **`goodIdempotentAbove`（候補 123）**：
  - 中身は $\sum_{c\in\mathrm{goodTuples}}\mathrm{tupleIdem}(c)$ で、D は体と $r$ のためだけに使う。
  - D なしの一般の定義を `goodTuples` の隣に置き、`e₀` と `goodIdempotentAbove` をその当てはめにする形を勧める。
  - ただし、置き場所は「有限 GL の型」の場所で、ヤング図形ではない。
- **行列の多項式（候補 120）**：
  - もう `DeterminantProducts/` として入っている。
  - `firstColsCoord` は Lib のシューア行列 `schur`・`nablaBasis` を使う。`ProductsOfMinors` と同じ「シューア係数」の主題なので、YD の一般の部分に置くのは合う。`stackedDet` そのものは線形代数である。

## 6. 配置の案

**読み方：依存のデータの上で `layout_check.py --drop-shared-proofs --split` を使って確かめた。Lean では試していない。**

```
New/YoungDiagram/
  General/     D なし（76）：ColumnCounts（heightOneColumns, lowColumnCount, lowBoxCount, eraseHeightOne, boxes_eq_sum）,
               BlockIndex, Signs（entrySign）, Blocks（twiceBlockEntry）, RegularParameters, SchurCoefficients
               （ProductsOfMinors, DeterminantProducts）, 算術 3（GridInterlacing から）
  Parameters/  D なし（45）：CentreSystem（いまの InsertBlock）, GridBlocks（GridCentres から 4）
  FiniteGL/    D なし（16）：Labels（多項式 10）, BadTypes（いまの BadTypeCoefficients）← 外へ出してもよい
  Indices/     D（26）：shape, RowIndex, Y, basisNumber, signsW, paramW, card_X, rowIndexOfNumber,
               TargetParameter（NumberTheory から 3）
  Weights/     D（56）：WeightColumns, WeightParameters, Weights, SourceDiagramBoxes
  Sizes/       D（21）：RowSize, TruncatedDiagramCounts の D の部分, MarkedDiagramCounts
  Grids/       D（71）：GridNodes, GridInterlacing, GridCentres, Parameters, TargetParameter.lean, SteepNumbering
  順：General < Parameters < FiniteGL < Indices < Weights < Sizes < Grids
外へ：IsSteep → New/DiscreteSeries、e₀ の系 6 → AutomorphicForm（GoodTypes）
```

確かめたこと（`layout-yd.json`、`split-yd.tsv`。43 宣言を動かす）：
- **逆向きの辺 0、分けた後のファイルの輪 0。**
- **独立の検査**：{General}、{Parameters}、{FiniteGL} の間は 0。{Weights, Sizes} と {Grids} の間も 0（`layout-yd-indep.json`）。
- ピエリの錐を General に入れても、逆向き 0（ED を YD の上に置いた場合）。
- 分けない場合（ファイルの単位）の逆向きの辺は 5（宣言の対 9）。全部が `BadTypeCoefficients` → `LiftIndicesAndLabels`（多項式の述語）である。
- 直下に出口のファイルは置かない。出口はほとんど定義で、中で使われるからである（手本と同じ判断）。
- 5.2 の「降ろすもの」は、`targetParameter` のほかは layout で試していない。

## 7. 丸め、使われていない宣言、名前、文字

**読み方：丸めは、証明を読んだ所（`RowSize`、`TruncatedDiagramCounts`）と、機械で拾った比較の場所（`dd-yd-logbound.tsv`）。使われていない宣言は機械の集計。名前と文字は、主張と docstring を読んだ範囲。**

### 7.1 丸め（7.3.1）

| 宣言 | 丸める前 | 丸めた形 |
|---|---|---|
| `lowColumns_le` | $\kappa_1(\sigma)+n_{j+1}\Delta$ | $\kappa(\sigma)+x^{60}$（$\kappa_1\le\kappa+x^{42}$ も NumberTheory の丸め） |
| `lowBoxes_le` | $k\kappa_1+\binom{n_{j+1}}2\Delta$ | $k\kappa(\sigma)+x^{60}$ |
| `one_add_logb_boxes_le` | $1+2\log(fa+fM+1)$。低い箱 $\le M$ も丸め | $(\log b)^2$ |
| `diagramWeight_le_rowMainLength_add_halfGap_sq` | 行 $\le$ 主な長さ $+m\Delta+\Delta/2$ | $+(\Delta/2)^2$ |
| `rowMainLength_add_halfGap_sq_le` | $\kappa_X(\tau,1)+\kappa+(\Delta/2)^2$、$\kappa\le b+\lfloor a/x_1\rfloor$ | $2a$ |
| `rowSizeSlack` | 列 $j$ ごとの $n_j$ | どの $j$ でも $n_m$ |
| `liftDiagram_le` | $j\Delta$ | $m\Delta$ |
| `abs_gridParam_le` | — | $\lceil20b\rceil$（丸める前の量は読んでいない） |
| `mul_card_gridIndex_add_pow_three_le` | — | $500(N+N')^3\le\Delta-t-2$（使い手の要る形か、選んだ数かは確かめていない） |
| `ϱ` の大きさのインスタンス | — | $\log x/2+2$、$-4$ |

丸めない形の手本になる所：`re_coeff_one_sub_sum_tupleIdem_le`。$\varepsilon$、$L$、$q$、$r$、$M$、$f$ を仮定に取って、$f\varepsilon+e^{-L}$ を返す。

### 7.2 使われていない宣言（`star_inequality` の閉包の外）

- `basisNumber_inl_val`、`_indexX₀_init_val`、`_indexX₀_last_val`、`_z_val`、`_inr_inr_val`（使い手 0。`@[simp]` は付いていない）。
- `basisNumber_rowIndexOfNumber_of_lt`、`_of_ge`（0）。`_val`（使い手 2 だが、閉包の外）。
- `boxes_sub_boxes_eraseHeightOne`、`lowColumnCount_eraseHeightOne`（0）。`lowBoxCount_eraseHeightOne`（1、閉包の外）。
- `Exchange.columnGaps_cons`、`Exchange.regularParameterMinimum_le_zero`（0）。

使っていない import（宣言の辺で 0）：
- YD の中で 13：`BadTypeCoefficients` → NumberTheory 2、`DeterminantProducts` → Lib 3、`WeightColumns` → `LiftWeightsLevelsAndTwists`、同じまとまりの中で 6。
- 外から YD への import で、使っていないもの 110。

### 7.3 使い道・由来で付けた名前、中身と合わない名前

- **フォルダ「YoungDiagram」**：中身の約 3 分の 1（Y1・Y6・Y7、約 104 宣言）だけがヤング図形である。
  - 残りは、HC パラメータとグリッド（約 126）、空間の添字と符号（44）、有限 GL の型（16）、行列の多項式（12）。
  - 中身に合う名前の例は「持ち上げの列の空間の組合せのデータ（添字・符号・重さ・パラメータ）」。分けるなら、ヤング図形（General、Weights、Sizes）と、パラメータ（Parameters、Grids、Indices）の二つ。
- **ファイル**：
  - `LiftIndicesAndLabels`（4 つの主題）。
  - `LabelsAndIndexTypes`（ラベルは無い。中身は `rowIndexOfNumber` だけ）。
  - `LiftRanks`（中身は `card_X` だけ）。
  - `TargetParameter.lean`（`targetParameter` 自体は NumberTheory にある。中身は `paramW` の間隔と $\varrho$ の大きさ）。
  - `Parameters.lean`（グリッドの対応）、`InsertBlock`（中身は `CentreSystem`）、`BadTypeCoefficients`。
- **名前空間**：`RegularParameters` の `Exchange.*`、`DeterminantProducts` の `Rows.*`（どちらも使い手のフォルダの名前）、`Data.entrySign`（D を取らない）、`Shape.BesselIndex`（$Y_0$ の添字を、使い道のベッセルで呼んでいる）。
- **宣言**：
  - `targetParameter`（役目の名前。中身は行の列 $\varsigma$）。
  - `firstRowExcess`（中身は高さ 1 の列の本数 $a_\tau$）。
  - `branchExponent`（中身は $\lvert\mu(X_m)\rvert-\lvert\mu(Y_m)\rvert$）。
  - `rowSizeSlack`・`rowSizeBoxCost`、`liftDiagram`、`gridHarmonic`、`keptColumns`。

### 7.4 文字の重なり（7.5）

- $\kappa$：重さ `D.weight`、列の本数の関数（Lib・Y1）、Lib `Shape.κ`（$X_0$ の添字の型）。
- 同じものに二つの文字：$\kappa_j$（`WeightParameters`）と $w_j$（`GridCentres`・`paramW`）は、どちらも `liftWeight`。$\varsigma$（`RowLiftData`）と $\lambda^Y$（`WeightParameters`）は、どちらも `targetParameter`。
- $k$：階数 `D.k` と、有限体 `k`（`IsPrimitivePolynomial`）。
- $n$：階数 $n_j$、添字の型 `n`、基の番号 $n$（`gridSigns`）。
- $a$：`D.a` と、`entrySign` の超過 $a$。
- $b$：`D.b` と、塊の中の位置 $b$。
- $M$：レベル `D.M` と、$M$ 乗根（`goodTuples` の $M=q_2$）。
- $h$：高さと、`IsSeparated h`（間隔）。$h_2$ は `halfGap`（`paramW` の docstring）。
- $r$：`D.r` と、多項式の次数 $r$（当てはめでは一致する）。

## 確かでない所

- 証明を読んだのは、「読んだ範囲」の表の所だけ。
  - `GridInterlacing`、`Parameters`、`SteepNumbering`、`Weights`、`MarkedDiagramCounts`、`RegularParameters`、`DeterminantProducts` は、主張だけ読んだ。
  - `abs_gridParam_le`（$\lceil20b\rceil$）と `mul_card_gridIndex_add_pow_three_le`（$500(\cdot)^3$）が丸めかどうかは、確かめていない。
- 「D なしにできる」（4 節）は、定義を読んだうえでの推測である。束の切り方、大きさの不等式をどの定理の仮定に置くかは、Lean で試していない。
- 配置の案の「逆向き 0・独立 0・輪 0」は、宣言の依存のデータの上だけで確かめた。次の点は確かめていない：import の実際の変更、名前空間、`private`・インスタンス・`variable` の移動、Lean のビルド。5.2 の降ろす候補は、`targetParameter` 以外は layout に入れていない。
- 有限 GL の型を「ヤング図形の主題ではない」としたのは、主張に分割が出ないことによる。Lib `labelChar`・`tupleIdem` の中は読んでいない。
- `e₀` と `goodIdempotentAbove` の二重の定義の疑いは、二つの定義と、BP の補題の主張から判断した。`D.ChosenPlace` と `D.filling.chosenPlaces` が同じ集合かは、確かめていない。
- 使っていない import と使われていない宣言の判断は、宣言の辺だけによる。記法・インスタンス・simp で要る可能性は残る。
- `mainInequality.tex` の `def:MI-spaces` の場所の行番号が、この印とずれている：`signsY` は GridNodes:106 でなく :115、`entrySign_eq_ite` は :49 でなく :53。
- 符号の個数は二つの形で書かれている。Lean の `negCount_gridSigns` は $\lfloor(m-j)/2\rfloor$、文書は $\lceil(m-1-j)/2\rceil$ で、値は同じである。
