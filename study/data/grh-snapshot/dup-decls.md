## grh-snapshot：宣言の重複（機械で拾ったもの）

対象：定理 8137、定義 2483（自動で作られる宣言を除く）。指紋が同じものを組にした。組は、ソースを見て確かめること。

### 主張の式が同じ定理の組（3 組、定理 6 個）

うち、同じモジュールの中の組が 0、別のモジュールにまたがる組が 3。

| 定理 | モジュール | 使う宣言の数 |
|---|---:|---:|
| `Data.CriticalPair.L_mul_inv`<br>`Data.CriticalPair.L_inv_mul` | Determinant.Chain.Moduli<br>OneLift.HeckeValues.TwistedRatio | 1<br>4 |
| `Data.targetParameter_k_sub_one_add`<br>`Data.targetParameter_sub_one_add` | UpperBound.Objects.Weights<br>UpperBound.Objects.Parameters | 2<br>2 |
| `RealPlace.realFrameGram_eq_conjTranspose_mul`<br>`RealPlace.realFrameGram_eq` | Spanning.Bessel.GramSection<br>Spanning.RemainingTerms.OneRealPlace | 2<br>3 |

### 型も値も同じ定義の組（1 組）

| 定義 | モジュール | 値の大きさ | 使う宣言の数 |
|---|---:|---:|---:|
| `Data.triangleAdjointSquareFactor`<br>`Exchange.weightedChainStepFactor` | Determinant.Chain.ChainNorms<br>Determinant.Chain.TriangleNorms | 121 | 3<br>1 |

### 値は同じで、型の指紋が違う定義の組（0 組。値の大きさが 3 以下のものは除く）

| 定義 | モジュール | 値の大きさ |
|---|---:|---:|

### 薄い包み：値の大きさが 12 以下の定義（35 個／定義 2483 個）

フォルダごと：Reduction 22、UpperBound 5、Derivatives 4、Determinant 3、Spanning 1

そのうち、使う宣言が 2 個以下のもの（0 個）。先頭 40 個：

| 定義 | モジュール | 値の大きさ | 値の先頭の定数 | 使う宣言の数 |
|---|---:|---:|---:|---:|

薄い包みの、値の先頭の定数（多い順）：`Prod` 2、`Nat.pred` 1、`Data.allowedLoss` 1、`QuadField` 1

