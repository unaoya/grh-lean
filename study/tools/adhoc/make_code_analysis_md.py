"""study/notes/code-analysis.md を作る（2026-11-28、一回だけ実行）。
mainineq-grh.tex と outline-jet.tex から、Lean のコードの分析の部分（依存の閉包、フォルダの集計、Lean での場所の表）を
tex_blocks_to_md.py で Markdown に移す。TeX の側からはその部分を外し、HTML の節「文書から移したコードの分析」へ案内する。"""
import os
import sys
sys.path.insert(0, "study/tools")
from tex_blocks_to_md import convert  # noqa: E402

M = open("study/notes/mainineq-grh.tex", encoding="utf-8").read().split("\n")
O = open("study/notes/outline-jet.tex", encoding="utf-8").read().split("\n")


def find(lines, s, start=0):
    for i in range(start, len(lines)):
        if s in lines[i]:
            return i
    raise KeyError(s)


def block(lines, a, b):
    return convert([l + "\n" for l in lines[a:b]])


parts = []
# 1. 余体積の宣言の分布
a = find(M, r"\section{余体積に関わる宣言の分布と依存}"); b = find(M, r"\section{下界の要}")
parts.append(("余体積に関わる宣言の分布と依存（grh）", block(M, a + 1, b)))
# 2. 上界と下界の性格の表（宣言の数つき）
a = find(M, r"\section{上界と下界の性格}"); b = find(M, r"\end{center}", a)
parts.append(("上界と下界の性格（宣言の数つき、grh）", block(M, a + 1, b + 1)))
# 3. 依存の閉包で見る ＋ compact 版
a = find(M, r"\subsection{依存の閉包で見る"); b = find(M, r"\section{上界の中身")
parts.append(("上界と下界の依存閉包：数論の宣言はどちらに現れるか（両版）", block(M, a + 1, b)))
# 4. 上界が Lib から使うもの
a = find(M, r"\subsection{上界が Lib から使うもの}"); b = find(M, r"\section{下界の中身")
parts.append(("上界が Lib から使うもの（grh）", block(M, a + 1, b)))
# 5. 四つの材料（閉包の大きさつき）
a = find(M, r"\paragraph{四つの材料。}"); b = find(M, r"\end{center}", a)
parts.append(("定理 C の四つの材料の閉包", block(M, a, b + 1)))
# 6. 部品の対応（フォルダ）
a = find(M, r"\subsection{部品の対応（数論幾何でない部分）}"); b = find(M, r"\subsection{良いひねりと数論幾何}")
parts.append(("下界の部品とフォルダの対応（両版）", block(M, a + 1, b)))
# 7. Lib のフォルダの中身 ＋ どこから届くか
a = find(M, r"\paragraph{Lib のフォルダの中身。}"); b = find(M, r"\subsection{上界と下界の対比}")
parts.append(("Lib のフォルダの中身と、数論幾何はどこから届くか（両版）", block(M, a, b)))
# 8. 合流点
a = find(M, r"\subsection{調べ方：二つの導出の合流点}"); b = find(M, r"\subsection{下界の主要な組の比")
parts.append(("主項の導出の合流点（両版）", block(M, a + 1, b)))
# 9. jet の道具の共有
a = find(M, r"\subsection{jet を調べる道具は共有されている}"); b = find(M, r"\subsection{jet に結びつける手続きは違う}")
parts.append(("jet を調べる道具の共有（両版）", block(M, a + 1, b)))
# 10. 手続きのフォルダの表
a = find(M, r"\subsection{jet に結びつける手続きは違う}"); a = find(M, r"\begin{center}", a); b = find(M, r"\begin{remark}[まとめ]", a)
parts.append(("jet に結びつける手続き：それぞれの側だけで使うフォルダ（両版）", block(M, a, b)))
# 11. 大枠の文書の付録
a = find(O, r"\section*{付録　Lean での場所（両版）}"); b = find(O, r"\end{document}")
parts.append(("大枠の文書（outline-jet）の各部の、Lean での場所（両版）", block(O, a + 1, b)))

L = ["# 文書から移したコードの分析\n",
     "書いたのは Claude。数学の文書（`study/notes/mainineq-grh.pdf`、`study/notes/outline-jet.pdf`）にあった、Lean のコードの分析の部分"
     "（依存の閉包、フォルダの集計、Lean での場所の表）を、HTML で読めるように移したもの（2026-11-28）。"
     "数は機械の集計、「解釈」と書いた所は推測を含む。変換は `study/tools/tex_blocks_to_md.py`、作り方は `study/tools/adhoc/make_code_analysis_md.py`。\n"]
for title, body in parts:
    L.append(f"## {title}\n")
    L.append(body)
    L.append("")
open("study/notes/code-analysis.md", "w", encoding="utf-8").write("\n".join(L) + "\n")
print(len(parts), "parts")
