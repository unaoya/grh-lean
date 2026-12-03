"""テータ持ち上げがこの証明のどこにどう現れるか。読むだけ。

使い方：python3 -I study/tools/theta_lift.py [grh|grh-compact ...]
  版ごとに study/data/<版>/theta-lift.md に書く（標準出力にも出す）。

対象：
- 中心 CORE（Lib）：抽象的なテータ核 `Kernel`、持ち上げ `Kernel.lift`、定値の対のテータ核 `thetaKernel`。
- 一般論 THEORY：Lib のフォルダ `AutomorphicTheory.ThetaLift.Weil.CompactLift`（定値の持ち上げ、ラリスの公式など）。
- New の中の具体的な持ち上げ INSTANCES（手で選んだ）：上界の鎖の核、② の階数 1 の持ち上げ、鎖、合成持ち上げなど。

角度：
1. 中心を直接使う New の宣言：主張（型）に出るか、中身だけか。フォルダごと。定義の一覧（New の中の持ち上げの作り方）。
2. 中心に依存する New の宣言（推移的）：フォルダごとの数と割合。
3. New の具体的な持ち上げごとに：場所、直接使う宣言の数、推移的に依存する New の宣言の数、主な部品のどれが依存するか。
4. 証明の主な部品（young_diagram.KEYS）が中心と一般論に依存するか。
5. 「jet の核の持ち上げが本物のテータ持ち上げ（テータ積分）を計算する」定理 IDENT を使う New の宣言（推移的）。
辺は共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。
"""
import builtins
import collections
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from decl_graph import first_sentence  # noqa: E402
from depgraph import base, Graph, md_table  # noqa: E402
from young_diagram import KEYS  # noqa: E402

ROOT_DIR = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
CORE = ["Kernel", "Kernel.lift", "thetaKernel"]
THEORY = "AutomorphicTheory.ThetaLift.Weil.CompactLift"
IDENT = "isThetaLift_thetaKernel"
INSTANCES = {
    "grh": [("上界の鎖の核", "New.Data.liftKernel"), ("鎖", "ThetaLift.chain"), ("核の積", "ThetaLift.kernelProduct"),
            ("合成持ち上げ", "New.Data.compositeLift"), ("下の鎖", "New.Data.lowerChain"),
            ("② の階数 1 の核", "New.LValueData.liftKernel"), ("② の持ち上げ", "New.LValueData.trivialLift"),
            ("行列式の側の持ち上げ", "ThetaLift.DescentPair.thetaLift")],
    "grh-compact": [("上界の鎖の核", "Data.liftKernel"), ("鎖", "chain"), ("B_μ（合成持ち上げ）", "Data.Bμ"),
                    ("② の階数 1 の核", "LValueData.liftKernel"), ("② の持ち上げ", "LValueData.trivialLift")],
}


def short(n):
    for pre in ("New.", "Data.", "Parameters."):
        n = n.removeprefix(pre)
    return n


def main():
    for ed in sys.argv[1:] or ["grh", "grh-compact"]:
        buf = []

        def print(*a):  # noqa: A001
            builtins.print(*a)
            buf.append(" ".join(str(x) for x in a))
        g = Graph(ed, drop_shared_proofs=True)
        us = g.users()
        loc = lambda n: f"{g.module(n).removeprefix('New.')}:{g.decls[n]['line']}"

        def anc(roots):
            s, st = set(roots), list(roots)
            while st:
                x = st.pop()
                for y in us.get(x, ()):
                    if y not in s:
                        s.add(y)
                        st.append(y)
            return s - set(roots)
        core = [g.resolve(c) for c in CORE]
        theory = {n for n in g.nodes if g.module(n).startswith(THEORY)}
        print(f"## {ed}：テータ持ち上げの位置\n")
        print("中心（Lib）：" + "、".join(f"`{short(c)}`（{g.module(c)}:{g.decls[c]['line']}）" for c in core) + "。")
        print(f"一般論：Lib のフォルダ `{THEORY}`（宣言 {len(theory)}、モジュール {len({g.module(n) for n in theory})}）。\n")
        for c in core:
            print(f"- `{short(c)}`：{first_sentence(ed, g.module(c), int(g.decls[c]['line']))}")
        print()
        # 1. 直接使う New の宣言
        direct = sorted({x for c in core for x in us.get(c, ()) if g.is_new(x)})
        in_type = {x for x in direct if any(c in g.type_deps.get(x, set()) for c in core)}
        print(f"### 1. 中心を直接使う New の宣言：{len(direct)}（主張・型に出る {len(in_type)}、中身だけ {len(direct) - len(in_type)}）\n")
        cnt = collections.defaultdict(lambda: [0, 0])
        for x in direct:
            cnt[g.folder(x, 3).removeprefix("New.")][0 if x in in_type else 1] += 1
        print(md_table(["フォルダ", "主張・型に出る", "中身だけ"], [[f"`{f}`", a, b] for f, (a, b) in
                                                       sorted(cnt.items(), key=lambda kv: -sum(kv[1]))]) + "\n")
        defs = [x for x in direct if g.decls[x]["kind"] == "def"]
        print(f"中心を使う New の定義（{len(defs)}。New の中で持ち上げを作る所）：\n")
        print(md_table(["定義", "場所", "docstring の最初の文"],
                       [[f"`{short(x)}`", loc(x), first_sentence(ed, g.module(x), int(g.decls[x]["line"] or 0))]
                        for x in sorted(defs, key=lambda x: (g.module(x), x))]) + "\n")
        # 2. 推移的
        A = anc(core)
        newA = {x for x in A if g.is_new(x)}
        allnew = {x for x in g.nodes if g.is_new(x)}
        print(f"### 2. 中心に依存する New の宣言（推移的）：{len(newA)}（New 全体 {len(allnew)} の "
              f"{100 * len(newA) / len(allnew):.0f}%）\n")
        c2, tot = g.count_by(newA, level=3), g.count_by(allnew, level=3)
        print(md_table(["フォルダ（New）", "中心に依存", "フォルダの宣言", "割合"],
                       [[f"`{f.removeprefix('New.')}`", k, tot[f], f"{100 * k / tot[f]:.0f}%"] for f, k in c2.most_common(30)]) + "\n")
        # 3. 具体的な持ち上げ
        keys = []
        for lab, name in KEYS[base(ed)]:
            try:
                keys.append((lab, g.resolve(name)))
            except KeyError:
                pass
        kcl = {x: g.closure([x]) for _, x in keys}
        rows = []
        for lab, name in INSTANCES[base(ed)]:
            x = g.resolve(name)
            rows.append([lab, f"`{short(x)}`", loc(x), len([y for y in us.get(x, ()) if g.is_new(y)]),
                         len({y for y in anc([x]) if g.is_new(y)}),
                         "、".join(l for l, k in keys if x in kcl[k]) or "—"])
        print("### 3. New の中の具体的な持ち上げ\n")
        print(md_table(["持ち上げ", "宣言", "場所", "直接使う New", "推移的に依存する New", "依存する主な部品"], rows) + "\n")
        # 4. 主な部品
        rows = []
        for lab, x in keys:
            c = kcl[x]
            rows.append([lab, f"`{short(x)}`", "○" if any(k in c for k in core) else "—", len(c & theory)])
        print("### 4. 証明の主な部品は中心と一般論に依存するか\n")
        print(md_table(["部品", "宣言", "中心に依存", "一般論の宣言の数（閉包の中）"], rows) + "\n")
        try:
            idt = g.resolve(IDENT)
            I = {y for y in anc([idt]) if g.is_new(y)}
            print(f"### 5. jet の核の持ち上げが本物のテータ持ち上げを計算すること（`{short(idt)}`、{g.module(idt)}:{g.decls[idt]['line']}）\n")
            print(first_sentence(ed, g.module(idt), int(g.decls[idt]['line'])) + "\n")
            print(f"これに依存する New の宣言：{len(I)}。フォルダ：" + "、".join(f"`{f.removeprefix('New.')}`（{k}）" for f, k in g.count_by(I, level=3).most_common(10)) + "\n")
            mins = sorted(y for y in I if g.is_new(y) and idt in g.succ[y])
            print("直接使う New の宣言：" + "、".join(f"`{short(y)}`（{loc(y)}）" for y in mins) + "\n")
            print("主な部品のうち依存するもの：" + ("、".join(l for l, k in keys if idt in kcl[k]) or "なし") + "\n")
        except KeyError:
            print(f"### 5. `{IDENT}` はこの版に無い\n")
        open(os.path.join(ROOT_DIR, "study", "data", ed, "theta-lift.md"), "w", encoding="utf-8").write("\n".join(buf) + "\n")


if __name__ == "__main__":
    main()
