"""choose_witness.lean の出力を、choose で作る定義ごとの表にまとめる。読むだけ。

使い方：python3 -I study/tools/choose_summary.py
材料：study/data/choose/witness-{grh,grh-compact}.tsv と study/data/{版}/decls.choose.tsv
出力：study/data/choose/witness-summary.md と witness-summary.json（HTML 用）
"""
import collections
import csv
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from bound_composition import edges  # noqa: E402

csv.field_size_limit(10 ** 9)
HEAD = ["# choose で作る定義：選ばれる存在定理の証明は構成的か\n",
        "生成：`study/tools/choose_witness.lean`（両版で実行）と `study/tools/choose_summary.py`。材料は `decls.choose.tsv`（`choose_uses.lean`）。機械の分類で、細部は確かめていない。\n",
        "存在定理の証明の項を、λ・let をはがしてたどる。自前の定理を呼ぶだけならその証明へ、`obtain`（`Exists.casesOn` など）なら取り出し元と取り出した後の処理の両方へ、`match` なら各枝へ進む。\n",
        "分類：**構成的**＝`⟨値, 証明⟩` の値に choose が無い。**取り出した値から構成**＝別の存在定理から値を取り出し、それを使って値を作る（括弧は取り出し元の分類）。"
        "**構成：値に choose（で作る定義）**＝値の中に choose か、choose で作る別の定義がある。**任意の元（Nonempty）**＝空でない型から任意の元を選ぶだけ。"
        "**choose の性質**＝定義の中の補助の証明で、choose の性質そのもの。**仮定から**・**取り出した値の性質**＝存在が引数や取り出した値から来る。"
        "**Mathlib などの定理**＝道具が Mathlib の定理で止まった（存在定理とは限らない）。**場合分け・古典**＝`dite` や背理法。**要確認**＝道具で追えなかった。\n"]


def main():
    L = list(HEAD)
    J = {}
    # 版は引数で足せる（既定の二つに加える）。例：python3 -I study/tools/choose_summary.py grh-snapshot
    for ed in ["grh", "grh-compact"] + [x for x in __import__("sys").argv[1:] if x not in ("grh", "grh-compact")]:
        decls, nodes, succ = edges("study/data/" + ed, "全部")
        W = {r["name"]: r for r in csv.DictReader(open(f"study/data/choose/witness-{ed}.tsv", encoding="utf-8"),
                                                   delimiter="\t", quoting=csv.QUOTE_NONE)}
        C = [r for r in csv.DictReader(open(f"study/data/{ed}/decls.choose.tsv", encoding="utf-8"), delimiter="\t")
             if r["module"].startswith("New")]

        def clsize(n):
            if n not in nodes:
                return 0
            s, st = {n}, [n]
            while st:
                x = st.pop()
                for y in succ.get(x, ()):
                    if y not in s:
                        s.add(y)
                        st.append(y)
            return len(s)
        short = lambda c: c.split("（取り出し元")[0].split("（match：")[0]
        cnt = collections.Counter(short(W[r["theorem"]]["category"]) if r["theorem"] in W else "?" for r in C)
        L.append(f"## {ed}（New の choose の箇所 {len(C)}）\n")
        L.append("| 分類 | 箇所 |")
        L.append("|---|---:|")
        for k, v in cnt.most_common():
            L.append(f"| {k} | {v} |")
        L.append("")
        rows = sorted(((clsize(r["theorem"]), r) for r in C), key=lambda t: -t[0])
        L.append("| 定義 | 選ばれる定理 | 定理の閉包 | 分類 | 経路 |")
        L.append("|---|---|---:|---|---|")
        J[ed] = []
        for k, r in rows:
            w = W.get(r["theorem"], {})
            c = w.get("category", "?").replace("|", "｜")
            path = w.get("chain", "").replace("|", "｜")
            L.append(f"| `{r['definition']}` | `{r['theorem']}` | {k} | {c} | {path[:200]} |")
            J[ed].append(dict(definition=r["definition"], theorem=r["theorem"], closure=k, category=c,
                              short=short(c), path=path, function=r["function"]))
        L.append("")
    with open("study/data/choose/witness-summary.md", "w", encoding="utf-8") as f:
        f.write("\n".join(L) + "\n")
    with open("study/data/choose/witness-summary.json", "w", encoding="utf-8") as f:
        json.dump(J, f, ensure_ascii=False)
    print("\n".join(L[4:30]))


if __name__ == "__main__":
    main()
