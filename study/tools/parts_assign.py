"""主不等式の閉包の New の宣言を、大枠の文書（study/notes/outline-jet.pdf）の部に振り分け、部の間の依存を数える。読むだけ。

使い方：python3 -I study/tools/parts_assign.py <版のデータのフォルダ> <振り分け表.csv> <出力.md>
振り分け表（AI の判断）：モジュール名の接頭辞 → 部。一番長く一致する接頭辞を使う。
部の順（期待する依存の向き。番号の大きい部が小さい部を使う）：
  0 設定 < 0b 対象 < 1 jet の評価 < 2上・2下・4上・4下・4B（橋渡しと誤差の制御）< 3上・3下（組み立て）< 3主（格子と主不等式）
辺 u → v（u が v を使う）で、u の部の順位が v より小さいものを「逆向き」と数える。同じ順位の別の部の間の辺は「横向き」。
"""
import collections
import csv
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from bound_composition import edges  # noqa: E402
from summarize_decls import resolve  # noqa: E402

RANK = {"0": 0, "0b": 1, "1": 2, "2上": 3, "2下": 3, "4上": 3, "4下": 3, "4B": 3, "3上": 4, "3下": 4, "3主": 5}
NAME = {"0": "設定", "0b": "対象", "1": "jet の評価", "2上": "橋（上界）", "2下": "橋（下界）",
        "4上": "誤差（単因子）", "4下": "誤差（良いひねり）", "4B": "定理 B", "3上": "上界の組み立て",
        "3下": "下界の組み立て", "3主": "格子と主不等式"}
ORDER = list(RANK)


def main(datadir, mapfile, out):
    decls, nodes, succ = edges(datadir, "全部")
    root = resolve(nodes, "New.star_inequality", "star_inequality")
    s, st = {root}, [root]
    while st:
        x = st.pop()
        for y in succ[x]:
            if y not in s:
                s.add(y)
                st.append(y)
    with open(mapfile, encoding="utf-8") as f:
        rules = sorted(((r["prefix"], r["part"]) for r in csv.DictReader(f)), key=lambda r: -len(r[0]))
    mod = {n: decls[n]["module"] for n in s}

    def part(m):
        for p, q in rules:
            if m == p or m.startswith(p):
                return q
        return None
    new = [n for n in s if mod[n].startswith("New")]
    pt = {n: part(mod[n]) for n in new}
    un = collections.Counter(mod[n] for n in new if pt[n] is None)
    cnt = collections.Counter(pt[n] for n in new)
    M = collections.Counter()
    back = collections.Counter()
    side = collections.Counter()
    for u in new:
        for v in succ[u]:
            if v in pt and pt[u] and pt[v]:
                M[(pt[u], pt[v])] += 1
                if RANK[pt[u]] < RANK[pt[v]]:
                    back[(mod[u], mod[v])] += 1
                elif RANK[pt[u]] == RANK[pt[v]] and pt[u] != pt[v]:
                    side[(mod[u], mod[v])] += 1
    tot = sum(M.values())
    nb = sum(back.values())
    ns = sum(side.values())
    L = []
    w = L.append
    w(f"# 主不等式の閉包の New の宣言の、部への振り分け（{os.path.basename(datadir.rstrip('/'))}）\n")
    w("生成：`study/tools/parts_assign.py`。振り分け表は AI の判断（`" + mapfile + "`）。数は機械の集計。\n")
    w(f"New の宣言 {len(new)}、振り分けられなかったもの {sum(un.values())}。\n")
    w("## 1. 部ごとの宣言の数\n")
    w("| 部 | 名前 | 順位 | 宣言 |")
    w("|---|---|---:|---:|")
    for p in ORDER:
        w(f"| {p} | {NAME[p]} | {RANK[p]} | {cnt[p]} |")
    w("")
    if un:
        w("振り分けられなかったモジュール：" + "、".join(f"{m} {k}" for m, k in un.most_common()) + "\n")
    w("## 2. 部の間の辺（行が使う側、列が使われる側）\n")
    w("| 使う＼使われる | " + " | ".join(ORDER) + " |")
    w("|---|" + "---:|" * len(ORDER))
    for p in ORDER:
        w(f"| {p} | " + " | ".join(str(M[(p, q)]) if M[(p, q)] else "" for q in ORDER) + " |")
    w("")
    w(f"辺 {tot}、逆向き {nb}（{nb / max(tot, 1):.1%}）、同じ順位の別の部の間（横向き）{ns}（{ns / max(tot, 1):.1%}）。\n")
    w("## 3. 逆向きの辺（モジュールの組、多い順）\n")
    w("| 使う側のモジュール（部） | 使われる側のモジュール（部） | 辺 |")
    w("|---|---|---:|")
    for (a, b), k in back.most_common(40):
        w(f"| {a}（{part(a)}） | {b}（{part(b)}） | {k} |")
    w("")
    w("## 4. 横向きの辺（橋渡しと誤差の制御の間など、多い順）\n")
    w("| 使う側のモジュール（部） | 使われる側のモジュール（部） | 辺 |")
    w("|---|---|---:|")
    for (a, b), k in side.most_common(30):
        w(f"| {a}（{part(a)}） | {b}（{part(b)}） | {k} |")
    w("")
    with open(out, "w", encoding="utf-8") as f:
        f.write("\n".join(L) + "\n")
    print("\n".join(L[:40]))


if __name__ == "__main__":
    main(*sys.argv[1:4])
