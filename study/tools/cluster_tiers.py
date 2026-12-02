"""data_dependence.py の長い表（tsv）を、手で決めたまとまり（cluster_deps.py と同じ JSON の表）ごとに数える。読むだけ。

使い方：python3 -I study/tools/cluster_tiers.py <data_dependence の tsv> <まとまりの表.json>
  例：python3 -I study/tools/cluster_tiers.py study/data/grh-snapshot/data-dependence-goodtwists.tsv study/tools/goodtwists-clusters.json
出すもの（Markdown を標準出力へ）：
  1. まとまりごとに、宣言の数、D を取る宣言の数、P だけを取る数、どちらも取らない数、証明の段（ア〜オ）ごとの数。
  2. モジュールごとに、宣言の数と D を取る数（D を取らないモジュールに印）。
どのまとまりにも入らないモジュールは「（表の外）」にまとめる。
"""
import collections
import csv
import json
import sys


def main(tsv, table_path):
    table = json.load(open(table_path, encoding="utf-8"))
    prefixes = sorted(((p, c) for c, ps in table.items() for p in ps), key=lambda x: -len(x[0]))

    def cluster(mod):
        for p, c in prefixes:
            if mod == p or mod.startswith(p + "."):
                return c
        return "（表の外）"

    rows = list(csv.DictReader(open(tsv, encoding="utf-8"), delimiter="\t"))
    tiers = ["ア", "イ", "ウ", "エ", "オ"]
    C = collections.defaultdict(collections.Counter)
    M = collections.defaultdict(collections.Counter)
    for r in rows:
        c = cluster(r["module"])
        C[c]["all"] += 1
        C[c]["D" if r["takes_D"] == "1" else ("P" if r["takes_P"] == "1" else "none")] += 1
        C[c][r["tier_proof"]] += 1
        M[r["module"]]["all"] += 1
        M[r["module"]]["D"] += r["takes_D"] == "1"
    w = print
    w("## まとまりごと（宣言の数。段は証明の段）\n")
    w("| まとまり | 宣言 | D を取る | P だけ | 取らない | " + " | ".join(tiers) + " |")
    w("|---|---:|---:|---:|---:|" + "---:|" * len(tiers))
    for c in [*table, "（表の外）"]:
        if C[c]["all"]:
            k = C[c]
            w(f"| {c} | {k['all']} | {k['D']} | {k['P']} | {k['none']} | " + " | ".join(str(k[t]) for t in tiers) + " |")
    w("\n## モジュールごと\n")
    w("| モジュール | まとまり | 宣言 | D を取る |")
    w("|---|---|---:|---:|")
    for m in sorted(M):
        mark = "（D なし）" if M[m]["D"] == 0 else ""
        w(f"| `{m}` | {cluster(m)} | {M[m]['all']} | {M[m]['D']}{mark} |")


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2])
