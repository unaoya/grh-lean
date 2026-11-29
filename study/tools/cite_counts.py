"""宣言ごとの引用数と、主定理から下る依存の構造（宣言・ファイル・ディレクトリ）。読むだけ。

使い方：python3 -I study/tools/cite_counts.py <接頭辞> <出力の Markdown> <出力の JSON>
例：python3 -I study/tools/cite_counts.py study/data/grh-compact/decls study/data/grh-compact/cites.md study/data/grh-compact/topdown.json

グラフ：ノードは自動生成を親に寄せた宣言（summarize_decls.fold_parents）。辺 u → v は「u の型か値に v が現れる」。

引用数（宣言 v ごと）：
- users_type：v を主張（型）に含む宣言の数
- users_value：v を証明・中身（値）に含み、主張には含まない宣言の数
- users：直接使う宣言の数（上の二つの和）
- users_other_file：直接使う宣言のうち、v と別のファイルにあるものの数
- dependents：v に推移的に依存する宣言の数（v を消すと壊れる宣言の数）
- dependents_new：そのうち New・Main の宣言の数

主定理から下る構造：
- 宣言：New.grh を根に、直接使う本体の宣言。根からの最短距離。
- ファイル：宣言の辺をファイルどうしにまとめた辺（重み＝宣言の辺の本数）。Main（src/Main.lean）からの最短距離。
- ディレクトリ：同じく 2 段目のフォルダどうし。
"""
import collections
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from summarize_decls import ROOTS, read_tsv  # noqa: E402
from concept_tree import load  # noqa: E402
from graph_new import tarjan  # noqa: E402


def folder(module, depth=2):
    parts = module.split(".")
    return ".".join(parts[:depth]) if len(parts) > depth else module


def bfs(start, succ):
    dist = {s: 0 for s in start}
    q = collections.deque(start)
    while q:
        x = q.popleft()
        for y in succ.get(x, ()):
            if y not in dist:
                dist[y] = dist[x] + 1
                q.append(y)
    return dist


def main(pre, out_md, out_json):
    decls, nodes, tdeps, vdeps = load(pre)
    mod = {n: decls[n]["module"] for n in nodes}
    kind = {n: decls[n]["kind"] for n in nodes}
    is_new = {n: mod[n].startswith("New") or mod[n] in ("Main", "Statements") for n in nodes}
    succ = {n: (tdeps[n] | vdeps[n]) & nodes for n in nodes}

    # 直接の引用
    ut, uv, uo = collections.Counter(), collections.Counter(), collections.Counter()
    for n in nodes:
        for m in tdeps[n] & nodes:
            ut[m] += 1
        for m in (vdeps[n] - tdeps[n]) & nodes:
            uv[m] += 1
        for m in succ[n]:
            if mod[m] != mod[n]:
                uo[m] += 1

    # 推移的な依存者（輪は畳み、ビット集合で数える）
    comps = tarjan(nodes, collections.defaultdict(set, succ))
    cid = {}
    for i, c in enumerate(comps):
        for x in c:
            cid[x] = i
    preds = collections.defaultdict(set)
    for n in nodes:
        for m in succ[n]:
            if cid[m] != cid[n]:
                preds[cid[m]].add(cid[n])
    idx = {n: i for i, n in enumerate(sorted(nodes))}
    newmask = 0
    for n in nodes:
        if is_new[n]:
            newmask |= 1 << idx[n]
    compbits = [0] * len(comps)
    for i, c in enumerate(comps):
        for x in c:
            compbits[i] |= 1 << idx[x]
    anc = [0] * len(comps)
    # Tarjan の出力は、使われる側が先。使う側から先に処理するので逆順
    for i in reversed(range(len(comps))):
        a = 0
        for p in preds[i]:
            a |= anc[p] | compbits[p]
        anc[i] = a
    dep = {n: bin(anc[cid[n]] | (compbits[cid[n]] & ~(1 << idx[n]))).count("1") for n in nodes}
    depnew = {n: bin((anc[cid[n]] | (compbits[cid[n]] & ~(1 << idx[n]))) & newmask).count("1") for n in nodes}

    with open(pre + ".cites.tsv", "w", encoding="utf-8") as f:
        f.write("name\tmodule\tkind\tusers\tusers_type\tusers_value\tusers_other_file\tdependents\tdependents_new\n")
        for n in sorted(nodes):
            f.write(f"{n}\t{mod[n]}\t{kind[n]}\t{ut[n] + uv[n]}\t{ut[n]}\t{uv[n]}\t{uo[n]}\t{dep[n]}\t{depnew[n]}\n")

    # 主定理から下る構造
    ddist = bfs(ROOTS, succ)
    medge = collections.Counter()
    fedge = collections.Counter()
    for n in nodes:
        for m in succ[n]:
            if mod[m] != mod[n]:
                medge[(mod[n], mod[m])] += 1
            fa, fb = folder(mod[n]), folder(mod[m])
            if fa != fb:
                fedge[(fa, fb)] += 1
    msucc, fsucc = collections.defaultdict(set), collections.defaultdict(set)
    for (a, b) in medge:
        msucc[a].add(b)
    for (a, b) in fedge:
        fsucc[a].add(b)
    # ファイルの根：どこからも import されていない唯一のファイル（src/Main.lean）
    root_mod = "Main"
    mdist = bfs([root_mod], msucc)
    fdist = bfs([folder(root_mod)], fsucc)

    # JSON（ページで木を開くための材料）。宣言は閉包の中だけ
    closure = [n for n in sorted(nodes) if n in ddist]
    cidx = {n: i for i, n in enumerate(closure)}
    jd = {
        "decl_nodes": [[n, mod[n], kind[n], ddist[n], ut[n] + uv[n], dep[n]] for n in closure],
        "decl_succ": [sorted(cidx[m] for m in succ[n] if m in cidx) for n in closure],
        "decl_roots": [cidx[r] for r in ROOTS],
    }
    mods = sorted({mod[n] for n in nodes})
    midx = {m: i for i, m in enumerate(mods)}
    mcount = collections.Counter(mod[n] for n in nodes)
    jd["mod_nodes"] = [[m, mcount[m], mdist.get(m, -1)] for m in mods]
    jd["mod_succ"] = [sorted(([midx[b], medge[(m, b)]] for b in msucc[m]), key=lambda x: -x[1]) for m in mods]
    fols = sorted({folder(m) for m in mods})
    fidx = {f: i for i, f in enumerate(fols)}
    fcount = collections.Counter(folder(mod[n]) for n in nodes)
    jd["fol_nodes"] = [[f, fcount[f], fdist.get(f, -1)] for f in fols]
    jd["fol_succ"] = [sorted(([fidx[b], fedge[(f, b)]] for b in fsucc[f]), key=lambda x: -x[1]) for f in fols]
    jd["mod_root"] = midx[root_mod]
    jd["fol_root"] = fidx[folder(root_mod)]
    json.dump(jd, open(out_json, "w", encoding="utf-8"), ensure_ascii=False, separators=(",", ":"))

    # Markdown
    L = []
    w = L.append
    w(f"# 引用数と、主定理から下る構造：`{pre}`\n")
    w("生成：`study/tools/cite_counts.py`。機械の集計。\n")
    w("## 1. よく引用される宣言\n")
    inst = {n: decls[n]["instance"] == "1" for n in nodes}
    for title, filt in (("New・Main の定理（instance を除く）", lambda n: is_new[n] and kind[n] == "thm" and not inst[n]),
                        ("Lib の定理（instance を除く）", lambda n: not is_new[n] and kind[n] == "thm" and not inst[n]),
                        ("instance（New・Main と Lib）", lambda n: inst[n]),
                        ("New・Main の定義（instance を除く）", lambda n: is_new[n] and kind[n] != "thm" and decls[n]["instance"] == "0"),
                        ("Lib の定義（instance を除く）", lambda n: not is_new[n] and kind[n] != "thm" and decls[n]["instance"] == "0")):
        w(f"### {title}：直接使う宣言の数の上位 25\n")
        w("| 宣言 | モジュール | 直接使う | うち主張で | うち証明で | 別のファイルから | 推移的に依存 | うち New |")
        w("|---|---|---:|---:|---:|---:|---:|---:|")
        for n in sorted((n for n in nodes if filt(n)), key=lambda n: -(ut[n] + uv[n]))[:25]:
            w(f"| `{n}` | {mod[n]} | {ut[n] + uv[n]} | {ut[n]} | {uv[n]} | {uo[n]} | {dep[n]} | {depnew[n]} |")
        w("")
    w("## 2. 引用数の分布（定理）\n")
    hist = collections.Counter()
    for n in nodes:
        if kind[n] == "thm":
            k = ut[n] + uv[n]
            b = "0" if k == 0 else "1" if k == 1 else "2〜4" if k <= 4 else "5〜19" if k <= 19 else "20〜99" if k <= 99 else "100 以上"
            hist[(b, is_new[n])] += 1
    w("| 直接使う宣言の数 | New・Main の定理 | Lib の定理 |")
    w("|---|---:|---:|")
    for b in ("0", "1", "2〜4", "5〜19", "20〜99", "100 以上"):
        w(f"| {b} | {hist[(b, True)]} | {hist[(b, False)]} |")
    w("\n使われる数が 0 の定理は、主定理か、どこからも使われない定理。1 の定理は、一つの証明のための補題。\n")
    w("## 3. 主定理からの距離（ファイル・ディレクトリ）\n")
    w("宣言の辺をまとめた辺で、ファイルの根 `Main`（`src/Main.lean`。どこからも import されない唯一のファイル）から何段で届くか。\n")
    for title, dist in (("ファイル", mdist), ("ディレクトリ", fdist)):
        h = collections.Counter(dist.values())
        w(f"- {title}：" + "、".join(f"距離 {d}：{h[d]}" for d in sorted(h)))
    w("")
    w("ディレクトリ（距離 1 と 2）：\n")
    for d in (1, 2):
        w(f"- 距離 {d}：" + "、".join(f"`{f}`" for f in sorted(fdist, key=lambda f: -fcount[f]) if fdist[f] == d))
    w("")
    # 4. 背骨：根から、閉包の一番大きい子をたどり、各段で新しく加わる宣言を出す
    memo = {}

    def clos(r):
        if r not in memo:
            seen, st = {r}, [r]
            while st:
                x = st.pop()
                for y in succ[x]:
                    if y not in seen:
                        seen.add(y)
                        st.append(y)
            memo[r] = seen
        return memo[r]
    w("## 4. 背骨：根から、閉包の一番大きい子をたどる\n")
    w("各段の「新しく加わる」は、その宣言の閉包から、一つ下の段（閉包の一番大きい子）の閉包を引いたもの。"
      "その段の証明が、主な材料のほかに新しく持ち込むもの。\n")
    roots_chain = ["riemannHypothesis"] + ROOTS
    cur = roots_chain[0]
    rows_md = []
    while True:
        cc = clos(cur)
        kids = sorted(succ[cur], key=lambda x: -len(clos(x)))
        main_kid = kids[0] if kids else None
        mc = clos(main_kid) if main_kid else set()
        # 輪（互いに使い合う宣言）に入ると同じ所を回り続けるので、一度通った宣言に戻ったら止める
        if not main_kid or len(mc) < 0.5 * len(cc) or main_kid in {r[0] for r in rows_md} or main_kid == cur:
            rows_md.append((cur, len(cc), None, cc - {cur}))
            break
        rows_md.append((cur, len(cc), main_kid, cc - mc - {cur}))
        cur = main_kid
    w("| 段 | 宣言 | 閉包 | 一番大きい子 | 新しく加わる | そのモジュール |")
    w("|---:|---|---:|---|---:|---|")
    for i, (n, k, mk, add) in enumerate(rows_md):
        mods_add = collections.Counter(mod[x] for x in add)
        w(f"| {i} | `{n}` | {k} | {'`' + mk + '`' if mk else '（ここで枝分かれ）'} | {len(add)} | " +
          "、".join(f"{m} {c}" for m, c in mods_add.most_common(4)) + (" ほか" if len(mods_add) > 4 else "") + " |")
    w("")
    for i, (n, k, mk, add) in enumerate(rows_md[:-1]):
        if 0 < len(add) <= 80:
            w(f"<details><summary>段 {i} `{n}` で新しく加わる {len(add)} 宣言</summary>\n")
            for x in sorted(add, key=lambda x: (mod[x], x)):
                w(f"- {kind[x]} `{x}`（{mod[x]}）")
            w("\n</details>\n")
    with open(out_md, "w", encoding="utf-8") as f:
        f.write("\n".join(L) + "\n")
    print("\n".join(L[:12]))


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2], sys.argv[3])
