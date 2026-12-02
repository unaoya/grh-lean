"""宣言ごとに、構造体（データ D と、パラメータ P）のどの成分に依存するかを表にする。読むだけ。

使い方：python3 -I study/tools/data_dependence.py <版> --spec <JSON> [--out 出力名] [--folders 接頭辞,...] [--roots 名前,...]
  study/data/<版>/<出力名>.md（要約と主な宣言）、<出力名>.tsv（宣言ごとの長い表）、
  <出力名>-logbound.tsv（大きさの比較の場所と、その式）に書く。既定の出力名は JSON の名前。
  例：python3 -I study/tools/data_dependence.py grh-snapshot --spec study/tools/data-dependence.json

対象：--folders（モジュール名の接頭辞）の中の宣言のうち、--roots の宣言の閉包（全部の辺）に入るもの。
  --roots が空なら、フォルダの中の宣言すべて。JSON の folders・roots が既定。

宣言ごとに出すもの（どれも依存のデータ decls.*.tsv から機械で出す。ソースは比較の式を拾うときだけ読む）：
- D を取るか（主張に構造体の型が現れるか）、P を取るか。
- 主張：主張に直接現れるフィールド（構造体の射影）と、主張に現れる D の量（構造体の名前空間の定義。D.n、D.errorUnit など）。
  「主張の台」：主張から、定義の型と値だけをたどって（定理には入らない）届くフィールド。主張の意味が、どの成分で決まるか。
- 証明：値に直接現れるフィールド（データと条件）。
  「証明の閉包の条件」：値から、Prop の宣言（定理・Prop のインスタンス）だけをたどって届く宣言が、直接使う条件のフィールド。
  定義の値の中の証明（定義を作るときの条件）は、ここには入れない（主張の台の側に、定義が直接引くものだけ入る）。
- 大きさの比較：比較の補題（JSON の log_bound.compare）を直接使うか、閉包で使うか。
  使う「原子のインスタンス」（HasLogBound のインスタンスのうち、主張に特定の量が現れるもの。D.M、D.r など）。
  これで、どの量の大きさを使ったかは機械で分かる。どの不等式を示したかは、ソースの該当行から拾う（下の「比較の場所」）。
- 段：JSON の classes で、フィールドを段（ウ・エ・オ）に分ける。D も P も主張に無ければ ア、P だけなら イ。
  「名指し」：主張に直接現れるフィールドと、主張に現れる「フィールドから直接定義された量」（構造体と同じモジュールの、
  名前空間の直下の定義。D.k、D.n、D.a、D.M、D.errorUnit など）の台。ほかの D の対象（空間 X_j、形式など）は中を見ない。
  主張の台の段（主張の台全部で決める）、主張の段（名指しで決める）、直接の段（名指しと、値に直接現れるもの）、
  証明の段（名指しと、証明の閉包の条件）の四つ。
  大きさの比較を使えば エ 以上とする。

条件への門：対象の宣言が直接使う補題のうち、その閉包が エ・オ（または オ）の条件を使うものを、使う宣言の数の順に並べる。
  条件がどの小さな補題（k_pos、Fact N.Prime など）を通って入るかが分かる。
仮定の場面（JSON の scenarios）：決めた補題を、それ以上たどらない仮定とみなしたときの証明の段も数える
  （Lean で確かめたものではない。依存のデータの上での見積もり）。

比較の場所：比較の補題の名前がソースに現れる行ごとに、示している不等式を、次の順に拾う。
  show 式 from …／(… : 式)／calc の段（_ ≤ 式 := …）／字下げで囲む have の主張（have と := の間）／宣言の主張。
  have や宣言の主張を拾ったときは、間に書き換え（grw、simp など）があれば「書き換えの後」と印を付ける（式は書き換えの前の形）。
  引数の中で使っていて式が書いていないときは「推論（引数の中）」とし、その行を出す。
辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。
"""
import argparse
import collections
import json
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from depgraph import Graph, md_table  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT_DIR = os.path.dirname(os.path.dirname(HERE))
TIER_ORDER = ["ア", "イ", "ウ", "エ", "オ"]


def reach_union(nodes, succ, own):
    """各節点 n について、n から succ でたどって届く節点（n を含む）の own の和集合。強連結成分ごとにまとめて計算する。"""
    index, low, onstack, stack, comp = {}, {}, set(), [], {}
    comps = []
    counter = [0]
    for start in nodes:
        if start in index:
            continue
        work = [(start, iter(succ(start)))]
        index[start] = low[start] = counter[0]
        counter[0] += 1
        stack.append(start)
        onstack.add(start)
        while work:
            v, it = work[-1]
            pushed = False
            for w in it:
                if w not in index:
                    index[w] = low[w] = counter[0]
                    counter[0] += 1
                    stack.append(w)
                    onstack.add(w)
                    work.append((w, iter(succ(w))))
                    pushed = True
                    break
                elif w in onstack:
                    low[v] = min(low[v], index[w])
            if pushed:
                continue
            work.pop()
            if work:
                low[work[-1][0]] = min(low[work[-1][0]], low[v])
            if low[v] == index[v]:
                c = []
                while True:
                    w = stack.pop()
                    onstack.discard(w)
                    comp[w] = len(comps)
                    c.append(w)
                    if w == v:
                        break
                comps.append(c)
    # comps は逆位相順（後から見つかった成分ほど上流）なので、前から順に計算できる
    val = []
    for i, c in enumerate(comps):
        s = set()
        for v in c:
            s |= own(v)
            for w in succ(v):
                j = comp[w]
                if j != i:
                    s |= val[j]
        val.append(frozenset(s))
    return {v: val[comp[v]] for v in comp}


def source_lines(ed, module):
    path = os.path.join(ROOT_DIR, ed, "src", *module.split(".")) + ".lean"
    try:
        return open(path, encoding="utf-8").read().split("\n")
    except OSError:
        return None


REWRITE = re.compile(r"\b(grw|rw|simp|simpa|push_cast|norm_num|calc|gcongr|field_simp|unfold|dsimp|nlinarith|linarith|"
                     r"norm_cast|ring_nf|refine|apply)\b")
GOAL_TOKEN = re.compile(r"(\bexact|\bby|:=|\bmod_cast|\bfrom|\bexacts\s*\[|\busing)\s*\(?\s*$")


def squash(s):
    return re.sub(r"\s+", " ", s).strip()


def indent(line):
    return len(line) - len(line.lstrip())


def decl_statement(ed, g, n, limit=300):
    """宣言の主張（ソースの、docstring の後、最初の := まで。名前と引数を除いたもの）。およその読み。"""
    d = g.decls[n]
    lines = source_lines(ed, d["module"])
    a, b = int(d["line"] or 0), int(d["end_line"] or 0)
    if not lines or not a:
        return ""
    text = "\n".join(lines[a - 1:b])
    ds = re.match(r"\s*/--.*?-/\s*", text, re.S)
    hstart = ds.end() if ds else 0
    e = text.find(":=", hstart)
    hd = squash(text[hstart:e if e >= 0 else len(text)])
    hd = re.sub(r"^@\[[^\]]*\]\s*", "", hd)
    depth = 0
    for i, ch in enumerate(hd):
        if ch in "([{⦃":
            depth += 1
        elif ch in ")]}⦄":
            depth -= 1
        elif ch == ":" and depth == 0 and i + 1 < len(hd) and hd[i + 1] != "=":
            return hd[i + 1:].strip()[:limit]
    return hd[:limit]


def logbound_sites(ed, g, n, rx):
    """宣言 n の中の、比較の補題の場所と、示している式。[(行, 形, 式, その行)]。
    形：show／型の注記（式が書いてある）、have・宣言の主張（その目標をそのまま示す）、
    have（書き換えの後）・宣言の主張（書き換えの後）（目標を書き換えてから示す。式は書き換えの前の形）、
    推論（引数の中で使い、式は書いていない）。"""
    d = g.decls[n]
    lines = source_lines(ed, d["module"])
    if not lines:
        return []
    a, b = int(d["line"] or 0), int(d["end_line"] or 0)
    if not a or not b:
        return []
    body = lines[a - 1:b]
    text = "\n".join(body)
    offs = [0]
    for ln in body:
        offs.append(offs[-1] + len(ln) + 1)
    line_of = lambda pos: next(i for i in range(len(offs) - 1) if offs[i] <= pos < offs[i + 1])  # noqa: E731
    # 宣言の主張：最初の「:=」まで（およその読み）
    # docstring を除く（範囲の始めが docstring のことがある）
    ds = re.match(r"\s*/--.*?-/\s*", text, re.S)
    hstart = ds.end() if ds else 0
    head_end = text.find(":=", hstart)
    head = text[hstart:head_end] if head_end >= 0 else ""
    out = []
    for m in rx.finditer(text):
        pos = m.start()
        lno = line_of(pos)
        line_txt = body[lno].strip()
        if line_txt.startswith("--") or line_txt.startswith("/-") or line_txt.startswith("*"):
            continue
        # 名前の頭（D. や New.Data. など）まで戻る
        st = pos
        while st > 0 and (text[st - 1].isalnum() or text[st - 1] in "._₀₁"):
            st -= 1
        before, after = text[:st], text[m.end():]
        sm = re.search(r"show\s+(.+?)\s+from\s*\(?\s*$", before, re.S)
        if sm and len(sm.group(1)) < 400:
            out.append((a + lno, "show", squash(sm.group(1)), line_txt))
            continue
        am = re.match(r"\s*:\s*", after)
        if am and before.rstrip().endswith("("):
            depth, j = 0, am.end()
            while j < len(after) and not (after[j] == ")" and depth == 0):
                depth += after[j] in "([{"
                depth -= after[j] in ")]}"
                j += 1
            out.append((a + lno, "型の注記", squash(after[am.end():j])[:300], line_txt))
            continue
        # calc の段：「_ ≤ 式 := …」または「calc 式 ≤ 式 := …」
        cm = re.search(r"(?:^|\n)\s*(?:calc\s+)?(_?[^\n]*?(?:≤|<|=)[^\n]*?)\s*:=\s*(?:by\s+)?(?:exact\s+|simpa(?:\s+only)?(?:\s*\[[^\]]*\])?\s+using\s+|mod_cast\s+)?\(?\s*$", before)
        if cm and GOAL_TOKEN.search(before[-60:]) and re.match(r"\s*(calc\s+|_\s*(≤|<|=))", cm.group(0).lstrip("\n")):
            out.append((a + lno, "calc の段", squash(cm.group(1)), line_txt))
            continue
        if not GOAL_TOKEN.search(before[-60:]):
            out.append((a + lno, "推論（引数の中）", "", line_txt))
            continue
        # 目標をそのまま示している。その目標を、字下げで囲む have から探す
        myind = indent(body[lno])
        found = False
        for hm in reversed(list(re.finditer(r"\bhave\s+([^\s:]*)\s*((?:\([^()]*\)\s*)*):", before))):
            hl = line_of(hm.start())
            hind = indent(body[hl])
            rest = before[hm.end():]
            k = rest.find(":=")
            if k < 0:
                continue
            if hl != lno and myind <= hind:
                continue
            # have の証明の中か：have の行から場所の行まで、have より浅い字下げの行が無い
            if any(indent(body[i]) <= hind and body[i].strip() for i in range(hl + 1, lno + 1)
                   if i > line_of(hm.end() + k)):
                continue
            between = rest[k + 2:]
            form = "have" if re.fullmatch(r"\s*(by\s*)?(exact\s*)?(mod_cast\s*)?\(?\s*", between) else "have（書き換えの後）"
            out.append((a + lno, form, squash(rest[:k]), line_txt))
            found = True
            break
        if found:
            continue
        between = text[head_end + 2:st] if head_end >= 0 else ""
        whole = re.fullmatch(r"\s*(by\s*)?(exact\s*)?(mod_cast\s*)?\(?\s*", between) is not None
        hd = squash(head)
        # 名前と引数を除いた主張：最後の、括弧の外の「:」の後
        depth, cut = 0, -1
        for i, ch in enumerate(hd):
            if ch in "([{⦃":
                depth += 1
            elif ch in ")]}⦄":
                depth -= 1
            elif ch == ":" and depth == 0 and i + 1 < len(hd) and hd[i + 1] != "=":
                cut = i
                break
        stmt = hd[cut + 1:].strip() if cut >= 0 else hd
        out.append((a + lno, "宣言の主張" if whole else "宣言の主張（書き換えの後）", stmt[:400], line_txt))
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("ed")
    ap.add_argument("--spec", required=True)
    ap.add_argument("--out", default="")
    ap.add_argument("--folders", default="")
    ap.add_argument("--roots", default="")
    ap.add_argument("--gates", type=int, default=40, help="条件への門の表の行数")
    ap.add_argument("--all", action="store_true", help="根を使わず、フォルダの中の宣言すべてを対象にする")
    a = ap.parse_args()
    spec = json.load(open(a.spec, encoding="utf-8"))
    out = a.out or os.path.splitext(os.path.basename(a.spec))[0]
    folders = [x for x in a.folders.split(",") if x] or spec.get("folders", [])
    root_names = [x for x in a.roots.split(",") if x] or spec.get("roots", [])
    if a.all:
        root_names_for_target = []
    else:
        root_names_for_target = None

    g = Graph(a.ed, drop_shared_proofs=True)
    S, Pn = spec["struct"], spec["params"]
    dS = g.decls[S]
    # フィールド：構造体と同じモジュールで、構造体の行の範囲にある、名前空間の直下の宣言
    lo, hi = int(dS["line"]), int(dS["end_line"])
    fields = {x for x in g.nodes if x.startswith(S + ".") and x.count(".") == S.count(".") + 1
              and g.module(x) == dS["module"] and lo <= int(g.decls[x]["line"] or 0) <= hi
              and g.decls[x]["kind"] in ("def", "thm")}
    pfields = {f"{Pn}.{f}" for f in spec.get("param_fields", [])} & g.nodes
    allf = fields | pfields
    isprop = {x: g.decls[x]["prop"] == "1" or g.decls[x]["kind"] == "thm" for x in g.nodes}
    cls_of, tier_of_cls = {}, {}
    for c in spec["classes"]:
        tier_of_cls[c["name"]] = c["tier"]
        for f in c["fields"]:
            cls_of[f"{S}.{f}"] = c["name"]
    for f in pfields:
        cls_of[f] = "P"
        tier_of_cls["P"] = "イ"
    unclassified = sorted(fields - set(cls_of))
    for f in unclassified:
        cls_of[f] = "未分類"
        tier_of_cls["未分類"] = "オ"
    short = lambda x: x.removeprefix("New.")  # noqa: E731
    fshort = lambda x: x.rsplit(".", 1)[-1] if x in fields else "P." + x.rsplit(".", 1)[-1]  # noqa: E731
    stop = {S, Pn}

    # 主張の台：定義（Prop でない宣言）だけをたどる
    def succ_def(v):
        if v in stop or v in allf:
            return ()
        return [w for w in g.succ[v] if not isprop[w] and w not in stop]

    supp = reach_union(g.nodes, succ_def, lambda v: (g.succ[v] & allf) if v not in stop and v not in allf else set())

    # 証明の閉包：Prop の宣言だけをたどる
    def succ_prop(v):
        if v in stop or v in allf:
            return ()
        return [w for w in g.succ[v] if isprop[w] and w not in allf]

    lb = spec["log_bound"]
    compare = set(lb["compare"]) & g.nodes
    lbclass = lb["class"]
    structural = set(lb["structural"])
    atomic = {}
    for x in g.nodes:
        if isprop[x] and g.decls[x]["instance"] == "1" and lbclass in g.type_deps[x]:
            q = {y for y in g.type_deps[x] if y.startswith(("New.", "Lib.")) or "." in y} - structural
            q = {y for y in q if not g.decls[y]["kind"] in ("thm",)}
            # 構造的なインスタンス（積、和、冪など）は、主張に量が現れない
            if q:
                atomic[x] = sorted(q)
            elif g.type_deps[x] & {"New.Data.logB", "New.Data.logX₁"} and not (g.type_deps[x] - structural):
                atomic[x] = sorted(g.type_deps[x] & {"New.Data.logB", "New.Data.logX₁"})
    conds = {f for f in allf if isprop[f]}
    pclo = reach_union(g.nodes, succ_prop,
                       lambda v: (g.succ[v] & conds) | ({"@cmp"} if g.succ[v] & compare else set())
                       | {("@inst", w) for w in g.succ[v] if w in atomic} if v not in allf else set())

    # 対象
    roots = []
    for r in root_names:
        try:
            roots.append(g.resolve(r))
        except KeyError as e:
            print("見つからない：", e, file=sys.stderr)
    inside = lambda x: any(g.module(x) == f or g.module(x).startswith(f + ".") for f in folders)  # noqa: E731
    cand = g.closure(roots) if roots and root_names_for_target is None else g.nodes
    target = sorted(x for x in cand if inside(x) or x in roots)

    def tier_from(fs, extra_size=False, takesD=False, takesP=False):
        t = 0
        if takesP:
            t = 1
        if takesD:
            t = max(t, 2)
        for f in fs:
            c = cls_of.get(f)
            if c:
                t = max(t, TIER_ORDER.index(tier_of_cls[c]))
        if extra_size:
            t = max(t, 3)
        return TIER_ORDER[t]

    # フィールドから直接定義された量：構造体と同じモジュールの、名前空間の直下の定義（D.k、D.n、D.a、D.M など）
    basic = {x for x in g.nodes if x.startswith(S + ".") and x.count(".") == S.count(".") + 1
             and g.module(x) == dS["module"] and x not in allf and not isprop[x]}
    rows = {}
    for n in target:
        T = g.type_deps[n]
        V = g.succ[n] - T
        takesD = S in T
        takesP = Pn in T or takesD
        st_direct = T & allf
        st_quant = sorted(x for x in T if x.startswith(S + ".") and x not in allf and not isprop[x]
                          and g.decls[x]["instance"] == "0" and g.decls[x]["kind"] == "def")
        st_supp = set(st_direct)
        named = set(st_direct)
        carriers = collections.defaultdict(set)
        for x in T:
            if not isprop[x] and x not in stop:
                sx = supp.get(x, frozenset())
                st_supp |= sx
                if x in basic:
                    named |= sx
                elif x.startswith(S + ".") or x.startswith(Pn + "."):
                    for f in sx:
                        carriers[f].add(x)
        pr_direct = V & allf
        clo = pclo.get(n, frozenset())
        clo_conds = {x for x in clo if isinstance(x, str) and x in allf}
        cmp_direct = bool(g.succ[n] & compare)
        cmp_clo = "@cmp" in clo
        inst_direct = sorted(w for w in g.succ[n] if w in atomic)
        inst_clo = sorted(x[1] for x in clo if isinstance(x, tuple))
        # 条件の入口：直接使う Prop の宣言のうち、その閉包が条件を含むもの
        entries = collections.defaultdict(list)
        for w in g.succ[n]:
            if isprop[w] and w not in allf:
                for c in pclo.get(w, ()):
                    if isinstance(c, str) and c in allf:
                        entries[c].append(w)
        rows[n] = dict(
            takesD=takesD, takesP=takesP, st_direct=st_direct, st_quant=st_quant, st_supp=st_supp,
            named=named, carriers=carriers,
            pr_direct=pr_direct, clo_conds=clo_conds, cmp_direct=cmp_direct, cmp_clo=cmp_clo,
            inst_direct=inst_direct, inst_clo=inst_clo, entries=entries,
            t_supp=tier_from(st_supp, takesD=takesD, takesP=Pn in T or takesD),
            t_stmt=tier_from(named, takesD=takesD, takesP=Pn in T or takesD),
            t_direct=tier_from(named | pr_direct, cmp_direct or bool(inst_direct), takesD, Pn in T or takesD),
            t_proof=tier_from(named | clo_conds, cmp_clo, takesD, Pn in T or takesD),
        )
        if not takesD and not (Pn in T):
            # D も P も主張に無い宣言：主張の台にフィールドが入っていれば（D を通さずには起きないが）その段
            for k in ("t_supp", "t_stmt", "t_direct", "t_proof"):
                if rows[n][k] in ("ウ",):
                    rows[n][k] = "ア"
    # 仮定の場面：決めた補題を、それ以上たどらない「仮定」とみなしたときの証明の段
    scen = []
    acc = set()
    for sc in spec.get("scenarios", []):
        names = set()
        for x in sc["assume"]:
            try:
                names.add(g.resolve(x))
            except KeyError as e:
                print("場面の補題が見つからない：", e, file=sys.stderr)
        if sc.get("extends_previous"):
            names |= acc
        acc = set(names)
        tag = ("@assume", sc["name"])

        def succ_prop_s(v, names=names):
            if v in names:
                return ()
            return succ_prop(v)

        def own_s(v, names=names, tag=tag):
            if v in allf:
                return set()
            o = (g.succ[v] & conds) | ({"@cmp"} if g.succ[v] & compare else set()) \
                | {("@inst", w) for w in g.succ[v] if w in atomic}
            return {tag} if v in names else o

        pc = reach_union(g.nodes, succ_prop_s, own_s)
        res = {}
        for n in target:
            r = rows[n]
            clo = pc.get(n, frozenset())
            cc = {x for x in clo if isinstance(x, str) and x in allf}
            res[n] = (tier_from(r["named"] | cc, "@cmp" in clo, r["takesD"], r["takesP"] and (Pn in g.type_deps[n] or r["takesD"])), cc)
            if not r["takesD"] and Pn not in g.type_deps[n] and res[n][0] == "ウ":
                res[n] = ("ア", cc)
        scen.append((sc, names, res))
    rx = re.compile(lb["source_regex"])
    sites = {n: logbound_sites(a.ed, g, n, rx) for n in target if rows[n]["cmp_direct"]}

    # ---- 長い表 ----
    ddir = os.path.join(ROOT_DIR, "study", "data", a.ed)
    fs = lambda s: " ".join(sorted(fshort(x) for x in s))  # noqa: E731
    with open(os.path.join(ddir, out + ".tsv"), "w", encoding="utf-8") as fh:
        fh.write("\t".join(["name", "module", "line", "kind", "takes_D", "takes_P", "tier_support", "tier_statement", "tier_direct",
                            "tier_proof", "statement_fields", "statement_quantities", "statement_support",
                            "proof_direct_fields", "proof_closure_conditions", "compare_direct", "compare_closure",
                            "size_instances_direct", "size_instances_closure"]
                           + [f"tier_proof[{sc['name']}]" for sc, _, _ in scen]) + "\n")
        for n in target:
            r = rows[n]
            fh.write("\t".join(str(x) for x in [
                n, g.module(n), g.decls[n]["line"], g.decls[n]["kind"], int(r["takesD"]), int(r["takesP"]),
                r["t_supp"], r["t_stmt"], r["t_direct"], r["t_proof"], fs(r["st_direct"]),
                " ".join(x.rsplit(".", 1)[-1] for x in r["st_quant"]), fs(r["st_supp"]), fs(r["pr_direct"]),
                fs(r["clo_conds"]), int(r["cmp_direct"]), int(r["cmp_clo"]),
                " ".join(short(x) for x in r["inst_direct"]), len(set(r["inst_clo"]))]
                + [res[n][0] for _, _, res in scen]) + "\n")
    with open(os.path.join(ddir, out + "-logbound.tsv"), "w", encoding="utf-8") as fh:
        fh.write("name\tmodule\tline\tform\tinequality\tsource_line\n")
        for n in sorted(sites):
            for (ln, form, stmt, txt) in sites[n]:
                fh.write("\t".join([n, g.module(n), str(ln), form, stmt, txt]) + "\n")

    # ---- 要約 ----
    buf = []
    p = buf.append
    p(f"## {a.ed}：{spec['title']}\n")
    p("道具 `study/tools/data_dependence.py` の出力（`--spec " + os.path.relpath(a.spec, ROOT_DIR) + "`）。長い表は `"
      + out + ".tsv`、大きさの比較の場所は `" + out + "-logbound.tsv`。\n")
    p("段：" + "、".join(f"{k}＝{v}" for k, v in spec["tiers"].items()) + "。\n")
    p("成分の区分：" + "；".join(f"{c['name']}（{c['tier']}）：" + "、".join(c["fields"]) for c in spec["classes"])
      + (f"；P：" + "、".join(spec.get("param_fields", [])) if pfields else "") + "。"
      + ("未分類のフィールド：" + "、".join(fshort(x) for x in unclassified) + "（オ に入れた）。" if unclassified else "") + "\n")
    p(f"対象：フォルダ {', '.join(folders)} の宣言のうち、根 {len(roots)} 個の閉包に入るもの：{len(target)} 個"
      f"（定理 {sum(1 for n in target if g.decls[n]['kind'] == 'thm')}）。\n")
    # 段 × 三つの見方
    p("### 段ごとの数（対象の全部の宣言）\n")
    hd = ["見方"] + TIER_ORDER
    rr = []
    for key, lab in (("t_supp", "主張の台の段"), ("t_stmt", "主張の段"), ("t_direct", "直接の段"), ("t_proof", "証明の段")):
        c = collections.Counter(rows[n][key] for n in target)
        rr.append([lab] + [c.get(t, 0) for t in TIER_ORDER])
    for key, lab in (("t_supp", "主張の台の段（定理だけ）"), ("t_stmt", "主張の段（定理だけ）"), ("t_proof", "証明の段（定理だけ）")):
        c = collections.Counter(rows[n][key] for n in target if g.decls[n]["kind"] == "thm")
        rr.append([lab] + [c.get(t, 0) for t in TIER_ORDER])
    for sc, names, res in scen:
        c = collections.Counter(res[n][0] for n in target if g.decls[n]["kind"] == "thm")
        rr.append([f"証明の段（定理だけ。場面：{sc['name']}）"] + [c.get(t, 0) for t in TIER_ORDER])
    p(md_table(hd, rr) + "\n")
    for sc, names, res in scen:
        p(f"- 場面「{sc['name']}」：{sc.get('note', '')}仮定にした補題（{len(names)}）："
          + "、".join(f"`{short(x)}`" for x in sorted(names)) + "。\n")
    # 主張の段 → 証明の段
    p("### 主張の段 → 証明の段（定理だけ）\n")
    p("行が主張の段、列が証明の段。対角より右は、主張が要る成分より多くの条件を、証明が使っているもの（切り分けの候補が入る所）。\n")
    cc = collections.Counter((rows[n]["t_stmt"], rows[n]["t_proof"]) for n in target if g.decls[n]["kind"] == "thm")
    p(md_table(["主張＼証明"] + TIER_ORDER, [[s] + [cc.get((s, t), 0) for t in TIER_ORDER] for s in TIER_ORDER]) + "\n")
    # フォルダ × 証明の段
    p("### フォルダごと（定理だけ。数は 主張の段／証明の段）\n")
    fol = collections.defaultdict(lambda: collections.Counter())
    for n in target:
        if g.decls[n]["kind"] != "thm":
            continue
        f = ".".join(g.module(n).split(".")[1:3]) if g.module(n).startswith("New.NumberTheory") else g.folder(n, 2).removeprefix("New.")
        fol[f][("s", rows[n]["t_stmt"])] += 1
        fol[f][("p", rows[n]["t_proof"])] += 1
    p(md_table(["フォルダ"] + TIER_ORDER, [[f] + [f"{fol[f][('s', t)]}／{fol[f][('p', t)]}" for t in TIER_ORDER]
                                         for f in sorted(fol)]) + "\n")
    # 条件のフィールドごと
    p("### 条件のフィールドごと：直接使う宣言と、証明の閉包に入る定理の数（対象の中）\n")
    rr = []
    for f in sorted(conds, key=lambda x: (TIER_ORDER.index(tier_of_cls[cls_of[x]]), cls_of[x], x)):
        dct = [n for n in target if f in rows[n]["pr_direct"] or f in rows[n]["st_direct"]]
        clo = [n for n in target if f in rows[n]["clo_conds"] and g.decls[n]["kind"] == "thm"]
        rr.append([fshort(f), cls_of[f], len(dct), len(clo), "、".join(f"`{short(x)}`" for x in dct[:4]) + ("…" if len(dct) > 4 else "")])
    p(md_table(["条件", "区分", "直接使う", "閉包に入る定理", "直接使う宣言（先頭 4）"], rr) + "\n")
    # 原子のインスタンス
    p("### 大きさのインスタンス：対象の中で直接使う宣言の数\n")
    p("HasLogBound のインスタンスのうち、主張に特定の量が現れるもの（構造的な積・和・冪のインスタンスは除く）。"
      "その量の大きさ（対数の上下の評価）を使ったことを表す。かっこ内は、そのインスタンスの証明の閉包の条件。\n")
    ic = collections.Counter(w for n in target for w in rows[n]["inst_direct"])
    rr = []
    for w, k in ic.most_common():
        cw = {x for x in pclo.get(w, ()) if isinstance(x, str) and x in allf}
        rr.append([f"`{short(w)}`", " ".join(x.rsplit('.', 1)[-1] for x in atomic[w]), k, fs(cw)])
    p(md_table(["インスタンス", "量", "直接使う宣言", "インスタンスの証明が使う条件"], rr) + "\n")

    # 条件への門
    def gates(min_tier, inner):
        """対象の宣言が直接使う補題のうち、閉包で min_tier 以上の条件を持ち込むもの。inner なら対象の中の補題も含める。"""
        cnt = collections.Counter()
        for n in target:
            for w in g.succ[n]:
                if isprop[w] and w not in allf and (inner or not inside(w)) and w not in compare and w != n:
                    if any(isinstance(c, str) and c in allf and TIER_ORDER.index(tier_of_cls[cls_of[c]]) >= min_tier
                           for c in pclo.get(w, ())):
                        cnt[w] += 1
        rr = []
        for w, k in cnt.most_common(a.gates):
            cs = {c for c in pclo.get(w, ()) if isinstance(c, str) and c in allf}
            klass = sorted({cls_of[c] for c in cs if TIER_ORDER.index(tier_of_cls[cls_of[c]]) >= min_tier},
                           key=lambda q: (TIER_ORDER.index(tier_of_cls[q]), q))
            stmt = decl_statement(a.ed, g, w, 120).replace("|", "\\|")
            rr.append([f"`{short(w)}`", g.module(w).removeprefix("New."), k, "・".join(klass), f"`{stmt}`" if stmt else ""])
        return md_table(["補題", "モジュール", "直接使う対象の宣言", "持ち込む条件の区分", "主張"], rr) + "\n"

    p("### 条件への門：対象の宣言が直接使う、対象の外の補題で、閉包で エ・オ の条件を持ち込むもの\n")
    p("対象の定理が条件を使うとき、どの補題を通って入るか。対象の外（Setting、NumberTheory.Fields など）の補題のうち、"
      "対象の宣言が直接使い、その証明の閉包が エ・オ の条件を使うものを、直接使う対象の宣言の数の順に並べる。"
      "主張は、ソースからおよそ読んだもの。\n")
    p(gates(3, False))
    p("### オ の条件への門：対象の宣言が直接使う補題（対象の中も含む）で、閉包で オ の条件を持ち込むもの\n")
    p(gates(4, True))

    # 主な宣言
    p("### 主な宣言\n")
    p("段は、主張の段（名指し）・直接の段・証明の段。主張の台の段は、詳細の方に書く。「閉包の補題」は、証明の閉包（Prop の宣言だけをたどる）の中の、対象のフォルダの定理を、証明の段ごとに数えたもの（主張の段は かっこ内）。\n")
    p("#### 一覧\n")
    rr = []
    thm_set = {n for n in target if g.decls[n]["kind"] == "thm"}
    pc_cache = {}
    for n in roots:
        r = rows.get(n)
        if not r:
            continue
        cl = {x for x in g.closure([n]) if x in thm_set and x != n}
        # Prop だけをたどる閉包
        seen, st = {n}, [n]
        while st:
            v = st.pop()
            for w in succ_prop(v):
                if w not in seen:
                    seen.add(w)
                    st.append(w)
        cl = {x for x in seen if x in thm_set and x != n}
        pc_cache[n] = cl
        cp = collections.Counter(rows[x]["t_proof"] for x in cl)
        cs = collections.Counter(rows[x]["t_stmt"] for x in cl)
        rr.append([f"`{short(n)}`", f"{g.module(n).removeprefix('New.')}:{g.decls[n]['line']}", r["t_stmt"], r["t_direct"],
                   r["t_proof"], " ".join(f"{t}{cp.get(t, 0)}({cs.get(t, 0)})" for t in TIER_ORDER)])
    p(md_table(["宣言", "場所", "主張の段", "直接の段", "証明の段", "閉包の補題 段:証明(主張)"], rr) + "\n")
    if scen:
        p("場面ごとの証明の段（主な宣言）。閉包の補題の数は、その場面での証明の段ごと。\n")
        rr = []
        for n in roots:
            if n not in rows:
                continue
            row = [f"`{short(n)}`", rows[n]["t_proof"]]
            for sc, names, res in scen:
                cl = pc_cache.get(n, set())
                cp = collections.Counter(res[x][0] for x in cl)
                rem = {cls_of[c] for c in res[n][1] if TIER_ORDER.index(tier_of_cls[cls_of[c]]) >= 3}
                row.append(f"{res[n][0]}（" + " ".join(f"{t}{cp.get(t, 0)}" for t in TIER_ORDER) + "）" + ("：" + "・".join(sorted(rem)) if rem else ""))
            rr.append(row)
        p(md_table(["宣言", "証明の段"] + [f"場面：{sc['name']}" for sc, _, _ in scen], rr) + "\n")
    p("#### 宣言ごとの詳細\n")
    for n in roots:
        r = rows.get(n)
        if not r:
            continue
        p(f"##### `{short(n)}`（{g.module(n).removeprefix('New.')}:{g.decls[n]['line']}）\n")
        p(f"- D を取る：{'はい' if r['takesD'] else 'いいえ'}。P を取る：{'はい' if r['takesP'] else 'いいえ'}。"
          f"段：主張 {r['t_stmt']}、直接 {r['t_direct']}、証明 {r['t_proof']}。")
        p(f"- 主張に直接現れるフィールド：{fs(r['st_direct']) or '—'}。主張に現れる D の量：{'、'.join(x.rsplit('.', 1)[-1] for x in r['st_quant']) or '—'}。")
        p(f"- 主張の台（定義をたどって届くフィールド）：{fs(r['st_supp']) or '—'}（台の段 {r['t_supp']}）。")
        hi_f = sorted((f for f in r["st_supp"] - r["named"] if TIER_ORDER.index(tier_of_cls[cls_of[f]]) >= 3), key=fshort)
        if hi_f:
            p("- 台にだけ入る エ・オ の成分と、それを持ち込む主張の量：" + "；".join(
                f"{fshort(f)} ← " + "、".join(sorted(x.removeprefix(S + '.').removeprefix('New.') for x in r['carriers'][f])[:6])
                + (" ほか" if len(r["carriers"][f]) > 6 else "") for f in hi_f) + "。")
        p(f"- 証明に直接現れるフィールド：{fs(r['pr_direct']) or '—'}。")
        p(f"- 証明の閉包の条件：{fs(r['clo_conds']) or '—'}。")
        # 入口：直接使う Prop の宣言ごとに、その閉包が持ち込む条件の区分（主張の名指しと直接の使用で済むものは除く）
        own = r["named"] | r["pr_direct"]
        by_w = collections.defaultdict(set)
        for c, ws in r["entries"].items():
            if c in own:
                continue
            for w in ws:
                by_w[w].add(c)
        ent = []
        for w, cs in by_w.items():
            tmax = max(TIER_ORDER.index(tier_of_cls[cls_of[c]]) for c in cs)
            if tmax < 3:
                continue
            klass = sorted({cls_of[c] for c in cs if TIER_ORDER.index(tier_of_cls[cls_of[c]]) >= 3},
                           key=lambda k: (TIER_ORDER.index(tier_of_cls[k]), k))
            ent.append((-tmax, short(w), "・".join(klass)))
        ent.sort()
        if ent:
            p(f"- 条件の入口（直接使う補題のうち、閉包で エ・オ の条件を持ち込むもの。{len(ent)} 個）：" + "；".join(
                f"`{w}`（{k}）" for _, w, k in ent[:14]) + ("；…" if len(ent) > 14 else "") + "。")
        p(f"- 大きさの比較：直接 {'使う' if r['cmp_direct'] else '使わない'}、閉包で {'使う' if r['cmp_clo'] else '使わない'}。"
          f"直接使う大きさのインスタンス：{'、'.join(' '.join(x.rsplit('.', 1)[-1] for x in atomic[w]) for w in r['inst_direct']) or '—'}。"
          f"閉包の中の大きさのインスタンス：{len(set(r['inst_clo']))} 種。")
        for (ln, form, stmt, txt) in sites.get(n, []):
            p(f"  - {ln} 行（{form}）：`{stmt or txt}`")
        cl = pc_cache.get(n, set())
        cmpu = sorted(x for x in cl if rows[x]["cmp_direct"])
        if cmpu:
            p(f"- 閉包の中で比較の補題を直接使う定理（{len(cmpu)}）：" + "、".join(f"`{short(x)}`" for x in cmpu[:12]) + ("…" if len(cmpu) > 12 else ""))
        p("")
    open(os.path.join(ddir, out + ".md"), "w", encoding="utf-8").write("\n".join(buf) + "\n")
    print(f"{len(target)} 宣言 → {os.path.join(ddir, out)}.{{md,tsv}}、-logbound.tsv")


if __name__ == "__main__":
    main()
