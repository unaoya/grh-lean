"""宣言の依存グラフの共通の部品。読むだけ。

調査の途中でその場で何度も書いた処理（依存の読み込み、名前の解決、閉包、最短の道、フォルダごとの数、
閉包の比べ、合流点、入口の辺、名前の検索）を、一か所にまとめたもの。コマンドとしては dg.py から使う。

材料：study/data/<版>/decls.*.tsv（dump_decls.lean の出力）と decls.choose.tsv（choose_uses.lean の出力）。
自動生成の宣言は親に寄せる（summarize_decls.fold_parents）。

辺の見方（edge_kinds.py と同じ）：
  全部                  すべての辺
  存在を除く            定義の値の中で存在定理を choose する辺を除く
  定義の中の定理を除く  定義の値の中の定理への辺を全部除く（choose で作る定義を使うだけで存在定理の証明全体が入るのを避ける）
"""
import collections
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from concept_tree import load  # noqa: E402
from summarize_decls import fold_parents, read_tsv  # noqa: E402

STUDY = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
EDITIONS = ["grh", "grh-compact"]
VIEWS = ["全部", "存在を除く", "定義の中の定理を除く"]


class Graph:
    """一つの版の、宣言の依存グラフ。succ[x] は x が使う宣言の集合。"""

    def __init__(self, edition, view="全部", drop_shared_proofs=False):
        """drop_shared_proofs：ほかの宣言が作った補助の証明（`P._proof_N`）だけを通る辺 x → P を除く。
        Lean は同じ型の入れ子の証明を一つの `_proof_N` にまとめて使い回すので、親に寄せると、
        x が P の中身を使っていなくても x → P の辺ができる（例：compact の integralRamified → scaledInclusion）。"""
        self.edition = edition
        self.view = view
        pre = os.path.join(STUDY, "data", edition, "decls")
        self.decls, self.nodes, td, vd = load(pre)
        self.type_deps = td
        if view == "全部":
            self.succ = {n: (td[n] | vd[n]) & self.nodes for n in self.nodes}
        else:
            self.succ = self._view_succ(pre, td, vd, view)
        if drop_shared_proofs:
            self._drop_shared_proofs(pre)
        self._users = None

    def _drop_shared_proofs(self, pre):
        par = fold_parents({r["name"]: r for r in read_tsv(pre + ".decls.tsv")})
        aux = re.compile(r"_proof_\d+$")
        real = collections.defaultdict(set)
        for r in read_tsv(pre + ".deps.tsv"):
            u = par.get(r["name"])
            if u not in self.nodes:
                continue
            for d in r["type_deps"].split() + r["value_deps"].split():
                v = par.get(d)
                if v is None or v == u or v not in self.nodes:
                    continue
                rest = d[len(v) + 1:] if d.startswith(v + ".") else ""
                if not (rest and all(aux.match(c) for c in rest.split("."))):
                    real[u].add(v)
        self.dropped = sum(len(self.succ[n] - real[n]) for n in self.nodes)
        self.succ = {n: self.succ[n] & real[n] for n in self.nodes}

    def _view_succ(self, pre, td, vd, view):
        raw = {r["name"]: r["value_deps"].split() + r["type_deps"].split() for r in read_tsv(pre + ".deps.tsv")}
        par = fold_parents({r["name"]: r for r in read_tsv(pre + ".decls.tsv")})
        isthm = {n: self.decls[n]["kind"] == "thm" for n in self.nodes}
        chosen = set()
        for r in read_tsv(pre + ".choose.tsv"):
            a, b = par.get(r["definition"]), par.get(r["theorem"])
            if not (a and b and a in self.nodes and b in self.nodes):
                continue
            if a != b:
                chosen.add((a, b))
            else:
                for x in raw.get(r["theorem"], []):
                    y = par.get(x)
                    if y and y in self.nodes and y != a and isthm[y]:
                        chosen.add((a, y))
        drop = {"存在を除く": {"存在を構成に"}, "定義の中の定理を除く": {"存在を構成に", "定義の中の証明"}}[view]
        succ = {}
        for u in self.nodes:
            s = set()
            for v in (td[u] | vd[u]) & self.nodes:
                if v in td[u]:
                    k = "主張"
                elif not isthm[u] and isthm[v]:
                    k = "存在を構成に" if (u, v) in chosen else "定義の中の証明"
                else:
                    k = "証明"
                if k not in drop:
                    s.add(v)
            succ[u] = s
        return succ

    # ---- 名前 ----
    def resolve(self, name):
        """New. の有無を問わず名前を解決する。名前空間を省いた名前でも、末尾が一致する宣言が一つならそれ。決まらなければ候補を挙げて止まる。"""
        for c in (name, "New." + name, name.removeprefix("New.")):
            if c in self.nodes:
                return c
        cand = [n for n in self.nodes if n.endswith("." + name)]
        if len(cand) == 1:
            return cand[0]
        if not cand:
            cand = [n for n in self.nodes if n.endswith("." + name.split(".")[-1])]
        raise KeyError(f"{self.edition} で {name} が一つに決まらない。候補：{cand[:8]}")

    def search(self, pattern, kinds=None):
        """名前が正規表現に合う宣言（自動生成は親に寄せた後）。"""
        r = re.compile(pattern)
        return sorted(n for n in self.nodes if r.search(n) and (not kinds or self.decls[n]["kind"] in kinds))

    def module(self, n):
        return self.decls[n]["module"]

    def folder(self, n, level=2):
        """モジュール名の先頭 level 段（level=2 なら Lib.Adelic、New.Spanning など）。"""
        return ".".join(self.module(n).split(".")[:level])

    def is_new(self, n):
        return self.module(n).startswith(("New", "Main", "Statements"))

    # ---- たどる ----
    def closure(self, roots, ban=(), stop=()):
        """roots から依存をたどって届く宣言。ban の宣言には入らない。stop の宣言には入るがその先へは進まない。"""
        ban, stop = set(ban), set(stop)
        s = set(roots)
        st = list(roots)
        while st:
            x = st.pop()
            if x in stop and x not in roots:
                continue
            for y in self.succ[x]:
                if y not in s and y not in ban:
                    s.add(y)
                    st.append(y)
        return s

    def dist(self, roots, ban=()):
        """roots からの最短の段数。"""
        ban = set(ban)
        d = {r: 0 for r in roots}
        q = collections.deque(roots)
        while q:
            x = q.popleft()
            for y in self.succ[x]:
                if y not in d and y not in ban:
                    d[y] = d[x] + 1
                    q.append(y)
        return d

    def path(self, src, target, ban=()):
        """src から target（宣言、または宣言を受け取って真偽を返す関数）への最短の道。無ければ None。"""
        ban = set(ban)
        hit = target if callable(target) else (lambda n: n == target)
        par = {src: None}
        q = collections.deque([src])
        while q:
            x = q.popleft()
            if hit(x) and x != src:
                p = []
                while x:
                    p.append(x)
                    x = par[x]
                return p[::-1]
            for y in sorted(self.succ[x]):
                if y not in par and y not in ban:
                    par[y] = x
                    q.append(y)
        return None

    def users(self):
        """users()[v] は v を直接使う宣言の集合。"""
        if self._users is None:
            u = collections.defaultdict(set)
            for x in self.nodes:
                for y in self.succ[x]:
                    u[y].add(x)
            self._users = u
        return self._users

    # ---- 比べる ----
    def count_by(self, S, level=2, only_new=False):
        c = collections.Counter()
        for n in S:
            if only_new and not self.is_new(n):
                continue
            c[self.folder(n, level)] += 1
        return c

    def frontier(self, A, B, only_new=False):
        """A の閉包と B の閉包の共通部分のうち極大なもの（共通部分の中に直接の利用者がいない宣言）。"""
        common = self.closure(A) & self.closure(B)
        out = []
        for x in common:
            if only_new and not self.is_new(x):
                continue
            if not any(u in common for u in self.users().get(x, ())):
                out.append(x)
        return out, common

    def entries(self, inside, outside_pred):
        """inside（宣言の集合）の中から、outside_pred を満たす宣言へ入る辺 (u, v)。"""
        return [(u, v) for u in inside if not outside_pred(u) for v in self.succ[u] if v in inside and outside_pred(v)]


def editions(arg):
    """'both' なら両方の版、そうでなければその版。"""
    return EDITIONS if arg == "both" else [arg]


def md_table(head, rows):
    out = ["| " + " | ".join(head) + " |", "|" + "|".join("---:" if i else "---" for i in range(len(head))) + "|"]
    for r in rows:
        out.append("| " + " | ".join(str(x) for x in r) + " |")
    return "\n".join(out)
