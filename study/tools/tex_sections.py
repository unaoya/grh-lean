#!/usr/bin/env python3
"""TeX の文書から、ラベルで区切った範囲を取り出す・差し替える。

一つの TeX ファイルを、何人かで分担して書き直すための道具。範囲は、
「\\label{START} を含む行」から「\\label{END} を含む行の直前」まで。
END には、ラベルの代わりに、行に含まれる文字列（例：\\appendix）も書ける。

  extract  TEX START END OUT            範囲を OUT に書き出す
  replace  TEX START END FRAGMENT       TEX の範囲を FRAGMENT の中身で差し替える
  assemble TEX START END FRAGMENT OUT   差し替えた全体を OUT に書く（TEX は変えない）

差し替えの前後で、範囲の外は一文字も変わらない。
"""
import io
import sys


def find(lines, key, start=0):
    pats = ["\\label{%s}" % key, key]
    for pat in pats:
        hits = [i for i in range(start, len(lines)) if pat in lines[i]]
        if hits:
            if pat == pats[0] and len([i for i in range(len(lines)) if pat in lines[i]]) != 1:
                sys.exit("ラベル %s が一つに決まらない" % key)
            return hits[0]
    sys.exit("見つからない：%s" % key)


def span(lines, a, b):
    i = find(lines, a)
    j = find(lines, b, i + 1)
    return i, j


def main():
    if len(sys.argv) < 6:
        sys.exit(__doc__)
    cmd, tex, a, b = sys.argv[1:5]
    lines = io.open(tex, encoding="utf-8").read().split("\n")
    i, j = span(lines, a, b)
    if cmd == "extract":
        io.open(sys.argv[5], "w", encoding="utf-8").write("\n".join(lines[i:j]) + "\n")
        print("%s：%d〜%d 行（%d 行）→ %s" % (a, i + 1, j, j - i, sys.argv[5]))
        return
    frag = io.open(sys.argv[5], encoding="utf-8").read().rstrip("\n").split("\n")
    out = lines[:i] + frag + lines[j:]
    dest = tex if cmd == "replace" else sys.argv[6]
    if cmd not in ("replace", "assemble"):
        sys.exit(__doc__)
    io.open(dest, "w", encoding="utf-8").write("\n".join(out))
    print("%s：%d 行 → %d 行。%s に書いた" % (a, j - i, len(frag), dest))


if __name__ == "__main__":
    main()
