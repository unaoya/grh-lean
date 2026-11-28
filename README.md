# GRH for Dirichlet L-functions, in Lean 4

> **About this fork.** This fork adds [`study/`](study/README.md): Japanese reading
> notes and analysis tools for the two editions at upstream commit `72fead1`, by
> Naoya Umezaki with Claude. It studies the structure of the existing Lean
> formalization. We built both editions and checked the axioms printed for the
> five main theorems; we did not run Comparator. The notes include readings and
> classifications by AI, and make no claim that the proof is correct. This fork
> is not affiliated with the upstream authors. Everything it changes relative to
> upstream `72fead1` is in its commit history. The text below this note is the
> upstream README, and describes the upstream code.
>
> **このフォークについて。** このリポジトリでは、上流コミット `72fead1` の二つの版を
> 対象に、日本語の読解ノートと分析の道具を [`study/`](study/README.md) に加えています
> （Naoya Umezaki と Claude による）。既存の Lean の形式化の構造を調べた読解資料です。
> 上流 `72fead1` の両版のビルドと、五つの主定理の公理の出力を確かめました。Comparator は
> 走らせていません。解説には AI による読解と分類を含み、証明が正しいとは主張しません。
> このフォークは上流の作者とは関係がありません。上流 `72fead1` からの変更は、すべて
> このフォークのコミット履歴にあります。この節より下は上流の README で、上流のコードに
> ついての記述です。

Research artifact. Not maintained and not accepting contributions.

A Lean 4 proof of the Riemann Hypothesis and of the Generalized Riemann
Hypothesis for Dirichlet L-functions, built on Mathlib and using only the
axioms `propext`, `Classical.choice` and `Quot.sound`.

The proof is based on Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf).
This repository is a shorter version, produced in collaboration with my
colleagues at Anthropic, and Claude.

## Two editions

- `grh/`: readable edition, about 300,000 lines. Start at `grh/GUIDE.md`.
- `grh-compact/`: the same five theorems, about 76,000 lines.

Each folder is its own Lake project with its own README.

## Build

Needs Lean v4.35.0 and Mathlib at commit 56a00585. In either folder:

    lake exe cache get
    lake build
    lake env lean scripts/PrintAxioms.lean

A build takes one to two hours on 12 cores with 24 GB of memory (about
85 minutes more if the Mathlib cache is missing).

## Status

The proof has passed machine checks only, listed in each folder's README.
No mathematician has read it through, and no paper comes with it.

## License

Apache 2.0, Copyright 2026 Anthropic, PBC. See `LICENSE`, and `NOTICE` and
`ATTRIBUTION.md` in each folder.
