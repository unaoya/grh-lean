# Refactored edition (work in progress)

This folder is a snapshot of the refactored edition of the Lean proof in `../grh/`.
The refactoring keeps the five main theorems and their axioms unchanged; it rewrites
existence statements into explicit definitions with specification lemmas, removes
declarations the main theorems do not use, and moves declarations to where they belong.

- Snapshot: `snap-20261129-8` (commit `9060db1` of the working repository, which is not published)
- Checked at this snapshot: full `lake build`; the statements of the five main theorems;
  their axioms (`propext`, `Classical.choice`, `Quot.sound`)
- The notes under `../study/` describe this snapshot.
- `README.md`, `GUIDE.md`, `INDEX.md` and `CONTENTS.md` here are still those of the original
  edition and have not been brought up to date.
