# Interface skeleton

This directory holds the interface skeleton of the library while its architecture is being
designed: the core definitions as real Lean, and the target statements of the items of the spine
reference as theorems whose proofs are still `sorry`.

There are no target statements here at present: the last one, Gottesman's Theorem 6.9, is proved in
`FTQCLean/Clifford/Matrix/Universality.lean`. While there is none, `lake build FTQCSkel` reports a
missing directory; `lake build` is not affected.

- It is a separate Lake library, `FTQCSkel` (`skeleton/FTQCSkel/A/B.lean` is the module
  `FTQCSkel.A.B`). It is not part of `FTQCLean`, is not built by `lake build`, and never imports
  `FTQCLean`. Build one module with `lake build FTQCSkel.A.B`.
- A skeleton file mirrors the planned library file of the same path and uses the final
  declaration names. When a unit of work is implemented, its skeleton files are moved into
  `FTQCLean/` with every proof completed, and deleted here.
- `sorry` is allowed here and nowhere else in the repository.
