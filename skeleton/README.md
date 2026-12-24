# Interface skeleton

This directory holds target statements whose proofs are still `sorry`. At present there is one:
the general case of the universality theorem, in `FTQCSkel/Clifford/Matrix/Universality.lean`.

- It is a separate Lake library, `FTQCSkel` (`skeleton/FTQCSkel/A/B.lean` is the module
  `FTQCSkel.A.B`). It is not part of `FTQCLean` and is not built by `lake build`. A skeleton file
  may import modules of `FTQCLean`; the library never imports the skeleton. Build one module with
  `lake build FTQCSkel.A.B`.
- A skeleton file mirrors the planned library file of the same path and uses the final
  declaration names. When a unit of work is implemented, its skeleton files are moved into
  `FTQCLean/` with every proof completed, and deleted here.
- `sorry` is allowed here and nowhere else in the repository.
