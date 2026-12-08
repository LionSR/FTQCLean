# QICLean reuse: migration map for FTQCLean

Snapshot: 2026-12-08, FTQCLean at 62,345 Lean lines; QICLean at the pinned revision
`d97904b3ee68320c174acd92b3ca869a5f14f44a` (`.lake/packages/QICLean`).

Policy. Generic quantum information has one home, QICLean: matrices, Kraus families, channels,
norms, partial traces, systems of sites, gates on a finite basis, Kronecker products, POVMs.
FTQCLean uses it and keeps only what speaks of codes, Pauli groups, Clifford groups, detectors,
decoders, gadgets, faults, and machines.

Classes used below.

* **A** — duplicate or near duplicate of a QICLean declaration. Delete and use the QICLean one.
* **B** — generic, absent from QICLean. Move upstream; the target directory is named.
* **C** — specific to fault tolerance or coding, or bound for Mathlib. Stays.

How this map was made, and its limits.

* Both libraries were parsed into fully qualified declaration lists (4,654 and 31,260
  declarations) and matched by name, by concept, and by reading the definitions on both sides.
* Nothing was compiled. Where the map says two definitions agree, that is a reading of the
  source, not a checked `rfl`. QICLean is only partly built in `.lake/packages` (the Sites and
  Circuit layers have no `.olean` yet).
* Line counts per class are estimates by declaration cluster, accurate to perhaps 15%.
* Blast radius is the number of FTQCLean files that mention the name, by `grep -rlE` over
  `FTQCLean/` and `skeleton/`; the occurrence count follows it. A file count includes the
  defining file.
* A second agent was editing FTQCLean during the audit (`FT/Gadget/EffectiveChain.lean`,
  `Clifford/Universality/`, `Stabilizer/BPT/`). Files added after the snapshot are not covered.

Present state of reuse (after steps 1–6, 2026-12-08, every step checked by a full `lake build`):
17 FTQCLean files import QICLean directly. FTQCLean has 68,097 Lean lines; steps 2–6 removed
653 net lines (step 2: 27, step 3: 20, step 4: 50, step 5: 546, step 6: 10). Section 0 records
what was done and what was skipped; section 6 is the list of what QICLean should receive next.
The tables of section 3 are the original audit and are not rewritten; where they disagree with
section 0, section 0 is the checked state.

## 0. Status of the FTQCLean-only steps 2–6

Every "same definition" claim used below was checked by compiling, not by reading.

### Step 2 — scalar and two-point helpers: done

* Done: the private `sum_F2` in `Clifford/Matrix/Gates.lean`, `FT/MagicM.lean`,
  `FT/TransversalV.lean`, `FT/Gadget/SteaneEC.lean`, `FT/GateTeleportation.lean`, and
  `sum_zmod_two`, `zmod_two_cases` in `Quantum/Channel/Noise.lean`, replaced by one public
  `F2.sum_univ_two` (`Binary/F2.lean`, a restatement of `Fin.sum_univ_two`: `rw [Fin.sum_univ_two]`
  does not fire on sums over `ZMod 2`) and the existing `F2.eq_zero_or_eq_one`.
* Done: the private `1/√2` helpers (`inv_sqrt_two_mul_self` in `Gates.lean` and
  `FT/CatState.lean`, `sqrt_two_inv_mul_self` in `FT/MagicM.lean`, `inv_sqrt_two_sq(')` in
  `Clifford/Universality/`, `star_inv_sqrt_mul_self` in `FT/GateTeleportation.lean`) replaced by
  `Complex.invSqrtTwo_mul_self`, `invSqrtTwo_sq`, `ofReal_sqrt_inv_mul_self`, `star_invSqrt`,
  `invSqrt_mul_self`. Note: `Complex.invSqrtTwo` is an `abbrev` of a `def`, so its lemmas do not
  rewrite `(↑√2)⁻¹` syntactically; they are used through a typed `have`.
* Skipped: `finrank_iSup_le_sum` (`Stabilizer/QuantumTanner`). It is over `F2`; QICLean's
  `Submodule.finrank_iSup_le_sum` is for `RCLike` inner product spaces. Not a duplicate.
* Skipped: `neg_one_pow_val_sum`. It is a statement about `hammingNorm`, not the two-term
  `ZMod.neg_one_pow_val_add`; replacing it would be a reproof, not a deletion.
* Kept: `sqrt_two_ne_zero` in `FT/CatState.lean` (used locally, one line).

### Step 3 — `piKron` → `Matrix.piKronecker`: done

* Done: `Matrix.piKron` and its lemmas deleted; 16 files renamed to `piKronecker` and QICLean's
  `piKronecker_apply`, `piKronecker_mul`, `piKronecker_one`, `conjTranspose_piKronecker`,
  `sum_piKronecker`, `trace_piKronecker`. `KrausFamily.sum_piKron` deleted.
* Kept, restated for `piKronecker`, in `Quantum/Register/PiKronecker.lean` (class B):
  `piKronecker_update_apply`, `piKronecker_update_add`, `piKronecker_update_smul_eq_smul` (the
  `c • M` form; QICLean's `piKronecker_update_smul` is a different statement),
  `piKronecker_pi_smul` (one scalar per site; QICLean's `piKronecker_smul` has one scalar for all
  sites, so the audit's "A" for `Bounds.lean`'s `piKron_smul` was wrong), `piKronecker_one_add`.

### Step 4 — vectors and partial traces in `FT/`: done except `kcomp`/`idK`

* Done: `FT.tensorState` → `Matrix.vecKronecker`; `kronecker_mulVec_tensorState` and
  `Matrix.kronecker_mulVec_prod` merged into one rectangular `Matrix.kronecker_mulVec_vecKronecker`
  (`FT/Threshold/StarCorrect.lean`, class B).
* Done: `FT.traceRight` → `Matrix.partialTraceRight`; `FT.prodVec`, `piKron_mulVec_prodVec`,
  `single_eq_prodVec` → `QuantumCircuit.productVector`, `piKronecker_mulVec_productVector`,
  `productVector_single`; `FT.colOf` → `Matrix.replicateCol Unit`; `vecMulVec_tensorState` →
  `vecMulVec_vecKronecker`.
* Done: `Qubit.onSite j K` is now an `abbrev` of `ManyBody.placeAt` (kept as a name because it
  fixes the basis to `F2`); `onSite_apply`, `onSite_one`, `onSite_mul`, `onSite_conjTranspose`,
  `onSite_eq_piKronecker` are one-line consequences of the `placeAt` lemmas. The private copy of
  `onSite_apply` was deleted. `onSite_mul_comm` (commutation at distinct sites) is class B.
* Skipped: `FT.kcomp`, `FT.idK`. The gadget layer states its families as raw `B → Matrix`
  families over `Type*`; QICLean's `KrausFamily` has its index in `Type`. Not a rename; needs
  the gadget layer restated on `KrausFamily`.
* Skipped (step 11, not 4): `Qubit.hadamard` (QICLean's `Qubit.hadamard` is the Fourier
  matrix, not definitionally FTQCLean's), `cnot`, `cz`, `swap` (different bundling),
  `ancillaEmbed`, and `hadamardFin2` (a candidate duplicate of QICLean's `Qubit.hadamard`).

### Step 5 — registers → `ManyBody`: done except `Register.blocks`

* `Quantum/Register/Basic.lean` and `Quantum/Channel/Operations.lean` are deleted.
* Done, checked equal by compiling: `Register.cut` → `ManyBody.cutEquiv` (with
  `cutEquiv_symm_apply_mem`, `cutEquiv_symm_apply_not_mem`); `Matrix.placeOn` → `ManyBody.place`
  (with `place_apply`, `place_add`, `place_smul`, `place_mul`, `place_one`); `Matrix.reducedOn S A`
  → `ManyBody.regionMatrix A S` (with `regionMatrix_apply`, `trace_regionMatrix`); the
  FTQCLean lemmas whose names contained `reducedOn`/`placeOn` were renamed accordingly
  (`QCode.DistGE.regionMatrix_eq`, `exists_regionMatrix_vecMulVec_eq`,
  `detects_supportedOperators_iff_regionMatrix`, `place_eq_sum_piKronecker`, ...).
* Done: `Matrix.IsSupportedOn` → `ManyBody.IsSupportedOn` (call sites `A.IsSupportedOn S` became
  `ManyBody.IsSupportedOn A S`; proofs keep dot notation on hypotheses); root
  `supportedOperators` → `ManyBody.supportedOperators`; `IsSupportedOn.apply_eq`, `.mono`, `.mul`,
  `supportedOperators_mono`, `_univ` from QICLean; `isSupportedOn_placeOn`,
  `isSupportedOn_iff_exists_placeOn` → `place_mem_supportedOperators`,
  `mem_supportedOperators_iff_exists_eq_place`; `isSupportedOn_piKron_ite`,
  `piKron_ite_eq_placeOn` → `piKronecker_mem_supportedOperators`, `piKronecker_eq_place`;
  `supportedOperators_eq_span_piKron` → `supportedOperators_toSubmodule_eq_span` (consumers in
  `Support.lean` and `FT/Transversal.lean` adapted to its set form).
* Done: `KrausFamily.pi`, `pi_op`, `isTP_pi`, `map_pi_piKron` → `ManyBody.prodFamily` and its
  lemmas; `KrausFamily.isSiteErrors_pi` renamed `isSiteErrors_prodFamily`.
* Done: `QCode.piKronecker_eq_reindex_kronecker` is now a one-line consequence of
  `ManyBody.reindex_cutEquiv_piKronecker`; the private `isSupportedOn_diagonal`
  (`Machine/AtomArray.lean`) → `ManyBody.diagonal_mem_supportedOperators`.
* Done, internal duplicates: `IsSupportedOn.submatrix_comp_equiv` (`Quantum/Code/Concatenation`)
  and `submatrix_comp_perm` (`Quantum/Code/Equivalence`) deleted in favour of one
  `ManyBody.IsSupportedOn.submatrix_equiv`; `IsSupportedOn.exists_eq_smul_one_of_empty` moved
  from `Distance.lean` into `Support.lean` and reused by `opSupport_eq_empty_iff`;
  `single_one_eq_piKronecker` (unused) deleted, `Bounds.lean`'s `single_eq_piKronecker` kept.
* Done, dead code: `Matrix.sumKron` and `Matrix.onBlocks` had no uses and were deleted rather
  than moved; `sumKron` is dropped from the upstream list.
* Kept as local copies (QICLean's are `private`): `ManyBody.isSupportedOn_one`; the
  closure lemmas `IsSupportedOn.zero`, `.add`, `.smul`, `.neg`, `.sub`, `.conjTranspose` (QICLean
  proves them only inside the `supportedOperators` structure, and with more instance
  arguments).
* Skipped: `Register.blocks` → `ManyBody.blockConfigEquiv`. QICLean's blocks are the fibres of a
  map `V → B` and `blockConfigEquiv` is not definitionally `Register.blocks` for `Prod.fst`;
  adapting the four uses in `Quantum/Code/Concatenation.lean` and `Stabilizer/Concatenation.lean`
  is a rewrite. Kept alone in `Quantum/Register/Blocks.lean`, marked for upstreaming.
* Skipped: `isSupportedOn_piKron` (`Quantum/Code/Concatenation.lean`) is not
  `piKronecker_mem_supportedOperators`: its factors off `T` are scalar multiples of `1`, not `1`.
* Not attempted (outside steps 2–6): the remaining items of section 3.3 (`sitePermEquiv`,
  `isometry_submatrix_equiv`, `piKronecker_prod`, `offEquiv`, the `star_dotProduct` pair).

### Step 6 — `statDist` → `totalVariationDistance`: done

* `statDist` deleted; QICLean's `totalVariationDistance` is `(∑ x, |p x - q x|) / 2`, not
  definitionally FTQCLean's `(1 / 2) * ∑ ...`; one bridging lemma
  `totalVariationDistance_eq_half_mul` carries the old proofs. `statDist_nonneg`,
  `statDist_comm` deleted (QICLean has them); `abs_sum_sub_le_statDist` deleted (unused, and
  QICLean's `abs_eventDifference_le_totalVariationDistance` is the same statement).
* `ForMathlib/Probability/StatDist.lean` renamed `TotalVariation.lean`; the FTQCLean theorems
  named `statDist_out_ideal_le_*` are now `totalVariationDistance_out_ideal_le_*`.
* Skipped: the binary-entropy and Möbius overlaps listed under step 6 in section 5 (partial
  overlaps, each a reproof rather than a rename).

## 1. Name clashes that block the first import

These fully qualified names exist in both libraries. Any FTQCLean file whose import closure
reaches both definitions fails to compile, so they are step 1 of the migration.

| FTQCLean | QICLean | Statements |
|---|---|---|
| `KrausFamily` and `.single`, `.single_op`, `.adjoint`, `.map`, `.map_apply`, `.effect`, `.map_single`, `.effect_single`, `.IsTP`, `.isTP_iff_effect_eq_one`, `.IsTraceNonincreasing`, `.IsTP.isTraceNonincreasing`, `.trace_map` (`Quantum/Channel/KrausFamily.lean`) | `QICLean/Channel/KrausMap/KrausFamily.lean` | Same structure, same fields (`Index`, `fintype`, `op : Index → Matrix β α ℂ`), same universe (`Type`). QICLean's `map` and `effect` are `noncomputable`. |
| `KrausFamily.trace_map_eq_trace_effect_mul` (`FT/Gadget/EffectiveChain.lean:56`) | same file, line 180 | Same statement. |
| `Matrix.star_dotProduct_mulVec` (`ForMathlib/Matrix/StarDotProduct.lean:75`) | `QICLean/Algebra/Matrix/MatrixAux.lean:86` | Identical: `star ψ ⬝ᵥ (A *ᵥ φ) = star (Aᴴ *ᵥ ψ) ⬝ᵥ φ`. |
| `Matrix.star_dotProduct_conjTranspose_mulVec` (`StarDotProduct.lean:70`) | `QICLean/Algebra/StarSubalgebra/Factor.lean:110` | **Different statements under one name.** FTQCLean: `star ψ ⬝ᵥ (Aᴴ *ᵥ φ) = star (A *ᵥ ψ) ⬝ᵥ φ` (two vectors, rectangular). QICLean: `star v ⬝ᵥ Aᴴ *ᵥ v = star (star v ⬝ᵥ A *ᵥ v)` (one vector, square). FTQCLean's must be renamed, for example `star_dotProduct_conjTranspose_mulVec_eq`, before both files can be imported together. |

## 2. Summary by directory

| Directory | Lines | A | B | C | Remarks |
|---|---:|---:|---:|---:|---|
| `Quantum/Channel/` | 1,318 | 180 | 630 | 510 | `KrausFamily.lean` is wholly A; `comp`, `mixture`, named channels, no-cloning are B; correction conditions are C |
| `Quantum/Register/` | 1,029 | 700 | 330 | 0 | The whole directory disappears: A into `ManyBody/Sites` and `Algebra/Kronecker`, B upstream |
| `Quantum/Code/` | 2,702 | 120 | 550 | 2,030 | Codes stay; generic matrix, product-basis and region lemmas inside them move |
| `ForMathlib/` | 4,403 | 60 | 1,900 | 2,440 | C here means "bound for Mathlib, stays in `ForMathlib`" |
| `Pauli/Matrix/` | 1,164 | 0 | 130 | 1,030 | `Weyl.lean` is the B part |
| `Clifford/Matrix/` | 2,202 | 120 | 80 | 2,000 | `onSite`, `hadamard`, `1/√2` and two-point sums are A |
| `FT/` | 10,150 | 150 | 350 | 9,650 | `tensorState`, `traceRight`, `prodVec`, `kcomp`, `idK` are A |
| `Machine/` | 1,431 | 15 | 0 | 1,415 | One private lemma is A |
| `Codes/`, `Stabilizer/`, `Classical/`, rest of `Pauli/`, `Clifford/` | 40,519 | 30 | 60 | rest | Scattered helpers only |
| **Total** | 62,345 | ≈1,375 | ≈4,030 | ≈56,940 | |

## 3. Itemized list

Notation: `QICLean/…` paths are relative to the QICLean repository root. "BR n/m" is the blast
radius: n files, m occurrences.

### 3.1 `Quantum/Channel/`

#### `KrausFamily.lean` (130 lines) — A, entire file

* FTQCLean: `KrausFamily` and the thirteen declarations listed in section 1.
* QICLean: `QICLean/Channel/KrausMap/KrausFamily.lean`, which also has `IsUnitary`, `prepare`,
  `discard`, `measure`, `reindex`, `trace_map_mul`, `trace_map_eq_trace_effect_mul`,
  `trace_map_le`, `map_matrixUnit_apply`.
* Recipe: delete the file; replace `import FTQCLean.Quantum.Channel.KrausFamily` by
  `import QICLean.Channel.KrausMap.KrausFamily`. Proofs that unfold `map` by `rfl` or `simp
  [KrausFamily.map]` may need `KrausFamily.map_apply` instead, since QICLean defines `map`
  through its Kraus-map layer.
* BR 8/121.

#### `Operations.lean` (220 lines)

| FTQCLean | Class | QICLean counterpart or target | Recipe | BR |
|---|---|---|---|---|
| `KrausFamily.pi`, `pi_op`, `isTP_pi`, `map_pi_piKron` | A | `ManyBody.prodFamily`, `prodFamily_op`, `KrausFamily.IsTP.prodFamily`, `map_prodFamily_piKronecker` (`ManyBody/Sites/Product/ProductFamily.lean`) | Replace; sites and bases are in `Type` on the QICLean side | 2/11 |
| `KrausFamily.sum_piKron` | A | `Matrix.sum_piKronecker` | Replace | 1 |
| private `ofReal_sqrt_mul_self` | A | `Complex.ofReal_sqrt_sq` (`Analysis/Real/ComplexSqrt.lean`) | Replace | 1 |
| `KrausFamily.comp`, `comp_op`, `map_comp`, `IsTP.comp`, `IsTraceNonincreasing.comp` | B | `Channel/KrausMap/KrausFamily.lean` (QICLean composes only through `Circuit.comp` and `Layer`) | Move verbatim | 2/8 |
| `KrausFamily.mixture`, `map_mixture`, `isTP_mixture` | B | `Channel/KrausMap/` (new `KrausFamilyMixture.lean`, or the same file) | Move | 6/36 (includes other uses of the word) |
| `KrausFamily.isTP_iff_forall_trace_map` | B | `Channel/KrausMap/KrausFamily.lean`, next to `trace_map` | Move | 1/2 |
| `KrausFamily.map_posSemidef` | B | same file; one line from `IsKrausCP.map_posSemidef` (`Channel/Basic.lean:220`) | Move, reprove from the existing lemma | 2/5 |

#### `Noise.lean` (347 lines)

| FTQCLean | Class | Counterpart or target | Recipe | BR |
|---|---|---|---|---|
| `Matrix.pauliX`, `pauliY`, `pauliZ : Matrix (ZMod 2) (ZMod 2) ℂ` and their unitarity lemmas (stand-in) | A, internal | FTQCLean's own `Pauli.toMatrix` and `Weyl.shift`, `Weyl.clock` (`Pauli/Matrix/`); also private `qubitX/Y/Z` in `Clifford/Matrix/Gates.lean` | Delete the stand-in; state through the Pauli layer. QICLean has five unrelated local Pauli definitions and no canonical one; see U1 below | 2/46 |
| `sum_zmod_two`, `zmod_two_cases` | A | `Fin.sum_univ_two` after `ZMod 2 = Fin 2`; `Fin.forall_fin_two` | Replace; the private `sum_F2` in at least four other files goes the same way | 3/17 |
| `pauliChannel`, `dephasingChannel`, `depolarizingChannel`, `amplitudeDampingChannel`, `erasureChannel`, with trace preservation and action lemmas | B | New `Channel/KrausMap/NamedChannels.lean`. Near neighbour: `amplitudeDampingKraus` (`Channel/Positive/AmplitudeDamping.lean`), a `Module.End` on `Fin 2` in another parametrization; give the new family an equality lemma to it | Move once the Pauli operator family is upstream (U1); `erasureChannel` and `amplitudeDampingChannel` do not need it | 1/38 |
| `piKron_eq_smul_piKron_ite` | B | `Algebra/Kronecker/PiKronecker.lean`, next to `piKronecker_smul_one` | Move | 1 |
| `KrausFamily.IsSiteErrors`, `IsErasures`, `IsSiteErrors.comp`, `isSiteErrors_pi`, `IsQECCWith.exists_map_map_eq_smul`, `QCode.DistGE.corrects_of_*` | C | — | Stay | — |

#### `Correction.lean`, `Recovery.lean`, `NoCloning.lean` (621 lines)

* C: `IsQECCWith`, `IsQECC`, the Knill–Laflamme equivalence, recovery construction. If QICLean
  ever wants Knill–Laflamme (candidate U6 of `docs/architecture.md`), it would be stated for a
  subspace and an operator space, with no code vocabulary; not proposed now.
* B, target `Algebra/Matrix/MatrixAux.lean` (rank-one and Gram lemmas):
  `star_dotProduct_eq_zero_of_sum_vecMulVec_eq`, `exists_smul_of_sum_vecMulVec_eq`,
  `vecMulVec_mulVec_star`, `vecMulVec_mulVec_mulVec_star`.
* B, target `Channel/KrausMap/KrausFamily.lean`:
  `KrausFamily.map_mul_mul_conjTranspose_eq_smul`, `KrausFamily.IsTP.conjTranspose_mul_mul_eq_sum`.
* B, target `Algebra/Matrix/` (span and polar-type lemmas of `Recovery.lean`):
  `sum_mul_conjTranspose_mul_eq_self_of_mem_span`,
  `exists_conjTranspose_mul_eq_smul_one_of_mem_span`,
  `exists_posSemidef_conjTranspose_mul_eq_smul_one`,
  `exists_conjTranspose_mul_eq_smul_one_span`. These were classified from their statements
  only; read the proofs before moving.
* B, target `Channel/` (new `NoCloning.lean`): `no_cloning_linear`, `no_cloning`. QICLean has no
  no-cloning statement.

### 3.2 `Quantum/Register/`

The module docstring of `Basic.lean` says the definitions were spelled to agree with QICLean by
`rfl`. That is what the source shows.

#### `Basic.lean` (414 lines)

| FTQCLean | Class | QICLean | Difference and recipe | BR |
|---|---|---|---|---|
| `Register.cut X S` | A | `ManyBody.cutEquiv X S` (`ManyBody/Sites/Config.lean:57`) | Both are `Equiv.piEquivPiSubtypeProd (· ∈ S) X`. Rename | 5/81 |
| `cut_symm_apply_of_mem`, `cut_symm_apply_of_notMem`, `cut_snd_eq_iff` | A | `cutEquiv_symm_apply_mem`, `cutEquiv_symm_apply_not_mem`, `cutEquiv_snd_eq_iff` | Rename | with `cut` |
| `Register.sum_cut` | A, unconfirmed | `ManyBody/Sites/Cut.lean`, `CutMatrix.lean`; otherwise `(cutEquiv X S).sum_comp` | Replace, or inline `Equiv.sum_comp` | 2/7 |
| `Matrix.placeOn S K` | A | `ManyBody.place S K` (`ManyBody/Sites/Placement/Basic.lean:80`) | Same `reindex (cut).symm (cut).symm (K ⊗ₖ 1)`; QICLean's is `noncomputable` | 8/113 |
| `placeOn_apply`, `_one`, `_mul`, `_conjTranspose`, `_add`, `_smul`, `_injective`, `placeOn_cut_apply` | A | `place_apply`, `place_one`, `place_mul`, `place_conjTranspose`, `place_add`, `place_smul`, `place_injective`, `place_apply_cutEquiv_symm` | Rename | with `placeOn` |
| `trace_placeOn_mul` (`Tr((K ⊗ 1) A) = Tr(K · Tr_{Sᶜ} A)`) | B | `ManyBody/Sites/RegionMatrix.lean`. QICLean has only `trace_place` (trace of a placed matrix) | Move as `trace_place_mul_eq_trace_mul_regionMatrix` | 2 |
| `Matrix.reducedOn S A` | A | `ManyBody.regionMatrix A S` (`ManyBody/Sites/RegionMatrix.lean:94`) | Same entries (`regionMatrix_apply` is `rfl`); argument order is reversed | 4/57 |
| `trace_reducedOn` | A | `trace_regionMatrix` | Rename | |
| `reducedOn_add`, `_smul`, `_conjTranspose`, `reducedOn_placeOn` | B, unconfirmed | `ManyBody/Sites/RegionMatrix.lean` | No counterpart found by name; QICLean may have them for the normalized `regionExpectation` only. Move | |
| `Matrix.piKron K` | A | `Matrix.piKronecker K` (`Algebra/Kronecker/PiKronecker.lean:56`) | Identical definition | 17/262 |
| `piKron_apply`, `_mul`, `_one`, `_update_smul`, `trace_piKron`, `piKron_conjTranspose`, `piKron_sum` | A | `piKronecker_apply`, `_mul`, `_one`, `_update_smul`, `trace_piKronecker`, `conjTranspose_piKronecker`, `sum_piKronecker` | Rename | with `piKron` |
| `piKron_update_apply`, `piKron_update_add`, `piKron_one_add` (`⨂ (1 + B i)` as a sum over subsets) | B | `Algebra/Kronecker/PiKronecker.lean` | Move | |
| `Matrix.sumKron` (`A ⊗ B` on sites `ι ⊕ κ`) and its lemmas | B | `ManyBody/Sites/SumSites.lean`, which has only the one-sided `inlOp`, `inrOp` | Move; state `sumKron A B = inlOp A * inrOp B` | 1/19 |
| `Register.blocks`, `Matrix.onBlocks` | A, near | `ManyBody.blockConfigEquiv`, `blockSystem`, `reindex_blockConfigEquiv_place` (`ManyBody/Sites/Block.lean`) | QICLean blocks are fibres of a map `V → B`; FTQCLean's are the product `κ × ι`. Instantiate with `Prod.fst`, or add the product case upstream as a corollary | 3/28 |

#### `Support.lean` (615 lines)

| FTQCLean | Class | QICLean | Recipe | BR |
|---|---|---|---|---|
| `Matrix.IsSupportedOn` | A | `ManyBody.IsSupportedOn` (`ManyBody/Sites/Support.lean:68`), the same two clauses | Rename. FTQCLean writes `A.IsSupportedOn S` by dot notation in the `Matrix` namespace; QICLean's lives in `ManyBody`, so call sites become `IsSupportedOn A S` or go through `supportedOperators` | 11/186 |
| `supportedOperators` (root) | A | `ManyBody.supportedOperators` | Same star subalgebra. Rename | 7/33 |
| `mem_supportedOperators_iff`, `supportedOperators_mono`, `supportedOperators_univ`, `IsSupportedOn.apply_eq`, `.mono`, `.mul`, `.mul_apply`, `isSupportedOn_one` | A | Same names in `ManyBody`; some are `private` there | Rename; ask QICLean to make the private ones public (a QICLean change, no statement change) | |
| `isSupportedOn_placeOn`, `isSupportedOn_iff_exists_placeOn` | A | `place_mem_supportedOperators`, `mem_supportedOperators_iff_exists_eq_place` | Rename | |
| `supportedOperators_eq_span_piKron` | A | `supportedOperators_toSubmodule_eq_span` (`Placement/Basic.lean:427`) | Rename | |
| `piKron_ite_eq_placeOn`, `isSupportedOn_piKron_ite`, `placeOn_piKron` | A | `piKronecker_eq_place`, `piKronecker_mem_supportedOperators`, `reindex_cutEquiv_piKronecker` | Rename | |
| `single_one_eq_piKron`; also `Matrix.single_eq_piKron` in `Quantum/Code/Bounds.lean:230` (internal duplicate) | A, near | `place_single` (`Placement/Basic.lean:398`) covers the placed form | Keep one, state it for `piKronecker`, move to `Algebra/Kronecker/PiKronecker.lean` if no exact match | 2 |
| `IsSupportedOn.submatrix_equiv`, `.submatrix_perm`, `isSupportedOn_submatrix_equiv_iff`; `submatrix_comp_perm`, `submatrix_comp_equiv` (`Quantum/Code/Equivalence.lean:169`, `Concatenation.lean:122`) | A | `ManyBody.submatrix_comp_perm_mem_supportedOperators`, `reindex_siteConfigurationEquiv_mem_supportedOperators` (`ManyBody/Sites/Relabel.lean`) | Rename | 3 |
| `IsSupportedOn.inter`, `supportedOperators_inter` | B | `ManyBody/Sites/Support.lean` | Move | |
| `Matrix.opSupport` (least support), `opSupport_subset_iff`, `opSupport_mul_subset`, `opSupport_conjTranspose`, `opSupport_eq_empty_iff` | B | New `ManyBody/Sites/LeastSupport.lean` | Move | 5/59 |
| `Matrix.opWeight`, `opWeight_le_iff`, `opWeight_mul_le`, `opWeight_one`; `IsSupportedOn.exists_eq_smul_one_of_empty` (`Quantum/Code/Distance.lean:100`) | B | same new file | Move | 5/66 |
| `siteErrors X t` (span of operators supported on at most `t` sites), `siteErrors_mono`, `mul_mem_siteErrors`, `siteErrors_add_le_span_mul`, `siteErrors_eq_top`; `siteErrors_eq_span_piKron_basisWithOne`, `finrank_siteErrors` (`Quantum/Code/Bounds.lean`) | B | same new file, under a neutral name such as `weightAtMostOperators`; "errors" is coding vocabulary and must not go upstream. FTQCLean keeps `siteErrors` as an `abbrev` if the name is wanted | Move and rename | 7/87 |

### 3.3 `Quantum/Code/`

Stays (C): `QCode`, `detectable`, `Detects`, `Corrects`, `DistGE`, `distance`, `HasParams`,
`Encoder`, `concat`, `IsEquivalent`, the quantum Hamming and Singleton bounds.

| FTQCLean | Class | QICLean counterpart or target | BR |
|---|---|---|---|
| `Matrix.piKron_smul` (`Bounds.lean:221`) | A | `Matrix.piKronecker_smul` | 1 |
| `QCode.piKron_eq_reindex_kronecker` (`Equivalence.lean:131`) | A | `Matrix.piKronecker_eq_reindex_kronecker` (`Analysis/Norm/PiKroneckerNorm.lean:30`), `ManyBody.reindex_cutEquiv_piKronecker` | 1 |
| `isSupportedOn_piKron` (`Concatenation.lean:95`) | A | `piKronecker_mem_supportedOperators` | 1 |
| `QCode.sitePermEquiv` | A | `ManyBody.siteConfigurationEquiv`, `sitePermOp` | 1/10 |
| `isometry_submatrix_equiv` | A | `Matrix.IsIsometry.reindex` | 1 |
| `Matrix.piKron_prod` (`Concatenation.lean:113`) | A, near | `reindex_blockConfigEquiv_symm_piKronecker` | 1 |
| `Singleton.lean`: `offEquiv`, `cut_symm_offEquiv_*`, `piecewise_cut_symm` | A, near | `ManyBody.regionUnionEquiv`, `complementUnionEquiv`, `partialTraceRight_regionMatrix_union` | 1 |
| `Singleton.lean`: `sum_piecewise_eq_trace`, `eq_zero_of_reducedOn_eq` | B | `ManyBody/Sites/RegionMatrix.lean` | 1 |
| `Matrix.withOneFamily`, `basisWithOne` (a basis of matrices containing `1`), `span_range_piKron`, `Matrix.piKron_eq_sum_basis`, `Matrix.linearIndependent_piKron_basis`, `placeOn_eq_sum_piKron` | B | `Algebra/Kronecker/PiKroneckerRange.lean`, next to `linearMap_ext_piKronecker` | 1/28 |
| `Matrix.blockPower`, `concatEncoder`, `concatPower` | split | The isometry tensor power is A, near `piKronecker_const_isometry`; the encoder wrappers are C | 2/84 |
| `piKron_mul_placeOn_mul_piKron`, `Matrix.IsSupportedOn.piKron_mul_mul_piKron` (conjugation by a product operator preserves support) | B | `ManyBody/Sites/Placement/` | 2 |
| `Matrix.erasureOp`, `erasureErrors` (`Erasure.lean`) | split | The operator `|x⟩⟨y|` on a region is B (`ManyBody/Sites/Placement/`); the span named "errors" is C | 3/34 |
| `star_dotProduct_mulVec_eq_trace` (`Erasure.lean:208`), `star_dotProduct_mulVec_eq_trace_vecMulVec` (`Singleton.lean:40`) — the same fact twice | A, near | `star_dotProduct_vecMulVec_mulVec`, `star_dotProduct_mulVec_eq_trace_traceAdjointMap`; keep one form, in `Algebra/Matrix/MatrixAux.lean` | 2 |
| `conjTranspose_submatrix_one_mul` family, `QCode.star_projMatrix_mulVec_dotProduct`, `conjTranspose_mul_eq_polarization`, `star_mulVec_dotProduct_sum_mulVec` | B | `Algebra/Matrix/MatrixAux.lean` | 2 |
| `Finset.card_eq_sum_card_slice`, `sum_range_choose_mul_ite`, `card_filter_card_ne_le` | C (Mathlib) | move to `ForMathlib/Combinatorics/` inside FTQCLean | 1 |
| `Register.snocSites` (`Concatenation.lean:316`) | B | `ManyBody/Sites/Config.lean` if a third use appears; otherwise leave | 1 |

### 3.4 `ForMathlib/`

Stays, bound for Mathlib (C): `Coding/Hamming.lean`, `Coding/RankCertificate.lean`,
`Combinatorics/Krawtchouk.lean`, `LeftRightCayley.lean`, `ExpanderMixing.lean`,
`BinomialTail.lean`, `FiniteField/GF4.lean`, `Symplectic/*`, `Probability/RateRecursion.lean`,
`UnionBound.lean`, `LinearAlgebra/ScalarOfForallSmul.lean`.

| FTQCLean file | Class | QICLean counterpart or target | BR |
|---|---|---|---|
| `Matrix/StarDotProduct.lean` (139): two clashes of section 1 | A | `Matrix.star_dotProduct_mulVec` is deleted; the other is renamed | 20/90 for the whole file |
| same file: `star_dotProduct_self_nonneg`, `star_dotProduct_self_eq_zero`, `eq_of_forall_star_dotProduct_eq`, `star_single_dotProduct_mulVec_single`, `ext_of_star_dotProduct_mulVec`, `star_dotProduct_mulVec_eq_of_diag`, `star_star_dotProduct_mulVec`, `star_dotProduct_conjTranspose_mul_mul_mulVec` | B | `Algebra/Matrix/MatrixAux.lean` | |
| same file: `star_mulVec_dotProduct_mulVec`, `star_mulVec_dotProduct_mulVec_of_isometry`, `mulVec_injective_of_isometry` | A, near | QICLean has these as `private` copies (`Spectral/Projection/TwoForms.lean:610`, `Channel/Distance/DiamondNorm.lean:115`) and as `Matrix.star_mulVec_dotProduct_mulVec_of_conjTranspose_mul_eq_one` (`Algebra/Unitary/MatrixIsometryEntries.lean:113`). Upstream the public form there and delete QICLean's private copies | |
| `Matrix/EuclideanBridge.lean` (209): `Submodule.toEuclidean`, `Submodule.projMatrix` (orthogonal projection onto a subspace of `n → ℂ`, as a matrix) and its lemmas, `Matrix.IsHermitian.exists_unitary_diagonal`, `finrank_range_mulVecLin_of_isometry` | B | `Algebra/Hermitian/OrthogonalProjection.lean`. QICLean has the predicate `Matrix.IsOrthogonalProjection`, `projectionMatrix_range_of_isStarProjection`, `hermitian_idempotent_eq_of_range_eq`, `IsIsometry.rank_eq_card`, but no projection-matrix-of-a-submodule definition | 8/136 (`projMatrix`) |
| `Matrix/FlatteningRank.lean` (177): `rank_add_le`, `rank_sum_le`, `rank_pos_of_ne_zero`, `rank_le_card_mul_rank_flatten`, the partial-trace rank bounds | B | `Algebra/Matrix/` rank file. QICLean has a `private rank_sum_le` in `Circuit/Compile/PortLightCone.lean:148`, to be deleted in favour of the public one | 3/29 |
| `Probability/StatDist.lean` (163): `statDist` | A | `totalVariationDistance` (`Channel/POVM/Helstrom.lean:65`), the same `(∑ x, |p x − q x|) / 2`; `_nonneg`, `_comm` exist there | 5/88 with the rest of the file |
| same file: `IsProbDist`, `statDist_self`, `_triangle`, `_le_one`, `abs_sum_sub_le_statDist`, `statDist_map_le`, `statDist_mixture_le` | B | `Channel/POVM/Helstrom.lean`, or a new `Probability/TotalVariation.lean` that `Helstrom.lean` imports (the cleaner cut: the definition has nothing to do with POVMs). `abs_sum_sub_le_statDist` is near `abs_eventDifference_le_totalVariationDistance` | |
| `Combinatorics/ConnectedSetCount.lean` (1,080): `SimpleGraph.IsConnectedFinset`, `IsClusterCover`, `card_connectedFinset_mem_le` | B | `Algebra/Combinatorics/ConnectedSetCount.lean`, which has `card_connected_induce_mem_le` with the weaker constant `Δ^(2(n−1))`. Upstream the sharper bound into that file, stated for `(G.induce S).Connected`, and derive the weaker one | 2/102 |
| `Combinatorics/BinomialEntropy.lean` (314) | A in part | `Analysis/Real/ExcitationSubsetCounts.lean`: `choose_le_exp_mul_binEntropy`, `log_choose_le_mul_binEntropy`, `sum_choose_le_mul_exp_binEntropy`. Use those for the binary case; the `q`-ary part stays | 2/51 |
| `Probability/BooleanMoebius.lean` (94) | A in part | `sum_superset_neg_one_pow` (`Representation/SchurWeyl/Commutant.lean:136`) covers the alternating-sum identity; the rest stays | 2/6 |

### 3.5 `Pauli/Matrix/`

| FTQCLean | Class | Counterpart or target | BR |
|---|---|---|---|
| `Weyl.shift`, `Weyl.clock (χ : AddChar G ℂ)` on any finite additive group (`Weyl.lean`, 127 lines) | B | New `QICLean/Algebra/Matrix/Weyl.lean`. QICLean's `weylShift`, `weylClock ζ`, `weyl` (`Channel/Twirl/WeylTwirl.lean:121`) are the `ZMod d` case, with the shift defined as a permutation matrix; restate them as instances, with one equality lemma (check the index convention `x ↦ x + 1` against `x ↦ x − 1`). This is candidate U1 | 2/29 |
| `addChar_ne_zero`, `star_addChar` | C (Mathlib) | `ForMathlib/` | |
| `GenPauli.toMatrix`, `dotChar`, trace orthogonality, `matrixBasis`, `Pauli.toMatrix`, `QuditPauli`, `FieldPauli`, `EvenFieldPauli`, `toMatrix_tensor`, `toMatrix_reindex` | C | The Pauli group is FTQCLean's subject | |

### 3.6 `Clifford/Matrix/`

| FTQCLean | Class | QICLean | Recipe | BR |
|---|---|---|---|---|
| `Qubit.hadamard : Matrix F2 F2 ℂ` | A, near | `QuantumCircuit.Qubit.hadamard : Matrix (Fin 2) (Fin 2) ℂ` (`Circuit/Core/Qudit.lean:136`) | The index types differ in name only: `ZMod 2` unfolds to `Fin 2`, and `Clifford/Universality/Test.lean` already uses `Equiv.refl` between them. Define FTQCLean's as the QICLean one, keep the name as an `abbrev` | 7/33 |
| `Qubit.rot θ` | C for now | `Qubit.phaseShift k` covers only dyadic angles | Stay; a general `diag(e^{−iθ}, e^{iθ})` could go to `Circuit/Gate/` later | 7/38 |
| `Qubit.onSite j K`, `onSite_one`, `_mul`, `_conjTranspose`, `onSite_mul_comm` | A | `ManyBody.placeAt v p` (`ManyBody/Sites/Placement/PlaceAlong.lean:509`) with `placeAt_apply`, or `piKronecker (Function.update 1 j K)` | Replace; needs the Sites layer in the import closure | 6/118 |
| `Clifford.cnot`, `cz`, `swap` on `ι → F2` | A, near | `Qubit.controlled U` on `Fin 2 × β`, `ctrlOp`, `sitePermOp`, `Matrix.swapMatrix` | Different bundling: QICLean gates act on a cell and are placed; FTQCLean's are written on the whole register. Prove `cnot a b = place {a, b} (controlled X)` after reindexing, then decide whether to keep the register-level definitions as abbreviations | 8/92, 8/80, 3/9 |
| private `inv_sqrt_two_mul_self` (also `FT/CatState.lean`, `FT/MagicM.lean`, `FT/GateTeleportation.lean`) | A | `Complex.invSqrtTwo`, `invSqrtTwo_mul_self` (`Analysis/Real/ComplexSqrt.lean`) | Replace all four | 4 |
| private `sum_F2` (four or more files) | A | `Fin.sum_univ_two` | Replace | 4+ |
| `Matrix.exists_smul_eq_of_forall_conj_eq` (`Group.lean:83`) | B | `Algebra/MatrixAlgebra/`, near the Skolem–Noether file | Move | 2/8 |
| `ancillaEmbed` (`Encoder.lean`) | A, near | `Matrix.basisInclusion`, `KrausFamily.prepare` | Restate through `prepare` | 1 |
| Clifford group, `conjAut`, quotient, generation, `measProj`, `StabCircuit.branchOp` | C | — | Stay | |

### 3.7 `FT/`

| FTQCLean | Class | QICLean | Recipe | BR |
|---|---|---|---|---|
| `FT.tensorState ψ φ` (`PauliMeasurement.lean`) | A | `Matrix.vecKronecker` (`Algebra/Kronecker/Vectors.lean:15`) | Replace | 3/62 |
| `vecMulVec_tensorState` (`Gadget/EffectiveChain.lean`) | A | `Matrix.vecMulVec_vecKronecker` | Replace | 1 |
| `kronecker_mulVec_tensorState`; `Matrix.kronecker_mulVec_prod` (`Threshold/StarCorrect.lean:211`) — the same fact twice | B | `Algebra/Kronecker/Vectors.lean` as `kronecker_mulVec_vecKronecker` | Move one, delete the other | 2/7 |
| `FT.traceRight` (`Gadget/UnitaryDecoder.lean`) | A | `Matrix.partialTraceRight` (`Algebra/PartialTrace.lean:113`); note that QICLean's `Matrix.traceRight` is the `Fin d × Fin d'` case | Replace | 1/23 |
| `traceRight_vecMulVec_tensorState` | A | `partialTraceRight_kronecker` with `vecMulVec_vecKronecker` | Replace | 1 |
| `eq_smul_of_star_dotProduct_eq`, `exists_mulVec_tensorState_eq_of_traceRight` (equal reduced states differ by an isometry on the environment) | B | `Channel/Schmidt/UhlmannIsometry.lean` | Move; check first whether the existing Uhlmann lemmas already give it | 1 |
| `FT.prodVec` (`Gadget/Conditions.lean`) | A | `ManyBody.productVector` (`ManyBody/Sites/Product/ProductVector.lean:59`) | Replace | 1/22 |
| `piKron_mulVec_prodVec`, `single_eq_prodVec` | A | `piKronecker_mulVec_productVector`, `productVector_single` (reversed) | Replace | 1 |
| `FT.kcomp W V` | A, internal | the operator family of `KrausFamily.comp` | Replace once `comp` is upstream; until then, restate through FTQCLean's own `KrausFamily.comp` | 2/9 |
| `FT.idK X` | A | `(KrausFamily.single 1).op` | Replace | 2/14 |
| `ancillaBranch`, `ancillaBranch_measure` | B | `Algebra/Matrix/KroneckerEmbed.lean`, with `kronecker_one_mulVec_apply` | Move the slice lemma; the measurement wrapper is C | 1/18 |
| `pauliProj_mul_self`, `mul_pauliProj` (`½(1 ± P)` for an involution `P`) | B | `Algebra/Hermitian/OrthogonalProjection.lean`, stated for any Hermitian involution | Move | 1 |
| `neg_one_pow_val_sum` | A, near | `ZMod.neg_one_pow_val_add` (`Algebra/Combinatorics/BinaryCharacterSum.lean`), by induction over the finite sum | Replace | 1 |
| `Matrix.reindex_prodProdProdComm_kronecker_kronecker`, `sum_normSq_mul` (`Threshold/StarCorrect.lean`) | B | `Algebra/Kronecker/` | Move | 1 |
| `FT.colOf`, `colOf_mul_one_mul_conjTranspose`, `kronecker_mul_vecMulVec_mul` (`Gadget/EffectiveChain.lean`) | A / B | `colOf` is Mathlib's `Matrix.replicateCol Unit`; the Kronecker lemma goes to `Algebra/Kronecker/Vectors.lean` | Replace / move | 1/7 |
| `tensorVec`, `tensorBlock`, `onData` (`GateTeleportation.lean`) | A, near | `ManyBody.productVector`; `ManyBody.inlOp` or `place` for `A ⊗ 1` on `Bool × ι` | Replace after the register migration | 2/23, 1/23 |
| `ketZero`, `ketOne`, `ketPlus`; private `star_single_one_dotProduct`; `Pauli.star_single_dotProduct_single` (`Codes/Quantum/Repetition.lean`) | A, internal | `Pi.single` and Mathlib's `single_dotProduct` | Remove the duplicates inside FTQCLean | 3/31 |
| `isSupportedOn_conj_transversal1`, `opWeight_conj_transversal1` (`Transversal.lean`) | B | With `IsSupportedOn.piKron_mul_mul_piKron` of section 3.3, in `ManyBody/Sites/Placement/` | Move the generic statement; `transversal1` stays | 1 |
| `MultilinearMap.mem_of_forall_mem_span`, `map_mixture_eq_sum_faultWeight` (`Location/FaultExpansion.lean`) | C (Mathlib) | `ForMathlib/` | | |
| `Gadget`, `IsFTGate/Prep/Meas/EC`, `decodeOut`, `starCorrect`, `starPasses`, `ExRec`, `LocCircuit`, `NoisyCircuit`, `AdvNoise`, level reduction, threshold, Peierls counting, cat states, magic states, gate teleportation, Shor and Steane error correction | C | — | Stay | |

### 3.8 `Machine/` and scattered helpers

| FTQCLean | Class | QICLean | BR |
|---|---|---|---|
| private `isSupportedOn_diagonal` (`Machine/AtomArray.lean`) | A | `ManyBody.diagonal_mem_supportedOperators` | 1 |
| Atom geometry, non-crossing moves, `RydbergConfig`, blockade graph | C | — | |
| `kronecker_one_mulVec_apply`, `one_kronecker_mulVec_apply` (`Classical/ProductCode`) | A, near | `Matrix.kronecker_one_mulVec_apply`, `Matrix.one_kronecker_mulVec_apply` (`Algebra/Matrix/KroneckerEmbed.lean:158`); check that QICLean's are stated over a semiring, since FTQCLean uses them over `F2` | 1 |
| `finrank_iSup_le_sum` (`Stabilizer/QuantumTanner`) | A | `Submodule.finrank_iSup_le_sum` | 1 |
| `Pauli.toMatrix_ofX_mulVec_single`, `toMatrix_ofZ_mulVec_*` (`Codes/Quantum/Repetition.lean`) | C, misplaced | move to `Pauli/Matrix/Qubit.lean` inside FTQCLean | 1 |

Not audited declaration by declaration: `Stabilizer/Hilbert/*` (about 2,000 lines of
stabilizer-space linear algebra over `ℂ`). A name match found nothing beyond the items above,
but generic projection and dimension lemmas may sit there.

## 4. The circuit core

Question: can `FT/Location`, `FT/Threshold/NoisyCircuit`, and `Machine/` be stated on QICLean's
`Circuit/Core` (`Geometry`, `Layer`, `inductive Circuit`, `KrausGate`, `depth`, `lightCone`)?

Answer: the abstract threshold layer should not be restated; its instances should be.

* `LocCircuit R Slot W` (good submodules and a multilinear `eval`), `NoisyCircuit Loc Out`,
  `AdvNoise`, level reduction, the threshold recursion, and the counting arguments contain no
  `ℂ` and no matrices. They are a combinatorial and probabilistic skeleton, class C, and
  gain nothing from a matrix-level carrier.
* The places where FTQCLean builds a concrete circuit are the ones that duplicate the circuit
  core by hand: `FT.Chain.effCircuit` and `EffReal` (`FT/Gadget/EffectiveChain.lean`),
  `Gadget.ofLocCircuit`, `StabCircuit.branchOp` and `CliffordCircuit.toMatrix`
  (`Clifford/Circuit.lean`, `Clifford/Matrix/Stabilizer.lean`), `catCircuit`
  (`FT/PauliMeasurement.lean`). Each is a sequence of Kraus families composed by hand. They
  should denote into `Circuit Γ KrausGate`, and inherit trace preservation, depth, gate count
  and the light cone.

What QICLean lacks for that, in order of need.

1. `KrausFamily.comp` and `KrausFamily.mixture` (section 3.1). Without them every FTQCLean
   composition must be wrapped in a `Circuit`.
2. Locations of a circuit. `Circuit` is adaptive: `step L next`, with `next` depending on the
   outcome, so the set of gate positions depends on the branch. The fault-tolerance layer needs
   a fixed type of locations. Needed: a location type for circuits with a static shape (built
   by `seq`, or satisfying a predicate weaker than `IsUnbranched` that fixes cells but not
   gates), and the map from a location to its cell and layer.
3. Replacement of the gates at a set of locations, with the Kraus family as a multilinear
   function of the gates. That is exactly the `eval` field of `LocCircuit`; with it,
   `LocCircuit` gets an instance from every static QICLean circuit. This is candidate U4
   (`Circuit.withNoise`).
4. An environment that persists across layers. `Layer.tensorRight` exists, but not the notion
   "ideal gate tensor an arbitrary operator on the environment" that the good subspaces of
   adversarial noise use.
5. The outcome law as a distribution: `Circuit.outcomeProb` packaged with
   `totalVariationDistance`, and the `IsProbDist` API of section 3.4. Candidate U3.
6. The light cone through classical feedback. `dual_mem_supportedOperators_lightCone` assumes
   `IsUnbranched`; a Pauli-frame correction conditioned on a syndrome is branched. Candidate U5.
7. The qubit basis. QICLean gates are on `Fin 2`, FTQCLean's on `ZMod 2`. These are the same
   type after unfolding, so an `abbrev` suffices, but the choice should be made once.
8. Universes. The circuit core fixes `S : Type` and `X : S → Type`. FTQCLean's register layer
   is universe polymorphic. Nothing in FTQCLean uses a higher universe for sites; specialize.

`Machine/AtomArray.lean` defines no `Geometry`. A `Geometry` whose cells are the pairs within
the blockade radius would let the Rydberg layers be `Layer`s; this is new work in FTQCLean,
not a migration.

## 5. Migration steps

Each step builds on its own. Steps 1–6 change FTQCLean only and need no QICLean release.
Steps 7–10 need a QICLean release and a bump of the pinned revision, and each can be split by
target file. Before step 1, build the QICLean modules that will be imported (`Channel/KrausMap`,
`Algebra/Kronecker`, `ManyBody/Sites`) so that agreement of definitions is checked by Lean and
not by reading.

1. **Clear the name clashes** (4 files). Delete `Quantum/Channel/KrausFamily.lean` and import
   `QICLean.Channel.KrausMap.KrausFamily`; delete `KrausFamily.trace_map_eq_trace_effect_mul`
   from `FT/Gadget/EffectiveChain.lean`; delete `Matrix.star_dotProduct_mulVec` from
   `ForMathlib/Matrix/StarDotProduct.lean` and rename
   `Matrix.star_dotProduct_conjTranspose_mulVec`. Risk: proofs that unfold `KrausFamily.map`.
2. *(Done, see section 0.)* **Scalar and two-point helpers** (about 8 files, all private lemmas). `inv_sqrt_two_mul_self`
   and `ofReal_sqrt_mul_self` to `Complex.invSqrtTwo` and `Complex.ofReal_sqrt_sq`; `sum_F2`,
   `sum_zmod_two` to `Fin.sum_univ_two`; `neg_one_pow_val_sum`; `finrank_iSup_le_sum`.
3. *(Done.)* **`piKron` → `Matrix.piKronecker`** (17 files, 262 occurrences). Mechanical rename with the
   lemma table of section 3.2; the three lemmas without a counterpart stay in FTQCLean,
   restated for `piKronecker`, until step 7.
4. *(Done except `kcomp`, `idK`.)* **Vectors and partial traces in `FT/`** (4 files). `tensorState` → `vecKronecker`,
   `traceRight` → `partialTraceRight`, `prodVec` → `productVector`, `colOf` → `replicateCol`,
   `idK` and `kcomp` through `KrausFamily`.
5. *(Done except `blocks`.)* **Registers → `ManyBody`** (about 14 files; the largest step). In order: `Register.cut` →
   `cutEquiv`; `placeOn` → `place`; `reducedOn` → `regionMatrix` (argument order changes);
   `IsSupportedOn` and `supportedOperators`; `KrausFamily.pi` → `prodFamily`; `onSite` →
   `placeAt`; `blocks` → `blockConfigEquiv`; `isSupportedOn_diagonal`. Do it first with
   `abbrev`s in `Quantum/Register/Basic.lean` pointing at QICLean, build, then rename call
   sites and delete the abbreviations. Afterwards `Quantum/Register/` holds only class B
   material. Requires QICLean to expose the `private` support lemmas, or a local copy until it
   does.
6. *(Done except the entropy and Möbius overlaps.)* **`statDist` → `totalVariationDistance`** (5 files), and the binary-entropy and Möbius
   overlaps of section 3.4. The lemmas without a counterpart stay until step 8.
7. **Upstream, algebra layer** (QICLean release 1): the `piKronecker` extras and the product
   basis (`withOneFamily`, `basisWithOne`, independence and span); `kronecker_mulVec_vecKronecker`
   and the other Kronecker lemmas; the `star_dotProduct` family (deleting QICLean's private
   copies); the rank lemmas (deleting the private `rank_sum_le`); `Submodule.projMatrix`;
   `exists_smul_eq_of_forall_conj_eq`; the sharper connected-set count.
8. **Upstream, channel layer** (release 1 or 2): `KrausFamily.comp`, `mixture`,
   `isTP_iff_forall_trace_map`, `map_posSemidef`; the total-variation API; the Uhlmann-step
   lemmas; no-cloning; the Kraus lemmas of `Correction.lean`.
9. **Upstream, sites layer** (release 2): `IsSupportedOn.inter`, least support and weight,
   the weight-at-most-`t` subspace, `sumKron`, `trace_place_mul`, the `regionMatrix` linearity
   lemmas, conjugation by product operators. After this `Quantum/Register/` is deleted.
10. **Weyl operators and named channels** (release 3; U1 and U2). `Weyl.shift` and `Weyl.clock`
    upstream with QICLean's `weylShift`, `weylClock` restated as instances — this touches
    QICLean's twirl files and so TNLean's pin. Then the named channels of `Noise.lean`, and the
    deletion of the `pauliX/Y/Z` stand-in.
11. **Gates** (FTQCLean only): `Qubit.hadamard` as the QICLean gate; `cnot`, `cz`, `swap`
    proved equal to placed QICLean gates.
12. **Circuit denotation** (QICLean feature work, then FTQCLean): items 2–6 of section 4, then
    `effCircuit`, `StabCircuit` and `catCircuit` restated as `Circuit Γ KrausGate`.

Constraints on the upstream steps. QICLean must receive no coding vocabulary (rename
`siteErrors`, `erasureErrors`). Every change to an existing QICLean declaration (step 10; making
private lemmas public is safe) falls under QICLean's downstream-compatibility rule and needs a
check of TNLean's uses.

## 6. What QICLean should receive next (class B, checked list after steps 2–6)

Each item is a declaration that FTQCLean now keeps only because QICLean lacks it; the FTQCLean
file names the target in its module docstring. Once QICLean has an item, the FTQCLean copy is
deleted. "Errors" vocabulary must be renamed on the way up.

`QICLean/Algebra/Kronecker/PiKronecker.lean` (from `FTQCLean/Quantum/Register/PiKronecker.lean`
and `Quantum/Channel/Noise.lean`):

* `Matrix.piKronecker_update_apply`, `piKronecker_update_add`, `piKronecker_update_smul_eq_smul`,
  `piKronecker_pi_smul`, `piKronecker_one_add`;
* `piKronecker_eq_smul_piKronecker_ite` (`Noise.lean`);
* `Matrix.single_eq_piKronecker` (`Quantum/Code/Bounds.lean`).

`QICLean/Algebra/Kronecker/Vectors.lean` (from `FT/Threshold/StarCorrect.lean`,
`FT/Gadget/EffectiveChain.lean`, `FT/Gadget/UnitaryDecoder.lean`):

* `Matrix.kronecker_mulVec_vecKronecker` (rectangular);
* `replicateCol_mul_one_mul_conjTranspose`, `kronecker_mul_vecMulVec_mul`;
* `partialTraceRight_vecMulVec_vecKronecker`.

`QICLean/Channel/Schmidt/UhlmannIsometry.lean` (from `FT/Gadget/UnitaryDecoder.lean`), after
checking the existing Uhlmann lemmas: `eq_smul_of_star_dotProduct_eq`,
`exists_mulVec_vecKronecker_eq_of_partialTraceRight`.

`QICLean/ManyBody/Sites/Placement/PlaceAlong.lean` (from `Clifford/Matrix/Gates.lean`):
`placeAt_mul_comm` (operators placed at distinct sites commute; FTQCLean's `onSite_mul_comm`).

`QICLean/ManyBody/Sites/RegionMatrix.lean` (from `FTQCLean/Quantum/Register/RegionMatrix.lean`
and `Quantum/Code/Singleton.lean`):

* `ManyBody.sum_cutEquiv`, `trace_place_mul`, `regionMatrix_add`, `regionMatrix_smul`,
  `regionMatrix_conjTranspose`, `regionMatrix_place`;
* `sum_piecewise_eq_trace`, `eq_zero_of_regionMatrix_eq` (`Singleton.lean`).

`QICLean/ManyBody/Sites/Support.lean` (from `FTQCLean/Quantum/Register/Support.lean`):

* make `isSupportedOn_one`, `IsSupportedOn.mul_apply` public; add `IsSupportedOn.apply_eq_zero`,
  `.zero`, `.add`, `.smul`, `.neg`, `.sub`, `.conjTranspose` with the weaker instance arguments
  FTQCLean uses, `isSupportedOn_univ`, `IsSupportedOn.exists_eq_smul_one_of_empty`;
* `IsSupportedOn.inter`, `supportedOperators_inter`;
* `IsSupportedOn.submatrix_equiv` (the `submatrix (· ∘ e)` form, no instance arguments; a
  corollary of `reindex_siteConfigurationEquiv_mem_supportedOperators`);
* `place_piKronecker` (`place S (⨂ L) = ⨂ (L on S, 1 off S)`).

`QICLean/ManyBody/Sites/Placement/` (from `Quantum/Code/Equivalence.lean`, `FT/Transversal.lean`):
`piKronecker_mul_place_mul_piKronecker`, `IsSupportedOn.piKronecker_mul_mul_piKronecker`, and
the generic part of `isSupportedOn_conj_transversal1` (conjugation by a product of unitaries
preserves support).

New `QICLean/ManyBody/Sites/LeastSupport.lean` (from `Support.lean`, `Quantum/Code/Bounds.lean`):

* `Matrix.opSupport`, `isSupportedOn_opSupport`, `opSupport_subset_iff`,
  `opSupport_conjTranspose`, `opSupport_mul_subset`, `opSupport_eq_empty_iff`;
* `Matrix.opWeight`, `opWeight_le_iff`, `IsSupportedOn.opWeight_le`, `opWeight_le_card`,
  `opWeight_conjTranspose`, `opWeight_mul_le`, `opWeight_one`;
* `siteErrors` and its lemmas (`IsSupportedOn.mem_siteErrors`, `siteErrors_eq_span`,
  `siteErrors_mono`, `one_mem_siteErrors`, `conjTranspose_mem_siteErrors`, `siteErrors_eq_top`,
  `mul_mem_siteErrors`, `siteErrors_add_le_span_mul`, and from `Bounds.lean`
  `siteErrors_eq_span_piKronecker_basisWithOne`, `finrank_siteErrors`) under a neutral name such
  as `weightAtMostOperators`; FTQCLean then keeps `siteErrors` as an `abbrev`.

`QICLean/ManyBody/Sites/Block.lean` (from `FTQCLean/Quantum/Register/Blocks.lean`):
`Register.blocks` as the product case `V = κ × ι`, `f = Prod.fst` of `blockConfigEquiv`, with a
definitional form `(∀ p, X p) ≃ ∀ k i, X (k, i)`; then step 5's last item can be done.

`QICLean/Channel/POVM/Helstrom.lean`, or a new `QICLean/Probability/TotalVariation.lean` that
`Helstrom.lean` imports (from `FTQCLean/ForMathlib/Probability/TotalVariation.lean`):
`IsProbDist`, `totalVariationDistance_eq_half_mul`, `totalVariationDistance_self`,
`totalVariationDistance_triangle`, `sum_abs_sub_le_two`, `totalVariationDistance_le_one`,
`totalVariationDistance_map_le`, `totalVariationDistance_mixture_le`.

Unchanged from section 5, steps 7–10 (not touched by steps 2–6): the product basis
(`withOneFamily`, `basisWithOne`), the `star_dotProduct` family, the rank lemmas,
`Submodule.projMatrix`, `exists_smul_eq_of_forall_conj_eq`, the sharper connected-set count,
the Kraus lemmas of `Correction.lean`, no-cloning, the Weyl operators, and the named channels.
(`KrausFamily.comp`, `mixture`, `isTP_iff_forall_trace_map` and `map_posSemidef` of step 8 are
already in QICLean's `Channel/KrausMap/KrausFamilyComp.lean` and `KrausFamilyMixture.lean`.)
