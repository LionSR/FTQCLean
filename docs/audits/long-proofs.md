# Long proofs that were read and left as they are

Proofs of 55 lines or more outside `FTQCLean/FT/` and `FTQCLean/Classical/Cyclic/` were read to look for a shorter
argument. This list has the ones for which none was found, so that they are not read again for this purpose. Splitting a
proof into private lemmas does not count as a shorter argument.

| Theorem | File | Why it is long |
|---|---|---|
| `exists_conjTranspose_mul_eq_smul_one_span` | `Quantum/Channel/Recovery/CodeRecovery.lean` | Diagonalizes the matrix of the scalars and normalizes. Each of the three claimed properties needs the zero eigenvalues separately. |
| `Bose.isDesign` | `Classical/Designs/SteinerTriple.lean` | The cover of the pairs has four cases with different blocks; the rest is the count of the blocks. |
| `Viterbi.Trellis.isOpt_step` | `Classical/Shannon/Viterbi.lean` | Four invariants for the extended path, and the bound over all paths, are used together in the induction. |
| `ReedMuller.two_pow_dvd_hammingNorm` | `Classical/ReedMuller/McEliece.lean` | The published proof, inclusion–exclusion and a term-by-term divisibility. |
| `GreyRankin.card_mul_le` | `Classical/Bounds/GreyRankin.lean` | The published proof. The two special terms `x` and `x + 1` of each row are removed before the bound. |
| `ClusterSearch.grow_sound` | `Stabilizer/Decoding/ClusterSearch.lean` | One case per branch of the search. |
| `ShiftResistant.not_exists_clifford_fourier` | `Codes/Bosonic/ShiftResistant.lean` | Evaluates the operator identity at the four needed entries. |
| `Peeling.exists_isLeaf` | `Binary/UnionFind/Peeling.lean` | The counting argument in the docstring has no unused step. |
| `BB84.bb84_sifted_keyRate_security` | `Crypto/BB84Sifting.lean` | Averages the theorem for a fixed kept set over the sifting data. |
