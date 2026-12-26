# Comparator challenges

Each main new result of [docs/new-results](../docs/new-results/) has a challenge here.

- A file `FTQCComparator/<Name>/Challenge.lean` states the theorems with `sorry` proofs. It
  imports only modules that hold definitions, never the module with the proof.
- A file `FTQCComparator/<Name>/Solution.lean` states the same theorems and proves them by the
  theorems of the library.
- A configuration `<Name>.json` names the theorems and the permitted axioms.

`lake comparator` checks three things:
- every listed theorem of the solution has exactly the statement of the challenge;
- it uses no axiom beyond `propext`, `Quot.sound` and `Classical.choice`;
- it is accepted by Lean's kernel.

A reader who wants to know what is proved therefore needs to read only the challenge and the
definitions it imports, not the proofs.

```bash
lake comparator --config comparator/DephasingStorage.json
```

The command builds the challenge and the solution in a bubblewrap sandbox, so the program bwrap
must be installed. Add `--paranoid` to replay the solution through the other kernels shipped with Lean as
well.

The guarantees hold only under the assumptions printed by `lake comparator --help`:
- the challenge's imports, the lakefile and the manifest are trusted;
- the build starts from a clean `.lake`;
- the kernel is sound.

A check run in a working copy that already holds build outputs does not meet the clean-build
assumption. For an independent check, clone the repository, run `lake exe cache get`, and then
run the command.

In December 2026 all six challenges below were accepted with `--paranoid` by the six kernels
shipped with Lean 4.37 (Lean's default and paranoid kernels, lean4lean, nanoda, con-leche and
con-ron), in a working copy that already held build outputs.

Challenge files are the only place outside `skeleton/` where `sorry` appears. The library
`FTQCComparator` is not built by `lake build`.

| Challenge | Result | Source question |
| --- | --- | --- |
| [DephasingStorage](FTQCComparator/DephasingStorage/Challenge.lean) | Storage time `O(n / p)` under dephasing without fresh qubits | Ben-Or, Gottesman, Hassidim, arXiv:1301.1995, after Theorem 5.2 |
| [Postselection](FTQCComparator/Postselection/Challenge.lean) | Global postselection fails under local stochastic noise; local retry and complementary-gap postselection are safe | Aliferis, Gottesman, Preskill, quant-ph/0703264, abstract and Section 4.2 |
| [KnillCountedThreshold](FTQCComparator/KnillCountedThreshold/Challenge.lean) | A counted threshold for Knill's C4/C6 scheme | Knill, quant-ph/0410199, Discussion |
| [TwirledHamiltonian](FTQCComparator/TwirledHamiltonian/Challenge.lean) | Pauli twirling turns local Hamiltonian noise into local stochastic noise of rate `ε²`, assuming `IsLocalExpansion` | Aliferis, Gottesman, Preskill, quant-ph/0504218, Section 11; Ng, Preskill, arXiv:0810.4953 |
| [LeakageThreshold](FTQCComparator/LeakageThreshold/Challenge.lean) | A threshold for the toric code with leakage of Pauli-mixture type | Aliferis, Terhal, quant-ph/0511065, Section 4; Fowler, arXiv:1308.6642 |
| [PercolationUpperBound](FTQCComparator/PercolationUpperBound/Challenge.lean) | Percolation upper bounds on the noise rate, with the coupling as a hypothesis | Aharonov, quant-ph/9910081 |
