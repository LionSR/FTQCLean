# Referee report: a weight-2 failure of the `d = 3` double-cat check with real `T` gates

**Note (added later).** The result is already published: Chan–Strikis–Sun–Cai, arXiv:2609.17706, report fault distance 2 at `d = 3` (and 3 at `d = 5`) with real `T` gates, by the same mechanism. This report is an independent confirmation of the `d = 3` case only.

Date: 2026-12-25.

**Claim under review.** `docs/research/postselection/cultivation_coherent_circuit.md` §5, on
`claude/eager-pasteur-1slsni`, claims the following about the `d = 3` double-cat check of
Gidney–Shutty–Jones (arXiv:2409.17595), with `T† … T` in place of the repository's
`S† … S` proxy:
- a mid-check `X` fault on data 3 becomes X₀X₃ on the data, invisible to the check and to
  the flags;
- a later `X` on data 7 then gives an accepted state with conditional infidelity `1/2`;
- with `S`, the same pair gives no logical error.

So the `T` circuit has fault distance 2, and the proxy 3.

**Method, independent of the author's scripts.** I fetched `make_chunk_d3_double_cat_check()` from
github.com/Strilanc/magic-state-cultivation, `src/cultiv/_construction/_cultivation_stage.py`,
branch `main`, with curl from raw.githubusercontent.com, and transcribed it:
- data qubits `0,3,5,7,8,10,11`;
- partners `12,9,4,2,6,1` in `|+⟩`;
- `S_DAG` on the data;
- the layers `CX 1 0 9 8 6 7 4 5 2 3 12 11`, `CX 3 1 5 6 9 12`, `CX 5 3 9 10`, `CX 5 9`;
- `MX 5`, `RX 5`;
- the mirrored layers;
- `S` on the data;
- `MX` on the partners.

I wrote my own 13-qubit state-vector simulation; the scripts are in
`docs/research/postselection/postselection-scripts/referee_gsj/`.
- **Input:** the `+1` eigenvector of `M = (G X G†)^{⊗7}` restricted to the `[[7,1,3]]` color
  code, for `G = T` or `S`, built from `|0̄⟩` and `X^{⊗7}|0̄⟩`.
- **Acceptance:** all detectors of the chunk.
  - `MX 5` equals the check value `+1`.
  - Partner 4 equals `MX 5`.
  - The other partners give `+1`.
  - The six plaquette stabilizers at the end are `+1`. This models the ideal stabilizer
    measurements that the chunk's final detectors refer to, which in the protocol are done by
    the next stage.
- **Faults:** single-qubit Paulis `X, Y, Z` on any qubit after any layer, and on the data after
  the chunk. Two-qubit correlated gate faults are *not* included.
- **Sanity:** the noiseless circuit accepts with probability 1 and returns the input exactly,
  for both `G = S` and `G = T`.

## Verdict: the claim is correct

**(a) Propagation.**
- An `X` on data 3 after the first `CX 3→1` layer and before the second one is copied by the
  second `CX 3 1` onto partner 1.
- The final `CX 1 0` copies it onto data 0, where it is the target.
- The `X` on partner 1 is invisible to `MX 1`.
- The check and flag detectors accept with probability 1.
- On the output, the fault acts exactly as `(G X G†)₀ (G X G†)₃` on the ideal output; I checked
  this as an exact identity of state vectors for `G = T`. That is X₀X₃ in the rotated frame.

If the `X` on data 3 occurs before the first `CX 3 1` layer, it is copied to partner 1 twice and
cancels there.

**(b) The two-fault example.** `X₃` in that window, then `X₇` (or `Y₇`) on data 7 after the final
`T` layer.

| Circuit | Accepted with probability | Conditional fidelity |
|---|---|---|
| `T` | `1/4` | `1/2` |
| `S` proxy | `0` (rejected) | — |

The mechanism:
- `T X T† = (X+Y)/√2`, so the hook becomes `½(XX + XY + YX + YY)` on qubits `0, 3`.
- Together with `X₇`, only the X₀X₃X₇ component passes all stabilizers. Its amplitude is
  `1/2`, hence probability `1/4`.
- `{0,3,7}` is a weight-3 logical `X̄` of this color code: it commutes with all three
  `Z`-plaquettes, and it is not a stabilizer.
- `|⟨T̄|X̄|T̄⟩|² = 1/2`.
- In the proxy the hook becomes Y₀Y₃, which together with `X₇` anticommutes with the plaquette
  X₃X₅X₁₀X₇, so the pair is rejected.

The author's "code-space component `0.354|m̄⟩ + 0.354|wrong⟩`" is exactly this: `0.354² · 2 = 1/4`.

**Exhaustive check over all pairs of single-qubit Pauli faults** (489 locations, about 1.2·10⁵
pairs each), counting the pairs that are accepted with a wrong logical state:

| Circuit | Pairs |
|---|---|
| `S` proxy | **0** |
| `T` | **50** |

In the `T` circuit, every such pair is an `X` mid-check on **data 3, data 5 or partner 9**,
followed by a Pauli on **data 7, 8 or 0** respectively.
- With the second fault after the final `T` layer: acceptance `1/4`, fidelity `1/2` (40 pairs).
- With a `Y` just before the final `T` layer: acceptance `1/4`, fidelity `0` (10 pairs).

This matches the author's list (data 3, data 5, partner 9).

**No single fault** gives an accepted wrong logical state in either circuit. So, within this fault
model:
- **the fault distance is 2 with `T` and at least 3 with `S`**, for a protocol that ends with this
  check followed by ideal stabilizer rounds;
- the effect comes from the real `T` layer acting on a stochastic `X` fault, so it is present
  under ordinary depolarizing noise, not only under coherent noise. I agree with the author's
  remark on this.

**(c) Later steps of the protocol in the repository.**
* **`d = 3` cultivation** (`make_inject_and_cultivate_chunks_d3()`): this check is the last
  cultivation chunk. Afterwards come stabilizer measurements, in the escape stage or in a
  hardware readout. They do **not** detect the pair: the surviving component `X̄` is an
  undetectable logical. This is case (b).
* **`d = 5` cultivation** (`make_inject_and_cultivate_chunks_d5()`): it continues with the growth
  to `d = 5`, three superdense cycles and `make_chunk_d5_double_cat_check()`. I modelled the
  later check as an ideal projection onto `M = +1`. It passes with probability `1/2`, and the
  passing state has fidelity **1**. So in the `d = 5` pipeline this pair is erased by the later
  check.

Whether the `d = 5` check has an analogous defect of its own is not checked; it needs more than
30 qubits. The author says the same.

## Remarks

1. **Fault model.** Mine has single-qubit Paulis only. The author's adds two-qubit gate faults
   and finds 32 harmful *single* faults in their syndrome-sector sense. My count of 50 harmful
   *pairs* uses a different criterion (exact acceptance plus a wrong logical state), so the two
   numbers are not comparable. They agree on the mechanism and on the qubits involved.
2. **Scope of "fault distance 2".** The claim is for the `T` version of this circuit when it is
   the **last** check before stabilizer rounds or escape. It is not a claim about GSJ's
   simulated numbers. Their Clifford proxy cannot see this term, and at `p = 10⁻³` a `p²` term
   with coefficient about `(3 positions) × (1/4) × (1/2)` per pair class could coexist with
   their reported `d = 3` rates. I did not estimate the size of this term.
3. **Not checked:** whether published hardware experiments ran this exact circuit with `T`
   gates.

**Reproduce.** `python3 sim.py` (sanity), `pair.py`, `later.py` and `pairs_all.py T|S`, about
8 minutes each, in `docs/research/postselection/postselection-scripts/referee_gsj/`.
