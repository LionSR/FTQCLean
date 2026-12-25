# Counts of malignant pairs for the AGP gadgets

These scripts count malignant pairs of locations in extended rectangles of
P. Aliferis, D. Gottesman, J. Preskill, arXiv:quant-ph/0504218v3, Section 8. The gadgets of
`FTQCLean/FT/Tower/AGP` supply the error correction.

## What is proved and what is computed

| count | status |
|---|---|
| `CNOT` rectangle, 37689 | **proved**: `AGP.cnt_listUL` (`decide +kernel`) and `AGP.card_malPairs_le`, with soundness `AGP.support_mem_malPairs` |
| `CNOT` rectangle of the paper's Figure 13, 35235 | **proved**: `AGP.cnt_listFig` |
| idle 11219, `H` 11597, `S` 16030 | computed by `#eval` in `OneBlockCounts.lean`; no theorem, no soundness proof |
| `|A_{π/4}⟩` preparation, 2403 and 2330 | computed by `tcount.py` from words exported by `Export.lean`; no theorem. The circuit is read off the figures of the paper, and the pessimistic rule for `T` is the paper's |

The `#eval` and the Python scripts are not checked by the kernel. A count becomes a theorem once
it is restated in Lean and proved by `decide +kernel`, as `AGP.cnt_listUL` is for the `CNOT`,
together with a proof that the test is sound (`AGP.support_mem_malPairs`).

## One-block rectangles

`OneBlockCounts.lean` builds four rectangles from the signatures `AGP.valE` of the 142
locations of an error correction, with the error correction in the same order as in the
`CNOT` count:

- the `CNOT` rectangle again, written independently of `AGP.tabE` and `AGP.regV`, as a check;
- the one-block rectangles of the idle step, of `H` and of `S`. Each has a leading error
  correction, 7 transversal gates and a trailing error correction, so 291 locations.

```
tools/lake.sh env lean tools/agp_counts/OneBlockCounts.lean
```

| rectangle | locations | malignant pairs |
|---|---|---|
| `CNOT` (check of `AGP.cnt_listUL`) | 575 | 37689 |
| idle | 291 | 11219 |
| `H` | 291 | 11597 |
| `S` | 291 | 16030 |

In none of them is a single fault bad.

- For `H`, the output picture `p` takes the leading error correction in the picture `!p`.
- For `S`, `z_out = z_in + x_in`. The leading error correction therefore enters the `Z` test
  with its `X` and `Z` parts together, and every pair of parts is enumerated.

## The preparation of `|A_{π/4}⟩`

`Export.lean` prints the following, with `IO.println`, so that the lists are not truncated:

- the class and the decoded value of every word;
- the words `einn`, `eres` and `ev` of every location of the error correction;
- the output words of the `|0̄⟩` encoder.

`tcount.py` builds the circuit of Fig. t_ancilla and Fig. cat of the paper from these words:

- a `|0̄⟩` encoder;
- then, twice: a cat state with its verification, `T`, the `CNOT`s from the cat state,
  `T†`, the `X` measurements of the cat state, and an error correction (the dual of the
  library's, since the figure measures the `X` syndrome first);
- a rest of 7 locations at the end.

The ancilla is accepted if the following all hold:

- the two cat verifications give `0`;
- the verifications of the error corrections pass;
- both syndromes are trivial;
- the two measured eigenvalues agree.

It fails if its output has a logical error relative to the eigenstate that was found.

A `T` or `T†` gate is the identity or `S`, chosen by an adversary: the paper's pessimistic rule,
under which an `X` error leaves `T` with a `Z` that may be on or off. Before a `T` layer, an
`X` error is reduced modulo the stabilizers of the ideal state, which is a code state there.
An `X` error of the cat state is reduced modulo `X^{⊗7}`.

```
tools/lake.sh env lean tools/agp_counts/Export.lean > /tmp/agp/export.txt
python3 -I tools/agp_counts/tcount.py /tmp/agp A
python3 -I tools/agp_counts/betacnt.py /tmp/agp A
```

The enumeration finds no bad single fault and 2403 malignant pairs; a `T` gate counts as 7
locations. The paper then treats three kinds of pair as benign, by arguments in the Hilbert
space rather than by enumeration:

- pairs with both locations in the first half;
- pairs with exactly one location in the second error correction and the other before it;
- pairs that contain a `T` or `T†` gate.

`betacnt.py` prints how many pairs each kind removes:

- the first kind removes 73;
- the third removes 12, all with both locations in the first half, so among the 73;
- the second removes none.

With those pairs removed, 2330 remain, and the matrix by types of location agrees in every
entry with the paper's `β`:

```
144
168 133
  0   0 2
 24  14 0  1
168  98 0 14  49
  0   0 1  0   0 0
360 462 8 30 210 2 442
```

The 73 pairs that the enumeration alone does not remove all have both locations in the first
half. What a theorem would need is in `docs/paper-gaps/agp_aprep_count.tex`.
