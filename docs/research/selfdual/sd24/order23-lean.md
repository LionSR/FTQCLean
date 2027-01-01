# Order 23: scripts behind the Lean certificate

The Lean modules are `FTQCLean/Stabilizer/CodeFamilies/SelfDual24Order23{,Check,Data}.lean`. The scripts
below produce the witness table and use the same bit-mask conventions as `SelfDual24Order23Check`.

## Scripts

- `lean_tab.py` (run first): builds, for each of the 2048 elements λ of the field
  `e₁R ≅ GF(2^11)`, the 11 generators of the graph part `{(a | aλ)}` and the 11 generators of
  its annihilator in the image of `e₂`. It writes rows.pkl.
- `dump.py`: writes those generators to in.txt.
- `wit.c`: Gray-code search of the 2^22 words of each `E(λ) = graph ⊕ annihilator` for a word of
  weight ≤ 8. It writes wit.txt with `c p wx wz minweight`.
- `mkdata.py`: adds the inverse column `q` and writes
  `FTQCLean/Stabilizer/CodeFamilies/SelfDual24Order23Data.lean`.
- `chk.py`: an independent Python check of every row.

## Weights

The minimum weight of `E(λ)` over the 2048 values of λ is distributed as follows (the search
stops at the first word of weight ≤ 6):

| minimum weight | values of λ |
|---|---|
| 4 | 70 |
| 6 | 1186 |
| 8 | 792 |

## Kernel cost

The 16 chunk checks (`decide +kernel`) take about 5 minutes and less than 2 GB of memory. A single
check over all 2048 rows ran out of memory.
