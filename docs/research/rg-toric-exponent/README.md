# The exponent of the renormalization group decoder on the toric code: numerical notes

Status: open. The library proves that every error on at most `((Lt - 2) / 6) ^ log_6 3` sites is
corrected (`RGDecoder.RGCode.rpow_lt_card_of_fail`, exponent `log_6 3 ≈ 0.613`), and that errors on
`Lt ^ (2/3)` sites can defeat every run on the toric code (`RGDecoder.Toric.toric_exists_error_forall_fail`,
the Cantor pattern of Hutter, Loss and Wootton, arXiv:1410.4478). These notes record a numerical
search for the exact exponent. Nothing here is a theorem.

## The exact 1D process

For `Z` errors on one row of the toric code the decoder is a process on a line. The defects are the
ends of the covered stretches. At the scale `ρ = 2^p` the defects split into runs of consecutive
defects with gaps at most `ρ`. An even run of diameter at most `Lt` is resolved: if it starts at a
right end it is filled (all its gaps become covered), if it starts at a left end it is cleared. Odd
runs wait. Within one row the annihilating operator is unique up to stabilizers, so this is exactly
the decoder of `RGDecoder.Decoder` (the scales `2^p < Lt`). An error fails when defects survive,
i.e. two charges end up farther apart than the last scale `2^(clog₂ Lt - 1) ≥ Lt / 2`.

## Minimal failing errors on one row (cycle of length `L`, `Lt = L / 3`)

| `Lt` | method | failing error size |
|---|---|---|
| 8 | exhaustive (`docs/research/rg-toric-exponent/d1.c`) | 4 (minimal) |
| 16 | exhaustive (`docs/research/rg-toric-exponent/d1.c`) | 6 (minimal), e.g. edges 0 1 3 5 7 8 |
| 32 | simulated annealing (`sa.c`) | ≤ 10 |
| 64 | simulated annealing | ≤ 15 (the Cantor pattern has 16) |
| 128 | simulated annealing | ≤ 24 |

## Families searched

* Pairwise merges of solid blocks (`dp.py`): two blocks longer than `ρ` merge across a gap at most
  `ρ` at the scale `ρ`. The dyadic scales force the lengths to grow by `×8` per `×4` errors over two
  levels: the exponent `2/3`, the Cantor pattern. Minimal costs for the length `≥ 2^s + 1`:
  33:16, 65:25, 129:40, 257:64, 513:100, 1025:160, 2049:256, 4097:400.
* Three-block chains with a short middle block (`docs/research/rg-toric-exponent/beam.c`): an odd run `{r_A, l_B, r_B}` lets a block
  `B` shorter than the scale wait and attach; beam search over compositions, simulated exactly.
  Costs 65:24, 129:39, 257:61, 513:96, 1025:152, 2049:243: a gain of about 5% only; local exponents
  0.654, 0.663, 0.677, consistent with `2/3`.

No construction below `2/3` was found.

## What a proof of `2/3` needs

The lower bound comes from the cluster inequality: a group of `u` errors has diameter at most
`2 u ^ (log_3 6)`, i.e. `×6` diameter per `×3` errors (`RGDecoder.ClusterInequality`). The exponent
`2/3` needs `×8` diameter per `×4` errors, an inequality that uses the dyadic scales: a block must be
longer than the scale at which it merges. No such argument is known to us, even in 1D.
