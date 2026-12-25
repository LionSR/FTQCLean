# Lake's Conjecture 2 is likely false: numerical evidence

**Status: numerical evidence and a heuristic argument. Nothing here is proved in Lean.**

## The conjecture

E. Lake, *Fast offline decoding with local message-passing automata*, arXiv:2506.03266v4,
Conjecture 2 (section "Threshold theorems and decoding times"): "If `E` is a `p`-bounded error
model with local correlations, then for `p < p_c`, `t_dec = O(log L)`." Here `t_dec` is the expected
number of steps until no anyon is left, and "local correlations" means exponentially decaying
connected correlations (section 2.2). Lake proves `t_dec = O((log L)^η)` with `η < log_2 13`, and
in the proposition "Gerrymandering" constructs noise with correlations on blocks of size
`(log L)^b`, `b > log_5 6`, for which `t_dec = Ω((log L)^{log_5 6})`. The conjecture says that local
correlations rule this out.

## The observation

Lake's Gerrymandered operator `S^l(X)`, with `S(O) = O^{⊗5} ⊗ 1^{⊗|O|}` (`n = 6`), has extent
`r = 6^l` and only `w = 5^l = r^{log_6 5} ≈ r^{0.898}` errors. Lake forces every other site of its
block to be error-free, which costs `(1-p)^r`, exponentially small in `r`; this is why his noise
model needs long-range correlations. But the decoder does not need those sites to be empty:
**with only the `w` error sites fixed and i.i.d. background noise everywhere else, the pattern still
takes time about `0.4 r`.**

## The experiment

Decoder: Definition 3.1 of the paper (1D message passing, repetition code on a ring of `L`
sites), speed `v = 3`, `m_max = L`, synchronous, trivial initial messages; an anyon moves towards
the side whose message is smaller (the closer anyon) and does not move on a tie. Script
`lake_conjecture2/sim1d.py`; the pattern and the background in `lake_conjecture2/gerrymander.py`
(ring of `L = 3r + 50` sites, pattern on `[r, 2r)`, every other site an error with probability
`q`, independently). The quantity is `t_dec / r`.

| `l` | `r` | `w` | `q` | trials | min `t_dec/r` | median | fraction `≥ 0.4` |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 2 | 36 | 25 | 0, 0.02, 0.05, 0.1 | 1, 6, 6, 6 | 0.53 | | 1 |
| 3 | 216 | 125 | 0 | 1 | 0.444 | | 1 |
| 3 | 216 | 125 | 0.1 | 500 | 0.472 | 0.514 | 1 |
| 3 | 216 | 125 | 0.2 | 30 | 0.537 | 0.593 | 1 |
| 3 | 216 | 125 | 0.3 | 20 | 0.653 | 0.752 | 1 |
| 4 | 1296 | 625 | 0 | 1 | 0.407 | | 1 |
| 4 | 1296 | 625 | 0.1 | 150 | 0.427 | 0.442 | 1 |
| 4 | 1296 | 625 | 0.15 | 8 | 0.442 | 0.453 | 1 |
| 5 | 7776 | 3125 | 0, 0.1, 0.1, 0.2 | 1 each | 0.401 | | 1 |
| 6 | 46656 | 15625 | 0.1 | 1 | 0.401 | | 1 |

(The rows with `q ≤ 0.3` at `l = 2, 3` and `l = 4, q = 0.15` were run with the background removed
from the neighbours of the pattern's error sites; the rows with 500 and 150 trials, and `l = 5, 6`,
were not.) Under the same decoder, i.i.d. noise of rate `0.1` alone gives mean `t_dec` 1.4, 1.9,
2.8, 3.8, 4.8 for `L = 64, 256, 1024, 4096, 16384` (maximum 9), so the slow decoding is caused by
the pattern.

For `n = 3, 4` the same construction is decoded fast (`t_dec/r → 0`), in line with Lake's remark
that `n ≥ 6` is needed at `v = 3`.

## Heuristic consequence

Suppose that, for some `ρ > 0` and all `l`, the pattern is slow (`t_dec ≥ 0.4 r`) with conditional
probability at least `ρ` given that its `w` error sites are errors and the rest is i.i.d. Under
i.i.d. noise of rate `p`, a fixed block of `r` sites contains the pattern with probability `p^w`,
and the `L/(3r)` disjoint blocks are independent. Taking `5^l ≈ log L / (2 log(1/p))`,
some block is slow with probability bounded below, so

`E t_dec ≥ c ρ (log L / log(1/p))^{log_5 6}`, with `log_5 6 ≈ 1.113`,

which contradicts `t_dec = O(log L)` already for i.i.d. noise. At simulable sizes this is invisible:
`r = 216` needs probability `p^{125}`.

## A route to a proof

The missing step is the robustness assumption. Lake gives the argument himself, for a different
quantity: in arXiv:2510.08056, proof of the theorem "message passing decoders are Gerrymandered on
average" (appendix), the Cantor string is coarsened at scale `(log L)^λ` and the background is
conditioned to have no cluster of size `(log L)^δ`, `δ < λ`. Linear erosion then removes the
background while the string's defects move by `o((log L)^λ)`, after which the string fuses as in
isolation. There the scale is `L` and the conclusion is about the logical failure rate and the memory
time. Localized to a window of size `C r` (the light cone of `r` steps), the same argument gives
the robustness assumption with `ρ → 1`, and the lower bound above with exponent
`1/(log_6 5 + ε)` for every `ε > 0`. Neither 2510.08056 nor Selub–Bhardwaj–Lake, arXiv:2609.11457 (who
write that Lake's decoding time "appears to grow as log L") draw this consequence for the decoding
time.
