# Rigorous threshold values: the literature, the library, and what certificates could add

**Status: survey and numerics only; no Lean.** Sources were checked on the arXiv abstract and HTML
pages. Library values are quoted from the theorem docstrings.

## 1. The best rigorous lower bounds

| noise model | scheme / decoder | value | source | method |
|---|---|---|---|---|
| adversarial independent stochastic, circuit | concatenated Steane `[[7,1,3]]` | `2.73·10⁻⁵` | AGP quant-ph/0504218 | level-1 malignant-pair counting, computer-assisted |
| independent stochastic (a specific model), circuit | concatenated Steane | `6.75·10⁻⁶` | Reichardt quant-ph/0509203 | "1-wellness" induction |
| adversarial stochastic, circuit | concatenated Bacon–Shor | `1.94·10⁻⁴` | Aliferis–Cross quant-ph/0610063 | malignant-pair counting (body not read) |
| depolarizing, circuit | concatenated Golay `[[23,1,7]]` | `1.32·10⁻³` | Paetznick–Reichardt 1106.2190 | malignant-set counting adapted to depolarizing noise |
| independent stochastic, **postselected** | concatenated `C4/C6`-type, error detection | `1.04·10⁻³` | AGP quant-ph/0703264 | malignant-set counting with postselection |
| uniform-rate gate noise, circuit, memory | surface code, MWPM (unit weights) | `7.4·10⁻⁴` printed; `4.3·10⁻⁴` with the correct line rates | Fowler 1206.0800 | union bound over paths, `11` choices per step, every line `≤ 14p/5` |
| phenomenological (`p = q`) | toric code, MWPM | `1.14·10⁻²` | DKLP quant-ph/0110143 | SAW counting with a numerical connective constant `μ₃ ≈ 4.684`, so not fully rigorous |
| code capacity | toric code, MWPM | `.0373` (DKLP); `.0361` with a rigorous `μ₂` bound | DKLP; `docs/paper-gaps/dklp02_connective_constants.tex` | SAW counting |
| LDPC, code capacity | any LDPC family with `d ∝ n^α` | existence; `p < [e(z-1)]⁻²` | Kovalev–Pryadko 1208.2317 | cluster counting |

**Notes.**
- Gottesman's review (0904.2557) cites `2.73·10⁻⁵` and says "the current best rigorous lower bound
  … gives a threshold of `10⁻³`". It has no table.
- The Golay value is a threshold for depolarizing noise, the AGP values for adversarial noise. They
  are not comparable directly.
- **Fowler's line rate.** The library's `docs/paper-gaps/fowler_line_rates.tex` shows that the
  printed circuit has lines of rate `72p/15 = 4.8p`, above Fowler's `14p/5`. His argument with the
  correct maximum gives `1/(484 · 4.8) = 4.3·10⁻⁴`.

## 2. The library

| scheme | value | theorem |
|---|---|---|
| surface code, printed 8-step circuit, weighted MWPM, memory | `1/980 ≈ 1.02·10⁻³` | `FowlerCircuit.eightStep_logicalFail_le` |
| surface code, 6-step circuit (X-ancillas in the X basis) | `1/760 ≈ 1.32·10⁻³` | `FowlerCircuit.sixStep_logicalFail_le` |
| planar code, union-find | `1/430000` | `FowlerCircuit.depolarizing_unionFind_sharp_le` |
| phenomenological toric, MWPM | `0.0105` (certified `λ₃`) | `Spacetime.prob_logicalFailure_le_dklp_of_le` |
| code capacity toric, MWPM | `0.0335` | `Toric.prob_fail_le_dklp_odds_of_le` |
| concatenated Steane (CSS tower) | `1/206985 ≈ 4.8·10⁻⁶` | `CSSTower.SemMal.towerQ_born_toleratesRate_sem` |
| concatenated Bacon–Shor (CSS tower) | `1/C(399,2) = 1/79401 ≈ 1.26·10⁻⁵` | `BaconShorThreshold` |
| distance-5 Bacon–Shor tower | `1/179584` | `BS5Tower.tower_toleratesRate'` |

**Where the library already leads.** For circuit-level noise on the surface code (memory), `1/980`
and `1/760` are above Fowler's printed `7.4·10⁻⁴`, by `1.38×` and `1.78×`. They are above his
corrected value by `2.4×` and `3.1×`. They come from:
- exact per-line rates from the circuit;
- weighted matching with the Bhattacharyya factor `2√(ε(1-ε))` per line;
- a non-backtracking count instead of `11` per step for the largest rate.

**Where the library is behind.**
- The concatenated towers count almost all pairs of locations, not the malignant ones:
  `206985` for Steane against AGP's `~3.6·10⁴` malignant pairs, and `C(399,2)` for Bacon–Shor.

## 3. Where the bounds lose

1. **Path counting (topological codes).**
   - The union bound over failing paths, with an entropy factor per step and an energy factor
     `2√ε` per line, is a Peierls bound. Its loss against the true threshold is intrinsic:
     circuit-level MWPM is simulated near `0.5–1 %`, against the rigorous `0.1 %`.
   - Better self-avoiding-walk constants help little here. In `threshold_values/fowler_weighted.py`,
     windows forbidding loops up to length `k = 1, 2, 3, 4` give `1.03, 1.08, 1.12, 1.14·10⁻³` in the
     basis `Z`. In the basis `X`, with the worst side rate `22p/15` of one diagonal, they give
     `0.98, –, 1.07, 1.09·10⁻³`.
   - So a SAW certificate takes `1/980` to about `1/918` (`+7 %`), consistent with the earlier
     estimate of `5–9 %`.
2. **Concatenated codes.**
   - Losses come from level-1 counting, a bound `ε⁽¹⁾ ≤ A ε² + O(ε³)` with crude higher-order
     terms.
   - In the adversarial model every fault counts at full rate whatever its Pauli.
   - Ancilla verification enlarges the exRecs.
   - Paetznick–Reichardt gain by using depolarizing noise (Pauli-dependent malignancy) and a larger
     code.
3. **Postselection** trades the threshold for overhead. AGP's `1.04·10⁻³` is not comparable to the
   unconditional values.

## 4. Could certificates checked in Lean beat the best rigorous value by `≥ 2×`?

| candidate | expected value | against the best literature value for the same scheme | cost |
|---|---|---|---|
| SAW/transfer certificate on Fowler's matching graph | `≈ 1.09·10⁻³` (8-step) | `1.47×` Fowler printed; but the library's `1/980` already holds `1.38×` | about 500 lines; gain `+7 %` over the library |
| exact malignant-pair enumeration, library Steane CNOT exRec, kernel-checked | `≈ 1/A`, with `A` the true malignant count | reaches AGP's `2.73·10⁻⁵` only if `A ≲ 36 000` for this exRec; `≥ 2×` over AGP needs `A ≲ 18 000`, unknown | large: `≈ 6·10⁷` Pauli-pair simulations do not fit kernel `decide`; needs a structural certificate (classes of benign pairs); several thousand lines |
| exact malignant-pair enumeration, library Bacon–Shor exRec | up to `~2·10⁻⁴` | at best matches Aliferis–Cross `1.94·10⁻⁴`; `15×` over the library's own `1/79401` | medium-large: `79401` location pairs × Pauli choices; feasible with a Python-generated certificate if the malignancy test is cheap in Lean |
| cluster expansion / renormalization beyond Peierls for the surface code | could reach `≥ 2×` | `≥ 2×` | research; no bounded plan |

**Conclusion.**
- For no standard scheme do I see a bounded certificate that beats the best rigorous literature
  value by `≥ 2×`.
- For the surface code at circuit level the library already holds the best rigorous value found
  (`1/760` for the six-step circuit, `1/980` printed). The remaining certificate gain is `≈ 7 %`.
- For concatenated codes, an exact malignant-pair count would mainly bring the library up to the
  literature, not beyond it:
  - Steane: from `4.8·10⁻⁶` to AGP-like `~2.7·10⁻⁵`;
  - Bacon–Shor: from `1.26·10⁻⁵` to `~2·10⁻⁴`.
- Unknown in advance: whether the library's Steane exRec has fewer malignant pairs than AGP's. A
  Python count would settle it in minutes to hours and decide whether the Lean effort could beat
  AGP.
