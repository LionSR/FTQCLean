# Worst-case noise that makes a one-qubit gate a mixture of Clifford gates

Source: Buhrman, Cleve, Laurent, Linden, Schrijver, Unger, "New limits on fault-tolerant quantum
computation", arXiv:quant-ph/0604141v2, Section 5, paragraph "Worst case noise". They define
`θ̃ = sup_{U∈SU(2)} p_U`, where `p_U` is the least noise `p` for which some CPTP `E_U` makes
`ρ ↦ (1 − p)UρU* + pE_U(ρ)` a probabilistic mixture of Clifford operations. They prove
`21% ≈ (1 − 1/√3)/2 ≤ θ̃ ≤ (3/4)θ̂ ≈ 34%` and leave the precise value open (see
`docs/paper-gaps/bcllsu06_theta_tilde.tex` for the θ̂/θ̃ typo).

## Proved in Lean

`FTQCLean/Clifford/NoisyGates/WorstCaseNoise.lean`:

- `Clifford.WorstCaseNoise.le_thetaTilde`: `θ̃ ≥ (5 − 2√2)/8 ≈ 0.2714466`.
- `Clifford.WorstCaseNoise.le_pU_U₀`: `p_{U₀} ≥ (5 − 2√2)/8` for
  `U₀ = 1/2 − (i/√2) X + (i/2) Z`. This is the Bloch rotation by `2π/3` about `(√2, 0, −1)/√3`,
  with Bloch matrix `R = [[1/2, 1/2, −1/√2], [−1/2, −1/2, −1/√2], [−1/√2, 1/√2, 0]]`.
- `Clifford.WorstCaseNoise.le_of_isCliffordMixture`: the inequality for every completely
  positive `E`; trace preservation is not used.

The proof uses the Choi functional `L(Φ) = Σ_{s,t} (U₀† Φ(|s⟩⟨t|) U₀)_{st}`:

- `L ≥ 0` on completely positive maps.
- `L(U₀ · U₀†) = 4`.
- `L(V · V†) = |tr U₀†V|² = 1 + Σ_a ±R_{π(a),a} ≤ 3/2 + √2` for every Clifford unitary `V`. Here
  `π` is the permutation by which `V` permutes `X`, `Y`, `Z`, and the maximum of
  `Σ_a |R_{π(a),a}|` over the six permutations is `1/2 + √2`.

Hence `4(1 − p) ≤ 3/2 + √2`. In Bloch form this is the separating functional `F = R` against the
Clifford polytope, with `min_{S∈SO(3)} ⟨R, S⟩ = −1`.

The scope is that of the source: mixtures of Clifford unitaries, not of non-unitary or adaptive
stabilizer operations.

## Numerical evidence (not proved)

The script is `docs/research/noisy-gates/bcllsu06-scripts/worst_case_noise.py` (numpy, scipy).

**Reduction.** A mixture of Clifford unitaries is unital, so `E` must be unital. Its Bloch
matrix `T` then lies in `conv SO(3)`, and `p_U` is the least `p` with
`(1 − p)R + pT ∈ conv{24 Clifford rotations}`.

**Inner approximation.** `conv SO(3)` is approximated from inside by sampled rotations, plus
cutting planes at the maximizers of the LP dual functional. Each feasible LP point is a genuine
decomposition, so the LP value is an upper estimate of `p_U`.

**Results.**

| Quantity | Value |
|---|---|
| `U₀`: LP upper estimate (3000 samples, 40 cutting-plane rounds) | `0.2714466094067262` |
| `U₀`: certified lower bound `(3 − m)/4`, `m = max_C ⟨R, C⟩ = 1/2 + √2` | `0.27144660940672627` |
| `(5 − 2√2)/8` | `0.2714466094067262` |
| Global search maximum of the LP estimate | `0.2714466605` |

So `p_{U₀} = (5 − 2√2)/8` to machine precision.

**Global search.** 300 random rotations, then Nelder–Mead on the rotation vector, with 800
samples and 2 cutting-plane rounds. The maximum it finds is `0.2714466605`, at a rotation of angle
2.419. That point is not `U₀` itself; `p_U` is invariant under multiplying `U` by Clifford gates
on either side. The maximum exceeds `(5 − 2√2)/8` by `6·10⁻⁸`, within the error of the inner
approximation. An earlier run with 3000 samples and Nelder–Mead found `0.2714466`.

**Conclusion.** The numerics suggest `θ̃ = (5 − 2√2)/8`. The upper bound `θ̃ ≤ (5 − 2√2)/8`
needs a decomposition for every `U ∈ SU(2)`. It is not proved, and its tightness is numerical
evidence only.

## Literature

A search found no later value or bound for `θ̃`, which is an unverified absence.
Related results that do not give `θ̃`:

- van Dam–Howard, arXiv:0907.3189: tight depolarizing thresholds with perfect stabilizer
  operations.
- Virmani–Huelga–Plenio, arXiv:quant-ph/0408076.
- Reichardt, arXiv:quant-ph/0608085: worst-case noise 14.6% for the π/8 gate, which BCLLSU also
  note.

## Entry proposed for docs/strengthenings.md (not edited here)

| BCLLSU, arXiv:quant-ph/0604141v2, Sec. 5 "Worst case noise" | `21% ≈ (1 − 1/√3)/2 ≤ θ̃ ≤ (3/4)θ̂ ≈ 34%`; the precise value is left open. | `Clifford.WorstCaseNoise.le_thetaTilde`: `θ̃ ≥ (5 − 2√2)/8 ≈ 27.1%`, attained at an explicit `U₀` (`le_pU_U₀`), for every completely positive noise operation. | The matching upper bound (numerically tight, `docs/research/noisy-gates/bcllsu06-worst-case-noise.md`). Mixtures of non-unitary stabilizer operations. |
