# The qutrit π/8 gate under depolarizing noise: the Howard–Vala interval

## Source

Howard and Vala, "Qudit versions of the qubit π/8 gate", arXiv:1206.1598 (Phys. Rev. A 86,
022316 (2012)), Summary (verbatim from the arXiv PDF):

> It is an interesting open question for qutrit systems whether the operation E(|ψUυ⟩, ε) with
> noise rates in the range 58.15% < ε < 78.6% can enable universal quantum computation.

Here `Uυ = diag(1, ξ, ξ⁸)` with `ξ = e^{2πi/9}`, and `E` is `Uυ` followed by depolarizing noise
`ρ ↦ (1 − ε)ρ + ε I/3`. The value 78.63% is where `E` enters the Clifford polytope (their Table II).
The value 58.15% comes from Reed–Muller distillation of `|ψUυ⟩ = Uυ|+⟩`, threshold `δ* = 0.3165`,
through their postselected preparation (their Fig. 2(b) and eqs. (75)–(76)), which turns `E` into
the state `(1 − δ)|ψUυ⟩⟨ψUυ| + δ I/3` with

`δ = ε/(3 − 2ε)`, equivalently `ε = 3δ/(1 + 2δ)`.

## The gate threshold, exactly

Use Gross's phase-point operators `A_u` for `d = 3`. The discrete-Wigner transition matrix of `E`
is `W(u|v) = tr(A_u E(A_v))/3 = (1 − ε) tr(A_u Uυ A_v Uυ†)/3 + ε/9`.

The numbers `tr(A_u Uυ A_v Uυ†)` take exactly four values:

`1 − 2cos(π/9) ≈ −0.8794`, `0`, `1 + 2cos(4π/9) ≈ 1.3473` and `1 + 2cos(2π/9) ≈ 2.5321`.

So `W(u|v) ≥ 0` for all `u, v` if and only if

`ε ≥ ε* = (6cos(π/9) − 3)/(6cos(π/9) − 2) ≈ 0.725135`.

Wang–Wilde–Su's qutrit `T = diag(ξ, 1, ξ⁻¹)` has the same four values. For `ε ≥ ε*` the operation is
Wigner-positive. By Mari–Eisert (arXiv:1208.3660) and Veitch et al. (arXiv:1201.1256,
arXiv:1307.7171), circuits of stabilizer operations and Wigner-positive operations can be
simulated efficiently, so `E` cannot enable universal quantum computation there. This step is on
paper only; it is not formalized.

## Coincidence with the state bound

The depolarized state `(1 − δ)|ψUυ⟩⟨ψUυ| + δ I/3` has minimal Wigner value
`(1 − δ)(1 − 2cos(π/9))/9 + δ/9`. It is Wigner-positive if and only if

`δ ≥ δ_max = 1 − 1/(2cos(π/9)) ≈ 0.467911`.

Prakash–Saha quote `δ*max = 0.467`. Under the preparation map,

`3δ_max/(1 + 2δ_max) = (6cos(π/9) − 3)/(6cos(π/9) − 2) = ε*`

exactly. So the gate becomes Wigner-positive at exactly the noise level where the state it
prepares does.

## The interval today

- **Upper end.** Wang–Wilde–Su, arXiv:1903.04483, §VII.A, state that the depolarized qutrit
  `T` gate becomes completely positive Wigner preserving (CPWP) "if the depolarizing noise
  parameter p is higher than or equal to 0.62". In their convention `ε = 9p/8`. The exact cutoff
  is `p* = 8ε*/9 ≈ 0.64456`, not `0.62` (see `docs/paper-gaps/wws19_cpwp_cutoff.tex`). So the
  qualitative narrowing below 78.6% has been in print since 2019. The exact value `ε*` and the
  coincidence above are not in print, as far as I found.
- **Lower end.** Prakash–Saha, arXiv:2403.06228 (Quantum, 2025), distill `|M0⟩` (Howard–Vala's
  `|ψUυ⟩` up to Clifford equivalence) with the `[[17, 1, 2]]₃` code at threshold `δ* = 0.353`. Their
  depolarizing convention `ε₁ = ε₂ = δ/3` is the same as the one above. The punctured Reed–Muller
  code gives `δ* = 0.317`. Through the preparation map, `E` enables universal quantum computation
  for `ε < 3(0.353)/(1 + 2(0.353)) ≈ 0.621`.

Open interval today: `0.621 ≲ ε < ε* ≈ 0.7251`.

## Can the lower end reach ε*?

By the coincidence above, closing the interval with this preparation needs a distillation
routine for depolarized `|M0⟩` whose threshold reaches the Wigner bound `δ_max`. That is the open
converse to Veitch et al. for this state: is every Wigner-negative depolarized `|M0⟩` distillable?
Dawkins–Howard (arXiv:1504.05965) reach the bound only in other directions. Mana and thauma
(arXiv:1812.10145, arXiv:1903.04483) bound distillation rates and overheads, not thresholds inside
the Wigner-negative region. So they cannot show undistillability there, and I see no paper proof.

## Reproduction

`docs/research/scripts/howard_vala/wigner_threshold.py` prints the four values, `ε*`, `δ_max`, the
Prakash–Saha conversion and Wang–Wilde–Su's mana near `p*`.

## Status

Not in Lean. The coordinating session chose a note over Lean because the qualitative result is in
print.

Links: [Howard–Vala](https://arxiv.org/abs/1206.1598), [Wang–Wilde–Su 2019](https://arxiv.org/abs/1903.04483),
[Wang–Wilde–Su 2018](https://arxiv.org/abs/1812.10145), [Prakash–Saha](https://arxiv.org/abs/2403.06228),
[Mari–Eisert](https://arxiv.org/abs/1208.3660), [Veitch et al. 2012](https://arxiv.org/abs/1201.1256),
[Veitch et al. 2014](https://arxiv.org/abs/1307.7171), [Dawkins–Howard](https://arxiv.org/abs/1504.05965).
