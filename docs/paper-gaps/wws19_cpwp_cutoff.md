# Wang–Wilde–Su, arXiv:1903.04483, §VII.A: the CPWP cutoff of the noisy qutrit T gate

The paper defines (eq. (249), verbatim up to typesetting)

> Dp(ρ) = (1 − p)ρ + p/(d² − 1) Σ_{0≤i,j≤d−1, (i,j)≠(0,0)} X^i Z^j ρ (X^i Z^j)†

with the qutrit `T = diag(ξ, 1, ξ⁻¹)`, `ξ = e^{2πi/9}` (eq. (173)), and states:

> From Figure 6, we find that if the depolarizing noise parameter p is higher than or equal to
> 0.62, then the channel Dp ◦ T cannot generate any non-stabilizerness. That is, the channel
> Dp ◦ T becomes CPWP after this cutoff.

**The cutoff is `p* = 8ε*/9 ≈ 0.64456`, not 0.62.** Here `ε* = (6cos(π/9) − 3)/(6cos(π/9) − 2)`.

- For `d = 3`, `Dp(ρ) = (1 − 9p/8)ρ + (9p/8) I/3`, so `Dp ◦ T` is `T` followed by depolarizing
  noise `ε = 9p/8`.
- Its Wigner transition entries are `(1 − ε) t/3 + ε/9`, where `t` ranges over
  `{1 − 2cos(π/9), 0, 1 + 2cos(4π/9), 1 + 2cos(2π/9)}` (Gross phase-point operators). The smallest
  is nonnegative if and only if `ε ≥ ε*`.
- Computing the mana `log max_v Σ_u |W(u|v)|` directly with their `Dp` gives `0.0221` at
  `p = 0.62`, `0.0041` at `p = 0.64` and `0` from `p ≈ 0.64456` on
  (`docs/research/scripts/howard_vala/wigner_threshold.py`).

So at `p = 0.62` the channel is not yet CPWP. The qualitative statement, that there is a cutoff
below the Clifford-polytope value, is correct. The number was probably read off Figure 6.
See `docs/research/noisy-gates/howard_vala_interval.md`.
