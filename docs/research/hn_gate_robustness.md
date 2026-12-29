# Harrow–Nielsen: gate robustness versus state robustness

## Source

Harrow and Nielsen, arXiv:quant-ph/0301108, §V.B. Quotes are verbatim from the arXiv PDF.

Definitions:

> The separable robustness, Rs (E), is defined to be the minimum relative robustness R(E‖F) over
> all separable, trace-preserving quantum operations F. […] The global robustness, Rg (E), is
> defined to be the minimum relative robustness R(E‖F) over all trace-preserving quantum
> operations F.

> R(ρ(E)) ≤ Rs (E),   (73)
> R(ρ(U)) ≤ Rg (U).   (74)

> Do the inequalities (73) and (74) hold with equality? We do not know the answer to this
> question, but suspect that the answer is, in general, "no", in both cases.

Other conventions used here:

- `R(ρ‖σ)` is the least `t ≥ 0` such that `ρ + tσ` is separable (§IV).
- `R(ρ)` is the minimum of `R(ρ‖σ)` over separable `σ`.
- `R(E‖F) = R_{R_A A : B R_B}(ρ(E)‖ρ(F))` (eq. (51)).
- HN's Theorem 5 gives equality when `U` has a Schmidt decomposition with operators proportional
  to unitaries; this covers every two-qubit gate.

## Literature

Harrow and Lowe, "Optimal quantum circuit cuts with application to clustered Hamiltonian
simulation" (arXiv:2403.01018, PRX Quantum 6, 010316 (2025)), eq. (31), use the same
`Z₄`-phase averaging identity and define `R_c(U) = 1 + 2R(J_U)`, without settling HN's question
(per the referee; not rechecked here).

No other answer after 2003 was found. A search (Dec 2026) turned up only the paper itself and slides
of the talk.

## Result (numerical, with an analytic upper bound)

Take the qubit–qutrit gate `U = I − 2|1,2⟩⟨1,2|` on `ℂ² ⊗ ℂ³`: a qubit-controlled
`diag(1, 1, −1)`.

### State robustness

The Choi vector has Schmidt coefficients `√(2/3)`, `√(1/3)` across `R_A A : R_B B`. The
Vidal–Tarrach formula then gives

`R(ρ(U)) = (√(2/3) + √(1/3))² − 1 = 2√2/3 ≈ 0.9428`.

### Global robustness, lower bound

The PPT relaxation (SDP, SCS, eps 1e-9) of `min t` subject to

- `ρ(U) + tσ` separable,
- `σ ⪰ 0`,
- `tr_out σ = I/6` (trace preservation)

gives `1.0000000`. Without the trace-preservation constraint the relaxation returns
`2√2/3`, as it should.

The dual certificate has a decomposable witness `W = Q^Γ + R` with `Q, R ⪰ 0`, and
`Y ⊗ I − W ⪰ 0` with `Y = diag(3/4, 3/4, 3/2, 3/4, 3/4, 3/2)`, `tr Y = 6`. It shows
`R_g(U) ≥ 1`.

### Separable robustness, upper bound (analytic)

Write `√6·ψ = g⊗e + h⊗f`, with `g = |00⟩+|11⟩`, `h = |00⟩−|11⟩` on `R_A A`, and `e = |00⟩+|11⟩`,
`f = |22⟩` on `R_B B`.

Averaging `(u₀ + φu₁) ⊗ (v₀ + φ̄v₁)` over `φ ∈ {±1, ±i}`, with `u_a = |aa⟩`, `v₀ = e + f`,
`v₁ = e − f`, gives

`ρ(U) + 1·ρ(F)` separable, with `ρ(F) = (u₀u₀† ⊗ v₁v₁† + u₁u₁† ⊗ v₀v₀†)/6`.

Here `ρ(F)` is a product mixture with reference marginal `I/6`. So `F` is a separable
trace-preserving operation, and `R_s(U) ≤ 1`.

### Conclusion

`R(ρ(U)) = 2√2/3 < 1 = R_g(U) = R_s(U)`.

Both inequalities (73) and (74) are strict for this `U`, as HN suspected. Random qubit–qutrit
unitaries also give gaps of 0.08 to 0.23 (PPT lower bound for `R_g` against the exact `R(ρ(U))`).
The qubit-controlled qutrit shift and `Z₃`, and the qutrit SUM gate, give equality numerically.
Correction (from the referee's review): the controlled shift and controlled `Z₃` do not satisfy
the hypothesis of Theorem 5. In the operator Schmidt decomposition
`U = I ⊗ (I+V)/2 + Z ⊗ (I−V)/2` the operators `(I±V)/2` are not proportional to unitaries. For a
qubit-controlled `V` on `ℂ^d`, the Choi vector has Schmidt coefficients `(1 ± |c|)/2` with
`c = tr V/d`. So `R(ρ(U)) = √(1 − |c|²)`, and the four-phase construction above gives
`R_s(U) ≤ 1`. The two agree, so equality holds, exactly when `tr V = 0`. For
`V = diag(1, 1, −1)` this gives `c = 1/3` and `R(ρ(U)) = 2√2/3`. The referee states that the gap
is positive whenever `tr V ≠ 0`; this note checks only `V = diag(1, 1, −1)`. Whether the SUM gate
satisfies Theorem 5 was not checked here.

Status: proved in Lean in `FTQCLean/Quantum/GateRobustness.lean`:
`GateRobustness.stateRob_lt_globalRob_eq_sepRob` (`R(ρ(U)) ≤ 379/400 < 1 = R_g(U) = R_s(U)` via
exact integer witness `16 W = Γ(3qq†)` and four-term product decompositions) and
`GateRobustness.stateRob_eq` / `GateRobustness.stateRob_exact_lt_globalRob_eq_sepRob`
(`R(ρ(U)) = 2√2/3 < 1 = R_g(U) = R_s(U)` via the exact Schmidt-basis four-product decomposition
and partial-transpose spectral witness `W_opt = Γ(|v_-⟩⟨v_-|) = ½(P₃ − |w_+⟩⟨w_+|)`). Not proved
in Lean: the general Vidal–Tarrach formula for arbitrary pure states, and HN's Theorems 1–3, which
are used as the definitions of the Choi states of trace-preserving (separable) operations.
