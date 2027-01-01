# Open questions on threshold upper bounds through classical simulability (1996–2012)

This survey covers the questions that the following papers state as open, and their status. The
sources were read in full text:

- Harrow–Nielsen, arXiv:quant-ph/0301108 (HN)
- Virmani–Huelga–Plenio, arXiv:quant-ph/0408076 (VHP)
- Plenio–Virmani, arXiv:0810.4340 (PV)
- Buhrman–Cleve–Laurent–Linden–Schrijver–Unger, arXiv:quant-ph/0604141v2, §5–6 (BCLLSU)
- Kempe–Regev–Unger–de Wolf, arXiv:0802.1464 (KRUW)
- Razborov, arXiv:quant-ph/0310136

Quotes are verbatim from the arXiv PDFs. "Status" means what a literature search found. An
absence of later work is unverified.

## 1. VHP: the bi-entangling threshold of the noisy CNOT (open)

VHP, §III, defines a CNOT followed by independent depolarizing noise `p` on each qubit. It shows
that the gate is bi-entangling for `p ≥ 2/3`. Bi-entangling means that the Choi state is in the
convex hull of states that are separable across the cuts `A1A2|B1B2`, `A1B2|A2B1` and `A1B1|A2B2`
(VHP eq. (2)). The gate is then classically simulable. VHP writes:

> This hence only provides an upper bound to the minimal p required to make the CNOT
> bi-entangling, and hence there is a possibility that this calculation may be improved.
> However, as such full optimization is likely to be difficult, we leave it to another occasion.

**Status.** No improvement was found; later papers cite 67%. Our numerics are in
`docs/research/scripts/vhp_cnot/` and summarized in `vhp_cnot_numerics.md`.

## 2. HN: equality of the gate and state robustnesses (open only in dimension ≥ 3)

HN, §V.B, eqs. (73)–(74), compare `R_s(U)` and `R_g(U)` with `R(ρ(U))`:

> Do the inequalities (73) and (74) hold with equality? We do not know the answer to this
> question, but suspect that the answer is, in general, "no".

**Status.** For two-qubit gates equality holds by HN's own Theorem 5. Every two-qubit `U` is
locally equivalent to `Σ c_k σ_k ⊗ σ_k`, whose Schmidt operators are proportional to unitaries,
and the robustnesses are local-unitary invariant. So the question is open only for dimension
≥ 3. That needs qutrit witnesses with trace-preservation constraints, which is not in reach here.

## 3. HN: generalized robustness versus robustness (settled)

> We do not know whether R_g(ρ) = R(ρ) in general.

**Status.** Settled after 2003: the generalized robustness (Steiner) differs from the
robustness for some mixed states.

## 4. BCLLSU §5: further open statements

Besides the worst-case noise `θ̃`, which is settled in the library
(`Clifford.WorstCaseNoise.thetaTilde_eq`), §5 states:

> Could it be that with less than θ̂ noise on the single qubit gates and perfect gates from
> Clifford still no fault tolerant circuit design is possible. We leave this as an open question

and

> We do not know if this also holds for other than the π/8-gate.

**Status.** With perfect classical control, both are answered: by Reichardt (as reported in
BCLLSU) and by van Dam–Howard, arXiv:0907.3189, for all single-qubit gates under depolarizing
noise. Without classical co-processing this is a question about constructing fault tolerance,
not about a convex certificate.

**Two-qubit analogue.** The two-qubit analogue of `θ̃` and `θ̂` (supremum over SU(4)) is not
stated or computed in the literature; see `two_qubit_worst_case_noise_lit.md` on another branch.

## 5. KRUW: asymptotics

KRUW, §1:

> our bound on the threshold behaves like 1 − Θ(1/√k). This matches what is known for classical
> circuits [10, 11], and therefore probably represents the correct asymptotic behavior.

**Status.** The library proves the optimal order `1/√k` (`ArbitraryGates.critical_noise`; see
`docs/strengthenings.md`).

## 6. Razborov

Razborov asks about the order of magnitude of the threshold `η0` from below ("questions like
η0 ≥ 0.1 or η0 ≥ 0.01"). This is out of scope for certificates of classical simulability.

## 7. Plenio–Virmani

There is no crisp question. The paper says "future work will be needed to see whether further
optimisation of our approach will go as low", and its bounds are specific to particular schemes.

## Side result (not stated as open)

HN's threshold `p ≥ (8 − √8)/7 ≈ 0.7388` (their eq. (72)) agrees, to 10⁻⁶, with the threshold at
which the Choi state of the noisy CNOT becomes PPT across the `A|B` cut. The noisy CNOT is then a
separable operation exactly for `p ≥ (8 − √8)/7`:

- the lower bound is a PPT (Choi functional) witness;
- the upper bound is HN's decomposition together with VHP eqs. (20)–(21).
