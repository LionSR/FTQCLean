# Referee report on `malicious_bath.md` (the malicious bath for Terhal–Burkard §6)

Date: 2026-12-25. Paper review only; I recomputed items (2) and (3) by hand.

**Verdict: correct in substance, with two errors to fix and a novelty claim to narrow.**
- The model fits Terhal–Burkard's framework.
- The computations hold: the SWAP identity, the moments, and Ng–Preskill's `ε² = O(p)`.
- The phenomenon is folklore: a rare event that is global across the qubits defeats fault
  tolerance.
- The note's contribution is narrower. It writes that event as a system-local Hamiltonian with a
  common bath, and computes the quantities of Terhal–Burkard §5 and of Ng–Preskill. These are
  `O(√p)` and `O(p)`.
- Two statements are wrong as written:
  - the SWAP step "for any `H_S`";
  - the continuity form of the Corollary.

Both have simple fixes, given below.

## 1. Does the model fit the framework?

* **System-local coupling.** `H_SB = Σ_j Σ_a σ^a_j ⊗ B^a_j(t)` is a sum of terms that each act on
  one system qubit and the bath. This is Terhal–Burkard's `H_SB = Σ_q H_SB[q]`, and Ng–Preskill's
  form `Σ σ ⊗ φ`, although NP need `φ` Gaussian and this bath is not.
* **A common bath (the flag `f_τ`).** This is allowed. Terhal–Burkard discuss shared baths in §3
  as a technical problem. Aliferis–Gottesman–Preskill and Aharonov–Kitaev–Preskill prove
  thresholds with arbitrary shared baths under norm bounds. "No further assumptions on the bath"
  cannot exclude a bath operator acting on several `B_j` at once; their correlation through the
  bath state is exactly what a common bath is.
* **The time dependence and the "conveyor".** Terhal–Burkard take `H_B` arbitrary, so a conveyor
  is admissible.
  - **(Minor)** The note should say that the conveyor makes `H_B ≠ 0`. The statement
    "`⟨H_B⟩ = 0`" in item 2 holds only for the explicitly time-dependent version. With a
    conveyor, the bath energy depends on how the shift is implemented and need not be small.
  - Either state item 2 for the time-dependent version only, or drop the energy from the list in
    the Corollary.
* **Is the conclusion more than folklore?** Only in a limited sense. That rare global events
  (cosmic-ray bursts, global erasures) destroy memory is well known:
  - experimentally, McEwen et al., "Resolving catastrophic error bursts from cosmic rays in large
    arrays of superconducting qubits", arXiv:2104.05219;
  - for heavy-tailed correlated rotations, Clader et al., arXiv:2101.11631, PRA 103, 052428
    (2021), whose stated point is that the higher-order tails, not the low moments, determine the
    damage;
  - numerically, for "streaky" multi-time correlations, Kam et al., arXiv:2410.23779.

  Preskill (arXiv:1207.6131) already says that unbounded couplings need "further assumptions
  about the state of the bath", and calls the non-Gaussian extension "a technically challenging
  open problem".

  What the note adds is a clean, explicit instance inside Terhal–Burkard's own framework, with
  their §5 state-dependent norms and Ng–Preskill's `ε²` computed and shown small. That is a
  reasonable short note. The words "new as far as I know" should be replaced by "an explicit
  instance of a known phenomenon", citing McEwen et al. and Clader et al.

## 2. The SWAP identity and the logical channel

* **Identity.** `XX + YY + ZZ = 2·SWAP − 1`, and `SWAP² = 1`. So
  `exp(−i(π/4)(2·SWAP − 1)) = e^{iπ/4}(cos(π/2) − i sin(π/2) SWAP) = e^{iπ/4}(−i)·SWAP`.
  **Correct.**
* **"For any `H_S` acting during that step": incorrect.**
  - The coupling `Σ_a σ^a_j ⊗ σ^a_r` is invariant under `U ⊗ U`, not under `U ⊗ 1`.
  - If gates act on qubit `j` during the step, the exact evolution
    `exp(−i(H_S + H_SB) t₀)` is not "ideal gate ∘ SWAP". In the interaction picture the coupling
    becomes `Σ_a U_t σ^a U_t† ⊗ σ^a`, which does not integrate to a swap.
  - The fix offered, "conjugate the coupling by the ideal gates of the step", makes `B^a_j` depend
    on the circuit. This contradicts the later claim that the bath "does not depend on the code"
    and is the same for all schemes.

  Two clean fixes:
  - **(a) Idle data steps.** Apply the catastrophe only in steps where `H_S` acts trivially on
    the qubits concerned. Every memory has such periods, for example the data-idle period of the
    rounds in this library. This is enough for the memory statement.
  - **(b) A short strong pulse.** Switch the coupling on during a sub-interval of length `δ`, with
    `g = π/(4δ)`. The evolution is then the swap up to an error `O(δ · max_j ‖H_S[j]‖)` in
    operator norm, uniformly in the scheme. Item 1 holds with `p/2 − O(T δ ‖H_S‖)`. The operator
    norm becomes `3π/(4δ)`, even larger, which changes nothing in the argument.
* **The logical channel.**
  - On the branch where some flag is up, all system qubits are swapped into fresh registers that
    never interact again, so the final state does not depend on the input.
  - The channel is therefore `(1−p)^T Φ_good + (1 − (1−p)^T) Φ_const`. Two orthogonal logical
    inputs give outputs at trace distance at most `(1−p)^T`, so one of them has error at least
    `(1 − (1−p)^T)/2 ≥ p/2`.
  - **Correct, given (a) or (b).**
  - Note that `Φ_good` must be the channel of the scheme on the branch with all flags down, which
    is the noiseless scheme. The note should say so.

## 3. Second-order data, computed in Ng–Preskill's definitions

* **Means and two-point functions.** Take `B^a_j(t) = g 1[t ∈ τ] P_f ⊗ σ^a_{r_j}`, with
  `P_f = |1⟩⟨1|_{f_τ}` and `P_f² = P_f`.
  - `⟨B^a_j⟩ = g p · tr(σ^a/2) = 0`.
  - For `j = k`, `⟨B^a_j(t) B^c_j(s)⟩ = g² p ⟨σ^a σ^c⟩ = g² p δ_{ac}`; the term `i ε_{acb}⟨σ^b⟩`
    vanishes.
  - For `j ≠ k`, it is `g² p ⟨σ^a⟩⟨σ^c⟩ = 0`.
  - Different steps use independent zero-mean registers, so the two-point function is `0`.
  - **Correct.** These are the time-ordered and anti-time-ordered values as well, since the
    operators are constant within a step and the components commute after averaging.
* **Ng–Preskill's `ε²`.** The definition is `ε² = C max_Loc ∫_{1,Loc} ∫_{2,All} |Δ̄(1,2)|`.
  - The location is one qubit for one step. The only nonzero correlations are with the same qubit
    in the same step.
  - With three components, `ε² = C · 3 g² p t₀² = C · 3(π/4)² p`. **Agrees with the note.**
  - The note should add that NP's theorem does not apply to this bath, which is not Gaussian. The
    computation only shows that the *value* of their parameter is small. That is the point of the
    note, and it is used correctly.
* **Terhal–Burkard §5 norm.** `Σ_a σ^aσ^a = 2·SWAP − 1` has spectrum `{1, −3}`, so
  `‖H_SB,j |ψ⟩‖ = g ‖(2·SWAP − 1) P_f ψ‖ ≤ 3g √p`. **Correct**, and the flag is conserved, so the
  bound holds at all times.
* **Four-point function.** `(B^a_j)² = g² P_f`, so `⟨(B^a_j)²(B^c_k)²⟩ = g⁴ p`, while the Wick
  value for `j ≠ k` is `g⁴ p²`. **Correct.**

## 4. The Corollary: correct in spirit, wrong as stated

* **The flaw.** "`F` cannot be continuous in the bath state at `p = 0`" is false as written.
  - The operator norm of the coupling restricted to the support of the bath state is a valid
    threshold parameter (Aliferis–Gottesman–Preskill, Aharonov–Kitaev–Preskill). The note itself
    says so.
  - For this family it equals `3π/4` at every `p > 0`, a constant function of `p` and hence
    continuous there; it is also, for every `p`, above every threshold.
  - The argument only excludes parameters that are **small at `p = 0`** and continuous there.
* **Correct statement.** Let `F` satisfy `F(H, ψ_B^{(p)}) → F(H, ψ_B^{(0)}) < F₀` as `p → 0`. For
  example, `F` is a continuous function of the bath state that vanishes when the coupling acts
  trivially on the state's support. Then no threshold theorem "`F < F₀` ⇒ arbitrarily small
  logical error" can hold.

  In particular the following parameters cannot carry a threshold:
  - continuous functions of the two-point functions;
  - continuous functions of the state-dependent norms `‖H_SB|ψ⟩‖`;
  - continuous functions of any fixed finite set of moments, vanishing at zero.
* **Finitely many moments.** As phrased, the claim needs the continuity qualifier. A function
  such as `1[moments ≠ 0] · ∞` is "built from finitely many moments" but is not excluded.
  The remark that `(2k)`-th roots of the `2k`-th moments tend to `g` as `k → ∞` is correct and to
  the point.
* **Novelty of the Corollary.** It is not new in substance. Ng–Preskill's need for Gaussianity,
  Preskill's remark in arXiv:1207.6131, and Clader et al.'s heavy-tail analysis all say that
  low-order statistics do not control high-weight errors. The note's explicit form, with
  Terhal–Burkard's §5 quantities, is useful as a precise counterexample. Present it as such, not
  as a new result.

## 5. Smaller points

* §4, "the bad part `Q_B^r|ψ⟩` has norm at least `c√p` for every `r`". This is stated but not
  derived; Terhal–Burkard's `Q_B^r` is defined through their fault-path expansion.
  - Say how it follows from item 1: the logical failure probability is at least `p/2`, and the
    norm of a bad component bounds the logical error from above.
  - Or drop the sentence; item 1 already answers the question.
* §5.1 (Gaussian-dominated baths) is a good open question. Ng–Preskill's proof bounds the
  contractions in absolute value, so a hafnian-dominance hypothesis is the natural condition. The
  referee agrees it is unchecked.
* §6: agreed; Lean is not worth it here.

## 6. Requested changes

1. Restrict the catastrophe to idle steps, or use a short strong pulse (§2 above). Remove "for any
   `H_S`" and the gate-conjugation remark, or say that the latter makes the bath scheme-dependent.
2. Restate the Corollary with the qualifier "small at `p = 0` and continuous". Keep the operator
   norm explicitly as a parameter that is not excluded.
3. Replace "new as far as I know" by "an explicit instance, in Terhal–Burkard's framework, of a
   known phenomenon". Cite McEwen et al. (arXiv:2104.05219) and Clader et al. (arXiv:2101.11631),
   alongside Kam et al. and Preskill.
4. Note that `⟨H_B⟩ = 0` holds for the explicitly time-dependent version only.
5. Derive or drop the `Q_B^r` norm sentence in §4.

With these changes the note is correct and an honest, useful answer to the precise form of
Terhal–Burkard's question. The answer: no threshold parameter that is small for small
second-order or state-norm data, without an all-orders hypothesis.
