# Referee report: `abin_qnc1.md` §3 (Theorem 3.1, QNC¹ ⊆ Noisy_p[n^{O(polyloglog n)}]) and `paper-gaps/abin_input_convention.md`

**Referee.** An independent referee in another session. The model is Claude Opus 5.5 (`claude-opus-5-5`).

**Text read.** `claude/outlook-qldpc-lean` at `7b5fa984`. That is a descendant of `e8d388be`, and the two files read
are the version reviewed here.

**Sources read in the arXiv PDFs (pdftotext):**
* ABIN, quant-ph/9611028v1, in full;
* ACLNP, arXiv:2612.27326v1: §§1, 2.3–2.4, 3.3, 4.1 (Lemma 4.1), 4.2 (including the proof of Prop. 4.8 and footnote 11),
  4.2.3 (Thm 4.9 with its proof) and §5;
* Aharonov–Ben-Or, quant-ph/9906129: abstract, §8.2–8.3 and the conclusion.

**Not read.** Ahn's 2004 thesis: the host `thesis.library.caltech.edu` is blocked for this session.

## Verdict

| Item | Verdict |
|---|---|
| (1) Quotes and hypotheses in ABIN's model | **no error found.** All quoted statements are verbatim. The note's noise model is a superset of ABIN's, which is fine for a simulation result |
| (2a) Placement of the input `X` gates | **no error found** |
| (2b) Output-block tolerance against Prop. 3.11's promise | **no error found.** ACLNP have the needed inequality themselves (footnote 11); cite it instead of "choose the constants" |
| (2c) Markovian reading of ABIN | **no error found** |
| (2d) The `(WD/ε)^{o(1)}` width term | **no error found** |
| (3) Size and depth bookkeeping (S6) | **no error found** |
| (4) The input-convention gap | **confirmed, with a fixable correction.** The `(1−2p)^n` argument has to change slightly, because under ABIN's timing the first layer acts before any noise. The gap also affects ABIN's **quantum** Thm 4 and Cor 2 |
| (5) Novelty | **fixable error in the comparison.** ABIN's printed Thm 4, taken literally at `d = c log n`, already gives `n^{O(polyloglog n)}`. The improvement is real only against the correct Aharonov–Ben-Or cost (`polylog(s)` overhead, so `n^{polylog n}`). This must be said. I found no prior statement of the corollary; Ahn's thesis is not checked |

Overall: **Theorem 3.1 is correct as far as I can check, and its proof is complete modulo ACLNP**, which is not
refereed. Two texts must change: the comparison with ABIN (point 5) and the gap file (point 4).

## (1) Quotes and hypotheses

### ABIN

All quotes are exact:
* the noise model ("We assume that each wire (qubit) allows an adversary to control its "value" …");
* the variants list ("as opposed to only at "time 0"");
* Def. 3, "worthless", with 49/100;
* Thm 4;
* Cor 2;
* the §7 open question.

§4.2 adds the precise quantum noise: "a qubit is damaged with probability 1/2 > p > 0 each time step. The damage
operates as follows: A unitary operation operates on the qubit and a state of the environment … We reduce this
density matrix to the n qubits of the circuit". Three consequences:

* The environment is traced out after each step, so the noise is Markovian per step. The note's reading is right.
* ABIN's damage acts **per qubit**. The note's `NoisyQ_p` allows an arbitrary CPTP map, correlated across the damaged
  set. That is a **superset** of ABIN's noise, so a simulation in `NoisyQ_p` is a simulation in ABIN's model.
  Correct, but say so explicitly.
* ABIN's gates are noiseless, and idle wires are damaged too (§1: "A wire that connects … will thus have d′ − d time
  units"). The note's model has both.

### ACLNP

Each quote matches the PDF up to typesetting: Thm 4.9 with eq. (27), Def. 2.5, Def. 2.9, Lemma 5.1, Prop. 3.11, the
robustness definition (10), Lemma 3.6, Lemma 4.1(1), the §3 model ("Id, Toffoli, INIT … no noiseless classical
processing"; "restricted to classical bit-flip errors"), the §4.2 quotes, Lemma 2.18 and Thm 5.5's substitution step.

**Hypotheses in ABIN's model.** The note correctly identifies the three things that ACLNP's Thm 4.9 uses and ABIN do
not allow:

1. **x-dependent `X` gates.** ACLNP: "For a fixed classical input, we include the Pauli X gates preparing it from
   |0^W⟩ in C". Handled by (S2).
2. **Mid-circuit INIT.** Handled by (S3), as ACLNP's own Thm 5.5 does.
3. **Final noiseless classical decoding.** ACLNP: "Given the measured word v, we apply the log-depth decoder of
   Lemma 4.1 …". Their Thm 5.5 also "decode[s] each output block after measurement", so even ACLNP's end result is
   *not* in ABIN's model. (S4) handles this.

No mid-circuit measurement, feed-forward or classical step remains after (S2)–(S4).

**The noise translation** (`3p`-locally stochastic on gate locations, with the noise steps at time 0 and before the
final measurement attached to the INIT and measurement locations) is right.
* Qubits after use are discarded and left idle under noise. They can affect a live qubit only through a correlated map
  that also damages that live qubit, and that fault is counted.
* ABIN's alternation of steps does not say whether a noise step comes first. The note's treatment covers both
  readings.

## (2) The four points of §3.4

**(a) Placement of the input.**
* In Thm 4.9 the input is part of the logical circuit `C` as Pauli `X` gates on `|0^W⟩`. So in `C̃` it becomes logical
  `X̄` on the input blocks, which is a transversal Pauli on a CSS block.
* Wherever ACLNP's gadgets place these physical `X` gates, each one is a physical Pauli at a fixed position and time
  `t`. (S2) replaces it by `CNOT(c → q)`, with `c` the output of `Gad_t^{(x_i)}`.
* The delayed-bit gadget (I2′) is correct. ACLNP's proof of Lemma 5.1 uses only `MAJ(0, 0, c) = 0` and the
  factorization of Pauli faults across copies, and both hold with `b` in place of 0.
* The CNOT location has two qubits, so its fault probability is at most `2p`. Counting a bad `Gad` as a fault at that
  location is ACLNP's Thm 5.5 rule.
* `t ≤ D_tot`, so the copy count is at most `poly(n)·3^{D_tot/5}`, which is within the bound (S6).
* No error.

**(b) Output-block tolerance against Prop. 3.11's promise.**
* Prop. 3.11 needs `d_H(v, s) ≤ δn_L/2`, where `δ` is the robustness radius of the readout function `f` (Lemma 4.1's
  decoder plus `⟨ℓ, ·⟩`, robust at `δ_L`).
* In Thm 4.9's proof the final state is a sum of Pauli terms whose support is `B_{2c/10}`-avoiding per block ("the
  last gadget and measurement each contribute at most cn_L/10"). So `v` is within `cn_L/5` of a codeword with the
  right logical value.
* ACLNP prove exactly the needed inequality when they use Prop. 3.11 for in-circuit readout in Prop. 4.8 (p. 40,
  footnote 11): "d_H(v, z) ≤ cn_L/10 + k ≤ cn_L/5 < δ_L n_L/2, still sufficient for Proposition 3.11".
* So (S4) is ACLNP's own readout gadget, used once more at the end. No error.
* *Suggested change:* replace "choose ACLNP's constants so that this is ≤ δn_L/2" by a citation of footnote 11 and of
  the readout construction in the proof of Prop. 4.8 (Figure 16). With that, (S4) is a reuse of ACLNP's gadget and not
  a new assembly.

**(c) The Markovian reading of ABIN.** See (1): §4.2 traces out the environment after each damage. No error.

**(d) The width term.** `(WD/ε_L)^{o(1)} = n^{o(1)}` at `W, D = poly(n)` and `ε_L = 1/100`. No error.

## (3) Bookkeeping (S6)

* **Depth.**
  * `D̃ ≤ D·polyloglog(WD/ε_L) + O(log(WD/ε_L))`, which is `c log n·polyloglog n + O(log n)` for `W = poly(n)`,
    `D = c log n`.
  * (S4) adds `O(log n_L) = O(log log n)`.
  * (S2) adds nothing: it replaces gates.
* **Gadgets.** `Gad_t` uses `3^{⌊t/5⌋}` qubits (ACLNP's proof: `h = 5`, `j = ⌊t/h⌋`, width `3^j`).
  * With `t ≤ D_tot` this is at most `3^{D_tot/5} = 2^{O(log n·polyloglog n)} = n^{O(c·polyloglog n)}`.
  * The `O(log n)` part of `D_tot` contributes only `n^{O(1)}`.
* **Width.** The number of INIT sites and input sites is at most `W̃·D_tot = poly(n)`, so the width is
  `poly(n)·n^{O(c·polyloglog n)}`.
* **Size.** Width times depth, `n^{O(c·polyloglog n)}`.

No error. The general form `2^{O(D·polyloglog(WD) + log(WD))}` is also right.

## (4) The input-convention gap

**Is it real?**
* ABIN's Def. 2 puts each input bit on one wire (`F(x~0)`), and the fan-out of an input bit is 1.
* The only statement about inputs is "all the inputs to the circuit are present in time 0". There is no statement that
  inputs come in several copies, and no other convention anywhere in the paper.
* The proof of Thm 1 does "replace each bit in R by 3^d bits" without saying where the copies come from. So **yes,
  the gap is real.**

**The argument in the gap file needs a correction.**
* ABIN's timing (§1): "we view the depth of a gate in the circuit as corresponding to the "time" in which this gate
  has its latest input available". A gate at depth 0 reads its inputs at time 0, so the wires from the inputs to it
  have **no** noise exposure.
* So "every input bit suffers at least one noise step before it can be copied", and the bound `(1−2p)^n`, are not
  literally right.
* The conclusion still holds for a finite gate set of arity at most `k`:
  1. After the first layer, the information about `x` sits in blocks of at most `k` wires, one block per first-layer
     gate.
  2. A noise step then flips each wire independently. So every pattern of a block's output has probability at least
     `p^k` given its input.
  3. Hence the block's channel is a mixture: with probability at least `γ = (2p)^k` it outputs a uniform string that
     does not depend on its input.
  4. If any block that holds an input bit is so erased, the parity of `x` is independent of the circuit's state.
     There are at least `n/k` such blocks, so the advantage on parity is at most `(1 − (2p)^k)^{⌈n/k⌉} → 0`.
* The quantum case is the same, with damage on all `≤ k` qubits of a block, probability `p^k`, which replaces them by
  a state independent of the input. This holds already for ABIN's depolarizing example.
* Unbounded fan-in gates are allowed only in ABIN's *lower* bounds, so they do not rescue the upper bounds.
* *Fix:* replace the sentence and the bound `(1−2p)^n` by this argument.

**Scope of the gap.** It also hits ABIN's **quantum** Thm 4 and Cor 2 ("Quasi polynomial noisy quantum circuits can
compute any function in QNC¹").
* Thm 4's proof delays only the `|0⟩` initializations of Aharonov–Ben-Or's circuit ("for each qubit, q, which is input
  to Q̃ at time t, we simply add 3^t − 1 qubits … initialized at t = 0 to be |0⟩").
* The classical input bits are time-0 wires like the others. So parity, which is in QNC¹, is not computed under the
  literal single-wire convention.
* The gap file should say this. The note's §3 already uses the multi-copy convention for Thm 3.1.
* The upper bound (U), `Noisy[poly] ⊆ QNC¹`, is unaffected by the convention.

## (5) Novelty and the comparison with ABIN

**The comparison as written does not hold.**
* The note states "ABIN's Thm 4 has `2^{O(D·polylog D)}`" and calls Thm 3.1 an improvement.
* But at `D = c log n` one has `2^{O(D·polylog D)} = 2^{O(log n·polylog(log n))} = n^{O(polyloglog n)}`. That is the
  **same** form as Theorem 3.1.
* So Theorem 3.1 improves nothing over ABIN's printed Thm 4.

**The printed Thm 4 understates its own proof.**
* Thm 4 rests on Aharonov–Ben-Or. There (quant-ph/9906129, Lemma 11) the number of concatenation levels is
  `r = polyloglog(v/ε)`, with `v` the number of **locations** of the circuit. The abstract: "The cost is
  polylogarithmic in space and time".
* So the depth overhead is `polylog(s·d)`, not `polylog(d)`. ABIN's own summary sentence says "depth polylogarithmic
  in d and size polylogarithmic in s", which is also inaccurate.
* With `s = poly(n)` the honest AB bound is `2^{O(log n·polylog n)} = n^{O(polylog n)}`, quasi-polynomial, which is
  what ABIN's abstract and Cor 2 say.
* ACLNP's depth overhead `polyloglog(WD/ε)` is exactly the improvement ("smaller depth overhead relative to Aharonov
  and Ben-Or's quantum concatenation scheme").
* So Theorem 3.1 **is** an improvement, from `n^{polylog n}` to `n^{polyloglog n}`, over the correct AB-based bound.
  It is **not** an improvement over ABIN Thm 4 as printed.
* *Fix:* state this. Compare with "ABIN's Cor 2 (quasi-polynomial), which is the correct reading of their Thm 4,
  whose printed formula `2^{O(d·polylog d)}` should read `2^{O(d·polylog(sd))}`". Record that formula as a further
  ABIN paper gap.

**Prior statements of the corollary.**
* ACLNP do not mention QNC¹. They describe ABIN's result only as simulating fresh qubits at log depth with polynomial
  overhead.
* A web search ("QNC1" / "QNC^1" with noisy circuits, fresh qubits, ABIN) found nothing beyond ABIN and ACLNP:
  * [ACLNP](https://arxiv.org/abs/2612.27326v1)
  * [ABIN](https://www.alphaxiv.org/abs/quant-ph/9611028)
  * [arXiv:2403.13927](https://arxiv.org/pdf/2403.13927)
  * [arXiv:2610.26228](https://arxiv.org/pdf/2610.26228)
* **Not checked:** Ahn's thesis ([Caltech record](https://thesis.caltech.edu/1873/); the host is blocked for this
  session). According to the search results, its abstract claims that the depth blow-up of fault tolerance "can be
  reduced to a factor of O(log log L)", and ACLNP (footnote 3) say "A similar result was claimed in [Ahn04] without a
  complete proof".
  * Combined with ABIN's delayed-initialization gadget, that claim would give an `n^{O(log log n)}`-type statement,
    possibly with measurements or classical processing that ABIN do not allow.
  * Whether Ahn states anything about QNC¹ or circuits without fresh qubits must be checked before the corollary is
    called new. The note's search did not cover the thesis.

## Minor points

* **Amplification after (S5).** The claim "error at most `0.36` … amplification to `1/3` costs a constant number of
  parallel copies and one fault-tolerant majority" is right. But the majority must itself be an in-circuit readout:
  Prop. 3.11 with `f = MAJ`, then EJECT. Say that it runs on the repetition-coded outputs of the copies, so that its
  input promise holds.
* **The CNOT location in (S2).** It joins the gadget output `c` to the code qubit `q`. Its fault rate is at most `2p`,
  within the `3p` of the location count.
* **Status.** ACLNP is unrefereed. The note says so; keep that caveat in any statement of Theorem 3.1.
