# Linear message erosion in arXiv:2609.11457: reading and check (no counterexample)

Paper: Selub, Bhardwaj, Lake, *Local decoders for fault-tolerant quantum computation and
translation-invariant stabilizer codes*, arXiv:2609.11457 (v2). This note was written from the
PDF text (pdftotext). Nothing here is in Lean.

## 1. The statement

**Definition 3.4 (linear message erosion), verbatim.** "A CA decoder is said to satisfy linear
message erosion if there exists a constant b ≥ 1 such that, for every time t₀, radius r ≥ 1, and
site x ∈ Λ, the following holds whenever the syndrome configuration is trivial for all times
t ≥ t₀ and supp(m(t₀)) ⊆ B_r(x): 1. supp(m(t)) = ∅ for all t ≥ t₀ + br. 2. supp(m(t)) ⊆ B_{br}(x)
for all t ≥ t₀."

It is proved in §4.2 (repetition code, 1D) and in Lemma 5.9 (toric code, 2D: clock-gated growth
against rotated Toom erasure, with the m₀₁, m₁₀ channels coupled to m₀₀).

**Which message states are allowed.** The definition quantifies over all message configurations
supported in the ball, with no reachability condition. But:
- Messages are **bits**: m_j(x) ∈ {0, 1}, with no counters, no distances and no cap.
- The clock is **global by the model**. §2.1: "We assume a fixed default initial configuration in
  which all message, correction, and clock channels are zero at every site. … Because of this,
  the clock channels at all sites also remain synchronized; we write c(t) for their common value."

## 2. Does a stale-message counterexample like `LakeFin.not_erosionV` apply? No.

- `not_erosionV` uses large stale *values* (counters ≈ 2N) whose engineered comparisons sustain a
  lock. Here messages carry no values, so there is nothing to make stale.
- With no defects the message dynamics is autonomous. In 1D (Algorithm 1), with synchronized
  clocks:
  - at steps with c(t) = 0: m′(x) = m(x−1), a shift by one site;
  - at the other steps: m′(x) = m(x) ∧ m(x−1), so the left end of each run advances by one.
  - Hence every run shrinks by q − 1 per period, runs never merge, and any message set in a ball
    of diameter W dies within ≈ qW/(q−1) steps.
  - Numerically (`message_erasure/clock1d.py`, q = 3): over 3000 random sets the maximum of
    lifetime/W is 2.0.
- **The only hidden state is the clock.** With a clock phase gradient c(x, t) = (t − x) mod q, the
  right end of a run grows at every step while the left end erodes at every step. A run then
  translates rightward **forever**: in `clock1d.py`, a run of 10 messages is still alive after
  300 steps. So Definition 3.4 fails for desynchronized clocks.
- But desynchronized clocks are **unreachable** in the paper's model, since the clocks start at 0
  and increment together. **This is not a gap in the lemma or in the theorem.** It shows that
  linear message erosion depends on the global clock. That matters for the authors' stated future
  direction (§9: "the global clock may be the easier one to remove"): a local or asynchronous
  clock would need its own argument.
  - In 2D the same mechanism applies to m₀₀: growth on c ∈ {0, …, q−2} against Toom erasure.
    By analogy a phase gradient along the growth diagonal should let growth outpace erosion. Not
    checked.

## 3. Is the statement load-bearing? Yes, but only on reachable states.

- **Lemma 3.6.** Linear defect erosion together with linear message erosion gives linear cluster
  erosion. The proof applies Definition 3.4 at t₀ = ar to the state of a **single cluster's run
  from the default configuration**, which is reachable.
- **Lemma 3.9 (cluster decoupling).** Proved by light cones only. The full run is compared with
  the runs ζ^in and ζ^out **started from the default configuration**. With μ > 1 + 2vλ + 2v + 2d₀
  the inner region resolves (messages erased, syndrome trivial, corrections constant) before the
  regions interact. After that it holds only zero messages, a trivial syndrome and the
  synchronized clock, so it equals the default state up to the constant correction.
- **Theorem 3.10 and the threshold and decoding-time bounds** rest on Lemma 3.9.
- So, **unlike Lake's own message-passing decoder** (whose multi-scale argument restarts from
  leftover messages and needed the false `ErosionV`), this architecture never applies erosion to
  arbitrary or leftover message states.
- The authors note one simplification: in a finite system they assume the erosion properties
  "hold for all initial error configurations". They justify it by conditioning on the absence
  of large clusters; this is not checked here.

## Verdict

- The message-erosion claim is **correct** for every state reachable in the paper's model, and its
  proofs for arbitrary message bits with synchronized clocks check by hand in 1D. The 2D proof,
  Lemma 5.9, is a standard Toom erosion with a coupling and is plausible; it was not re-derived in
  detail.
- **No refutation is possible along the `not_erosionV` line.**
- The only observation is the clock-synchronization dependence: message erosion fails with clock
  phase gradients, which are unreachable here.
