# Noisy quantum circuits without fresh qubits: exactly QNC¹?

Date: 2026-12-25. Paper only, nothing in Lean. Question 4 of `old_ftqc_open_questions.md`.

> **Status update (same day).** The candidate of §4 **fails as sketched**; see
> `sparse_ec_window_lemma.md`. Lower-level clocks must restart before each level-`k` correction,
> and a coherent decoder needs Toffolis whose corrections cost more at every level
> (`E_ℓ ≥ 2E_{ℓ−1}`); Proposition D there shows that no choice of periods then gives constant
> depth overhead. The question is **open**; §4 would settle it only together with the open
> "pair-tolerant gadget" Lemma P, against Aharonov–Ben-Or's published conjecture that the answer
> is negative (quant-ph/9906129, §12). The reduction of §3 is ABIN's own remark (quant-ph/9611028
> §§1, 7) made explicit, not a new result (`abin_prior_art.md`); it holds for local stochastic
> noise (`sparse_ec_window_lemma.md` §5a). The text below is kept as first written.

**Summary.**
- **Precise question (§1), and what is known (§2).** The question is still open. The closest
  result is Anshu–Chen–Liu–Nguyen–Pattison (arXiv:2612.27326, December 2026). It simulates
  constant-depth circuits with unbounded fan-out (`QNC⁰_f`), not `QNC¹`.
- **A reduction (§3, proved from ABIN's results).** The question is equivalent to the existence
  of **measurement-free** fault tolerance *with* fresh qubits, with **constant depth overhead**, and
  with size overhead allowed to be as large as `2^{O(depth)}`.
  - "If": ABIN's own majority trees supply the fresh qubits from the initial supply at cost
    `3^t`, which is polynomial for `t = O(log n)`.
  - "Only if": ABIN's entropy bound forces constant depth overhead.
- **A candidate scheme (§4, a sketch with a counting lemma, not a full proof).** Concatenated
  codes with coherent (measurement-free) error correction run **only every `m_k = k²` steps at
  level `k`**.
  - The depth overhead is `∏_k (1 + r/k²) < ∞`, a constant.
  - The growth of the light cone between corrections, `2^{k²}`, is beaten by the doubly
    exponential error suppression.
  - If the lemma of §4 holds with a full fault-path analysis, the answer to ABIN's question is
    **yes** for local stochastic noise (e.g. depolarizing): polynomial-size noisy circuits without
    fresh qubits compute exactly `QNC¹`.

## 1. The question, precisely

**Source.** Aharonov, Ben-Or, Impagliazzo, Nisan, "Limitations of noisy reversible computation",
quant-ph/9611028 (abstract read verbatim; §§5–7 read through a summary only). In the abstract:
"all the inputs to the circuit are present in time 0", and "Making these bounds tight is left
open in the quantum case."

**Model (ABIN).**
- `N` qubits, all initialized at time 0.
- Layers of one- and two-qubit gates.
- Every qubit, idle or not, is damaged with probability `p ∈ (0, 1/2)` in every time step.
- Measurement only at the end.

To make the question precise I take local stochastic noise with rate `p`, which includes
depolarizing noise. I take the damage to be unital in the sense relevant here: no damage leaves a
qubit in a fixed pure state, so the noise does not cool. Non-unital noise acts as a refrigerator
(Ben-Or–Gottesman–Hassidim, arXiv:1301.1995) and changes the question.

**Simulation.** A family of noisy circuits *computes* a language if the final measurement of an
output qubit gives the answer with probability at least 2/3. `NoisyP` is the class computed by
uniform polynomial-size noisy circuits in this model.

**Known (ABIN).**
- **Upper bound (their Theorem 3, Corollary 2).** A noisy circuit's information decays as
  `(1−p)^d · size`. So `NoisyP ⊆ QNC¹`: the effective depth is `O(log size)`.
- **Lower bound (their Theorem 4).** A circuit of size `s` and depth `d` is simulated with size
  `O(s polylog s) · 2^{O(d polylog d)}` and depth `O(d polylog d)`. Hence quasi-polynomial noisy
  circuits compute `QNC¹`.
- **Their mechanism.** A qubit needed fresh at time `t` is produced by a tree of majority gates on
  `3^t` qubits initialized at time 0. The `polylog d` in the depth comes from the fault-tolerance
  scheme with fresh qubits that they use (Aharonov–Ben-Or), whose depth overhead is polylog.

**Question.** Is `QNC¹ ⊆ NoisyP`, so that `NoisyP = QNC¹`?

## 2. What is known since (arXiv search, 25 December 2026; abstracts and introductions)

* **Ben-Or–Gottesman–Hassidim (1301.1995):** non-unital noise allows fault tolerance without fresh
  qubits. The ABIN limit is a unital-noise phenomenon.
* **Mele, Angrisani et al. (2403.13927; Angrisani et al. 2501.13101):** effective logarithmic depth
  of *typical* or *random* noisy circuits for expectation values. This concerns average-case
  circuits and classical simulability, not the worst-case class.
* **Shtanko–Sharma (PRX Quantum; arXiv:2411.04819 is in this line):** non-unital noise in local
  circuits gives error correction without measurements.
* **Measurement-free fault tolerance with fresh qubits.** Examples: Veroni–Paler (2412.15187),
  Heußen et al. (2307.13296), and Aharonov–Ben-Or 1996. These schemes either use fresh qubits or
  have polylog depth overhead.
* **Anshu, Chen, Liu, Nguyen, Pattison, "Factoring on noisy quantum computers without mid-circuit
  fresh qubits", arXiv:2612.27326 (16 December 2026).** No mid-circuit initialization or
  measurement, local stochastic noise. "Any n-qubit quantum circuit in QNC⁰_f can be efficiently
  simulated by a noisy quantum circuit on poly(n) qubits with depth O(log n)." The depth is
  `D · polyloglog(WD) + O(log WD)` for an ideal circuit of depth `D` and width `W`. So for
  `D = Θ(log n)` it exceeds `O(log n)`, and their scheme does not give `QNC¹`. In the parts I could
  read, they do not mention `QNC¹`.
* **Constant time overhead.** Gottesman (arXiv:1310.2984) says the time overhead of concatenated
  codes "can be brought down to just a constant factor" (with polylog space). That uses
  measurements, instantaneous classical decoding and Pauli frames. ABIN's model has none of these:
  corrections must be computed and applied coherently. I found no measurement-free
  constant-depth-overhead scheme.

**Status:** `NoisyP = QNC¹` is open as far as I found. The strongest positive result is
`QNC⁰_f ⊆ NoisyP` (Anshu et al.).

## 3. A reduction (proved, from ABIN's two theorems)

Call a fault-tolerance scheme **measurement-free with fresh qubits** if it uses noisy gates,
qubits that may be initialized (with error `O(p)`) at any time, and measurement only at the end.
Say it has **depth overhead `λ`** and **size `σ(s, d)`** if it simulates every circuit of size `s`
and depth `d` with failure probability `≤ 1/3`, in depth `≤ λ d + O(log s)`, with `σ(s, d)` qubits
and gates.

**Proposition.**
(a) Suppose a measurement-free scheme with fresh qubits has constant depth overhead `λ` and size
`σ(s, d) ≤ poly(s) · 2^{O(d)}`. Then `QNC¹ ⊆ NoisyP`, hence `NoisyP = QNC¹`.
(b) Conversely, suppose `QNC¹ ⊆ NoisyP` via simulations of size `s'`. Then every depth-`c log n`
circuit is simulated in noisy depth `O(log s')`. Taking `s'` polynomial, the depth overhead on
log-depth circuits is `O(1)`.

*Proof.*
- (a) Run the scheme. It needs fresh qubits at times `t ≤ λ c log n + O(log n) = O(log n)`.
  Produce each one with ABIN's majority tree from `3^t = n^{O(1)}` qubits initialized at time 0.
  The tree has constant depth per level and runs in parallel with the computation, and its output
  is a qubit with error `O(p)` at time `t` (ABIN §5). The total size is `poly(n)`. The scheme
  tolerates fresh-qubit errors `O(p)` below its threshold.
- (b) ABIN's Theorem 3: a noisy circuit of size `s'` loses all information after depth
  `O(log s' / p)`. So the simulation's depth is `O(log n)`, a constant factor times
  `c log n`. ∎

So ABIN's quasi-polynomial bound reflects exactly the polylog depth overhead of the
fault-tolerance scheme they used. The question is whether measurement-free fault tolerance can
have constant depth overhead. Size overhead is not the issue: `2^{O(d)}` is allowed. (ABIN's
conclusion asks, as reported, whether "noisy quantum circuits [can] be made noise resistant with
only a constant blow-up in depth"; I could not read that sentence verbatim. The Proposition makes
the link explicit.)

## 4. A candidate: concatenation with sparse error correction

**Idea.** In the usual concatenated scheme, error correction follows every gate at every level.
Each level then multiplies the depth by a constant, and `k ≈ log log n` levels give polylog depth
overhead. Instead, at level `k`, correct only every `m_k` level-`(k−1)` steps.

**Scheme (Steane code, or any CSS code with transversal Cliffords).**
* A level-`k` logical Clifford gate is a transversal level-`(k−1)` operation: one level-`(k−1)`
  step.
* Level-`k` error correction is measurement-free (Aharonov–Ben-Or style):
  - extract the syndrome into level-`(k−1)` ancilla blocks, prepared and verified in advance and
    in parallel;
  - compute the decoder of the constant-size code coherently, with level-`(k−1)` Toffolis (magic
    states prepared in advance);
  - apply controlled Paulis.

  This is a constant number `r` of level-`(k−1)` steps. It runs once every `m_k` level-`(k−1)`
  steps of the data.
* Non-Clifford logical gates are done by teleportation with magic states prepared in advance.
  The correction is applied coherently (controlled `S`, itself done by teleportation, with a
  Clifford correction). That is a constant number of level-`k` steps.

**Depth.** A level-`k` step costs on average `1 + r/m_k` level-`(k−1)` steps. So the depth
overhead is `Π_{k ≥ 1} (1 + r/m_k) · c_T`, with `c_T` the constant for non-Clifford gates. With
`m_k = k²` the product converges: **constant depth overhead**, independent of the number of
levels. The ancilla preparation (verification, distillation) runs in parallel ahead of time, adds
only size, and is itself protected by the same schedule.

**Size.** There are `k = O(log log n)` levels and block size `7^k`. The ancilla factories add a
constant factor per level. So the size overhead is polylog, and the fresh qubits consumed are
polylog per logical location.

**Error recursion (the lemma to prove).** Let `p_k` bound the probability that a level-`k`
block, over one level-`k` window, ends with an uncorrectable error given correct inputs. Between
two corrections at level `k`, errors spread through transversal two-block gates. The backward light
cone of one block over a window contains at most `2^{m_k}` blocks, so at most
`N_k = A m_k 2^{m_k}` level-`(k−1)` window-locations. Here `A` is a constant for the gate and
ancilla locations per block and step. If at most one of them fails, every block has at most one
faulty sub-block at the next correction, which the distance-3 code corrects. Hence

`p_k ≤ C N_k² p_{k−1}²`, i.e. `L_k ≥ 2 L_{k−1} − 2 m_k − 2 log₂(A m_k) − log₂ C`,

with `L_k = log₂(1/p_k)`. With `m_k = k²`,
`L_k / 2^k ≥ L_0 − Σ_{j ≥ 1} (2j² + 2 log₂(A j²) + log₂ C) / 2^j = L_0 − K`,
for a constant `K`. So if `p < 2^{−K}` (the threshold), then `L_k ≥ 2^k (L_0 − K)`. The suppression
is doubly exponential, and `k = log₂ log n + O(1)` levels give per-location logical failure
`n^{−ω(1)}`. That is enough for the `poly(n)` logical locations of a `QNC¹` circuit.

**What a full proof must check.** Each is an adaptation of standard machinery; I did not write it
out.
1. **Extended rectangles of window length `m_k`.** The ExRec notion and the "good ExRec implies
   correct" lemma must be adapted (Aliferis–Gottesman–Preskill). The point is that one fault in
   the light cone leaves at most one faulty sub-block per block when errors propagate through
   `m_k` transversal Clifford layers. Transversal gates do not spread an error within a block, so
   this holds for Clifford windows.
2. **Non-Clifford gates inside a window.** Teleported gates with coherent corrections spread errors
   like Cliffords plus a constant-size gadget. A correction at the gadget's boundary may be needed,
   which changes `r` by a constant.
3. **Nesting of the schedules.** Level-`(k−1)` windows must align with level-`k` windows. Take
   `m_k` a multiple of `m_{k−1}`, e.g. `m_k = k!`-like products, or `k²` rounded up to a multiple.
   The product `Π(1 + r/m_k)` still converges.
4. **Ancilla factories.** Their verification and coherent decoding must succeed with probability
   `1 − O(p_{k−1}²)` at level `k`, and their storage time is protected.
5. **Coherent decoding.** It is a constant-size reversible circuit at each level, so no `O(k)`
   classical decoding latency appears on the data path. This is the difference from Pauli-frame
   schemes.

If the lemma holds, Proposition (a) applies with `λ = O(1)` and polylog size overhead, so
**`NoisyP = QNC¹`** for local stochastic (e.g. depolarizing) noise below a constant threshold.

## 5. The opposite direction (upper bounds below `QNC¹`)

Nothing found. ABIN's entropy bound is tight up to the depth overhead (§3). A class strictly
below `QNC¹` would require proving that **no** measurement-free scheme has constant depth overhead.
That would contradict §4 if §4 is correct. I do not believe an upper bound strictly below `QNC¹`
holds for stochastic noise.

## 6. Novelty and status

* **Not new:** ABIN's two bounds; Ben-Or–Gottesman–Hassidim; Anshu et al.'s `QNC⁰_f` result; and
  Gottesman's remark that concatenation can have constant time overhead with measurements and
  classical processing.
* **New as far as I found:**
  - the explicit equivalence of §3, which ABIN may have implied in their question about a constant
    blow-up in depth;
  - the sparse, measurement-free correction schedule of §4 with the `k²` window and its
    light-cone recursion.

  I found no measurement-free constant-depth-overhead scheme on arXiv. The search was not
  exhaustive, and the idea is simple enough that it may exist under another name.
* **Proved:** §3 (given ABIN's theorems).
* **Not proved:** the lemma of §4, which needs an AGP-level fault-path analysis with long windows.
  *Superseded:* the lemma fails as sketched (`sparse_ec_window_lemma.md`); "yes, `NoisyP = QNC¹`"
  is no longer a well-supported conjecture but an open question, and Aharonov–Ben-Or conjecture
  the opposite.
* **Lean:** not recommended now. ABIN's entropy upper bound would be the natural first target
  (noted in `old_ftqc_open_questions.md`).
