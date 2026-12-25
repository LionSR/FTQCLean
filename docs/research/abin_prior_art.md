# Prior art for `abin_noisy_qnc1.md`: constant depth overhead without measurements

Date: 2026-12-25.

**Method.** I searched independently first (web search, arXiv abstracts and HTML), then read
`abin_noisy_qnc1.md` §§2–4. The ABIN, Aharonov–Ben-Or and Gottesman quotes are verbatim from the
arXiv PDFs (`pdftotext`). The quotes from Anshu et al. come from a fetch agent: the abstract and
§1.1 are verbatim, and the rest is from a summary, as marked.

## 1. The question, verbatim

**ABIN, arXiv:quant-ph/9611028v1.**
- §7, "Open Question": "We have shown that the power of noisy reversible circuit is as the
  complexity class NC¹. Is the power of noisy quantum circuit exactly that of the quantum analog
  complexity class, QNC¹? Making the lower bound tight connects to the following open question:
  Can noisy quantum circuits be made noise resistance with only a constant blow-up in depth?"
- Already in §1, after Corollary 2: "The reason for the fact that in the quantum case the bounds
  are not tight, is due to the fact that not as in classical circuits[13], it is yet unknown if
  quantum noise resistance can be achieved with constant blow-up in the depth."
- The proof of their Theorem 4 provides fresh qubits from qubits initialized at time 0, by the
  majority tree `A_t` (`3^t` qubits, depth `t`). This is what turns a scheme with fresh qubits
  into one without.

**Aharonov–Ben-Or, arXiv:quant-ph/9906129.** In the concluding discussion they write: "Our scheme
requires a polylogarithmic blow-up in the depth of the circuit. It might be possible to use a
quantum analogue of multi linear codes[67], to reduce the multiplicative factor of O(log(n)) to a
factor of O(log(log(n)). An open question is whether it is possible to reduce the time cost to a
constant, as in the classical case. **We conjecture that the answer is negative.**"

Their model is exactly the note's "measurement-free with fresh qubits": noisy gates, qubits
initialized at any time, and no measurement until the end.

## 2. Later work

* **Gottesman, arXiv:1310.2984v3, §8 ("Depth of the Fault-Tolerant Circuits").**
  - "the time overhead can also be made quite small. It can be brought down to a constant … Fault
    tolerance with concatenated codes is usually treated in a strictly self-similar way, with a
    level i error correction injected after each level i + 1 gate, for all i."
  - "the measurements used in Steane and Knill error correction give us the error syndrome for all
    levels simultaneously."
  - "the time overhead for concatenated codes can be brought down to just a constant factor 4."
  - "The classical computation required can also be brought into constant depth per level of
    concatenation, i.e., O(log log f(k)/ε) at each logical time step."
  - The model, §2 item 7: "Fast and reliable classical computation … with no error and in zero
    time."
  - So: measurements, free classical decoding, and abandoning the strictly self-similar schedule.
    It is not measurement-free. Done coherently, its decoding costs `O(log log)` depth per
    logical step.
* **Anshu, Chen, Liu, Nguyen, Pattison, arXiv:2612.27326 (16 December 2026).**
  - The model is ABIN's: "cannot bring in fresh qubits during the computation"; "does not allow
    mid-circuit qubit initializations, measurements, or classical computation and feedback".
  - "QNC⁰_f … can be efficiently simulated by a noisy quantum circuit on poly(n) qubits with depth
    O(log n)".
  - General circuits: depth `D·polyloglog(WD) + O(log WD)`. The Figure 1 caption reads "every
    logical step costs polyloglogN depth overhead" and "standard schemes based on concatenated
    codes incur polylogN depth overhead".
  - They describe this as "resolving an open question of Aharonov and Ben-Or". From the context,
    and the summary of their §1.2, this is the polylog-to-polyloglog improvement suggested by
    Aharonov–Ben-Or's remark on multilinear codes, **not** a constant overhead.
  - In the parts read, the method is quantum LTC blocks and factories, with ordinary error
    correction at every level. No sparse schedule across levels was seen; the unread parts were
    not checked.
* **Ben-Or–Gottesman–Hassidim, arXiv:1301.1995.** Without fresh qubits:
  - "computation is only possible for a logarithmic time" under depolarizing noise;
  - polynomial time under dephasing;
  - exponential time under amplitude damping.

  This is about the noise type, not about depth overhead.
* **Mele et al., 2403.13927 (Nature Physics 2026), and related work.** Noise-induced shallow
  effective depth for typical circuits and expectation values. This is average-case, not ABIN's
  worst-case class.
* **Measurement-free error correction with fresh qubits.** Heußen–Locher–Müller 2307.13296,
  Veroni–Müller–Giudice 2404.11663, Veroni–Paler 2412.15187 and Butt et al. 2410.13568. These are
  practical cycles and concatenation blueprints. None claims a constant depth overhead.
* **Overhead results with measurements.**
  - Yamasaki–Koashi 2207.08826: quasi-polylog time, constant space.
  - Nguyen–Pattison 2411.03632: log time, constant space.
  - Tamiya et al. 2411.03683: polylog time.
  - arXiv:2608.26272 ("cannot be achieved with constant spacetime overhead"): I did not check its
    content. Its title concerns constant spacetime overhead, both together, while the note's
    scheme has polylog space, so it may not apply.

**I found no scheme with constant depth overhead and no measurements, and no sparse or periodic
error-correction schedule across concatenation levels.** The closest prior idea is Gottesman's
remark that the strictly self-similar schedule is unnecessary. The search was web plus arXiv,
time-boxed, and not exhaustive.

## 3. Comparison with the note

**§2 (what is known).** It is accurate, with three omissions and one imprecision.
1. **Aharonov–Ben-Or's conjecture is missing.** In exactly the note's model they conjecture that
   a constant time overhead is impossible. If §4 is right, it **refutes a published conjecture**.
   The note should say this prominently. It raises the bar for §4's lemma.
2. **ABIN state the link verbatim.** The note says it could not read ABIN's sentence. The two
   quotes in §1 above show that ABIN themselves tie tightness of their bounds to a constant
   blow-up in depth.
3. **Anshu et al. claim to resolve an Aharonov–Ben-Or open question.** It is the polyloglog
   question, not the constant one. The note should cite this and state that their overhead is
   polyloglog per logical step, which it does correctly.
4. **Gottesman's mechanism.** It is not only "measurements, instantaneous classical decoding and
   Pauli frames". It is also the **non-self-similar schedule**, with all-level syndromes from one
   Steane or Knill measurement. That is the nearest relative of §4's idea. The note's real
   difference is that §4 amortizes the coherent decoding. In a measurement-free version,
   Gottesman's `O(log log)` per-step decoding depth would remain, while §4 pays level-`k`
   decoding only once per `k²` steps.

**§3 (the reduction).**
- (a) is ABIN's own argument: their Theorem 4 proof plus the §1 remark above. It is correct, but
  not new beyond making the constant-overhead case explicit.
- (b) follows at once from ABIN's Theorem 3. The statement "the depth overhead on log-depth
  circuits is `O(1)`" is right as stated: constant overhead on `Θ(log n)`-depth circuits, not on
  all circuits.
- The note's §6 already says that §3 "may" be implied by ABIN. With the quotes, it is.

**§4 (the scheme), novelty.** I found no prior statement of a measurement-free concatenated scheme
that runs level-`k` error correction only every `m_k` steps, with `Σ 1/m_k < ∞`, to get a constant
depth overhead. It appears new.

It contradicts the Aharonov–Ben-Or conjecture, so it needs a complete fault-path analysis before it
is claimed. The note lists the five points that analysis must check. To these I would add one: the
coherent decoding at level `k` uses level-`(k−1)` Toffolis by teleportation. Their own coherent
corrections must not reintroduce a per-step cost that grows with `k`.

## 4. Summary for the coordinator

- **Question.** It is verbatim in ABIN §7 and §1, and Aharonov–Ben-Or conjecture "negative" for
  constant time overhead.
- **State of the art.** Anshu et al. (2612.27326), polyloglog depth overhead without fresh qubits
  or measurements. They present it as resolving an Aharonov–Ben-Or open question, but it is not a
  constant overhead.
- **Constant overhead** exists only with measurements and free classical computation (Gottesman,
  §8), through a non-self-similar schedule.
- **The note's §4 sparse schedule.** I found no prior art. If it is right, it settles ABIN's
  question positively and refutes Aharonov–Ben-Or's conjecture. It is not yet proved.
