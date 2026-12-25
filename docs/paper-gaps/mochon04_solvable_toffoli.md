# Mochon 2004, §V.A: the solvable obstruction to a flux Toffoli gate is a prose argument

C. Mochon, *Anyon computers with smaller groups*, quant-ph/0306063, Phys. Rev. A 69, 032306
(2004), §V.A "Conjugations with multiple sources".

**What the paper says.** "In the rest of this section we shall prove that groups that are
solvable cannot produce a Toffoli gate, or equivalently universal classical computation, by
braiding magnetic charges." The argument is a few paragraphs around Eqs. (80)–(85); it is not a
numbered theorem, and the model is fixed only by the surrounding text: a qubit is a flux in
`{b, a b a⁻¹}`, the gate is conjugation of the target by a product of conjugates of the control
fluxes and fixed ancilla fluxes (Eq. (80)), and the Toffoli gate is such a product with value
`a^{kl}` (Eq. (81)).

**Gaps and precisions.**

* The Toffoli condition is imposed on the conjugating element itself (Eq. (81)), not on its
  action on the target. An element with the same action on `b` and `a b a⁻¹`, differing by an
  element of their centralizer, is not covered by the argument as written. (For the basis `(125)`,
  `(234)` of `A₅` that centralizer is trivial.)
* The step "fC(c, c) ∈ [N, N] for every normal `N` containing `c`" is stated without proof; it
  follows from the fact that conjugates of elements of `N` commute modulo `[N, N]`. The
  formalization proves the equivalent identity `f(c b, c b) f(b, b)⁻¹ ≡ f(c b, b) f(b, b)⁻¹ ·
  f(b, c b) f(b, b)⁻¹ (mod [N, N])` by induction on the product.
* The extension to targets used as sources ("even if we had used the target as a source of
  conjugations as well") is a remark; it is not formalized.

**Formalized.** `FTQCLean/Quantum/FluxToffoli.lean`, `FluxToffoli.no_toffoli_of_solvable`, for
two controls, with products that may also contain the inverses of the control fluxes (a class
that contains Eq. (80)). `FluxToffoli.a5_toffoli` certifies a Toffoli gate in `A₅` with the
basis of Ogburn–Preskill (quant-ph/9712048, §7.4) by a sequence of 35 pull-throughs, longer than
their 16, which are not written out there.

**Consequence for the Ogburn–Preskill conjecture.** In this model (flux qubits of one conjugacy
class, braiding only, ancilla fluxes), nonsolvability is necessary (Mochon 2004) and sufficient
(Mochon, quant-ph/0206128) for a Toffoli gate. Kuperberg and Samperton (arXiv:1707.03811) treat a
broader setting (invariants of links and 3-manifolds); the question they call open there is a
different one.
