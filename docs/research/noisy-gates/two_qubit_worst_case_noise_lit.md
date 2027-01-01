# Is the two-qubit analogue of BCLLSU's θ̃ known? (literature check)

**The question.** For two-qubit gates, consider the analogue of `θ̃` from Buhrman, Cleve, Laurent,
Linden, Schrijver and Unger (quant-ph/0604141v2, §5 "Worst case noise"):

`θ̃₂ = sup_{U ∈ SU(4)} p_U`,

where `p_U` is the least `p` such that `(1−p) U·U† + p E` is a mixture of two-qubit Clifford
unitaries, or of stabilizer operations, for some CPTP `E`. The depolarizing version, `θ̂₂`, is
the same with `E` the depolarizing channel.

**Method.** Search over about one hour, with full-text reads of the arXiv HTML. The quotes below
are verbatim from the fetched HTML. The fetch tool limited each quote to about 125 characters.
Items marked *(not fetched)* or *(summary only)* were not read verbatim.

## Answer

**No paper found states or computes `θ̃₂` or `θ̂₂` (a supremum over all two-qubit unitaries, with
target class Clifford mixtures or stabilizer operations).**
* The known two-qubit results concern other target classes: entanglement generation,
  bi-entangling / entanglement-breaking maps, or outputs independent of the input.
* Or they concern specific gates.
* The Clifford-mixture literature is single-qubit throughout.

## What each source says

### Buhrman et al., quant-ph/0604141v2 (read: v2 HTML, all but the appendix)

* **Definition, §5.** "`θ̃ = sup_{U∈SU(2)} p_U`, where `p_U` is the infimum of all p such that
  there is a completely positive trace-preserving 1-qubit quantum operation" (it continues: …
  "becomes a probabilistic mixture of Clifford operation").
* **Bounds.** "This implies 21%", with `½(1 − 1/√3) ≤ θ̃`. "Thus θ̃ ≤ (3/4) θ̂ ≈ 34%", and
  "Note that this is certainly not tight".
* **Their model is single-qubit.** "it permits arbitrary (noisy) two-qubit gates; whereas, our
  only two-qubit gates are (perfect) CNOT gates." (§1.1, comparing with Harrow–Nielsen).
* **Open question.** "We leave it as an interesting open question to determine the precise value
  of θ̂." Nothing about two qubits.

### Virmani, Huelga, Plenio, quant-ph/0408076 (PRA 71, 042328; read: v2 HTML through Eq. (16))

* **Two-qubit result, for CNOT only, and the target is not Clifford mixtures.** Abstract: "under
  depolarizing noise on the controlled-not gate, the previously known upper bound of 74% can be
  sharpened to around 67%."
* **The target class** is the "bi-entangling" machine: separable, separable+swap and
  entanglement-breaking operations and their convex hull, which is classically simulable. CNOT is
  itself Clifford, so this is a different question from `θ̃₂`.
* **On general gates**, §III: "In general such calculations are very difficult." CNOT is
  tractable because "a great deal of symmetry is present that enables the calculation to be
  performed exactly."
* **The noise model**, §III: `E' = (1−p)E + pN`, with N first "a general quantum operation",
  then specialized to depolarization or dephasing.
* *(Summary only, unverified.)* A footnote reportedly says that 3/4 noise takes any two-qubit
  unitary to an entanglement-breaking channel. This is the only "worst case over all two-qubit
  unitaries" statement found, and its target class is entanglement breaking, not Clifford
  mixtures.
* **Single-qubit Clifford-mixture results** (π/8 gate): "approximately 15%" for generic noise,
  "approximately 30%" for dephasing.

### Plenio, Virmani, arXiv:0810.4340 (NJP 12, 033012 (2010); read: v1 HTML)

* **Single-qubit non-Clifford resources only.** No two-qubit non-Clifford gate is analysed.
* **The worst-case number** is Table 1, "all gates | any | indep. depolarizing | 26.05%", from
  BCLLSU's single-qubit `θ̂`: "This upper bound applies regardless of the single qubit
  non-Clifford gates available".
* **Simultaneous (two-qubit) depolarizing noise is defined but not analysed.** "The calculations
  are more difficult because in that case the noise does not commute straightforwardly."
* **On decoder correlations**, this is "a multiqubit problem, rather than a simple geometrical
  problem on one or two qubits", left open (§IX).

### Reichardt, "Quantum universality by state distillation", arXiv:quant-ph/0608085v2 (QIC 9, 1030 (2009))

* Two-qubit **states**, not gates. Theorem 5 gives a two-qubit state that is "not a mixture of
  stabilizer states, but every two-to-one-qubit stabilizer reduction outputs a mixture of
  single-qubit stabilizer states."
* **The tight threshold is for the single-qubit π/8 gate.** Theorem 6 gives universality "if and
  only if p < (6−2√2)/7".
* **On two-qubit gates** he only cites Harrow–Nielsen and VHP: "they find that the CNOT is the
  most resilient two-qubit gate, but does not tolerate independent depolarizing noise higher than
  74%" and "(Virmani, Huelga and Plenio improve this to 2/3 …)".
* **Open question.** "If we do not assume perfect CNOT gates, then can we reduce the amount of
  error allowed on the single-qubit gate". Also (§8): "Are there two-qubit nonstabilizer states
  that cannot be distilled to a single-qubit nonstabilizer state?"

### Kempe, Regev, Unger, de Wolf, arXiv:0802.1464 (search summary only, not fetched)

* Unitary `k`-qubit gates with depolarizing noise of strength `p` on each input wire. Above about
  `1 − Θ(1/√k)` the output is nearly independent of the input.
* For `k = 2` the bound is reported as `p > 35.7%`, and `29.3%` if the only multi-qubit gate is
  CNOT.
* The target class is "useless output", not Clifford mixtures.

### Seddon, Campbell, arXiv:1901.03322v2 (Proc. R. Soc. A 475, 20190251; read: §§1–4 and App. C–E)

* **The closest modern quantity: channel robustness** `R*(E)`, Eq. (4). It is the minimum of
  `2p+1` over `(1+p)Λ₊ − pΛ₋ = E` with `Λ±` completely stabilizer-preserving.
* **Values for two-qubit diagonal gates** are numerical (Table 1: CZ, controlled-phase
  `diag(1,1,1,e^{iπ/2^t})`, random phase gates), with `R_Φ = C = R*` "up to the precision of the
  solver".
* **No maximum over two-qubit unitaries.** No noise threshold and no citation of BCLLSU in the
  part read.
* **Relation to `θ̃₂`.** The exact analogue needs a *generalized* channel robustness: `E`
  arbitrary CPTP in `Ad_U = (1+s)Φ_stab − sE`, so that `p_U = s/(1+s)`. Seddon–Campbell's `R*`
  restricts `Λ₋` to stabilizer-preserving maps, so it only gives an upper bound on `p_U`.

### Wang, Wilde, Su, arXiv:1903.04483v2 (NJP 21, 103002)

* Odd-dimensional qudits only: "Throughout this paper, a Hilbert space implicitly has an odd
  dimension". Not applicable to qubits.

### Not fetched, from memory (verify before citing)

* Harrow, Nielsen, "Robustness of quantum gates in the presence of noise", quant-ph/0301108
  (PRA 68, 012308): the 74% and 50% entanglement-generation bounds for two-qubit gates.
* Razborov, quant-ph/0310136: a 50% upper bound for circuits with two-qubit gates.

## Conclusion and what a result would need

* **Not found in the literature:** `θ̃₂` and `θ̂₂` for two-qubit unitaries, with target class
  Clifford unitaries or stabilizer operations.
* **The nearest results:**
  * Harrow–Nielsen and VHP: entanglement or bi-entangling targets, CNOT;
  * Kempe et al.: useless output;
  * Seddon–Campbell: channel robustness of specific diagonal two-qubit gates, numerical, with
    stabilizer-preserving negative parts.
* **A computation would be:**
  * the generalized channel robustness of `Ad_U` with respect to the convex hull of the
    11520 two-qubit Clifford unitaries modulo phase (or stabilizer-preserving maps);
  * maximized over `SU(4)`, using `U ∼ (C₁⊗C₂) U (C₃⊗C₄)` and the KAK form to reduce to
    three angles;
  * an SDP for fixed `U` (Choi matrices of dimension 16), plus a search over the 3-dimensional
    Weyl chamber.
* This looks feasible numerically. A proof of the maximizer, as in the one-qubit case, would need
  a certificate like the 288-cell argument, now in dimension 16.
