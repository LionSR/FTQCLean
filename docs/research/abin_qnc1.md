# Noisy quantum circuits without fresh qubits: exactly QNC¹?

Task: the open question of Aharonov–Ben-Or–Impagliazzo–Nisan (ABIN), quant-ph/9611028 (v1,
read from the arXiv HTML; the PDF text did not extract), §7. Status: paper note, no Lean yet.

## 1. Source

**Model** (ABIN §1, §4.2, §6):
- **Inputs.** All inputs are present at time 0. The paper says "all the inputs to the circuit are
  present in time 0"; no fresh bits or qubits are allowed later.
- **Noise.** Noise acts on wires, idle ones included. Classically, "each wire is flipped with
  probability p each time step". Quantumly, "a qubit is damaged with probability 1/2>p>0 each
  time step"; in §6 the damaged qubit is replaced by the maximally mixed state, i.e. depolarizing
  noise, which is unital.
- **Gates and output.** Quantum gates are unitaries; the output is a basis measurement of the
  first output qubit, with no classical post-processing.
- **Worthless.** A circuit is *worthless* if on every input the first output bit takes each value
  with probability at least 49/100 (Def. 3).

**Results:**
- Thm 1 (classical simulation): size `s`, depth `d` becomes noisy reversible with size
  `O(s·2^{O(d)})` and depth `O(d)`, using majority trees of `3^d` copies.
- Thm 2 (classical lower bound): "For any noisy reversible circuit of size s and depth d which is
  not worthless, s=2^{Ω(d)}." The key step is Lemma 1: `I(Y) ≤ (1−2p)² I(X)` with
  `I = n − H` (Shannon).
- Cor 1: polynomial-size noisy reversible circuits are exactly non-uniform NC¹.
- Thm 3 (quantum lower bound): the same statement, `s = 2^{Ω(d)}`. The key step is Lemma 8:
  `I(σ) ≤ (1−p) I(ρ)` with `I = n − S` (von Neumann).
- Thm 4 (quantum simulation): size `O(s·polylog s)·2^{O(d·polylog d)}`, depth `O(d·polylog d)`,
  built on Aharonov–Ben-Or concatenation.
- Cor 2: polynomial-size noisy quantum circuits are no stronger than QNC¹, and quasi-polynomial
  ones compute all of QNC¹.
- Abstract: "Making these bounds tight is left open in the quantum case."

**Question** (§7): "We have shown that the power of noisy reversible circuit is as the complexity
class NC^1. Is the power of noisy quantum circuit exactly that of the quantum analog complexity
class, QNC^1? Making the lower bound tight connects to the following open question: Can noisy
quantum circuits be made noise resistance with only a constant blow-up in depth?"

ABIN's "lower bound" is a size lower bound (Thms 2, 3), which gives the class *upper* bound below.

## 2. Precise statements

Let `Noisy[s(n)]` be the functions computed with bounded error (not worthless; any constant
advantage can be amplified) by noisy quantum circuits of size `s(n)` in ABIN's model, with
non-uniform families. Let QNC¹ be poly-size, `O(log n)`-depth, bounded-fan-in quantum circuits
with |0⟩ ancillas and bounded error.

- **(U) Upper bound, `Noisy[poly] ⊆ QNC¹`: known.** By Thm 3 a useful circuit has depth
  `O(log n)`. Depolarizing noise is a random Pauli, which a noiseless circuit simulates with
  maximally mixed ancillas (H plus CNOT from |0⟩). The same holds for every weak Pauli/unital
  channel (Ben-Or–Gottesman–Hassidim arXiv:1301.1995, Thm 1.1(1), whose upper bound is ABIN's
  Lemma 8). It fails for non-unital noise (BGH Thm 6.1; Shtanko–Sharma arXiv:2411.04819):
  amplitude damping cools ancillas, and computation lasts exponentially long.
- **(L) Lower bound, `QNC¹ ⊆ Noisy[poly]`: OPEN.** No paper found claims it. The searches ran
  through the arXiv API (full record) for "QNC1", "fresh qubits", "without reset" and "noisy
  reversible".
- **Known lower bounds:**
  - `QNC¹ ⊆ Noisy[n^{polylog n}]` (ABIN Thm 4).
  - `QNC⁰_f ⊆ Noisy[poly]`, at depth `O(log n)` (Anshu–Chen–Liu–Nguyen–Pattison
    arXiv:2612.27326, Thm 1.1). Factoring follows.

  Their engine is Thm 1.3/4.9: width `W·polylog`, depth `D·polyloglog(WD/ε) + O(log(WD/ε))`,
  with only mid-circuit initializations. Each initialization at time `t` comes from ABIN's
  majority-tree gadget (their Lemma 5.1: depth `t`, width `2^{O(t)}`).

**The entropy budget forces the gadget cost.** By Lemma 8 the information `n − S` of the whole
`N`-qubit register shrinks by a factor `(1−p)` per step. A clean qubit at time `t` therefore
needs `N ≥ (1−p)^{−t}·Ω(1)`. Hence a simulation of total depth `D'` costs size `2^{Θ(D')}`, and

  `QNC¹ ⊆ Noisy[poly]` ⟺ (essentially) every depth-`c log n` circuit has a fault-tolerant
  simulation of depth `O(log n)` that uses only mid-circuit |0⟩ initializations, no
  measurements and no classical side-processing (constant depth blow-up on log-depth
  circuits).

The direction ⟸ is ABIN's gadget. The direction ⟹ is the same statement read backwards, with
the noisy circuit as the simulation.

## 3. A new angle: an improved lower bound (inference, to be checked)

Combine Anshu et al. Thm 1.3 (Thm 4.9) with the gadget, applied to a QNC¹ circuit of depth
`D = c log n` and error `ε = 1/poly(n)`:
- the simulation depth is `D' = c log n · polyloglog n + O(log n)`;
- every delayed initialization costs width `2^{O(D')} = n^{O(c·polyloglog n)}`;
- the final classical decoder (their Lemma 4.1, depth `O(log n_L)` with `n_L = O(log n)`) can
  run coherently as a noisy reversible circuit of size `2^{O(log log n)}` (ABIN Thm 1 on basis
  states, where depolarizing acts as bit flips), so it fits ABIN's single-output-bit model.

**Claim (not in the literature as far as found):**
`QNC¹ ⊆ Noisy[n^{O(polyloglog n)}]`. This improves ABIN's `n^{polylog n}`. It is a corollary of a
Dec 2026 preprint and must be checked against Anshu et al.'s fault model (locally stochastic) and
the internalized decoder. It does **not** settle (L): polynomial size still needs a constant depth
blow-up per logical layer. Their layer cost `τ = polylog n_L` comes from gate teleportation and
error correction on blocks of length `n_L = O(log n)`.

**What would settle (L):** a logical gate set for Clifford+CCZ with constant-depth gadgets on a
code family of length `O(log n)`, together with constant-depth error suppression that keeps
errors below the decoding radius for `O(log n)` layers. Lemma 4.1(2), the `O(1)`-depth error
suppressor of the good qLTC, already gives the memory part. The missing piece is constant-depth
universal logical gates (or constant-depth magic-state consumption) without measurement.
Transversal Clifford+CCZ on a good code with constant-depth EC would do. No such family is known
to me.

**No-go angles checked:**
- Clifford-only targets do not help: Nelson–Rajakumar–Gullans arXiv:2510.08451 show noisy
  Clifford circuits lose their input exponentially fast.
- Skipping error correction does not help: errors accumulate as `p·c log n` per qubit.

## 4. Lean outlook (line estimates)

| Target | Status | Estimate |
|---|---|---|
| ABIN Lemma 1 + Thm 2 (classical: `I(Y) ≤ (1−2p)² I(X)`, size `2^{Ω(d)}`) | known; would formalize Cor 1 ⊆ direction | 800–1200 lines |
| ABIN Lemma 8 + Thm 3 (quantum: `n − S` contracts by `(1−p)`; useful depth `O(log s)`) | known; the upper bound (U) | 1500–2500 lines, using QICLean entropy (concavity, relative entropy) |
| ABIN Thm 1 (classical `3^d` majority simulation) | known | 600–900 lines |
| The `n^{polyloglog}` lower bound of §3 | new corollary, not formalizable soon | ≫ 10⁴ lines (all of Anshu et al.) |
| Settling (L) | open | — |

**Recommendation.** Formalize (U) in the classical form first: Lemma 1 plus Thm 2 plus Thm 1
give `Noisy-reversible[poly] = NC¹`, ABIN Cor 1. This is a complete, known equivalence. Then do
the quantum Lemma 8 for (U). For research, the §3 corollary should be checked carefully on paper
before it is claimed anywhere.

## Sources

Verified from the source unless marked:
- ABIN quant-ph/9611028 (full text, HTML v1).
- BGH arXiv:1301.1995 (full text).
- Anshu et al. arXiv:2612.27326 (intro, §4.9, §5 read).
- Shtanko–Sharma arXiv:2411.04819 (full text).
- From abstracts only: Razborov quant-ph/0310136; Kempe–Regev–Unger–de Wolf 0802.1464;
  Fawzi–Müller-Hermes–Shayeghi 2202.00119; Mele et al. 2403.13927; Schuster–Yin–Gao–Yao
  2407.12768; Nelson–Rajakumar–(Yin–Zhang–)Gullans 2510.07512, 2510.08451, 2610.00548.
