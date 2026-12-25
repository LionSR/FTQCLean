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

## 3. Theorem: `QNC¹ ⊆ Noisy[n^{O(polyloglog n)}]` (complete proof of the bound ABIN's Thm 4 formula states)

**How this compares with ABIN.** At `d = c log n`, ABIN's *printed* Thm 4 bound
`2^{O(d·polylog d)}` is already `n^{O(polyloglog n)}`. So Theorem 3.1 below does not improve
on the printed formula. The printed formula, however, understates what their proof gives.
- The proof uses Aharonov–Ben-Or's concatenation (quant-ph/9906129, Lemma 11), with
  `r = O(log log(v/ε))` levels, where `v` is the number of *locations*. This was pointed out by
  the referee of this note; Lemma 11 was not checked here.
- So the depth blow-up is `polylog(v) = polylog n`, not `polylog d`. The bound that ABIN's
  proof supports is `n^{polylog n}`, which is ABIN's own word "quasi-polynomial" in Cor 2.

Theorem 3.1 therefore gives the first complete proof of the bound that ABIN's printed Thm 4
formula states at `d = O(log n)`. The misprinted formula is recorded as a paper gap (§3.5). It
should not be called an improvement of ABIN's bound without this qualification.

This section combines Anshu–Chen–Liu–Nguyen–Pattison (ACLNP), arXiv:2612.27326, with ABIN's
gadgets. No statement of this form appears in either paper. ACLNP do not mention QNC¹; their
Theorem 1.1 concerns QNC⁰_f. All quotes are verbatim from the text extracted from the ACLNP PDF
(`pdftotext`). Mathematical symbols may be rendered slightly differently.

### 3.1 The model (ABIN), made precise

ABIN's text (§1, "Noisy Quantum Circuits"):

> "We assume that each wire (qubit) allows an adversary to control its "value" with probability
> p, each "time unit". … An arbitrary operation on the "controlled" qubit and the state of the
> environment, represented by m qubits in some arbitrary state, is applied, after which the
> state of the environment is averaged upon … This type of damage on a qubit occurs with
> probability p each time step for each qubit. The computation is composed alternately of noise
> steps and computation steps."

The rest of the model:
- Wires are noisy per time unit, idle wires included (§1, "Noisy Circuits").
- All inputs are present at time 0: "the inputs to the circuit can be connected at an arbitrary
  "level" … as opposed to only at "time 0"" is listed as a variant that makes the model as strong
  as ordinary circuits.
- The initial state is the basis state of the input. The output is a measurement of the first
  qubit.
- *Worthless* (Def. 3): "if on every fixed input, its first output bit takes both values (0 and
  1) with probability of at least 49/100 each".
- The gates come from "some fixed set of gates … finite and "universal"", with no fan-out.

**Model `NoisyQ_p` used here:**
- **Gates and qubits.** The gates are `H, S, CNOT, CCZ`, all noiseless. The number of qubits `N`
  is fixed, and all qubits are present from time 0.
- **Time.** The circuit alternates noise steps with computation steps (layers of gates on
  disjoint qubits). An idle qubit is simply not acted on, but it still undergoes every noise
  step.
- **Noise step.** Each qubit independently is *damaged* with probability `p`. Conditioned on the
  damaged set `S_t`, an arbitrary CPTP map acts on the qubits of `S_t`, possibly correlated
  among them. The map is Markovian: ABIN trace the environment out after each step.
  Non-Markovian adversaries are not covered.
- **Damage is per qubit in ABIN.** ABIN apply the damage operation to each damaged qubit with
  its environment. The model here allows a correlated CPTP map on the whole damaged set, which
  is a superset of ABIN's noise. For a simulation result this only makes the theorem stronger.
- **Input convention.** The input `x ∈ {0,1}^n` is supplied at time 0 as `r(n)` copies of each
  bit, `|x_1^{r} … x_n^{r} 0 … 0⟩`, and `r(n)` counts toward the size.
- **Output.** The output is a computational-basis measurement of a designated qubit after the
  last noise step.
- **Size** is the number of qubits times the depth.

The input convention needs comment. With a single copy of each input bit, every bit is damaged
with probability `p` before any gate acts. The input then reaches the circuit with independent
constant-probability corruptions, and for example the parity of `n` bits has advantage
`(1−2p')^n → 0`. Under the literal Def. 2 (`F(x0…0)`), no polynomial-size noisy circuit computes
parity, although parity is in NC¹. ABIN's proof of Thm 1 does "replace each bit in R by 3^d
bits", input bits included, so their Cor 1 needs this convention. It is recorded as a paper gap
below.

`Noisy_p[s(n)]` is the set of `f : {0,1}^n → {0,1}` such that some family of size `s(n)` outputs
`f(x)` with probability at least `2/3` for every `x`.

**QNC¹** (Moore–Nilsson) consists of uniform or non-uniform families over `{H, S, CNOT, CCZ}`
with:
- width `W = poly(n)` and depth `D ≤ c log n`;
- input `|x 0…0⟩` and output given by measuring one qubit;
- error at most `1/3`.

`{H, S, CNOT, CCZ}` is a finite universal set. Other finite gate sets cost a constant factor in
depth, or use ACLNP Lemma 5.4 for arbitrary single-qubit gates (depth `polyloglog`), which does
not change the result.

**Theorem 3.1** (new). There is a constant `p₀ > 0` such that for every `p ≤ p₀`:

> `QNC¹ ⊆ Noisy_p[n^{O(polyloglog n)}]`.

More precisely, a QNC¹ family of width `W` and depth `D = c log n` is simulated in `NoisyQ_p`
with error at most `1/3 + 1/50`, depth `D·polyloglog n + O(log n)` and size
`n^{O(c·polyloglog n)}`. The general form, for any depth `D ≤ poly(W)`, is size
`2^{O(D·polyloglog(WD) + log(WD))}`. ABIN's printed Thm 4 has `2^{O(D·polylog D)}`; their proof
supports `2^{O(D·polylog(WD))}`, see the comparison at the top of this section.

Error at most `0.36` is not worthless. Amplification to `1/3` runs a constant number of parallel
copies up to the repetition-coded outputs of (S4), then ACLNP Prop. 3.11 with `f = MAJ` (robust
by their Def. 3.10 example), then EJECT (Lemma 3.6).

### 3.2 Imported results (verbatim) and hypothesis check

**(I1) ACLNP Theorem 4.9** ("Low-depth fault tolerance"):

> "There is a constant ϵ∗ > 0 such that, for every ϵL ∈ (0, 1) and classical-input/classical-output
> Clifford+CCZ circuit C of width W and depth D, there is an efficiently constructible static
> circuit C̃ with W̃ ≤ W polylog(WD/ϵL) + (WD/ϵL)^{o(1)}, D̃ ≤ D · polyloglog(WD/ϵL) + O(log(WD/ϵL)).
> For arbitrary ϵ-locally stochastic physical faults with ϵ < ϵ∗, its decoded output distribution
> is ϵL-close in total variation distance to that of C. The circuit permits no mid-circuit
> measurements or noiseless classical computation."

The circuit model (Def. 2.5):

> "A static quantum circuit has a fixed sequence of bounded-arity gates from a discrete gate set
> G, together with INIT (preparation of |0⟩). We may take G to be one- and two-qubit Clifford
> gates and CCZ. … The circuit has no auxiliary classical control and permits measurements only at
> the end of the computation. The connectivity of the circuit is unrestricted, and idle live
> qubits undergo identity gates. Initialization after the first layer is mid-circuit
> initialization."

The noise model (Def. 2.9):

> "For a circuit with location set L, a random physical fault f is ϵ-locally stochastic if
> Pr(S ⊆ supp f) ≤ ϵ^{|S|} (S ⊆ L) … Conditional on the fault support, the CPTP errors can be
> arbitrary, including correlations between faulty locations in a layer."

From the proof of Thm 4.9: "For a fixed classical input, we include the Pauli X gates preparing
it from |0^W⟩ in C. At the end we measure each output block in the computational basis. Given the
measured word v, we apply the log-depth decoder of Lemma 4.1 to H_Z v to obtain the X correction
f_X and return f(v) = ⟨ℓ, v + f_X⟩ mod 2".

*Hypothesis check of (I1) against `NoisyQ_p`:*

- **Measurement.** There are no mid-circuit measurements and no feed-forward, but the output
  blocks are measured at the end and decoded by a noiseless classical decoder. ABIN have no
  classical post-processing. **Replaced by in-circuit decoding: step (S4).**
- **Fresh qubits.** INIT is used mid-circuit. **Replaced by (I2): step (S3).**
- **Hardwired input.** The input is prepared by Pauli X gates that depend on `x`, whereas ABIN
  supply it as a state. **Replaced: step (S2).**
- **Noise.** ABIN noise is `3p`-locally stochastic on the location set of `C̃`:
  - A location is a gate or an idle identity gate on at most 3 qubits in one layer. ACLNP's
    fault `f_t` after layer `t` is ABIN's noise step after computation step `t`.
  - Location `(t,q)` is faulty iff some qubit of `q` is damaged in noise step `t`, which has
    probability at most `3p`.
  - Different locations in one layer act on disjoint qubits, and damage is independent across
    qubits and steps. Hence `Pr(S ⊆ supp f) ≤ (3p)^{|S|}`.
  - Conditional on the damaged set the maps are arbitrary CPTP, possibly correlated within a
    step. That is exactly ACLNP's "conditional on the fault support … arbitrary".
  - The noise step before the first layer is a fault on the time-0 INIT locations. The noise
    step before the final measurement is a fault on the measurement locations.
  - ABIN's gates are noiseless, which is a special case.
  - Hence (I1) applies for `3p < ϵ∗`.
- **Gates.** `C̃` uses one- and two-qubit Clifford gates and CCZ (Def. 2.5). Each is a constant
  product of `H, S, CNOT, CCZ`. ACLNP: "Each physical gate can be implemented by O(1) one- and
  two-qubit gates … increases the local stochastic error rate by at most a constant factor."

**(I2) ACLNP Lemma 5.1** ("Delayed initialization gadget"), adapted from ABIN:

> "There are constants c_init ≥ 1 and ϵ∗,init > 0 such that for every integer t > 0 there is a
> static gadget Gad_t with the following properties. • It has depth t, width 2^{O(t)}. • It takes
> no input and returns one unencoded qubit at time t. After initializing all qubits to |0⟩ at
> time zero, it uses only Clifford+CCZ gates (and discards). • It is (INIT, F_t)-fault-tolerant,
> with exact output |0⟩⟨0| for every physical fault with F_t avoiding support. Its bad family
> satisfies W(F_t; x) ≤ c_init x (0 ≤ x ≤ ϵ∗,init)."

The construction: 3^j time-0 qubits, j = ⌊t/5⌋ levels of `M : (a,b,c) ↦ (MAJ(a,b,c), a⊕b, a⊕c)`.

*Check:*
- It uses only time-0 qubits, Clifford+CCZ, and "discards". In `NoisyQ_p` a discarded qubit stays
  idle and is never measured, which is allowed.
- No measurement.
- Its noise model is the same locally stochastic one.

**(I2′) Delayed bit `Gad_t^{(b)}`** (new, a trivial variant). Start the same tree from `3^j` copies
of a classical bit `b`, which are input wires under the input convention. The proof of Lemma 5.1
goes through verbatim with `0` replaced by `b`. It uses only `MAJ(b,b,c) = b` ("Since MAJ(0,0,c) =
0 in any ordering, the first output of M is again |0⟩⟨0| for any operator on the remaining
input") and the same weight enumerator. So under an `F_t`-avoiding fault the output is exactly
`|b⟩⟨b|`, and `W(F_t; x) ≤ c_init x`.

**(I3) ACLNP Proposition 3.11** ("Computing a robust function from promised inputs"):

> "Let f : {0,1}^n → {0,1} be δ-robust with respect to S0, S1, where δ > 0 is constant, and have a
> Boolean circuit of polynomial size and depth at most d. For all sufficiently large n, there is a
> Boolean circuit of depth O(d + log n), width poly(n, d), satisfying: • it has n bare input bits
> v, promised to satisfy d_H(v, s) ≤ δn/2 for some u ∈ {0,1} and s ∈ S_u, and one output block of
> type (C_n, B^C_{t/10}), intended to encode u = f(s). • there is a bad set family F^C_rob and some
> constant ϵ∗ > 0 for which W(F^C_rob; x) ≤ 2^{−Ω(n)} (0 ≤ x ≤ ϵ∗), • Subject to an
> F^C_rob-avoiding fault, the output differs from f(s)^n on at most tn/10 coordinates."

Robustness (Def. 3.10): "f(w) = u if s ∈ S_u and d_H(w, s) ≤ δn". ACLNP note: "Further use cases
include decoding logical values from a CSS codeword string in Section 4."

**(I4) ACLNP Lemma 3.6** ("Repetition code ejection gadget"):

> "There are constants ϵ^C∗,EJECT, c^C_EJECT > 0 and a gadget EJECT^C of depth O(log n) and width
> O(n) such that: • Its input code type is (C_n, B^C_{t/10}) and its output code type is
> (C_1, B^C_0). • It is (Id, F^C_EJECT)-classically-fault-tolerant, with W(F^C_EJECT; x) ≤
> c^C_EJECT x (0 ≤ x ≤ ϵ^C∗,EJECT)."

*Check of (I3) and (I4):*
- Their §3 model is "Boolean circuits … Id, Toffoli, INIT … no noiseless classical processing",
  with faults "restricted to classical bit-flip errors".
- They embed these gadgets in quantum circuits in §4.2: "As we will use the classical
  fault-tolerant gadgets from Section 3 that only tolerates Pauli X errors, we will call a
  register B-classically-deviated…". They use (I3) exactly for in-circuit logical readout: "The
  auxiliary classical computation within them computes the logical value on destructive readout
  of quantum code states. This is precisely the setting of robust functions on promised input of
  Proposition 3.11."
- The embedding argument is ACLNP Lemma 2.18 ("it suffices to check the output" on Pauli
  faults). Under Pauli faults, X and Y flip bits. Z faults commute with the final Z-basis
  measurement up to phases, and Toffoli/CNOT/Id map Z-type operators to diagonal operators, which
  leave every computational-basis outcome unchanged.
- The INIT used inside (I3) and (I4) is mid-circuit. It is replaced by `Gad_t` as in (S3).

**(I5) ACLNP Lemma 4.1(1)**: "An O(log n)-depth algorithm computes a correction f_P such that
|e_P + f_P|_R = 0", for errors with `|e_P|_R ≤ δn`. Together with `⟨ℓ,·⟩ mod 2` this is a
Boolean circuit of depth `O(log n_L)` and size `poly(n_L)` computing the logical value. It is
`δ'`-robust for the sets `S_u` = {codewords with logical value `u`}, with `δ' > 0` from the
decoding radius. This is the use ACLNP make of it in Thm 4.9.

**(I6) ABIN Thm 1** is not needed: (I3)+(I4) replace it inside the quantum circuit.

### 3.3 Proof of Theorem 3.1

Let `C` be the QNC¹ circuit: width `W = poly(n)`, depth `D = c log n`, output qubit `o`. Write
`C_0` for `C` preceded by an input layer `X^{x}` on the input qubits; `C_0` is a
classical-input/classical-output Clifford+CCZ circuit.

**(S1) Compile.**
- Apply (I1) to `C_0` with `ϵ_L = 1/100`. This gives `C̃`, width `W̃ = poly(n)`, and
  `D̃ ≤ c log n·polyloglog(n) + O(log n)`.
- The code length is `n_L = Θ(log(WD/ϵ_L)) = Θ(log n)` (ACLNP: "Choose n_L = Θ(log n)" in Thm
  5.5; in Thm 4.9 the factory depth is `T = O(n_L)`).
- In `C̃`, the input layer becomes, on each input block `i`, logical `X̄^{x_i}`: transversal X on
  the support `ℓ_i`, `|ℓ_i| ≤ n_L`, applied at a fixed time `T_0 = O(n_L)` after the factories
  have prepared `|0̄⟩`.
- *If ACLNP implement the input differently (an `x`-dependent factory), the same substitution
  applies to those physical X gates; only "a layer of physical X gates depending on `x`" is used.*

**(S2) Input.**
- Replace each physical gate `X^{x_i}` on qubit `q ∈ ℓ_i` by `CNOT(c → q)`, whose control `c`
  is the output of a fresh `Gad_{T_0}^{(x_i)}` (I2′).
- Under an `F_{T_0}`-avoiding fault, `c` is exactly `|x_i⟩⟨x_i|`, a product with everything
  else, so the CNOT acts exactly as `X^{x_i}` on `q`.
- Otherwise, count the CNOT location as faulty. This is ACLNP's substitution rule in the proof
  of Thm 5.5: "Count such an initialization as faulty if the fault support in Gad_t contains a
  member of F_t", followed by Claim 2.13, `W(F′; x) ≤ W(F; c_init x)`.
- Copies used: at most `n·n_L·3^{⌊T_0/5⌋} = poly(n)` input wires, so `r(n) = n_L·3^{O(T_0)}`.

**(S3) Mid-circuit initializations.**
- Replace every INIT at time `t > 0` in `C̃`, and in (S4) below, by `Gad_t` (I2). This is
  verbatim ACLNP's step in Thm 5.5: "Replace each initialization at time t > 0 by Gad_t of Lemma
  5.1 running from time zero to t."
- Their fault argument carries over unchanged: "an F_fanout-avoiding support then gives an
  F-avoiding support in the original fault tolerant simulation. Every gadget Gad_t outputs a
  multiple of |0⟩⟨0| by Lemma 5.1."

**(S4) In-circuit readout.**
- Do not measure the output block `B` of `o` (length `n_L`). Treat its `n_L` qubits as the bare
  inputs `v` of (I3), with `f` the logical-value decoder (I5): `d = O(log n_L)` and
  `δ = min(δ', the output-block tolerance of Thm 4.9)`.
- The promise holds on (I1)'s good event. In Thm 4.9 the output-block bad family is "all
  ⌈cn_L/10⌉-subsets of the measurement locations of each output block". So a good event leaves
  `v` within `cn_L/10` positions of a codeword. ACLNP fix the constants so that this lies inside
  the promise radius of Prop. 3.11. In the proof of Prop. 4.8 (p. 40): "The logical readout
  function f is δL-robust by Lemma 4.1, where recall c = δL/100. E′′ acting on z gives a string
  v with dH(v, z) ≤ cnL/10 as input to the robust readout procedure Proposition 3.11". Their
  footnote 11 adds: "dH(v, z) ≤ cnL/10 + k ≤ cnL/5 < δL nL/2, still sufficient for Proposition
  3.11".
  - Since `cn_L/10 = δ_L n_L/1000 < δ_L n_L/2`, the promise holds.
- Then apply EJECT (I4) to the output repetition block. Its single output bit is the
  designated output qubit.
- Depth `O(log n_L) + O(log n_L) = O(log log n)`.
- The sets `S_u` cover only the *logical* outcome `u` of a computational-basis readout. The
  classical gadget commutes with the Z-basis measurement, so the outcome distribution equals that
  of "measure `B`, then run (I3)+(I4) classically with bit-flip faults". The Pauli reduction
  (Lemma 2.18) handles arbitrary faults, as in §4.2.

**(S5) Correctness.**
- Let `F_tot` be the bad family of `C̃` with the substitutions (S2), (S3), together with
  `F^C_rob` and `F^C_EJECT`. By Claims 2.12–2.13 and (I1)–(I4):
  `W(F_tot; 3p) ≤ ϵ_L + poly(n)·e^{−Ω(n_L)} + 2^{−Ω(n_L)} + c^C_EJECT·3p`.
- With `n_L = Θ(log n)` and a large enough constant, this is at most
  `1/100 + 1/200 + 1/200 + c·p ≤ 1/50` for `p ≤ p₀`.
- On an `F_tot`-avoiding fault the output bit equals the logical Z-measurement of `C`'s output
  qubit. So `Pr[out = f(x)] ≥ 2/3 − 1/50`.

**(S6) Bookkeeping.**
- **Depth:** `D_tot = D̃ + O(log log n) = c log n·polyloglog n + O(log n)`.
- **Initializations:** the number of mid-circuit INITs and input-copy sites is at most
  `W̃·D_tot = poly(n)`. Each costs width `2^{O(t)} ≤ 2^{O(D_tot)} = n^{O(c·polyloglog n)}`.
- **Width:** `N ≤ W̃ + W̃·D_tot·2^{O(D_tot)} = n^{O(c·polyloglog n)}`.
- **Size:** `N·D_tot = n^{O(c·polyloglog n)}`. ∎

### 3.4 What is new, what is imported, what to check

- **Imported:**
  - everything in (I1)–(I5) (ACLNP, unrefereed, Dec 2026);
  - the delayed-initialization idea (ABIN §5 / AB [1], as ACLNP Lemma 5.1).
- **New:**
  - the statement of Theorem 3.1 and its comparison with ABIN Thm 4 (a complete proof of the
    bound that ABIN's printed formula states, which their proof does not support);
  - the delayed *bit* gadget (I2′) for ABIN's time-0 input;
  - the in-circuit readout (S4), which assembles ACLNP's own §3 gadgets into ABIN's
    single-output-qubit model;
  - the input-convention gap.
- **Points for the referee:**
  1. **(S1) input placement.** Whether `C̃` realizes the input as a layer of physical X gates
     at a fixed time (ACLNP say they "include the Pauli X gates preparing it … in C", which
     compiles as a transversal logical Pauli). If it is instead folded into factories, (S2)
     applies to those X gates wherever they sit, and the copy count is unchanged up to `poly`.
  2. **(S4) constants.** Settled by ACLNP's own Prop. 4.8 proof and footnote 11, quoted in (S4).
  3. **Markovian noise.** ABIN's adversary is taken to act afresh each step; ACLNP's faults are
     superoperators per layer.
  4. **o(1) width term.** The `(WD/ϵ_L)^{o(1)}` term of (I1) is `n^{o(1)}`, which is harmless.
- **Prior claim (Ahn 2004).** ACLNP footnote 3: "A similar result was claimed in [Ahn04] without
  a complete proof. We have not been able to verify the correctness of their work." The entry is:
  C. S. Ahn, "Extending quantum error correction: new continuous measurement protocols and
  improved fault-tolerant overhead", PhD thesis, Caltech 2004 (DOI 10.7907/THD5-A335).
  - The thesis PDF is only on Caltech hosts, which are blocked here, so it was **not read**.
  - From search-engine summaries of the Caltech abstract (paraphrase, unverified): with
    topological codes "the required blowup in depth of a noisy circuit performing a
    fault-tolerant computation can be reduced to a factor of O(log log L)". The table of
    contents reportedly includes a "Fault-tolerant fanout" section on fault tolerance without
    fast classical computation.
  - ACLNP's related-work paragraph credits Ahn's fanout gadget. It says that Ahn "did not justify
    what to do when the injection fails" and "did not show how to prepare logical states in low
    depth".
  - Nothing found states anything about QNC¹, log-depth circuits or circuits without fresh
    qubits.
  - If Ahn's `O(log log L)` blow-up were proved and compatible with ABIN's model, the same
    argument as Theorem 3.1 would give `n^{O(log log n)}`. Since ACLNP could not verify it, it is
    not used here.
- **What remains open:** `QNC¹ ⊆ Noisy[poly]`. That needs `D̃ = O(D + log n)`, i.e. a
  teleported-gate layer of constant depth instead of ACLNP's `τ = polylog n_L` ("We use the
  factories and gate gadgets of Proposition 4.8 at code block length n_L … τ = polylog n_L the
  depth of a gate teleportation layer").

### 3.5 Paper gaps (ABIN)

1. **Input convention.** See `docs/paper-gaps/abin_input_convention.md`. Read literally (one wire
   per input bit, wire noise each step), the model cannot compute parity. This breaks Thm 1 /
   Cor 1, and also the quantum Thm 4 / Cor 2, since parity ∈ QNC¹ and their proof delays only
   the |0⟩ initializations.
2. **Thm 4 formula.** The printed `2^{O(d·polylog d)}` is stronger than what the proof gives.
   Aharonov–Ben-Or's levels scale with the number of locations, so the proof gives
   `2^{O(d·polylog(sd))}`, which is quasi-polynomial at `d = O(log n)`.

## 4. Lean outlook (line estimates)

| Target | Status | Estimate |
|---|---|---|
| ABIN Lemma 1 + Thm 2 (classical: `I(Y) ≤ (1−2p)² I(X)`, size `2^{Ω(d)}`) | known; would formalize Cor 1 ⊆ direction | 800–1200 lines |
| ABIN Lemma 8 + Thm 3 (quantum: `n − S` contracts by `(1−p)`; useful depth `O(log s)`) | known; the upper bound (U) | 1500–2500 lines, using QICLean entropy (concavity, relative entropy) |
| ABIN Thm 1 (classical `3^d` majority simulation) | known | 600–900 lines |
| Theorem 3.1 (`n^{polyloglog}` lower bound) | new corollary, proof on paper in §3 | ≫ 10⁴ lines (all of ACLNP) |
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
