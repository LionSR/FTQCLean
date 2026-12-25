# Sparse measurement-free error correction: the window lemma of `abin_noisy_qnc1.md` §4

Status: paper analysis, 25 December 2026. Nothing here is in Lean. This note answers the
coordinator's request: prior art first, then points 1, 3 and 5 of §4, then points 2 and 4, then a
Lean estimate.

## 0. Verdict

1. **Prior art (§1).** I found no measurement-free scheme with constant depth overhead, and no
   concatenated scheme that corrects level `k` only every `m_k` steps with `m_k` growing. The
   closest items are:
   - Liang–Yang (2010), whose correction period at level `k` *shrinks* like `k/2^k`;
   - Aharonov–Ben-Or's own working periods (one correction per step at every level);
   - Gottesman's constant-time remark, which uses measurements and classical decoding.
2. **Points 1, 3 and 5 are proved here (§§2–4), under explicit hypotheses.**
   - Theorem A (window level reduction) and Theorem B (recursion and depth) are referee-level
     proofs.
   - The nesting problem the coordinator raised has a definite answer. The level-`(k−1)` clocks
     must *restart* at every level-`k` correction. They must not be aligned by divisibility:
     divisibility forces `m_k ≥ 2 m_{k−1} − r`, and then the count fails.
3. **§4 of `abin_noisy_qnc1.md` is wrong in two places,** and the errors matter (§5).
   - "Error correction is `r` level-`(k−1)` steps, `r` constant" is false in physical depth. A
     coherent decoder must contain non-linear gates (Lemma C). Where those gates mix sub-block
     indices, the level-`(k−1)` windows must close around them. So the physical depth `E_k` of
     level-`k` correction satisfies a recursion `E_k ≥ δ E_{k−1}`.
   - Proposition D gives the exact trade-off. The schedule can give constant depth overhead and a
     threshold together **if and only if `Σ_k (E_k / 2^k)^{1/2} < ∞`.** With Aharonov–Ben-Or-type
     gadgets, `δ ≥ 2` and the criterion fails for every choice of `m_k`.
   - "`c_T` constant" for non-Clifford gates is also unproved and probably false
     measurement-free. Lemma F shows that a measurement-free Hadamard gadget needs a
     non-monomial gate on its online path. Eastin–Knill then forces a non-transversal gate at
     every level.
4. **What remains (§6)** is one precise statement, Lemma P ("pair-tolerant gadgets"). If it holds
   for a code family, Theorems A and B give constant depth overhead and `NoisyP = QNC¹`. I do not
   know whether it holds. §6 explains why distance ≥ 5 codes are the natural candidates.
5. **Aharonov–Ben-Or conjecture, in exactly this model, that constant time overhead is
   impossible** (quant-ph/9906129, §12). Everything proved here agrees with them. §5a gives my
   reading of their reason and answers the points raised by the referee and local-decoders
   sessions. It also checks that ABIN's fresh-qubit trees work under local stochastic noise.
6. **Second pass (§9).** Lemma P holds in a natural design (Claim P′): one boundary in front of
   private decoders, with footprint 1 per unit and exponent `t + 1`. But a level-`ℓ` Toffoli
   still costs `Θ(ρ^ℓ)`, `ρ ≥ 2`. Clifford layers then get constant overhead if `ρ < t + 1`;
   Toffoli layers get `(log n)^ε`. Proposition N is a no-go for teleportation-type gadgets.
   Recommendation: close this line.
7. **Downgrade.** `abin_noisy_qnc1.md` called `NoisyP = QNC¹` "a well-supported conjecture with a
   concrete construction". That should now read: *open; the construction works if and only if
   the criterion of Proposition D holds, and standard gadgets violate it.*

## 1. Prior-art search (about 30 minutes; abstracts, plus the PDFs or HTML where stated)

| Item | What it does | Relation to §4 |
|---|---|---|
| Aharonov–Ben-Or, quant-ph/9906129 (PDF, §12 read verbatim) | Measurement-free with fresh qubits, exactly this model; polylog cost. §12: "An open question is whether it is possible to reduce the time cost to a constant, as in the classical case. We conjecture that the answer is negative." | A positive §4 would refute this conjecture. What this note proves agrees with it (§5a). |
| Liang–Yang, arXiv:1006.4941 | "The optimal error-correction period depends on the value of k"; optimum `r ≈ (α+β)k/(δ(2^k−1))` single-qubit operations between corrections | Level-dependent period, but shrinking with `k`, measurement-based, and no depth-overhead claim. Opposite direction. |
| Gottesman, arXiv:1310.2984, §8 | Constant factor 4 in time, obtained by giving up the "strictly self-similar" schedule. One Steane or Knill measurement gives "the error syndrome for all levels simultaneously". Classical decoding is "O(log log f(k)/ε) at each logical time step" and is assumed free (§2, item 7). | The nearest relative of §4: a non-self-similar schedule. Done coherently, its decoding costs `O(log log)` depth per step, which §4 tries to amortize. Lemma C and §5 show that amortization fails with standard gadgets. |
| ABIN, quant-ph/9611028, §§1, 7 | "Can noisy quantum circuits be made noise resistance with only a constant blow-up in depth?" | The reduction of `abin_noisy_qnc1.md` §3 is ABIN's own remark, made explicit. See `abin_prior_art.md`, an independent check by a referee session (branch `claude/eager-pasteur-1slsni`). |
| Yamasaki–Koashi 2207.08826; Tamiya–Koashi–Yamasaki 2411.03683; Nguyen–Pattison 2411.03632; 2609.28461 | Constant space; quasi-polylog, polylog or log time | All use classical decoding; none is constant-time. |
| Bharti–Haug–Tanggara, arXiv:2608.26272 | Spacetime overhead `Θ(1 + log(S/ε)/K)` for memory under erasure | Bounds cumulative storage locations, not depth. Does not rule out constant depth with polylog width. |
| Heußen et al. 2307.13296; Veroni–Paler 2412.15187; Perlin et al. | Measurement-free error correction gadgets (one level) | No depth-overhead analysis across levels. |
| Anshu–Chen–Liu–Nguyen–Pattison, arXiv:2612.27326 | Measurement-free, no fresh qubits; depth `D·polyloglog + O(log)` | Already polyloglog. So §4 is interesting only if it gives a **constant**. |

Searches for "sparse", "lazy", "error correction every k steps" and "constant depth overhead"
together with "measurement-free" found nothing further. The search was not exhaustive.

## 2. Setting and definitions

**Code.** `C` is a CSS code `[[n, 1, 3]]`. A level-`ℓ` block consists of `n` level-`(ℓ−1)` blocks,
its sub-blocks. The position `i ∈ [n]` of a sub-block is its **index**. A physical qubit has an
address `(i_K, …, i_1)`.

**Circuits.** `Γ^{(K)}` is the target circuit. It is padded so that every wire has a location at
every step, and its gates have fan-in at most `f` (`f = 3` with Toffoli gates).
`Γ^{(ℓ−1)} = Sim_ℓ(Γ^{(ℓ)})` replaces:
- every location of `Γ^{(ℓ)}` by its level-`ℓ` gadget, a circuit of `Γ^{(ℓ−1)}`-locations on the
  sub-blocks and on fresh ancilla blocks;
- and, once per **level-`ℓ` period**, inserts `EC_ℓ` on every block.

A level-`ℓ` period is `m_ℓ` consecutive steps of `Γ^{(ℓ)}` followed by `EC_ℓ` on every block.
`Γ^{(0)}` is the physical circuit.

**Classes.** Fix `ℓ`. Each level-`(ℓ−1)` block in `Γ^{(ℓ−1)}`, ancillas included, belongs to a
level-`ℓ` block (or a level-`ℓ` ancilla block) and has an index there: its **class**. A location
of `Γ^{(ℓ−1)}` is **class-preserving** if all its blocks have the same class. A gadget is
**transversal** if all its locations are class-preserving. Otherwise its non-class-preserving
locations are **mixing**.

**Level-`(ℓ−1)` periods inside `Γ^{(ℓ−1)}` (point 3).** The level-`(ℓ−1)` clock is a partition of
the steps of `Γ^{(ℓ−1)}` into periods of length at most `m_{ℓ−1}`, with `EC_{ℓ−1}` at the end of
each. The **restart rule**: a level-`(ℓ−1)` period ends immediately before every `EC_ℓ` begins,
and immediately before and after every mixing layer.

**Events and meeting sets.** Fix a level-`(ℓ−1)` period `π` and a set `F` of level-`(ℓ−2)` faulty
locations in it, the **events**. An event `e` places an error on one level-`(ℓ−2)` sub-block, of
some level-`(ℓ−1)` index `α(e)`, of one level-`(ℓ−1)` block. Within `π`, `Γ^{(ℓ−1)}`-locations
are implemented by transversal level-`(ℓ−1)` gadgets (hypothesis A1 below, one level down). So
the error of `e` stays at index `α(e)` and spreads along the forward light cone `FC(e)` of
`Γ^{(ℓ−1)}`-locations within `π`.

For events `e, e'` with `α(e) ≠ α(e')`, the **meeting set** `M(e, e')` is the set of minimal
elements, in causal order, of `FC(e) ∩ FC(e')`. A level-`(ℓ−1)` block is uncorrectable at the
end of `π` only if it lies in `FC(m)` for some `m ∈ M(e, e')`. (Proof: the two paths from `e` and
`e'` to the block merge at a first common vertex. That vertex lies in `FC(e) ∩ FC(e')`, so it is
above a minimal element.)

**Window rectangle.** For a level-`ℓ` block `B` and period `w`, `WR_ℓ(B, w)` is the set of
`Γ^{(ℓ−1)}`-locations made of:
- the leading `EC_ℓ` of every level-`ℓ` block in the backward light cone of `B` within period `w`
  of `Γ^{(ℓ)}`;
- the gadgets of the `Γ^{(ℓ)}`-locations in that cone;
- the trailing `EC_ℓ` of `B`.

The cone has at most `f^{m_ℓ}` level-`ℓ` blocks. So
`|WR_ℓ(B, w)| ≤ N_ℓ := A · m_ℓ · f^{m_ℓ}`,
where `A` bounds the `Γ^{(ℓ−1)}`-locations per gadget and per `EC_ℓ`, ancilla preparation
included.

## 3. Point 3: nesting

**Why divisibility fails.** Requiring every level-`(ℓ−1)` period to end at level-`ℓ` boundaries,
with fixed period lengths, means `m_{ℓ−1}` divides `m_ℓ + r_ℓ`. With `m_ℓ ≥ m_{ℓ−1}` this forces
`m_ℓ ≥ 2 m_{ℓ−1} − r_ℓ`, so `m_ℓ` grows exponentially. Then `Σ m_ℓ / 2^ℓ = ∞`, and the recursion
of Theorem B gives nothing.

**The restart rule instead.** Level-`(ℓ−1)` periods have length at most `m_{ℓ−1}`, not exactly
`m_{ℓ−1}`. Each level-`ℓ` period, and each mixing layer, forces at most two extra `EC_{ℓ−1}`
rounds. With `μ_ℓ` mixing layers in `EC_ℓ`, the extra level-`(ℓ−1)` corrections per level-`ℓ`
period number at most `2 + 2μ_ℓ`. Their cost is part of `E_ℓ`, defined in §4.

**Why the restart is needed for correctness, not only convenience.** Suppose a level-`(ℓ−1)`
period spans the end of a data stretch and the mixing part of `EC_ℓ`. Take two events in two
different sub-blocks `B_j` and `B_{j'}` of the data block `B` (`j ≠ j'`), with different
level-`(ℓ−1)` indices. Their forward cones meet only after the mixing layer, and there at every
target of the mixing layer. The meeting set can then reach every class of `B`. So two
level-`(ℓ−2)` events would defeat `EC_ℓ`, and the exponent would not double. The restart before
mixing layers prevents exactly this. It is the precise form of the coordinator's remark: the
level-`(ℓ−1)` blocks must be good at their own window boundaries, *and those boundaries must
separate every mixing layer from the data stretch.*

## 4. Points 1 and 5: Theorems A and B

**Hypotheses, for every level `ℓ`.**
- **(A1)** Every gadget used in a data stretch of a level-`ℓ` period is transversal.
- **(A2)** `EC_ℓ` acts on one level-`ℓ` block and its private ancillas. It satisfies the two
  Aliferis–Gottesman–Preskill properties for `t = 1`, with "fault" meaning one faulty
  `Γ^{(ℓ−1)}`-location (`FTQCLean/FT/ExRec/BadRectangles.lean` has the general-`t` statements):
  - with no fault in `EC_ℓ`, the output is a codeword;
  - with at most one fault in `EC_ℓ` and in a codeword input with one sub-block changed,
    together, the ideal decoding is unchanged and the output has at most one sub-block in error.
- **(A3)** Every mixing layer of `EC_ℓ` sits in a level-`(ℓ−1)` period of length one, an AGP
  exRec, under the restart rule.
- **(A4)** Ancilla blocks are prepared off the data path. They end their preparation with
  `EC_{ℓ−1}`, and they satisfy (A2) as preparation gadgets: one fault in preparation leaves at
  most one bad sub-block. This is point 4. It is the verified-factory property already proved in
  the library for Aharonov–Ben-Or (`Gadget/`, `AncillaFactory.lean`), except that here it is
  needed for long storage. Storage costs only wait locations, which are counted in `A m_ℓ` because
  the ancillas wait at most one level-`ℓ` period.

**Theorem A (window level reduction).** Assume (A1)–(A4) at levels `ℓ` and `ℓ − 1`. Let `D` be the
ideal level-`(ℓ−1)` decoder on all blocks. Then for every level-`(ℓ−2)` fault set `F`:

`D ∘ Γ^{(ℓ−2)}[F] = Γ^{(ℓ−1)}[Φ(F)] ∘ D`.

Here `Φ(F)` is the union, over level-`(ℓ−1)` periods `π` and pairs of events `e, e'` of `F` in
`π` with `α(e) ≠ α(e')`, of the meeting sets `M(e, e')`. Each meeting location is replaced by an
arbitrary channel on its output blocks. Moreover:

- (a) In a data stretch, every meeting set of one pair lies in one level-`ℓ` class.
- (b) In a single-step period (A3), a meeting set is one location, as in AGP.

*Proof.*
- **The identity.** Apply, period by period, the "correctable errors decouple" step. An operator
  on one sub-block of a distance-3 block, jointly with anything else, passes through the ideal
  decoder as an operator on the rest. This is Knill–Laflamme for one site. In the library it is
  `Allows`/`hurt` and `Cone.path_cone` in `AharonovBenOr/Computation/Concatenation/Cone.lean`.
- **Blocks outside the meeting cones.** A block outside `∪ FC(M(e, e'))` carries errors at one
  index at most at the end of `π`. Its `EC_{ℓ−1}` therefore restores it to the ideal decoding, by
  (A2) at level `ℓ − 1`. A block inside such a cone is covered by the arbitrary channel at the
  meeting location, followed by ideal propagation.
- **(a).** In a data stretch, every `Γ^{(ℓ−1)}`-location is class-preserving at level `ℓ` (A1).
  So `FC(e)` stays in the class of `e`. Two cones meet only if their classes agree.
- **(b)** is immediate. ∎

**Badness.** `WR_ℓ(B, w)` is **bad** if `Φ(F)` contains two locations of it that lie in different
level-`ℓ` classes or in `EC_ℓ`. By (a), (b) and (A2), a good window rectangle leaves `B`
correctly decoded after its trailing `EC_ℓ`. Inside the rectangle, `Φ(F)` affects at most one
class: a single class `i` spreads through transversal steps only to class `i` of other blocks, so
every block ends with at most one faulty sub-block. This is point 1.

Point 5 is the observation that the decoder is a constant-size circuit inside `EC_ℓ`, so no
classical latency appears. It is true but irrelevant to depth. What matters is the *physical*
depth of that circuit, which is the subject of §5.

**Theorem B (recursion and depth).** Assume (A1)–(A4), and local stochastic noise of strength `p`.
Let `p_ℓ := sup_{B, w} Σ_W p^{|W|}`, the sum running over minimal level-0 witness sets `W` that
make `WR_ℓ(B, w)` bad. Then:

1. `p_ℓ ≤ C N_ℓ² p_{ℓ−1}²`. With `L_ℓ = log₂(1/p_ℓ)`:
   `L_ℓ ≥ 2 L_{ℓ−1} − 2 m_ℓ log₂ f − 2 log₂(A m_ℓ) − log₂ C`.
   So `L_ℓ / 2^ℓ ≥ L_0 − Σ_j (2 m_j log₂ f + 2 log₂(A m_j) + log₂ C) / 2^j`.
2. Let `τ_ℓ` be the physical depth of one data step of `Γ^{(ℓ)}`, amortized, and `E_ℓ` the
   physical depth of `EC_ℓ`. Then `τ_ℓ = τ_{ℓ−1} + E_ℓ / m_ℓ`. So the depth overhead is
   `τ_K = τ_0 + Σ_{ℓ ≤ K} E_ℓ / m_ℓ`.

*Proof.*
- **(1).** Bad requires two meeting locations, in distinct classes or in `EC_ℓ`.
  - *Distinct classes in a data stretch.* Their witnessing pairs of events lie in disjoint sets
    of physical locations: the level-`(ℓ−1)` cones of distinct classes are disjoint in a data
    stretch. So their witness sets are disjoint, and the sum factorizes.
  - *In `EC_ℓ`.* The two exRecs are AGP rectangles (A3). AGP truncation gives disjoint witnesses:
    `StripExRec.exists_disjoint_witness` in `FTQCLean/FT/ExRec/BadRectangles.lean`.
  - *Shared events.* A meeting location built from a pair of events, one of which is shared with
    another pair, lies in the class of the shared event. So it does not create a second class.
  - Counting choices of the two locations gives `N_ℓ²`. The factor `C` absorbs the constants of
    `EC_ℓ` and of the exRecs.
- **(2).** A period of `m_ℓ` data steps takes physical time `m_ℓ τ_{ℓ−1} + E_ℓ`. Data steps are
  transversal: one `Γ^{(ℓ−1)}` step each. ∎

So, with `m_ℓ = ℓ²` and `E_ℓ` **bounded**, both series converge. That is the claim of §4. The
next section shows that `E_ℓ` is not bounded.

## 5. Where §4 was wrong: the depth of coherent correction

**Lemma C (no linear coherent decoder).** Let `C` be a CSS code that detects single `X` errors and
has a logical operator. Suppose the correction is a linear function of the syndrome: `X^{c(s)}`
with `c` linear over `F_2`, realized by CNOTs from syndrome to data. Then it cannot correct every
single `X` error.

*Proof.* Write `H` for the parity-check matrix. Correcting the single error `e_i` modulo
stabilizers means `c(H e_i) ≡ e_i` modulo the stabilizer space `S`, for every `i`. By linearity,
`c(H x) ≡ x mod S` for every `x`. A logical `X` operator `x ∈ ker H \ S` then gives
`0 = c(0) ≡ x mod S`, a contradiction. ∎

So `EC_ℓ` contains non-linear (non-Clifford) gates: Toffolis or multi-controlled `X` on
level-`(ℓ−1)` blocks.

- If the code at level `ℓ − 1` has no transversal Toffoli, as for the Steane code, these gates are
  non-transversal gadgets. Their mixing layers each need their own level-`(ℓ−1)` period (A3) and
  hence their own `EC_{ℓ−1}` on the critical path.
- With `δ_ℓ` such layers in sequence, `E_ℓ ≥ δ_ℓ · E_{ℓ−1}`.
- For any distance-3 CSS code, `2^r ≥ n + 1 ≥ 8`, so `r ≥ 3` syndrome bits per type. The
  correction indicator `[s = col_i]` is then an AND of at least 3 bits: Toffoli depth at least 2.
  So `δ ≥ 2` and `E_ℓ ≥ 2^ℓ`.
- Aharonov–Ben-Or's measurement-free Toffoli gadget makes it worse. The gadget must decode its
  "measured" blocks coherently, which gives `δ ≥ 3`.

**Proposition D (the exact trade-off).** Let `E_ℓ ≥ 1` be given. There are integers `m_ℓ ≥ 1` with
`Σ_ℓ E_ℓ / m_ℓ < ∞` and `Σ_ℓ m_ℓ / 2^ℓ < ∞` **if and only if** `Σ_ℓ (E_ℓ / 2^ℓ)^{1/2} < ∞`.

*Proof.*
- **If.** Take `m_ℓ = ⌈(E_ℓ 2^ℓ)^{1/2}⌉`. Then `E_ℓ / m_ℓ ≤ (E_ℓ/2^ℓ)^{1/2}` and
  `m_ℓ / 2^ℓ ≤ (E_ℓ/2^ℓ)^{1/2} + 2^{−ℓ}`.
- **Only if.** By AM–GM, `E_ℓ/m_ℓ + m_ℓ/2^ℓ ≥ 2 (E_ℓ/2^ℓ)^{1/2}`. ∎

The two sums are exactly the depth overhead (Theorem B.2) and the loss in the exponent
(Theorem B.1, since `log₂ f > 0`). So the sparse schedule yields constant depth overhead together
with a threshold, by this argument, iff `Σ (E_ℓ/2^ℓ)^{1/2} < ∞`.
- `E_ℓ = O(ℓ^a)` is fine (take `m_ℓ = ℓ^{a+2}`).
- `E_ℓ ≥ c · 2^ℓ / ℓ²` is not.
- In particular `E_ℓ ≥ 2^ℓ` (Lemma C with the Steane code, or Aharonov–Ben-Or's gadgets) defeats
  the schedule for every choice of `m_ℓ`.

This is a limit of the proof, not of every possible scheme: the count uses the worst-case cone
`f^{m_ℓ}`.

**Non-Clifford data gates (point 2).** §4 claimed that a teleported gate costs a constant `c_T`.
Measurement-free, the correction of a teleported gate is *quantum*-controlled, and a
quantum-controlled Clifford is itself non-Clifford. So the gadget for a non-Clifford gate at level
`ℓ` contains non-Clifford gates at level `ℓ − 1` on its online path. The obstruction is sharper
for the Hadamard:

**Lemma F (no Hadamard from monomial gates).** Let a channel be built from gates that are monomial
in the computational basis (permutations times diagonal phases: `X`, `CNOT`, Toffoli, `Z`, `S`,
`T`, `CZ`, `CCZ`, …), ancillas in *arbitrary* states (magic states allowed), and partial trace,
with no measurement. Then it maps two inputs with equal computational-basis distributions to
outputs with equal computational-basis distributions. In particular it is not the Hadamard.

*Proof.*
- A monomial unitary `U` sends `|x⟩|y⟩` to a phase times `|π(x, y)⟩`, with `π` a bijection.
- So for input `Σ_x ψ_x |x⟩` and ancilla `Σ_y a_y |y⟩`, every output basis state has exactly one
  preimage, and amplitude of modulus `|ψ_x||a_y|`. There is no interference.
- The output distribution in the computational basis, including its marginal after the trace,
  therefore depends only on `(|ψ_x|²)_x`.
- `|+⟩` and `|−⟩` have equal distributions, but `H|+⟩ = |0⟩` and `H|−⟩ = |1⟩` do not. ∎

The lemma applies to logical gates at any level. So a measurement-free level-`ℓ` Hadamard gadget
contains a non-monomial level-`(ℓ−1)` gate on its online path; offline magic states do not help.
Lemma C forces a non-linear monomial gate into every `EC`. By Eastin–Knill, no code has both a
Hadamard-type gate and a Toffoli transversal. So at every level some gate on the critical path is
a non-transversal gadget, and (A3) puts an `EC_{ℓ−1}` boundary on its path. If that happens at
every level, `τ_K(g) ≥ Σ_ℓ E_{ℓ−1} ≥ K` for that gate. A circuit with such a gate in every layer
then has depth overhead `Ω(K) = Ω(log log n)`, no better than Anshu et al.

With measurements, Lemma F does not apply: an `X`-basis measurement is not monomial. That is why
Gottesman's constant-time remark needs measurement and classical control.

This is not a theorem that constant overhead is impossible. It uses (A3), which is the
*conservative* way to handle mixing layers. It does show that the §4 construction does not prove
`NoisyP = QNC¹` with any standard gadget library.

## 5a. Relation to Aharonov–Ben-Or's conjecture, and the points raised by other sessions

**The conjecture.** Aharonov–Ben-Or give no reason for "negative" in the surrounding text. It sits
in §12, after the remark that multilinear codes might bring the factor down to `O(log log n)`.
The comparison "as in the classical case" suggests the following reading; it is mine, not
theirs.

Classically, constant depth overhead comes from the repetition code (von Neumann, Pippenger), on
which *every* gate is transversal, the majority decoder included. Two facts break this
quantumly:
- Eastin–Knill forces a non-transversal gate in every code;
- without measurement, the corrections of gadgets are quantum-controlled.

Lemmas C and F make the second fact precise:
- the decoder must contain non-linear gates;
- a Hadamard cannot be assembled from monomial gates, even with magic states.

The results here **agree with the conjecture**. They do not prove it: Lemma P is the remaining
loophole, and Proposition D's criterion is a limit of a worst-case light-cone count, not of every
scheme.

**Point of the local-decoders session.** "The depth `D_k` of one level-`k` correction grows like
`c^k`, which needs `m_k ≳ c^k`, and the light-cone factor `2^{m_k}` then destroys the recursion."
This is correct, and it is Lemma C with Proposition D. Proposition D sharpens it to an *if and
only if*: the schedule works exactly when `Σ (E_k/2^k)^{1/2} < ∞`. So the threshold is `c = 2`,
not merely "some `c > 1`": correction depth growing like `c^k` with `c < 2` is still enough. The
suggested ways out are:
- **Gadgets needing no immediate lower-level correction.** This is Lemma P.
- **A decoder with Clifford gates only.** Impossible, by Lemma C.

**Point of the referee session: teleported Toffolis in the decoder.** Their corrections must not
reintroduce a `k`-dependent cost. Measurement-free, they do. The correction of a teleported
Toffoli is a controlled Clifford, hence a Toffoli-type gate, and it must be fed by a coherent
decoding of the "measured" block. So the gadget's online path contains at least two levels of
lower-level Toffolis, and `E_k ≥ 3 E_{k−1}` for Aharonov–Ben-Or's gadget. That is the `δ ≥ 3` of
§5.

**ABIN's fresh-qubit trees under local stochastic noise.** `abin_noisy_qnc1.md` §3 uses ABIN's
majority tree `A_t` to turn qubits initialized at time 0 into a fresh qubit at time `t`. ABIN
assume independent noise. The construction also holds for local stochastic noise of strength `p`
(probability of a superset of any fixed fault set `S` at most `p^{|S|}`):
- **The output is right on a sparse fault set.** Call a node bad if its gate is faulty or at
  least two of its three subtrees are bad. If the root is not bad, the output is `|0⟩` exactly,
  in every branch. A majority of `(0, 0, c)`, computed reversibly, is `0` for every
  computational-basis `c`, hence for any state of `c`, and the output factorizes. Arbitrary
  quantum faults on the bad subtree do not change this.
- **The witness sums obey the same recursion.** Let `Q_t` be the sum of `p^{|W|}` over minimal
  witnesses `W` of "root bad", wait locations included. Then `Q_t ≤ c·p + 3 Q_{t−1}²`, because
  the witnesses of distinct subtrees are disjoint. So `Q_t = O(p)` below a threshold.
- **Different trees are independent enough.** Their witnesses are disjoint. So the fresh qubits
  fail as a local stochastic family of strength `O(p)`, which is what the scheme needs.

So the reduction of `abin_noisy_qnc1.md` §3 holds for local stochastic noise, not only for
independent noise. (Phase errors on the tree are harmless, since only computational-basis values
are used.)

## 6. What remains: one lemma

Everything above reduces to whether (A3) can be dropped: may a mixing layer sit inside a *long*
level-`(ℓ−1)` period?

**Lemma P (pair-tolerant gadgets; open).** There is a code family and a gadget library with:
- a universal set of measurement-free gadgets, `EC` included;
- for every gadget `G` at level `ℓ` and every pair of level-`(ℓ−2)` events `e, e'` in one
  level-`(ℓ−1)` period containing `G`, the meeting set `M(e, e')` corrupts at most `t` classes of
  each level-`ℓ` block (its **footprint**), where the code corrects `t` sub-blocks;
- after propagation through the rest of the period, the footprint is still at most `t`.

If Lemma P holds:
- (A3) can be dropped;
- `E_ℓ` and the cost of every gadget become a bounded number of level-`(ℓ−1)` steps, so
  `E_ℓ = O(1)` (the physical depth of a bounded number of level-`(ℓ−1)` steps, each `O(1)` by
  Theorem B.2);
- Theorem B still holds, with a larger constant `C`, since bad again needs two meeting sets;
- and the depth overhead is constant.

**Why distance 5 is the natural candidate.**
- Single meeting sets in a mixing layer have footprint 2 in the examples I checked:
  - a flipped syndrome bit seen by only some of the per-index decoders causes wrong corrections
    at the two indices `i₀` and `i₁` with `col_{i₀} = s` and `col_{i₁} = s ⊕ e_j`;
  - a consistent but wrong syndrome causes one.
- With `t = 2`, one such set is tolerated and two are needed for failure, which keeps the
  exponent doubling.
- The second requirement is the hard one: propagation through the *rest* of a long period must
  not enlarge the footprint. That needs every later gadget in the period to be class-preserving
  *on the corrupted classes*. Consecutive non-transversal gates inside one period break this:
  footprints compose like `φ^k`. So non-transversal data gadgets probably still need an `EC_ℓ`
  right after them. That is harmless *only* if `EC_ℓ` costs `O(1)` physical depth, which brings us
  back to `E_ℓ`.
- Lemma P is therefore a genuine design question about measurement-free gadgets for
  distance-5 codes. I could not settle it in this session.

**Points 2 and 4, precisely.**
- Point 4 (ancilla factories) is settled by (A4), given the library's verified factories.
- Point 2 is the conjunction of Lemma P and Lemma F's consequence: the online path of every
  Hadamard-type gadget must have bounded *physical* depth. Lemma F rules out reaching that with
  monomial gates alone.

## 7. Lean: reuse and size

- **Arithmetic of Theorem B and Proposition D.** Recursion, convergence for `m_ℓ = ℓ²`, the
  AM–GM criterion, and the depth sum. Standalone: about 300–500 lines. Mathlib has the series
  tools (`summable_pow_mul_geometric_of_norm_lt_one` and friends). A few hours.
- **Lemmas C and F.** Small and self-contained: about 150 lines each. Lemma C is linear algebra
  over `ZMod 2`. Lemma F needs monomial matrices and the partial trace (`QICLean`). These are the
  cheapest Lean targets with content, and both are new as far as I found.
- **Theorem A and Theorem B.1, semantic.**
  - What can be reused:
    - `Cone.lean` (`hurt`, `path_cone`, `path_outside`) for propagation of correctable sets;
    - `RecursionDepth.lean`, which already allows overlapping windows with bounded reuse;
    - `ExRec/BadRectangles.lean` for truncation and disjoint witnesses at single-step periods;
    - the factories.
  - What does not transfer: Aharonov–Ben-Or's concatenation is level-uniform, one book per level
    (`Book/`, `Concatenation/TowerCode.lean`). A level-dependent period `m_ℓ` needs a
    non-uniform tower.
  - The meeting-set construction has no counterpart in the library. The closest is
    `PhysicalClock`'s distribution of a fault over its uses.
  - My estimate is 5–15 thousand lines, most of it the non-uniform tower and the class
    bookkeeping. Not worth starting before Lemma P is settled: without it, the theorem would be
    proved for a scheme that is not universal.

## 8. Summary of claims

- **Proved (paper level):**
  - Theorem A and Theorem B under (A1)–(A4);
  - the necessity of the restart rule and the failure of divisibility (§3);
  - Lemma C, Proposition D and Lemma F.
- **Corrected:** the constants `r` and `c_T` of `abin_noisy_qnc1.md` §4. In physical depth they
  are `E_ℓ` and `τ_ℓ(g)`, and with standard gadgets they grow geometrically in `ℓ`.
- **Open:** Lemma P. As a consequence, `NoisyP = QNC¹` is open, and the §4 construction proves it
  only together with Lemma P.
- **Not new:** the light-cone counting itself, and the idea of fewer corrections at higher levels
  (Liang–Yang treat a level-dependent period, measurement-based).
- **New as far as I found:**
  - Proposition D's criterion;
  - Lemma F as an obstruction for measurement-free gadgets;
  - the reduction of the question to Lemma P.

## 9. Attack on Lemma P (second pass, about 2 hours)

**Outcome.** Lemma P holds in a natural design, at paper level. One fault unit then leaves at
most **one** faulty sub-block, so the recursion exponent is `t + 1` for a distance-`(2t+1)` code.
Inside that design, the only lower-level correction on the path of `EC_ℓ` or of a teleported
Toffoli is **one** boundary in front of the decoders. The correction after each lower-level
Toffoli is no longer needed.

The obstruction does not disappear; it moves. The physical depth of a level-`ℓ` Toffoli still
grows like `ρ^ℓ` with `ρ ≥ 2`, and `E_ℓ` inherits this growth:
- transversal (Clifford) layers get **constant** overhead as soon as `ρ < t + 1`
  (Proposition D′);
- Toffoli layers cost `(log n)^{log ρ / log(t+1)}`: arbitrarily small powers of `log n` for
  large codes, but never constant, and worse than Anshu et al.'s polyloglog.

The no-go in §9.4 makes "never constant" precise for gadgets of teleportation type.

### 9.1 The design

The code is CSS with distance `2t + 1` at every level. Clifford gates are transversal; for
example a self-dual code such as a color code.

**`EC_ℓ`, Steane style, measurement-free.** For each error type:
1. **Copy.** Transversal CNOT from the data `B` into a verified encoded ancilla `Anc` (A4). This
   is class-preserving. `Anc_j` now holds a codeword bit plus data error plus ancilla error at
   position `j`.
2. **Fan-out.** Copy each `Anc_j` into `n` private copies `Anc_{j→i}`, `i ∈ [n]`, by a CNOT tree.
   This layer is mixing, but it is a *forest*: every copy has exactly one source `j`.
3. **One boundary.** `EC_{ℓ−1}` on every private copy. This is the only lower-level correction on
   the path.
4. **Private decoders.** For each `i`, a reversible circuit `Dec_i` reads `Anc_{1→i}, …, Anc_{n→i}`,
   all of class `i`. It computes `c_i`, bit `i` of the bounded-distance decoding of the classical
   word, then applies `CNOT(c_i → B_i)`. Everything here is class `i`.

**Teleported Toffoli, measurement-free.**
1. Transversal Clifford coupling of the data to an offline encoded Toffoli state.
2. The three "measured" blocks go through the same steps: fan-out to private copies per target
   class `k`, one boundary, and a private decoder `Dec'_k` that computes the logical bit `m_k`.
3. For each `k`, the transversal controlled-Clifford correction on class `k` is controlled by
   `m_k`. This is one layer of level-`(ℓ−1)` Toffoli-type gates.

### 9.2 Footprints (Lemma P for this design)

A **unit** is one level-`(ℓ−1)` failure: a meeting set of `t + 1` level-`(ℓ−2)` events with
distinct indices inside one level-`(ℓ−1)` period, or an AGP-bad exRec. Its **footprint** is the
set of classes of the data blocks that end the level-`ℓ` period with a wrong sub-block.

**Claim P′.** In the design of §9.1, every unit has footprint at most 1. A level-`ℓ` block is bad
only if its window rectangle contains `t + 1` units with pairwise disjoint witnesses.

*Proof (paper level).* Sort the units by where they meet.

- **In a data stretch, or in the copy step.** Locations there are class-preserving, so the meeting
  set and everything it reaches stay in one class (Theorem A(a)).
- **In the fan-out forest of source `j`.** The only common descendants of two locations are in
  the same tree. So the meeting set corrupts some copies of bit `j`, and the private decoders see
  views that differ from the true word in bit `j` only, for a subset of `i`.
  - Let `w` be the number of other units affecting this block. If `w + 1 ≤ t`, the
    bounded-distance decoder returns the same error pattern on every view, up to position `j`.
    So at most position `j` gets a wrong correction: footprint 1.
  - Two different trees have disjoint cones up to the boundary. After the boundary, the copies
    are restored, because each copy carries at most the single index from its own source.
- **In a private decoder `Dec_i` or `Dec'_k`.** Everything there is class `i` (or `k`):
  footprint 1.
- **In the controlled-correction layer of the Toffoli gadget.** This layer is class-preserving:
  footprint 1.

Hence `t + 1` units are needed to defeat a distance-`(2t+1)` block. Disjoint witnesses follow as
in Theorem B: distinct classes, or AGP truncation at the boundary. ∎

The boundary is needed. Without it, events in `t + 1` different fan-out trees meet inside
*every* private decoder, and one unit corrupts all classes. Theorem A's restart argument (§3)
applies verbatim to show this.

**Recursion.** `q_ℓ ≤ C N_ℓ^{t+1} q_{ℓ−1}^{t+1}`. With `L_ℓ = log₂(1/q_ℓ)`:
`L_ℓ ≥ (t+1) L_{ℓ−1} − (t+1) log₂ N_ℓ − log₂ C`.

### 9.3 Which `E_ℓ` this gives (Proposition D applied)

Let `d` be the Toffoli depth of the private decoders, and `τ_ℓ(T)` the physical depth of one
level-`ℓ` Toffoli. The critical paths of §9.1 give:

`E_ℓ = a + E_{ℓ−1} + d · τ_{ℓ−1}(T)`,
`τ_ℓ(T) = b + E_{ℓ−1} + (d + 1) · τ_{ℓ−1}(T)`.

The constant `a` covers copying and fan-out, `log₂ n` Clifford steps. The constant `b` covers the
coupling, fan-out and Clifford parts. So `τ_ℓ(T) = Θ(ρ^ℓ)` and `E_ℓ = Θ(ρ^ℓ)`, with `ρ = d + 1`.

**Proposition D′.** With exponent `t + 1` in place of 2, the same AM–GM argument shows that
window lengths `m_ℓ` with `Σ E_ℓ/m_ℓ < ∞` and `Σ m_ℓ/(t+1)^ℓ < ∞` exist iff
`Σ (E_ℓ/(t+1)^ℓ)^{1/2} < ∞`. Here this means `ρ < t + 1`.

Consequences:
- **Clifford layers.** If `d + 1 < t + 1`, transversal layers have constant depth overhead.
  Decoders of depth `d = O(log t)` would suffice, for example codes decodable by majority logic,
  where a majority of `O(t)` bits has `AND`-depth `O(log t)` by Valiant's monotone formulas. I have
  not checked that a quantum code family with transversal Clifford gates and such decoders
  exists.
- **Toffoli layers are not amortized.** Each costs `τ_K(T) = Θ(ρ^K)`. The number of levels is
  `K = log_{t+1} log₂ n + O(1)`. So a circuit with `Θ(log n)` Toffoli layers has depth overhead
  `(log n)^{ε}` with `ε = log ρ / log(t + 1)`. Large codes make `ε` small but positive.
  Anshu et al.'s `polyloglog` is better.

### 9.4 The strongest no-go I can prove for this class

**Lemma G (Clifford online part implies Clifford logical gate).** Take a measurement-free gadget:
- a Clifford unitary `V` on data and ancilla;
- arbitrary offline ancilla states, magic states included;
- partial trace.

If it implements an ideal logical unitary `U` from one stabilizer code to another, then `U` is
Clifford.

*Proof.*
- Purify the ancilla. Since the output is pure for every input, the output of `V` is
  `Enc′(Uψ) ⊗ |j⟩` with `|j⟩` independent of `ψ`.
- For a logical Pauli `P̄ = P_D`, the operator `V P_D V†` is a Pauli `Q_O ⊗ Q_T`. Comparing the two
  expressions for `V(P_D Enc ψ ⊗ σ)` gives `Q_T|j⟩ ∝ |j⟩` and `Q_O Enc′(Uψ) ∝ Enc′(UPU†Uψ)`.
- So `Q_O` is a Pauli that preserves the code. It therefore acts as a logical Pauli, so
  `UPU† ∝` Pauli for every `P`. ∎

With Lemma F (monomial online part gives no Hadamard), this says two things. A measurement-free
non-Clifford gadget needs a non-Clifford lower-level gate *online*; a Hadamard-type gadget needs a
non-monomial one. Magic states prepared offline do not remove the online non-Clifford gate. With
measurements they do: Pauli-frame injection.

**Lemma H (corrections without decoding have footprint ≥ d).** Suppose the controlled
correction of class `k` is controlled by an `F₂`-linear function `f_k` of the raw bits of the
measured block, correct on codewords. Then each `f_k` has support a logical-`Z` representative,
of size `≥ d`. A controlled transversal Clifford needs all `n` classes, so the supports have total
size `≥ n d`. So some raw position lies in at least `d` supports. One unit there flips at least
`d` controls: footprint `≥ d > t` in the accounting of §9.2.

So a teleported Toffoli must *decode*, which is non-linear and therefore non-Clifford (Clifford
circuits compute only affine functions of basis states), *before* its controlled correction,
which is non-Clifford by Lemma G. Two non-Clifford lower-level stages in sequence: `ρ ≥ 2`.

**Proposition N (no-go for teleportation-type schemes).** Consider measurement-free concatenated
schemes, self-similar with a fixed code of distance `2t + 1`, in which every non-Clifford gadget
has, on its online path, at least two sequential stages each containing a lower-level
non-Clifford gate. Lemmas G and H show this holds for teleported Toffolis whose corrections are
controlled by a decoded block. In such schemes:
- `τ_K(T) ≥ 2^K`;
- the number of levels satisfies `(t + 1)^K ≥ c log n`;

so a circuit of non-Clifford depth `Θ(log n)` has depth overhead at least
`(c log n)^{1/log₂(t+1)}`. For a fixed code this is not constant, whatever the error-correction
schedule.

*What Proposition N does not cover:*
- codes with a transversal non-Clifford gate. Then by Eastin–Knill and Lemma F, the
  Hadamard-type gate is the non-transversal one, and I have not shown that its measurement-free
  gadget needs two non-monomial stages;
- non-self-similar schemes with code size growing with the level;
- non-concatenated schemes.

**Stop.** Under Proposition N and §9.3, the sparse schedule cannot give constant depth overhead
for circuits with `Θ(log n)` non-Clifford depth, which is the case `QNC¹` needs. Its best outcome
is `(log n)^ε`, worse than the known polyloglog. I recommend closing this line, recording:
- Lemma P′ (pair tolerance with one boundary);
- Lemmas C, F, G and H, and Propositions D′ and N as the results;
- the open cases listed above.
