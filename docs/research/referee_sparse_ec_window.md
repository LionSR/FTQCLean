# Referee report: `sparse_ec_window_lemma.md`

Refereed: the version on `claude/eager-pasteur-1slsni` at `446c4ebd` (25 December 2026). I had no part in
writing it. I read its context, `abin_noisy_qnc1.md` §4. I re-derived every claim below on paper. The two
finite checks are in `scripts/referee_sparse_ec/checks.py`.

Referee: the audit session (an AI referee), independent of the author.

## Verdict

**The negative conclusion is right, but its main stated reason is weaker than the note claims, and its
strongest argument is stated only conditionally.**

* Theorem B and Proposition D are correct. The criterion is exact *for the bound of Theorem B*. For worst-case
  target circuits that bound is essentially tight. It is not tight for circuits with polynomial light cones (§1).
* The divisibility argument is correct but beside the point. Restarting the clock is necessary, but only at
  mixing layers. Clocks may be staggered everywhere else (§2).
* Lemma C is correct. Its corollary "`2^r ≥ n + 1`, Toffoli depth `≥ 2`, for every distance-3 CSS code" is
  false: Shor's code is a counterexample. The consequence `E_ℓ ≥ 2 E_{ℓ−1}` still holds, for a different
  reason (§3.1).
* Lemma F is correct and generalizes (§3.2). With the generalization, the step "some critical path picks up a
  correction at every level" becomes a proof under (A3), with one gap that I name.
* **The EC-cost obstruction (`E_ℓ ≥ 2^ℓ` against a doubling exponent) is specific to distance 3.**
  * With a base code of distance `2t + 1`, the exponent grows like `(t+1)^ℓ`.
  * The criterion becomes `Σ_ℓ (E_ℓ / (t+1)^ℓ)^{1/2} < ∞`.
  * That holds if the coherent decoder has fewer than `t` sequential mixing layers, even under (A3).
* **The data-gate obstruction (Lemma F plus Eastin–Knill) does not depend on the distance.** So the verdict
  "the construction fails as sketched" survives, for that reason (§4).

## 1. Theorem B and Proposition D

**Theorem B.1.**
* A bad `WR_ℓ` needs two `Φ`-locations in distinct level-`ℓ` classes, or one of them in `EC_ℓ`.
* A `Φ`-location `m` comes from two events in different level-`(ℓ−1)` indices inside its period `π`. Hence
  every window `WR_{ℓ−1}(B', π)` with `B'` in the forward cone of `m` is bad. So `p_ℓ ≤ C (N_ℓ p_{ℓ−1})²`, with
  the multiplicity of windows absorbed into `N_ℓ`.
* Taking logarithms gives `L_ℓ ≥ 2 L_{ℓ−1} − 2 m_ℓ log₂ f − 2 log₂(A m_ℓ) − log₂ C`. Dividing by `2^ℓ` gives
  the stated sum. **Correct.**
* Two points of wording:
  * "Bad" should read: *two `Φ`-locations not both in the same class of the data stretch*. The case of one
    data fault plus one `EC_ℓ` fault must count as bad, because (A2) allows one of the two, not both. The text
    says "two locations … in different classes or in `EC_ℓ`", which can be read as excluding that case.
  * The disjointness of witnesses for distinct classes needs every level-`(ℓ−2)` period inside a level-`ℓ`
    data stretch to start after the preceding `EC_ℓ`. This follows from the restart rule applied at every
    level; it should be said.

**Theorem B.2.** `τ_ℓ = (m_ℓ τ_{ℓ−1} + E_ℓ)/m_ℓ` holds because:
* data steps are transversal, so each is one `Γ^{(ℓ−1)}` step;
* the restart corrections are charged to `E_ℓ`.

**Correct.** The depth is amortized; this is harmless when all blocks run on the same clock.

**Proposition D.** AM–GM gives `E/m + m/2^ℓ ≥ 2 (E/2^ℓ)^{1/2}`. The choice `m_ℓ = ⌈(E_ℓ 2^ℓ)^{1/2}⌉` attains
the bound up to `2^{−ℓ}`. Both directions are **correct**.

**Is the criterion exact "in the model"?**
* It is exact for the conjunction "depth sum of B.2 finite, and exponent loss of B.1 finite". The depth sum is
  an equality. The exponent loss is the loss of the *bound*.
* For worst-case target circuits the bound is tight up to constants, so the criterion is a property of the
  scheme and not only of the proof:
  * Consider a transversal `CNOT` network whose forward cones double every step.
  * Two level-`(ℓ−1)` faults in different classes anywhere in a cone of `≈ f^{m_ℓ}` blocks really do meet,
    and the meeting block really has two bad sub-blocks.
  * QNC¹ contains such fan-out networks.
* **For circuits whose light cones grow polynomially** (for example, geometrically local in `D` dimensions):
  * `N_ℓ` is polynomial in `m_ℓ`, so the exponent loss is `Σ_ℓ D log₂ m_ℓ / 2^ℓ`.
  * This is finite even for `m_ℓ = c^ℓ`.
  * Then `m_ℓ = (2δ)^ℓ` gives `Σ E_ℓ/m_ℓ < ∞` even when `E_ℓ ≈ δ^ℓ`.
  * So for such circuits the EC-cost obstruction disappears.
  * This does not help ABIN's question, which is about general log-depth circuits. The note's sentence "this is
    a limit of the proof, not of every possible scheme" should be sharpened to: *tight for worst-case circuits;
    not tight for circuits with polynomial light cones.*

## 2. Nesting: is the restart needed, or can the clocks be staggered?

**Divisibility (§3 of the note).**
* A level-`ℓ` period is `m_ℓ + r_ℓ` steps of `Γ^{(ℓ−1)}`. If every level-`(ℓ−1)` period has length exactly
  `m_{ℓ−1}` and ends at level-`ℓ` boundaries, then `m_{ℓ−1} | m_ℓ + r_ℓ`.
* If also `m_ℓ ≥ m_{ℓ−1}` and `r_ℓ ≥ 1`, the multiple is at least 2, so `m_ℓ ≥ 2 m_{ℓ−1} − r_ℓ`.
* Iterating gives `m_ℓ − r ≥ 2^{ℓ−ℓ₀}(m_{ℓ₀} − r)`, which grows exponentially once some `m_{ℓ₀} > r`.
  **Correct.**
* But nothing requires exact lengths. Theorem B uses only "length at most `m_{ℓ−1}`". Truncating the last
  period before `EC_ℓ` costs at most one extra `EC_{ℓ−1}` per level-`ℓ` period, which the note charges to
  `E_ℓ`. So divisibility is a red herring. The note's own restart rule already avoids it.

**Where the restart is necessary.**
* *Necessary:* immediately before the first mixing layer of `EC_ℓ`, and between mixing layers (A3). The note's
  scenario is right in substance:
  * two events in different classes `j ≠ j'`, at different level-`(ℓ−1)` indices, whose cones first meet in
    the decoder;
  * with Steane-type extraction (transversal `CNOT` into an encoded ancilla), the first mixing gates are the
    parity computations of the coherent decoder;
  * the meeting block is a wrong syndrome bit, which gives wrong corrections at one or two classes. Footprint
    2 already defeats distance 3.
  * "The meeting set can reach every class" is too strong for that design. It is true for fan-out designs,
    where one syndrome is copied to every class. Either way, one *pair* of level-`(ℓ−2)` events then fails a
    level-`ℓ` block, and the exponent does not double.
* *Not necessary:* anywhere else.
  * Within data stretches the level-`(ℓ−1)` clocks are free. They may be staggered across blocks, or out of
    phase with the level-`ℓ` clock, because Theorem A(a) needs only class-preservation.
  * Different level-`ℓ` blocks may also have staggered level-`ℓ` periods. A backward cone that crosses another
    block's `EC_ℓ` mid-window only loses errors. The window must then be defined per block, with the leading
    `EC_ℓ` taken per cone path. No cost changes.
* So the precise statement is: **one level-`(ℓ−1)` boundary is forced before, and one after, every mixing
  layer; there are no other constraints.** The restart cost is part of `E_ℓ` either way.

## 3. Lemmas C and F, and the step to "a correction at every level"

### 3.1 Lemma C and `E_ℓ ≥ 2 E_{ℓ−1}`

**Lemma C is correct.**
* If `c` is linear and `c(H e_i) ≡ e_i` modulo `S`, then `c(H x) ≡ x` for all `x`.
* A logical `x ∈ ker H \ S` gives `0 ≡ x`, a contradiction.

**It extends to all Clifford decoders.** No measurement-free Clifford unitary `U`, with any ancilla state, maps
`E|ψ̄⟩|σ⟩` to `|ψ̄⟩|σ_E⟩` for every single-qubit `X` error `E` and every codeword `ψ̄`:
* `U P U†` is a Pauli for every Pauli `P`. The condition forces its data part to act trivially on the code.
* This property is multiplicative, so it passes to `X̄ = ∏ X_i`.
* Then `|X̄ψ̄⟩|σ'⟩ = |ψ̄⟩|σ''⟩` for every `ψ̄`, which is impossible.

So the "realized by CNOTs" hypothesis can be dropped: every coherent decoder contains a non-Clifford gate.

**The corollary is false as stated.** "For any distance-3 CSS code, `2^r ≥ n + 1 ≥ 8`, so `r ≥ 3` … Toffoli
depth at least 2" assumes non-degeneracy.
* Counterexample: in Shor's `[[9, 1, 3]]` code, the `Z` errors are detected by `r = 2` checks. The nine single
  `Z` errors give only three syndromes, one per block (`checks.py`).
* The indicator is then an AND of 2 bits: Toffoli depth 1.

**`E_ℓ ≥ 2 E_{ℓ−1}` still holds under (A3), for any distance-3 code, by a fan-in argument.**
* The decision "correct position `i`" is invariant under adding codewords of the classical code.
* For the Steane code it depends on at least 3 positions other than `i`. For every `i` and every 2-set `S`
  there is a codeword with `c_i = 1` and `c_S = 0` (`checks.py`).
* With gates of fan-in 3, at least two sequential mixing layers carry that information into class `i`. That
  gives `μ ≥ 2`.
* (A3) then gives `E_ℓ ≥ (μ + 1) E_{ℓ−1} ≥ 3 E_{ℓ−1}` for Steane. The bound `E_ℓ ≥ 2 E_{ℓ−1}` holds for every
  code in which the decision depends on more than `f − 1` other positions.
* The proof should be replaced by this argument. It needs neither Lemma C nor the syndrome count.

### 3.2 Lemma F and its generalizations

**Lemma F is correct.**
* A monomial unitary sends `|x⟩|y⟩` to a phase times `|π(x, y)⟩`, so there is no interference.
* The output distribution depends only on `(|ψ_x|²)`, and stays so after the partial trace.
* For mixed inputs the same holds by polarization: the diagonal of the output is a linear function of the
  diagonal of the input.

**Generalization F1 (monomial).** Such a channel that is exactly a unitary `V` forces `V` to be monomial. If
`V` had two columns `x ≠ x'` with overlapping supports, the input `(|x⟩ + e^{iφ}|x'⟩)/√2` would give an output
distribution that depends on `φ`.

**Generalization F2 (Clifford).** A channel `ρ ↦ Tr_A[U(ρ ⊗ σ)U†]` with `U` Clifford, `σ` arbitrary (purified
on an untouched reference), and no measurement, that is exactly a unitary `V`, forces `V` to be Clifford.
* By Stinespring, `U(ψ ⊗ σ) = Vψ ⊗ j` with `j` independent of `ψ`.
* For a Pauli `P` on the input, `U P U† = Q_S ⊗ Q_A`. Hence `V P V† ∝ Q_S`.

**The online-path refinement is valid.**
* The gates outside the forward light cone of the input form a backward-closed set. They can be moved into
  ancilla preparation.
* So if `V ∉ 𝒢` (with `𝒢` the monomial group or the Clifford group), some gate *in the forward cone of the
  input* lies outside `𝒢`.

**One wording slip:** "a quantum-controlled Clifford is itself non-Clifford". This is false for Paulis:
controlled-`X` is `CNOT`. It is true for the corrections of level-3 gates (controlled-`S`, controlled-`CNOT`),
which is the case used.

### 3.3 Is "some critical path picks up a correction at every level" a proof?

**As written, no.** The note says "*if* that happens at every level". **With F1 and F2 it is a proof under
(A3), for a fixed concatenated code whose transversal group lies in the monomial group (for example
Reed–Muller `[[15,1,3]]`) or in the Clifford group (Steane), up to one gap.** The argument:
* Eastin–Knill: some gate `g` of a universal set is outside the transversal group `𝒯 ⊆ 𝒢`.
* F1 or F2: the level-`ℓ` gadget of `g` has a gate `g' ∉ 𝒢` on its online path. Hence `g' ∉ 𝒯`, so `g'` is
  non-transversal at level `ℓ − 1`.
* Recursion: the same holds for `g'` one level down.
* *Gap:* "non-transversal ⇒ the gadget has a **mixing** layer **on its online path**".
  * A gadget whose online part is class-preserving (a tensor product over classes) could still use offline
    ancillas entangled across classes.
  * That such a gadget cannot implement a non-transversal logical gate exactly, without measurement, is an
    Eastin–Knill statement with entangled ancillas. I believe it, but it is not proved in the note or here.
* Given the gap: (A3) puts an `EC_{ℓ−1}` on the online path at every level. So `τ_K(g) ≥ Σ_{ℓ<K} E_ℓ ≥ K`, and
  a circuit with a gate outside `𝒯` in every layer has depth overhead `Ω(K) = Ω(log log n)`.
* Alternating two codes does not escape. At every level whose code lacks `g` transversally, the same argument
  applies.

## 4. Is the negative verdict too strong?

**(a) Distance `2t + 1` base codes, keeping (A3). This escapes the EC-cost obstruction.**
* Theorem A carries over with `(t+1)`-fold meetings. A level-`(ℓ−1)` block fails only when `t+1` events at
  distinct indices meet.
* Theorem B.1 becomes `p_ℓ ≤ C (N_ℓ p_{ℓ−1})^{t+1}`. So `L_ℓ/(t+1)^ℓ` loses `Σ_j O(m_j)/(t+1)^j`.
* The restart before mixing layers is still needed: `t + 1` events meeting after a mixing layer have a large
  footprint.
* Proposition D becomes: **suitable `m_ℓ` exist iff `Σ_ℓ (E_ℓ/(t+1)^ℓ)^{1/2} < ∞`**. The proof is the same
  AM–GM.
* Under (A3), `E_ℓ ≈ λ^ℓ` with `λ ≈ μ + 1`, where `μ` is the number of sequential mixing layers in the
  coherent decoder (plus lower-order terms from non-transversal Toffoli gadgets). So the criterion holds iff
  `λ < t + 1`, roughly `μ < t`.
* Distance 5 does not reach this: `μ ≥ 2 = t` by the fan-in argument. Distance 7 with a Golay-type decoder
  probably does not either.
* A family whose coherent decoder has depth `O(log n)` while `t = n^{Ω(1)}` would satisfy it. Examples to
  examine: majority-logic or recursively decodable codes. Whether some fixed code does is a concrete,
  checkable design question.
* **This part of the verdict, "δ ≥ 2 defeats the schedule for every `m_ℓ`", should be restricted to
  distance 3.** More generally: to codes with `λ ≥ t + 1`.

**(b) Decoders whose non-linear gates act within one sub-block (class-preserving Toffolis).**
* This removes the non-linear gates from the mixing layers, but not the mixing itself. Syndrome information
  must still move between classes.
* Under (A3) the count is unchanged: `μ` linear mixing layers still need `μ + 1` restarts.
* It does help in (a): the Toffoli gadgets no longer sit in mixing layers, so `λ` is closer to `μ + 1`.

**(c) Lemma P, dropping (A3).** This is the only route that also addresses the data-gate obstruction of §3.3.
The note's description of it as the open crux is right.
* The footprint-2 examples in §6 are consistent with my analysis of the Steane-type decoder (§2).
* The second requirement of Lemma P (propagation through the rest of a long period) remains the hard part.

**(d) Polynomial light cones (§1).** This escapes the EC-cost obstruction but not the data-gate one. It is not
relevant to general QNC¹.

**Net assessment.**
* "Fails as sketched" is correct.
* The decisive obstruction is the data-gate one (§3.3): under (A3) it gives depth overhead `Ω(K)` for any fixed
  code whose transversal group lies in the Clifford or monomial group. It is a proof modulo the
  entangled-ancilla gap.
* The EC-cost obstruction of Proposition D is real for distance 3 but not in general.
* The downgrade of `NoisyP = QNC¹` to "open" is appropriate. The open problem is exactly Lemma P, or a design
  of measurement-free gadgets whose mixing layers can sit inside long periods.

## 5. Corrections requested

| Place | Correction |
|---|---|
| §0.3, §5 | "With Aharonov–Ben-Or-type gadgets, δ ≥ 2 and the criterion fails for every choice of `m_k`": restrict to distance 3 (more generally `λ ≥ t + 1`); add the `(t+1)`-version of Proposition D |
| §5, after Lemma C | "for any distance-3 CSS code, `2^r ≥ n+1`, Toffoli depth ≥ 2": false for degenerate codes (Shor); replace by the fan-in argument of §3.1 |
| §5, Lemma C | can be strengthened to every Clifford decoder (§3.1) |
| §5, "quantum-controlled Clifford is non-Clifford" | not for Paulis; say "controlled non-Pauli Clifford" |
| §5, last paragraph | the chain to `Ω(K)` can be made a proof under (A3) with F1 and F2; state the remaining entangled-ancilla gap |
| §3 | divisibility is a red herring (periods of length at most `m`); the restart is needed only around mixing layers; "reaches every class" holds for fan-out designs, while footprint 2 already suffices for Steane-type decoders |
| §4, "bad" | include the case of one data fault plus one `EC_ℓ` fault |
| §5, after Proposition D | "limit of the proof": tight for worst-case cones, not for polynomial cones |

## 6. What I did not check

* The prior-art table (§1 of the note).
* The Lean estimates (§7 of the note).
* Whether any concrete code family satisfies `λ < t + 1` under (A3): §4(a) is a heuristic estimate, not a
  construction.
* The entangled-ancilla Eastin–Knill statement used in §3.3.
