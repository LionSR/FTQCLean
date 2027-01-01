# The cultivation check at circuit level under memoryless coherent noise

Status: research note, written before formalization. It complements
`docs/research/postselection/cultivation_coherent.md` and `FTQCLean/FT/Magic/Cultivation/CoherentCheck.lean`, which bound
the check stage with an abstract transversal check and a bath; neither is changed here.

* **(proved)** marks a Lean theorem of this library.
* **(argued)** marks a short paper argument given here.
* **(to check)** marks an open point.

## Summary (Dec. 2026): what is proved for the `d = 3` checks

All theorems below are in `FTQCLean/FT/Postselection/`, with no `sorry` and only the axioms
`propext`, `Classical.choice`, `Quot.sound`. "Wrong component" means `|⟨φ, out⟩|` for a code
vector `φ` of `tri7` orthogonal to the magic state `m̄`. The bounds are normalized against `‖m̄‖`
(the output with no fault), not against the accepted norm, except `flagged_relative`.

**Common limits.** One round of the check; exact magic input; the Clifford gates, root `MX` with
reset, partner `MX` and flag `M` are modelled as matrices and postselection; noise acts at fixed
positions after the gate layers (a measurement error is a Pauli just before the measurement);
the `T` layers are uniform `T^{⊗7}`. For Fig. 8 of Chan et al. the `T`/`T†` pattern differs by `S`
on three qubits; the referee's argument that this changes nothing is written down, not proved
(`FlaggedCertificate`, "The `T` convention"). The input preparation and the final stabilizer
measurements are not modelled.

**GSJ double-cat check** (Gidney, Shutty, Jones, arXiv:2409.17595; 13 qubits, 606 fault terms).
* `CheckGSJ.single_fault`: no single fault term leaves a wrong component.
* `CheckGSJBound.gsj_bound`: coherent faults `∑_S c_S out_S`, `‖c_S‖ ≤ q^{#S}`, `606 q ≤ 1`:
  wrong component `≤ e (606 q)² ‖φ‖ ‖m̄‖`.
* `CheckGSJWitness.wrong_pair`: two faults give the wrong component `8 = ‖m̄‖²/2`, so `q²` is
  attained (the double check has fault distance 2 for `T`, as Chan et al. found).
* `CheckGSJAccepted.accepted_close` (an instance of `accepted_close_of`, any number of terms):
  the accepted magic component is within `e (606 q) ‖m̄‖²` of `‖m̄‖²`.

**Z-flagged check** (Chan, Strikis, Sun, Cai, arXiv:2609.17706 v3, Sec. 6, Fig. 8; 15 qubits,
912 fault terms, 6 of them extra flag locations).
* `FlaggedPairs.pair_ok` (with `FlaggedCertificate.singles_ok`): kernel certificates that every
  single fault and every pair of distinct faults is rejected or harmless (finer `T`-expansion
  test, `CheckFine.wrong_eq_zero_fine`).
* `CheckFlaggedBound.flagged_bound`: same expansion, `912 q ≤ 1`: wrong component
  `≤ e (912 q)³ ‖φ‖ ‖m̄‖`.
* `CheckFlaggedWitness.wrong_triple`: three faults give `8`, so `q³` is attained;
  `out_empty`: with no fault the output is `m̄`; `flagged_relative`: with `c_∅ = 1`,
  `|⟨φ, out⟩| (1 - e·912 q) ‖m̄‖² ≤ e (912 q)³ ‖φ‖ ‖m̄‖ |⟨m̄, out⟩|`.

**Over-rotated `T` gates** (`T ↦ T e^{iεZ}`, ideal Clifford part).
* `CheckOverRotation.rot_bound`: `|sin ε_j| ≤ s`, `14 s ≤ 1`: wrong component
  `≤ e (14 s)³ ‖φ‖ ‖m̄‖`.
* `CheckOverRotation.wrong_Z`: three rotations (two after the first `T` layer, one before the last)
  give `16 = ‖m̄‖²`, so `sin³ ε` is attained. Numerically 28 of the 364 triples are harmful, no
  pair is.

**Coherent noise at every location.**
* `CheckCoherent.coherent_bound`: any locations at the fault positions with operators
  `a_ℓ 1 + ∑_{k ∈ tm_ℓ} b_{ℓk} P_k`, `‖a_ℓ‖ ≤ 1`, `‖b_{ℓk}‖ ≤ q`, `M = ∑ #tm_ℓ`, `M q ≤ 1`:
  wrong component `≤ e (M q)³ ‖φ‖ ‖m̄‖`.
* `CheckCoherentPhys.coherent_phys`: the instance with one location per CNOT (15 two-qubit Paulis),
  per idle live qubit (`X`, `Y`, `Z`) and the 14 `T` over-rotations (`Z`), `M = 926`; every
  location operator unitary, coefficients `≤ q` (`q ≥ |sin ε|` for the rotations), `926 q ≤ 1`:
  wrong component `≤ e (926 q)³ ‖φ‖ ‖m̄‖`. `‖a_ℓ‖ ≤ 1` is proved from unitarity (`norm_a_le`).
* `CheckCoherentUnitary.coherent_unitary`: arbitrary unitaries `U_ℓ`, each supported on the
  qubits of its location (the 14 over-rotation locations carry an arbitrary one-qubit unitary,
  e.g. `e^{iεZ}`), every Pauli coefficient `tr(σ_v U_ℓ)/2^15`, `v ≠ 0`, of modulus `≤ q`,
  `954 q ≤ 1`: wrong component `≤ e (954 q)³ ‖φ‖ ‖m̄‖`. The Pauli expansion of `U_ℓ` is derived:
  coefficients outside the location vanish (`coef_zero`, from the span of supported Paulis), and
  the nonzero Paulis on the location are exactly its fault terms up to phase (`exists_fault`,
  `symp_inj`). So no expansion is assumed any more.

* `CheckCoherentAccepted.accepted_ge` and `unitary_relative`: under the same hypotheses, the
  accepted magic component is `≥ (1 - 954 q² - e·954 q) ‖m̄‖²` (Parseval for each location gives
  `|a_ℓ|² ≥ 1 - #terms·q²`), so `|⟨φ, out⟩| (1 - 954 q² - e·954 q) ‖m̄‖² ≤ e (954 q)³ ‖φ‖ ‖m̄‖
  |⟨m̄, out⟩|`. The noise is unitary and memoryless on the system only; mixtures of such
  unitaries follow by convexity, which is not stated as a theorem.

**Constants.** The factors `606`, `912`, `926` count all fault terms; they make the bounds
useless at realistic `q` (e.g. `912·10⁻³ ≈ 0.9`). A sharp constant needs the number of harmful
triples, which is not computed. For the over-rotations alone the constant is `e·14³ ≈ 7.5·10³`.

**Prior work.** Chan et al. (2609.17706) and Gidney–Shutty–Jones (2409.17595) simulate uniform
depolarizing Pauli noise (GSJ with the `T → S` proxy); Chan et al. propagate Pauli faults through
the real `T` layer and found the degraded fault distance 2 of the double check and its repair by
`Z` flags, which the Lean theorems confirm for coherent expansions. Hines et al. (2603.18457)
simulate coherent `Z`-type gate errors in the `S` proxy. Balada Gaggioli–Mareček (2611.24852,
App. B.2, Prop. 16) give a harmlessness criterion for coherent Kraus operators but state that
their fault distances assume Pauli noise. We found no earlier bound of the wrong-magic amplitude
by a power of the coherent error tied to the fault distance (§12; three follow-ups were only
keyword-searched).

## 0. Question and answer

**Question.** In cultivation, the check `M = H_XY^{⊗n}` is measured by a circuit:
`T†^{⊗n}`, then a measurement of `X^{⊗n}` through an ancilla fan-out, then `T^{⊗n}`. Coherent
faults between the `T` layers become non-Pauli. Fan-out faults become hooks. Does the
weight-based fault-distance argument survive?

**Answer.** Yes, if fault distance is counted in the algebra the library already uses:
`Cultivation.checkSpan M S`, the operators supported on `S` together with those operators
times `M` **(argued)**. Pauli-specific counting, or the Clifford proxy `T → S`, is not enough.
Whether the published `d = 3` circuit has distance 3 in this count is a finite check that I
have not done **(to check)**.

1. **Faults between `T` layers.** A fault `D` on a set `A` of sites, conjugated through
   layers of single-qubit gates, stays supported on `A` with the same norm. It therefore lies
   in `checkSpan M A`, as does its expansion in Paulis on `A`. In that expansion there are at
   most `4^{|A|}` terms, each coefficient at most `‖D‖`.
2. **Hooks.** In the `X`-frame, a fan-out fault on the ancilla gives `X_B` on the data
   qubits `B` that follow it. Back in the original frame it is

   `T^{⊗B} X_B T†^{⊗B} = H_XY^{⊗B} = M · H_XY^{⊗Bᶜ}`,

   using `T X T† = (X + Y)/√2 = H_XY` and `H_XY² = 1`. Hence
   `H_XY^{⊗B} ∈ checkSpan M B ∩ checkSpan M Bᶜ`. **A hook counts as `min(|B|, n − |B|)`
   sites.** It is not a Pauli: it is the superposition of the `2^{|B|}` Paulis
   `X_C Y_{B∖C}`. The proxy `S X_B S† ∝ Y_B` keeps only one of them. So the proxy's fault
   distance does not imply the true circuit's.
3. **Logical errors before the last check are erased.** In the code space the accepted check
   is the projector onto the magic state. A logical error that occurs before a check is
   projected back onto `|m̄⟩`, and only lowers the acceptance. This is the content of the
   library's `Cultivation.run_postselect` **(proved)**: with faults in `checkSpan M S`,
   `|S| < d`, the code-space part after a final `+1` check is a multiple of `proj M ψ`.

So for `n = 7` a single fan-out fault can have `min(|B|, 7 − |B|) = 3 = d`. For example, a
fault after the third or fourth target of a single fan-out chain. Such a fault is outside the
hypothesis `|S| < d` of `run_postselect`. The construction of Gidney, Shutty and Jones checks
twice ("double checking") and uses a specific circuit. Whether every single fault lands in
`checkSpan M S` with `|S| ≤ 2` **(to check)** must be read off their circuit.

## 1. What the library already proves, and what is missing

* **`CultivationCoherent.stage_bound`** **(proved)**.
  * Its setting: single-site slots, faults in `checkSpan`, hook faults as "operator on the
    site times `M`", ideal check projectors, and any bath.
  * Its conclusion: the normalized accepted output is within
    `C(L, d) (2eq)^d / (1 − ((1 + q)^L − 1))` of a correct output.
  * It needs `(1 + q)^L − 1 < 1`, that is `L q ≲ ln 2` for the **whole stage**. That is
    necessary with a bath: `CoherentNoThreshold` shows that long postselected stages can
    accept only failing runs.
* **Not covered there:**
  * the circuit-level check (§0);
  * misreported outcomes;
  * size-independence: a bound that stays valid for many rounds, with only a per-round
    condition.
* **`MemorylessPostselection.memoryless_bound`** **(proved)**.
  * Without a bath, it bounds the accepted error **multiplicatively**, with per-round
    hypotheses `η ≤ 1/32` and `M (16η)^d ≲ 1`, for any number of rounds.
  * It is instantiated for the repetition code (`RepetitionCircuit`) and has the general
    stabilizer machinery (`StabilizerSectors`).
  * But it assumes good rounds of the form `S ⊗ 1`, so it does not yet cover a check.

The combination is new as far as I can tell: a memoryless, multiplicative bound for a
cultivation stage with the check at circuit level.

## 2. The target theorem

**Stage.** The `[[7,1,3]]` color code with `M` repetitions of:

1. the check circuit of §0, postselected on `+1`;
2. a stabilizer round, postselected on trivial syndrome.

The input is `|m̄⟩` up to an error of amplitude `ε₀`.

**Noise.** It is memoryless. Each location is `G_ℓ + D_ℓ`, where `D_ℓ` acts on the
location's support with `‖D_ℓ‖ ≤ q`. Readouts carry misreports as in `RepetitionCircuit`.

**Constants.** `L` is the number of locations per repetition. `T` is the largest number of
Pauli terms per location: 4 for one site, 16 for two. Then `η = 4 T L q` and `ν = 1`. The
distance is `d_f`, the fault distance of one repetition counted in `checkSpan` sites with
fault units (§0). It is `3` if the finite check of §0 succeeds.

**Target (conjecture).** If `η ≤ 1/32`, then the accepted unnormalized output `v` satisfies

`‖(Π_0 − Π_m̄) v‖ ≤ C · (M (16η)^{d_f} + ε₀ · (16η)^{?}) · ‖Π_0 v‖`,

with `C ≈ 4 c₁ (d_f + 4)`. The accepted infidelity is the square:
`O(M² (TLq)^{2 d_f})`, which is `p^{d_f}` per repetition for `p = q²`. Coherent addition
gives `M²` in place of `M`.

**Comparison with `stage_bound`.** That bound needs `L_total q ≲ 1`. This one needs only
`L q ≲ 1/(128 T)` per repetition, and degrades linearly in `M`.

## 3. What is missing, in order

* **(E1) Slice-dependent good parts** (≤ 300 lines; next after this note).
  * In the magic basis, a check repetition acts on the code sector as `1 ⊕ 0`.
  * In a junk sector `s` with `2 jw(s) < d`, it acts as `π_s` on syndromes, times a diagonal
    logical operator (`H_XY` up to a sector phase).
  * So the good part has a different graded operator `S^{(i)}` on each logical slice `i`.
    `GradedLeakage.slice_run` and Lemma 3 must allow this; only the `i₀` slice needs
    `IsGood`.
* **(E2) The code-sector measure** **(to check)**.
  * `memoryless_bound` controls `l1 (qv i₀ ·)` over all sectors.
  * Its second term has exponent `⌈(d+1)/2⌉ = 2` for `d = 3`: junk of weight about `d/2`
    whose logical label is ambiguous.
  * For `Π_0`, only the `M (16η)^d` term should remain. This needs a refined bootstrap.
* **(E3) The frame action of `M`.** Done (`CheckFrame`, `CheckSteane`); see the status note at
  the end of §8.
  * `M` normalizes the self-dual, doubly even stabilizer. It maps the syndrome space `s` to
    `π(s)` and preserves junk weight.
  * `M dec(s) M† = dec(π s) N_s`, with `wt N_s ≤ 2 jw(s)`. So for `2 jw(s) < d` its logical
    part is `H_XY` up to a phase, by the argument of
    `StabilizerSectors.logicalAction_toSymp_eq_zero_of_lt`.
  * About 250 lines.
* **(E4) The hook enumeration** of §0, for the actual circuit.
  * It needs the circuit written down: fan-out order, double checking.
  * It is decidable for `n = 7` without `native_decide`, using `checkSpan` membership of
    `H_XY^{⊗B}`.
  * This is the step that decides whether `d_f = 3` at circuit level.
* **(E5) Misreports in the check.** A misreported `+1` keeps a `−1` component. In the
  configuration expansion this is a fault term `m Π_−`, with `Π_− = (1 − M)/2 ∈ checkSpan M ∅`.
  So it counts as a fault unit on no site, which seems too cheap. In `checkSpan` terms it
  should cost one unit with empty support **(to check that the count stays right)**.

## 4. Literature (checked for this note)

* **C. Gidney, N. Shutty, C. Jones,** arXiv:2409.17595. Numerical; depolarizing circuit
  noise; Clifford proxy for `T`. No coherent-noise analysis. The existing note says the same.
* **arXiv:2603.18457.** Coherent and non-Pauli circuit noise, numerical. Cultivation on the
  `d = 3` color code with a double logical-`H` check, using an `S`-state proxy. It finds
  coherent errors worse than their twirls in early cultivation.
* **QuasiStim, arXiv:2610.15975.** Numerical; reports that Pauli twirling underestimates the
  cultivation logical error rate under coherent rotations.
* **Hardware experiments** (e.g. arXiv:2512.13908, arXiv:2611.00404, and the Google Willow
  cultivation experiment). They certify the accepted fidelity by kickback tomography. In one
  case the support is only numerical: the tomography circuit has distance 2.
* The existing note lists further papers read in full (2610.06828, 2611.04909, 2003.03049,
  1410.7808, 2410.07327) and finds no theorem bounding the accepted magic-state error under
  coherent noise.

**Novelty.** Neither search found a rigorous bound on cultivation's accepted error under
coherent noise, apart from this library's `CultivationCoherent.stage_bound` (abstract check,
size-limited). A memoryless multiplicative bound with the check at circuit level would be new.
Its scaling, amplitude `q^{d_f}`, is the expected one; the content is the rigorous,
size-independent, circuit-level form. The hook observation of §0 is a statement about how to
count, not a claim about a defect in the published circuit. It becomes a finding only if (E4)
fails for that circuit.

## 5. The published `d = 3` check: exact single-fault enumeration

**Status (added after §7): this is a known result.** T. Chan, A. Strikis, Z. Sun and Z. Cai,
*Diagnosing and Restoring the Degraded Fault Distance of Magic State Cultivation*,
arXiv:2609.17706 (September 2026), report it first, with the same mechanism. Sections 5–6
are an independent re-derivation, not a new finding (see §7).

**The circuit.** It is `make_chunk_d3_double_cat_check()` in
`src/cultiv/_construction/_cultivation_stage.py` of github.com/Strilanc/magic-state-cultivation,
read verbatim. The repository version uses `S_DAG … S` (the Clifford proxy). The `T` version is
the same circuit with `T† … T`, as the caption of Figure 7 of arXiv:2409.17595 prescribes.
* Data qubits `0,3,5,7,8,10,11`. Partners `1,2,4,6,9,12`, prepared in `|+⟩`. Data `10` has no
  partner.
* Forward half: `CX 1 0 9 8 6 7 4 5 2 3 12 11`, `CX 3 1 5 6 9 12`, `CX 5 3 9 10`, `CX 5 9`,
  `MX 5`.
* Then `RX 5` and the time-reversed half. The partners are measured in `X`.
* The double check is the forward half followed by its time reverse. The partners act as
  flags. Every outcome is postselected on `+1`.

**The computation.** `postselection-scripts/gsj_d3_check.py` and `gsj_d3_twofault.py` do an
exact state-vector computation on 13 qubits.
* **Input:** the encoded magic state, the `+1` eigenvector of `(G X G†)^{⊗7}` in the code,
  for `G = T` or `S`.
* **Ideal circuit:** it accepts with amplitude 1 and returns the input.
* **Faults:** every single Pauli fault is injected, 702 in all. These are `X, Y, Z` on every
  qubit after every layer (which covers idles), and all 15 two-qubit Paulis after every CNOT.
  Faults on a qubit just measured are skipped.
* **Analysis:** the accepted output is decomposed by syndrome. Each syndrome component is
  decoded with the least-weight representative, which has weight at most 1 per Pauli type.
  The script flags a wrong logical state in a sector of junk weight at most 1.

**Result.**
* **S proxy:** 0 of 702 single faults leave a wrong logical state in a sector of junk weight
  `≤ 1`.
* **`T` circuit:** 32 do. All are `X` faults in the middle of the check on data `3`, data `5`
  or partner `9`, including on the two-qubit gates (e.g. `X3` after `CX 3 1 5 6 9 12`).
* **Mechanism:** the fault spreads through a partner. For example, `X3` mid-check propagates
  as `CX 3→1` then `CX 1→0` to `X_0 X_3` on the data. In the `X`-frame it is invisible to
  the check and to the flags. The final `T` layer turns it into `H_XY,0 H_XY,3`, a weight-2
  non-Pauli operator. The proxy instead turns it into `Y_0 Y_3`. With the least-weight
  correction, `Y_0 Y_3` completes to a `Ȳ`-type logical, which fixes the proxy's state
  `S|+⟩`. The `T` circuit also produces `X_0 X_3`, which completes to `X̄`, and that does
  not fix `T|+⟩`.
* **Explicit two-fault failure** (`gsj_d3_twofault.py`): an `X` on data `3` after the second
  CNOT layer of the forward half, then an `X` on data `7` after the check. The ideal
  stabilizer round accepts this with code-space component `0.354 |m̄⟩ + 0.354 |wrong⟩`, so
  the accepted infidelity is `1/2`. With `S` in place of `T`, no Pauli on any data qubit after
  the check gives any wrong-logical component.

**What this means.** In `checkSpan` counting each of these single faults costs 2 sites. That
is allowed **before** a later check, since `run_postselect` needs `|S| < d = 3`, and the next
check would erase the error. But when this double check is the **last** check, one more fault
after it completes a logical. So:
* **A stage that ends with this `d = 3` check has fault distance 2** for the magic state in
  the `T` circuit. Examples are the `d = 3` cultivation of hardware experiments, followed by
  stabilizer rounds or escape.
* **The `S` proxy shows 3.** The proxy's distance depends on the specific Pauli `Y_0 Y_3`,
  which the `T` gate does not produce.
* **The mechanism is not specific to coherent noise.** A stochastic `X` fault followed by the
  real `T` layer gives the same superposition, so the `p²` term exists under depolarizing
  noise with real `T` gates.

**Caveats.**
* **The `d = 5` protocol.** There, the last check is `make_chunk_d5_double_cat_check()`. Errors
  before it are erased (§0, point 3). Whether the `d = 5` check has the analogous defect
  (single faults acting as weight `≥ 2` operators that a further 2 or 3 faults complete to
  a logical) is not checked. It needs 30+ qubits, so a Pauli-frame computation with the
  final `T`-layer expansion is needed rather than a state vector.
* **Consistency with GSJ's numerics.** At `p = 10⁻³` a `p²` term with a small coefficient can
  coexist with their Figure 13 ratio `T ≈ 2 × S` at `d = 3`. Their Assumption 3.1 warns that
  the proxy "will clearly break if the noise strength is made substantially lower". The
  finding is consistent with that warning and gives a concrete mechanism. It is not a claim
  that their reported numbers are wrong.
* **What the experiments ran.** I have not checked whether hardware experiments used exactly
  this circuit with `T` gates.

## 6. The `d = 5` double check, and what follows the last check

**What follows the last check.** The source is `_integration.py`, function
`make_end2end_cultivation_circuit()`. For both `dcolor = 3` and `dcolor = 5` the chunk list is
`[*inject_chunks, *make_color_code_to_big_matchable_code_escape_chunks(...)]`.
* The injection chunks end with `make_chunk_d3_double_cat_check()` for `d = 3`, and with
  `make_chunk_d5_double_cat_check()` for `d = 5`.
* The escape chunks are, in order:
  * a reflow;
  * growth of the color code into a hybrid color/surface code;
  * one transition round, then `r_growing − 1` hybrid rounds;
  * a transition to the matchable code, then `r_end` rounds.
* No further logical check follows, so the last double check is the last projection onto the
  magic state.
* The escape stage carries no postselection flags; `_integration.py` asserts that no flow
  is flagged postselect. How shots are discarded after the cultivation detectors (gap
  postselection) is in decoding code I did not read.
* An error that is an undetectable logical of the color code just after the last check
  cannot be detected by any later stabilizer round.

**Method** (`gsj_frame_check.py`). Between the first `S†`/`T†` layer and the last `S`/`T`
layer the check is Clifford, so the script uses a Pauli frame for it.
* The root `MX` and the partner `MX` are postselected on `+1`: a frame with `Z` on a
  measured qubit is rejected.
* A surviving frame `X^a Z^b` becomes `G X^a Z^b G†` after the final layer. For `G = S` this
  is one Pauli. For `G = T` it is the superposition of the `2^{|a|}` Paulis `X^a Z^{C⊕b}`.
* The state before the final layer is fixed by the `Z`-stabilizers and by `X^n`, since
  `G X^n G† = M` fixes the input. So `a` and its complement act alike, and the script takes
  the larger of the two bounds.
* The completion cost `k` is the least number of further single-qubit faults that make a
  component an undetectable logical in a harmful class. The harmful classes are
  `{X̄, Z̄}` for `S`, whose state is a `Ȳ` eigenstate, and `{X̄, Ȳ, Z̄}` for `T`.
* **Validation.** On `d = 3` the method reproduces the exact state-vector result of §5:
  `T` gives `2`, `S` gives `3`, with the same fault.
* **Exactness** (`gsj_frame_verify.py`). Since the cost counts components without
  cancellation, every small completion is checked exactly on the data qubits: 7 qubits, or
  `2^19` amplitudes for `d = 5`.

**Results.**

| check | `S` proxy: least `1 + k` | `T`: least `1 + k` | verified example (`T`) |
|---|---|---|---|
| `d = 3` | 3 | **2** | `X3` mid-check (after `CX 3 1 5 6 9 12`), then `X7` after the check: accepted, wrong amplitude `0.354`, right `0.354` |
| `d = 5` | 5 | **4** | `X3` after the second forward CNOT layer, then `X` on data `24, 31, 7` after the check: accepted, wrong amplitude `0.478`, right `0.148` |

* For `S` each surviving frame gives a single Pauli, so its cost is exact (given the `X^n`
  equivalence) and needs no state-vector check. At `d = 3` it agrees with the exact §5 result.
* For `T`, 27 completions with 3 extra faults are verified at `d = 5`, coming from `X` faults
  on data `3` or partner `12` after the second CNOT layer, among others.

**Reading.** With real `T` gates, the last double check of each protocol leaves the magic
state with fault distance one less than the Clifford proxy reports:
* `d = 3`: 2 instead of 3;
* `d = 5`: 4 instead of 5, counting faults in the last check and after it.

The mechanism is the same at both distances. An `X` fault in the check's `X`-frame is
invisible to the root and the flags. The CNOT tree spreads it onto two data qubits. The real
`T` layer then turns it into the superposition `H_XY^{⊗B}`, whose `X`-type components complete
to harmful logicals with one fault fewer than the proxy's `Y`-type component.

**Caveats.**
* **Scope.** These are upper bounds on the fault distance from single check faults. Pairs of
  check faults were not enumerated. They could lower the distance further, not raise it.
* **Model.** The fault model is Pauli faults at every location. A coherent fault is a
  combination of these, and the mechanism needs no coherence.
* **Consistency with GSJ.** GSJ's headline numbers come from the `S` proxy, under their
  Assumption 3.1. That assumption is checked against state-vector simulation of `T` only at
  `d = 3` and `p = 10⁻³`. A distance-4 term at `d = 5` would appear as `p⁴` with a small
  coefficient. Whether it changes their numbers at `p = 10⁻³` is not computed here.
* **Independent check.** The circuits were transcribed from the repository source by hand.
  An independent re-derivation is in progress in another session.

## 7. Prior work, quantitative size, and the fix

**Prior work: the defect is known.**
* **Chan, Strikis, Sun and Cai,** arXiv:2609.17706 (v1 15 Sep 2026, v3 30 Sep 2026).
  * They find that "distance-3 (-5) T-state cultivation has fault distance 2 (3)", while the
    `S` proxy keeps 3 (5).
  * Their mechanism is the one of §5: Pauli `X` hook errors pass through the CNOTs and then
    the physical `T` gates, becoming non-Pauli products of `H_± = (X ± Y)/√2`. These flip no
    detector with probability `1/4` and rotate the logical state.
  * They count 4 malignant 2-fault configurations at `d = 3`, and 3 three-fault and 601
    four-fault configurations at `d = 5`.
  * They note that GSJ's Figure 7 measures `H_+^{⊗7}`, which is logically `H_−`.
  * They report that Wan and Zapirain corroborate the fault distances.
* **Our results agree with theirs.**
  * `d = 3`: fault distance 2, with an explicit pair.
  * `d = 5`: at most 4 from *single* check faults plus later data faults. Their 3 uses
    configurations with more than one fault in the check, which §6 did not enumerate.
* **Exact simulations with real `T` gates** confirm a large gap at `d = 5`.
  * SOFT, arXiv:2512.23037: `4.59·10⁻⁹` at `p = 10⁻³`, against the proxy-based `6·10⁻¹⁰`
    (factor 7.65); factor 7.85 at `5·10⁻⁴`.
  * Clifft, arXiv:2604.27058: a T/S ratio near 15 at `d = 5`, about 30 at `p = 5·10⁻⁴`, for
    injection and cultivation. In the end-to-end protocol, escape-stage failures mask the gap
    at low gap thresholds.
  * Wan, Zhong and Zapirain, arXiv:2509.08658 (Quantum 2026): about `10⁻⁶` at `p = 10⁻³` for
    `d = 3` with real `T` gates, and a ratio of about 2 to the proxy.

So §5–§6 are an independent re-derivation, by exact state vector (`d = 3`) and by Pauli frame
with an exactly verified `T`-layer expansion (`d = 5`), of a result already published. That
the Clifford proxy hides it was also already known.

**Size at `d = 3`** (`gsj_d3_rate.py`).
* **Noise model:** GSJ's uniform depolarizing noise (their Figure 18: DEP1 after
  single-qubit gates and idles, DEP2 after CNOT, ZERR after `RX`, `DEP1·MERR` on
  measurement).
* **What is counted:** the exact `p²` coefficient of the accepted wrong-logical probability
  from faults in the final double check, plus the `T` gate error and `W` idle layers on the
  data after it.

| `p` | `W = 0` | `W = 2` | GSJ `T` estimate (ungrown, = 2 × `S`) | real-`T` simulation |
|---|---|---|---|---|
| `10⁻³` | `6.1·10⁻⁸` | `1.8·10⁻⁷` | `6·10⁻⁷` | `≈ 10⁻⁶` (Wan–Zhong–Zapirain) |
| `5·10⁻⁴` | `1.5·10⁻⁸` | `4.6·10⁻⁸` | not reported | — |

* **The coefficient.** All of it comes from a check hook followed by a later data fault;
  pairs inside the check contribute nothing. The coefficient is `0.06–0.18 p²`.
* **At `p = 10⁻³`.** The term is 10–30 % of the total `d = 3` `T` error. That is consistent
  with GSJ's observation that `T ≈ 2 × S` at `d = 3`, with the ratio growing as `p` falls.
* **At `p = 5·10⁻⁴`.** The `p²` term dominates the `p³` terms once `p` is a few times
  smaller.
* **Acceptance.** These fault pairs flip no detector, so the effect on the acceptance rate is
  of order `p²` and negligible against the stage's `O(Lp)` discard.
* **`d = 5`.** I have not computed the leading coefficient. The published exact simulations
  (SOFT, Clifft) already measure the total effect, a factor of about 8–15 at `10⁻³`–`5·10⁻⁴`.

**The fix** (from arXiv:2609.17706; not re-derived here).
* **Design.** Chan et al. add `Z` flags inside the CNOT tree of the double check:
  * `d = 3`: 2 flag qubits and 4 CNOT layers;
  * `d = 5`: 13 flag qubits and 2 layers, one flag between consecutive pairs of the GHZ
    tree.
* **Effect.** The pre-escape logical error rate goes from `Θ(p³)` to `Θ(p⁵)` at `d = 5`. At
  `p = 10⁻³` that is a factor 4.9, for 1.36 times more attempts per kept shot. At
  `5·10⁻⁴`, for their three-round variant, it is 10.9 times better for 1.17 times more
  attempts.
* **Connectivity.** The flags are next-nearest-neighbour; the authors do not intend them to be
  implemented verbatim.
* **Alternatives.** Single checks (Itogawa et al.; Sahay et al.) also avoid the degradation,
  at higher spacetime cost and with non-local connectivity.

**Consequence for this research line.** What remains open is the part on our side:
* a *rigorous* bound for a cultivation stage under coherent noise, in the slice-dependent
  extension E1 of `memoryless_bound`;
* with the fault distance counted by supports in `checkSpan`, which handles the `H_±` hooks
  automatically (§0).

The target theorem of §2 should use the corrected fault distance: 2 at `d = 3`, 3 at `d = 5`
for the GSJ circuit, or 3 and 5 for the flagged circuits of Chan et al.

## 8. The exponent: `⌈d/2⌉` over all sectors, `d` in the code sector (E2)

This section is now **proved** in Lean: `SlicedRounds.sliced_bound` and
`SlicedRounds.sliced_bound_code`.

**Where `⌈d/2⌉` comes from.**
* `l1` sums the wrong-logical part over *all* syndrome sectors. In a junk sector of weight
  `w`, the label "wrong logical" is relative to the least-weight representative of the
  syndrome.
* Faults of weight about `d/2` in the last round can produce a junk state of weight about
  `d/2` whose label is wrong. The error plus its least-weight correction is then a logical.
  The bad-part bound of Lemma 4 (`norm_bad_le`) gives such a component amplitude
  `(16η)^max(d − w, w)`, which is smallest, `(16η)^⌈d/2⌉`, at `w ≈ d/2`.
* This is the "final unprotected step" of threshold proofs (AGP): the last round is
  decoded, not checked. It is an honest bound for a protocol that ends by decoding the
  final syndrome.

**Why the code sector has the full exponent `d`.**
* After an ideal final syndrome measurement, only the no-syndrome sector is accepted.
* A wrong component made at junk weight `w` costs `η^{d − w}`. Returning it to the code
  sector without being detected costs at least `η^w`, because the off-diagonal blocks are at
  most `η^{|w − w'|}` and any path from `w` to `0` crosses every intermediate weight.
* In fault language: an undetected error of weight `< d` acts on the code space as a
  stabilizer, so a wrong logical state on the accepted branch needs at least `d` fault units.
* In the proof, the erased slices are tracked in the leakage norm
  `N(z) = Σ_w (4η)^{wt w} ‖z_w‖`. Its value bounds the code-sector component.
  * A killed round contracts `N` by `ρ + 1/3 + 1/255`, by the column sums of
    `GradedLeakage`.
  * One round's bad injection has `N ≤ 2νX(d + 2)(16η)^d`, since
    `(4η)^w (16η)^max(d − w, w) ≤ (16η)^max(d, 2w)`.
* With the magic slice's no-syndrome norm decaying at most by `23/25` per round, the
  induction closes at `N(q_n) ≤ (16/5) β₂ Y_n`, with `β₂ = (16/5) ν (d + 2) (16η)^d`.

**Result.** For any number of rounds, the accepted wrong logical amplitude is at most
`(256/25) ν (d + 2) (16η)^d` times the accepted norm. The accepted infidelity is its square,
`O((16η)^{2d})`, and there is no factor `M`.
* For the GSJ circuits, with fault distance counted in supports (§0), `d = 2` at `d = 3` and
  `d = 3` at `d = 5`.
* For the flagged circuits of Chan et al., `d = 3` and `d = 5`.

**Not checked numerically.** The repetition-code instance (`RepetitionInstance`) uses rounds
of the form `S ⊗ 1`, with no erased slice, so it is not an instance of the sliced bounds.
A cheap numerical check would need a check round.

**Status (added later).** E3 and Option A are done: `CheckFrame`, `CheckRound`, `CheckMagic`,
`CheckInstance.check_rounds_bound`, `CheckSteane.steane_check_bound`. **They are vacuous.** In
`CheckRound.roundDec` the ideal check `(1 + U)/2` is the last operation on the data. On the code
sector it is the rank-one projector `W diag(1_{i₀}) Wᴴ`, so the bounded component `qv i₀` of the
code sector is identically `0`, for every `q` and every number of rounds (vacuity audit round 9,
`audit_vacuity_2026-12-25.md`). A meaningful instance needs faults after the last check, or
the check as a circuit. The latter is plan B (§10): `CheckGSJBound.gsj_bound` puts the faults
inside the check circuit, and there two faults give a wrong component `‖m̄‖/2`
(`CheckGSJWitness.wrong_pair`, proved in Lean; also `postselection-scripts/gsj_lean_model_check.py`),
so that bound is not vacuous.

## 9. Plan: a rigorous coherent-noise bound for one cultivation stage

This is a plan; nothing in it is proved yet.

**Target.** An instance of `SlicedRounds.sliced_bounds` / `sliced_bound_code` for repeated
rounds of the `[[7,1,3]]` color code, where one round is
`(stabilizer round, postselected on trivial syndrome) ∘ (H_XY check, postselected on +1)`.
The faults are coherent, with norm at most `q` per location. The fault distance is the honest
one: 2 for the GSJ check circuit, 3 for the flagged circuit of Chan et al.

### 9.1 The logical basis and the slices

* **Code sector.** The ideal round acts in the magic basis `{|m̄⟩, |m̄⊥⟩}`, the eigenbasis of
  the logical `H_XY`, as `diag(1, 0)`: the check keeps `|m̄⟩` and erases `|m̄⊥⟩`. Junk is
  removed by the ideal stabilizer round. So the ideal round is slice-diagonal, with
  `S^{(m)}_{00} = 1`, `S^{(⊥)}_{00} = 0`, and zero junk blocks.
* **Good parts.** These are the configurations with fewer faults than the bad threshold:
  their block from `w` to `w'` has fewer than `f − w − w'` fault units. They must be
  slice-diagonal too.
  * A good configuration acts on the logical qubit by a phase times the ideal check's
    logical action in the sector it passes through.
  * For sectors with `2 jw(s) < d`, that action is `H_XY^L` up to a sector phase, which is
    diagonal in the magic basis (E3 below).
  * For `[[7,1,3]]`, every nonzero syndrome has `jw ∈ {1, 2}`. Sectors with `jw = 2` fail
    `2 jw < 3`. Blocks through them must be shown to be bad, i.e. to cost
    `≥ f − w − w'` faults, or the check's action there must be computed explicitly (64
    syndromes; a finite check).
* **Normalization.** As in `RepetitionInstance`, the good part is normalized by the
  no-syndrome amplitude `α` of the magic slice. The orthogonal slice is killed exactly at
  `w₀` in the ideal round, and its good part is `O(η)` from faults, which fits `Killed`
  (diagonal at most `ρ`).

### 9.2 E3: the frame action of the transversal check

`M = H_XY^{⊗7}` is a Clifford that normalizes the self-dual, doubly even stabilizer.
* `M X M† = Y` and `M Z M† = −Z` per qubit, so `M S M† = S` and the syndromes are
  permuted, `s ↦ π(s)`.
* In `StabilizerSectors` coordinates, `M dec(s) M† = ± dec(π s) N_s` with `N_s` in the
  normalizer and `wt N_s ≤ 2 jw(s)`. So `M` is weight-preserving on sectors, and for
  `2 jw(s) < d` its logical part is `H_XY^L` times a sign, by
  `logicalAction_toSymp_eq_zero_of_lt`.
* Needed in Lean:
  * the Clifford action of `M` on Pauli frames (a symplectic map on `Symp ι F2`; the library
    has `Clifford/` and `PauliAut`);
  * its commutation with `toMatrix`;
  * the induced map on decoded coordinates.
* Estimate: about 250 lines, depending on how much of `Clifford/` applies to
  `StabCode.Frame`.

### 9.3 Faults and their verification

**Option A: ideal check gadget.** The check is the abstract projector `(1 + M)/2`, as in
`FT/Magic/Cultivation/CoherentCheck`.
* **Faults.** Coherent single-qubit faults on the data before and after each check, the
  stabilizer round with misreports as in `RepetitionCircuit`, and faults on the check's
  outcome.
* **No hooks.** The fault distance is the code distance, 3, from `StabilizerSectors` (FD1),
  (FD2) and E3.
* **Verification.** By the same scheme as the repetition instance:
  * the configuration expansion with 4 Pauli terms per data location;
  * the tail bound with `T = 4`;
  * blocks via `pmap` and `qmap`.
* **Finite facts.** The Steane frame (a least-weight table for 64 syndromes) and `π` are
  checked by `decide` on 6-bit syndromes and 7-qubit Pauli frames. This is cheap.
* **Coverage.** This is the logical content of a cultivation stage: magic projection,
  erasure, and error detection under coherent noise. It misses the check circuit, and with
  it the hook mechanism of §5–§7.
* **Estimate:** about 1100–1300 lines in total.
  * E3: 250.
  * Magic-basis change on the logical factor: 120. It is a fixed `2×2` unitary;
    `liftT`-style lemmas transport the blocks.
  * Round expansion and blocks over `StabilizerSectors`: 400. This generalizes
    `RepetitionRound`, `RepetitionSectors` and `RepetitionBlocks` from `X`-flips to Paulis.
  * `IsGood`, `Killed` and `BadBound` with explicit constants: 300.
  * The Steane frame by `decide`: 150.

**Option B: the check at circuit level** (the GSJ circuit, or the flagged circuit of
Chan et al.).
* **Extra over A.**
  * The 13-qubit (or 15-qubit) circuit with ancilla postselection.
  * Pauli-frame propagation through the CNOT network, with an exact statement that a fault
    acts as `T^{⊗7} P T†^{⊗7}` on the data after flags pass. This is the frame method of
    §6, formalized.
  * The fault distance of the round, by enumeration of fault sets of size below `f`. That is
    at most about 10³ single faults for `f = 2` (GSJ), and about 10⁶ pairs for `f = 3`
    (Chan et al.).
* **Risk.** Kernel `decide` over 10³ frames on 13 qubits is plausible. Over 10⁶ pairs it is
  likely too slow without `native_decide`, which is not allowed. A structured proof of the
  flagged circuit's distance by hand is the alternative, of unknown length.
* **The non-Pauli `T`-layer components.** These are handled by support-based counting
  (§0), so no extra theory is needed. But `BadBound` must be checked against the
  `T`-expanded components, which adds a factor `2^{|a|}` to the enumeration.
* **Estimate:** about 1500 lines on top of A for GSJ (`f = 2`). The flagged circuit is open
  because of the pair enumeration.

**Smaller cultivation-flavoured alternatives considered.**
* `[[4,2,2]]`: it has no transversal `H_XY` check of a magic state and is distance 2. Not
  meaningful for cultivation.
* `[[15,1,3]]` with a transversal `T` check: the check is not an involution. The magic
  state is a `T`-eigenstate, so the check would need a multi-outcome projector, and there
  are `2^{15}` dimensions. Not cheaper than A.
* **The cheapest meaningful step is Option A restricted to `M` repetitions of
  check plus stabilizer round, with faults only on the data between gadgets.** This drops
  the misreports and the check-outcome faults, saving about 200 lines, so about 1000 lines.
  It still exhibits the erasure, `d = 3`, and coherent faults.

### 9.4 Recommendation

1. Option A in three checkpoints: E3 (≈ 250 lines), then the round expansion over
   `StabilizerSectors`, then the instance.
2. Then Option B for the GSJ circuit, if the kernel enumeration of ~10³ frames is fast
   enough. Test that first, in a 50-line prototype.
3. The flagged circuit last, or by hand if its distance-3 argument from Chan et al. can be
   written structurally.

## 10. Plan B: the `d = 3` check as a circuit, one round

This is a plan; nothing in it is proved yet. Option A (§9) is done:
`CheckSteane.steane_check_bound` gives `O(q^3)` for the ideal check `(1 + H_XY^{⊗7})/2`.

**What B is.** Replace the ideal check by the GSJ `d = 3` double-cat check circuit (§5), with
the real `T†/T` layers:
* 7 data qubits and 6 partners;
* a CNOT network, then `MX`/`RX` on data qubit 5 (the root), then the reversed network;
* all partners measured in `X`;
* every outcome postselected.
Coherent faults of size at most `q` sit at every location:
* single-qubit Paulis after every layer, the `T` layers included;
* two-qubit Paulis after every CNOT;
* single-qubit data faults before and after the check.
An ideal stabilizer round follows, and the code sector is kept. The question is the exponent
of the accepted wrong-magic amplitude: `3` for the ideal check (Option A), only `2` for this
circuit (Chan, Strikis, Sun, Cai, arXiv:2609.17706). Scope: `d = 3` and one round. The input
is the exact encoded magic state.

**Targets.**
* (B-up) Wrong-magic component `≤ C q^2 ×` accepted code-sector norm, with explicit `C`.
* (B-low) For one explicit two-fault pattern of size `q`, the wrong-magic component is
  `≥ c q^2 ×` accepted norm. So the exponent `2` is exact. This formalizes a known result
  (Chan et al.); it is not new.

**Numerical status.** `gsj_frame_check.py`, run with the same fault list as §5 (642 single
Pauli faults in the Clifford part):
* 444 are rejected by the postselection.
* 198 survive. Their completion costs `k` (the number of further faults needed for a wrong
  logical) are: 16 with `k = 1`, 161 with `k = 2`, 21 with `k = 3`.
* None has `k = 0`. So no single fault alone leaves a wrong logical in the code sector, which
  is what (B-up) needs. The `k = 1` faults (e.g. `X3` after layer 2) give (B-low).

**Proof route.**
1. **Circuit semantics** (about 250 lines).
   * The accepted Kraus operator of the Clifford part is
     `⟨+_P| R† (|+⟩⟨+|_5) R |+_P⟩`, where `R` is the forward CNOT network and `P` the
     partners.
   * Write `|+⟩⟨+|_5 = (1 + X_5)/2`. Then `R† X_5 R` is a Pauli, found by frame propagation:
     `X^{⊗7}` on the data times `X` on some partners. Since `⟨+|X|+⟩ = 1`, the ideal accepted
     map is `(1 + X^{⊗7})/2`, and after the `T` layers it is `(1 + H_XY^{⊗7})/2` up to the
     phase convention.
   * A Pauli fault `E` inside the network gives `E_end · K_ideal` on the accepted branch.
     `E_end` is `E` propagated to the end. A `Z` part on a measured qubit gives 0, and an `X`
     part there gives 1.
2. **Finite certificate** (about 150 lines). For each of the 642 faults, decide:
   * either `E_end` is rejected;
   * or its data part `X^a Z^b` passes the `k ≥ 1` test: no component `X^a Z^{C ⊕ b}`
     (`C ⊆ a`) of `T X^a Z^b T†` is a nontrivial logical. The test is taken modulo
     `Z`-stabilizers and `X^{⊗7}`, which fix the pre-layer state `T†|m̄⟩`. The code-sector
     part is then proportional to `|m̄⟩`.
3. **Expansion and bound** (about 200 lines).
   * As in `CheckRound`: configurations over circuit locations, amplitude `≤ q^{nf}`.
   * `nf = 0` gives the ideal output. `nf = 1` gives no wrong part, by step 2.
   * `nf ≥ 2` gives a tail `≤ e (Tq)^2`, with `T ≈ 3·150 + 15·24 ≈ 800` fault terms.
   * The accepted norm is `≥ 1 − e T q`.
4. **Tightness** (about 150 lines). The explicit pattern of §5: `X3` mid-check, `X7` after
   the check. `T X T† = (X + Y)/√2` up to phase. The weight-3 components on `{0, 3, 7}` include
   a logical, which gives the wrong amplitude `1/(2√2)` relative to `q^2`. This is computed
   with the Steane logical action.

**Estimate.** About 750 lines for (B-up) and (B-low). Step 2 first gets a 50-line prototype
to time kernel `decide`. The flagged circuit of Chan et al. (distance 3) is not in scope: its
certificate is over pairs of faults (about `10^5`), too many for kernel `decide`.

**The point most likely to fail.** Step 2. The `k ≥ 1` test must be a sufficient condition
that the kernel can decide (no `native_decide`).
* Per surviving frame it expands up to `2^{|a|} ≤ 128` components, times 16 `Z`-stabilizers,
  times the choice between `a` and its complement.
* Its soundness rests on the claim that `T†|m̄⟩` is fixed by the `Z`-stabilizers and, up to a
  phase, by `X^{⊗7}`, with the exact phase convention of `Cultivation.hxyN`.
If kernel `decide` is too slow, the fallback is a structured proof by fault position, whose
length is unknown.

## 11. The Z-flagged `d = 3` check of Chan et al.: phase 1 (circuit and numerics)

**Source.** T. Chan, A. Strikis, Z. Sun, S. Cai, arXiv:2609.17706 (v3):
* Section 6 ("Z-Flagged Double Checks") and Figure 8, whose caption reads: "A Z-flagged
  version of the distance-3 double-check circuit that detects the four fault configurations
  shown in Fig. 7."
* The gate list below is the Crumble code linked in the Figure 8 caption, transcribed from the
  page text, and cross-checked against the figure image (see "Cross-check" below).
* Crumble is Clifford-only and writes `S`/`S†`. As Section 2.3 prescribes ("replacing all T (T†)
  gates with S (S†)"), I read them as `T`/`T†`.
* The paper's code is github.com/timchan0/cliffordea. The flagged circuit is probably
  `cliffordea.enum.circuits.DoubleCheck(distance=3, ancilla_count=6, flag_count=2)`; this is
  inferred, not checked.

**Qubits.**
* Data `{0, 3, 6, 8, 10, 12, 13}`. The root `6` is a data qubit, measured and reset mid-circuit.
* GHZ partners `{1, 2, 5, 7, 11, 14}`.
* `Z` flags `{4, 9}`.
* Plaquettes (`X` and `Z`): `{0,3,6,10}`, `{3,6,8,12}`, `{6,10,12,13}`.

**Gates** (Figure 8 Crumble code; letters are the time slices of the transcription).
* (a–c) Measurements before the check (`Y` on all data, then `X` and `Z` on the plaquettes).
  These have no detectors and prepare the input.
* (d, e) `RX` on the partners. `T` on `{3, 10, 12}` and `T†` on `{0, 6, 8, 13}`.
* (f) `CX 1→0, 11→10, 7→8, 5→6, 2→3, 14→13`. (g) `R` (|0⟩) on the flags.
* (h) `CX 3→4, 6→9`. (i) `CX 6→4, 11→9`. (j) `CX 3→1, 6→7, 11→14`. (k) `CX 6→3, 11→12`.
  (l) `CX 6→11`.
* (m) `MX 6`, postselected. (n) `RX 6`.
* (o)–(t) The mirror: (o) `CX 6→11`, (p) `CX 6→3, 11→12`, (q) `CX 3→1, 6→7, 11→14`,
  (r) `CX 6→4, 11→9`, (s) `CX 3→4, 6→9`, (t) `CX 1→0, 11→10, 7→8, 14→13, 5→6, 2→3`.
* (u) `M` (`Z` basis) on the flags, postselected.
* (v) `MX` on the partners, postselected. (w) `T` on `{0, 6, 8, 13}`, `T†` on `{3, 10, 12}`.
* (x–dd) The final stabilizer measurements, postselected, and the observable `Y` on all data.

**Stated results** (Section 6.1 and abstract): the flags restore fault distance 3 at `d = 3`
(the paper calls them "overkill" there). At `d = 5` the fault distance is 3 without flags, 4 with
flags in three rounds, and 5 in four rounds.

**Phase-1 numerics** (`postselection-scripts/flagged_d3_check.py`). The fault model is as in §10:
`X`, `Y`, `Z` on every live qubit after every layer, the nine two-qubit Paulis after every CNOT,
and flags live from (g) to (u).
* 912 single faults; 218 survive the postselection (root, flags, partners). All 218 pass the
  support criterion of `CheckCircuit.detects_of_noKernel`.
* 33 674 surviving pairs.
  * 90 fail the support criterion.
  * All 90 pass the finer `T`-expansion test (`k ≥ 1`: no component `X^a Z^{C⊕b}`, `C ⊆ a`, is
    a nontrivial logical modulo stabilizers, for `a` or its complement).
  * An exact 15-qubit state-vector simulation gives these 90 pairs a wrong-magic component of
    0 (maximum `1.4·10⁻¹⁵`).
* Random fault triples reach a wrong component of `‖m̄‖/2`.
* So the `q³` statement holds numerically, and a Lean certificate needs the finer test:
  risk (b) of the plan materializes.

**Pair-certificate prototype** (`postselection-scripts/pair_certificate_proto.lean`, 100 lines,
not part of the build). Frames are linear, so a pair's frame is the XOR of the two single
frames, with a combined rejection syndrome.
* For the GSJ circuit (642 faults, 205 000 pairs), `failPairs = 1034` is checked by
  `decide +kernel` in about 83 s.
* For the flagged circuit (912 faults, 415 000 pairs) about 170 s is expected.

**Cross-check of the transcription** (phase 2, step 0). Sources: the HTML of arXiv:2609.17706v3,
the fifth Crumble link on the page (the one in the Figure 8 caption), and the figure image
`figures/d3a6f2_T.png` of Figure 8. The cliffordea repository was not consulted.
* The Crumble string was split at `TICK` by a script, not by hand. Its ticks 8–23 are exactly the
  layers (d)–(w) above, in order, with the same control → target pairs in every `CX`.
* The figure has 16 panels, one per tick 8–23. Each panel shows the same gates:
  * Panel 1: `Rx` and `T`/`T†`. With the Crumble coordinates (`Q(x,y)`), the labels sit at
    `T†` 0, 6, 8, 13; `T` 3, 10, 12; `Rx` 1, 2, 5, 7, 11, 14.
  * Panel 2: the first `CX` layer and `R` on the two flags.
  * Panels 3–7: two, two, three, two and one `CX`.
  * Panel 8: `Mx` on the centre qubit 6.
  * Panel 9: `Rx` on qubit 6.
  * Panels 10–14: one, two, three, two and two `CX`.
  * Panel 15: the last `CX` layer and `M` on the flags.
  * Panel 16: `Mx` on the partners and the inverse `T` layer.
* **Tick numbering of the flags.** The flags are reset in the same tick (9) as the first `CX`
  layer, and measured in the same tick (22) as the last one. The two commute: the flags are not
  touched by those layers.
  * Fault locations on the flags therefore start after tick 9 (start index 1 of the script).
  * The script also puts faults on the flags after tick 22's `CX` and before `M`. This is a
    superset of the usual model (noise after the whole tick): 6 extra locations, which only
    weaken the constant `N = 912`.
* **Postselection.** The root detector is `MX 6` against the input `Y` measurement. The flags are
  detected individually. Partner 5's detector is `MX 5 ⊕ MX 6`, the others individually. With
  every detector postselected to 0 this is the same as requiring root, flags and each partner
  to read 0, which is what the script does.

## 12. Phase 3: over-rotated `T` gates (`FT/Postselection/MagicCheck/OverRotation.lean`)

**Literature (checked Dec. 2026, HTML of each paper).**
* Chan, Strikis, Sun, Cai (arXiv:2609.17706 v3): uniform depolarizing Pauli noise (App. G). The
  T layer is treated as it is: Pauli faults are propagated through it, giving coherent
  *Clifford* errors (App. D, Eq. 5); `T` is not replaced by `S`. App. F handles a fault given as
  a superposition of Paulis, but is not applied to rotation errors. No statement in `ε`.
* Gidney, Shutty, Jones (arXiv:2409.17595): uniform depolarizing noise (App. A); the `T → S`
  proxy (Assumption 3.1); §4 notes that digitized noise "may not be reasonable for low fault
  distance processes". No `T` over-rotation.
* Hines et al. (arXiv:2603.18457): coherent `Z`-type errors on CZ and single-qubit gates for
  the injection and double check, but in the `S` proxy, and found them more harmful than Pauli
  noise early on; no `T` over-rotation, no fault-distance scaling.
* Balada Gaggioli, Mareček (arXiv:2611.24852, App. B.2, Prop. 16): a harmlessness criterion
  for a fault with Kraus operator `∑ α_P P` ("such as a coherent rotation"), with the remark
  that their fault distances "assume stochastic Pauli noise"; §IX: coherent errors not covered.
* Rosenfeld et al. (arXiv:2512.13908, experiment) simulate quasi-static detunings numerically;
  Bravyi–Englbrecht–König–Peard, Beale et al., Iverson–Preskill treat coherent errors in
  memories, not postselected magic states.
* We found no earlier bound of the wrong-magic amplitude by `sin^k ε` tied to fault distance.
  (A subagent did the search; three follow-ups were only searched by keyword.)

**Numerics** (`postselection-scripts/overrotation_check.py`). The 14 over-rotation terms are
`Z` on each data qubit after the first `T` layer and before the last. No single term or pair is
harmful. 28 of the 364 triples are: 21 with two early rotations and one late one (the two early
`Z`s each flip the root, together they pass), and the 7 weight-3 `Z` logicals among the late
rotations, which act after the check. No 4-set is harmful.

**Lean.**
* `rot_eq`: `e^{iε Z}` on the data, `= ∑_T (∏_{T} i sin ε)(∏_{∉T} cos ε) Z_T` (the rotations
  are diagonal, so the expansion is commutative; the ordered-product lemma of the plan is not
  needed here and is left for the general case (c)).
* `outR_eq`: the over-rotated check's accepted output is `∑_{TA,TB} c • out (sof TA TB)`, with
  the fault terms of `FlaggedCertificate`.
* `rot_bound`: `|⟨φ, out⟩| ≤ e (14 s)³ ‖φ‖ ‖m̄‖` for `|sin ε| ≤ s`, `14 s ≤ 1`, `φ ⊥ m̄`.
* `wrong_Z`: the rotations on labels 3, 1 (early) and 5 (late) give the component 16 = `‖m̄‖²`.
* Limits: only the `T` gates noisy; one round; normalized against `‖m̄‖`.
