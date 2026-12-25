# Referee report: `coherent_postselection.md`, section (E) (local baths, unbounded postselection)

**Referee.** An independent referee in another session. The model is Claude Opus 5.5 (`claude-opus-5-5`). I worked on
paper, with one toy computation (`docs/research/scripts/referee_postselection_E/bias_check.py`), and I read the Lean
file `CoherentNoThreshold.lean`. I did not change any Lean.

**Text read.** Section (E) of `docs/research/coherent_postselection.md` on `claude/eager-pasteur-1slsni`.

**Quotes.** A fetch checked the quotes from Terhal–Burkard and from AGP; the result is in section (a′). All other
statements about those papers are taken from the text of (E).

## Summary

| Part | Verdict |
|---|---|
| (a) the construction is in Terhal–Burkard's model | **no error found** for model (1). One **fixable error** in the claim for the stricter model (L′) |
| (b) amplitude bookkeeping, P(fail \| acc) → 1 | **no error found** in the formula. One **fixable gap**: the argument assumes the level `k = O(log log D)` |
| (c) scope: unbounded postselection only, not AGP's architecture | **no error found** |
| (d) consistency with `CoherentNoThreshold.exists_accepted_fails` | **consistent**. Two **minor** points about the wording |

There is no fatal error. The claim "no threshold for unbounded postselection with local baths in the Terhal–Burkard
model" holds on paper, once the two fixes below are made. The claim for (L′) has to be restricted.

## (a) The construction is in the model

**Model (1) of (E).** A location acts as `V_l = (ideal) ⊗ A_l + E_l`. Here `A_l` is any unitary on the baths of the
location's qubits, and `‖E_l‖ ≤ q`. The construction uses three kinds of operations.

1. **The logical fault.** `exp(iθ X_f ⊗ Y_{r_f})` acts on qubit `f` and on its own bath. Its deviation is
   `|e^{iθ} − 1| = 2 sin(θ/2) ≤ θ`. With `θ = q` it is a system–bath term of the allowed size.
2. **The relay.** It acts on the baths alone, at gates, between the baths of the two qubits of the gate. So it is part of
   `A_l` and is free in model (1). No bath talks to a bath whose qubit it does not meet, so there is no signalling
   outside the qubits' interactions.
   * One detail is missing. Copying with XOR can cancel a record that arrives twice by different paths. Every record is a
     basis state of the baths, and the baths have no size limit, so a reversible copy that marks what has been received
     (or keeps a growing log) does the job. Say this in one sentence.
3. **The bias.** A rotation of the detector qubit `a` by `θ'`, controlled by a projector on `B_a`. Its deviation is at
   most `θ' ≤ q`. It acts on qubit `a` and its own bath, so it is a system–bath term of the allowed size.

So, if model (1) is Terhal–Burkard's model, the construction is in it. The quotes in (E) say that the baths are local,
that the bath dynamics, including bath–bath coupling during gates, is unrestricted, and that the small parameter bounds
only the system–bath coupling. These are the points that matter. Section (a′) gives what the fetch confirmed.

**A point to add.** The construction needs the detector's bath to persist across its `M` measurements. That holds if a
reused ancilla keeps its bath. It also holds if each measurement uses a fresh ancilla whose bath gets the record from the
data baths at its first gate. In that case "one ancilla reused M times" is not needed: any `M` biased check measurements
after the record has arrived will do. Say this, because AGP's scheme uses fresh ancillas (teleportation).

**(L′): fixable error.** In (L′) the claim is that each hop of the relay costs about `1/q` repeated interactions "of the
same pair" and no amplitude. A partial rotation by `q` gives the record only with amplitude `q`; a full copy needs about
`π/(2q)` interactions of *the same two baths*. That works when a data qubit meets the same physical check ancilla in
every round. It fails for schemes in which every ancilla is fresh, such as Knill's and AGP's teleportation schemes,
because there no pair meets twice.
*Fix:* restrict the (L′) sentence to schedules in which a fixed pair of qubits interacts at least `π/(2q)` times, or give
another way to relay.

## (b) The amplitude bookkeeping

* The record bits put the branches `T ⊆ F` into orthogonal bath states. The relay keeps them orthogonal, because it is a
  permutation of bath basis states. So the probabilities of the branches add.
* Branch `T = F`: the rest of the circuit is ideal, so it is accepted with certainty. It carries `X̄`.
* Branches `∅ ≠ T ⊊ F` carry an error that is detectable at the lowest level. Some level-1 block holds a part of a
  weight-2 C4 logical operator. So these branches are rejected with certainty by the unbiased checks.
* Branch `T = ∅`: it is accepted with probability `cos^{2M}θ'`.
* So `P(fail | acc) = s/(s + c·cos^{2M}θ')`, with `s = sin^{2w}θ` and `c = cos^{2w}θ ≤ 1`. This is at least the
  stated bound, and it tends to 1 once `Mθ'² ≫ 2w log(1/θ)`.
* The toy script reproduces this formula on explicit branches. It is a check of the arithmetic only.

**Fixable gap: the level `k`.** The text takes `k = O(log log D)`, so `w = 2^k = polylog(D)`, and `M ≳ D`. But a
threshold theorem may choose any level as a function of `D` and of the target accuracy. To exclude every scheme, the
argument must hold for every `k`.
*Fix:* bias every check measurement of the top-level block after the record has arrived, not one ancilla. At level `k`
one logical round has at least of order `2^k = w` physical check measurements on the block. So
`M ≥ c·D·w`, and `Mθ'² ≥ c D w θ'² ≫ 2w log(1/θ)` as soon as `D ≫ log(1/θ)/θ'²`, whatever `k` is. This also removes
the dependence on `M` growing like `D` for one ancilla.

**Minor: failure must be visible in the output.** `X̄` applied "just after the data block is prepared" is a failure
only if it changes the output. For example, `X̄` does nothing to `|+̄⟩`. "No threshold" needs only one family of
circuits. Take a logical memory of depth `D` that prepares `|0̄⟩` and measures `Z̄`. Then `X̄` flips the output.
Name the circuit family.

## (c) Scope

The scope sentence is correct.

* **AGP's architecture.** In AGP's scheme the postselected units are ancilla preparations of a size `L(q)` that does
  not depend on the circuit, and they are repeated until they succeed. So `M ≤ L(q)` per attempt.
* **One attempt.** Operator-norm bounds hold for every bath state, so they hold whatever the bath remembers from earlier
  attempts:
  * the no-fault branch is accepted with probability at least `cos^{2L}θ'`;
  * the bad branch is accepted with probability at most of order `θ^{2w'}`, where `w'` is the distance of the code of
    the ancilla.
* **All attempts.** The share of bad ancillas among the accepted ones stays bounded, so the bias cannot push the
  conditional failure to 1. Section (F) is the place where AGP's architecture is treated; (E) does not touch it.
* **What the construction needs.** One postselected unit, which may consist of many measurements, whose size grows with
  the computation: a fully postselected computation, or a postselected memory or preparation of unbounded length.
* **Terhal–Burkard's own theorem.** There is no conflict with their threshold for error correction without
  postselection. There the bias only adds syndrome errors at rate `θ'²`, which correction removes.

## (d) Consistency with `CoherentNoThreshold.exists_accepted_fails`

The Lean theorem has these features:

* a global bath (a fault counter);
* `w` ladder rotations, then `N = ⌈π/(2q)⌉ + 1` resting locations of the flag, each rotating it by `θ` unless the
  count is `w`;
* the flag is *not measured* in between, so the rotations add up coherently to `π/2`, and every branch below `w` is
  rejected with certainty;
* deviations at most `q`, weights locally bounded with rate `q`;
* acceptance with positive probability, and every accepted output orthogonal to the correct subspace;
* no checks, no code and no locality are modelled (its docstring says so).

(E) is consistent with it and differs in two ways:

1. **Locality.** In (E) the bath is split per qubit and the record travels along the gates. Lean does not model this, so
   (E) is a strengthening on paper and is not implied by the Lean theorem. The text says so in "Lean".
2. **The mechanism of the bias.** In Lean the flag is rotated coherently and rejects with certainty. In (E) the detector
   is measured between the rotations, so each measurement rejects only with probability `sin²θ'`. Hence (E) gives
   P(fail | acc) → 1, not = 1.
   * "B2 already has the abstract mechanism" is true for the record. It is not true for the repeated measured bias. Say
     this in one sentence.
   * If some detector rests unmeasured for `π/(2θ')` locations, the Lean mechanism applies directly and gives = 1.

**Minor: the file contradicts itself.** The header says B2 is proved in Lean (`CoherentNoThreshold`). Section (B) still
says "Claim B2 (coherent version, on paper, not in Lean)" and "Lean. About 400 lines … Not approved". Make section (B)
agree with the header, and note that the Lean statement uses a bath counter in place of `w` record qubits.

## (a′) The quotes

A fetch read the arXiv v2 HTML of Terhal–Burkard in full, and that of AGP only in part.

**Terhal–Burkard, quant-ph/0402104v2: all quotes in (E) are confirmed (§1.1, §1.2, §1.3).**

* The quotes differ only in punctuation: an ellipsis character, and curly quote marks.
* "they may interact with one common bath" is from the caption of Fig. 1(b). The body text says "they may share a
  common bath".
* Only `H_SB` is bounded: eq. (4) `Δ_SB[q_i] ≤ λ₀`, and eq. (10) `‖E[q]‖ ≤ t₀ Δ_SB ≤ t₀λ₀`. `H_B` is never bounded. The
  bath part may act on "the joint bath of qubits qi and qj". Footnote 14: the analysis "will not depend on the bath
  dynamics". So model (1) of (E) is not more generous than theirs. Point (a) holds.
* Two points that (E) should mention:
  * *Measurements.* In §1.4 measurements are replaced by coherent operations, with a record qubit that "does no longer
    interact with a bath". The bias of (E) acts on the ancilla before this, while the ancilla still has a bath, so it is
    allowed.
  * *Fresh ancillas.* These are "prepared off-line in the exact computational state", and "the particular baths with
    which the qubits interact may change over time" (§4). So the persistence of one ancilla's bath across rounds is not
    guaranteed by the model. Use the version with fresh ancillas from (a): bias each check measurement after its
    ancilla's bath has received the record at its first gate. That uses only the local bath assumption.

**AGP, quant-ph/0703264v2: partly confirmed.**

* *Confirmed (§2).* "If an error is detected in any error-detection step at any level of concatenation, the ancilla
  preparation is aborted, and begins again from scratch."
* *Confirmed (§3, §12.1.4): the analysis conditions on global acceptance.* It quantifies the fault rate "conditioned on
  'global acceptance' by the level-1 circuit". In the protocol, a rejection restarts only that ancilla. Under i.i.d.
  noise these two pictures agree. Under a bath with memory they need not, because the bath can remember earlier
  attempts.
  * This does not change verdict (c). The bound per attempt that I use holds for every bath state.
  * But (E) and (F) should say that their statement about "AGP's architecture" is about the protocol with restarts,
    analysed attempt by attempt. It is not about AGP's conditioning on global acceptance as written.
* *Not confirmed (the fetch could not read §§8, 13, 14 word for word).* The quotes from §8 ("the purpose of the
  postselected computation …"), eq. (68), §13 ("a 'mere' multiplicative constant", "does not depend on the size of the
  quantum circuit") and §14 ("… (sufficiently local) coherent noise"). The nearest confirmed wording, from §2, is
  "a (large) multiplicative constant, independent of the size of the quantum computation to be executed". The author
  should check these quotes against the PDF.
