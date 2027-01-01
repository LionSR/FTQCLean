# Postselection under coherent and correlated noise: literature and plan

Status, 2026-12-25: A1, A2 and B1 are proved in Lean:
* A1 and A2 in `FTQCLean/FT/Postselection/CoherentAcceptance.lean`
  (`CoherentPostselection.acceptProb_ge`, `infDist_accepted_le_choose`, `markov_acceptProb_ge`);
* B1 in `FTQCLean/FT/Postselection/CorrelatedPostselection.lean`
  (`CorrelatedPostselection.exists_fail_given_accept`).

B2 is proved in Lean in `FTQCLean/FT/Postselection/CoherentNoThreshold.lean`
(`CoherentNoThreshold.exists_accepted_fails`), in a variant with a bath counter in place of `w`
record qubits; see that file for what is not proved. Text in the papers is data.

## Literature

* **Aliferis–Gottesman–Preskill, quant-ph/0703264 (QIC 8, 2008)**, the postselected threshold
  `1.04 · 10⁻³`.
  * The noise model is i.i.d. stochastic: "the bad (i.e. faulty) 0-locations are chosen by an
    i.i.d. process" (§4.2). The paper adds a restriction on communication between good gates.
  * §2 states that the proof does not work for local stochastic noise.
  * §4: "It may be possible to prove a threshold theorem for postselected quantum computation for
    non-stochastic noise … but we will not attempt an analysis of non-stochastic noise in this
    paper."
  * §14 lists as open "the reliability of postselected quantum computation in the presence of
    (sufficiently local) coherent noise".
  * Their reason is correlation, not coherence. §3: "conspiring adversaries could boost
    substantially the probability (conditioned on global acceptance) of a particular fault path".
  * The normalization uses Bayes's rule with *local* acceptance on sealed clusters:
    * eq. (11): `Prob(K very good ∧ local acceptance) ≥ (1 − ε)^{|K|}`;
    * Lemma 4: `Prob(I_r bad | global acceptance) ≤ (Aε²)^r Σ_K Prob(K | I_r) / (1 − ε)^{|K|}`;
    * the only global bound is §13, eq. (68): `p_acc ≥ (1 − ε)^L`, where `L` is the size of a
      fixed preparation.
  * Postselection is used only to prepare ancillas, protected by the code `C2`. The computation
    itself is not postselected.
* **Ng–Preskill 0810.4953, §VI.3.** "Though we have not done the calculation in detail, we expect
  that a similar estimate ε0∼10−4 … also applies to the threshold noise strength for local
  coherent noise." That estimate uses modest postselection. With extreme postselection: "we do not
  know how to extend this proof". Eq. (73) sketches the acceptance correction as a sum over
  failure scenarios.
* **Reichardt, quant-ph/0612004, §0.1.4.** "An open problem is similarly to extend the mixing
  technique to show postselection noise thresholds for more general noise models"; "a purely
  classical technique will not suffice".
* **Aliferis–Preskill 0809.5063; Paetznick–Reichardt 1106.2190.** Stochastic noise only:
  adversarial local stochastic noise for the Fibonacci scheme, independent depolarizing noise for
  the Golay code. Neither discusses coherent noise.
* **Knill, quant-ph/0410199.** I could not read the text.
* **Fujii 1610.03632, eqs. (26)–(31).** A postselected bound, `p_acc ≥ ∏ (1 − ε_k)`, and the
  error conditioned on acceptance, for completely positive stochastic noise on each gate. The bound
  on acceptance uses complete positivity, so it does not apply to coherent noise with a bath.
* **Recent work** (2603.18457, 2611.04909, 2608.16857; abstracts only): simulations of coherent
  errors in cultivation, a fault-tolerance verifier, and an adversarial-noise threshold without
  postselection. None states a rigorous postselection result under coherent noise.

So no rigorous postselection result under coherent or non-Markovian noise was found. AGP name the
question open. Their difficulty is already present for *correlated* stochastic noise.

## The model

The model is Gottesman's, eqs. (15.41)–(15.42), `IsLocallyBounded` in `FT/Noise/Models/Amplitude.lean`.
* The joint evolution of system and bath is `U = Σ_Φ W_Φ`.
* `‖Σ_{Φ ⊇ S} W_Φ‖ ≤ q^{|S|}` in operator norm, for every set `S`.
* `W_∅` acts ideally on the system, so `W_∅ (ψ ⊗ χ) = (U_id ψ) ⊗ χ'` for some vector `χ'` of the
  bath.
* Acceptance is a projector `Π_acc` on the measurement record, which is part of the system.

## (A) A fixed-size gadget: the lower bound on acceptance (provable)

Take a postselected preparation of `L` locations whose ideal circuit is accepted with
certainty: `Π_acc U_id ψ = U_id ψ`.

**Claim A1.** `1 − p_acc ≤ ((1 + q)^L − 1)²`, where `p_acc = ‖Π_acc U (ψ ⊗ χ)‖²` and `χ` is a
unit vector of the bath.

*Proof.*
1. `Π_rej W_∅ (ψ ⊗ χ) = (Π_rej U_id ψ) ⊗ χ' = 0`.
2. Hence `Π_rej U (ψ ⊗ χ) = Π_rej Σ_{Φ ≠ ∅} W_Φ (ψ ⊗ χ)`.
3. By inclusion–exclusion, `Σ_{Φ ≠ ∅} W_Φ = Σ_{S ≠ ∅} (−1)^{|S|+1} Σ_{Φ ⊇ S} W_Φ`. Its norm is
   at most `Σ_{S ≠ ∅} q^{|S|} = (1 + q)^L − 1`.
4. So `1 − p_acc = ‖Π_rej U (ψ ⊗ χ)‖² ≤ ((1 + q)^L − 1)²`. ∎

* This is the coherent counterpart of AGP's `(1 − ε)^L`, with `q² ↔ ε` but `L²` in place of `L`,
  because amplitudes add.
* The order is sharp. `L` coherent over-rotations by `q` toward the rejected subspace give a
  rejection amplitude of about `L q`.
* No assumption on the bath is needed: the bound is in operator norm, so it holds for every bath
  state.

**Claim A2 (accepted error).**
* Let `B = Σ_{Φ bad} W_Φ`, where "bad" means at least `t + 1` faults in the gadget and
  `‖B‖ ≤ C(L, t + 1) q^{t+1} (1 + q)^L` (Lemma 15.7 for one gadget, without truncation).
* Suppose every good path gives an accepted output that decodes to the ideal state tensored with
  junk.
* Then the decoded accepted state is within trace distance `2 ‖B‖ / √p_acc` of the ideal state.

* **Scope.** This covers one fixed-size gadget, such as a verified Steane `|0̄⟩` or the
  cultivation check in this library.
* It also covers a full computation in which postselection prepares fixed-size ancillas that are
  then used by error correction, which is the AGP 0703264 architecture at level 1. There the
  acceptance bound is applied to each ancilla separately. This needs the ancilla's preparation to
  be the only postselected step, so the bath may correlate it with the rest of the computation
  only through the operator-norm bounds, and those hold for every input state.
* **Honest status.** A1 and A2 are short, and Ng–Preskill eq. (73) sketches the same correction.
  The new part is that they are stated and proved for an arbitrary bath, together with the
  Gottesman Lemma 15.7 bound already in the library.

## (B) Concatenated or extreme postselection under coherent noise: not provable in this model

AGP's postselected threshold needs the level-`k` preparation, of `L_k → ∞` locations, to be
accepted with a conditional failure probability that does not grow with `k`.

* **Claim B1 (counterexample, correlated stochastic noise).**
  * Let a postselected circuit contain at least `2/ε` locations at each of which a single fault
    is certainly rejected, such as flips of deterministic verification outcomes.
  * Let it also contain a set `F` of `w` locations, after the last check, at which faults cause
    an undetected logical error.
  * The following local stochastic noise of strength `ε` has `Prob(fail | accept) = 1`:
    * with probability `ε^w`, faults on exactly `F`;
    * otherwise, a single fault at a uniformly random certainly-rejected location.
  * It is local stochastic: sets of one location have probability at most
    `(1 − ε^w) ε/2 + ε^w ≤ ε`, and sets of `2 ≤ |S| ≤ w` locations have probability at most
    `ε^w ≤ ε^{|S|}`.
  * Every run in the second branch is rejected, so all accepted runs fail.
  * So no threshold theorem for postselected computation of unbounded size holds under local
    stochastic noise. This makes AGP's i.i.d. restriction necessary, not a convenience. AGP say
    so informally (§3); I know of no written counterexample, and it is likely folklore.
* **Claim B2 (coherent version; proved in Lean as `CoherentNoThreshold.exists_accepted_fails`,
  with a bath counter in place of the `w` record qubits).** The analogue for Gottesman's local
  coherent noise with a shared bath. It needs only about `π/(2q)` locations, compared with `1/ε` in
  B1.
  * *Circuit.*
    * A code of distance `d` with a logical operator `L = ⊗_{i∈F} L_i` of weight `w = d`, applied
      at `w` resting locations `F` on the data before the checks. Since `L` is a logical operator,
      the checks do not see it.
    * A check ancilla (the flag) whose outcome must be `0` for acceptance.
    * `N` resting locations `D` of the flag before its coupling to the data.
  * *Bath.* `w` qubits `b_i`, all starting in `|0⟩`. Nothing is assumed of the bath, so this is
    allowed.
  * *Noise at `l_i ∈ F`.* `V_i = exp(iθ L_i ⊗ X_{b_i})`, which acts on that data qubit and the
    bath.
    * It is unitary and `‖V_i − I‖ = |e^{iθ} − 1| = 2 sin(θ/2) =: q`.
    * After `F`, the state is `Σ_{T⊆F} (cos θ)^{w−|T|} (i sin θ)^{|T|} L_T ψ ⊗ |1_T⟩_bath`. The
      bath records which faults occurred.
  * *Noise at `D`.* `e^{−iθY} ⊗ |0…0⟩⟨0…0| + I ⊗ (I − |0…0⟩⟨0…0|)` on flag and bath. It rotates the
    flag only in the branch `T = ∅`.
    * It is unitary with deviation norm `‖e^{−iθY} − I‖ = 2 sin(θ/2) = q`.
  * *Outcome, with `2 N θ = π`.* Then `e^{−iNθY} = −iY` maps `|0⟩` to `|1⟩`.
    * Branch `T = ∅`: the flag is `|1⟩` before the coupling, and the syndrome of no error is `0`,
      so this branch is rejected with certainty.
    * Branches `∅ ≠ T ⊊ F`: the noise at `D` is the identity there, and `L_T` is detected by the
      ideal checks, so they are rejected. If `L_T` were a stabilizer, `L L_T` would be a logical
      operator of weight below `d`.
    * Branch `T = F`: no syndrome and no rotation, so it is accepted with the logical error `L`.
    * Hence `p_acc = sin^{2w} θ > 0` and `Prob(fail | accept) = 1`.
  * *Local bound.* Every location is a contraction `U_l + D_l` with `‖D_l‖ ≤ q`, so the weights are
    locally bounded with rate `q` (`MarkovianNoise.isLocallyBounded_markovWeight`). The bath
    carries the record `T` from `F` to `D`, which makes the noise non-Markovian.
  * *Size.* `N = π/(2θ) ≈ π/(2q)` resting locations on one flag; the scheme must contain them. When each
    flag has only one location, the branch `T = ∅` is accepted with probability
    `cos^{2N} θ ≈ e^{−N q²}`. Then `Prob(fail | accept) → 1` once `N ≫ (2w/q²) log(1/q)`,
    as in B1 with `ε ↔ q²`.
  * *Relation to A1.* A1 gives `rejection amplitude ≤ (1 + q)^L − 1`, which is uninformative once
    `L q` is of order `1`. B2 shows that at that size the ideal branch can be rejected with
    certainty. So A1 is sharp in its range, and unbounded postselection has no threshold in this
    model.
  * *Consequence.* A postselected threshold under coherent noise with a shared bath needs a further
    assumption: a bath without memory across checks (Markovian), a restriction on correlations as
    in AGP 0703264 §4.2, or a cap on the size of each postselected block. Case (A) is the case with
    a cap.
  * *Lean.* Done: `FTQCLean/FT/Postselection/CoherentNoThreshold.lean`. It uses a global bath
    counter in place of the `w` record qubits; no checks, code or locality are modelled.

## Proposed Lean steps

1. **A1 and A2** for an abstract `IsLocallyBounded` weight with an acceptance projector, plus one
   instance from the library's verified gadgets. About 300 lines.
2. **B1** for an abstract postselected circuit with `IsLocalStochastic`. About 200 lines.
3. **B2** on paper first; Lean only if the construction closes.

## (C) Markovian coherent noise without a bath (AGP 0703264, §14): paper and numerics

Status: paper and numerics only, 2026-12-25. Nothing in this section is in Lean. The scripts
are in `docs/research/postselection/postselection-scripts/`.

### The model

* **Circuit.** A stabilizer code with its actual syndrome-extraction circuit:
  * one ancilla per check, prepared ideally;
  * CNOTs from the data to the ancilla (Z checks) or from the ancilla to the data (X checks,
    with Hadamards on the ancilla);
  * an ideal measurement of the ancilla;
  * `R` rounds, postselecting on every trivial syndrome.
* **Noise.** After every CNOT, a fixed unitary `U_g` on the CNOT's two qubits, with
  `‖U_g − 1‖ ≤ q`. The same `U_g` is used in every round, or one per gate.
  * Nothing else is noisy: data idles, preparations and measurements are ideal.
  * There is no bath, so the noise is Markovian.
  * This is the weakest setting for a counterexample.
* **What a counterexample must be.** A threshold statement is uniform over postselected circuits.
  So a counterexample must be a family with `q` fixed and the size growing, with the distance
  growing too. A fixed distance fails over long times under any noise.
* **The quantity computed.**
  * Write `V` for the map from the logical input to the unnormalized accepted output.
  * `M = V†V` on the logical space is the acceptance POVM element.
  * The *logical bias* is `β = (λ_max − λ_min)/(λ_max + λ_min)`.
  * Over `R` rounds, postselection can multiply the odds between two logical states by up to
    about `((1 + β)/(1 − β))^R`. This is a weak measurement of a logical operator.

### Results

1. **Repetition code (bit flip), distance `d`.** Take the error `exp(−iθ |0⟩⟨0|_data ⊗ Y_anc)`
   after each CNOT; its deviation is `θ`.
   * The per-round ratio `P(acc | 0̄)/P(acc | 1̄)` is exactly `cos^{2(d−1)}(2θ)`. This was checked
     numerically for `d = 3, 5, 7`, to `10⁻¹⁵`.
   * Start from `|0̄⟩` with coherent preparation errors that give `|1̄⟩` an amplitude of order
     `q^d`. The posterior odds of `|1̄⟩` reach `1` after about
     `R ≈ d log(1/q) / (2(d − 1) θ²) ≈ log(1/q)/(2q²)` rounds, *for every* `d`.
   * So the postselected repetition memory has no threshold under Markovian coherent noise.
   * The reason is that `Z̄ = Z_i` can be seen locally: the code is classical. The same failure
     occurs for *i.i.d. stochastic* noise whose faulty CNOT flips the ancilla only when the data
     bit is `0`. This is not a coherent effect.
2. **Genuine quantum codes, single-ancilla extraction**, with one shared two-qubit error optimized
   by L-BFGS from three random starts. The values are lower bounds on the largest bias:

   | code | `q = 0.01` | `0.02` | `0.04` | `0.08` |
   |---|---|---|---|---|
   | `[[4,2,2]]`, `d = 2` | | `0.0040` | `0.0139` | `0.064` |
   | Steane, `d = 3` | `0.0012` | `0.0047` | `0.0183` | |

   The bias is of order `q²` for both codes.
   * For Steane one might expect `q³`. With a single ancilla per check, one fault on the ancilla
     spreads to a weight-2 data error (a hook). Paired with one more fault, it makes a weight-3
     logical operator, so the bias appears at `q · q`.
   * Fault-tolerant extraction (Shor or flag) should give `q³`. I have not computed it.
3. **Why: the logical bias needs a logical operator.** This is on paper and not proved.
   * Expand `U = Σ_Φ W_Φ`. Then `P(acc | ψ̄) = Σ_{Φ,Φ'} ⟨W_Φ ψ̄, Π W_{Φ'} ψ̄⟩`.
   * Suppose the propagated data errors `E_Φ, E_{Φ'}` combine to something that is not a logical
     operator. By the Knill–Laflamme conditions (local indistinguishability), the term is then
     the same for every code state.
   * So `|P(acc | ψ̄) − P(acc | φ̄)| ≲ 2 Σ_{m ≥ d_eff} C(2L, m) q^m (1 + q)^{2L}`. Here `d_eff`
     is the least `|Φ| + |Φ'|` whose propagated errors combine to a nontrivial logical operator.
     It is `d` for fault-tolerant extraction and `2` for the Steane circuit above.

### Consequence and proposal

* With a bath (B2) the bias is of order `q` for every `d`, because the bath carries the record.
  Without a bath and with a genuine quantum code it is of order `q^{d_eff}`.
* A Markovian counterexample family would need `R q^{d_eff} ≳ d log(1/q)`, which means
  exponentially many rounds in `d`.
* For schemes whose distance grows like the logarithm of the size (concatenated codes, the
  surface code), `R q^{d}` tends to `0`. So this mechanism gives no counterexample. It points to
  a *positive* answer to AGP's §14 question for Markovian coherent noise with genuine quantum
  codes and fault-tolerant extraction.
* **Proposed Lean target, in the model of `CoherentAcceptance`:** a logical-bias bound for one
  gadget.
  * Hypothesis, the abstract Knill–Laflamme condition: for `|Φ| + |Φ'| < d_eff`, the pairing
    `⟨W_Φ ψ̄, Π W_{Φ'} ψ̄⟩` does not depend on the code state.
  * Conclusion: `|P(acc | ψ̄) − P(acc | φ̄)| ≤ 2 Σ_{m ≥ d_eff} C(2L, m) q^m (1 + q)^{2L}`-type
    bound.
  * Combined with A1 (`p_acc ≥ 1 − ((1 + q)^L − 1)²`), the posterior odds move by at most a
    factor `1 + O((2Lq)^{d_eff})` per gadget.
  * This is the coherent counterpart of the Bayes step in AGP's Lemma 4.
  * A full postselected threshold for Markovian coherent noise, carried through the
    concatenation, stays open and large.

## (D) Multi-level postselection under Markovian coherent noise: step 1 (paper)

Status: paper only, 2026-12-25. This step finds neither a proof nor a counterexample. It
identifies the missing ingredient and one narrower lemma that is provable.

### Model

* Postselected concatenated scheme as in AGP 0703264: error-detecting codes (for instance C4,
  distance 2), exRecs with leading and trailing error detection, postselection on every
  detection.
* Every level-0 location applies a fixed unitary `G_l + D_l` with `‖D_l‖ ≤ q`. There is no bath:
  the noise is Markovian.
* A threshold statement must hold with `q` fixed, for every circuit, at a level chosen for the
  circuit's size. Following the coordinator's note, coherent drift is counted in amplitude:
  `M` gadgets add `M q²`, not `√M q²`.

### 1. The coherent drift is the usual pair counting, not a counterexample

* One level-1 gadget can push the level-1 logical state at amplitude order `q^{d_eff}`, with
  `d_eff = 2` for C4 or single-ancilla extraction. Section (C) shows this numerically.
* Between two level-2 detections, the `M₂` level-1 gadgets of one level-2 exRec add this
  coherently, to `M₂ q^{d_eff}`.
* Level-2 detection then rejects, or passes as a level-2 fault, the level-1 logical component.
  This is the amplitude recursion `q_{k+1} ≈ C(A,2) q_k²` of the coherent tower, with `M₂`
  inside the pair count `A`.
* For a drift to survive the level-(k+1) checks it must be a level-(k+1) logical operator, of
  weight at least `2^{k+1}` in level-0 faults. Its amplitude per gadget is then `q^{2^{k+1}}`.
  Over a circuit of `N_k ~ T s^k` locations the accumulated drift is `N_k q^{2^{k+1}} → 0`.
* So no family with fixed `q` and growing level comes from drift alone.

### 2. The missing ingredient: a multiplicative bound on acceptance

* Write the accepted output as `v = Π_acc U ψ`, with the measurements deferred.
* The failing part is bounded *additively* by the tower argument: by the support form of
  Lemma 14.5, only fault paths that are bad at the top level contribute. So
  `‖Π_fail v‖ ≲ (1 + p_L)^T − 1`.
* The correct part is not bounded from below. Accepted fault paths that do no harm (phases,
  stabilizers) interfere with the ideal path, and detected faults are removed. In general
  `‖v‖ ~ e^{−c N q²}`, exponentially small in the size `N` of the postselected circuit.
* So `P(fail | acc) ≤ ‖Π_fail v‖² / ‖v‖²` needs `p_L` smaller than `e^{−c T s^L q²}`, which fails
  for large `L` because `s > 2`. An additive coherent bound cannot work.
* AGP avoid this with a *multiplicative* step, Lemma 4 with sealed clusters. Acceptance outside a
  sealed cluster is independent of what happens inside, so the exponentially small factors
  cancel in Bayes' rule.
* The coherent counterpart needs, for the postselected evolution `O` outside a cluster and two
  code states `x, y`, a ratio bound `‖Π O x‖² ≤ (1 + δ) ‖Π O y‖²` with `δ` small. Every coherent
  bound we have, including `CoherentLogicalBias` and `CoherentAcceptance`, is additive. For a long
  `O` the additive error (`(1 + q)^{2N}` factors) is far larger than `‖Π O y‖²`.

### 3. A provable special case: ideal checks between gadgets

* Suppose the state between gadgets is projected onto the code space: noiseless detection with
  postselection at gadget boundaries.
* Then each gadget acts on the logical space as a `K × K` matrix `M_i = P_C O_i P_C`.
* Condition numbers are submultiplicative, so
  `max_x ‖M x‖² / min_y ‖M y‖² ≤ ∏_i (1 + β_i)/(1 − β_i)` for `M = ∏ M_i`.
* Here `β_i` is the logical bias of gadget `i`, bounded relatively by `CoherentLogicalBias`
  divided by `CoherentAcceptance`'s `p_acc ≥ 1 − ((1 + q)^{L_i} − 1)²`.
* This is a multiplicative transfer lemma, a rigorous coherent counterpart of AGP's
  independence step, under ideal boundary checks.
* Lean cost: about 250–350 lines (singular values of products of matrices, plus the two existing
  bounds).

### 4. Why the general case is open

* Without ideal boundaries, undetected errors stay in the blocks between gadgets: syndrome junk.
  They act as a *local bath with memory*.
* B2 shows that a bath with memory defeats unbounded postselection. In B2 the bath is
  adversarial and global.
* Here the junk is produced by the fixed level-0 unitaries, and detection limits its lifetime.
  Long-lived memory needs undetectable patterns, of weight `≥ 2^k` at level `k`.
* This suggests a positive answer for Markovian noise. A proof needs a coherent sealing argument
  that controls this junk multiplicatively. I do not have one.
* Whether a B2-type construction works with *local* baths relayed through two-qubit gates, as
  Terhal–Burkard allow, is also open. It would show the local-bath case fails. It would not
  settle the Markovian case.

## (E) Local baths: unbounded postselection has no threshold even with spatially local baths (paper; scope: unbounded postselection only)

Status: paper only, 2026-12-25. The construction below is a sketch, not in Lean.

### The open problem

AGP quant-ph/0703264, §14 (arXiv HTML v2), lists as open "… the reliability of postselected
quantum computation in the presence of (sufficiently local) coherent noise". In §4: "It may be
possible to prove a threshold theorem for postselected quantum computation for non-stochastic
noise … but we will not attempt an analysis of non-stochastic noise in this paper."

### Two points of scope

**Terhal–Burkard's model.** Quotes are from quant-ph/0402104v2, §1.1, eqs. (1)–(4).
* "Every qubit (q1,q2,q3...) of the system has its own bath (B1,B2,B3..)."
* "Only during the time when two qubits interact their baths ... can interact." When they interact,
  "they may interact with one common bath".
* "We do not care about the time-evolution of the baths except that it has to obey the 'local
  bath assumption'". The assumption used for the threshold is "noninteracting qubits have
  noninteracting baths".
* "each bath can have an arbitrarily long memory".
* The small parameter bounds only the system–bath coupling: `Δ_SB[q_i] ≤ λ₀` (eq. (4)), with
  `‖E[q]‖ ≤ t₀ λ₀` (eq. (10)).
* So the bath dynamics, including bath–bath interaction during a gate, is unrestricted apart
  from locality. Model (1) below, with `A_l` an arbitrary unitary on the baths of the location's
  qubits, is theirs and not more generous. The construction also works in the stricter model
  (L′).

**AGP's postselection.** Quotes are from quant-ph/0703264v2. They were checked against the PDF
text on 2026-12-25: §2, §4, §8, eq. (68), §13 and §14 are word for word.
* Their threshold theorem (§9) bounds the error of the simulation, with the analysis conditioned on
  acceptance: Lemma 6 bounds "Prob(I_r bad | global acceptance)". It has no hypothesis on the
  acceptance probability.
* In their scheme only ancilla *preparation* is postselected: "the purpose of the postselected
  computation … is to prepare an ancilla state that is protected by the code C2" (§8). The `C2`
  computation is teleported and not postselected (§9).
* The preparation is repeated until it succeeds. Its acceptance probability satisfies
  `p ≥ (1−ε)^L ≈ e^{−εL}` (eq. (68)), with `L` the size of the preparation. Its level is chosen
  by the noise strength, and §13 calls the cost "a 'mere' multiplicative constant" that "does
  not depend on the size of the quantum circuit".
* **Consequence for (E).** The construction needs a detector measured `M ≫ 2w log(1/θ)/θ'²`
  times *within one postselected unit*. In AGP's architecture every postselected unit has a size
  that depends on `q` but not on the circuit, so `M` is bounded. Then
  `P(accept ∧ not F) ≥ cos^{2M} θ'` per attempt, and the conditional failure stays of order
  `q^{2w}`. So (E) does not touch AGP's architecture, even with local baths.
  * **The protocol with restarts.** AGP analyse conditioning on *global* acceptance (§3),
    while the protocol restarts only the rejected preparation (§2). Under i.i.d. noise the two
    pictures agree; under a bath with memory they need not. Statements in (E) and (F) about "AGP's
    architecture" are about the protocol with restarts, analysed attempt by attempt with bounds
    valid for every bath state, not about AGP's global conditioning as written.
  * **A caveat on "bounded".** A unit's size `L_k` grows with the level `k`, and `k` grows near
    AGP's threshold. Inside one unit, (E)'s bias applies once `M q² ≫ 2^{k+1} log(1/q)`. See
    `coherent_teleportation_scoping.md`, §3.
* (E) concerns
  **unbounded postselection**, where one postselected unit grows with the computation: a fully
  postselected computation, or a postselected memory or preparation of unbounded duration.

### (1) The target model: local baths in the style of Terhal and Burkard

* Every qubit `i` has its own bath `B_i`. The total bath is `⊗_i B_i`.
* A location `l` acting on the qubits `x_l` performs `V_l = G_l + E_l`.
  * `G_l = (ideal location) ⊗ A_l`, where `A_l` is any unitary on `⊗_{i ∈ x_l} B_i`. Baths
    interact only when their qubits interact, but then without restriction.
  * `E_l` acts on the qubits `x_l` and the baths `B_i`, `i ∈ x_l`, with `‖E_l‖ ≤ q`.
* Between locations the baths evolve by their own dynamics, which is arbitrary.
* Terhal and Burkard (quant-ph/0402104) prove a threshold for error *correction* in such a model.
* Stricter variant (L′): bath–bath interactions also count as faults, so `A_l = 1` and every
  cross-bath term is inside `E_l`.

### (2) The construction

Take any postselected scheme, for instance AGP's concatenated error-detecting scheme at level
`k`. Let `w = d_top` be the weight of a minimal top-level logical operator `X̄` (`w = 2^k` for
C4) and `F` its support. Let `a` be a physical ancilla that is measured, and postselected on,
`M` times during the computation, as a check ancilla reused round after round is.

* **The logical fault.** Just after the data block is prepared, the location of each `f ∈ F`
  applies `exp(iθ X_f ⊗ Y_{r_f})`, where `r_f` is a record bit in `B_f`. Its deviation is at most
  `θ`.
  * The branch in which all of `F` faulted has amplitude `sin^w θ` and carries `X̄`.
  * `X̄` is undetectable at every level: its restriction to a level-`j` block is trivial or a
    level-`j` logical operator.
  * Partial branches carry detectable errors and are rejected.
* **The relay.** At every gate between qubits `i` and `j`, `A_l` copies the record registers
  between `B_i` and `B_j`. This is a permutation unitary on the baths, free in model (1).
  * The interaction graph of a fault-tolerant scheme connects any two qubits of a top-level
    block within `O(k)` rounds: level-1 checks connect qubits inside a level-1 block, and
    transversal gates connect blocks.
  * After those rounds, `B_a` knows whether the fault set is exactly `F`.
  * A record may arrive twice, by different paths. A copy by XOR would then cancel it. The relay
    therefore uses a reversible copy that marks what has been received, or keeps a growing log;
    the baths have no size limit, so this is a permutation of bath basis states.
* **The bias.** Before each check measurement made after the record has arrived, a location on
  the measured ancilla `a` applies a rotation by `θ' ≤ q` of `a`, controlled on "fault set ≠ F" in
  `B_a`.
  * **Fresh ancillas.** Terhal–Burkard's ancillas are fresh ("prepared off-line in the exact
    computational state"), and the baths a qubit meets may change over time (their §4). So the
    construction does not use one ancilla reused `M` times. Each check measurement uses an ancilla
    whose bath receives the record at its first gate with the data. This uses only the local bath
    assumption.
  * **Measurements.** In Terhal–Burkard §1.4 a measurement becomes a coherent copy into a record
    qubit that then has no bath. The bias acts on the ancilla before that copy, while it still has
    a bath, so it is allowed.
  * Every branch other than "exactly `F`" then gives a nontrivial outcome with probability
    `sin² θ'` at each measurement, and is rejected.
  * The branch "exactly `F`" is never rotated.
* **Result.** `P(fail | acc) ≥ sin^{2w}θ / (sin^{2w}θ + cos^{2M}θ')`, which tends to `1` once
  `M θ'² ≫ 2w log(1/θ)`.
  * **Every level `k`.** Bias *every* check measurement of the top-level block after the record has
    arrived. One logical round at level `k` has at least of order `2^k = w` physical check
    measurements on the block, so `M ≥ c D w` for a computation of logical depth `D`.
  * Then `M θ'² ≥ c D w θ'² ≫ 2 w log(1/θ)` as soon as `D ≫ log(1/θ)/θ'²`, whatever the level
    `k`. A threshold theorem may choose `k` as it likes; this does not help it.
  * **A circuit family where the failure is visible.** A logical memory of depth `D` that prepares
    `|0̄⟩` and measures `Z̄`. `X̄` flips its output.
  * So for every fixed `q > 0` and large enough `D`, accepted runs of this family fail with
    probability close to `1`: **no threshold for unbounded postselection with local baths.**
* **Model (L′), restricted.** Copying a record bit needs a coherent rotation, built up over about
  `π/(2q)` interactions of *the same two baths*.
  * The construction works in (L′) only for schedules in which a fixed pair of qubits interacts at
    least `π/(2q)` times: for instance a data qubit meeting the same physical check ancilla in
    every round. Each hop then costs about `1/q` rounds of time but no amplitude.
  * It does not apply to schemes in which every ancilla is fresh, such as Knill's and AGP's
    teleportation schemes, where no pair meets twice. For those, (L′) is open.

### Answer to the coordinator's question (2)

* Spatial locality does not force the bias down to `q^d`.
* The bias per check measurement is of order `q`, in probability `q²`, at every level, because
  the record of the `w` faults is classical information carried by the baths. Locality only
  delays its arrival at the detector.
* The suppression `q^d` of section (C) needs the memory to be *absent* (Markovian noise). Then
  the only record of the faults is in the data, where it is invisible below weight `d`.

### Where the construction stops

* With a finite memory time `τ` (bath correlations forgotten after `τ` rounds), each detector
  sees only `M ≲ τ` measurements after the record arrives.
* `M θ'² ≫ 2^{k+1} log(1/θ)` then fails at large `k`.
* So bounded memory time, not spatial locality, is what would block it.

### Which part of AGP's §14 this settles

If written out rigorously, this settles the reading "spatially local" of AGP's "(sufficiently
local) coherent noise" negatively. With local non-Markovian baths, even Terhal–Burkard style
where error correction has a threshold, unbounded postselection has none. Bath memory in *time*
suffices. Open:
* Markovian coherent noise (section (D));
* baths with bounded memory time.

### Lean

B2 (`CoherentNoThreshold`) already has the abstract mechanism **for the record**. It does not have
the repeated *measured* bias of (E): in Lean the flag is rotated coherently, unmeasured, and
rejects the other branches with certainty. If some detector rests unmeasured for `π/(2θ')`
locations, the Lean mechanism applies directly and gives `P(fail | acc) = 1`. A local version would need a
circuit model with qubit-indexed baths and the relay through a concrete check schedule. The
library's coherent model has no per-qubit bath locality, so this is a new model. It is large,
and I do not propose it.

## (F) AGP's architecture (bounded postselection with repeat-until-success) under coherent noise with a bath (paper)

Status: paper, 2026-12-25, corrected the same day after review. The factory lemma (c) is
proved in Lean (`FTQCLean.FT.Postselection.RepeatUntilSuccess`). The threshold verdict is
**conditional** on two steps, (i) and (ii) in (4), and (ii) is open.

### (1) The model

* The noise is Gottesman's locally bounded coherent model with one arbitrary bath (`QNoise`), or
  Terhal–Burkard's, which is a special case.
* An **ancilla factory** makes at most `N` attempts.
  * **An attempt** is a postselected circuit of bounded size `L`, for instance a level-`k`
    `C1`-protected preparation with every detection postselected. Its size depends on `q` and
    `k`, not on the computation.
  * The attempt's result is a Kraus pair on system ⊗ bath: `T_acc` (all detections trivial)
    and `T_rej` (some detection fired). The discarded ancilla qubits and all records go into the
    bath.
  * The factory runs attempts until the first acceptance; with no acceptance in `N` attempts it
    reports a failure.
  * The circuit is therefore **adaptive**: a Kraus tree branching on the attempt outcomes.
* Within one factory the records are never read by the rest of the computation. So the whole
  factory is a single operator into system ⊗ (bath ⊗ record), with the record `j` of the
  accepting attempt kept coherently in the bath:
  `V_F = Σ_{j < N} T_acc T_rej^j ⊗ |j⟩ + (failure branch T_rej^N) ⊗ |fail⟩`.
  `V_F` is a contraction.

### (2) The one-level statement

* **(a) Rejection is bounded in operator norm.** Suppose the rejected branch is a single Kraus
  operator `T_rej = P_rej V`, with `V = Σ_Φ W_Φ` the attempt's fault-path sum, `‖P_rej‖ ≤ 1`, and
  the ideal attempt always accepted: `P_rej W_∅ = 0` for every bath state. Then
  `‖T_rej‖ ≤ ‖Σ_{Φ ≠ ∅} W_Φ‖ ≤ r := (1 + q)^L − 1`.
  * This needs the outcomes recorded coherently, with one final acceptance test (deferred
    measurement).
  * If only `‖T_acc x‖² + ‖T_rej x‖² ≤ ‖x‖²` and the acceptance bound A1 are used, one gets the
    weaker `‖T_rej‖ ≤ √(1 − (1 − r)²) ≤ √(2r)`. The Lean instance for cultivation uses this
    weaker form, because `CultivationCoherent.Stage` has mid-circuit ideal projectors.
* **(b) Accepted part, relative to a target.** Write `T_acc = A + B` with `‖B‖ ≤ β`, where `A`
  maps into a set of *correct* outputs.
  * **Correction.** The earlier version asked that fault paths with at most `t` faults give
    exactly "ideal ancilla ⊗ bath junk". That fails for every real preparation with `t ≥ 1`: a
    single fault after the last verification step (an idle or the final gate) is never detected
    and leaves a weight-1 error.
  * So "correct" must be relative to an **ideal decoder**: `D ∘ A = Ideal ⊗ c`. Equivalently,
    as in `CultivationCoherent.corr`, the components of the output along the code states are
    those of the ideal state tensored with one bath vector.
  * With this target, fault paths with at most `t` faults are correct by the fault-distance
    property. A2's count gives `β := C(L, t + 1) (2eq)^{t+1}`, as an operator bound without
    division.
* **(c) Factory lemma.** Every record `j < N` of `V_F` is within `‖B T_rej^j‖ ≤ β r^j` of a
  correct output `A T_rej^j`, and the failure branch has norm at most `r^N`. The records are
  orthogonal, so in operator norm
  `‖V_F − G_F‖² ≤ β²/(1 − r²) + r^{2N}`, hence `‖V_F − G_F‖ ≤ β / (1 − r) + r^N`, with
  `G_F := Σ_j A T_rej^j ⊗ |j⟩`.
  * The factor `1/√p_acc` of A2 appears here as the geometric factor.
  * `p_acc` per attempt is at least `(1 − r)²`, a constant, for bounded `L`.
* **(d) What the factory is.** By (b), `G_F` is correct only after the ideal decoder. So the
  factory is a location **at the level of the decoded block**, with amplitude
  `q₁ := β/(1 − r) + r^N`. It is not a physical `QNoise` location, and the coherent tower theorem
  (`exists_level_wrongProbQ_exact`) cannot be applied to it directly. See (4)(ii).
* **(e) Locality.** The bath may correlate factories with each other and with the rest. That is
  allowed by the model, because `QNoise` permits an arbitrary bath with memory.

### (3) Where the multiplicative problem of (D) enters: it does not

* In (D) and (E) one postselected unit grows with the computation, so the computation's own
  output is conditioned on an exponentially unlikely event. Only multiplicative control would do.
* With repeat-until-success, every postselected unit is bounded, and the factory as a whole is
  (up to `r^N`) *not* postselected: it always ends with an accepted ancilla.
* All bounds in (a)–(c) are additive and in operator norm, valid for every bath state. No
  normalization by a small acceptance probability occurs. The bath's freedom to bias acceptance
  costs it amplitude in every attempt (`‖T_rej‖ ≤ r < 1`), so repetition does not help it.
* The (E) construction fails here, as noted there: `M` is bounded per attempt.

### (4) Verdict (corrected)

* **Proved:** the factory lemma (c), in Lean, for an arbitrary target map, and its instance for
  the cultivation check stage. It is the piece that removes the multiplicative problem of (D).
* **Conditional:** AGP's architecture has a threshold under coherent noise with a bath **if**
  * **(i)** the factories are treated as locations at the decoded level, as in (2)(b) and (d);
    this is a correct restatement, not an extra assumption, and
  * **(ii)** the `C1` teleportation gadgets (transversal Bell measurements into the ancillas, at
    every level of `C4`/`C6`) are themselves level-reduced under coherent noise to locations at
    the decoded level.
* **(ii) is open.** It is AGP's main argument (their Lemma 6 and §9), not a modelling step. The
  library has no coherent version of it. The earlier statement that only a modelling step
  remained was wrong.
* **No obstruction or counterexample** appears in this architecture.
* (E) is consistent with this: it needs unbounded postselected units.

### (5) Addendum after reading AGP §§2, 3, 7–9 (2026-12-25)

See `coherent_teleportation_scoping.md` for details.

* **Teleportation.** AGP teleport only at the `C2` level. Their `C1` rectangles are error
  detection followed by a gate (§2, Fig. 2), and §3 excludes teleported `C1` gadgets. So (ii) in
  (4) is the reduction of one `C2` teleportation layer, not one at every level of C4/C6.
* **Size of the postselected unit.** The unit is the whole level-`k` `C1` simulation of a `C2`
  ancilla encoder. Its size `L_k` grows like `A^k`, and `k` grows as the noise approaches AGP's
  threshold. (3) said every postselected unit is bounded. That is true in the size of the
  computation, but the factory lemma needs `‖T_rej‖ < 1`, which the crude bound gives only for
  `q L ≲ ln 2`. Beyond that, the multiplicative problem of (D) returns inside one attempt.
* **What follows.** "Removes the multiplicative problem" holds only for attempts of small total
  amplitude. In that regime the provable threshold is lower than that of the coherent Steane
  tower already in the library.

## (G) Markovian coherent noise, one postselected unit with `qL ≫ 1`: multiplicative control (paper)

Status: proof sketch, 2026-12-25. Its key lemma is checked numerically
(`postselection-scripts/cone.py`). It is not in Lean.

**Answer.** For a single-level unit of repeated detection rounds of a code, under coherent noise
**without a bath**, the accepted logical error is bounded **multiplicatively**: by
`C Σ_r β_r`, with no division by the total acceptance probability. This holds for any number
of rounds, so `qL ≫ 1` is allowed, provided each *round* has small total amplitude
(`n_round q ≲ 0.1`). Concatenated units (AGP's) are not covered.

### Model

* A code of distance `d`. The unit has `M` rounds; round `r` is a circuit of `n_r` locations
  (syndrome extraction with fresh ancillas, possibly a logical gate `Ū_r`), and its ancilla
  outcomes are postselected on "trivial".
* Every location applies a fixed operator `G_l + D_l` on the system only, with `‖D_l‖ ≤ q` and
  `D_l` local. The operators may differ from location to location and be chosen adversarially in
  advance. There is no bath.
* Ancilla measurements are projectors. Measurement faults are faults of the circuit before them,
  so hook and misreport-type faults are included through `D_l`.

### Step 1: each round as a transfer operator on syndrome junk

* Between rounds the state lies in `⊕_s E_s C`, where `C` is the code space, `s` ranges over
  syndromes, and `E_s` is a fixed minimum-weight representative. Identify this space with
  `V ⊗ ℂ^K`, where `V` is spanned by the junk labels `s` and `e₀` is the label of syndrome `0`.
* **Knill–Laflamme / fault distance.** For fault paths whose faults, together with the
  representatives of the incoming and outgoing junk, have total weight `< d`, the round acts as
  `T ⊗ Ū_r`, with `T` on `V` independent of the logical state. This is
  `CultivationCoherent.markovOut_mem_corr` with the bath replaced by `V`.
* The other paths form `B_r`, with `‖B_r‖ ≤ β_r := C(n_r + 2w, d)(2eq)^d`-type, by the count of
  `norm_sum_card_ge_le`. Here `w` bounds the junk weights; a graded version charges
  `q^{d − w}` on junk of weight `w`.
* **The transfer matrix is a perturbed rank-one projection.** Write
  `T_r = [[α_r, a_r], [b_r, J_r]]` in `ℂ e₀ ⊕ V'`:
  * `|α_r| ≥ 1 − ε`, `‖a_r‖, ‖b_r‖ ≤ ε`, with `ε = (1 + q)^{n_r} − 1`;
  * `‖J_r‖ ≤ ε'`, where `ε'` is the amplitude with which nonzero-syndrome junk *survives* one
    round. Survival needs a fault that hides or cancels it, since the ideal round rejects it.
    So `ε' = O(n_r q)`, with no memory.

### Step 2: the cone lemma (linear algebra)

Let `δ = ε/(1−ε)`, `δ' = ε'/(1−ε)`, and suppose `δ ≤ 1/8`, `δ' ≤ 1/4`.
* **Invariance.** The cone `{(x₀, w) : ‖w‖ ≤ 2δ|x₀|}` is invariant under every `T_r / α_r`: the
  slope maps by `s ↦ (δ + δ's)/(1 − δs)`.
* **Contraction.** On the cone, the slope map contracts by `c ≤ δ' + 3δ² < 1`. So two cone
  vectors with `x₀ = 1` have `e₀`-growths whose ratio is `exp(O(δ²/(1 − c))) = 1 + O(δ²)` over
  any number of rounds. Products of `T` are approximately multiplicative in their `e₀`-growth:
  `g(0..M) ≈ g(0..r) · g(r+1..M)`.
* **Leakage.** A vector `z` outside the cone reaches `e₀` only through couplings of size `δ`,
  and its pure-junk part decays like `δ'^k`. Hence
  `‖T_M ⋯ T_{r+1} z‖ ≤ C ‖z‖ g(r+1..M)`.

### Step 3: the multiplicative bound

* Expand `∏_r (T_r ⊗ Ū_r + B_r)` in the set of rounds where `B` acts.
* The term with no `B` is `(T_M ⋯ T_1 e₀) ⊗ ∏ Ū_r ψ`. It is correct, and its norm is
  `g(0..M)`, which may be exponentially small: this is the acceptance amplitude.
* A term with `B` at round `r` has norm at most `g(0..r−1) · β_r · C g(r+1..M)`. That is at most
  `C' β_r g(0..M)` by Step 2.
* So `‖accepted − correct‖ / ‖correct‖ ≤ ∏_r (1 + C' β_r) − 1 ≈ C' Σ_r β_r`. This is
  multiplicative. The amplitude `Σ_r β_r ~ M n^d q^d` is the honest coherent accumulation, and
  it is consistent with the bias `q²` found numerically in (C) for `[[4,2,2]]` and Steane.

### Numerical check of the cone lemma

`postselection-scripts/cone.py` uses random `T_r` with `ε = ε'` between 0.02 and 0.2, `M = 400`
and junk dimension 5. The quantity `max_z ‖T_M⋯T_r z‖ · g(0..r) / g(0..M)` stays below 1 while
`g(0..M)` falls to `10⁻³⁹`. With persistent junk (`J = I`, `ε' = 1`) the ratio grows; an
adversarial choice makes it unbounded, which is B2.

### Where it stops, and the dividing line

* **What makes it work is `ε' < 1`:** junk is erased (rejected) each round. A bath with memory is
  junk with `ε' = 1` (bath states are never detected), which is exactly B2 and (E). With a
  bath of finite memory time, the same argument applies over windows longer than the memory
  time. This makes (E)'s "bounded memory time, not locality" precise.
* **Distance 2** (C4, AGP's `C1`): no junk of weight `≥ 1` is good, so `V = ℂ e₀` up to bad
  terms. The bound reduces to the ideal-boundary case (D)(3), and it holds.
* **Not covered.**
  * Concatenated units. Level-`k` junk contains level-`(k−1)` junk, and the per-round amplitude
    at level `k` must come from a level reduction in this transfer form. That is P8/P10 of
    `coherent_teleportation_scoping.md`; it is open.
  * Rounds with large amplitude (`n_r q ≳ 0.1`).
* **Lean.** About 600–800 lines: the cone lemma, abstract on `ℂ ⊕ V'`, 200–250; the round
  decomposition `T ⊗ Ū + B` for a Stage-like model with junk sectors, 300–400; assembly, 100–150.

**Update.** The complete proof, with constants and corrections to this sketch, is in
`memoryless_postselection.md`. The corrections are a graded cone, `n_r q ≲ 1/360`, and an end
term `(8η)^{⌈d/2⌉}`.
