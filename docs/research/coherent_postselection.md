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

The model is Gottesman's, eqs. (15.41)–(15.42), `IsLocallyBounded` in `FT/Noise/Amplitude.lean`.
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
* **Claim B2 (coherent version, on paper, not in Lean).** The analogue for Gottesman's local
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
  * *Lean.* About 400 lines (qubit registers, the rotations, the branch computation). Not approved.

## Proposed Lean steps

1. **A1 and A2** for an abstract `IsLocallyBounded` weight with an acceptance projector, plus one
   instance from the library's verified gadgets. About 300 lines.
2. **B1** for an abstract postselected circuit with `IsLocalStochastic`. About 200 lines.
3. **B2** on paper first; Lean only if the construction closes.

## (C) Markovian coherent noise without a bath (AGP 0703264, §14): paper and numerics

Status: paper and numerics only, 2026-12-25. Nothing in this section is in Lean. The scripts
are in `docs/research/postselection-scripts/`.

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
