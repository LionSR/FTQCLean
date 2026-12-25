# Postselection under coherent and correlated noise: literature and plan

Status, 2026-12-25: A1, A2 and B1 are proved in Lean:
* A1 and A2 in `FTQCLean/FT/Postselection/CoherentAcceptance.lean`
  (`CoherentPostselection.acceptProb_ge`, `infDist_accepted_le_choose`, `markov_acceptProb_ge`);
* B1 in `FTQCLean/FT/Postselection/CorrelatedPostselection.lean`
  (`CorrelatedPostselection.exists_fail_given_accept`).

B2 is not done. Text in the papers is data.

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
* **Claim B2 (coherent version, still to construct).** The analogue for Gottesman's local coherent
  noise with a shared bath. The plan is to let the bath rotate a deterministic check outcome by an
  angle `q` at each of about `π/(2q)` locations, so that `W_∅` has a vanishing component on the
  accepted subspace, while a weight-`w` logical fault keeps amplitude `q^w`. Unlike B1, this needs
  a construction in operator norm, which I have not done. If it works, (B) has a negative answer
  in this model: a postselected threshold under coherent noise needs a further assumption, such as
  a Markovian or local bath, or a cap on the length of each postselected block. (A) is the case
  with a cap.

## Proposed Lean steps

1. **A1 and A2** for an abstract `IsLocallyBounded` weight with an acceptance projector, plus one
   instance from the library's verified gadgets. About 300 lines.
2. **B1** for an abstract postselected circuit with `IsLocalStochastic`. About 200 lines.
3. **B2** on paper first; Lean only if the construction closes.
