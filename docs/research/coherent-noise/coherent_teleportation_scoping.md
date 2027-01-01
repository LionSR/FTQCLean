# A coherent level reduction for AGP's teleported gates: scoping (paper)

Status: paper only, 2026-12-25. This is a scoping note: no theorem in it is proved.
AGP is quant-ph/0703264v2, read from its PDF text for §§2, 3, 7, 8 and 9.

## 0. What AGP's architecture is (correction to the task's framing)

* **There is one level of teleportation, not one per level.** Per AGP §2, the simulated gates act
  on blocks of a high-distance code `C2`. "These C2 gates, as well as the error correction, are
  realized using 'teleportation'": a transversal Bell measurement of a data block with one block
  of a `C2` ancilla. The Pauli correction is kept as a classical record.
* **`C1` (= Knill's C4/C6) is not teleported in AGP.** It is used only inside the ancilla
  preparation. Its rectangles are an error-detection gadget followed by a gate (§2, Fig. 2), and
  §3 says: "A different formulation of the level-1 simulation uses teleportation … and our
  analysis does not apply to such gadgets."
  * So "the `C1` teleportation gadgets at every level of C4/C6" (task item (ii)) is not AGP's
    scheme.
  * AGP's level reduction (Lemma 7, §8) is for error-detection rectangles, conditioned on global
    acceptance (Lemma 6).
* **The postselected unit is the whole level-`k` `C1` simulation of one `C2` ancilla encoder.**
  * It is accepted only if "no error is detected at any level in any simulated gate" (§2).
  * If an error is detected, "the ancilla preparation is aborted, and begins again from scratch".
  * Its size `L_k` grows exponentially in `k`, and `k` grows as the noise approaches AGP's
    threshold (§2: "the value of k will depend on how close the fault rate is to the threshold").
  * It is bounded in the size of the computation, not in `k`.
* **Lemma 6 is a multiplicative control.** It bounds `Prob(I_r bad | global acceptance) ≤
  (ε²/ε₀)^r` under *locally correlated* stochastic noise (§4.2), a model chosen so that
  adversaries cannot bias acceptance. AGP §4.2 excludes non-stochastic noise explicitly.

## 1. Question (1): can a teleported gate with a factory ancilla be an exRec in operator form?

**One level: yes, in the operator form "ideal decoder ∘ gadget = logical gate ∘ ideal decoder ⊗
(bath and junk operator)", on inputs in the `r`-filter. Most of it is already in the library.**

* **Operator-form fault-tolerance properties exist.** Gottesman's Chapter 10 properties are stated
  per Kraus branch, in operator form, for any code (`FTQCLean.FT.Gadget.StabilizerCode.Gadgets`):
  * `QCode.IdealDecoder.IsFTGate` is GPP plus GCP, where GCP is `DecodeCorrectWith` (each output
    decoder branch after the gadget, on filtered states, is a combination of input decoder
    branches followed by `U`);
  * `ftGateSpace` shows the property is a **subspace** of operators (Theorem 10.1).
* **The teleported Clifford gadget satisfies them.** `PauliFrame.ECCircuit.teleCircuit_clifford_isFTGate`
  and `teleCircuit_blocks_isFTGate` give `IsFTGate` with `#Φ` faults, for every stabilizer code
  of distance `≥ 2t+1`. This holds for every Bell record and every choice of Kraus operators
  of CP maps at the faulty locations.
  * Every matrix is a scalar times a Kraus operator of a trace-preserving map, so this extends to
    arbitrary operators by multilinearity.
* **A bath costs nothing at one level.** A coherent fault path is
  `W_Φ = Σ_k (⊗_l M_{l,k}) ⊗ B_k`, a finite sum in the algebraic tensor product. By the subspace
  property and the linearity of `DecodeCorrectWith`, `D_out W_Φ = (U ⊗ J_Φ) D_in` on
  `r`-filtered inputs tensored with the bath, for every `Φ` with `#Φ ≤ t − r`.
* **Records go into the decoder.** With the records in register cells (as in `QCoh`), the Pauli
  frame is not applied: the decoder reads the record. The decoder `Σ_m |m⟩⟨m| ⊗ D P_{c(m)}` is
  still an isometry.
* **But the existing tower theorem does not apply.** `QCoh.exists_level_wrongProbQ_exact(_weights)`
  is about the Steane simulation `STower.towerS`. Its level reduction (`pushS`, `cbadS`,
  `levelReductionS`, and `LiftStab` for the statistical distance) goes through the Born-support
  and Gram forms, with a classical decoder of records. It is not in the operator form, and it is
  specific to Steane gadgets with decoded (not postselected) verified ancillas.
  * Reusable: `FaultWeights`, the fault-path expansion, the generic exRec count
    `DagExRec.Wiring` (any `Loc`, `Lk`, gadget types), and `IsLocallyBounded.coarse`.
* **The natural composition** is therefore not "the tower with teleported gadgets". It is: one
  `C2` teleportation layer, reduced in operator form to *decoded-level* coherent noise, given as
  `FaultWeights` of the decoded circuit, with the existing Steane tower on top. That needs the
  decoded-level noise to be below `1/cohX`.

## 2. Question (2): new pieces and estimates

| piece | content | estimate |
|---|---|---|
| P1 | coherent locations of `teleCircuit` with record cells and a bath (on `CultivationCoherent.Sp`/`tens`, or on `QCoh` cells) | 150 |
| P2 | per-operator `IsFTGate` from the CP-Kraus version (scaling plus multilinearity of `krausOp`) | 40–80 |
| P3 | `IsFTGate` tensored with bath operators: `D_out W_Φ = (U ⊗ J_Φ) D_in` on the filter, for `#Φ ≤ t − r` | 120 |
| P4 | fault-path expansion and the count of bad paths (`markovOut`, `norm_sum_card_ge_le`) | 80 |
| P5 | the record-controlled decoder as an isometry; the Pauli frame folded into it | 100 |
| P6 | the factory ancilla: accepted good branches as two-block FT preparation branches (PPP, PCP for `(I ⊗ Ū)|Φ̄⟩`) plus `B`, through `RepeatUntilSuccess.factory_exists`; a vector-level version of `teleCircuit_hilbert_isGa`'s preparation hypothesis | 150 |
| P7 | the statement and its assembly | 100 |
| — | **one-level first stage, total** | **≈ 650–800** |
| P8 | operator-form reduction of a whole `C2` circuit to `FaultWeights` of the decoded circuit (overlapping Knill exRecs, truncation, the `pauli` field) | 1000–1500 |
| P9 | a verified, postselected `C2` ancilla preparation circuit whose accepted branches satisfy PPP/PCP (the hypothesis of P6) | 300–500 per code |
| P10 | the coherent version of AGP's Lemma 6/7 for the `C1◦k` preparation (multiplicative acceptance control) | open, see §3 |

## 3. Question (3): the riskiest steps

* **P8 (the decoded-level reduction in operator form)** is the riskiest piece of work.
  * GCP holds only on `r`-filtered inputs. A decoder `D†` inserted between exRecs produces
    inputs with every syndrome, and a good teleportation fails on high-weight inputs.
  * So exRecs must include the previous ancilla, they overlap, and the truncation of
    Procedure 14.1 must be redone in operator form.
  * The library avoided exactly this step for the Steane tower: it took the support and Gram
    forms instead.
* **P10 is a risk of a different kind: it may be false.** In the factory lemma, `r = ‖T_rej‖ < 1`
  and the bound is `β/√(1 − r²) = β/√p_min`. With the crude bound `r = (1+q)^L − 1`, this needs
  `qL < ln 2` per attempt. AGP's units have `L_k` growing like `A^k`; for physical `q` near AGP's
  threshold, `qL_k ≫ 1`.
  * Then the multiplicative problem of (D) is back *inside one attempt*.
  * The bias mechanism of (E) applies to a single unit once `M q² ≫ 2^{k+1} log(1/q)`, with `M`
    the number of check measurements after the relay, of order `L_k`.
  * For `q² = ε` close to AGP's `ε₀` (`k` large), this holds. So a coherent analogue of Lemma 6
    near AGP's threshold is probably false with a bath with memory. This is a sketch, not a
    theorem.
* **What survives** is the regime `q L_attempt ≲ ln 2`, where the crude bounds hold.
  * Rough numbers: a `C2` ancilla attempt of a few hundred locations with `t = 3`. Then
    `C(500, 4) (2eq)^4 / (1 − r)` is below `1/cohX ≈ 3·10⁻⁶` only for `q ≲ 10⁻⁵`.
  * That is worse than the existing coherent Steane tower alone (`q < 1/cohX`).
  * So in what can be proved, AGP's architecture gains **no threshold** under coherent noise with
    a bath. The Lean work would be structural only.

## 4. Question (4): verdict

* **The full program** (C2 layer + Steane tower on top, P1–P9) is about **2500–3500 lines**,
  dominated by P8.
  * It would give a coherent threshold for AGP's architecture *only in the regime
    `q L_attempt ≲ ln 2`*. That is a lower threshold than the coherent Steane tower already in
    the library.
  * AGP's high threshold, which is the reason for the architecture, needs P10. P10 is probably
    false with memory, by (E)'s mechanism inside one unit.
* **The one-level first stage is reachable in about 650–800 lines.** Its statement: a teleported
  Clifford gate on a stabilizer code of distance `≥ 2t+1`, with a factory ancilla, under coherent
  noise with a bath (per-location `V = G + D`, `D` local to the location and the bath,
  `‖D‖ ≤ q`), on an input in the `r`-filter. Then
  `‖D_out V D_in† − (U ⊗ J)‖` on the filter is at most `C(L, t−r+1)(2eq)^{t−r+1} + q₁`, with
  `q₁ = β/(1−r) + r^N` from the factory.
  * The main risk is P6's interface (the preparation hypothesis of `teleCircuit_hilbert_isGa` at
    vector level).
* **Recommendation.**
  * Do the first stage only if a standalone one-level coherent statement for gate teleportation
    is wanted. It is new as a coherent, bath-with-memory statement for gate teleportation, but
    its content is the linearity of GCP.
  * Do not start P8 to get "AGP under coherent noise": by §3 it cannot reach the point of AGP's
    scheme.
  * The sharper open question is P10's negative form: a rigorous version of (E) for one bounded
    postselected unit with `q L ≫ 1`. That would show that postselection does not raise the
    threshold under coherent noise with memory.
