# Syndrome classes for coherent noise (Aliferis–Gottesman–Preskill §11.6): a paper check

**Status: paper analysis and a numerical example; nothing in Lean. Conclusion: eq. (80) of §11.6 is
false as an operator bound for an exRec with arbitrary input. A rigorous version recovers only a
constant factor, not "linear instead of quadratic".**

Source: P. Aliferis, D. Gottesman, J. Preskill, *Quantum accuracy threshold for concatenated
distance-3 codes*, arXiv:quant-ph/0504218 v3, §11 (read from the arXiv HTML).

## What §11 proves and what §11.6 proposes

**Noise model.**
- Local non-Markovian noise of strength `η`: for every set `I_r` of `r` locations, the sum
  `E(I_r)` of the fault paths with faults at all of `I_r` satisfies `‖E(I_r)‖ ≤ η^r` (eq. 59).
- For independent baths with orthogonal branch states, the fault probability is `ε = η²`.

**The proved threshold** (§11.2–11.5).
- The level map is `η^(1) = C · C(A, s) · η^s` (Lemmas 8–9, eqs. 68–72), so
  `η₀⁻¹ = e · C(A, 2)` for `s = 2`.
- With `B` malignant pairs it is `η^(1) = B η² + (C + 1) C(A, 3) η³` (Lemma 10, eqs. 78–79).
- Because the condition is on the amplitude `η`, "the threshold for general local noise is in
  effect the square of the threshold for stochastic noise" (§11.6).

**The proposal of §11.6.**
- Claim: "for two different bad fault paths … to interfere, they must have identical error
  syndromes", because the syndrome ancillas are part of the environment.
- Split the bad paths into `N` classes that cannot interfere, each a sum of at most `M` terms of
  norm at most `e η²`. Then `‖B^(1)‖² ≤ N (M e η²)²` (eq. 80), and `η₀⁻¹ = e M √N` (eq. 81).
- This interpolates between general local noise (`N = 1`, `M = A`) and stochastic noise
  (`N = A`, `M = 1`).
- "Deriving nontrivial bounds on M and N, which we have not attempted, might lead to a substantial
  improvement."

## Three problems with eq. (80)

### 1. Classes interfere through the input's syndrome (operator norm)

The level reduction needs an **operator** bound on the bad part of an exRec: the exRec's input is
the output of the previous exRec, an arbitrary state of computer and bath. The record of a
syndrome measurement is `σ_in ⊕ s(F)`, where `σ_in` is the syndrome of the input error and `s(F)`
that of the fault. When the input is a superposition of syndromes, two paths with
`s(F) ≠ s(F')` produce the same records on different branches and add coherently.

**Example** (`agp_syndrome_classes/agp_interf.py`, output below).
- Setup: data qubits `d₁ d₂` and a fresh record cell `r` that receives Z₁Z₂ through two CNOTs.
- Fault paths: `Y₁ = η · M X₂` (class `s = 1`) and `Y₀ = η · M Z₁` (class `s = 0`), where `M` is the
  extraction.
- Both have norm `η`.
- On the input `(|00⟩ + |01⟩)/√2`, `‖(Y₀ + Y₁) x‖ = 2η`, whereas the quadrature bound gives
  `√2 η`.
- On `|00⟩` (definite syndrome), the quadrature holds with equality.

In general, with `Y = Σ_c R_{s_c} A_c`, where `R_s` shifts the record by `s`, Cauchy–Schwarz over
the input's syndrome components gives only `‖Y‖ ≤ √N · (Σ_c ‖A_c‖²)^{1/2}`. That is the triangle
bound `N M η²` again, and the example shows it is attained. So eq. (80) holds for inputs of
definite syndrome, but not as the operator bound the recursion of §11.3 needs.

### 2. Faults are not in one class; Pauli content is

A coherent fault is an arbitrary operator on its support and the bath. Its record is not a
function of the location. Classes must be defined after the Pauli expansion
`E(I) = Σ_P P ⊗ E_P`, with `‖E_P‖ ≤ ‖E(I)‖`. A pair of two-qubit locations therefore contributes up
to `16² = 256` terms, spread over classes. `M` counts Pauli pairs, not location pairs.

### 3. The syndrome-invisible class is large

Some malignant Pauli pairs leave every record of the exRec unchanged (`s = 0`):
- data errors created after the last syndrome extraction that could see them (for example `X`
  faults on the data side of the last CNOTs of the `Z`-type extraction in the trailing EC, and
  storage faults after it);
- pairs whose syndromes cancel.

They all fall in one class, so `M ≥ M₀`, the number of such pairs. The bound (80) is then at least
`e η² M₀`, and the threshold it gives satisfies `η₀⁻¹ ≥ e M₀`. The "`N = A`, `M = 1`" end of the interpolation
cannot be reached inside one exRec. These errors are recorded only by the next exRec's syndromes,
which the exRec-by-exRec operator bound does not see.

## What a rigorous version can give

- **Paths after the leading EC.**
  - An ideal leading EC records the input syndrome on orthogonal branches and returns each branch
    to the code space.
  - So for fault paths with no fault in the leading EC, classes defined by the records of the
    gadget and the trailing EC are orthogonal for every input, and eq. (80) holds for them.
- **Paths touching the leading EC.**
  - Those paths are summed by the triangle inequality.
  - Result: `‖B^(1)‖ ≤ e η² (B_lead + (Σ_c M_c²)^{1/2})`, where `B_lead` is the number of malignant
    Pauli pairs with a fault in a leading EC.
- **Size of the gain.** In the CNOT exRec the two leading ECs hold a large share of the locations.
  So `B_lead` is a constant fraction of all pairs, and the gain over Lemma 10 is a constant factor
  (expected `≲ 2–3` in `η₀`). The threshold stays quadratic in the stochastic one.

**What "linear" would need.** A global argument: interference only between global fault paths with
identical **global** records, including the records of later exRecs that see the late errors of
problem 3. That is a state-based threshold proof, not the operator-based level reduction of §11 or
of Gottesman Ch. 15. It is not attempted.

## The library

`QCoh` (`FT/Tower/Coherent/Clifford/CoherentClifford.lean`) keeps every outcome in its own register cell (`ℓ²` of the
register, never traced out), so records are orthogonal. The tower, however, is built on operator
bounds (`IsLocallyBounded`, `AmplitudeRep.HasRep`) over arbitrary inputs. Problem 1 applies to it
exactly as to §11.

## The example

```python
# d1 d2 r; M = CNOT(d2->r) CNOT(d1->r); faults eta*X2 (class 1) and eta*Z1 (class 0)
||Y0|| = ||Y1|| = 0.1
operator norm of Y0 + Y1          : 0.2     (quadrature bound 0.1414)
on (|00>+|01>)/sqrt2              : 0.2     (quadrature 0.1414)
on |00>                           : 0.1414  (quadrature 0.1414)
```

## Numbers for a Steane CNOT exRec (`agp_syndrome_classes/steane_classes.py`)

**Model** (simplified, stated in the script).
- Blocks `A, B`. The exRec is: leading ECs, transversal `CNOT A → B`, trailing ECs.
- Steane EC once per type, with ideal ancilla preparation and Pauli-frame correction.
- Faults at every data–ancilla CNOT (15 Paulis), every ancilla measurement (an outcome flip) and
  every gadget CNOT (15 Paulis). There are no storage faults: 119 locations, 1001 single Pauli
  faults.
- Codeword input. No single fault is malignant (checked).
- The class of a pair is the shift of the 8 recorded 3-bit syndromes.

| quantity | value |
|---|---|
| malignant location pairs | 3633 |
| malignant Pauli pairs `T` | 138747 |
| `B_lead` (a fault in a leading EC) | 95424 (68.8 %) |
| remaining pairs | 43323, in 1576 classes |
| `M₀` (no trailing-syndrome shift) | 2016, the largest class |
| `(Σ_c M_c²)^{1/2}` over the remaining pairs | 3994 |
| gain of the valid form, `T / (B_lead + (Σ M_c²)^{1/2})` | **1.40** |
| gain of the invalid form of (80) (all pairs, all records), `T / (Σ M_c²)^{1/2}` | 29.4 |

**Reading.**
- The valid form improves the amplitude threshold `η₀` of the Lemma 10 bound by a factor
  `1.4`, which is `≈ 2` in `ε = η²`.
- Even the invalid form gains only `29`, capped by the invisible class (`M₀ = 2016`, against
  `T / M₀ ≈ 69`).
- Under the same simplifications the stochastic threshold `1/T` and the coherent threshold
  `≈ 1/(e · 1.4⁻¹ T)²` in `ε` are still separated by a factor of order `T`.

**Not modelled.**
- Ancilla preparation and verification faults, storage faults, and inputs with errors in the
  leading EC. All of them make `B_lead` larger.
- So `1.40` is an upper estimate of the gain in this model.

## (C) Thresholds for coherent noise that are linear in `θ²`: what is known, and the simplest case

### Literature

Abstracts were read for all seven papers, and parts of the HTML for 1912.04319 and 1805.08802. **No
rigorous circuit-level threshold with the condition on `θ²` was found.**

- **Beale et al., 1805.08802.**
  - Proves for stabilizer codes that ideal syndrome measurement alone "decoheres" the noise: the
    off-diagonal logical noise is `O(r^{d/2})` (Theorem 2), where `r` is the infidelity.
  - Code capacity. No threshold.
- **Iverson–Preskill, 1912.04319.**
  - Rigorous for the toric code with minimum-weight decoding, but only "provided the noise
    strength decays inversely with the code distance" (`θ ~ 1/L`).
  - It does not prove that coherence is suppressed at fixed `θ`.
- **Bravyi–Englbrecht–König–Peard, 1710.02270.**
  - Numerical threshold estimates for the surface code under rotations (Majorana simulation in
    `O(n²)`).
  - At large distance the logical noise is approximately Pauli.
- **Huang–Doherty–Flammia, 1805.08227.**
  - Proves `D'_◇ ≤ c D_◇^d` (diamond norm) for unitary noise on a single code level.
  - The bound is in the amplitude, not in `θ²`.
- **Venn–Behrends–Béri, 2211.00655.**
  - Numerical: a complex-coupling Ising model mapped to a Majorana network gives `φ_th ≈ 0.14π`
    for the surface code in code capacity.
  - `sin²φ_th ≈ 0.18`, which is above the incoherent `0.11`.
- **Kueng–Long–Doherty–Flammia, 1510.05653.** The average-to-worst-case mismatch is driven by
  coherent errors: infidelity `~θ²`, diamond norm `~θ`. No threshold.
- **Greenbaum–Dutton** (QST 3, 015007, 2018): not read; its arXiv ID was not found.

So the rigorous coherent thresholds that exist are amplitude thresholds, as in AGP §11 and
Gottesman Ch. 15 (the library's `CoherentTower`). The `θ²` thresholds are numerical, and they are
code capacity for the surface code.

### The simplest case, where a global record argument works
(`agp_syndrome_classes/repetition_coherent.py`)

**Setting.** Repetition code of length `n`, an independent rotation `exp(-iθX)` on every qubit,
ideal syndrome extraction into kept records, majority correction.

**One round.**
- The class of a syndrome `s` contains exactly two error patterns: `E` and its complement
  `E ⊕ 1ⁿ`. They differ by the logical `X`.
- After correction, the logical Kraus operator of the class is `a_s I + b_s X_L`, with
  `a_s = cos^{n-|E|}θ (−i sin θ)^{|E|}` and `b_s = cos^{|E|}θ (−i sin θ)^{n-|E|}`.
- So the failure probability is `Σ_s |b_s|²`, which is **exactly** the stochastic failure
  probability at `p = sin²θ`. The threshold is linear in `θ²` (`p < 1/2` in code capacity).
- Checked numerically for `n = 3, 5, 7` to all printed digits.

**`T` rounds (memory).**
- The record history separates the classes. Within a class the logical operator is the product
  `Π_t (a_{s_t} I + b_{s_t} X_L)`, so flip amplitudes **accumulate coherently**.
- The dominant trivial-syndrome class turns the failure probability from `~T q` into up to
  `~(T b₀)²`.
- Numerically, at `n = 3`, `θ = 0.15`, the ratio to stochastic is `1.00, 1.03, 1.08, 1.14, 1.20` for
  `T = 1, 2, 4, 6, 8`.
- The condition per round is still on `p = sin²θ`. The cost is a `T²` against `T` dependence once
  `T |b₀/a₀| ≳ 1`.

**Why this does not extend directly.**
1. **Degenerate codes (surface code).**
   - The class of a syndrome contains exponentially many patterns `E S`, with `S` a stabilizer.
     Their amplitudes `(−i sin θ)^{|ES|} cos^{…}` add coherently.
   - The triangle inequality gives a partition function in `sin θ`, not sin²θ, so the condition
     is quadratic again.
   - Recovering `θ²` needs the sign cancellations, `(−1)^{(|ES|−|E|)/2}`. That is the Majorana and
     complex-Ising structure of Bravyi et al. and Venn et al., which no one has controlled
     rigorously.
2. **Circuit-level faults.**
   - Fault paths that differ by moving a fault across a location without changing records or the
     final error (spacetime-equivalent paths) are in the same global class and add coherently.
   - A global argument would bound `Σ_r (Σ_{paths ∈ r, failing} |amp|)²`. Each minimal path
     carries its `c` equivalent placements, giving roughly `(c sin θ)^{2w}`. That would still be
     linear in `θ²`, with constant `c²`, if the classes contained only such local
     equivalences.
   - But with a degenerate code, classes again contain stabilizer-equivalent paths, as in 1.
3. **Concatenated distance-3 codes**, the setting of AGP.
   - Degeneracy is small at level 1: Steane stabilizers have weight 4 and the code is
     non-degenerate for weight-1 errors.
   - **Bounded candidate for a rigorous `θ²` statement.** One level of a non-degenerate code
     with ideal extraction. At level 1, class sizes are bounded by the number of patterns of
     weight ≤ 2 with a given syndrome.
   - The step to a tower needs the level-1 noise in a form the next level accepts. A coherent
     logical rotation per class is not stochastic, so this reintroduces the amplitude recursion
     of §11, unless the per-class logical channels are shown to be decohered by the next level's
     records (Beale et al.'s mechanism) with quantitative control. Not attempted.

**Assessment.**
- The global state-based argument works for the repetition code with ideal extraction, which is
  elementary and essentially known.
- A rigorous `θ²` threshold for any degenerate code, or at circuit level, would need control of
  coherent sign cancellations. That is open research and not a bounded task.
