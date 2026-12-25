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
- Setup: data qubits `d₁ d₂` and a fresh record cell `r` that receives `Z₁Z₂` through two CNOTs.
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

`QCoh` (`FT/Tower/CoherentClifford.lean`) keeps every outcome in its own register cell (`ℓ²` of the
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
