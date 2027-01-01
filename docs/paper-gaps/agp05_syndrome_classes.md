# Aliferis–Gottesman–Preskill, arXiv:quant-ph/0504218, §11.6: syndrome classes and eq. (80)

The Lean proof is `FTQCLean/FT/Tower/AGP/SyndromeClasses.lean`. The longer analysis, with what a
global argument would need, is in `docs/research/limits/agp_syndrome_classes.md`.

## The statement

§11 treats local non-Markovian noise of strength `η`. For every set `I_r` of `r` locations, the sum
`E(I_r)` of the fault paths with faults at all of `I_r` has norm at most `η^r` (eq. (59)). The
threshold recursion (Lemmas 8–9, eqs. (68)–(72)) bounds the bad part of a 1-exRec **as an
operator** and gives `η₀⁻¹ = e · C(A, 2)`. With malignant pairs (Lemma 10) the level map is
`B η² + (C + 1) C(A, 3) η³`.

§11.6 proposes an improvement, quoted as printed:
- "for two different bad fault paths of a 1-exRec to interfere, they must have identical error
  syndromes";
- divide the bad paths into `N` classes "unable to interfere with one another", each "a sum of no
  more than `M` terms, each with norm no larger than `e η²`";
- then
  ```
  ‖B^(1)‖² ≤ N (M e η²)²                                                    (80)
  η₀⁻¹ = e M √N                                                             (81)
  ```
- "Deriving nontrivial bounds on M and N, which we have not attempted, might lead to a
  substantial improvement in the accuracy threshold for local noise."

## The gap: eq. (80) fails as an operator bound

`B^(1)` must be bounded for every input of the exRec. The recursion feeds it the output of the
previous exRec, an arbitrary state of computer and bath. A syndrome record is `σ_in ⊕ s(F)`:
- `σ_in` is the syndrome of the input's error;
- `s(F)` is the syndrome of the fault's Pauli content.

On an input that is a superposition of syndromes, two fault paths with `s(F) ≠ s(F')` write the
same record on different branches and interfere.

**Counterexample** (Lean: `AGP80.eq80_operator_form_fails`).
- Setup: data `d₁ d₂` and a fresh record cell `r`; the syndrome `Z₁ Z₂` is extracted by
  `CNOT(d₁ → r) CNOT(d₂ → r)`.
- Fault paths:
  - `Y₀ = η · ext ∘ X₁X₂`, class `0`;
  - `Y₁ = η · ext ∘ X₂`, class `1`.
- Both have norm `η`, but `‖Y₀ + Y₁‖ = ‖Y₀‖ + ‖Y₁‖ = 2η`. So `‖Y₀ + Y₁‖² ≤ ‖Y₀‖² + ‖Y₁‖²`, eq. (80)
  with `N = 2` and `M = 1`, is false for every `η > 0`.
- The witness input is `|++⟩|0⟩`. Both faults act on it as the identity.

**In general.** With `Y = Σ_c R_{s_c} A_c`, where `R_s` shifts the record by `s`, Cauchy–Schwarz
over the input's syndrome components gives only `‖Y‖ ≤ √N (Σ_c ‖A_c‖²)^{1/2}`. That is
`N M e η²`, the triangle bound, and the example attains it.

**What holds** (Lean: `AGP80.inner_Y_eq_zero_of_definite`, `AGP80.norm_add_sq_of_definite`). On
inputs of **definite syndrome** with a fresh record cell, the classes write different records,
their outputs are orthogonal, and the norms add in quadrature. So eq. (80) is right for such
inputs, for instance for an exRec whose input lies in the code space. It is not right as the
operator bound the recursion uses.

## Two further points

1. **Classes are defined by Pauli content, not by locations.** A coherent fault is an arbitrary
   operator on its support and the bath, so its record is not a function of where it happens.
   Classes exist after the Pauli expansion `E(I) = Σ_P P ⊗ E_P`, with `‖E_P‖ ≤ ‖E(I)‖`. A pair of
   two-qubit locations contributes up to `16² = 256` terms, so `M` counts Pauli pairs.
2. **The syndrome-invisible class makes `M ≥ M₀`.** Some malignant Pauli pairs change no record of
   the exRec (`s = 0`):
   - data errors created after the last extraction that could see them (data-side faults of the
     last CNOTs of an extraction in the trailing EC, and storage after it);
   - pairs with cancelling syndromes.

   They all lie in one class, so `M ≥ M₀`, their number, and (81) gives at best `η₀⁻¹ ≥ e M₀`.
   The end of the interpolation that §11.6 describes, "`N = A`, `M = 1`", cannot be reached inside
   one exRec. Those errors are recorded only by the next exRec.

## A form that can be proved

**Hypothesis.** The leading EC of the exRec is ideal on the path: no fault in it. An ideal leading
EC records the input syndrome on orthogonal branches and returns each branch to the code space.
So, for the fault paths with no fault in a leading EC:
- classes defined by the records of the gadget and the trailing ECs are orthogonal for every
  input;
- eq. (80) holds for them.

The paths with a fault in a leading EC are summed by the triangle inequality. This gives
```
‖B^(1)‖ ≤ e η² (B_lead + (Σ_c M_c²)^{1/2}),
```
where:
- `B_lead` is the number of malignant Pauli pairs with at least one fault in a leading EC;
- `M_c` is the number of the remaining malignant Pauli pairs whose gadget and trailing-EC records
  are shifted by `c`.

The term `(C + 1) C(A, 3) η³` of Lemma 10 is unchanged. This form is not formalized.

**Size of the gain.** `B_lead` is a constant fraction of all malignant pairs, and the
syndrome-invisible class contributes `M₀`. So the gain over Lemma 10 is a constant factor, and the
threshold stays quadratic in the stochastic one ("in effect the square", §11.6). A threshold linear
in the stochastic one would need an argument over global records, not the exRec-by-exRec operator
recursion.
