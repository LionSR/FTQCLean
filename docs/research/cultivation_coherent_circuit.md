# The cultivation check at circuit level under memoryless coherent noise

Status: research note, written before formalization. It complements
`docs/research/cultivation_coherent.md` and `FTQCLean/FT/CultivationCoherent.lean`, which bound
the check stage with an abstract transversal check and a bath; neither is changed here.

* **(proved)** marks a Lean theorem of this library.
* **(argued)** marks a short paper argument given here.
* **(to check)** marks an open point.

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
* **(E3) The frame action of `M`.**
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
