# Exact leading coefficients in the truncated Lemma 15.7 (plan for the coherent Clifford tower)

Status: done in Lean — including steps 2–3 (overlapping malignant pairs and full Hilbert-space /
Hamiltonian wiring).
* `FTQCLean/FT/Tower/Coherent/ExactCoeff.lean` (the exact counts, the two-weight count
  `DagExRec.Wiring.exactSum_le`, Lemma 15.7 `norm_sum_superset_bad_le_exactRate`) and
  `FTQCLean/FT/Tower/Coherent/Clifford/Exact.lean` (`QCoh.exists_level_wrongProbQ_exact`, threshold
  `1 / cohX`, `cohX = 327645 · 2601/2500 · 101/100 ≈ 344291.8`, with `K = 51/50`; the old theorems
  with `1 / 10484640` are unchanged).
* `FTQCLean/FT/Tower/Coherent/Clifford/ExactStatDist.lean` & `FTQCLean/FT/Hamiltonian/Coherent/UnitaryExactThreshold.lean`:
  lifts full statistical-distance + polylogarithmic-overhead Theorem 15.5 for arbitrary
  random-outcome Clifford circuits to `1 / cohX > 1 / 344292` (`30.45×`) and — using unchanged
  `badX`'s refined pairs `B = 295425` (`cohRefined < 300000`, `34.95×` over `1 / 10484640`, within
  `1.55%` of Pauli-stochastic `1 / 295425`) — lifts random-outcome Clifford `statDist`, independent
  channel noise (`ChanNoise`), amplitude damping (`1,221×` in `γ`), bath-entangled feed-forward
  (`QEnt`, `QFF`), in-tower magic-state distillation (`QDistill`), and universal Clifford+`T` /
  finite-gate-set coherent quantum computation with polylogarithmic overhead
  (`QCohU.threshold_gateSet_polylog_encRaw_refined`) all to `1 / 300000`.
* `FTQCLean/FT/Tower/Coherent/DDAndAKPExact.lean`: wires `QCoh.Pruned` (`1 / 236200`) into Eulerian
  dynamical decoupling (`QCohDD.exists_level_wrongProbQ_dd_of_strength_pruned`, `S ≤ 1 / 688`,
  `6.65×` larger bare decoupling strength) and AKP long-range power-law noise
  (`QCohAKP.exists_level_wrongProbQ_akp_strength_pruned`, `> 1,970×` larger noise strength).
* `FTQCLean/FT/ExRec/MalignantPairsOverlapping.lean`: steps 2–3 — generalizes exact Möbius
  coefficients to arbitrary monotone local witness criteria (`DagExRec.Wiring.isLocallyBounded_badCrit_of_witness`)
  and overlapping multi-level AGP Lemma 10 (`AGPLemma10.isLocallyBounded_push_malSet`,
  `AGPLemma10.exists_level_norm_le_agp35235` reaching `> 1 / 38400 ≈ 2.604 × 10⁻⁵` for
  `A = 490, B = 35235`), plus exact-coefficient repetition-code bit towers (`< 1 / 521` for 3-bit,
  `≤ 1 / 350` for 7-bit).
* `FTQCLean/FT/Tower/Coherent/CSSSemantic.lean` & `FTQCLean/FT/Tower/Coherent/Clifford/Pruned.lean`:
  concrete malignant-pair coherent non-Markovian towers with arbitrary shared Hilbert-space baths
  — CSS semantic malignant pairs `B = 206985` up to `1 / 211600 ≈ 4.726 × 10⁻⁶`
  (`QCoh.SemMal.exists_level_wrongProbQ_sem`, `QCoh.SemMal.exists_level_polylog_sem`, `1.627×`
  over `cohX`, `49.5×` over `1 / 10484640`) and Clifford pruned malignant pairs `B = 231681` up to
  `1 / 236200 ≈ 4.234 × 10⁻⁶` (`QCoh.Pruned.exists_level_wrongProbQ_pruned`,
  `QCoh.Pruned.exists_level_polylog_statDist_det_pruned`, `1.458×` over `cohX`, `44.4×` over
  `1 / 10484640`).
* `FTQCLean/FT/Generic/CoherentNoise/SharpRate.lean`, `FTQCLean/FT/NearestNeighbor/Line/LineAmplitudeExact.lean`,
  `FTQCLean/FT/NearestNeighbor/Line/ExactThreshold.lean`, `FTQCLean/FT/NearestNeighbor/TwoLines/HamiltonianExact.lean`,
  `FTQCLean/FT/Tower/Coherent/ExactFrag.lean`, and `FTQCLean/FT/NearestNeighbor/SafeSwap/ExactThreshold.lean`: full
  Hilbert-space and continuous-time Hamiltonian `Kit` wiring (`> 1 / 515685` for Steane, `> 29.2×`
  above Gottesman eq. (15.66)), `250,000×` sharper 1D `[[25, 1, 5]]` line amplitude (`2.5 × 10⁻⁵⁵`)
  and `6.25 × 10¹⁰×` sharper eq. (15.31) diamond-norm (`1.5625 × 10⁻¹¹⁰`) thresholds end-to-end
  across CSS/random-outcome, universal, raw-magic-state (explicit `K = 64002`), and in-line-distilled
  Clifford+`T` words (`BS5Fac.threshold_word_coherent_exact`, `threshold_word_diamond_exact`,
  `threshold_word_statDist_exact`, removing all `∃ K`, `∃ q₀ > 0`, `∃ ε₁ > 0`), `> 252×` sharper
  routed 2D/two-line Hamiltonian threshold (`HilbertMB.SteaneKit.threshold_hamiltonian_layout_exact`),
  and `> 125×` sharper universal Clifford+`T` safe-SWAP CP & Hamiltonian thresholds on two lines and
  the 2D square grid (`HilbertMB.MemTower.FProg.threshold_hamiltonian_layers_safeSwap_exact`).
* `FTQCLean/FT/Hamiltonian/MagicTower/ExactRates.lean` & `FTQCLean/FT/Hamiltonian/Coherent/InjectExactThreshold.lean`:
  scheduled Clifford Hamiltonian tower (`QHam.cohWExact < 10¹²`, `139.6×` sharper than `QHam.cohW`,
  pure + mixed bath, `QHam.exists_uniformTowerReduction_mixed_refined`,
  `exists_level_statDist_clifford_of_isFaultFamily_refined`), scheduled universal injected-magic-state
  tower at explicit closed-form `QHam.qUnivExact > 1 / (8 · 10¹²)` (`> 7.78 × 10¹²×` above
  `1 / (6720 a b)`, `2,235×` even above `1 / (2 · 16 · rateA)`, eliminating both the `16×`
  concatenation factor and `MalBound`'s spurious `6720 b` factor,
  `QHam.exists_uniformTowerReduction_univ_ham_mixed_exact`,
  `exists_level_statDist_gateSet_of_isFFFaultFamily_exact`), and explicit closed-form universal
  thresholds with `quadBound K 29/37` overhead removing `∃ qT > 0` / `∃ pT > 0` across all four
  injected-magic-state suites: independent coherent / over-rotation (`QCohU.*_exact`), late magic
  states (`LateMagic.*_exact`), adversarial local stochastic CP operations
  (`QHam.pCPExact > 1 / (64 · 10²⁴)`, `pCPPrepExact > 1 / (128 · 10²⁴)`,
  `QHam.threshold_gateSet_cpNoisyPrep_exact`), and slow measurements along arbitrary parallel
  schedules (`SlowMeas.slow_gateSet_threshold_cp_exact`, `slow_word_threshold_unoise_exact`).

## Where the constant `32 C(A, 2)` comes from

`CoherentTower.norm_sum_superset_bad_le_truncRate` (`FT/Tower/Coherent/Truncated.lean`) bounds
`‖∑_{T ⊆ bad Φ} W_Φ‖` by the cost `∑_Υ |a_Υ| q^|Υ|` of the Möbius representation of
`G = [T ⊆ bad]`, then:

1. `|a_Υ| ≤ 2^|Υ|` (`AmplitudeRep.hasRep_of_pivot`): every fault is weighted `x = 2 q`;
2. the explored fault sets are counted by `DagExRec.Wiring.explSum_le` with a factor `K` per fault
   of a root's truncated exRec (a fault on an active output link creates a new root, of weight at
   most `K` whenever `(1 + K x)^A ≤ K`), and `K = 2` is chosen;
3. so `P = C(A, t + 1) (K x)^{t+1} (1 + K x)^A = C(A, 2) (4 q)^2 (1 + 4 q)^A ≤ 32 C(A, 2) q²` for
   `t = 1`, and `p_th = 1/(32 C(810, 2)) = 1/10484640`.

## The exact coefficient

`a_Υ = ∑_{Ξ ⊆ Υ} ± G(Ξ)`, so `|a_Υ| ≤ #{Ξ ⊆ Υ : G(Ξ) ≠ 0}`. If all of `T` is bad for `Ξ`, every
truncated exRec `trR T j`, `j ∈ T`, contains at least `t + 1` faults of `Ξ`
(`card_inter_trR_of_subset_bad`), and these exRecs are pairwise disjoint (`disjoint_trR`). Hence

`|a_Υ| ≤ ∏_{j ∈ T} μ(Υ ∩ trR T j) · 2^{|Υ \ ⋃_{j ∈ T} trR T j|}`,  `μ(Z) = #{Z' ⊆ Z : |Z'| ≥ t + 1}`,

`μ` depending only on `|Z|`: `μ_r = 2^r − ∑_{i ≤ t} C(r, i)`; for `t = 1`, `μ_2 = 1`, `μ_3 = 4`.
For a set with exactly `t + 1` faults in each exRec of `T` and none elsewhere, `|a_Υ| ≤ 1`.

## The two-weight count

Weights: a fault in the truncated exRec of a root of `T` weighs `q` (with the multiplicity `μ`),
every other fault `x = 2 q`. For roots `R`, let

`ω_R(Y) = ∏_{j ∈ R ∩ T} μ(Y ∩ trR T j) q^{|Y ∩ trR T j|} · x^{|Y \ ⋃_{j ∈ R ∩ T} trR T j|}`.

**Statement.** With `K ≥ 1`, `(1 + K x)^A ≤ K`, every untruncated exRec of at most `A` locations:

`∑_{Y ∈ explFam t T R} ω_R(Y) ≤ K^{|R \ T|} P'^{|R ∩ T|}`,  `P' = ∑_{r ≥ t + 1} C(A, r) μ_r (K q)^r`.

**Induction step** (as in `explSum_le_step`, root `v` of least rank, `Y₁ = Y ∩ trR T v`,
`Y₂ = Y \ trR T v`, new roots `R' = R \ {v} ∪ outAct T v Y₁`):

* `v ∈ T`: `ω_R(Y) = μ(Y₁) q^{|Y₁|} ω_{R'}(Y₂)`, since the truncated exRecs of `T` are pairwise
  disjoint. The induction gives `ω_{R'}`-sum `≤ K^{|R' \ T|} P'^{|R' ∩ T|}` with at most `|Y₁|`
  new roots outside `T`, so the `v` factor is `∑_{|Y₁| ≥ t+1} μ(Y₁) (K q)^{|Y₁|} ≤ P'`.
* `v ∉ T`: `Y₁` meets no `trR T j` with `j ∈ R ∩ T`. For `j` later than `v`, the link from `v`
  into `j` is cut from `trR T v` (truncation at links entering `T`). An exRec of `T` earlier than
  `v` has already been processed, and its faults have been removed from `Y₂`. So
  `ω_R(Y) = x^{|Y₁|} ω_{R'}(Y₂)`, and the `v` factor is `∑ (K x)^{|Y₁|} = (1 + K x)^{|trR|} ≤ K`.

**The caveat on active links.** A pair of `v ∈ T` with a fault on an active output link does pay
`K` per such fault (the new root's weight), but `K` need only satisfy `(1 + 2 K q)^A ≤ K`; the
library's `K = 2` is a convenience. At the new threshold the least such `K` is `1.005`.

## Numbers (`t = 1`, `A = 810`)

Level map `L(q) = P'(q)` with the least admissible `K`; threshold `sup {q : L(q) < q}`:

* `q_th = 3.01 · 10⁻⁶` (`K = 1.005`), against `1/10484640 = 9.54 · 10⁻⁸`: **gain ×31.6**;
* at threshold the pair term `C(A, 2) K² q²` is `99.7 %` of `L(q)`;
* no malignant-pair certificate is used (`B ≤ C(810, 2)`); a certificate would multiply by about
  `C(810, 2)/B` more (`1.58` if `B` matched the CSS count `206985`, unknown for `STower`).

## For the Lean step

* `hasRep_subset_bad` with cost `explSum2`† (the `ω`-weighted sum) instead of `explSum (2 q)`:
  replace `|a_Υ| ≤ 2^|Υ|` by the product bound above (a counting lemma on subsets meeting the
  disjoint `trR T j` in `≥ t + 1` points).
* `explSum2_le`† by the same strong induction as `explSum_le`, with the two cases above.
* `truncRate2 A t q = P'` with `K` a parameter, `L(q) ≤ c q²` below a threshold with explicit `c`,
  then a new tower theorem in `FT/Tower/Coherent/Clifford/Tower.lean` next to the old `p_th = 1/10484640` one.

## Comparison with the printed constants

The threshold for `t = 1` and `A = 810` can be written as `1/q_th = C(810, 2) · c`, where
`C(810, 2) = 327645` and `c` is a constant factor.

* **This file (proved):** `c = (51/50)² · 101/100 = 1.0508`, so `1/q_th = cohX = 344290.7`.
* **Gottesman, Theorem 15.5 and Lemma 15.7:** the level map is `C(A, t + 1) (2 e p) ^ (t + 1)`,
  as recorded in `FT/Tower/Coherent/Truncated.lean`. That gives `c = (2e)² = 29.56` and
  `1/q_th = 9.68 · 10⁶`.
  * I found no numerical threshold for a specific code in the parts of the book the library
    cites.
* **Aliferis–Gottesman–Preskill, quant-ph/0504218, Theorem 6 (local non-Markovian noise):** the
  threshold is `η₀⁻¹ = e · #(pairs of locations in a 1-exRec)`, so `c = e = 2.72`.
  * Their Lemma 10, eq. (79), refines `e` to any `C ≥ e^{(A-3)η}`. Near threshold that `C` is
    `1 + O(Aη)`, so the factor is about `1`, the same as ours up to the truncation factor
    `K² = 1.04`.
  * AGP compute no number for local noise (§11.5: "we have not performed this calculation").
  * I have not checked their overlapping-exRec argument against the badness erratum recorded in
    `FTQCLean.FT.Tower.Coherent`.

So the constant here beats the forms printed in Theorem 15.5 and AGP's Theorem 6. It does not
beat AGP's refined Lemma 10; it is as good, up to `K²`. What is new is a proved number, for
truncated multi-block exRecs and an arbitrary bath. Steps 2–3 (overlapping malignant pairs,
concrete CSS `206985` and Clifford `231681` coherent towers, and full Hilbert-space/Hamiltonian
wiring) are now completed in the companion modules listed at the top. I did not check
Terhal–Burkard quant-ph/0402104.
