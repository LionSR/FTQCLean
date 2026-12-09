/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverheadMemoryStages
import FTQCLean.Stabilizer.SmallSetFlipHGPDual

/-!
# Handing the residual of one memory stage to the next

Gottesman's constant-overhead scheme keeps the waiting logical qubits in memory for many time
steps; each step runs rounds of syndrome extraction and decoding on the residual left by the
previous step, so the input of a stage is not error-free but carries the residual of the last
one (Gottesman, `arXiv:1310.2984v3`, Main Theorem 1 (line 150), condition (iv): the residual
error after error correction is again local stochastic, and Section 7, the composition of the
gadgets). For quantum expander codes the decoder is small-set-flip, which is single-shot
(Fawzi–Grospellier–Leverrier, `arXiv:1808.03821`, §4, Theorem 2 and its iteration in the proof
of Theorem 1, §5).

`SmallSetFlip.residual_rounds_isLocalStochastic` starts from the zero residual. This file proves
the same statement for an initial residual that is, up to stabilizers, supported in a random set
with a local stochastic law of the residual rate `2 ^ V s` (link 4 of the chain in
`docs/coverage/constant_overhead.md`), and composes it over `N` stages with one union bound and
no exactness hypothesis between the stages.

## Main definitions

* `SmallSetFlip.IsSupportedMod`: a vector is equivalent modulo `S` to one supported in a set.
* `SmallSetFlip.prevNbhdFrom`, `SmallSetFlip.stageResidual`, `SmallSetFlip.stageRegion`: the
  region left by the rounds of one stage started from a given region, and the residual and region
  after `k` stages.
* `CircuitMemory.IsSSFSector`: the hypotheses of the small-set-flip analysis for one sector
  (one check matrix, its flips, its stabilizers and its adjacency graph).

## Main statements

* `FTQC.MultiRound.residual_add`, `SmallSetFlip.stageResidual_eq_residual`: `N` stages of `T`
  rounds are `N T` rounds of one recursion.
* `SmallSetFlip.residual_rounds_from`: one stage started from a residual supported (up to `S`)
  in a random region of rate `2 ^ V s` fails with probability at most the probability that the
  initial residual is not so supported plus `T` times the Peierls bound; the region it leaves has
  rate `2 ^ V s` again.
* `SmallSetFlip.residual_stages_isLocalStochastic`: `N` stages, failure at most the initial
  failure plus `N T` times the Peierls bound.
* `CircuitMemory.IsSSFSector.memory_stages`: the same for the spacetime bits of `N` stages of
  extraction with a local stochastic law, at the explicit rates `memBitRate`, `memResRate`.
* `SmallSetFlip.readout_from`, `CircuitMemory.IsSSFSector.memory_stages_readout`: a transversal
  readout of the block, decoded by small-set-flip on its classically computed (noiseless)
  syndrome, is a stabilizer except with the failure probability of the memory plus one more
  Peierls bound (the classical decoding step of a teleported gate and of the final logical
  measurement, Gottesman Section 6).
* `CSSCode.isSSFSector_hgpZ`, `CSSCode.isSSFSector_hgpX`: the `Z`-error (bit-flip) and `X`-error
  (phase-flip) sectors of a quantum expander code `hgp H₁ H₂`; the `X` sector under the
  expansion hypotheses for the exchanged factors.
* `CSSCode.hgp_memory_stages_both`: both sectors, combined by `SmallSetFlip.sum_filter_or_le`.
* `CSSCode.hgp_memory_stages_circuit`: the `Z` sector of `N` stages of the bit-flip extraction
  circuit under local stochastic circuit noise below `hgpMemoryThreshold`, from a fresh block:
  failure at most `N T n / (e D) · (1/2)^d / (1 - 1/2)` and a final region of rate
  `memResRate D k`.

**Scope restriction (FGL single-shot, constants and radius; one sector per circuit):** the rates
are those of `SmallSetFlip.residual_rounds_isLocalStochastic` (BE-17 in
`docs/paper-gaps/breuckmann_eberhardt_errata.tex`): the threshold depends on the cluster radius
`d`, and the failure bound `N T n / (e D) · 2^{-d}` does not decay with the block length, while
FGL's Theorem 2 has a block-independent threshold and failure `e^{-Ω(√n)}`. The two sectors are
combined at the level of their spacetime bit laws (each local stochastic, no independence
assumed); the bit laws of both sectors are not derived from one interleaved extraction circuit
(the circuit model of `ConstantOverheadCircuit` has one sector).
-/

open Finset Matrix

namespace FTQC.MultiRound

variable {G R : Type*} [AddCommGroup G] [AddCommGroup R]

/-- **Rounds compose**: `a + b` rounds are `b` rounds started from the residual of the first `a`,
with the errors of the later rounds shifted by `a`. -/
theorem residual_add (σ : G →+ R) (dec : R → G) (E : ℕ → G) (u : ℕ → R) (R₀ : G) (a b : ℕ) :
    residual σ dec E u R₀ (a + b) =
      residual σ dec (fun r => E (a + r)) (fun r => u (a + r)) (residual σ dec E u R₀ a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [← Nat.add_assoc]
    simp only [residual, ih]

end FTQC.MultiRound

namespace SmallSetFlip

section Handoff

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ι]

/-- `X` is **equivalent modulo `S` to a vector supported in `P`**. -/
def IsSupportedMod (S : Submodule F2 (ι → F2)) (X : ι → F2) (P : Finset ι) : Prop :=
  ∃ x ∈ S, ∀ q, (X + x) q ≠ 0 → q ∈ P

omit [Fintype ι] [DecidableEq ι] in
theorem isSupportedMod_zero_empty (S : Submodule F2 (ι → F2)) :
    IsSupportedMod S 0 (∅ : Finset ι) :=
  ⟨0, S.zero_mem, fun q hq => absurd (by simp) hq⟩

/-- The region left by the previous round of a stage started from the region `P₀`: `P₀` before
the first round, and after round `r` the neighbourhood of the qubits of the checks with a
syndrome error in round `r` (`SmallSetFlip.prevNbhd` is the case `P₀ = ∅`). -/
noncomputable def prevNbhdFrom (P₀ : Finset ι) (H : Matrix ρ ι F2) (G : SimpleGraph ι) (d : ℕ)
    (u : ℕ → ρ → F2) : ℕ → Finset ι
  | 0 => P₀
  | r + 1 => syndNbhd H G d (u r)

/-- The faults that round `r` of a stage started from `P₀` must handle. -/
noncomputable def roundFaultsFrom (P₀ : Finset ι) (H : Matrix ρ ι F2) (G : SimpleGraph ι)
    (d : ℕ) (F : ℕ → Finset ι) (u : ℕ → ρ → F2) (r : ℕ) : Finset ι :=
  prevNbhdFrom P₀ H G d u r ∪ F r ∪ syndQubits H (u r)

/-- **Many rounds from a supported initial residual, deterministically** (FGL,
arXiv:1808.03821, §4, the iteration of Theorem 2). If the initial residual `R₀` is equivalent
modulo `S` to a vector supported in `P₀` and the fault set of every round before `T` is sparse,
then the residual after `T` rounds is equivalent modulo `S` to a vector supported in the region
left by round `T - 1` (in `P₀` when `T = 0`). -/
theorem isSupportedMod_residual_of_sparse (H : Matrix ρ ι F2)
    (𝓕 : Finset (ι → F2)) (S : Submodule F2 (ι → F2)) (G : SimpleGraph ι) {c W M Δ d : ℕ}
    (hcheck : ∀ i q q', q ≠ q' → H i q ≠ 0 → H i q' ≠ 0 → G.Adj q q')
    (hflip : ∀ F ∈ 𝓕, ∀ q q', q ≠ q' → F q ≠ 0 → F q' ≠ 0 → G.Adj q q')
    (hM : ∀ F ∈ 𝓕, hammingNorm F ≤ M)
    (hcol : ∀ q, hammingNorm (fun i ↦ H i q) ≤ Δ)
    (hrob : ∀ ε : ι → F2, hammingNorm ε ≤ W → H *ᵥ ε ≠ 0 →
      ∃ F ∈ 𝓕, F ≠ 0 ∧ hammingNorm F + c * hammingNorm (H *ᵥ (ε + F)) ≤
        c * hammingNorm (H *ᵥ ε))
    (hdist : ∀ ε : ι → F2, hammingNorm ε ≤ W → H *ᵥ ε = 0 → ε ∈ S)
    (hS : ∀ x ∈ S, H *ᵥ x = 0) (hdW : d ≤ W + 1)
    (E : ℕ → ι → F2) (u : ℕ → ρ → F2) (F : ℕ → Finset ι) (hE : ∀ r q, E r q ≠ 0 → q ∈ F r)
    (R₀ : ι → F2) (P₀ : Finset ι) (h₀ : IsSupportedMod S R₀ P₀)
    (T : ℕ) (hsp : ∀ r < T, ¬ ∃ C : Finset ι, d ≤ C.card ∧ G.IsConnectedFinset C ∧
      C.card ≤ (1 + M * Δ) * (C ∩ roundFaultsFrom P₀ H G d F u r).card) :
    IsSupportedMod S (FTQC.MultiRound.residual (syndMap H) (decoder H 𝓕) E u R₀ T)
      (prevNbhdFrom P₀ H G d u T) := by
  induction T with
  | zero => exact h₀
  | succ T ih =>
    exact exists_round_step H 𝓕 S G hcheck hflip hM hcol hrob hdist hS hdW
      (roundFaultsFrom P₀ H G d F u T) (hsp T (by omega))
      (P := prevNbhdFrom P₀ H G d u T) (fun q hq ↦ mem_union_left _ (mem_union_left _ hq))
      _ (E T) (u T) (ih fun r hr ↦ hsp r (by omega))
      (fun q hq ↦ mem_union_left _ (mem_union_right _ (hE T q hq)))
      (fun q hq ↦ mem_union_right _ hq)

/-- The probability of `A ∪ B` is at most the sum of the probabilities. -/
theorem sum_union_le_of_nonneg {Ω : Type*} [DecidableEq Ω] {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω)
    (A B : Finset Ω) : ∑ ω ∈ A ∪ B, w ω ≤ ∑ ω ∈ A, w ω + ∑ ω ∈ B, w ω := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun ω _ ↦ hw0 ω)

/-- **Union bound for two events**, the form in which two sector statements combine. -/
theorem sum_filter_or_le {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω)
    {A B : Ω → Prop} [DecidablePred A] [DecidablePred B] {a b : ℝ}
    (hA : ∑ ω with A ω, w ω ≤ a) (hB : ∑ ω with B ω, w ω ≤ b) :
    ∑ ω with A ω ∨ B ω, w ω ≤ a + b := by
  classical
  rw [filter_or]
  exact (sum_union_le_of_nonneg hw0 _ _).trans (add_le_add hA hB)

open Classical in
/-- **Single-shot small-set-flip from a local stochastic initial residual** (FGL,
arXiv:1808.03821, §4, Theorem 2 and its iteration; Gottesman `1310.2984v3`, Main Theorem 1,
condition (iv)). Under the hypotheses of `residual_rounds_isLocalStochastic`, let the initial
residual `R₀` be (except on the event bounded on the right) equivalent modulo `S` to a vector
supported in a random region `P₀` with a local stochastic law of the residual rate `2 ^ V s`,
`V = ⌈d² (e D)^d⌉`, with no independence from the later faults assumed. Then after `T` rounds,

* the residual fails to be equivalent modulo `S` to a vector supported in the region left by the
  last round with probability at most the probability that `R₀` is not supported in `P₀`, plus
  `T` times the Peierls bound; and
* that region has a local stochastic law with rate `2 ^ V s`.

**Scope restriction (FGL single-shot, constants):** see the module docstring. -/
theorem residual_rounds_from (H : Matrix ρ ι F2)
    (𝓕 : Finset (ι → F2)) (S : Submodule F2 (ι → F2)) (G : SimpleGraph ι) [DecidableRel G.Adj]
    {c W M Δ D d : ℕ}
    (hcheck : ∀ i q q', q ≠ q' → H i q ≠ 0 → H i q' ≠ 0 → G.Adj q q')
    (hflip : ∀ F ∈ 𝓕, ∀ q q', q ≠ q' → F q ≠ 0 → F q' ≠ 0 → G.Adj q q')
    (hM : ∀ F ∈ 𝓕, hammingNorm F ≤ M)
    (hcol : ∀ q, hammingNorm (fun i ↦ H i q) ≤ Δ)
    (hrob : ∀ ε : ι → F2, hammingNorm ε ≤ W → H *ᵥ ε ≠ 0 →
      ∃ F ∈ 𝓕, F ≠ 0 ∧ hammingNorm F + c * hammingNorm (H *ᵥ (ε + F)) ≤
        c * hammingNorm (H *ᵥ ε))
    (hdist : ∀ ε : ι → F2, hammingNorm ε ≤ W → H *ᵥ ε = 0 → ε ∈ S)
    (hS : ∀ x ∈ S, H *ᵥ x = 0) (hdW : d ≤ W + 1) (hd1 : 1 ≤ d)
    (hD : ∀ v, (G.neighborFinset v).card ≤ D) (hD1 : 1 ≤ D)
    {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (E : Ω → ℕ → ι → F2) (u : Ω → ℕ → ρ → F2) (F : Ω → ℕ → Finset ι)
    (hE : ∀ ω r q, E ω r q ≠ 0 → q ∈ F ω r) (R₀ : Ω → ι → F2) (P₀ : Ω → Finset ι)
    {pd ps s q : ℝ} (hpd : 0 ≤ pd) (hps0 : 0 ≤ ps)
    (hF : ∀ r, IsLocalStochasticSet w (fun ω ↦ F ω r) pd)
    (hQ : ∀ r, IsLocalStochasticSet w (fun ω ↦ syndQubits H (u ω r)) ps)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hps : ps ≤ s ^ ⌈(d : ℝ) * d * (Real.exp 1 * D) ^ d⌉₊)
    (hq0 : 0 ≤ q)
    (hpq : Real.sqrt (Real.sqrt (2 ^ ⌈(d : ℝ) * d * (Real.exp 1 * D) ^ d⌉₊ * s) +
      Real.sqrt pd) + Real.sqrt ps ≤ q ^ (1 + M * Δ))
    (hr : 2 * Real.exp 1 * (D : ℝ) * q < 1)
    (hP₀ : IsLocalStochasticSet w P₀ (2 ^ ⌈(d : ℝ) * d * (Real.exp 1 * D) ^ d⌉₊ * s))
    (T : ℕ) :
    ∑ ω with ¬ IsSupportedMod S
        (FTQC.MultiRound.residual (syndMap H) (decoder H 𝓕) (E ω) (u ω) (R₀ ω) T)
        (prevNbhdFrom (P₀ ω) H G d (u ω) T), w ω ≤
      ∑ ω with ¬ IsSupportedMod S (R₀ ω) (P₀ ω), w ω +
        T * ((Fintype.card ι : ℝ) / (Real.exp 1 * (D : ℝ)) *
          (2 * Real.exp 1 * (D : ℝ) * q) ^ d / (1 - 2 * Real.exp 1 * (D : ℝ) * q)) ∧
    IsLocalStochasticSet w (fun ω ↦ prevNbhdFrom (P₀ ω) H G d (u ω) T)
      (2 ^ ⌈(d : ℝ) * d * (Real.exp 1 * D) ^ d⌉₊ * s) := by
  set V := ⌈(d : ℝ) * d * (Real.exp 1 * D) ^ d⌉₊ with hV
  have ha0 : 0 ≤ (2 : ℝ) ^ V * s := by positivity
  have hN : ∀ r, IsLocalStochasticSet w (fun ω ↦ prevNbhdFrom (P₀ ω) H G d (u ω) r)
      (2 ^ V * s) := by
    intro r
    cases r with
    | zero => exact hP₀
    | succ r =>
      have hfun : (fun ω ↦ prevNbhdFrom (P₀ ω) H G d (u ω) (r + 1)) =
          fun ω ↦ univ.filter fun q ↦ ∃ q' ∈ syndQubits H (u ω r), q' ∈ clusterNbhd G d q :=
        funext fun ω ↦ Finset.ext fun q ↦ by
          simp only [prevNbhdFrom, mem_syndNbhd, mem_filter, mem_univ, true_and]
      rw [hfun]
      exact (hQ r).nbhd hw0 hw1 (clusterNbhd G d) (one_le_clusterBound hD1 hd1)
        (card_clusterNbhd_le_ceil G hD hD1) (card_filter_mem_clusterNbhd_le G hD hD1) hs0 hs1 hps
  refine ⟨?_, hN T⟩
  set ε := (Fintype.card ι : ℝ) / (Real.exp 1 * (D : ℝ)) * (2 * Real.exp 1 * (D : ℝ) * q) ^ d /
    (1 - 2 * Real.exp 1 * (D : ℝ) * q) with hε
  set bad : ℕ → Finset Ω := fun r ↦ univ.filter fun ω ↦ ∃ C : Finset ι, d ≤ C.card ∧
    G.IsConnectedFinset C ∧
      C.card ≤ (1 + M * Δ) * (C ∩ roundFaultsFrom (P₀ ω) H G d (F ω) (u ω) r).card
  have hbad : ∀ r, ∑ ω ∈ bad r, w ω ≤ ε := by
    intro r
    have hΦ : IsLocalStochasticSet w (fun ω ↦ roundFaultsFrom (P₀ ω) H G d (F ω) (u ω) r)
        (Real.sqrt (Real.sqrt (2 ^ V * s) + Real.sqrt pd) + Real.sqrt ps) :=
      ((hN r).union hw0 ha0 hpd (hF r)).union hw0 (by positivity) hps0 (hQ r)
    exact hΦ.sum_not_sparse_le hw0 hw1 G (by omega) hD hD1 hd1 hq0 hpq hr
  set init : Finset Ω := univ.filter fun ω ↦ ¬ IsSupportedMod S (R₀ ω) (P₀ ω) with hinit
  have hsub : (univ.filter fun ω ↦ ¬ IsSupportedMod S
      (FTQC.MultiRound.residual (syndMap H) (decoder H 𝓕) (E ω) (u ω) (R₀ ω) T)
      (prevNbhdFrom (P₀ ω) H G d (u ω) T)) ⊆ init ∪ (range T).biUnion bad := by
    intro ω hω
    by_contra hn
    rw [mem_union, not_or] at hn
    have h₀ : IsSupportedMod S (R₀ ω) (P₀ ω) := by
      by_contra h
      exact hn.1 (mem_filter.2 ⟨mem_univ _, h⟩)
    refine (mem_filter.1 hω).2 (isSupportedMod_residual_of_sparse H 𝓕 S G hcheck hflip hM hcol
      hrob hdist hS hdW (E ω) (u ω) (F ω) (hE ω) (R₀ ω) (P₀ ω) h₀ T fun r hr hC ↦ hn.2 ?_)
    exact mem_biUnion.2 ⟨r, mem_range.2 hr, mem_filter.2 ⟨mem_univ _, hC⟩⟩
  calc _ ≤ ∑ ω ∈ init ∪ (range T).biUnion bad, w ω :=
        sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ ↦ hw0 ω
    _ ≤ ∑ ω ∈ init, w ω + ∑ ω ∈ (range T).biUnion bad, w ω := sum_union_le_of_nonneg hw0 _ _
    _ ≤ ∑ ω ∈ init, w ω + ∑ r ∈ range T, ∑ ω ∈ bad r, w ω :=
        add_le_add le_rfl (sum_biUnion_le_sum_of_nonneg _ _ _ hw0)
    _ ≤ ∑ ω ∈ init, w ω + ∑ _r ∈ range T, ε := add_le_add le_rfl (sum_le_sum fun r _ ↦ hbad r)
    _ = ∑ ω ∈ init, w ω + T * ε := by rw [sum_const, card_range, nsmul_eq_mul]

/-- The residual after `k` stages of `T` rounds each, stage `j` reading the data errors `E j`
and the syndrome errors `u j` and starting from the residual of stage `j - 1`. -/
noncomputable def stageResidual (H : Matrix ρ ι F2) (𝓕 : Finset (ι → F2))
    (E : ℕ → ℕ → ι → F2) (u : ℕ → ℕ → ρ → F2) (R₀ : ι → F2) (T : ℕ) : ℕ → ι → F2
  | 0 => R₀
  | k + 1 =>
    FTQC.MultiRound.residual (syndMap H) (decoder H 𝓕) (E k) (u k)
      (stageResidual H 𝓕 E u R₀ T k) T

/-- The region left by `k` stages of `T` rounds each, started from the region `P₀`. -/
noncomputable def stageRegion (P₀ : Finset ι) (H : Matrix ρ ι F2) (G : SimpleGraph ι) (d : ℕ)
    (u : ℕ → ℕ → ρ → F2) (T : ℕ) : ℕ → Finset ι
  | 0 => P₀
  | k + 1 => prevNbhdFrom (stageRegion P₀ H G d u T k) H G d (u k) T

omit [DecidableEq ι] in
/-- **`k` stages of `T` rounds are `k T` rounds** of one recursion, when stage `j` reads the
errors of the rounds `j T, …, j T + T - 1`. -/
theorem stageResidual_eq_residual (H : Matrix ρ ι F2) (𝓕 : Finset (ι → F2))
    (E : ℕ → ι → F2) (u : ℕ → ρ → F2) (R₀ : ι → F2) (T k : ℕ) :
    stageResidual H 𝓕 (fun j r => E (j * T + r)) (fun j r => u (j * T + r)) R₀ T k =
      FTQC.MultiRound.residual (syndMap H) (decoder H 𝓕) E u R₀ (k * T) := by
  induction k with
  | zero => rw [Nat.zero_mul]; rfl
  | succ k ih =>
    rw [stageResidual, ih, Nat.succ_mul, FTQC.MultiRound.residual_add]

open Classical in
/-- **`N` consecutive memory stages** (Gottesman `1310.2984v3`, Main Theorem 1 condition (iv) and
Section 7; FGL `1808.03821`, §4, Theorem 2 and the proof of Theorem 1). Under the hypotheses of
`residual_rounds_from` for every stage `k` (data faults `F ω k r` of rate `pd`, syndrome-error
qubits of rate `ps`, no independence between rounds or stages assumed), stage `k + 1` starts from
the residual of stage `k`. After `N` stages,

* the residual fails to be equivalent modulo `S` to a vector supported in the last region with
  probability at most the initial failure probability plus `N T` times the Peierls bound; and
* the last region has a local stochastic law with rate `2 ^ V s`.

No hypothesis on the residual between stages is made: the residual of stage `k` is the input of
stage `k + 1`, and its region is local stochastic by the conclusion for stage `k`.

**Scope restriction (FGL single-shot, constants):** see the module docstring. -/
theorem residual_stages_isLocalStochastic (H : Matrix ρ ι F2)
    (𝓕 : Finset (ι → F2)) (S : Submodule F2 (ι → F2)) (G : SimpleGraph ι) [DecidableRel G.Adj]
    {c W M Δ D d : ℕ}
    (hcheck : ∀ i q q', q ≠ q' → H i q ≠ 0 → H i q' ≠ 0 → G.Adj q q')
    (hflip : ∀ F ∈ 𝓕, ∀ q q', q ≠ q' → F q ≠ 0 → F q' ≠ 0 → G.Adj q q')
    (hM : ∀ F ∈ 𝓕, hammingNorm F ≤ M)
    (hcol : ∀ q, hammingNorm (fun i ↦ H i q) ≤ Δ)
    (hrob : ∀ ε : ι → F2, hammingNorm ε ≤ W → H *ᵥ ε ≠ 0 →
      ∃ F ∈ 𝓕, F ≠ 0 ∧ hammingNorm F + c * hammingNorm (H *ᵥ (ε + F)) ≤
        c * hammingNorm (H *ᵥ ε))
    (hdist : ∀ ε : ι → F2, hammingNorm ε ≤ W → H *ᵥ ε = 0 → ε ∈ S)
    (hS : ∀ x ∈ S, H *ᵥ x = 0) (hdW : d ≤ W + 1) (hd1 : 1 ≤ d)
    (hD : ∀ v, (G.neighborFinset v).card ≤ D) (hD1 : 1 ≤ D)
    {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (E : Ω → ℕ → ℕ → ι → F2) (u : Ω → ℕ → ℕ → ρ → F2) (F : Ω → ℕ → ℕ → Finset ι)
    (hE : ∀ ω k r q, E ω k r q ≠ 0 → q ∈ F ω k r) (R₀ : Ω → ι → F2) (P₀ : Ω → Finset ι)
    {pd ps s q : ℝ} (hpd : 0 ≤ pd) (hps0 : 0 ≤ ps)
    (hF : ∀ k r, IsLocalStochasticSet w (fun ω ↦ F ω k r) pd)
    (hQ : ∀ k r, IsLocalStochasticSet w (fun ω ↦ syndQubits H (u ω k r)) ps)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hps : ps ≤ s ^ ⌈(d : ℝ) * d * (Real.exp 1 * D) ^ d⌉₊)
    (hq0 : 0 ≤ q)
    (hpq : Real.sqrt (Real.sqrt (2 ^ ⌈(d : ℝ) * d * (Real.exp 1 * D) ^ d⌉₊ * s) +
      Real.sqrt pd) + Real.sqrt ps ≤ q ^ (1 + M * Δ))
    (hr : 2 * Real.exp 1 * (D : ℝ) * q < 1)
    (hP₀ : IsLocalStochasticSet w P₀ (2 ^ ⌈(d : ℝ) * d * (Real.exp 1 * D) ^ d⌉₊ * s))
    (T N : ℕ) :
    ∑ ω with ¬ IsSupportedMod S (stageResidual H 𝓕 (E ω) (u ω) (R₀ ω) T N)
        (stageRegion (P₀ ω) H G d (u ω) T N), w ω ≤
      ∑ ω with ¬ IsSupportedMod S (R₀ ω) (P₀ ω), w ω +
        N * (T * ((Fintype.card ι : ℝ) / (Real.exp 1 * (D : ℝ)) *
          (2 * Real.exp 1 * (D : ℝ) * q) ^ d / (1 - 2 * Real.exp 1 * (D : ℝ) * q))) ∧
    IsLocalStochasticSet w (fun ω ↦ stageRegion (P₀ ω) H G d (u ω) T N)
      (2 ^ ⌈(d : ℝ) * d * (Real.exp 1 * D) ^ d⌉₊ * s) := by
  induction N with
  | zero =>
    refine ⟨le_of_eq_of_le ?_ (le_of_eq (by rw [Nat.cast_zero, zero_mul, add_zero])), hP₀⟩
    rfl
  | succ N ih =>
    obtain ⟨ih1, ih2⟩ := ih
    obtain ⟨h1, h2⟩ := residual_rounds_from H 𝓕 S G hcheck hflip hM hcol hrob hdist hS hdW hd1
      hD hD1 hw0 hw1 (fun ω ↦ E ω N) (fun ω ↦ u ω N) (fun ω ↦ F ω N) (fun ω ↦ hE ω N)
      (fun ω ↦ stageResidual H 𝓕 (E ω) (u ω) (R₀ ω) T N)
      (fun ω ↦ stageRegion (P₀ ω) H G d (u ω) T N) hpd hps0 (hF N) (hQ N) hs0 hs1 hps hq0 hpq
      hr ih2 T
    refine ⟨h1.trans ?_, h2⟩
    push_cast
    linarith

omit [Fintype ι] [DecidableEq ι] in
/-- A vector is supported modulo `S` in the empty set exactly when it lies in `S`. -/
theorem isSupportedMod_empty_iff (S : Submodule F2 (ι → F2)) (X : ι → F2) :
    IsSupportedMod S X ∅ ↔ X ∈ S := by
  constructor
  · rintro ⟨x, hx, h⟩
    have h0 : X + x = 0 := funext fun q ↦ by
      by_contra hq
      exact absurd (h q hq) (Finset.notMem_empty q)
    rw [eq_neg_of_add_eq_zero_left h0]
    exact S.neg_mem hx
  · intro hX
    exact ⟨-X, S.neg_mem hX, fun q hq ↦ absurd (by rw [add_neg_cancel]; rfl) hq⟩

omit [DecidableEq ι] in
theorem syndQubits_zero (H : Matrix ρ ι F2) : syndQubits H 0 = ∅ := by
  ext q
  simp [mem_syndQubits]

theorem syndNbhd_zero (H : Matrix ρ ι F2) (G : SimpleGraph ι) (d : ℕ) :
    syndNbhd H G d 0 = ∅ := by
  ext q
  simp [mem_syndNbhd, syndQubits_zero]

open Classical in
/-- **Decoding a transversal readout of a block whose residual is local stochastic** (Gottesman
`1310.2984v3`, Section 6, the classical decoding of the transversal measurements of a teleported
gate and of the final logical measurement; FGL `1808.03821`, §4, Theorem 2 with a noiseless
syndrome). The syndrome of a transversally measured block is computed classically from the
outcomes, so it carries no syndrome error: reading the outcome string `R₀ + m` (residual `R₀`,
readout flips `m` supported in `Fm`, of rate `pd`) and correcting it by small-set-flip gives an
element of `S` except with probability at most the probability that `R₀` is not supported (up
to `S`) in the region `P₀` of rate `2 ^ V s`, plus the Peierls bound. This is the case `T = 1`
with zero syndrome errors of `residual_rounds_from`.

**Scope restriction (FGL single-shot, constants):** see the module docstring. -/
theorem readout_from (H : Matrix ρ ι F2)
    (𝓕 : Finset (ι → F2)) (S : Submodule F2 (ι → F2)) (G : SimpleGraph ι) [DecidableRel G.Adj]
    {c W M Δ D d : ℕ}
    (hcheck : ∀ i q q', q ≠ q' → H i q ≠ 0 → H i q' ≠ 0 → G.Adj q q')
    (hflip : ∀ F ∈ 𝓕, ∀ q q', q ≠ q' → F q ≠ 0 → F q' ≠ 0 → G.Adj q q')
    (hM : ∀ F ∈ 𝓕, hammingNorm F ≤ M)
    (hcol : ∀ q, hammingNorm (fun i ↦ H i q) ≤ Δ)
    (hrob : ∀ ε : ι → F2, hammingNorm ε ≤ W → H *ᵥ ε ≠ 0 →
      ∃ F ∈ 𝓕, F ≠ 0 ∧ hammingNorm F + c * hammingNorm (H *ᵥ (ε + F)) ≤
        c * hammingNorm (H *ᵥ ε))
    (hdist : ∀ ε : ι → F2, hammingNorm ε ≤ W → H *ᵥ ε = 0 → ε ∈ S)
    (hS : ∀ x ∈ S, H *ᵥ x = 0) (hdW : d ≤ W + 1) (hd1 : 1 ≤ d)
    (hD : ∀ v, (G.neighborFinset v).card ≤ D) (hD1 : 1 ≤ D)
    {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (m : Ω → ι → F2) (Fm : Ω → Finset ι) (hm : ∀ ω q, m ω q ≠ 0 → q ∈ Fm ω)
    (R₀ : Ω → ι → F2) (P₀ : Ω → Finset ι) {pd s q : ℝ} (hpd : 0 ≤ pd)
    (hF : IsLocalStochasticSet w Fm pd) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hq0 : 0 ≤ q)
    (hpq : Real.sqrt (Real.sqrt (2 ^ ⌈(d : ℝ) * d * (Real.exp 1 * D) ^ d⌉₊ * s) +
      Real.sqrt pd) ≤ q ^ (1 + M * Δ))
    (hr : 2 * Real.exp 1 * (D : ℝ) * q < 1)
    (hP₀ : IsLocalStochasticSet w P₀ (2 ^ ⌈(d : ℝ) * d * (Real.exp 1 * D) ^ d⌉₊ * s)) :
    ∑ ω with R₀ ω + m ω + decoder H 𝓕 (H *ᵥ (R₀ ω + m ω)) ∉ S, w ω ≤
      ∑ ω with ¬ IsSupportedMod S (R₀ ω) (P₀ ω), w ω +
        (Fintype.card ι : ℝ) / (Real.exp 1 * (D : ℝ)) *
          (2 * Real.exp 1 * (D : ℝ) * q) ^ d / (1 - 2 * Real.exp 1 * (D : ℝ) * q) := by
  have hQ : ∀ _r : ℕ, IsLocalStochasticSet w (fun _ ↦ syndQubits H (0 : ρ → F2)) 0 := fun _ ↦ by
    rw [syndQubits_zero]
    exact isLocalStochasticSet_empty hw1 le_rfl
  have h := (residual_rounds_from H 𝓕 S G hcheck hflip hM hcol hrob hdist hS hdW hd1 hD hD1 hw0
    hw1 (fun ω _ ↦ m ω) (fun _ _ ↦ 0) (fun ω _ ↦ Fm ω) (fun ω _ ↦ hm ω) R₀ P₀ hpd le_rfl
    (fun _ ↦ hF) hQ hs0 hs1 (pow_nonneg hs0 _) hq0 (by rw [Real.sqrt_zero, add_zero]; exact hpq)
    hr hP₀ 1).1
  rw [Nat.cast_one, one_mul] at h
  refine le_of_eq_of_le (sum_congr ?_ fun _ _ ↦ rfl) h
  refine filter_congr fun ω _ ↦ ?_
  have hP : prevNbhdFrom (P₀ ω) H G d (fun _ ↦ (0 : ρ → F2)) 1 = ∅ := syndNbhd_zero H G d
  have hres : FTQC.MultiRound.residual (syndMap H) (decoder H 𝓕) (fun _ ↦ m ω)
      (fun _ ↦ (0 : ρ → F2)) (R₀ ω) 1 = R₀ ω + m ω + decoder H 𝓕 (H *ᵥ (R₀ ω + m ω)) := by
    simp only [FTQC.MultiRound.residual, add_zero]
    rfl
  rw [hP, hres, isSupportedMod_empty_iff]

end Handoff

end SmallSetFlip

namespace CircuitMemory

open ConstantOverheadCircuit SmallSetFlip ComposableFT

/-! ## Spacetime bits on an arbitrary probability space -/

section RandomBits

/-- A random set read through a function of a random set `Φ` has a local stochastic law when the
function does under the law of `Φ`. -/
theorem isLocalStochasticSet_comp {Ω β γ : Type*} [Fintype Ω] [Fintype β] [DecidableEq β]
    [DecidableEq γ] {w : Ω → ℝ} (Φ : Ω → Finset β) {X : Finset β → Finset γ} {p : ℝ}
    (hX : IsLocalStochasticSet (fun B ↦ ∑ ω with Φ ω = B, w ω) X p) :
    IsLocalStochasticSet w (fun ω ↦ X (Φ ω)) p := fun A ↦ by
  rw [sum_filter_eq_sum_fiber w Φ (fun B ↦ A ⊆ X B)]
  exact hX A

variable {Q C : Type*} [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C] {T : ℕ}

/-- The residual after `N` memory stages, stage `k` reading the data and syndrome errors of the
spacetime bit pattern `Φ k` of its `T` rounds. -/
noncomputable def memStageResidual (H : Matrix C Q F2) (𝓕 : Finset (Q → F2))
    (Φ : ℕ → Finset (Bit Q C T)) (R₀ : Q → F2) (N : ℕ) : Q → F2 :=
  stageResidual H 𝓕 (fun k ↦ memData (Φ k)) (fun k ↦ memSynd (Φ k)) R₀ T N

/-- The region left by `N` memory stages started from the region `P₀`. -/
noncomputable def memStageRegion (P₀ : Finset Q) (H : Matrix C Q F2) (G : SimpleGraph Q)
    (d : ℕ) (Φ : ℕ → Finset (Bit Q C T)) (N : ℕ) : Finset Q :=
  stageRegion P₀ H G d (fun k ↦ memSynd (Φ k)) T N

/-- **The hypotheses of the small-set-flip analysis for one sector**: checks `H` (each qubit in
at most `Δ` checks; each qubit in and each check on at most `V'` qubits), flips `𝓕` of weight at
most `M`, the robustness of `H` with constant `c` up to weight `W`, the distance (every vector of
weight at most `W` and zero syndrome lies in `S`), the stabilizers `S` with zero syndrome, and a
graph `G` of degree at most `D ≥ 1` joining the qubits of each check and of each flip (FGL
`1808.03821`, §4; LTZ `1504.00822`, Lemma 5). -/
structure IsSSFSector (H : Matrix C Q F2) (𝓕 : Finset (Q → F2)) (S : Submodule F2 (Q → F2))
    (G : SimpleGraph Q) [DecidableRel G.Adj] (c W M Δ D V' : ℕ) : Prop where
  check : ∀ i q q', q ≠ q' → H i q ≠ 0 → H i q' ≠ 0 → G.Adj q q'
  flip : ∀ F ∈ 𝓕, ∀ q q', q ≠ q' → F q ≠ 0 → F q' ≠ 0 → G.Adj q q'
  flip_le : ∀ F ∈ 𝓕, hammingNorm F ≤ M
  col : ∀ q, hammingNorm (fun i ↦ H i q) ≤ Δ
  robust : ∀ ε : Q → F2, hammingNorm ε ≤ W → H *ᵥ ε ≠ 0 →
    ∃ F ∈ 𝓕, F ≠ 0 ∧ hammingNorm F + c * hammingNorm (H *ᵥ (ε + F)) ≤
      c * hammingNorm (H *ᵥ ε)
  dist : ∀ ε : Q → F2, hammingNorm ε ≤ W → H *ᵥ ε = 0 → ε ∈ S
  stab : ∀ x ∈ S, H *ᵥ x = 0
  deg : ∀ v, (G.neighborFinset v).card ≤ D
  one_le_deg : 1 ≤ D
  one_le_V' : 1 ≤ V'
  colV' : ∀ q, #{j | H j q ≠ 0} ≤ V'
  rowV' : ∀ j, #{q | H j q ≠ 0} ≤ V'

open Classical in
/-- **`N` memory stages of one sector, with the residual handed from stage to stage**
(Gottesman `1310.2984v3`, Main Theorem 1 condition (iv) and Sections 5 and 7; FGL `1808.03821`,
§4, Theorem 2 and the proof of Theorem 1). Let a sector satisfy `IsSSFSector` with
`1 ≤ d ≤ W + 1`, and let the spacetime bits `Φ ω k` of the `T` extraction rounds of every stage
`k` have a local stochastic law of rate `0 ≤ r ≤ memBitRate D k₀ V V'` (`k₀ = 1 + M Δ`,
`V = ⌈d² (e D)^d⌉`), with no independence between stages assumed. Let the initial residual be
supported (up to `S`) in a random region `P₀` with a local stochastic law of rate
`memResRate D k₀`. Then after `N` stages, each started from the residual of the previous one,

* the residual fails to be supported (up to `S`) in the last region with probability at most the
  initial failure probability plus `N T n / (e D) · (1/2)^d / (1 - 1/2)`; and
* the last region has a local stochastic law of rate `memResRate D k₀`, independent of `N`, `T`
  and `r`.

**Scope restriction (FGL single-shot, constants and radius):** see the module docstring. -/
theorem IsSSFSector.memory_stages {H : Matrix C Q F2} {𝓕 : Finset (Q → F2)}
    {S : Submodule F2 (Q → F2)} {G : SimpleGraph Q} [DecidableRel G.Adj] {c W M Δ D V' : ℕ}
    (hH : IsSSFSector H 𝓕 S G c W M Δ D V') {d : ℕ} (hd1 : 1 ≤ d) (hdW : d ≤ W + 1)
    {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (Φ : Ω → ℕ → Finset (Bit Q C T)) {r : ℝ}
    (hΦ : ∀ k, IsLocalStochasticSet w (fun ω ↦ Φ ω k) r) (hr0 : 0 ≤ r)
    (hr : r ≤ memBitRate D (1 + M * Δ) ⌈(d : ℝ) * d * (Real.exp 1 * D) ^ d⌉₊ V')
    (R₀ : Ω → Q → F2) (P₀ : Ω → Finset Q)
    (hP₀ : IsLocalStochasticSet w P₀ (memResRate D (1 + M * Δ))) (N : ℕ) :
    ∑ ω with ¬ IsSupportedMod S (memStageResidual H 𝓕 (Φ ω) (R₀ ω) N)
        (memStageRegion (P₀ ω) H G d (Φ ω) N), w ω ≤
      ∑ ω with ¬ IsSupportedMod S (R₀ ω) (P₀ ω), w ω +
        N * (T * ((Fintype.card Q : ℝ) / (Real.exp 1 * (D : ℝ)) * (1 / 2) ^ d / (1 - 1 / 2))) ∧
    IsLocalStochasticSet w (fun ω ↦ memStageRegion (P₀ ω) H G d (Φ ω) N)
      (memResRate D (1 + M * Δ)) := by
  set V := ⌈(d : ℝ) * d * (Real.exp 1 * D) ^ d⌉₊ with hV
  have hV1 : 1 ≤ V := one_le_clusterBound hH.one_le_deg hd1
  obtain ⟨hrq, hq0, hs0, hs1, hs'0, hs'1, -, -, hpbs', hps, h2s, hpq⟩ :=
    memRates_spec (k := 1 + M * Δ) hH.one_le_deg hV1 hH.one_le_V'
  have hW := fun k ↦ (hΦ k).isLocalStochastic hw0 hw1
  have hF : ∀ k j, IsLocalStochasticSet w (fun ω ↦ dataSet (Φ ω k) j) r := fun k j ↦
    isLocalStochasticSet_comp (X := fun B ↦ dataSet B j) (fun ω ↦ Φ ω k)
      (isLocalStochasticSet_dataSet (hW k) hr0 j)
  have hQ : ∀ k j, IsLocalStochasticSet w (fun ω ↦ syndQubits H (memSynd (Φ ω k) j))
      (2 ^ V' * memS' D (1 + M * Δ) V V') := fun k j ↦
    isLocalStochasticSet_comp (X := fun B ↦ syndQubits H (memSynd B j)) (fun ω ↦ Φ ω k)
      (isLocalStochasticSet_syndQubits H hH.one_le_V'
      hH.colV' hH.rowV' (hW k) hr0 hs'0 hs'1 (hr.trans hpbs') j)
  have hpq' : Real.sqrt (Real.sqrt (2 ^ V * memS D (1 + M * Δ) V) + Real.sqrt r) +
      Real.sqrt (2 ^ V' * memS' D (1 + M * Δ) V V') ≤ memQ D ^ (1 + M * Δ) :=
    le_trans (by gcongr) hpq
  have h := residual_stages_isLocalStochastic H 𝓕 S G hH.check hH.flip hH.flip_le hH.col
    hH.robust hH.dist hH.stab hdW hd1 hH.deg hH.one_le_deg hw0 hw1
    (fun ω k ↦ memData (Φ ω k)) (fun ω k ↦ memSynd (Φ ω k)) (fun ω k ↦ dataSet (Φ ω k))
    (fun _ _ _ _ h ↦ mem_dataSet_of_memData_ne_zero h) R₀ P₀ hr0 (by positivity) hF hQ hs0 hs1
    hps hq0 hpq' hrq (by rw [h2s]; exact hP₀) T N
  rw [h2s, two_mul_memQ hH.one_le_deg] at h
  exact h

open Classical in
/-- **`N` memory stages followed by a transversal readout** (Gottesman `1310.2984v3`, Sections 5
to 7: a block kept in memory is finally measured transversally, as are the blocks of a
teleported gate, and the outcomes are decoded classically; FGL `1808.03821`, §4, Theorem 2).
Under the hypotheses of `IsSSFSector.memory_stages`, measure the block after `N` stages with
readout flips `m` supported in `Fm`, a random set of rate `r`, and decode the outcome string by
small-set-flip on its classically computed syndrome. The decoded outcome differs from an element
of `S` (a logical error) with probability at most the initial failure probability plus
`(N T + 1) n / (e D) · (1/2)^d / (1 - 1/2)`.

**Scope restriction (FGL single-shot, constants and radius):** see the module docstring. -/
theorem IsSSFSector.memory_stages_readout {H : Matrix C Q F2} {𝓕 : Finset (Q → F2)}
    {S : Submodule F2 (Q → F2)} {G : SimpleGraph Q} [DecidableRel G.Adj] {c W M Δ D V' : ℕ}
    (hH : IsSSFSector H 𝓕 S G c W M Δ D V') {d : ℕ} (hd1 : 1 ≤ d) (hdW : d ≤ W + 1)
    {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (Φ : Ω → ℕ → Finset (Bit Q C T)) {r : ℝ}
    (hΦ : ∀ k, IsLocalStochasticSet w (fun ω ↦ Φ ω k) r) (hr0 : 0 ≤ r)
    (hr : r ≤ memBitRate D (1 + M * Δ) ⌈(d : ℝ) * d * (Real.exp 1 * D) ^ d⌉₊ V')
    (R₀ : Ω → Q → F2) (P₀ : Ω → Finset Q)
    (hP₀ : IsLocalStochasticSet w P₀ (memResRate D (1 + M * Δ))) (N : ℕ)
    (m : Ω → Q → F2) (Fm : Ω → Finset Q) (hm : ∀ ω q, m ω q ≠ 0 → q ∈ Fm ω)
    (hFm : IsLocalStochasticSet w Fm r) :
    ∑ ω with memStageResidual H 𝓕 (Φ ω) (R₀ ω) N + m ω +
        decoder H 𝓕 (H *ᵥ (memStageResidual H 𝓕 (Φ ω) (R₀ ω) N + m ω)) ∉ S, w ω ≤
      ∑ ω with ¬ IsSupportedMod S (R₀ ω) (P₀ ω), w ω +
        (N * T + 1) * ((Fintype.card Q : ℝ) / (Real.exp 1 * (D : ℝ)) * (1 / 2) ^ d /
          (1 - 1 / 2)) := by
  obtain ⟨h1, h2⟩ := hH.memory_stages hd1 hdW hw0 hw1 Φ hΦ hr0 hr R₀ P₀ hP₀ N
  set V := ⌈(d : ℝ) * d * (Real.exp 1 * D) ^ d⌉₊ with hV
  have hV1 : 1 ≤ V := one_le_clusterBound hH.one_le_deg hd1
  obtain ⟨hrq, hq0, hs0, hs1, -, -, -, -, -, -, h2s, hpq⟩ :=
    memRates_spec (k := 1 + M * Δ) hH.one_le_deg hV1 hH.one_le_V'
  have hpq' : Real.sqrt (Real.sqrt (2 ^ V * memS D (1 + M * Δ) V) + Real.sqrt r) ≤
      memQ D ^ (1 + M * Δ) :=
    le_trans (le_trans (by gcongr) (le_add_of_nonneg_right (Real.sqrt_nonneg _))) hpq
  have h3 := readout_from H 𝓕 S G hH.check hH.flip hH.flip_le hH.col hH.robust hH.dist hH.stab
    hdW hd1 hH.deg hH.one_le_deg hw0 hw1 m Fm hm
    (fun ω ↦ memStageResidual H 𝓕 (Φ ω) (R₀ ω) N)
    (fun ω ↦ memStageRegion (P₀ ω) H G d (Φ ω) N) hr0 hFm hs0 hs1 hq0 hpq' hrq
    (by rw [h2s]; exact h2)
  rw [two_mul_memQ hH.one_le_deg] at h3
  refine h3.trans ?_
  linarith

end RandomBits

end CircuitMemory

/-! ## The two sectors of a quantum expander code -/

namespace CSSCode

open CircuitMemory SmallSetFlip ConstantOverheadCircuit ComposableFT

variable {r₁ n₁ r₂ n₂ : Type*} [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
  [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] [DecidableEq n₂]

/-- The `Z`-syndrome of an `X`-stabilizer vanishes. -/
theorem hgpHZ_mulVec_eq_zero_of_mem (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2)
    {v : (n₁ × n₂) ⊕ (r₁ × r₂) → F2} (hv : v ∈ LinearCode.ofGenerator (hgpHX H₁ H₂)) :
    hgpHZ H₁ H₂ *ᵥ v = 0 := by
  classical
  have h : hgpHZ H₁ H₂ * (hgpHX H₁ H₂)ᵀ = 0 := by
    rw [← Matrix.transpose_transpose (hgpHZ H₁ H₂), ← Matrix.transpose_mul,
      hgpHX_mul_hgpHZ_transpose, Matrix.transpose_zero]
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    ext i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (congrFun h i) g
  | zero => exact mulVec_zero _
  | add x y _ _ hx hy => rw [mulVec_add, hx, hy, add_zero]
  | smul a x _ hx => rw [mulVec_smul, hx, smul_zero]

open Classical in
/-- **The `Z`-error (bit-flip) sector of a quantum expander code** (LTZ `1504.00822`, Lemma 5 and
Theorem 1; FGL `1808.03821`, §3.2 and §4): under `IsLTZExpanding H₁ H₂ Δ₁ Δ₂ m₁ m₂ δ₁ δ₂`, rows
of `H₁` of weight at most `w₁ ≥ 1` and columns of `H₂` of weight at most `w₂`, the `X`-checks,
the flips inside one `Z`-generator, the `Z`-stabilizers and the adjacency graph of the checks
form a small-set-flip sector with `c = 3`, `W = min(m₁, m₂)`, `M = Δ₁ + Δ₂`,
`Δ = max(Δ₁, Δ₂)`, `D = hgpDeg Δ₁ Δ₂ w₁ w₂` and `V' = max(max(Δ₁, Δ₂), w₁ + w₂)`. -/
theorem isSSFSector_hgpZ {H₁ : Matrix r₁ n₁ F2} {H₂ : Matrix r₂ n₂ F2}
    {Δ₁ Δ₂ m₁ m₂ : ℕ} {δ₁ δ₂ : ℝ} (hL : IsLTZExpanding H₁ H₂ Δ₁ Δ₂ m₁ m₂ δ₁ δ₂) {w₁ w₂ : ℕ}
    (hw₁ : H₁.RowWeightLe w₁) (hw₂ : H₂.ColWeightLe w₂) (hw₁0 : 1 ≤ w₁) :
    IsSSFSector (hgpHX H₁ H₂) (hgpFlips H₁ H₂) (CSSCode.hgp H₁ H₂).C_Z
      (checkGraph (hgpHX H₁ H₂) (hgpHZ H₁ H₂)) 3 (min m₁ m₂) (Δ₁ + Δ₂) (max Δ₁ Δ₂)
      (hgpDeg Δ₁ Δ₂ w₁ w₂) (max (max Δ₁ Δ₂) (w₁ + w₂)) := by
  have hZ := zDistGE_hgp_of_isLTZExpanding hL
  rw [CSSCode.hgp, CSSCode.zDistGE_ofCheck_iff] at hZ
  have hcX : (hgpHX H₁ H₂).ColWeightLe (max Δ₁ Δ₂) :=
    colWeightLe_hgpHX (fun j ↦ (hL.col_weight₁ j).le) (fun i ↦ (hL.row_weight₂ i).le)
  have hrX : (hgpHX H₁ H₂).RowWeightLe (w₁ + w₂) := rowWeightLe_hgpHX hw₁ hw₂
  have hcZ : (hgpHZ H₁ H₂).ColWeightLe (max w₂ w₁) := colWeightLe_hgpHZ hw₁ hw₂
  have hrZ : (hgpHZ H₁ H₂).RowWeightLe (Δ₂ + Δ₁) :=
    rowWeightLe_hgpHZ (fun j ↦ (hL.col_weight₁ j).le) (fun i ↦ (hL.row_weight₂ i).le)
  exact
    { check := fun i q q' hne h1 h2 ↦ ⟨hne, Or.inl ⟨i, h1, h2⟩⟩
      flip := fun F hF q q' hne h1 h2 ↦ by
        simp only [hgpFlips, mem_filter, mem_univ, true_and] at hF
        obtain ⟨g, hg⟩ := hF
        exact ⟨hne, Or.inr ⟨g, hg q h1, hg q' h2⟩⟩
      flip_le := fun F hF ↦ hammingNorm_le_of_mem_hgpFlips hL.col_weight₁ hL.row_weight₂ hF
      col := hcX
      robust := exists_flip_hgp hL
      dist := fun ε hε h0 ↦ hZ ε h0 (by omega)
      stab := fun x hx ↦ hgpHX_mulVec_eq_zero_of_mem H₁ H₂ hx
      deg := card_neighborFinset_checkGraph_le _ _ hcX hrX hcZ hrZ
      one_le_deg := one_le_hgpDeg hL.pos₁ hw₁0
      one_le_V' := le_max_of_le_right (by omega)
      colV' := fun q ↦ (hcX q).trans (le_max_left _ _)
      rowV' := fun j ↦ (hrX j).trans (le_max_right _ _) }

open Classical in
/-- **The `X`-error (phase-flip) sector of a quantum expander code** (LTZ `1504.00822`, Theorem 1,
"the same holds for `X`-errors by symmetry"; Breuckmann–Eberhardt `2103.06309v2`, §6.3, L776):
under the expansion hypotheses for the exchanged factors,
`IsLTZExpanding H₂ H₁ Δ₂ Δ₁ m₂ m₁ δ₂ δ₁`, columns of `H₁` of weight at most `u₁` and rows of
`H₂` of weight at most `u₂ ≥ 1`, the `Z`-checks, the flips inside one `X`-generator, the
`X`-stabilizers and the adjacency graph form a small-set-flip sector with the parameters of
`isSSFSector_hgpZ` for the exchanged factors: `W = min(m₂, m₁)`, `M = Δ₂ + Δ₁`,
`Δ = max(Δ₂, Δ₁)`, `D = hgpDeg Δ₂ Δ₁ u₂ u₁`, `V' = max(max(Δ₂, Δ₁), u₂ + u₁)`. -/
theorem isSSFSector_hgpX {H₁ : Matrix r₁ n₁ F2} {H₂ : Matrix r₂ n₂ F2}
    {Δ₁ Δ₂ m₁ m₂ : ℕ} {δ₁ δ₂ : ℝ} (hL : IsLTZExpanding H₂ H₁ Δ₂ Δ₁ m₂ m₁ δ₂ δ₁) {u₁ u₂ : ℕ}
    (hu₁ : H₁.ColWeightLe u₁) (hu₂ : H₂.RowWeightLe u₂) (hu₂0 : 1 ≤ u₂) :
    IsSSFSector (hgpHZ H₁ H₂) (hgpFlipsX H₁ H₂) (CSSCode.hgp H₁ H₂).C_X
      (checkGraph (hgpHZ H₁ H₂) (hgpHX H₁ H₂)) 3 (min m₂ m₁) (Δ₂ + Δ₁) (max Δ₂ Δ₁)
      (hgpDeg Δ₂ Δ₁ u₂ u₁) (max (max Δ₂ Δ₁) (u₂ + u₁)) := by
  have hX := xDistGE_hgp_of_isLTZExpanding hL
  rw [CSSCode.hgp, CSSCode.xDistGE_ofCheck_iff] at hX
  have hcZ : (hgpHZ H₁ H₂).ColWeightLe (max Δ₂ Δ₁) :=
    colWeightLe_hgpHZ (fun i ↦ (hL.row_weight₂ i).le) (fun j ↦ (hL.col_weight₁ j).le)
  have hrZ : (hgpHZ H₁ H₂).RowWeightLe (u₂ + u₁) := rowWeightLe_hgpHZ hu₁ hu₂
  have hcX : (hgpHX H₁ H₂).ColWeightLe (max u₁ u₂) := colWeightLe_hgpHX hu₁ hu₂
  have hrX : (hgpHX H₁ H₂).RowWeightLe (Δ₁ + Δ₂) :=
    rowWeightLe_hgpHX (fun i ↦ (hL.row_weight₂ i).le) (fun j ↦ (hL.col_weight₁ j).le)
  exact
    { check := fun i q q' hne h1 h2 ↦ ⟨hne, Or.inl ⟨i, h1, h2⟩⟩
      flip := fun F hF q q' hne h1 h2 ↦ by
        simp only [hgpFlipsX, mem_filter, mem_univ, true_and] at hF
        obtain ⟨g, hg⟩ := hF
        exact ⟨hne, Or.inr ⟨g, hg q h1, hg q' h2⟩⟩
      flip_le := fun F hF ↦ by
        simp only [hgpFlipsX, mem_filter, mem_univ, true_and] at hF
        obtain ⟨g, hg⟩ := hF
        have hle : hammingNorm F ≤ hammingNorm ((hgpHX H₁ H₂).row g) :=
          card_le_card fun q hq ↦ mem_filter.2 ⟨mem_univ _, hg q (mem_filter.1 hq).2⟩
        exact hle.trans ((hrX g).trans (by omega))
      col := hcZ
      robust := exists_flipX_hgp hL
      dist := fun ε hε h0 ↦ hX ε h0 (by omega)
      stab := fun x hx ↦ hgpHZ_mulVec_eq_zero_of_mem H₁ H₂ hx
      deg := card_neighborFinset_checkGraph_le _ _ hcZ hrZ hcX hrX
      one_le_deg := one_le_hgpDeg hL.pos₁ hu₂0
      one_le_V' := le_max_of_le_right (by omega)
      colV' := fun q ↦ (hcZ q).trans (le_max_left _ _)
      rowV' := fun j ↦ (hrZ j).trans (le_max_right _ _) }

open Classical in
/-- **Memory of both sectors of a quantum expander code over `N` stages** (Gottesman
`1310.2984v3`, Main Theorem 1 condition (iv) and Section 7; FGL `1808.03821`, §4, Theorem 2 and
the proof of Theorem 1; LTZ `1504.00822`, Theorem 1 for both error types). Under the expansion
hypotheses for both orderings of the factors, `IsLTZExpanding H₁ H₂ Δ₁ Δ₂ m₁ m₂ δ₁ δ₂` and
`IsLTZExpanding H₂ H₁ Δ₂' Δ₁' m₂' m₁' δ₂' δ₁'` (for `H₁ = H₂` both are LTZ's hypotheses), and
`1 ≤ d ≤ min(m₁, m₂) + 1`, `d ≤ min(m₂', m₁') + 1`: let the spacetime bits `ΦZ ω k` of the
`X`-check extraction and `ΦX ω k` of the `Z`-check extraction of every stage `k` have local
stochastic laws of rate `0 ≤ r` below the rates `memBitRate` of both sectors (no independence
between the sectors or the stages assumed), and let the initial `Z`- and `X`-residuals be
supported (up to stabilizers) in random regions of the residual rates `memResRate` of the two
sectors. Then after `N` stages the probability that either residual fails to be supported in its
last region is at most the sum over the sectors of the initial failure probability plus
`N T n / (e D) · (1/2)^d / (1 - 1/2)`, and both last regions are local stochastic at the
residual rates.

**Scope restriction (FGL single-shot, constants and radius; one sector per circuit):** see the
module docstring. -/
theorem hgp_memory_stages_both {H₁ : Matrix r₁ n₁ F2} {H₂ : Matrix r₂ n₂ F2}
    {Δ₁ Δ₂ m₁ m₂ Δ₁' Δ₂' m₁' m₂' : ℕ} {δ₁ δ₂ δ₁' δ₂' : ℝ}
    (hZ : IsLTZExpanding H₁ H₂ Δ₁ Δ₂ m₁ m₂ δ₁ δ₂)
    (hX : IsLTZExpanding H₂ H₁ Δ₂' Δ₁' m₂' m₁' δ₂' δ₁') {d : ℕ} (hd1 : 1 ≤ d)
    (hdZ : d ≤ min m₁ m₂ + 1) (hdX : d ≤ min m₂' m₁' + 1) {T : ℕ}
    {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (ΦZ : Ω → ℕ → Finset (Bit ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) T))
    (ΦX : Ω → ℕ → Finset (Bit ((n₁ × n₂) ⊕ (r₁ × r₂)) (n₁ × r₂) T)) {r : ℝ}
    (hΦZ : ∀ k, IsLocalStochasticSet w (fun ω ↦ ΦZ ω k) r)
    (hΦX : ∀ k, IsLocalStochasticSet w (fun ω ↦ ΦX ω k) r) (hr0 : 0 ≤ r)
    (hrZ : r ≤ memBitRate (hgpDeg Δ₁ Δ₂ Δ₁' Δ₂') (1 + (Δ₁ + Δ₂) * max Δ₁ Δ₂)
      ⌈(d : ℝ) * d * (Real.exp 1 * (hgpDeg Δ₁ Δ₂ Δ₁' Δ₂' : ℕ)) ^ d⌉₊
      (max (max Δ₁ Δ₂) (Δ₁' + Δ₂')))
    (hrX : r ≤ memBitRate (hgpDeg Δ₂' Δ₁' Δ₂ Δ₁) (1 + (Δ₂' + Δ₁') * max Δ₂' Δ₁')
      ⌈(d : ℝ) * d * (Real.exp 1 * (hgpDeg Δ₂' Δ₁' Δ₂ Δ₁ : ℕ)) ^ d⌉₊
      (max (max Δ₂' Δ₁') (Δ₂ + Δ₁)))
    (RZ RX : Ω → (n₁ × n₂) ⊕ (r₁ × r₂) → F2) (PZ PX : Ω → Finset ((n₁ × n₂) ⊕ (r₁ × r₂)))
    (hPZ : IsLocalStochasticSet w PZ
      (memResRate (hgpDeg Δ₁ Δ₂ Δ₁' Δ₂') (1 + (Δ₁ + Δ₂) * max Δ₁ Δ₂)))
    (hPX : IsLocalStochasticSet w PX
      (memResRate (hgpDeg Δ₂' Δ₁' Δ₂ Δ₁) (1 + (Δ₂' + Δ₁') * max Δ₂' Δ₁'))) (N : ℕ) :
    ∑ ω with (¬ IsSupportedMod (CSSCode.hgp H₁ H₂).C_Z
          (memStageResidual (hgpHX H₁ H₂) (hgpFlips H₁ H₂) (ΦZ ω) (RZ ω) N)
          (memStageRegion (PZ ω) (hgpHX H₁ H₂) (checkGraph (hgpHX H₁ H₂) (hgpHZ H₁ H₂)) d
            (ΦZ ω) N) ∨
        ¬ IsSupportedMod (CSSCode.hgp H₁ H₂).C_X
          (memStageResidual (hgpHZ H₁ H₂) (hgpFlipsX H₁ H₂) (ΦX ω) (RX ω) N)
          (memStageRegion (PX ω) (hgpHZ H₁ H₂) (checkGraph (hgpHZ H₁ H₂) (hgpHX H₁ H₂)) d
            (ΦX ω) N)), w ω ≤
      (∑ ω with ¬ IsSupportedMod (CSSCode.hgp H₁ H₂).C_Z (RZ ω) (PZ ω), w ω +
        N * (T * ((Fintype.card ((n₁ × n₂) ⊕ (r₁ × r₂)) : ℝ) /
          (Real.exp 1 * (hgpDeg Δ₁ Δ₂ Δ₁' Δ₂' : ℝ)) * (1 / 2) ^ d / (1 - 1 / 2)))) +
      (∑ ω with ¬ IsSupportedMod (CSSCode.hgp H₁ H₂).C_X (RX ω) (PX ω), w ω +
        N * (T * ((Fintype.card ((n₁ × n₂) ⊕ (r₁ × r₂)) : ℝ) /
          (Real.exp 1 * (hgpDeg Δ₂' Δ₁' Δ₂ Δ₁ : ℝ)) * (1 / 2) ^ d / (1 - 1 / 2)))) ∧
    IsLocalStochasticSet w (fun ω ↦ memStageRegion (PZ ω) (hgpHX H₁ H₂)
        (checkGraph (hgpHX H₁ H₂) (hgpHZ H₁ H₂)) d (ΦZ ω) N)
      (memResRate (hgpDeg Δ₁ Δ₂ Δ₁' Δ₂') (1 + (Δ₁ + Δ₂) * max Δ₁ Δ₂)) ∧
    IsLocalStochasticSet w (fun ω ↦ memStageRegion (PX ω) (hgpHZ H₁ H₂)
        (checkGraph (hgpHZ H₁ H₂) (hgpHX H₁ H₂)) d (ΦX ω) N)
      (memResRate (hgpDeg Δ₂' Δ₁' Δ₂ Δ₁) (1 + (Δ₂' + Δ₁') * max Δ₂' Δ₁')) := by
  obtain ⟨hZ1, hZ2⟩ := (isSSFSector_hgpZ hZ (fun i ↦ (hX.row_weight₂ i).le)
    (fun j ↦ (hX.col_weight₁ j).le) hX.pos₂).memory_stages hd1 hdZ hw0 hw1 ΦZ hΦZ hr0 hrZ
    RZ PZ hPZ N
  obtain ⟨hX1, hX2⟩ := (isSSFSector_hgpX hX (fun j ↦ (hZ.col_weight₁ j).le)
    (fun i ↦ (hZ.row_weight₂ i).le) hZ.pos₂).memory_stages hd1 hdX hw0 hw1 ΦX hΦX hr0 hrX
    RX PX hPX N
  exact ⟨sum_filter_or_le hw0 hZ1 hX1, hZ2, hX2⟩

end CSSCode

/-! ## Stages of the bit-flip extraction circuit -/

namespace CircuitMemory

open SmallSetFlip ComposableFT

section StageBits

variable {N : ℕ} {β : Type*} [Fintype β] [DecidableEq β]

/-- The bits of stage `k` of a bit pattern on `N` stages (none for `k ≥ N`). -/
noncomputable def stageBitsAt (E : Finset (Σ _ : Fin N, β)) (k : ℕ) : Finset β :=
  if h : k < N then restrictStage ⟨k, h⟩ E else ∅

/-- The bits of one stage of a local stochastic bit pattern are local stochastic with the same
rate. -/
theorem isLocalStochasticSet_stageBitsAt {w : Finset (Σ _ : Fin N, β) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w fun _ => p) (hp : 0 ≤ p) (k : ℕ) :
    IsLocalStochasticSet w (fun E ↦ stageBitsAt E k) p := by
  by_cases h : k < N
  · have hfun : (fun E ↦ stageBitsAt E k) = restrictStage (Ω := fun _ : Fin N => β) ⟨k, h⟩ :=
      funext fun (E : Finset (Σ _ : Fin N, β)) ↦ by simp [stageBitsAt, h]
    rw [hfun]
    exact isLocalStochasticSet_of_embedding hw _ (stageEmb (Ω := fun _ : Fin N => β) ⟨k, h⟩)
      fun _ _ hb ↦ mem_restrictStage.1 hb
  · have hfun : (fun E ↦ stageBitsAt E k) = fun _ ↦ (∅ : Finset β) :=
      funext fun (E : Finset (Σ _ : Fin N, β)) ↦ by simp [stageBitsAt, h]
    rw [hfun]
    exact isLocalStochasticSet_empty hw.sum_eq_one hp

end StageBits

end CircuitMemory

namespace CSSCode

open CircuitMemory SmallSetFlip ConstantOverheadCircuit ComposableFT

variable {r₁ n₁ r₂ n₂ : Type*} [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
  [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] [DecidableEq n₂]

open Classical in
/-- **`N` memory stages of a quantum expander code under circuit noise** (Gottesman
`1310.2984v3`, Main Theorem 1 condition (iv) and Sections 5 and 7; FGL `1808.03821`, §4,
Theorem 2 and the proof of Theorem 1, for the `Z`-errors of the hypergraph product). Under
`IsLTZExpanding H₁ H₂ Δ₁ Δ₂ m₁ m₂ δ₁ δ₂`, rows of `H₁` of weight at most `w₁ ≥ 1`, columns of
`H₂` of weight at most `w₂`, `1 ≤ d ≤ min(m₁, m₂) + 1` and `D = hgpDeg Δ₁ Δ₂ w₁ w₂`: run `N`
stages of `T` rounds each of the bit-flip extraction circuit of the `X`-checks (schedule `τ` of
depth `L`), each round followed by small-set-flip, every stage starting from the residual of the
previous one and the first from a fresh block, under local stochastic circuit faults of rate
`0 ≤ p ≤ hgpMemoryThreshold` on all `N T` rounds with adversarial faulty operations. Then

* the final residual fails to be equivalent modulo the `Z`-stabilizers to a vector supported in
  the last region with probability at most `N T n / (e D) · (1/2)^d / (1 - 1/2)`; and
* the last region has a local stochastic law of rate `memResRate D k`, which depends neither on
  `N`, `T` nor `p`.

No exactness is assumed between the stages.

**Scope restriction (FGL single-shot, constants and radius; one sector per circuit):** see the
module docstring. -/
theorem hgp_memory_stages_circuit {H₁ : Matrix r₁ n₁ F2} {H₂ : Matrix r₂ n₂ F2}
    {Δ₁ Δ₂ m₁ m₂ : ℕ} {δ₁ δ₂ : ℝ} (hL : IsLTZExpanding H₁ H₂ Δ₁ Δ₂ m₁ m₂ δ₁ δ₂) {w₁ w₂ : ℕ}
    (hw₁ : H₁.RowWeightLe w₁) (hw₂ : H₂.ColWeightLe w₂) (hw₁0 : 1 ≤ w₁) {d : ℕ} (hd1 : 1 ≤ d)
    (hdm : d ≤ min m₁ m₂ + 1) {L T N : ℕ} (τ : r₁ × n₂ → (n₁ × n₂) ⊕ (r₁ × r₂) → Fin L)
    {w : Finset (Σ _ : Fin N, ExtLoc ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) L T) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w fun _ => p)
    {κ : Finset (Σ _ : Fin N, ExtLoc ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) L T) →
      ((Σ _ : Fin N, ExtLoc ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) L T) → F2) → ℝ}
    (hκ0 : ∀ ω x, 0 ≤ κ ω x) (hκ1 : ∀ ω, ∑ x, κ ω x = 1) (hp0 : 0 ≤ p)
    (hp : p ≤ hgpMemoryThreshold Δ₁ Δ₂ w₁ w₂ d L) :
    ∑ E with ¬ IsSupportedMod (CSSCode.hgp H₁ H₂).C_Z
        (memStageResidual (hgpHX H₁ H₂) (hgpFlips H₁ H₂) (stageBitsAt E) 0 N)
        (memStageRegion ∅ (hgpHX H₁ H₂) (checkGraph (hgpHX H₁ H₂) (hgpHZ H₁ H₂)) d
          (stageBitsAt E) N),
        inducedWeight w κ (stageBits (hgpHX H₁ H₂) τ) E ≤
      N * (T * ((Fintype.card ((n₁ × n₂) ⊕ (r₁ × r₂)) : ℝ) /
        (Real.exp 1 * (hgpDeg Δ₁ Δ₂ w₁ w₂ : ℝ)) * (1 / 2) ^ d / (1 - 1 / 2))) ∧
    IsLocalStochasticSet (inducedWeight w κ (stageBits (hgpHX H₁ H₂) τ))
      (fun E ↦ memStageRegion ∅ (hgpHX H₁ H₂) (checkGraph (hgpHX H₁ H₂) (hgpHZ H₁ H₂)) d
        (stageBitsAt E) N)
      (memResRate (hgpDeg Δ₁ Δ₂ w₁ w₂) (1 + (Δ₁ + Δ₂) * max Δ₁ Δ₂)) := by
  have hcX : (hgpHX H₁ H₂).ColWeightLe (max Δ₁ Δ₂) :=
    colWeightLe_hgpHX (fun j ↦ (hL.col_weight₁ j).le) (fun i ↦ (hL.row_weight₂ i).le)
  have hrX : (hgpHX H₁ H₂).RowWeightLe (w₁ + w₂) := rowWeightLe_hgpHX hw₁ hw₂
  have hD1 := one_le_hgpDeg (Δ₂ := Δ₂) (w₂ := w₂) hL.pos₁ hw₁0
  have hV := one_le_clusterBound hD1 hd1
  have hV' : 1 ≤ max (max Δ₁ Δ₂) (w₁ + w₂) := le_max_of_le_right (by omega)
  obtain ⟨-, -, -, -, -, -, hpb0, hpb1, -⟩ :=
    memRates_spec (k := 1 + (Δ₁ + Δ₂) * max Δ₁ Δ₂) hD1 hV hV'
  have hK : (0 : ℝ) < extK (w₁ + w₂) L := by unfold extK; positivity
  have hKp : (extK (w₁ + w₂) L : ℝ) * p ≤
      memBitRate (hgpDeg Δ₁ Δ₂ w₁ w₂) (1 + (Δ₁ + Δ₂) * max Δ₁ Δ₂)
        ⌈(d : ℝ) * d * (Real.exp 1 * (hgpDeg Δ₁ Δ₂ w₁ w₂ : ℕ)) ^ d⌉₊
        (max (max Δ₁ Δ₂) (w₁ + w₂)) ^ (max Δ₁ Δ₂ + 1) := by
    unfold hgpMemoryThreshold memThreshold at hp
    rw [le_div_iff₀ hK] at hp
    linarith
  have hLS : IsLocalStochastic (inducedWeight w κ (stageBits (hgpHX H₁ H₂) τ)) fun _ =>
      memBitRate (hgpDeg Δ₁ Δ₂ w₁ w₂) (1 + (Δ₁ + Δ₂) * max Δ₁ Δ₂)
        ⌈(d : ℝ) * d * (Real.exp 1 * (hgpDeg Δ₁ Δ₂ w₁ w₂ : ℕ)) ^ d⌉₊
        (max (max Δ₁ Δ₂) (w₁ + w₂)) :=
    isLocalStochastic_inducedWeight hw hκ0 hκ1 (stageSpread (hgpHX H₁ H₂) τ)
      (stageBits_subset (hgpHX H₁ H₂) τ) (Nat.succ_pos (max Δ₁ Δ₂))
      (card_stageSpread_le hcX τ) (mul_nonneg (Nat.cast_nonneg _) hp0)
      (fun b => by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_stageTouch_le hrX τ b) hp0)
      hpb0 hpb1 hKp
  obtain ⟨h1, h2⟩ := (isSSFSector_hgpZ hL hw₁ hw₂ hw₁0).memory_stages hd1 hdm hLS.nonneg
    hLS.sum_eq_one (fun E k ↦ stageBitsAt E k)
    (fun k ↦ isLocalStochasticSet_stageBitsAt hLS hpb0 k) hpb0 le_rfl (fun _ ↦ 0) (fun _ ↦ ∅)
    (isLocalStochasticSet_empty hLS.sum_eq_one (memResRate_pos hD1 _).le) N
  refine ⟨h1.trans (le_of_eq ?_), h2⟩
  simp [isSupportedMod_zero_empty]

end CSSCode
