/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.SSFWitness
import FTQCLean.FT.ConstantOverheadMemoryHandoff

/-!
# Single-shot rounds of small-set-flip with witnessed residuals: a radius-free threshold

This file iterates rounds of a decoder whose residual after one round has FGL witnesses
(Fawzi–Grospellier–Leverrier, arXiv:1808.03821v1, Lemma 19 (`lem:technical lemma noisy synd`),
lines 906–926: if no connected `α₀`-subset of the faults is large, the residual is equivalent to
a reduced error every subset of which has a `c₀`-witness), and proves the probabilistic statement
of FGL's Theorem 6 (`thm:correction`, lines 562–565) and its iteration over rounds with every
threshold independent of the cluster radius `d` and of the size of the code:

* the residual region of a round is the support of a witnessed representative of the residual
  (`SmallSetFlip.witnessedSupport`), local stochastic of rate `e 2^b σ` with `ps ≤ σ ^ c`
  (`SmallSetFlip.isLocalStochasticSet_of_witness`), where `ps` is the rate of the syndrome
  errors, `b` the column weight of `H` and `c` the witness constant, whatever the rate of the
  incoming residual;
* the faults of every round (the incoming region, the new data faults and the qubits of the
  checks with a syndrome error) are then local stochastic of rate
  `√(√(e 2^b σ) + √pd) + √pq`, and the round fails (the faults are not sparse) with probability
  at most the Peierls bound `n / (e D) (2 e D q)^d / (1 - 2 e D q)` when that rate is at most
  `q ^ k` and `2 e D q < 1`.

No condition involves `d`: for fixed degrees and rates the failure probability of `T` rounds is
`T n / (e D) (2 e D q)^d / (1 - 2 e D q)`, which decays with `d`, and `d` may be taken as large as
the radius up to which the deterministic witness property holds (in FGL, `γ₀ √n`).

**Scope restriction (FGL Lemma 19 as a hypothesis):** the deterministic witness property of one
round is the hypothesis `hwit` (`SmallSetFlip.HasWitnessedRounds`). It is not derived here from
the robustness data of `CircuitMemory.IsSSFSector`, and it does not follow from them: FGL's proof
uses their Proposition 4 and Corollary 3 (lines 583–618, the bound `|E ⊕ Ê| ≤ c₀ |D ∩ σ(E ⊕ Ê)|`
on the residual at termination), which rest on the expansion of the quantum expander code beyond
the one-flip robustness `|F| + c |H (ε + F)| ≤ c |H ε|` of `IsSSFSector`. Recorded in
`docs/paper-gaps/breuckmann_eberhardt_errata.tex`, BE-17.

## Main definitions

* `SmallSetFlip.IsWitnessedMod S G Γ c Y Z`: some representative of `Z` modulo `S` has a
  `c`-witness for every subset of its support.
* `SmallSetFlip.witnessedSupport`: the support of such a representative, `∅` if there is none.
* `SmallSetFlip.HasWitnessedRounds`: the deterministic property of one round (FGL Lemma 19).
* `SmallSetFlip.witRegion`: the region left by each round.

## Main statements

* `SmallSetFlip.isSupportedMod_residual_witRegion`: the deterministic iteration.
* `SmallSetFlip.residual_rounds_witnessed`: `T` rounds from a local stochastic initial region,
  with failure at most the initial failure plus `T` Peierls bounds and the last region local
  stochastic of rate `e 2^b σ`; no hypothesis involves `d`.
-/

open Finset Matrix

namespace SmallSetFlip

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ι] [DecidableEq ρ]

/-- Some representative `Z + x`, `x ∈ S`, of `Z` has a `c`-witness for `(A, Y)` for every subset
`A` of its support (the conclusion of FGL, arXiv:1808.03821v1, Lemma 19, lines 906–908). -/
def IsWitnessedMod (S : Submodule F2 (ι → F2)) (G : SimpleGraph ι) (Γ : Finset ι → Finset ρ)
    (c : ℕ) (Y : Finset ρ) (Z : ι → F2) : Prop :=
  ∃ x ∈ S, ∀ A ⊆ F2.support (Z + x), ∃ W, IsWitness G Γ c Y A W

omit [Fintype ρ] [DecidableEq ι] in
theorem IsWitnessedMod.add_mem {S : Submodule F2 (ι → F2)} {G : SimpleGraph ι}
    {Γ : Finset ι → Finset ρ} {c : ℕ} {Y : Finset ρ} {Z x : ι → F2}
    (h : IsWitnessedMod S G Γ c Y (Z + x)) (hx : x ∈ S) : IsWitnessedMod S G Γ c Y Z := by
  obtain ⟨x', hx', hA⟩ := h
  exact ⟨x + x', S.add_mem hx hx', by rwa [← add_assoc]⟩

open Classical in
/-- The support of a witnessed representative of `Z` modulo `S`, and `∅` if there is none. -/
noncomputable def witnessedSupport (S : Submodule F2 (ι → F2)) (G : SimpleGraph ι)
    (Γ : Finset ι → Finset ρ) (c : ℕ) (Y : Finset ρ) (Z : ι → F2) : Finset ι :=
  if h : IsWitnessedMod S G Γ c Y Z then F2.support (Z + h.choose) else ∅

omit [Fintype ρ] [DecidableEq ι] in
theorem isSupportedMod_witnessedSupport {S : Submodule F2 (ι → F2)} {G : SimpleGraph ι}
    {Γ : Finset ι → Finset ρ} {c : ℕ} {Y : Finset ρ} {Z : ι → F2}
    (h : IsWitnessedMod S G Γ c Y Z) :
    IsSupportedMod S Z (witnessedSupport S G Γ c Y Z) := by
  classical
  refine ⟨h.choose, h.choose_spec.1, fun q hq ↦ ?_⟩
  rw [witnessedSupport, dite_eq_left_of_eq_true (eq_true h)]
  exact F2.mem_support.2 hq

omit [Fintype ρ] [DecidableEq ι] in
/-- Every subset of the witnessed support has a witness. -/
theorem exists_isWitness_of_subset_witnessedSupport {S : Submodule F2 (ι → F2)}
    {G : SimpleGraph ι} {Γ : Finset ι → Finset ρ} {c : ℕ} {Y : Finset ρ} {Z : ι → F2}
    {A : Finset ι} (hA : A ⊆ witnessedSupport S G Γ c Y Z) : ∃ W, IsWitness G Γ c Y A W := by
  classical
  unfold witnessedSupport at hA
  split_ifs at hA with h
  · exact h.choose_spec.2 A hA
  · rw [subset_empty.1 hA]
    exact ⟨∅, ⟨empty_subset _, fun v hv ↦ absurd hv (notMem_empty v)⟩, by simp⟩

/-- The checks with a syndrome error. -/
def errChecks (u : ρ → F2) : Finset ρ := univ.filter fun i ↦ u i ≠ 0

/-- **The deterministic witness property of one round** (FGL, arXiv:1808.03821v1, Lemma 19
(`lem:technical lemma noisy synd`), lines 906–926, with Corollary 3 and Lemma 18 behind it):
whenever the faults `Φ` are sparse (no connected set `C` of at least `d` qubits with
`|C| ≤ k |C ∩ Φ|`; FGL's `MaxConn_{α₀}(E ∪ D) ≤ γ₀ √n`), the incoming error `X` is supported in
`Φ` and every qubit of a check with a syndrome error lies in `Φ`, the residual
`X + D(H X + u)` has a witnessed representative modulo `S` for the checks with a syndrome
error, with `Γ` the checks acting on a set (FGL's `Γ_X`). -/
def HasWitnessedRounds (H : Matrix ρ ι F2) (𝓕 : Finset (ι → F2)) (S : Submodule F2 (ι → F2))
    (G : SimpleGraph ι) (k d c : ℕ) : Prop :=
  ∀ (Φ : Finset ι) (X : ι → F2) (u : ρ → F2),
    (¬ ∃ C : Finset ι, d ≤ C.card ∧ G.IsConnectedFinset C ∧ C.card ≤ k * (C ∩ Φ).card) →
    (∀ q, X q ≠ 0 → q ∈ Φ) → syndQubits H u ⊆ Φ →
    IsWitnessedMod S G (checksOn H) c (errChecks u) (X + decoder H 𝓕 (H *ᵥ X + u))

/-- The region left by each round started from `P₀`: `P₀` before the first round, and after
round `r` the witnessed support of the residual for the syndrome errors of round `r`. -/
noncomputable def witRegion (H : Matrix ρ ι F2) (𝓕 : Finset (ι → F2))
    (S : Submodule F2 (ι → F2)) (G : SimpleGraph ι) (c : ℕ) (E : ℕ → ι → F2) (u : ℕ → ρ → F2)
    (R₀ : ι → F2) (P₀ : Finset ι) : ℕ → Finset ι
  | 0 => P₀
  | r + 1 => witnessedSupport S G (checksOn H) c (errChecks (u r))
      (FTQC.MultiRound.residual (syndMap H) (decoder H 𝓕) E u R₀ (r + 1))

/-- The faults that round `r` must handle: the incoming region, the new data faults and the
qubits of the checks with a syndrome error. -/
noncomputable def witFaults (H : Matrix ρ ι F2) (𝓕 : Finset (ι → F2))
    (S : Submodule F2 (ι → F2)) (G : SimpleGraph ι) (c : ℕ) (E : ℕ → ι → F2) (u : ℕ → ρ → F2)
    (R₀ : ι → F2) (P₀ : Finset ι) (F : ℕ → Finset ι) (r : ℕ) : Finset ι :=
  witRegion H 𝓕 S G c E u R₀ P₀ r ∪ F r ∪ syndQubits H (u r)

/-- **Many rounds, deterministically.** Under `HasWitnessedRounds`, if the initial residual is
supported modulo `S` in `P₀` and the faults of every round before `T` are sparse, the residual
after `T` rounds is supported modulo `S` in the region left by the last round. -/
theorem isSupportedMod_residual_witRegion (H : Matrix ρ ι F2) (𝓕 : Finset (ι → F2))
    (S : Submodule F2 (ι → F2)) (G : SimpleGraph ι) {k d c : ℕ}
    (hwit : HasWitnessedRounds H 𝓕 S G k d c) (hS : ∀ x ∈ S, H *ᵥ x = 0)
    (E : ℕ → ι → F2) (u : ℕ → ρ → F2) (F : ℕ → Finset ι) (hE : ∀ r q, E r q ≠ 0 → q ∈ F r)
    (R₀ : ι → F2) (P₀ : Finset ι) (h₀ : IsSupportedMod S R₀ P₀) (T : ℕ)
    (hsp : ∀ r < T, ¬ ∃ C : Finset ι, d ≤ C.card ∧ G.IsConnectedFinset C ∧
      C.card ≤ k * (C ∩ witFaults H 𝓕 S G c E u R₀ P₀ F r).card) :
    IsSupportedMod S (FTQC.MultiRound.residual (syndMap H) (decoder H 𝓕) E u R₀ T)
      (witRegion H 𝓕 S G c E u R₀ P₀ T) := by
  induction T with
  | zero => exact h₀
  | succ T ih =>
    obtain ⟨x, hx, hXP⟩ := ih fun r hr ↦ hsp r (by omega)
    set X := FTQC.MultiRound.residual (syndMap H) (decoder H 𝓕) E u R₀ T with hX
    set y := X + x + E T with hy
    have hyΦ : ∀ q, y q ≠ 0 → q ∈ witFaults H 𝓕 S G c E u R₀ P₀ F T := by
      intro q hq
      by_cases hXq : (X + x) q = 0
      · rw [hy, Pi.add_apply, hXq, zero_add] at hq
        exact mem_union_left _ (mem_union_right _ (hE T q hq))
      · exact mem_union_left _ (mem_union_left _ (hXP q hXq))
    have hw := hwit _ y (u T) (hsp T (by omega)) hyΦ (fun q hq ↦ mem_union_right _ hq)
    have heq : y + decoder H 𝓕 (H *ᵥ y + u T) =
        FTQC.MultiRound.residual (syndMap H) (decoder H 𝓕) E u R₀ (T + 1) + x := by
      have hHy : H *ᵥ y = H *ᵥ (X + E T) := by
        rw [hy, add_right_comm, mulVec_add H (X + E T) x, hS x hx, add_zero]
      rw [hHy]
      change _ = X + E T + decoder H 𝓕 (H *ᵥ (X + E T) + u T) + x
      rw [hy]
      abel
    rw [heq] at hw
    exact isSupportedMod_witnessedSupport (hw.add_mem hx)

open Classical in
/-- **Single-shot rounds with witnessed residuals: a threshold independent of the radius**
(FGL, arXiv:1808.03821v1, Theorem 6 (`thm:correction`), lines 562–565, and its iteration in the
proof of Theorem 1; Gottesman `1310.2984v3`, Main Theorem 1, condition (iv), lines 139–154).
Assume the deterministic witness property `HasWitnessedRounds H 𝓕 S G k d c` (FGL Lemma 19) on
a graph `G` of degree at most `D ≥ 1`, columns of `H` of weight at most `b`, and, with no
independence between rounds or between the kinds of faults assumed,

* data faults `F r` of local stochastic rate `pd`, qubits of the checks with a syndrome error of
  rate `pq`, and checks with a syndrome error of rate `ps ≤ σ ^ c`, `σ ≥ 0`;
* `2 e D 2^b σ ≤ 1`, `√(√(e 2^b σ) + √pd) + √pq ≤ q ^ k` and `2 e D q < 1`;
* an initial residual supported modulo `S` (outside an event) in a region `P₀` of rate
  `e 2^b σ`.

Then after `T` rounds the residual fails to be supported modulo `S` in the last region with
probability at most the initial failure probability plus `T n / (e D) (2 e D q)^d / (1 - 2 e D q)`,
and the last region is local stochastic of rate `e 2^b σ`. No hypothesis involves `d`.

**Scope restriction (FGL Lemma 19 as a hypothesis):** see the module docstring. -/
theorem residual_rounds_witnessed (H : Matrix ρ ι F2) (𝓕 : Finset (ι → F2))
    (S : Submodule F2 (ι → F2)) (G : SimpleGraph ι) [DecidableRel G.Adj] {k d c b D : ℕ}
    (hwit : HasWitnessedRounds H 𝓕 S G k d c) (hS : ∀ x ∈ S, H *ᵥ x = 0)
    (hcol : ∀ q, hammingNorm (fun i ↦ H i q) ≤ b) (hk : 1 ≤ k) (hd1 : 1 ≤ d)
    (hD : ∀ v, (G.neighborFinset v).card ≤ D) (hD1 : 1 ≤ D)
    {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (E : Ω → ℕ → ι → F2) (u : Ω → ℕ → ρ → F2) (F : Ω → ℕ → Finset ι)
    (hE : ∀ ω r q, E ω r q ≠ 0 → q ∈ F ω r) (R₀ : Ω → ι → F2) (P₀ : Ω → Finset ι)
    {pd pq ps σ q : ℝ} (hpd : 0 ≤ pd) (hpq0 : 0 ≤ pq) (hps0 : 0 ≤ ps) (hσ0 : 0 ≤ σ)
    (hF : ∀ r, IsLocalStochasticSet w (fun ω ↦ F ω r) pd)
    (hQ : ∀ r, IsLocalStochasticSet w (fun ω ↦ syndQubits H (u ω r)) pq)
    (hY : ∀ r, IsLocalStochasticSet w (fun ω ↦ errChecks (u ω r)) ps) (hps : ps ≤ σ ^ c)
    (hσ : 2 * Real.exp 1 * D * (2 ^ b * σ) ≤ 1) (hq0 : 0 ≤ q)
    (hpq : Real.sqrt (Real.sqrt (Real.exp 1 * (2 ^ b * σ)) + Real.sqrt pd) + Real.sqrt pq ≤
      q ^ k)
    (hr : 2 * Real.exp 1 * (D : ℝ) * q < 1)
    (hP₀ : IsLocalStochasticSet w P₀ (Real.exp 1 * (2 ^ b * σ))) (T : ℕ) :
    ∑ ω with ¬ IsSupportedMod S
        (FTQC.MultiRound.residual (syndMap H) (decoder H 𝓕) (E ω) (u ω) (R₀ ω) T)
        (witRegion H 𝓕 S G c (E ω) (u ω) (R₀ ω) (P₀ ω) T), w ω ≤
      ∑ ω with ¬ IsSupportedMod S (R₀ ω) (P₀ ω), w ω +
        T * ((Fintype.card ι : ℝ) / (Real.exp 1 * (D : ℝ)) *
          (2 * Real.exp 1 * (D : ℝ) * q) ^ d / (1 - 2 * Real.exp 1 * (D : ℝ) * q)) ∧
    IsLocalStochasticSet w (fun ω ↦ witRegion H 𝓕 S G c (E ω) (u ω) (R₀ ω) (P₀ ω) T)
      (Real.exp 1 * (2 ^ b * σ)) := by
  set a := Real.exp 1 * (2 ^ b * σ) with ha
  have ha0 : 0 ≤ a := by positivity
  have hN : ∀ r, IsLocalStochasticSet w
      (fun ω ↦ witRegion H 𝓕 S G c (E ω) (u ω) (R₀ ω) (P₀ ω) r) a := by
    intro r
    cases r with
    | zero => exact hP₀
    | succ r =>
      exact isLocalStochasticSet_of_witness hw0 G hD hD1 (hY r) hps0 hσ0 hps (checksOn H)
        (fun W ↦ card_exists_ne_zero_le H hcol W) hσ _
        fun ω A hA ↦ exists_isWitness_of_subset_witnessedSupport hA
  refine ⟨?_, hN T⟩
  set ε := (Fintype.card ι : ℝ) / (Real.exp 1 * (D : ℝ)) * (2 * Real.exp 1 * (D : ℝ) * q) ^ d /
    (1 - 2 * Real.exp 1 * (D : ℝ) * q) with hε
  set bad : ℕ → Finset Ω := fun r ↦ univ.filter fun ω ↦ ∃ C : Finset ι, d ≤ C.card ∧
    G.IsConnectedFinset C ∧
      C.card ≤ k * (C ∩ witFaults H 𝓕 S G c (E ω) (u ω) (R₀ ω) (P₀ ω) (F ω) r).card
  have hbad : ∀ r, ∑ ω ∈ bad r, w ω ≤ ε := by
    intro r
    have hΦ : IsLocalStochasticSet w
        (fun ω ↦ witFaults H 𝓕 S G c (E ω) (u ω) (R₀ ω) (P₀ ω) (F ω) r)
        (Real.sqrt (Real.sqrt a + Real.sqrt pd) + Real.sqrt pq) :=
      ((hN r).union hw0 ha0 hpd (hF r)).union hw0 (by positivity) hpq0 (hQ r)
    exact hΦ.sum_not_sparse_le hw0 hw1 G hk hD hD1 hd1 hq0 hpq hr
  set init : Finset Ω := univ.filter fun ω ↦ ¬ IsSupportedMod S (R₀ ω) (P₀ ω) with hinit
  have hsub : (univ.filter fun ω ↦ ¬ IsSupportedMod S
      (FTQC.MultiRound.residual (syndMap H) (decoder H 𝓕) (E ω) (u ω) (R₀ ω) T)
      (witRegion H 𝓕 S G c (E ω) (u ω) (R₀ ω) (P₀ ω) T)) ⊆ init ∪ (range T).biUnion bad := by
    intro ω hω
    by_contra hn
    rw [mem_union, not_or] at hn
    have h₀ : IsSupportedMod S (R₀ ω) (P₀ ω) := by
      by_contra h
      exact hn.1 (mem_filter.2 ⟨mem_univ _, h⟩)
    refine (mem_filter.1 hω).2 (isSupportedMod_residual_witRegion H 𝓕 S G hwit hS (E ω) (u ω)
      (F ω) (hE ω) (R₀ ω) (P₀ ω) h₀ T fun r hr hC ↦ hn.2 ?_)
    exact mem_biUnion.2 ⟨r, mem_range.2 hr, mem_filter.2 ⟨mem_univ _, hC⟩⟩
  calc _ ≤ ∑ ω ∈ init ∪ (range T).biUnion bad, w ω :=
        sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ ↦ hw0 ω
    _ ≤ ∑ ω ∈ init, w ω + ∑ ω ∈ (range T).biUnion bad, w ω := sum_union_le_of_nonneg hw0 _ _
    _ ≤ ∑ ω ∈ init, w ω + ∑ r ∈ range T, ∑ ω ∈ bad r, w ω :=
        add_le_add le_rfl (sum_biUnion_le_sum_of_nonneg _ _ _ hw0)
    _ ≤ ∑ ω ∈ init, w ω + ∑ _r ∈ range T, ε := add_le_add le_rfl (sum_le_sum fun r _ ↦ hbad r)
    _ = ∑ ω ∈ init, w ω + T * ε := by rw [sum_const, card_range, nsmul_eq_mul]

end SmallSetFlip
