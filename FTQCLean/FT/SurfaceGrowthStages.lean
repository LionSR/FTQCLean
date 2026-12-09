/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceFrameWitness

/-!
# Multi-stage growth of an injected magic state

§17.3.4 (magic state injection; Protocol 17.7, steps 1–2) grows a small magic patch by
several merges with fixed-state patches: "the merge procedure itself will have a logical error
rate determined by the size of the small patch, but once the patch is grown by a merge, the
logical error rate is much lower ... The overall logical error rate is therefore just a constant
times the physical error rate." `SurfaceComputation.witnessed_injection` assumes the semantic
hypothesis `hbad` for all stages; `FTQCLean.FT.SurfaceInjectionSoundness` proves it for one
merge. This file proves it for `K` stages and derives the `O(p)` bound uniformly in `K`.

## Main results

* `SurfaceComputation.Growth`: a growth protocol; stage `k` is the fault-tolerant merge
  `mergeStepFT` of a data patch of size `m k` with a `|+̄⟩` patch over `T k + 1` noisy rounds,
  with its own fault set, transcript, bridge word, measured final syndrome and spacetime frame
  decoder. `Growth.op`: the operator of the first `k` stages, each followed by `transfer`.
* `SurfaceComputation.transfer`, `transfer_grownState`: the logical transfer from the grown
  two-patch basis after outcome `b` to the input of the next stage, carrying the grown magic
  state to `growthInput (m (k + 1)) α β / √2`.
* `Growth.op_growthInput`: if no stage fails, the stages map the intended input to a scalar
  multiple of the intended input of size `m k`. Because each stage decodes its own outgoing
  frame, **no frame is left between stages**, so a later stage is charged only for its own
  faults.
* `Growth.bad_imp`: **`hbad` for `K` stages**: a bad run has a faulty encoding location or a
  stage with `mergeZZFails` or `FrameFails`.
* `SurfaceComputation.witnessed_growth`: the finite-family variant of `witnessed_injection`
  (hypotheses only for `k < K`): weight `(N₀ + 6 V (2 e · 10)² / (e · 10)) p`, uniformly in `K`.
  `isFactorySlot_growth`: the result is a level-`0` factory slot.
* `growth_error_le_of_lt`: `SurfaceGateSet.growth_error_le` for finitely many stages.
* `linearGrowth_hyps`: the hypotheses are satisfiable for every `K`: stage `k` on patches of size
  `k + 1` over `k + 2` rounds has distance `k + 2` and at most `324 · 2^k` locations.

## Restrictions

The `Seam` geometry merges two patches of the **same** size. The growth from one stage size to
the next (the book keeps the merged rectangular patch and merges again with larger patches) is
the noiseless logical map `transfer`: an ideal re-encoding, not a noisy lattice-surgery gadget,
and its locations are not charged. A merge of unequal patches (a rectangular patch with a
square one), which would make the transfer physical, is not modelled. The noise in each stage is
the `X`-error model of `LatticeSurgery.Seam.Time`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.3.4 ("Gates via Lattice Surgery", Protocol 17.7 steps 1–2), §17.3.3.
-/

open Finset Matrix

namespace SurfaceComputation

open LatticeSurgery LatticeSurgery.Seam LatticeSurgery.Seam.Noise LatticeSurgery.Seam.Time
  LatticeSurgery.Seam.Time.Detector
open LatticeSurgery.Seam.Persistent (shift)

/-! ### The logical transfer between stages -/

section Transfer

/-- The input of a growth stage on patches of size `m` in the logical basis: `|ā⟩` on the data
patch and `|+̄⟩` on the ancilla patch. -/
noncomputable def stageKet (m : ℕ) (a : F2) : Early.Word m → ℂ :=
  tensorSum ((dataBlock m).ket a) (ancBlock m).ketPlus

theorem growthInput_eq_stageKet (m : ℕ) (α β : ℂ) :
    growthInput m α β = α • stageKet m 0 + β • stageKet m 1 := by
  rw [growthInput, stageKet, stageKet, tensorSum_add_left, tensorSum_smul_left,
    tensorSum_smul_left]

/-- **The logical transfer** from the two patches of size `m` after a growth merge with outcome
`b` to the input of the next stage on patches of size `m'`: the partial isometry
`|ā⟩' ↦ |ā⟩_D ⊗ |+̄⟩_A` on the grown logical basis `zzGrownKet` (and zero on its orthogonal
complement). It is a noiseless logical re-encoding: it stands for the growth of the merged
rectangular patch into the next square patch, which the `Seam` geometry does not model. -/
noncomputable def transfer (m m' : ℕ) (b : F2) : Matrix (Early.Word m') (Early.Word m) ℂ :=
  vecMulVec (stageKet m' 0) (star (zzGrownKet (dataBlock m) (ancBlock m) b 0)) +
    vecMulVec (stageKet m' 1) (star (zzGrownKet (dataBlock m) (ancBlock m) b 1))

private theorem vecMulVec_mulVec' {α β : Type*} [Fintype β] (u : α → ℂ) (v z : β → ℂ) :
    vecMulVec u v *ᵥ z = (v ⬝ᵥ z) • u := by
  funext i
  simp only [Matrix.mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem star_zzGrownKet_dotProduct (m : ℕ) (b a a' : F2) :
    star (zzGrownKet (dataBlock m) (ancBlock m) b a) ⬝ᵥ
      zzGrownKet (dataBlock m) (ancBlock m) b a' = if a = a' then 1 else 0 := by
  rw [zzGrownKet, zzGrownKet, star_tensorSum_dotProduct, LogicalBlock.star_ket_dotProduct,
    LogicalBlock.star_ket_dotProduct]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one a' with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;> simp [show (1 : F2) + 1 = 0 from rfl]

theorem transfer_mulVec_zzGrownKet (m m' : ℕ) (b a : F2) :
    transfer m m' b *ᵥ zzGrownKet (dataBlock m) (ancBlock m) b a = stageKet m' a := by
  rw [transfer, Matrix.add_mulVec, vecMulVec_mulVec', vecMulVec_mulVec',
    star_zzGrownKet_dotProduct, star_zzGrownKet_dotProduct]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> simp

/-- **The transfer carries the grown magic state to the next input**: whatever the merge
outcome `b`, the grown state `(α |0̄⟩' + β |1̄⟩') / √2` goes to `growthInput m' α β / √2`. -/
theorem transfer_grownState (m m' : ℕ) (α β : ℂ) (b : F2) :
    transfer m m' b *ᵥ grownState m α β b = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • growthInput m' α β := by
  rw [grownState, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    transfer_mulVec_zzGrownKet, transfer_mulVec_zzGrownKet, growthInput_eq_stageKet]

/-- The noiseless growth merge maps the intended input to the grown state. -/
theorem parityProj_growthInput (m : ℕ) (α β : ℂ) (b : F2) :
    Split.parityProj m b *ᵥ growthInput m α β = grownState m α β b := by
  rw [Split.parityProj, growthInput, zz_grow]
  rfl

end Transfer

/-! ### Growth by several fault-tolerant merges -/

variable {Ω Loc : Type*} {path : Ω → Finset Loc}

/-- **A growth protocol by several merges.** Stage `k` merges a data patch of size `m k`
(distance `m k + 1`) with a `|+̄⟩` patch of the same size over `T k + 1` noisy rounds, splits,
and decodes its outgoing frame with the spacetime decoder `dec k` (`mergeStepFT`); its fault set
on run `ω` is `loc k ω`, its transcript `o k ω`, its bridge word `t k ω` and the measured final
syndrome `w k ω`. Between stages the logical state is transferred to the next size
(`transfer`). -/
structure Growth (Ω : Type*) where
  /-- The patch size of each stage. -/
  m : ℕ → ℕ
  /-- The number of noisy rounds of each stage, minus one. -/
  T : ℕ → ℕ
  /-- The decoder of the outgoing frame of each stage. -/
  dec : (k : ℕ) → Decoder (outProblem (m k) (T k))
  /-- The faulty locations of each stage. -/
  loc : (k : ℕ) → Ω → Finset (Slot (m k) (T k))
  /-- The transcript of each stage. -/
  o : (k : ℕ) → Ω → Tape (m k) (T k)
  /-- The bridge readout of each stage. -/
  t : (k : ℕ) → Ω → Fin (m k) → F2
  /-- The final syndrome of each stage. -/
  w : (k : ℕ) → Ω → Early.OldWord (m k)

namespace Growth

variable (alg : Selection) (G : Growth Ω)

/-- Stage `k` of the growth: the fault-tolerant merge with frame decoding. -/
noncomputable def stage (k : ℕ) : Step Ω (Early.Word (G.m k)) (incoming (G.m k)).codeSpace :=
  mergeStepFT alg (G.dec k) (G.loc k) (G.o k) (G.t k) (G.w k)

/-- The operator applied by the first `k` stages and transfers on run `ω`. -/
noncomputable def op : (k : ℕ) → Ω → Matrix (Early.Word (G.m k)) (Early.Word (G.m 0)) ℂ
  | 0, _ => 1
  | k + 1, ω => transfer (G.m k) (G.m (k + 1)) (alg.label (G.o k ω)) *
      ((G.stage alg k).op ω * op k ω)

/-- **Stages that do not fail grow the magic state.** If none of the first `k` stages fails, the
first `k` stages map the intended input on size `m 0` to a scalar multiple of the intended input
on size `m k`; between stages there is no residual frame. -/
theorem op_growthInput (α β : ℂ) (ω : Ω) :
    ∀ k, (∀ j < k, ¬ (G.stage alg j).fails ω) →
      ∃ c : ℂ, G.op alg k ω *ᵥ growthInput (G.m 0) α β = c • growthInput (G.m k) α β
  | 0, _ => ⟨1, by simp [op]⟩
  | k + 1, h => by
    obtain ⟨c, hc⟩ := op_growthInput α β ω k fun j hj => h j (by omega)
    obtain ⟨κ, hκ⟩ := (G.stage alg k).law ω (h k (by omega)) trivial
    have hstage := hκ _ (growthInput_mem (G.m k) α β)
    have hideal : (G.stage alg k).ideal ω = Split.parityProj (G.m k) (alg.label (G.o k ω)) := rfl
    rw [hideal, parityProj_growthInput] at hstage
    refine ⟨c * κ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹, ?_⟩
    rw [op, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hc, Matrix.mulVec_smul,
      Matrix.mulVec_smul, hstage, Matrix.mulVec_smul, transfer_grownState, smul_smul, smul_smul]

open scoped Classical in
/-- **A bad growth run**: after `K` stages the output on the input prepared by the encoding
circuit is not a scalar multiple of the intended grown input `growthInput (m K) α β` (the magic
state on a data patch of size `m K` and a fresh `|+̄⟩` patch). -/
def Bad (K : ℕ) (input : Ω → Early.Word (G.m 0) → ℂ) (α β : ℂ) (ω : Ω) : Prop :=
  ¬ ∃ c : ℂ, G.op alg K ω *ᵥ input ω = c • growthInput (G.m K) α β

/-- **The hypothesis `hbad` for a multi-stage growth, proved.** If the encoding circuit on the
locations `Renc` prepares the intended input whenever none of its locations is faulty, then a
bad run has a faulty encoding location or a failed stage: a merge decoding the wrong parity
(`mergeZZFails`) or a wrong outgoing frame (`FrameFails`). -/
theorem bad_imp (K : ℕ) (input : Ω → Early.Word (G.m 0) → ℂ) (α β : ℂ) (Renc : Finset Loc)
    (henc : ∀ ω, (∀ l ∈ Renc, l ∉ path ω) → input ω = growthInput (G.m 0) α β) (ω : Ω)
    (hbad : G.Bad alg K input α β ω) :
    (∃ l ∈ Renc, l ∈ path ω) ∨ ∃ k ∈ range K, mergeZZFails alg (G.loc k) ω ∨
      FrameFails (G.dec k) (F2.indicator (G.loc k ω)) := by
  by_contra hno
  push Not at hno
  obtain ⟨hclean, hstages⟩ := hno
  apply hbad
  rw [henc ω hclean]
  exact G.op_growthInput alg α β ω K fun j hj hf => by
    rcases hf with hf | hf
    · exact (hstages j (mem_range.mpr hj)).1 hf
    · exact (hstages j (mem_range.mpr hj)).2 hf

end Growth

/-- `SurfaceGateSet.growth_error_le` with hypotheses only on the stages `k < K`. -/
theorem growth_error_le_of_lt (K : ℕ) {N₀ V p : ℝ} (q vol : ℕ → ℝ) (d : ℕ → ℕ) (hp : 0 ≤ p)
    (hV0 : 0 ≤ V) (hr : 2 * Real.exp 1 * 10 * Real.sqrt p ≤ 1 / 4)
    (hV : ∀ k < K, vol k ≤ V * 2 ^ k) (hd : ∀ k < K, k + 2 ≤ d k)
    (hq : ∀ k < K, q k ≤ vol k / (Real.exp 1 * 10) * (2 * Real.exp 1 * 10 * Real.sqrt p) ^ d k /
      (1 - 2 * Real.exp 1 * 10 * Real.sqrt p)) :
    N₀ * p + ∑ k ∈ range K, q k ≤
      (N₀ + 3 * V * (2 * Real.exp 1 * 10) ^ 2 / (Real.exp 1 * 10)) * p := by
  have h := SurfaceGateSet.growth_error_le K (N₀ := N₀) (fun k => if k < K then q k else 0)
    (fun k => if k < K then vol k else 0) (fun k => if k < K then d k else k + 2) hp hV0 hr
    (fun k => by
      split_ifs with hk
      · exact hV k hk
      · positivity)
    (fun k => by
      split_ifs with hk
      · exact hd k hk
      · exact le_rfl)
    (fun k => by
      split_ifs with hk
      · exact hq k hk
      · simp)
  have hs : ∑ k ∈ range K, (if k < K then q k else 0) = ∑ k ∈ range K, q k :=
    sum_congr rfl fun k hk => by simp [mem_range.mp hk]
  rwa [hs] at h

/-- **A magic state grown by `K` fault-tolerant merges is bad with weight `O(p)`, uniformly in
`K`** (§17.3.4, Protocol 17.7, steps 1-2). The encoding is on `Renc` (`#Renc ≤ N₀`); stage
`k < K` has at most `V 2^k` locations, distance at least `k + 2`, and a cluster-halving frame
decoder (e.g. minimum weight). Then a bad run is witnessed with weight
`(N₀ + 6 V (2 e · 10)² / (e · 10)) p`. Only the stages `k < K` enter. -/
theorem witnessed_growth [DecidableEq Loc] (alg : Selection) (G : Growth Ω) (K : ℕ)
    (hdec : ∀ k < K, (G.dec k).IsClusterHalving) (emb : (k : ℕ) → Slot (G.m k) (G.T k) ↪ Loc)
    {p : ℝ} (hp : 0 ≤ p) (hr : 2 * Real.exp 1 * 10 * Real.sqrt p ≤ 1 / 4)
    (hloc : ∀ k < K, ∀ ω, (G.loc k ω).map (emb k) ⊆ path ω) {V : ℝ} (hV0 : 0 ≤ V)
    (hcard : ∀ k < K, (Fintype.card (Slot (G.m k) (G.T k)) : ℝ) ≤ V * 2 ^ k)
    (hd : ∀ k < K, k + 2 ≤ distance (G.m k) (G.T k)) (Renc : Finset Loc) {N₀ : ℝ}
    (hN₀ : (#Renc : ℝ) ≤ N₀) (input : Ω → Early.Word (G.m 0) → ℂ) (α β : ℂ)
    (henc : ∀ ω, (∀ l ∈ Renc, l ∉ path ω) → input ω = growthInput (G.m 0) α β) :
    Witnessed path (fun _ => p) (Renc ∪ (range K).biUnion fun k => univ.map (emb k))
      (G.Bad alg K input α β)
      ((N₀ + 6 * V * (2 * Real.exp 1 * 10) ^ 2 / (Real.exp 1 * 10)) * p) := by
  have hr' : 2 * Real.exp 1 * 10 * Real.sqrt p < 1 := by linarith
  have h1 : Witnessed path (fun _ => p) Renc (fun ω => ∃ l ∈ Renc, l ∈ path ω) (∑ _l ∈ Renc, p) :=
    Witnessed.ofAnyFault Renc fun _ h => h
  have h2 := Witnessed.biUnion (fun _ => hp) (range K) fun k hk =>
    witnessed_mergeStepFT (path := path) alg (G.dec k) (hdec k (mem_range.mp hk)) (emb k) hp hr'
      (G.loc k) (hloc k (mem_range.mp hk)) (G.o k) (G.t k) (G.w k)
  refine (h1.or (fun _ => hp) h2).mono subset_rfl
    (fun ω h => G.bad_imp alg K input α β Renc henc ω h) ?_
  rw [sum_const, nsmul_eq_mul, sum_add_distrib]
  have hm (k : ℕ) (hk : k < K) : k + 2 ≤ G.m k + 1 := by
    have := hd k hk
    unfold distance at this
    omega
  have ha := growth_error_le_of_lt K (N₀ := N₀)
    (fun k => clusterBound (Fintype.card (Slot (G.m k) (G.T k))) 10 (distance (G.m k) (G.T k)) p)
    (fun k => (Fintype.card (Slot (G.m k) (G.T k)) : ℝ)) (fun k => distance (G.m k) (G.T k)) hp
    hV0 hr hcard hd fun k _ => by simp only [clusterBound, Nat.cast_ofNat]; exact le_rfl
  have hb := growth_error_le_of_lt K (N₀ := 0)
    (fun k => clusterBound (Fintype.card (Slot (G.m k) (G.T k))) 10 (G.m k + 1) p)
    (fun k => (Fintype.card (Slot (G.m k) (G.T k)) : ℝ)) (fun k => G.m k + 1) hp hV0 hr hcard hm
    fun k _ => by simp only [clusterBound, Nat.cast_ofNat]; exact le_rfl
  have : (#Renc : ℝ) * p ≤ N₀ * p := mul_le_mul_of_nonneg_right hN₀ hp
  have e : (N₀ + 6 * V * (2 * Real.exp 1 * 10) ^ 2 / (Real.exp 1 * 10)) * p =
      (N₀ + 3 * V * (2 * Real.exp 1 * 10) ^ 2 / (Real.exp 1 * 10)) * p +
        (0 + 3 * V * (2 * Real.exp 1 * 10) ^ 2 / (Real.exp 1 * 10)) * p := by ring
  rw [e]
  linarith

/-- The outcome of a growth slot: bad on the bad runs, good otherwise. -/
noncomputable def Growth.outcome (alg : Selection) (G : Growth Ω) (K : ℕ)
    (input : Ω → Early.Word (G.m 0) → ℂ) (α β : ℂ) (ω : Ω) : Distillation.Outcome := by
  classical
  exact if G.Bad alg K input α β ω then .bad else .good

/-- **The multi-stage grown magic state is a level-`0` factory slot** with injection weight
`(N₀ + 6 V (2 e · 10)² / (e · 10)) p`, for any distillation code. -/
theorem isFactorySlot_growth [DecidableEq Loc] (alg : Selection) (G : Growth Ω) (K : ℕ)
    (hdec : ∀ k < K, (G.dec k).IsClusterHalving) (emb : (k : ℕ) → Slot (G.m k) (G.T k) ↪ Loc)
    {p : ℝ} (hp : 0 ≤ p) (hr : 2 * Real.exp 1 * 10 * Real.sqrt p ≤ 1 / 4)
    (hloc : ∀ k < K, ∀ ω, (G.loc k ω).map (emb k) ⊆ path ω) {V : ℝ} (hV0 : 0 ≤ V)
    (hcard : ∀ k < K, (Fintype.card (Slot (G.m k) (G.T k)) : ℝ) ≤ V * 2 ^ k)
    (hd : ∀ k < K, k + 2 ≤ distance (G.m k) (G.T k)) (Renc : Finset Loc) {N₀ : ℝ}
    (hN₀ : (#Renc : ℝ) ≤ N₀) (input : Ω → Early.Word (G.m 0) → ℂ) (α β : ℂ)
    (henc : ∀ ω, (∀ l ∈ Renc, l ∉ path ω) → input ω = growthInput (G.m 0) α β)
    {ι : Type} [Fintype ι] (C : CSSCode ι) (K' : ℕ) (δ : ℝ) :
    IsFactorySlot path (fun _ => p) C K'
      ((N₀ + 6 * V * (2 * Real.exp 1 * 10) ^ 2 / (Real.exp 1 * 10)) * p) δ 0
      (Renc ∪ (range K).biUnion fun k => univ.map (emb k))
      (G.outcome alg K input α β) := by
  classical
  refine IsFactorySlot.leaf (fun ω => ?_) ?_
  · unfold Growth.outcome
    split_ifs <;> decide
  · refine (witnessed_growth alg G K hdec emb hp hr hloc hV0 hcard hd Renc hN₀ input α β
      henc).mono subset_rfl (fun ω h => ?_) le_rfl
    unfold Growth.outcome at h
    split_ifs at h with hb
    exact hb

/-! ### The hypotheses are satisfiable -/

theorem cube_le_pow : ∀ k : ℕ, (k + 2) ^ 3 ≤ 27 * 2 ^ k
  | 0 => by norm_num
  | 1 => by norm_num
  | 2 => by norm_num
  | k + 3 => by
    have ih := cube_le_pow (k + 2)
    have h : (k + 3 + 2) ^ 3 ≤ 2 * (k + 2 + 2) ^ 3 := by ring_nf; nlinarith [Nat.zero_le k]
    calc (k + 3 + 2) ^ 3 ≤ 2 * (k + 2 + 2) ^ 3 := h
      _ ≤ 2 * (27 * 2 ^ (k + 2)) := Nat.mul_le_mul_left 2 ih
      _ = 27 * 2 ^ (k + 3) := by ring

/-- **Linear growth satisfies the hypotheses of `witnessed_growth`** with `V = 324`: stage `k`
merges patches of size `k + 1` (distance `k + 2`) over `k + 2` noisy rounds, has at most
`324 · 2^k` fault locations and distance `k + 2`; its minimum-weight frame decoder is
cluster-halving (`outProblem_minWeight_clusterHalving`). -/
theorem linearGrowth_hyps (k : ℕ) :
    (Fintype.card (Slot (k + 1) (k + 1)) : ℝ) ≤ 324 * 2 ^ k ∧
      k + 2 ≤ distance (k + 1) (k + 1) := by
  obtain ⟨hdist, hcard⟩ := mergeZZ_card_le (k + 2) (by omega)
  refine ⟨hcard.trans ?_, hdist.ge⟩
  have h := cube_le_pow k
  have h' : ((k + 2 : ℕ) : ℝ) ^ 3 ≤ 27 * 2 ^ k := by exact_mod_cast h
  push_cast at h' ⊢
  linarith

end SurfaceComputation
