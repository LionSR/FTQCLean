/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceGrowthMerge
import FTQCLean.FT.SurfaceGrowthStages

/-!
# A magic patch grown by noisy merges has error `O(p)`

§17.3.4, after Protocol 17.7's description of growth: "The merge procedure itself will have a
logical error rate determined by the size of the small patch, but once the patch is grown by a
merge, the logical error rate is much lower, exponentially small in the size of the current
patch. The overall logical error rate is therefore just a constant times the physical error
rate." `FTQCLean.FT.SurfaceGrowthStages` proved this with the growth between stage sizes as an
ideal noiseless re-encoding (`SurfaceComputation.transfer`) and `X` errors only. Here **every
step is noisy**, with `X` and `Z` faults: each stage is the pair of noisy merges of
`FTQCLean.FT.SurfaceGrowthMerge`.

## Main results

* `SurfaceGrowth.NoisyGrowth`: stages `k = 0, 1, …` growing the `m k × m k` patch to
  `m (k + 1) × m (k + 1)`. `NoisyGrowth.op`, `NoisyGrowth.ideal`: the operator and the ideal
  operation of the first `K` stages; `op_law`: stages that do not fail implement the ideal
  operation; `ideal_magic`: the ideal operation carries the magic state of the first patch to a
  nonzero multiple of the magic state of the last.
* `NoisyGrowth.Bad`, **`NoisyGrowth.bad_imp`**: a run whose output is not a multiple of the
  encoded magic state `α |0̄⟩ + β |1̄⟩` of the grown patch has a faulty encoding location or a
  stage one of whose four decoders fails.
* `growth_sum_le`: the geometric sum of the stage bounds for any degree `Δ`.
* **`NoisyGrowth.witnessed`**: if stage `k` has `≤ V 2^k` locations and starts from size
  `m k ≥ k + 1`, a bad run is witnessed with weight `(N₀ + 3 V (2 e · 20)² / (e · 20)) p`,
  independent of the number of stages; `NoisyGrowth.isFactorySlot`: the grown state is a
  level-`0` factory slot.
* **`linear_witnessed`**: for linear growth (`NoisyGrowth.linear`: sizes `k + 1`, `k + 2` noisy
  rounds per merge; `vol_linear`: `≤ 384 · 2^k` locations per stage) from a distance-`2` patch to
  distance `K + 2`, the weight is `(N₀ + 1152 (2 e · 20)² / (e · 20)) p` for every `K`: **the
  grown magic state has error `O(p)`, independent of the final distance**. `Stage.minWeight`:
  stages with minimum-weight decoders exist for any faults and reports, so the hypotheses are
  satisfiable.

## Restrictions

Phenomenological noise with a perfect readout at the end of each merge (the library's
convention, `FrameDem`). The encoding of the small patch is an arbitrary circuit on `Renc`,
correct when none of its locations is faulty (`henc`). A run is good when its output is a
multiple of the intended state; a branch whose Kraus operator vanishes is good (it has
probability zero). The grown patch is the input of distillation (`isFactorySlot`); feeding it
through the register gadgets of `SurfaceComputation.universal_surgery_threshold` as a
`SurgeryOp` is not done here.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.3.4 ("Magic State Injection", Protocol 17.7 steps 1–2), §17.3.5.
-/

open Finset Matrix
open LatticeSurgery.Seam.Persistent (shift)

namespace SurfaceGrowth

open CodeGrowth SurfaceComputation

/-! ### Growth by noisy stages -/

/-- **A growth protocol in which every step is noisy.** Stage `k` grows the `m k × m k` patch
to the `m (k + 1) × m (k + 1)` patch by two noisy merges with fresh qubits (`Stage`), over
`T k + 1` noisy rounds each. -/
structure NoisyGrowth (Ω : Type*) where
  /-- The patch size before each stage. -/
  m : ℕ → ℕ
  mono : ∀ k, m k ≤ m (k + 1)
  /-- The number of noisy rounds of each merge of each stage, minus one. -/
  T : ℕ → ℕ
  /-- The stages. -/
  stage : (k : ℕ) → Stage Ω (m k) (m (k + 1)) (T k) (mono k)

namespace NoisyGrowth

variable {Ω : Type*} (G : NoisyGrowth Ω)

/-- The operator applied by the first `K` stages on run `ω`. -/
noncomputable def op : (K : ℕ) → Ω → Matrix (RQ (G.m K) (G.m K) → F2) (RQ (G.m 0) (G.m 0) → F2) ℂ
  | 0, _ => 1
  | K + 1, ω => (G.stage K).gadget.op ω * op K ω

/-- The ideal operation of the first `K` stages. -/
noncomputable def ideal : (K : ℕ) → Matrix (RQ (G.m K) (G.m K) → F2) (RQ (G.m 0) (G.m 0) → F2) ℂ
  | 0 => 1
  | K + 1 => (G.stage K).gadget.ideal * ideal K

theorem ideal_maps : ∀ (K : ℕ), ∀ ψ ∈ (rect (G.m 0) (G.m 0)).space,
    G.ideal K *ᵥ ψ ∈ (rect (G.m K) (G.m K)).space
  | 0, ψ, hψ => by simpa [ideal] using hψ
  | K + 1, ψ, hψ => by
    rw [ideal, ← Matrix.mulVec_mulVec]
    exact (G.stage K).gadget.maps _ (ideal_maps K ψ hψ)

/-- **Stages that do not fail implement the ideal growth.** -/
theorem op_law (ω : Ω) : ∀ K, (∀ k < K, ¬ (G.stage k).gadget.fails ω) →
    ∃ κ : ℂ, ∀ ψ ∈ (rect (G.m 0) (G.m 0)).space, G.op K ω *ᵥ ψ = κ • (G.ideal K *ᵥ ψ)
  | 0, _ => ⟨1, fun ψ _ => by simp [op, ideal]⟩
  | K + 1, h => by
    obtain ⟨κ₁, h₁⟩ := op_law ω K fun k hk => h k (by omega)
    obtain ⟨κ₂, h₂⟩ := (G.stage K).gadget.law ω (h K (by omega))
    refine ⟨κ₁ * κ₂, fun ψ hψ => ?_⟩
    rw [op, ideal, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h₁ ψ hψ, Matrix.mulVec_smul,
      h₂ _ (G.ideal_maps K ψ hψ), smul_smul]

/-- **The ideal growth carries the magic state to the magic state of the grown patch**, up to a
nonzero scalar. -/
theorem ideal_magic (α β : ℂ) : ∀ K, ∃ l : ℂ, l ≠ 0 ∧
    G.ideal K *ᵥ (rect (G.m 0) (G.m 0)).magic α β = l • (rect (G.m K) (G.m K)).magic α β
  | 0 => ⟨1, one_ne_zero, by simp [ideal]⟩
  | K + 1 => by
    obtain ⟨l₁, hl₁, h₁⟩ := ideal_magic α β K
    obtain ⟨l₂, hl₂, h₂⟩ := (G.stage K).ideal_magic α β
    refine ⟨l₁ * l₂, mul_ne_zero hl₁ hl₂, ?_⟩
    rw [ideal, ← Matrix.mulVec_mulVec, h₁, Matrix.mulVec_smul, h₂, smul_smul]

open scoped Classical in
/-- **A bad growth run**: after `K` stages the output on the input prepared by the encoding
circuit is not a multiple of the encoded magic state `α |0̄⟩ + β |1̄⟩` of the grown patch. -/
def Bad (K : ℕ) (input : Ω → (RQ (G.m 0) (G.m 0) → F2) → ℂ) (α β : ℂ) (ω : Ω) : Prop :=
  ¬ ∃ c : ℂ, G.op K ω *ᵥ input ω = c • (rect (G.m K) (G.m K)).magic α β

variable {Loc : Type*} {path : Ω → Finset Loc}

/-- **A bad run has a faulty encoding location or a failed stage** (one of its four decoders
fails). -/
theorem bad_imp (K : ℕ) (input : Ω → (RQ (G.m 0) (G.m 0) → F2) → ℂ) (α β : ℂ)
    (Renc : Finset Loc)
    (henc : ∀ ω, (∀ l ∈ Renc, l ∉ path ω) → input ω = (rect (G.m 0) (G.m 0)).magic α β) (ω : Ω)
    (hbad : G.Bad K input α β ω) :
    (∃ l ∈ Renc, l ∈ path ω) ∨ ∃ k ∈ range K, (G.stage k).gadget.fails ω := by
  by_contra hno
  push Not at hno
  obtain ⟨hclean, hstages⟩ := hno
  apply hbad
  obtain ⟨κ, hκ⟩ := G.op_law ω K fun k hk => hstages k (mem_range.mpr hk)
  obtain ⟨l, -, hl⟩ := G.ideal_magic α β K
  refine ⟨κ * l, ?_⟩
  rw [henc ω hclean, hκ _ ((rect (G.m 0) (G.m 0)).magic_mem α β), hl, smul_smul]

end NoisyGrowth

/-! ### The geometric sum -/

/-- **The geometric sum of the stage bounds.** If stage `k` has at most `V 2^k` locations and
distance at least `k + 2`, the encoding weight plus all cluster bounds is at most
`(N₀ + 3 V (2 e Δ)² / (e Δ)) p` for `2 e Δ √p ≤ 1/4`, whatever the number of stages. -/
theorem growth_sum_le (K : ℕ) {N₀ V p : ℝ} (Δ : ℕ) (hΔ : 1 ≤ Δ) (vol : ℕ → ℝ) (d : ℕ → ℕ)
    (hp : 0 ≤ p) (hV0 : 0 ≤ V) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p ≤ 1 / 4)
    (hV : ∀ k < K, vol k ≤ V * 2 ^ k) (hd : ∀ k < K, k + 2 ≤ d k) :
    N₀ * p + ∑ k ∈ range K, clusterBound (vol k) Δ (d k) p ≤
      (N₀ + 3 * V * (2 * Real.exp 1 * Δ) ^ 2 / (Real.exp 1 * Δ)) * p := by
  set r := 2 * Real.exp 1 * Δ * Real.sqrt p with hrdef
  have hr0 : 0 ≤ r := by positivity
  have hΔR : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have he : 0 < Real.exp 1 * Δ := by positivity
  have hr2 : r ^ 2 = (2 * Real.exp 1 * Δ) ^ 2 * p := by
    rw [hrdef, mul_pow, Real.sq_sqrt hp]
  have hinv : (1 - r)⁻¹ ≤ 4 / 3 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hbound (k : ℕ) (hk : k ∈ range K) : clusterBound (vol k) Δ (d k) p ≤
      4 / 3 * (V * r ^ 2 / (Real.exp 1 * Δ)) * (2 * r) ^ k := by
    have hk' := mem_range.mp hk
    have hdk : r ^ d k ≤ r ^ (k + 2) := pow_le_pow_of_le_one hr0 (by linarith) (hd k hk')
    have h1r : 0 < 1 - r := by linarith
    calc clusterBound (vol k) Δ (d k) p = vol k / (Real.exp 1 * Δ) * r ^ d k / (1 - r) := rfl
      _ ≤ V * 2 ^ k / (Real.exp 1 * Δ) * r ^ (k + 2) / (1 - r) := by
          by_cases hv : 0 ≤ vol k
          · gcongr
            exact hV k hk'
          · have : vol k / (Real.exp 1 * Δ) * r ^ d k / (1 - r) ≤ 0 := by
              apply div_nonpos_of_nonpos_of_nonneg _ h1r.le
              apply mul_nonpos_of_nonpos_of_nonneg _ (by positivity)
              exact div_nonpos_of_nonpos_of_nonneg (by linarith) he.le
            exact this.trans (by positivity)
      _ = V * 2 ^ k / (Real.exp 1 * Δ) * r ^ (k + 2) * (1 - r)⁻¹ := by rw [div_eq_mul_inv]
      _ ≤ V * 2 ^ k / (Real.exp 1 * Δ) * r ^ (k + 2) * (4 / 3) := by gcongr
      _ = 4 / 3 * (V * r ^ 2 / (Real.exp 1 * Δ)) * (2 * r) ^ k := by ring_nf
  have hgeom : ∑ k ∈ range K, (2 * r) ^ k ≤ 2 := by
    calc ∑ k ∈ range K, (2 * r) ^ k ≤ ∑ k ∈ range K, (1 / 2 : ℝ) ^ k :=
          Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (by positivity) (by linarith) k
      _ ≤ 2 := sum_geometric_two_le K
  have hsum : ∑ k ∈ range K, clusterBound (vol k) Δ (d k) p ≤
      4 / 3 * (V * r ^ 2 / (Real.exp 1 * Δ)) * 2 := by
    calc ∑ k ∈ range K, clusterBound (vol k) Δ (d k) p
        ≤ ∑ k ∈ range K, 4 / 3 * (V * r ^ 2 / (Real.exp 1 * Δ)) * (2 * r) ^ k :=
          Finset.sum_le_sum hbound
      _ = 4 / 3 * (V * r ^ 2 / (Real.exp 1 * Δ)) * ∑ k ∈ range K, (2 * r) ^ k := by
          rw [Finset.mul_sum]
      _ ≤ _ := by gcongr
  have hfin : 4 / 3 * (V * r ^ 2 / (Real.exp 1 * Δ)) * 2 ≤
      3 * V * (2 * Real.exp 1 * Δ) ^ 2 / (Real.exp 1 * Δ) * p := by
    rw [hr2]
    have : 0 ≤ V * ((2 * Real.exp 1 * Δ) ^ 2 * p) / (Real.exp 1 * Δ) := by positivity
    have e : 3 * V * (2 * Real.exp 1 * Δ) ^ 2 / (Real.exp 1 * Δ) * p =
        3 * (V * ((2 * Real.exp 1 * Δ) ^ 2 * p) / (Real.exp 1 * Δ)) := by ring
    rw [e]
    nlinarith
  nlinarith

/-! ### The grown magic state has error `O(p)` -/

namespace NoisyGrowth

variable {Ω Loc : Type*} {path : Ω → Finset Loc} (G : NoisyGrowth Ω)

/-- The embeddings of the fault locations of every stage into the locations of the computation:
the `X` and `Z` faults of the two merges of stage `k`. Every stage `k ∈ ℕ` is embedded, which no
finite `Loc` allows; for a computation with finitely many locations use
`FTQCLean.FT.SurfaceFactoryDelivery` (`StageEmb`, `GrownLeaf.witnessed`), which embeds only the
stages actually run. -/
structure Embedding (G : NoisyGrowth Ω) (Loc : Type*) where
  eX₁ : (k : ℕ) → FrameDem.Fault (RQ (G.m (k + 1)) (G.m k)) (RZ (G.m (k + 1)) (G.m k)) (G.T k) ↪ Loc
  eZ₁ : (k : ℕ) → FrameDem.Fault (RQ (G.m (k + 1)) (G.m k)) (RX (G.m (k + 1)) (G.m k)) (G.T k) ↪ Loc
  eX₂ : (k : ℕ) →
    FrameDem.Fault (RQ (G.m (k + 1)) (G.m (k + 1))) (RZ (G.m (k + 1)) (G.m (k + 1))) (G.T k) ↪ Loc
  eZ₂ : (k : ℕ) →
    FrameDem.Fault (RQ (G.m (k + 1)) (G.m (k + 1))) (RX (G.m (k + 1)) (G.m (k + 1))) (G.T k) ↪ Loc

variable {G}

/-- The region of stage `k`. -/
def Embedding.region [DecidableEq Loc] (e : G.Embedding Loc) (k : ℕ) : Finset Loc :=
  (univ.map (e.eX₁ k) ∪ univ.map (e.eZ₁ k)) ∪ (univ.map (e.eX₂ k) ∪ univ.map (e.eZ₂ k))

/-- The faults of stage `k` on run `ω` sit at faulty locations. -/
def Embedding.Sound (e : G.Embedding Loc) (path : Ω → Finset Loc) (k : ℕ) : Prop :=
  ∀ ω, ((G.stage k).locX₁ ω).map (e.eX₁ k) ⊆ path ω ∧ ((G.stage k).locZ₁ ω).map (e.eZ₁ k) ⊆ path ω ∧
    ((G.stage k).locX₂ ω).map (e.eX₂ k) ⊆ path ω ∧ ((G.stage k).locZ₂ ω).map (e.eZ₂ k) ⊆ path ω

variable (G)

/-- **A magic state grown by `K` noisy stages is bad with weight `O(p)`, uniformly in `K`**
(§17.3.4, Protocol 17.7, steps 1–2). The encoding of the small patch is on `Renc`
(`#Renc ≤ N₀`); stage `k < K` has at most `V 2^k` fault locations and starts from a patch of
size `m k ≥ k + 1` (distance `≥ k + 2`); every decoder is cluster-halving. Then a bad run is
witnessed with weight `(N₀ + 3 V (2 e · 20)² / (e · 20)) p`. Every step, including the growth
from one size to the next, is a noisy gadget with `X` and `Z` faults. -/
theorem witnessed [DecidableEq Loc] (K : ℕ) (e : G.Embedding Loc) (he : ∀ k < K, e.Sound path k)
    {p : ℝ} (hp : 0 ≤ p) (hr : 2 * Real.exp 1 * 20 * Real.sqrt p ≤ 1 / 4) {V : ℝ} (hV0 : 0 ≤ V)
    (hvol : ∀ k < K, (Stage.vol (G.m k) (G.m (k + 1)) (G.T k) : ℝ) ≤ V * 2 ^ k)
    (hm : ∀ k < K, k + 1 ≤ G.m k) (Renc : Finset Loc) {N₀ : ℝ} (hN₀ : (#Renc : ℝ) ≤ N₀)
    (input : Ω → (RQ (G.m 0) (G.m 0) → F2) → ℂ) (α β : ℂ)
    (henc : ∀ ω, (∀ l ∈ Renc, l ∉ path ω) → input ω = (rect (G.m 0) (G.m 0)).magic α β) :
    Witnessed path (fun _ => p) (Renc ∪ (range K).biUnion e.region) (G.Bad K input α β)
      ((N₀ + 3 * V * (2 * Real.exp 1 * 20) ^ 2 / (Real.exp 1 * 20)) * p) := by
  have hr' : 2 * Real.exp 1 * (20 : ℕ) * Real.sqrt p < 1 := by push_cast; linarith
  have h1 : Witnessed path (fun _ => p) Renc (fun ω => ∃ l ∈ Renc, l ∈ path ω) (∑ _l ∈ Renc, p) :=
    Witnessed.ofAnyFault Renc fun _ h => h
  have h2 := Witnessed.biUnion (path := path) (ρ := fun _ => p) (fun _ => hp) (range K)
    (R := e.region) (E := fun k => (G.stage k).gadget.fails)
    (b := fun k => clusterBound (Stage.vol (G.m k) (G.m (k + 1)) (G.T k)) 20 (G.m k + 1) p)
    fun k hk => by
      have hs := he k (mem_range.mp hk)
      exact (G.stage k).witnessed (e.eX₁ k) (e.eZ₁ k) (e.eX₂ k) (e.eZ₂ k) hp (by exact_mod_cast hr')
        (fun ω => (hs ω).1) (fun ω => (hs ω).2.1) (fun ω => (hs ω).2.2.1) (fun ω => (hs ω).2.2.2)
  refine (h1.or (fun _ => hp) h2).mono subset_rfl
    (fun ω h => G.bad_imp K input α β Renc henc ω h) ?_
  rw [sum_const, nsmul_eq_mul]
  have ha := growth_sum_le K (N₀ := N₀) 20 (by norm_num)
    (fun k => (Stage.vol (G.m k) (G.m (k + 1)) (G.T k) : ℝ)) (fun k => G.m k + 1) hp hV0
    (by exact_mod_cast hr) hvol fun k hk => by have := hm k hk; omega
  have : (#Renc : ℝ) * p ≤ N₀ * p := mul_le_mul_of_nonneg_right hN₀ hp
  push_cast at ha ⊢
  linarith

open scoped Classical in
/-- The outcome of the grown magic slot: bad on the bad runs, good otherwise. -/
noncomputable def outcome (K : ℕ) (input : Ω → (RQ (G.m 0) (G.m 0) → F2) → ℂ) (α β : ℂ)
    (ω : Ω) : Distillation.Outcome :=
  if G.Bad K input α β ω then .bad else .good

/-- **The noisily grown magic state is a level-`0` factory slot** with injection weight
`(N₀ + 3 V (2 e · 20)² / (e · 20)) p`, independent of the number of stages, for any
distillation code. -/
theorem isFactorySlot [DecidableEq Loc] (K : ℕ) (e : G.Embedding Loc)
    (he : ∀ k < K, e.Sound path k) {p : ℝ} (hp : 0 ≤ p)
    (hr : 2 * Real.exp 1 * 20 * Real.sqrt p ≤ 1 / 4) {V : ℝ} (hV0 : 0 ≤ V)
    (hvol : ∀ k < K, (Stage.vol (G.m k) (G.m (k + 1)) (G.T k) : ℝ) ≤ V * 2 ^ k)
    (hm : ∀ k < K, k + 1 ≤ G.m k) (Renc : Finset Loc) {N₀ : ℝ} (hN₀ : (#Renc : ℝ) ≤ N₀)
    (input : Ω → (RQ (G.m 0) (G.m 0) → F2) → ℂ) (α β : ℂ)
    (henc : ∀ ω, (∀ l ∈ Renc, l ∉ path ω) → input ω = (rect (G.m 0) (G.m 0)).magic α β)
    {ι : Type} [Fintype ι] (C : CSSCode ι) (K' : ℕ) (δ : ℝ) :
    IsFactorySlot path (fun _ => p) C K'
      ((N₀ + 3 * V * (2 * Real.exp 1 * 20) ^ 2 / (Real.exp 1 * 20)) * p) δ 0
      (Renc ∪ (range K).biUnion e.region) (G.outcome K input α β) := by
  classical
  refine IsFactorySlot.leaf (fun ω => ?_) ?_
  · unfold outcome
    split_ifs <;> decide
  · refine (G.witnessed K e he hp hr hV0 hvol hm Renc hN₀ input α β henc).mono subset_rfl
      (fun ω h => ?_) le_rfl
    unfold outcome at h
    split_ifs at h with hb
    exact hb

end NoisyGrowth

/-! ### Linear growth: the hypotheses are satisfiable -/

theorem cube3_le_pow : ∀ k : ℕ, (k + 3) ^ 3 ≤ 32 * 2 ^ k
  | 0 => by norm_num
  | 1 => by norm_num
  | k + 2 => by
    have ih := cube3_le_pow (k + 1)
    have h : (k + 2 + 3) ^ 3 ≤ 2 * (k + 1 + 3) ^ 3 := by ring_nf; nlinarith [Nat.zero_le k]
    calc (k + 2 + 3) ^ 3 ≤ 2 * (k + 1 + 3) ^ 3 := h
      _ ≤ 2 * (32 * 2 ^ (k + 1)) := Nat.mul_le_mul_left 2 ih
      _ = 32 * 2 ^ (k + 2) := by ring

/-- **The number of fault locations of a linear-growth stage**: growing the `(k + 1) × (k + 1)`
patch to `(k + 2) × (k + 2)` over `k + 2` noisy rounds per merge uses at most `384 · 2^k`
locations. -/
theorem vol_linear (k : ℕ) : (Stage.vol (k + 1) (k + 2) (k + 1) : ℝ) ≤ 384 * 2 ^ k := by
  have h : Stage.vol (k + 1) (k + 2) (k + 1) ≤ 12 * (k + 3) ^ 3 := by
    simp only [Stage.vol, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring_nf
    nlinarith [Nat.zero_le k, Nat.zero_le (k ^ 2), Nat.zero_le (k ^ 3)]
  have h' : Stage.vol (k + 1) (k + 2) (k + 1) ≤ 384 * 2 ^ k := by
    have := cube3_le_pow k
    omega
  exact_mod_cast h'

/-- A stage with minimum-weight decoders, for any fault locations and reports. -/
noncomputable def Stage.minWeight {Ω : Type*} {m m' T : ℕ} (h : m ≤ m')
    (locX₁ : Ω → Finset (FrameDem.Fault (RQ m' m) (RZ m' m) T))
    (locZ₁ : Ω → Finset (FrameDem.Fault (RQ m' m) (RX m' m) T))
    (locX₂ : Ω → Finset (FrameDem.Fault (RQ m' m') (RZ m' m') T))
    (locZ₂ : Ω → Finset (FrameDem.Fault (RQ m' m') (RX m' m') T))
    (oZ₁ : Ω → Fin (T + 1) → RZ m' m → F2) (oX₁ : Ω → Fin (T + 1) → RX m' m → F2)
    (wZ₁ : Ω → RZ m' m → F2) (wX₁ : Ω → RX m' m → F2)
    (oZ₂ : Ω → Fin (T + 1) → RZ m' m' → F2) (oX₂ : Ω → Fin (T + 1) → RX m' m' → F2)
    (wZ₂ : Ω → RZ m' m' → F2) (wX₂ : Ω → RX m' m' → F2) : Stage Ω m m' T h where
  decX₁ := DistProblem.minWeightDecoder _
  decZ₁ := DistProblem.minWeightDecoder _
  decX₂ := DistProblem.minWeightDecoder _
  decZ₂ := DistProblem.minWeightDecoder _
  hX₁ := (DistProblem.isMinWeight_minWeightDecoder _).isClusterHalving
  hZ₁ := (DistProblem.isMinWeight_minWeightDecoder _).isClusterHalving
  hX₂ := (DistProblem.isMinWeight_minWeightDecoder _).isClusterHalving
  hZ₂ := (DistProblem.isMinWeight_minWeightDecoder _).isClusterHalving
  locX₁ := locX₁
  locZ₁ := locZ₁
  locX₂ := locX₂
  locZ₂ := locZ₂
  oZ₁ := oZ₁
  oX₁ := oX₁
  wZ₁ := wZ₁
  wX₁ := wX₁
  oZ₂ := oZ₂
  oX₂ := oX₂
  wZ₂ := wZ₂
  wX₂ := wX₂

/-- **Linear growth**: stage `k` grows the `(k + 1) × (k + 1)` patch (distance `k + 2`) to the
`(k + 2) × (k + 2)` patch, each merge over `k + 2` noisy rounds. -/
def NoisyGrowth.linear {Ω : Type*}
    (stage : (k : ℕ) → Stage Ω (k + 1) (k + 2) (k + 1) (by omega)) : NoisyGrowth Ω where
  m k := k + 1
  mono k := by omega
  T k := k + 1
  stage := stage

/-- **A magic state grown from a distance-`2` patch to distance `K + 2` by `K` noisy stages has
error `O(p)`, independent of `K`** (§17.3.4: "the overall logical error rate is therefore just a
constant times the physical error rate"). For linear growth with cluster-halving (e.g.
minimum-weight) decoders, a bad run is witnessed with weight
`(N₀ + 1152 (2 e · 20)² / (e · 20)) p`, where `N₀` bounds the locations of the non-fault-tolerant
encoding of the small patch. All growth steps are noisy merges with `X` and `Z` faults. -/
theorem linear_witnessed {Ω Loc : Type*} [DecidableEq Loc] {path : Ω → Finset Loc}
    (stage : (k : ℕ) → Stage Ω (k + 1) (k + 2) (k + 1) (by omega)) (K : ℕ)
    (e : (NoisyGrowth.linear stage).Embedding Loc)
    (he : ∀ k < K, e.Sound path k) {p : ℝ} (hp : 0 ≤ p)
    (hr : 2 * Real.exp 1 * 20 * Real.sqrt p ≤ 1 / 4) (Renc : Finset Loc) {N₀ : ℝ}
    (hN₀ : (#Renc : ℝ) ≤ N₀) (input : Ω → (RQ 1 1 → F2) → ℂ) (α β : ℂ)
    (henc : ∀ ω, (∀ l ∈ Renc, l ∉ path ω) → input ω = (rect 1 1).magic α β) :
    Witnessed path (fun _ => p) (Renc ∪ (range K).biUnion e.region)
      ((NoisyGrowth.linear stage).Bad K input α β)
      ((N₀ + 3 * 384 * (2 * Real.exp 1 * 20) ^ 2 / (Real.exp 1 * 20)) * p) :=
  (NoisyGrowth.linear stage).witnessed K e he hp hr (by norm_num) (fun k _ => vol_linear k)
    (fun k _ => le_rfl) Renc hN₀ input α β henc

end SurfaceGrowth
