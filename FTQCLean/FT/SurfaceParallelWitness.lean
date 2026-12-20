/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceParallelFrame

/-!
# A physical witness for the decoded merge and both outgoing frames

X and Z events are pulled back separately to one fixed physical region,
then combined by a union bound. The two events can depend on identical
faults. A mixed Pauli, including at a terminal patch location, costs one
fault in the underlying law.
-/

open Finset SurfaceComputation
open LatticeSurgery.Seam.Noise (DataBits)

namespace LatticeSurgery.Seam.Parallel

variable {m T : ℕ}

noncomputable instance operationFintype (m T : ℕ) : Fintype (Operation m T) :=
  instFintypeSum (Place m T) (SplitSlot m T)

private noncomputable def xPool : EffectiveSlot m T → Finset (Operation m T)
  | .inl v => (pool (m := m) (T := T) (.inl v)).map Function.Embedding.inl
  | .inr q => {.inr (Faults.terminalSlot q)}

private noncomputable def xSpread : Operation m T → Finset (EffectiveSlot m T)
  | .inl x => reaches x
  | .inr (.inl (_, .inl q)) => {.inr q}
  | .inr (.inl (_, .inr _)) | .inr (.inr _) => ∅

private theorem xPool_card (v : EffectiveSlot m T) : #(xPool v) ≤ 75 := by
  cases v with
  | inl v =>
    rw [xPool, card_map]
    exact pool_card _
  | inr => simp [xPool]

private theorem xSpread_card (u : Operation m T) : #(xSpread u) ≤ 4 := by
  rcases u with p | (⟨j, q | b⟩ | r)
  · exact reaches_card p
  all_goals simp [xSpread]

private theorem xCover {f : Faults m T} {Φ : Finset (Operation m T)} (onPath : f.On Φ)
    (v : EffectiveSlot m T) (hv : v ∈ F2.support (Time.Detector.pack f.xHistory)) :
    ∃ u ∈ xPool v, v ∈ xSpread u ∧ u ∈ Φ := by
  classical
  rw [F2.mem_support] at hv
  cases v with
  | inr q =>
    exact ⟨.inr (Faults.terminalSlot q), mem_singleton_self _, mem_singleton_self _,
      onPath.2.2 q hv⟩
  | inl v =>
    have hv' : Sum.inl v ∈ F2.support (Time.Detector.pack (effective f.scan)) :=
      F2.mem_support.mpr hv
    obtain ⟨p, hp, hit⟩ := exists_source_of_mem_support f.scan _ hv'
    refine ⟨.inl p, mem_map.mpr ⟨p, mem_pool p _ hit, rfl⟩, hit, ?_⟩
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    exact onPath.1 i a (List.mem_filter.mp ha).1

open scoped Classical in
private noncomputable def zScanPool : SplitSlot m T → Finset (Operation m T)
  | .inl (j, q) => if h : j.val < T + 1 then
      (phasePool q).image (fun l => .inl (⟨j.val, h⟩, l)) else ∅
  | .inr _ => ∅

open scoped Classical in
private noncomputable def zPool (v : SplitSlot m T) : Finset (Operation m T) :=
  insert (.inr v) (zScanPool v)

open scoped Classical in
private noncomputable def zSpread : Operation m T → Finset (SplitSlot m T)
  | .inl (i, l) => (phaseSpread l).image fun q => .inl (i.castSucc, q)
  | .inr v => {v}

private theorem zPool_card (v : SplitSlot m T) : #(zPool v) ≤ 75 := by
  classical
  have h : #(zScanPool v) ≤ 45 := by
    rcases v with ⟨j, q⟩ | r
    · rw [zScanPool]
      split_ifs
      · exact card_image_le.trans (phasePool_card _)
      · simp
    · simp [zScanPool]
  exact (card_insert_le ..).trans (by omega)

private theorem zSpread_card (u : Operation m T) : #(zSpread u) ≤ 4 := by
  classical
  rcases u with ⟨i, l⟩ | v
  · exact card_image_le.trans (phaseSpread_card _)
  · simp [zSpread]

private theorem zCover {f : Faults m T} {Φ : Finset (Operation m T)} (onPath : f.On Φ)
    (v : SplitSlot m T) (hv : v ∈ F2.support f.zHistory) :
    ∃ u ∈ zPool v, v ∈ zSpread u ∧ u ∈ Φ := by
  classical
  by_cases h : f.extra v ≠ 0
  · exact ⟨.inr v, mem_insert_self .., mem_singleton_self _, onPath.2.1 v h⟩
  replace h := not_not.mp h
  rw [F2.mem_support] at hv
  rcases v with ⟨j, q⟩ | v
  · rw [Faults.zHistory, h, zero_add] at hv
    split_ifs at hv with hj
    · obtain ⟨a, ha, hit⟩ := phaseMask_source hv
      refine ⟨.inl (⟨j.val, hj⟩, a.1), mem_insert_of_mem ?_, ?_, onPath.1 _ a ha⟩
      · rw [zScanPool, dite_eq_left hj]
        exact mem_image.mpr ⟨a.1, mem_phasePool hit, rfl⟩
      · exact mem_image.mpr ⟨q, hit, rfl⟩
    · exact (hv rfl).elim
  · exact (hv h).elim

variable {Loc Ω : Type*} {path : Ω → Finset Loc} {d : ℕ}

/-- A witness at the physical rate for parity and both outgoing frames.
The same global path can supply X and Z effects of a single gate. -/
theorem witnessed_faults (hd : 1 ≤ d) (emb : Operation (d - 1) (d - 1) ↪ Loc)
    {p : ℝ} (hp : 0 ≤ p) (small : p < threshold)
    (loc : Ω → Finset (Operation (d - 1) (d - 1))) (hloc : ∀ ω, (loc ω).map emb ⊆ path ω)
    (f : Ω → Faults (d - 1) (d - 1)) (hon : ∀ ω, (f ω).On (loc ω)) :
    Witnessed path (fun _ => p) (univ.map emb) (fun ω => (f ω).Fails)
      (uniformBound 36 10 (effectiveRate p) d) := by
  classical
  let x := fun ω => F2.support (Time.Detector.pack (f ω).xHistory)
  let z := fun ω => F2.support (f ω).zHistory
  have hq : 0 ≤ effectiveRate p := Real.sqrt_nonneg _
  have hr : 2 * Real.exp 1 * (↑(10 : ℕ) : ℝ) * Real.sqrt (effectiveRate p) < 1 := by
    exact_mod_cast rate_lt_one hp small
  have hx := witnessed_mergeStepFT_uniform (path := x) .detector hd _
    (outProblem_minWeight_clusterHalving _ _) (Function.Embedding.refl _) le_rfl le_rfl hq hr
    x (fun _ => by rw [map_refl]) (fun _ => 0) (fun _ => 0) (fun _ => 0)
  have hz := witnessed_split_uniform (path := z) hd _
    (DistProblem.isMinWeight_minWeightDecoder _).isClusterHalving
    (Function.Embedding.refl _) le_rfl le_rfl hq hr z (fun _ => by rw [map_refl])
  have hx' := witnessed_of_pools (path := path) emb xPool xSpread xPool_card xSpread_card hp small
    (eff := x) (fun ω v hv => by
      obtain ⟨u, hu, hit, marked⟩ := xCover (hon ω) v hv
      exact ⟨u, hu, hit, hloc ω (mem_map.mpr ⟨u, marked, rfl⟩)⟩) hx
  have hz' := witnessed_of_pools (path := path) emb zPool zSpread zPool_card zSpread_card hp small
    (eff := z) (fun ω v hv => by
      obtain ⟨u, hu, hit, marked⟩ := zCover (hon ω) v hv
      exact ⟨u, hu, hit, hloc ω (mem_map.mpr ⟨u, marked, rfl⟩)⟩) hz
  refine (hx'.or (fun _ => hp) hz').mono (by rw [union_self]) ?_ ?_
  · intro ω h
    simp only [mergeStepFT, mergeZZFails, x, z, F2.indicator_support, Time.Detector.history_pack]
    exact or_assoc.mpr h
  · unfold uniformBound
    rw [clusterBound_add, ← add_mul]
    norm_num

/-- A single certificate for the possibility of *any* bad marking on the
local path. The witness family is independent of the classical transcript,
the selected marks, and the input state. -/
theorem witnessed_uncorrectable (hd : 1 ≤ d) (emb : Operation (d - 1) (d - 1) ↪ Loc)
    {p : ℝ} (hp : 0 ≤ p) (small : p < threshold)
    (loc : Ω → Finset (Operation (d - 1) (d - 1))) (hloc : ∀ ω, (loc ω).map emb ⊆ path ω) :
    Witnessed path (fun _ => p) (univ.map emb) (fun ω => Uncorrectable (loc ω))
      (uniformBound 36 10 (effectiveRate p) d) := by
  let Run := {r : Ω × Faults (d - 1) (d - 1) // r.2.On (loc r.1)}
  obtain ⟨F, reg, hit, cost⟩ := witnessed_faults (path := fun r : Run => path r.val.1)
    hd emb hp small (fun r => loc r.val.1) (fun r => hloc r.val.1)
    (fun r => r.val.2) (fun r => r.property)
  refine ⟨F, reg, ?_, cost⟩
  rintro ω ⟨f, onPath, bad⟩
  exact hit ⟨(ω, f), onPath⟩ bad

open scoped Classical in
/-- The local-stochastic law may cover a larger computation. The bound
controls any failure of this gadget, uniformly over allowed fault labels. -/
theorem prob_uncorrectable_le [Fintype Loc] [DecidableEq Loc] [Fintype Ω]
    (hd : 1 ≤ d) (emb : Operation (d - 1) (d - 1) ↪ Loc)
    {p : ℝ} (hp : 0 ≤ p) (small : p < threshold) {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    (noise : IsLocalStochastic (pathLaw path μ) (fun _ => p))
    (loc : Ω → Finset (Operation (d - 1) (d - 1))) (hloc : ∀ ω, (loc ω).map emb ⊆ path ω) :
    ∑ ω with Uncorrectable (loc ω), μ ω ≤ uniformBound 36 10 (effectiveRate p) d :=
  Witnessed.prob_le hμ noise (witnessed_uncorrectable hd emb hp small loc hloc)

end LatticeSurgery.Seam.Parallel
