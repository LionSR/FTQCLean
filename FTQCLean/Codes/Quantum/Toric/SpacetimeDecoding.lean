/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Toric.Spacetime

/-!
# Minimum-cost correction of repeated toric star measurements

Fixing a readout history removes the temporal endpoints from each detector layer.
The remaining spatial problem splits into independent perfect-syndrome toric
matchings. The final detector directly specifies the last readout flip mask.
Enumerating the other masks and comparing costs gives a finite reference decoder.
-/

namespace Toric.Spacetime

variable {L T : ℕ}

/-- Required boundary for the data in one noisy layer after stripping the two
incident temporal contributions from the observed detectors. -/
def spatialSyndrome (d : Fin (T + 1) → Site L → F2) (r : Fin T → Site L → F2) (t : Fin T) :
    Site L → F2 :=
  d t.castSucc + r t + Fin.cons (α := fun _ => Site L → F2) 0 r t.castSucc

theorem spatialSyndrome_boundary (f : History L T) (t : Fin T) :
    spatialSyndrome (chainBoundary f) f.readout t = boundary (f.data t) := by
  simp only [spatialSyndrome, chainBoundary, Fin.snoc_castSucc]
  generalize boundary (f.data t) = a, f.readout t = b,
    Fin.cons (α := fun _ => Site L → F2) 0 f.readout t.castSucc = c
  calc
    _ = a + (b + b) + (c + c) := by abel
    _ = _ := by simp only [F2.vec_add_self, add_zero]

/-- The extra perfect readout makes the last temporal mask directly observable. -/
theorem final_detector (f : History L (T + 1)) :
    chainBoundary f (Fin.last (T + 1)) = f.readout (Fin.last T) := by
  simp [chainBoundary, Fin.cons_last]

private def readoutMasks (L n : ℕ) : List (Fin n → Site L → F2) :=
  let positions := List.finRange n ×ˢ (List.finRange L ×ˢ List.finRange L)
  positions.sublists.map fun S t v => if (t, v) ∈ S then 1 else 0

private theorem mem_readoutMasks (r : Fin T → Site L → F2) : r ∈ readoutMasks L T := by
  let positions := List.finRange T ×ˢ (List.finRange L ×ˢ List.finRange L)
  refine List.mem_map.mpr ⟨positions.filter (fun (t, v) => r t v ≠ 0),
    List.mem_sublists.mpr List.filter_sublist, ?_⟩
  funext t ⟨i, j⟩
  rcases F2.eq_zero_or_eq_one (r t (i, j)) with h | h <;>
    simp [positions, List.mem_finRange, h]

private def compatibleMasks (L : ℕ) :
    (T : ℕ) → (Fin (T + 1) → Site L → F2) → List (Fin T → Site L → F2)
  | 0, _ => [fun t => t.elim0]
  | n + 1, d => (readoutMasks L n).map fun r => Fin.snoc r (d (Fin.last (n + 1)))

private theorem mem_compatibleMasks (f : History L T) :
    f.readout ∈ compatibleMasks L T (chainBoundary f) := by
  cases T with
  | zero =>
    exact List.mem_singleton.mpr (funext fun i => i.elim0)
  | succ n =>
    refine List.mem_map.mpr ⟨Fin.init f.readout, mem_readoutMasks _, ?_⟩
    rw [final_detector, Fin.snoc_init_self]

/-- One minimum spatial correction per layer for a hypothesized readout mask.
The candidate list below checks the full boundary, discarding impossible layers. -/
private def fit (d : Fin (T + 1) → Site L → F2) (r : Fin T → Site L → F2) : History L T :=
  ⟨fun t => (decodeMatching (spatialSyndrome d r t)).getD 0, r⟩

private theorem fit_physical (hL : 2 ≤ L) (f : History L T) :
    chainBoundary (fit (chainBoundary f) f.readout) = chainBoundary f ∧
      ∀ t, hammingNorm ((fit (chainBoundary f) f.readout).data t) ≤ hammingNorm (f.data t) := by
  have layer (t : Fin T) :
      boundary ((fit (chainBoundary f) f.readout).data t) = boundary (f.data t) ∧
      hammingNorm ((fit (chainBoundary f) f.readout).data t) ≤ hammingNorm (f.data t) := by
    obtain ⟨c, hc, hb, hw⟩ := decodeMatching_even hL (sum_boundary (f.data t))
    simp only [fit, spatialSyndrome_boundary, hc, Option.getD_some]
    exact ⟨hb, hw _ rfl⟩
  refine ⟨funext fun t => ?_, fun t => (layer t).2⟩
  cases t using Fin.lastCases with
  | last => simp [chainBoundary, fit]
  | cast t =>
    simp only [chainBoundary, Fin.snoc_castSucc]
    rw [(layer t).1]
    rfl

private def candidates (d : Fin (T + 1) → Site L → F2) : List (History L T) :=
  ((compatibleMasks L T d).map (fit d)).filter fun c => chainBoundary c = d

/-- Finite exhaustive reference decoder. Compare integer costs across the free readout
masks and all optimal slice corrections. Unattainable detector records return `none`. -/
def decode (spatial temporal : ℕ) (d : Fin (T + 1) → Site L → F2) : Option (History L T) :=
  (candidates d).minOn? (cost spatial temporal)

private theorem fit_mem (hL : 2 ≤ L) (f : History L T) :
    fit (chainBoundary f) f.readout ∈ candidates (chainBoundary f) := by
  apply List.mem_filter.mpr
  exact ⟨List.mem_map.mpr ⟨_, mem_compatibleMasks f, rfl⟩, decide_eq_true (fit_physical hL f).1⟩

/-- Every returned correction reproduces the complete detector record and has
minimum total cost over all physical data and readout histories with that record. -/
theorem decode_spec (hL : 2 ≤ L) {spatial temporal : ℕ} {d : Fin (T + 1) → Site L → F2}
    {c : History L T} (hc : decode spatial temporal d = some c) :
    chainBoundary c = d ∧ ∀ f : History L T, chainBoundary f = d →
      cost spatial temporal c ≤ cost spatial temporal f := by
  have hc' : c ∈ candidates d := List.minOn?_mem hc
  refine ⟨of_decide_eq_true (List.mem_filter.mp hc').2, ?_⟩
  rintro f rfl
  have hfit := fit_mem hL f
  have hmin : cost spatial temporal c ≤
      cost spatial temporal (fit (chainBoundary f) f.readout) := by
    rw [← List.minOn_eq_of_minOn?_eq_some hc]
    exact List.apply_minOn_le_of_mem hfit
  apply hmin.trans
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Finset.sum_le_sum fun t _ =>
    (fit_physical hL f).2 t)) _

/-- The solver accepts exactly the attainable detector records, including the empty run. -/
theorem decode_isSome_iff (hL : 2 ≤ L) (spatial temporal : ℕ) (d : Fin (T + 1) → Site L → F2) :
    (decode spatial temporal d).isSome ↔ ∃ f : History L T, chainBoundary f = d := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h
    exact ⟨c, (decode_spec hL hc).1⟩
  · rintro ⟨f, rfl⟩
    exact List.isSome_minOn?_of_mem (fit_mem hL f)

/-- With at least one noisy round, parity over *all* detector vertices is the only
constraint. Individual time layers may have odd parity when a readout flips. -/
theorem decode_isSome_iff_even (hL : 2 ≤ L) (spatial temporal : ℕ)
    (d : Fin (T + 2) → Site L → F2) :
    (decode spatial temporal d).isSome ↔ (∑ v, (∑ t, d t) v) = 0 := by
  have : NeZero L := ⟨by omega⟩
  rw [decode_isSome_iff hL]
  constructor
  · rintro ⟨f, rfl⟩
    rw [sum_chainBoundary]
    exact sum_boundary _
  · intro h
    obtain ⟨e, he⟩ := (exists_boundary_iff _).mpr h
    let x : Fin (T + 1) → Edge L → F2 := Fin.cons e 0
    refine ⟨⟨x, inferReadout x d⟩, (boundary_inferReadout_iff x d).mpr ?_⟩
    simpa [x, Fin.sum_univ_succ] using he.symm

/-- The reference decoder returns a successful projected correction whenever twice the
weighted history cost falls strictly below the cost of a spatial logical of length `L`. -/
theorem decode_recovers (hL : 2 ≤ L) (spatial temporal : ℕ) (f : History L T)
    (hw : 2 * cost spatial temporal f < spatial * L) :
    ∃ c, decode spatial temporal (chainBoundary f) = some c ∧
      project f + project c ∈ (toricCode L hL).C_Z := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp
    ((decode_isSome_iff hL spatial temporal _).mpr ⟨f, rfl⟩)
  obtain ⟨hs, hmin⟩ := decode_spec hL hc
  have := hmin f rfl
  exact ⟨c, hc, recovers_of_cost_sum_lt hL (spatial := spatial) (temporal := temporal)
    hs.symm (by omega)⟩

end Toric.Spacetime
