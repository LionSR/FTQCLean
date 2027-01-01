/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Surface.Seam.ParallelHistory
import FTQCLean.Codes.Quantum.Toric.Circuit.Propagation

/-!
# Phase of a parallel seam round with simultaneous physical faults

An arbitrary list of marked native locations, including two-output CNOT
Paulis, gives a computational-basis permutation with a character and a
unit scalar. The character on the live data can be charged to local sources.
-/

open Finset Matrix
open Toric.Extraction (sign_add)
open LatticeSurgery.Seam.Noise (DataBits)

namespace LatticeSurgery.Seam.Parallel

variable {m : ℕ}

private noncomputable def backward (ds : List Tick) (z : Bits m) : Bits m :=
  Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr + pull ds (z ∘ Sum.inl))

private theorem backward_dot (ds : List Tick) (z x : Bits m) :
    backward ds z ⬝ᵥ x = z ⬝ᵥ fly ds x := by
  have decomp (u v : Bits m) : u ⬝ᵥ v =
      (u ∘ Sum.inl) ⬝ᵥ (v ∘ Sum.inl) + (u ∘ Sum.inr) ⬝ᵥ (v ∘ Sum.inr) := by
    simp [dotProduct, Fintype.sum_sum_type]
  rw [decomp, decomp z]
  change (z ∘ Sum.inl) ⬝ᵥ (x ∘ Sum.inl) +
      (z ∘ Sum.inr + pull ds (z ∘ Sum.inl)) ⬝ᵥ (x ∘ Sum.inr) =
    (z ∘ Sum.inl) ⬝ᵥ (x ∘ Sum.inl + delta ds (x ∘ Sum.inr)) +
      (z ∘ Sum.inr) ⬝ᵥ (x ∘ Sum.inr)
  rw [add_dotProduct, dotProduct_add, pull_dot]
  abel

private noncomputable def rollback (fs : List (Mark m)) : List Clock → Bits m
  | [] => 0
  | k :: ks => backward (enabled k) ((atClock k fs).z + rollback fs ks)

/-- Phase mask on the input data, after pulling all Z components back
through the gates preceding their injection. -/
noncomputable def phaseMask (fs : List (Mark m)) : DataBits m :=
  rollback fs clocks ∘ Sum.inr

private theorem run_entry (fs : List (Mark m)) (ks : List Clock) (nd : ks.Nodup) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ y x : Bits m,
      run fs ks y x = if y = fly (ks.flatMap enabled) x + (fs.map (kick ks)).sum
        then c * F2.sign ℂ (rollback fs ks ⬝ᵥ x) else 0 := by
  induction ks with
  | nil =>
    have quiet : (fs.map (kick ([] : List Clock))).sum = (0 : Bits m) := by
      induction fs <;> simp_all [kick, tailAt]
    have idFly (x : Bits m) : fly [] x = x := by
      funext w
      cases w <;> simp [fly, delta]
    exact ⟨1, norm_one, fun y x => by
      simp [run, quiet, idFly, rollback, F2.sign, Matrix.one_apply]⟩
  | cons k ks ih =>
    obtain ⟨fresh, nd'⟩ := List.nodup_cons.mp nd
    obtain ⟨c, hc, h⟩ := ih nd'
    let P := atClock k fs
    refine ⟨c * F2.sign ℂ (rollback fs ks ⬝ᵥ P.x) * Complex.I ^ P.phase.val,
      by simp [F2.sign, hc], ?_⟩
    intro y x
    simp only [run, Matrix.mul_apply, gate_entry, Pauli.toMatrix_apply, mul_ite, mul_zero,
      mul_one, sum_ite_eq', mem_univ, ite_true]
    rw [h, fly_add, fly_append, List.flatMap_cons, add_assoc, kicks_cons k ks fresh,
      rollback, backward_dot, add_dotProduct, dotProduct_add, sign_add, sign_add]
    split_ifs
    · unfold F2.sign P
      ring
    · simp

/-- Exact entries on *every* input, including the phase of joint, repeated
and overlapping faults. The scalar is independent of the input and report. -/
theorem measured_entry (fs : List (Mark m)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ (s : Word m) (y x : DataBits m),
      measured fs s y x = if s = surfaceMergeHZ m *ᵥ x + curSum fs ∧ y = x + dataSum fs
        then c * F2.sign ℂ (phaseMask fs ⬝ᵥ x) else 0 := by
  obtain ⟨c, hc, h⟩ := run_entry fs clocks (by decide)
  refine ⟨c, hc, fun s y x => ?_⟩
  rw [measured, capped_eq, Matrix.submatrix_apply, h, kicks_clocks,
    show clocks.flatMap enabled = ticks by decide]
  have a : fly ticks (Sum.elim (0 : Word m) x) + Sum.elim (curSum fs + flips fs) (dataSum fs) =
      Sum.elim (surfaceMergeHZ m *ᵥ x + curSum fs + flips fs) (x + dataSum fs) := by
    funext w
    cases w with
    | inl j =>
      change (0 + delta ticks x j) + (curSum fs j + flips fs j) = _ + _
      rw [zero_add, delta_all, ← add_assoc]
      rfl
    | inr => rfl
  have b : rollback fs clocks ⬝ᵥ Sum.elim (0 : Word m) x = phaseMask fs ⬝ᵥ x := by
    simp [dotProduct, Fintype.sum_sum_type, phaseMask]
  simp only [a, pack_inj, add_left_inj, b]

/-! ### Local support of the data character -/

private def controls : Site m → Finset (Data m)
  | .inl j => F2.support ((surfaceMergeHZ m).row j)
  | .inr q => {q}

/-- A data Z stays put. An ancilla Z can propagate to earlier controls. -/
def phaseSpread (l : Slot m) := (touch l).biUnion controls

theorem phaseSpread_card (l : Slot m) : #(phaseSpread l) ≤ 4 := by
  have one (w : Site m) : #(controls w) ≤ 4 := by
    cases w with
    | inl j => exact surfaceMerge_rowWeightLe_Z m j
    | inr => simp [controls]
  rcases l with w|(⟨d,b|w⟩|w|j)
  all_goals try simpa [phaseSpread, touch] using one _
  have sub : controls (Sum.inr (wire b.val)) ⊆ controls (Sum.inl (row b.val)) := by
    apply singleton_subset_iff.mpr
    exact F2.mem_support.mpr (by
      change surfaceMergeHZ m (row b.val) (wire b.val) ≠ 0
      exact fun h0 => zero_ne_one (h0.symm.trans (bond_entry (m := m) b.val)))
  simp only [phaseSpread, touch, footprint, biUnion_insert, singleton_biUnion,
    union_eq_left.mpr sub]
  exact one _

private def phaseSites (q : Data m) : Finset (Site m) :=
  insert (.inr q) ((F2.support ((surfaceMergeHZ m).col q)).image Sum.inl)

/-- At most three incident wires per data site, and fifteen clocks. -/
noncomputable def phasePool (q : Data m) := incident (phaseSites q)

theorem phasePool_card (q : Data m) : #(phasePool q) ≤ 45 := by
  have h : #(phaseSites q) ≤ 3 :=
    (card_insert_le ..).trans
      (Nat.add_le_add_right (card_image_le.trans (surfaceMerge_colWeightLe_Z m q)) 1)
  exact (incident_card _).trans (Nat.mul_le_mul_left 15 h)

theorem mem_phasePool {l : Slot m} {q : Data m} (h : q ∈ phaseSpread l) :
    l ∈ phasePool q := by
  obtain ⟨w, hw, hit⟩ := mem_biUnion.mp h
  apply incident_of_touch _ _ w _ hw
  cases w with
  | inl j =>
    change q ∈ F2.support ((surfaceMergeHZ m).row j) at hit
    have hn := F2.mem_support.mp hit
    exact mem_insert_of_mem (mem_image.mpr ⟨j, F2.mem_support.mpr hn, rfl⟩)
  | inr u =>
    obtain rfl := mem_singleton.mp hit
    exact mem_insert_self ..

private def Quiet (q : Data m) (z : Bits m) : Prop :=
  z (.inr q) = 0 ∧ ∀ j, surfaceMergeHZ m j q = 1 → z (.inl j) = 0

private theorem Quiet.add {q : Data m} {a b : Bits m} (ha : Quiet q a) (hb : Quiet q b) :
    Quiet q (a + b) :=
  ⟨by simp [ha.1, hb.1], fun j h => by simp [ha.2 j h, hb.2 j h]⟩

private theorem Quiet.pullback {q : Data m} {z : Bits m} (hz : Quiet q z) (ds : List Tick) :
    Quiet q (backward ds z) := by
  refine ⟨?_, hz.2⟩
  change z (.inr q) + pull ds (z ∘ Sum.inl) q = 0
  have h := pull_dot ds (z ∘ Sum.inl) (Pi.single q 1)
  rw [dotProduct_single, mul_one] at h
  rw [hz.1, zero_add, h]
  apply sum_eq_zero
  intro j _
  by_cases edge : surfaceMergeHZ m j q = 1
  · exact mul_eq_zero_of_left (hz.2 j edge) _
  · apply mul_eq_zero_of_right
    exact delta_local ds _ j fun u hu => Pi.single_eq_of_ne (by rintro rfl; contradiction) _

private theorem quiet_atClock (k : Clock) {fs : List (Mark m)} {q : Data m}
    (off : ∀ f ∈ fs, q ∉ phaseSpread f.1) : Quiet q (atClock k fs).z := by
  have z0 : Quiet q (0 : Bits m) := ⟨rfl, fun _ _ => rfl⟩
  induction fs with
  | nil => exact z0
  | cons f fs ih =>
    have eq : atClock k (f :: fs) =
        atClock k fs * (if clock f.1 = k then inserted f.1 f.2 else 1) := by
      simp [atClock]
    rw [eq, GenPauli.mul_z]
    apply (ih (fun g hg => off g (by simp [hg]))).add
    split_ifs
    · refine ⟨z_off _ _ _ (fun h => off f (by simp)
        (mem_biUnion.mpr ⟨_, h, mem_singleton_self _⟩)), fun j hj => ?_⟩
      apply z_off
      intro h
      apply off f (by simp)
      exact mem_biUnion.mpr ⟨_, h, F2.mem_support.mpr (by
        change surfaceMergeHZ m j q ≠ 0
        rw [hj]
        decide)⟩
    · exact z0

/-- Each nonzero data phase has a marked source, without choosing one
particular label for a gate or assuming independence between output wires. -/
theorem phaseMask_source {fs : List (Mark m)} {q : Data m} (nz : phaseMask fs q ≠ 0) :
    ∃ f ∈ fs, q ∈ phaseSpread f.1 := by
  by_contra! off
  have quiet (ks : List Clock) : Quiet q (rollback fs ks) := by
    induction ks with
    | nil => exact ⟨rfl, fun _ _ => rfl⟩
    | cons k ks ih => exact ((quiet_atClock k off).add ih).pullback _
  exact nz (quiet clocks).1

end LatticeSurgery.Seam.Parallel
