/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Rolling.Decoder.Path
import FTQCLean.FT.Surface.Rolling.Decoder.Feasible

/-!
# The cost bound at each individual cut

Use the actual rolling solve, including the carry from its own
past. The comparison is unconditional in the report tape and
allows a different competitor at each cut.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling

open SurfaceComputation.Window FrameDem

variable {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq Q]
  {T : ℕ} (H : Matrix Q P F2) (r : Fin (T + 1) → Q → F2)
    (b : ℕ) (f : Fault P Q T → F2)

omit [Fintype Q] [DecidableEq Q] in
theorem trial_work (i : Fin (T + 2)) (x : P → F2) :
    work i.val (trial H r i.val b f x) = hammingNorm x := by
  have h : i ∈ univ.filter (fun t : Fin (T + 2) => i.val ≤ t.val) :=
    mem_filter.mpr ⟨mem_univ _, le_rfl⟩
  rw [work, sum_eq_single_of_mem i h]
  · rw [trial_data _ _ _ _ _ _ _ le_rfl, ite_eq_left rfl]
  intro t ht ne
  rw [trial_data _ _ _ _ _ _ _ (mem_filter.mp ht).2,
    ite_eq_right (show t.val ≠ i.val from fun e => ne (Fin.ext e)), hammingNorm_zero]

omit [DecidableEq Q] in
theorem trial_reads (i : ℕ) (x : P → F2) :
    readCost i (trial H r i b f x) =
      ∑ j ∈ visible T i b, hammingNorm (r j + H *ᵥ (prior i f + x)) := by
  have h : visible T i b =
      (univ.filter (fun j : Fin (T + 1) => i ≤ j.val)).filter (fun j => j.val < i + b + 1) :=
    by simp only [visible, filter_filter]
  rw [readCost, h]
  conv_rhs => rw [sum_filter]
  refine sum_congr rfl fun j hj => ?_
  rw [trial_flip _ _ _ _ _ _ j (mem_filter.mp hj).2]
  split <;> simp

noncomputable def emitted := (chart H T).decode b (Detector.changes true r)

noncomputable def look (i : ℕ) :=
  (chart H T).candidate i b (emitted H r b) (Detector.changes true r)

theorem cut (i : ℕ) : (chart H T).Agrees (i + 1) (emitted H r b) (look H r b i) :=
  (chart H T).agrees_candidate b i _

theorem look_tracks (i : ℕ) (old : Tracks H r i (emitted H r b)) :
    Tracks H r (i + b + 1) (look H r b i) := by
  let g := emitted H r b
  have s := trial_prior H r i b g 0
  have h := (tracks_iff H r _ _).1 (trial_tracks H r i b g 0 old)
  exact (tracks_iff H r _ _).2 (compete _ s h).1

theorem on_tape (i : ℕ) : Tracks H r i (emitted H r b) := by
  induction i with
  | zero => exact fun _ h => (Nat.not_lt_zero _ h).elim
  | succ i ih =>
    refine keep H r _ (f := look H r b i) (fun v t => (cut H r b i v t).symm) ?_
    exact fun j h => look_tracks H r b i ih j (by omega)

theorem budget (i : Fin (T + 2)) (x : P → F2) :
    let g := look H r b i.val
    work i.val g + readCost i.val g ≤ hammingNorm x +
      ∑ j ∈ visible T i.val b, hammingNorm (r j + H *ᵥ (prior i.val (emitted H r b) + x)) := by
  intro g
  let a := emitted H r b
  have s := trial_prior H r i.val b a x
  have h := (tracks_iff H r _ _).1 (trial_tracks H r i.val b a x (on_tape H r b _))
  have t : (chart H T).Agrees i.val g (trial H r i.val b a x) :=
    fun v hv => ((cut H r b i.val) v (Nat.lt_succ_of_lt hv)).symm.trans (s v hv)
  have u := charge H _ t (compete _ s h).2
  rw [trial_work, trial_reads] at u
  exact u

end LatticeSurgery.Seam.Parallel.Initialization.Rolling
