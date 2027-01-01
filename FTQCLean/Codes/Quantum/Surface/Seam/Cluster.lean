/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Surface.Seam.Detectors

/-!
# Incoming-parity disagreements contain a large connected witness

Fixing the observed tape fixes its first seam word but leaves the candidate
latent gauge free. Consequently every history in its detector coset is
admissible. The exact raw-tape minimizer is minimum on this entire coset,
regardless of tie choices. Switching an isolated component preserves the
full raw tape after recomputing the latent word.
-/

open Finset Matrix
open LatticeSurgery.Seam.Noise

namespace LatticeSurgery.Seam.Time.Detector

variable {m T : ℕ}

private theorem parity_disagrees (h k : History m T) (s u : Rows m)
    (eq : tape h s = tape k u) (bad : bit s ≠ bit u) :
    L m T *ᵥ (pack h + pack k) ≠ 0 := by
  intro zero
  have a := first_parity h s
  have b := first_parity k u
  rw [eq,b] at a
  have e := congrFun zero ()
  rw [mulVec_add,Pi.add_apply,Pi.zero_apply] at e
  have same : (L m T *ᵥ pack h) () = (L m T *ᵥ pack k) () := by
    simpa using (add_right_cancel (b := (L m T *ᵥ pack k) ())
      (e.trans (CharTwo.add_self_eq_zero _).symm))
  rw [same] at a
  exact bad (add_right_cancel a.symm)

theorem distance_ge (m T : ℕ) : (problem m T).DistGE (distance m T) := by
  intro f log
  let o : Tape m T := tape (quiet m T) 0
  have q : pack (quiet m T) = 0 := by
    funext x
    rcases x with (_|_)|_ <;> rfl
  have fit : tape (history f) (seed (history f) o) = o := by
    apply (fits_iff ..).2
    rw [pack_history,show differences o = _ from differences_tape (quiet m T) 0,q,mulVec_zero]
    exact log.1
  by_contra! small
  have low : (history f).cost + (quiet m T).cost < distance m T := by
    rw [cost_quiet,add_zero,← norm_pack,pack_history]
    exact small
  have parity := pair_bound _ _ _ _ fit low
  have a := first_parity (history f) (seed (history f) o)
  rw [fit,parity,first_parity (quiet m T) 0,q,mulVec_zero,Pi.zero_apply,pack_history] at a
  exact log.2 (funext fun () => add_left_cancel a.symm)

open scoped Classical in
/-- A null component can be toggled on a fitting estimate even at the first
seam and last noisy read. The new latent seam word comes from the observed
first slice. -/
theorem switch_component (o : Tape m T) (a b : Slot m T → F2)
    (ha : H m T *ᵥ a = differences o) (hb : H m T *ᵥ b = differences o)
    (C : Finset (Slot m T))
    (isolated : ∀ u ∈ C, ∀ v ∈ F2.support (a + b) \ C, ¬ (problem m T).adjGraph.Adj u v) :
    let h := history (b + F2.restrict C (a + b))
    tape h (seed h o) = o := by
  classical
  apply (fits_iff ..).2
  rw [pack_history,mulVec_add]
  have null : (problem m T).H *ᵥ (a + b) = 0 := by
    change H m T *ᵥ (a + b) = 0
    rw [mulVec_add,ha,hb,F2.vec_add_self]
  have sub := (problem m T).mulVec_eq_zero_of_component null isolated
  change H m T *ᵥ F2.restrict C (a + b) = 0 at sub
  rw [sub,add_zero,hb]

/-- On the observed detector class, use exactly the minimizer selected by
the raw-tape decoder. The canonical syndrome decoder fills unrelated
classes only to apply the existing Peierls component theorem. -/
private noncomputable def anchored (o : Tape m T) : Decoder (problem m T) := by
  classical
  exact ⟨fun z => if z = differences o then pack (estimate o).1
    else (problem m T).minWeightDecoder.decode z⟩

private theorem anchored_min (o : Tape m T) : (anchored o).IsMinWeight := by
  classical
  have ok := (differences_tape (estimate o).1 (estimate o).2).symm
  rw [estimate_fits] at ok
  have canon := (problem m T).isMinWeight_minWeightDecoder
  constructor
  · intro f
    by_cases hit : (problem m T).H *ᵥ f = differences o
    · simp only [anchored,hit,ite_true]
      exact ok
    · simpa [anchored,hit] using canon.1 f
  · intro f e same
    by_cases hit : (problem m T).H *ᵥ f = differences o
    · have eq : tape (history e) (seed (history e) o) = o := by
        apply (fits_iff ..).2
        rw [pack_history]
        exact same.trans hit
      have wt := estimate_cost (history e) (seed (history e) o)
      rw [eq,← norm_pack (history e),pack_history] at wt
      simpa [anchored,hit,norm_pack] using wt
    · simpa [anchored,hit] using canon.2 f e same

open scoped Classical in
/-- A logical component of the actual/estimated disagreement that can be
switched by `switch_component`. Every vertex counts a distinct charged slot. -/
structure Witness (a b : Slot m T → F2) (C : Finset (Slot m T)) : Prop where
  subset : C ⊆ F2.support (a + b)
  connected : (problem m T).adjGraph.IsConnectedFinset C
  isolated : ∀ u ∈ C, ∀ v ∈ F2.support (a + b) \ C, ¬ (problem m T).adjGraph.Adj u v
  logical : (problem m T).IsLogical (F2.restrict C (a + b))
  size : distance m T ≤ C.card
  half : C.card ≤ 2 * (C ∩ F2.support a).card

private theorem component_of_failure (dec : Decoder (problem m T)) (minimum : dec.IsMinWeight)
    (a b : Slot m T → F2) (sel : dec.decode ((problem m T).H *ᵥ a) = b)
    (wrong : L m T *ᵥ (a + b) ≠ 0) : ∃ C, Witness a b C := by
  classical
  have consistent := minimum.1 a
  rw [sel] at consistent
  have log : (problem m T).IsLogical (a + b) :=
    ⟨by rw [mulVec_add,consistent,F2.vec_add_self],wrong⟩
  obtain ⟨C,sub,conn,iso,nontrivial⟩ := (problem m T).exists_connected_logical_component log
  have size := distance_ge m T _ nontrivial
  rw [F2.hammingNorm_restrict_of_subset sub] at size
  have half := minimum.isClusterHalving.2 a C
  rw [sel] at half
  exact ⟨C,sub,conn,iso,nontrivial,size,half sub iso⟩

/-- Uniform in the unobserved gauge and in the raw minimizer's tie choices. -/
theorem witness (h : History m T) (s : Rows m) (bad : decode (tape h s) ≠ bit s) :
    ∃ C, Witness (pack h) (pack (estimate (tape h s)).1) C := by
  classical
  let o := tape h s
  apply component_of_failure (anchored o) (anchored_min o)
  · simp [anchored,problem,← differences_tape h s,o]
  · exact parity_disagrees h _ s _ (estimate_fits o).symm (Ne.symm bad)

/-- Minimize the same charged slots directly on the local detector syndrome. -/
noncomputable def correction (o : Tape m T) : History m T :=
  history ((problem m T).minWeightDecoder.decode (differences o))

theorem correction_spec (o : Tape m T) :
    tape (correction o) (seed (correction o) o) = o ∧
    (correction o).cost = (estimate o).1.cost := by
  have p := (problem m T).isMinWeight_minWeightDecoder
  let e := pack (estimate o).1
  have fit : (problem m T).H *ᵥ e = differences o := by
    exact ((differences_tape (estimate o).1 (estimate o).2).symm.trans
      (congrArg differences (estimate_fits o)))
  have same := p.1 e
  have low := p.2 e e rfl
  rw [fit] at same low
  have fits : tape (correction o) (seed (correction o) o) = o := by
    apply (fits_iff ..).2
    rw [correction,pack_history]
    exact same
  refine ⟨fits,le_antisymm ?_ ?_⟩
  · rw [← norm_pack (correction o),correction,pack_history,← norm_pack]
    exact low
  · simpa only [fits] using estimate_cost (correction o) (seed (correction o) o)

/-- Read the latent parity from the first reported seam word after fitting
the differences. This estimator need not break ties like the raw minimizer. -/
noncomputable def localDecode (o : Tape m T) := bit (seed (correction o) o)

theorem local_witness (h : History m T) (s : Rows m) (bad : localDecode (tape h s) ≠ bit s) :
    ∃ C, Witness (pack h) (pack (correction (tape h s))) C := by
  let o := tape h s
  apply component_of_failure _ (problem m T).isMinWeight_minWeightDecoder
  · simp only [correction,pack_history,differences_tape]
    rfl
  · exact parity_disagrees h _ s _ (correction_spec o).1.symm (Ne.symm bad)

end LatticeSurgery.Seam.Time.Detector
