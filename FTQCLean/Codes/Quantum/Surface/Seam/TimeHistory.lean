/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Surface.Seam.PatchChannel

/-!
# Time-dependent X and report faults at the open ZZ seam

After attaching fresh plus bridges, each of T+1 slices allows a data X on
any merged site (both patches and bridges). All seam and inherited Z rows
are then measured; each classical bit can flip, including the last round.
A final outgoing patch X can occur after the physical bridge read and frame.
Cost counts one per flipped site per time and one per flipped report.
-/

open Matrix Finset
open LatticeSurgery.Seam.Noise

namespace LatticeSurgery.Seam.Time

variable {m T : ℕ}

abbrev Rec (m : ℕ) := SurfaceMergeZCheck m → F2
abbrev Tape (m T : ℕ) := Fin (T + 1) → Rec m

structure History (m T : ℕ) where
  data : Fin (T + 1) → DataBits m
  flip : Tape m T
  terminal : Early.Word m

def quiet (m T : ℕ) : History m T := ⟨0,0,0⟩

def History.cost (h : History m T) :=
  (∑ i, hammingNorm (h.data i)) + (∑ i, hammingNorm (h.flip i)) + hammingNorm h.terminal

abbrev patch (u : DataBits m) : Early.Word m := u ∘ Sum.inl

def accumulated (h : History m T) (i : Fin (T + 1)) : DataBits m :=
  ∑ j ∈ univ.filter (· ≤ i), h.data j

theorem accumulated_zero (h : History m T) : accumulated h 0 = h.data 0 := by
  simp [accumulated,Finset.filter_eq']

theorem accumulated_succ (h : History m T) (i : Fin T) :
    accumulated h i.succ = h.data i.succ + accumulated h i.castSucc := by
  have eq : (univ.filter (· ≤ i.succ)) = insert i.succ (univ.filter (· ≤ i.castSucc)) := by
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_insert]
    change j.val ≤ i.val + 1 ↔ j = i.succ ∨ j.val ≤ i.val
    rw [Fin.ext_iff]
    change j.val ≤ i.val + 1 ↔ j.val = i.val + 1 ∨ j.val ≤ i.val
    omega
  simp only [accumulated,eq,sum_insert (by simp : i.succ ∉ univ.filter (· ≤ i.castSucc))]

theorem norm_accumulated (h : History m T) (i : Fin (T + 1)) :
    hammingNorm (accumulated h i) ≤ ∑ j, hammingNorm (h.data j) := by
  have bound (S : Finset (Fin (T + 1))) :
      hammingNorm (∑ j ∈ S, h.data j) ≤ ∑ j ∈ S, hammingNorm (h.data j) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S ne ih =>
      simp only [sum_insert ne]
      exact (hammingNorm_add_le _ _).trans (Nat.add_le_add_left ih _)
  exact (bound _).trans (sum_le_sum_of_subset (filter_subset ..))

theorem norm_patch (v : DataBits m) : hammingNorm (patch v) ≤ hammingNorm v := by
  have eq : hammingNorm v = hammingNorm (patch v) + hammingNorm (v ∘ Sum.inr) := by
    simp [patch,hammingNorm,Finset.card_filter,Fintype.sum_sum_type]
  omega

def bit (s : Rows m) := ∑ i, s i

/-- Ideal read word at a slice with cumulative data mask v. The latent
first seam word s indexes the incoming projection, including its gauge. -/
def expected (s : Rows m) (v : DataBits m) : Rec m :=
  Sum.elim (Early.oldWord (patch v)) (s + syndrome v)

def tape (h : History m T) (s : Rows m) : Tape m T :=
  fun i => expected s (accumulated h i) + h.flip i

theorem seam_bit (s : Rows m) (v : DataBits m) :
    bit (s + syndrome v) = bit s + mask m ⬝ᵥ patch v := by
  simp only [bit,Pi.add_apply,sum_add_distrib,record_parity,patch]

theorem cost_quiet (m T : ℕ) : (quiet m T).cost = 0 := by simp [History.cost,quiet]

theorem tape_quiet (s : Rows m) (T : ℕ) :
    tape (quiet m T) s = fun _ => Sum.elim (0 : Early.OldWord m) s := by
  funext i j
  cases j <;> simp [tape,quiet,accumulated,expected,Early.oldWord,patch,syndrome]

end LatticeSurgery.Seam.Time
