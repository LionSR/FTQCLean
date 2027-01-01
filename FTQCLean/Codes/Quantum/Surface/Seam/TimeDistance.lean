/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Surface.Seam.TimeHistory

/-!
# Exact parity distance for repeated noisy open-seam readout

Two explanations cheaper in total than the number of rounds share a slice
at which neither altered a report. Equality of its inherited words and the
open-patch distance then determine the incoming parity. Both the temporal
and spatial bounds are attained by explicit histories.
-/

open Matrix Finset Function
open LatticeSurgery.Seam.Noise

namespace LatticeSurgery.Seam.Time

variable {m T : ℕ}

def distance (m T : ℕ) := min (m + 1) (T + 1)

theorem common_clean (h k : History m T) (small : h.cost + k.cost < T + 1) :
    ∃ i, h.flip i = 0 ∧ k.flip i = 0 := by
  by_contra! none
  have atLeast (i : Fin (T + 1)) : 1 ≤ hammingNorm (h.flip i) + hammingNorm (k.flip i) := by
    by_contra! bad
    have l : h.flip i = 0 := hammingNorm_eq_zero.mp (by omega)
    exact none i l (hammingNorm_eq_zero.mp (by omega))
  have b := sum_le_sum (fun i (_ : i ∈ univ) => atLeast i)
  simp only [sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_fin,sum_add_distrib] at b
  change T + 1 ≤ (∑ i, hammingNorm (h.flip i)) + ∑ i, hammingNorm (k.flip i) at b
  unfold History.cost at small
  omega

/-- The decoder need not know the clean slice used in the proof. -/
theorem pair_bound (h k : History m T) (s u : Rows m) (eq : tape h s = tape k u)
    (small : h.cost + k.cost < distance m T) : bit s = bit u := by
  obtain ⟨sd,st⟩ := lt_min_iff.mp small
  obtain ⟨i,hi,ki⟩ := common_clean h k st
  let v := patch (accumulated h i)
  let z := patch (accumulated k i)
  have hit := congrFun eq i
  simp only [tape,hi,ki,add_zero] at hit
  have old : Early.oldWord v = Early.oldWord z := funext fun j => congrFun hit (.inl j)
  have seams : s + syndrome (accumulated h i) = u + syndrome (accumulated k i) :=
    funext fun j => congrFun hit (.inr j)
  have weight (g : History m T) : hammingNorm (patch (accumulated g i)) ≤ g.cost :=
    ((norm_patch _).trans (norm_accumulated g i)).trans (by unfold History.cost; omega)
  have bound : hammingNorm (v + z) < m + 1 :=
    (hammingNorm_add_le v z).trans_lt ((Nat.add_le_add (weight h) (weight k)).trans_lt sd)
  have same := (Early.residual_trivial z v old bound).2
  have p := congrArg bit seams
  rw [seam_bit,seam_bit] at p
  change bit s + mask m ⬝ᵥ v = bit u + mask m ⬝ᵥ z at p
  rw [same] at p
  exact add_right_cancel p

private def injectFirst (T : ℕ) (e : Early.Word m) : History m T :=
  ⟨Pi.single 0 (Sum.elim e (0 : Fin m → F2)),0,0⟩

private theorem inject_acc (T : ℕ) (e : Early.Word m) (i : Fin (T + 1)) :
    accumulated (injectFirst T e) i = Sum.elim e (0 : Fin m → F2) := by
  simp [accumulated,injectFirst,Pi.single_apply]

private theorem inject_cost (T : ℕ) (e : Early.Word m) :
    (injectFirst T e).cost = hammingNorm e := by
  simp only [History.cost,injectFirst,Pi.single_apply,Pi.zero_apply,hammingNorm_zero,
    sum_const_zero,add_zero]
  simp only [apply_ite hammingNorm,hammingNorm_zero,sum_ite_eq',mem_univ,ite_true]
  unfold hammingNorm
  rw [Finset.card_filter,Finset.card_filter]
  simp [Fintype.sum_sum_type]
  rfl

/-- Each upper witness compares a faulty experiment to a fault-free one.
Both latent words will be realized on encoded inputs by the branch theorem. -/
theorem sharp (m T : ℕ) : ∃ (h : History m T) (s u : Rows m),
    tape h s = tape (quiet m T) u ∧ bit s ≠ bit u ∧ h.cost = distance m T := by
  by_cases short : m + 1 ≤ T + 1
  · obtain ⟨e,zero,odd,wt⟩ := (Early.undetected_distance m).2
    let v := Sum.elim e (0 : Fin m → F2)
    refine ⟨injectFirst T e,0,syndrome v,?_,?_,?_⟩
    · rw [tape_quiet]
      funext i
      rw [tape,inject_acc]
      simp only [injectFirst,Pi.zero_apply,add_zero,expected,zero_add]
      change Sum.elim (Early.oldWord e) (syndrome v) = _
      rw [zero]
    · have changeBit : bit (syndrome v) = 1 := (record_parity v).trans odd
      rw [changeBit]
      simp [bit]
    · rw [distance,min_eq_left short,inject_cost,wt]
  · let s := Persistent.rowBit (0 : Row m)
    let f : Rec m := Pi.single (.inr (0 : Row m)) 1
    let h : History m T := ⟨0,fun _ => f,0⟩
    refine ⟨h,s,0,?_,?_,?_⟩
    · rw [tape_quiet]
      funext i j
      cases j <;> simp [h,tape,accumulated,expected,s,f,Persistent.rowBit,Pi.single_apply,
        patch,Early.oldWord,syndrome,F2.add_self]
    · have odd : bit s = 1 := by simp [bit,s,Persistent.rowBit,Pi.single_apply]
      rw [odd]
      simp [bit]
    · simp [h,History.cost,f,hammingNorm_single _ (by decide : (1 : F2) ≠ 0),distance,
        min_eq_right (by omega : T + 1 ≤ m + 1)]

/-- Any supplied raw tape has an explanation: report flips alone suffice.
The minimum ranges jointly over fault histories and the unobserved seam gauge. -/
noncomputable def estimate (o : Tape m T) : History m T × Rows m :=
  argminOn (fun p : History m T × Rows m => p.1.cost) {p | tape p.1 p.2 = o} (by
    refine ⟨(⟨0,o,0⟩,0),?_⟩
    funext i j
    cases j <;> simp [tape,accumulated,expected,patch,Early.oldWord,syndrome])

theorem estimate_fits (o : Tape m T) : tape (estimate o).1 (estimate o).2 = o := by
  change estimate o ∈ {p : History m T × Rows m | tape p.1 p.2 = o}
  unfold estimate
  exact argminOn_mem _ _ _

theorem estimate_cost (h : History m T) (s : Rows m) :
    (estimate (tape h s)).1.cost ≤ h.cost :=
  argminOn_le (fun p : History m T × Rows m => p.1.cost) {p | tape p.1 p.2 = tape h s}
    (show (h,s) ∈ _ from rfl)

noncomputable def decode (o : Tape m T) := bit (estimate o).2

theorem decode_tape (h : History m T) (s : Rows m)
    (radius : 2 * h.cost < distance m T) : decode (tape h s) = bit s :=
  pair_bound _ _ _ _ (estimate_fits (tape h s)) (by have := estimate_cost h s; omega)

end LatticeSurgery.Seam.Time
