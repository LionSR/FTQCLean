/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Storage.FaultHistories
import FTQCLean.FT.Reliability.Storage.IdleRegister
import FTQCLean.Quantum.Code.Subsystem.CleanQubit

/-!
# Restoring a clean qubit without a reset

On the active part of the register, suppose the noisy gauge is at most
twice the initial gauge dimension. During a group of rounds the inactive
part can grow from a ball of radius r to one of radius r + t, where t is
the total number of allowed faults. Increasing the radius once more,
until the volume doubles, makes room to restore the initial active code
by a unitary on the joint register. Inductively the same active code
suffices for a sequence of such groups.
-/

open Matrix OperatorQEC
open scoped Kronecker

namespace Reliability.ExactMemory.LocalFaults

open Harper

variable {ι η A G H : Type} [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype G] [DecidableEq G]
  [Fintype H] [DecidableEq H] {r g b t w : ℕ} {ts : List ℕ}
  {W : Matrix (Word ι) (A × G) ℂ} {V : Matrix (Word ι) (A × H) ℂ}

/-- For one group of rounds, leave the register alone throughout.
The final support bound is expressed in units of logical dimension. -/
theorem Carries.stores (h : Carries W V t) (hw : Wᴴ * W = 1) (hv : Vᴴ * V = 1)
    (ht : ts.sum ≤ t) (hg : 0 < g) (hi : g ≤ Fintype.card G) (ho : Fintype.card H ≤ b) :
    Stores A g (ts.map (round ι)) b := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card (Fin g) ≤
    Fintype.card G by simpa)
  let L := basisInclusion e
  let W' := W * ((1 : Matrix A A ℂ) ⊗ₖ L)
  have hw' : W'ᴴ * W' = 1 := IsIsometry.mul _ _ hw
    (IsIsometry.kronecker _ _ (by simp [IsIsometry]) (basisInclusion_isIsometry e))
  let : Nonempty (Fin g) := ⟨⟨0, hg⟩⟩
  obtain ⟨R, hr, hm⟩ := (wait ι ts).realize
  have hc : Transmits R W' V := by
    refine transmits_of_kraus hw' hv hr.tp (fun i ↦ ?_)
    obtain ⟨B, he⟩ := h _ (siteErrors_mono ht (waiting (hm i)))
    exact ⟨B * L, by unfold W'; rw [← Matrix.mul_assoc, he, Matrix.mul_assoc,
      ← mul_kronecker_mul, Matrix.one_mul]⟩
  exact ⟨hg, W', R, hw', hr, hc.correctable hv, hc.outputRank_le.trans
    (by rw [Fintype.card_prod]; exact Nat.mul_le_mul_left _ ho)⟩

/-- A single auxiliary qubit in the active code can be restored by
paying for a doubling of the idle ball. The total width stays fixed. -/
theorem Carries.recycle (h : Carries W V t) (hw : Wᴴ * W = 1) (hv : Vᴴ * V = 1)
    (hc : Fintype.card H ≤ 2 * Fintype.card G) (ht : ts.sum ≤ t) (hg : 0 < g)
    (hi : g ≤ Fintype.card G * hammingBallCard 2 (Fintype.card η) r)
    (hd : 2 * hammingBallCard 2 (Fintype.card η) (r + t) ≤
      hammingBallCard 2 (Fintype.card η) b) :
    Stores A g (ts.map (round (ι ⊕ η)))
      (Fintype.card G * hammingBallCard 2 (Fintype.card η) b) := by
  refine (h.idle η r).stores (withBall_iso hw r) (withBall_iso hv _) ht hg ?_ ?_
  · rwa [Fintype.card_prod, card_ball]
  rw [Fintype.card_prod, card_ball]
  exact (Nat.mul_le_mul_right _ hc).trans
    (by rw [Nat.mul_comm 2, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hd)

variable [Nonempty G]

/-- Repeat the procedure. Every group has total fault budget at most t.
The input gauge can be any dimension that fits in the initial ball.
There are no restrictions on where in the register the errors occur. -/
theorem Carries.groups (h : Carries W V t) (hw : Wᴴ * W = 1) (hv : Vᴴ * V = 1)
    (hc : Fintype.card H ≤ 2 * Fintype.card G) (hwid : 0 < w)
    (groups : List (List ℕ)) (ht : ∀ l ∈ groups, l.sum ≤ t) (hg : 0 < g)
    (hi : g ≤ Fintype.card G * hammingBallCard 2 (Fintype.card η) r)
    (hb : (r + groups.length * (t + w)) * (2 * w + 1) ≤ w * Fintype.card η) :
    Reliable A (ι ⊕ η) g groups.flatten := by
  induction groups generalizing r g with
  | nil =>
    have he := (h.idle η r).stores (withBall_iso hw r) (withBall_iso hv _)
      (ts := []) (by simp) hg (by rwa [Fintype.card_prod, card_ball]) le_rfl
    obtain ⟨hg, W', R, hw', hr, hc', _⟩ := he
    exact reliable_iff.mpr ⟨hg, W', R, hw', hr, hc'⟩
  | cons l ls ih =>
    let s := r + t + w
    have hh : (s + ls.length * (t + w)) * (2 * w + 1) ≤ w * Fintype.card η := by
      rw [List.length_cons, Nat.succ_mul] at hb
      rwa [show s + ls.length * (t + w) = r + (ls.length * (t + w) + (t + w)) by
        unfold s; omega]
    have hs : s * (2 * w + 1) ≤ w * Fintype.card η :=
      (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans hh
    have hf := h.recycle hw hv hc (ht l List.mem_cons_self) hg hi (double_ball hwid hs)
    have hpos : 0 < Fintype.card G * hammingBallCard 2 (Fintype.card η) s :=
      Nat.mul_pos Fintype.card_pos (hammingBallCard_pos _ _ _)
    have tail := ih (fun q hq ↦ ht q (List.mem_cons_of_mem _ hq)) hpos le_rfl hh
    rw [List.flatten_cons, reliable_iff, protects_iff, List.map_append]
    exact hf.append (protects_iff.mp tail.protects)

end Reliability.ExactMemory.LocalFaults
