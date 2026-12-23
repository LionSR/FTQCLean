/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Reserve.Parallel

/-!
# Active rectangles for arbitrary incoming data and larger spread
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Target

variable {W : SetUp Q}

namespace Definition20

variable (h : Definition20 (alphabet W) W S q ℓ) [Nonempty S]

def armed (g : W.letters) :=
  rectangle h.reserved (h.step g) h.universal.fan_in

theorem armed_timed (g : W.letters) : (h.armed g).Timed := by
  let _ := h.universal.fan_in
  exact ⟨parallel_timed h.reserved_timed W.arity, h.step_timed g⟩

open Reserve

theorem armed_step_at (g : W.letters) (hl : 1 < ℓ) (hq : ℓ ≤ q) (hk : k ≤ ℓ)
    (hc : n = 0 ∨ (k + 1) * ℓ ≤ q)
    {Y : Space Q W.arity W.arity} (hg : g.val.val ∈ Y) (hn : n ≤ 1)
    {M : Act Q (grid W.arity S) (grid W.arity S)} (hm : Branch (h.armed g) n M) :
    blocks M ∈ rectangleSpace h.code k (n * ℓ) Y := by
  let _ := h.universal.fan_in
  obtain ⟨a, b, P, R, rfl, hp, hr, rfl⟩ := hm
  obtain ⟨w, L, T, he, hL, ht, hv⟩ :=
    h.reserved_parallel_at W.arity hl hq hk (hc.imp_left (fun _ => by omega))
      (by omega) hp
  have hm' : (run h g).act b (blocks R) := ⟨R, hr, rfl⟩
  rw [blocks_mul, hv, ← Matrix.mul_assoc]
  refine rectangleSpace.of_sent ?_ hL
  suffices hh : blocks R * bank (fun i => outputBlock (T i)) ∈
      (cut h.code ((a + b) * ℓ)).sent (ray g.val.val) by
    refine Submodule.span_mono ?_ hh
    rintro _ ⟨U, V, hu, hv, rfl⟩
    obtain ⟨z, rfl⟩ := Submodule.mem_span_singleton.mp hv
    exact ⟨U, _, hu, Y.smul_mem z hg, rfl⟩
  by_cases ha : a = 0
  · subst a
    simp only [zero_mul] at he
    rw [zero_add]
    exact disturbed h hl hm' ht (by omega : b + ∑ i, w i ≤ b) le_rfl
      ((Nat.mul_le_mul_right ℓ (show b ≤ 1 by omega)).trans (by simpa using hq))
  have hb : b = 0 := by omega
  subst b
  refine sent_exact (restored h g hm' ht (fun i => ?_)) _
  have hi := (single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans he.le
  exact hi.trans ((Nat.mul_le_mul_right ℓ (show a ≤ 1 by omega)).trans (by simpa using hq))

theorem armed_step (g : W.letters) (hl : 1 < ℓ) (hq : (ℓ + 1) * ℓ ≤ q)
    {Y : Space Q W.arity W.arity} (hg : g.val.val ∈ Y) (hn : n ≤ 1)
    {M : Act Q (grid W.arity S) (grid W.arity S)} (hm : Branch (h.armed g) n M) :
    blocks M ∈ rectangleSpace h.code ℓ (n * ℓ) Y :=
  h.armed_step_at g hl ((Nat.le_mul_of_pos_left ℓ (Nat.succ_pos ℓ)).trans hq)
    le_rfl (Or.inr hq) hg hn hm

end Definition20

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
