/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.Program.Dilation
import FTQCLean.FT.AharonovBenOr.Network.Implementation.Contract
import FTQCLean.FT.AharonovBenOr.Network.Induction.Tagging

/-!
# Bringing a finite script to a common time

Wait on its inputs or on its outputs. This choice also handles
rectangular channels such as adding or discarding a register.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section


variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

namespace Script

structure Charge (u : Script G A B) (w t : ℕ) : Prop where
  timed : u.Timed
  space : u.space ≤ w
  time : u.ticks ≤ t
  size : u.events.length ≤ t

def Pulse (G : Alphabet Q) (A : Ports) (w : ℕ) : Prop :=
  ∃ h : Script G A A, h.Charge w w ∧ h.ticks = 1 ∧ h.ideal.map = LinearMap.id

theorem Charge.mono {u : Script G A B} (h : u.Charge w t) (hw : w ≤ d) (ht : t ≤ s) :
    u.Charge d s := ⟨h.timed, h.space.trans hw, h.time.trans ht, h.size.trans ht⟩

theorem Pulse.mono (h : Pulse G A w) (hw : w ≤ d) : Pulse G A d := by
  obtain ⟨u, hu, ha⟩ := h
  exact ⟨u, hu.mono hw hw, ha⟩

theorem ideal_then (u : Script G A B) (v : Script G B C) :
    (u.thenDo v).ideal.map = v.ideal.map.comp u.ideal.map :=
  LinearMap.ext (KrausFamily.map_comp v.ideal u.ideal)

variable {u : Script G A B}

theorem Charge.thenDo {v : Script G B C} (hu : u.Charge w t) (hv : v.Charge w s) :
    Charge (u.thenDo v) w (t + s) := by
  refine ⟨⟨hu.timed, hv.timed⟩, max_le hu.space hv.space,
    Nat.add_le_add hu.time hv.time, ?_⟩
  rw [Net.events, List.length_append]
  exact Nat.add_le_add hu.size hv.size

theorem Charge.wait (hu : u.Charge w t) (h : Pulse G A w ∨ Pulse G B w) (n : ℕ) :
    ∃ v : Script G A B, v.Charge w (t + n * w) ∧
      v.ticks = u.ticks + n ∧ v.ideal.map = u.ideal.map := by
  induction n with
  | zero => exact ⟨u, by simpa using hu, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨v, hv, ht, he⟩ := ih
    rw [Nat.succ_mul, ← Nat.add_assoc]
    rcases h with ⟨a, ha, h₁, h₂⟩ | ⟨a, ha, h₁, h₂⟩
    · rw [add_comm _ w]
      refine ⟨a.thenDo v, ha.thenDo hv, ?_, ?_⟩
      · rw [Net.ticks, ht, h₁]
        omega
      rw [ideal_then, h₂, LinearMap.comp_id, he]
    refine ⟨v.thenDo a, hv.thenDo ha, ?_, ?_⟩
    · rw [Net.ticks, ht, h₁]
      omega
    rw [ideal_then, h₂, LinearMap.id_comp, he]

def slots (w t : ℕ) : ℕ := t + t * w

theorem Charge.pad (hu : u.Charge w t) (h : Pulse G A w ∨ Pulse G B w) :
    ∃ v : Script G A B, v.Charge w (slots w t) ∧ v.ticks = t ∧ v.ideal.map = u.ideal.map := by
  obtain ⟨v, hv, ht, he⟩ := hu.wait h (t - u.ticks)
  exact ⟨v, hv.mono le_rfl (Nat.add_le_add_left (Nat.mul_le_mul_right w
    (Nat.sub_le _ _)) _), ht.trans (Nat.add_sub_of_le hu.time), he⟩

end Script

end

end FTQCLean.AharonovBenOr.LevelReduction
