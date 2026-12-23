/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Basis.Law
import FTQCLean.FT.AharonovBenOr.Network.Response.Coherent

/-!
# Masking the combined circuit for the signed fault expansion

This enumeration is the same as for the stochastic law. Its
operational use here permits replacement of the entire marked
vertex, including a gate acting on the raw input.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
open PhysicalClock

namespace Entrance

variable (P : Book G S m) (L R : Reader G S m) [Nonempty S] [Nonempty A] [Nonempty B]

open SignedClock

variable [DecidableEq J]

def physical (r : ℕ) (u : Net G J A B) := (addressed P L R r u).packed

theorem physical_numbered {u : Net G J A B} (hn : (executed P L R r u).events.Nodup) :
    (physical P L R r u).Numbered := by
  apply Net.packed_numbered
  rw [addressed, Net.events_index]
  exact hn.map (address m r ((J ⊕ A) ⊕ B)).injective

theorem physical_resources (r : ℕ) (u : Net G J A B) :
    (physical P L R r u).ticks = (executed P L R r u).ticks ∧
    (physical P L R r u).space = (executed P L R r u).space ∧
    (physical P L R r u).events.length = (executed P L R r u).events.length ∧
    ((physical P L R r u).Timed ↔ (executed P L R r u).Timed) := by
  simp [physical, Net.packed, addressed, Net.events_index, Net.ticks_index, Net.space_index,
    Net.timed_index]

variable [Fintype J]

theorem masked_run (u : Net G J A B) (d : Hardware G (Occurrence P L R r u))
    (F : Finset (Occurrence P L R r u)) :
    let a := address m r ((J ⊕ A) ⊕ B)
    let b := (addressed P L R r u).enumerate
    (physical P L R r u).run (enabled (mask (fun _ => .actual) F)) d =
      (executed P L R r u).run (flags P L R u F) ((d.via b).via a) := by
  intro a b
  let h := flags P L R u F ∘ a.symm
  have he (j) (hj : j ∈ (addressed P L R r u).events) :
      enabled (mask (fun _ => .actual) F) (b j) = h j := by
    rw [Bool.eq_iff_iff, show h j = flags P L R u F (a.symm j) from rfl, struck]
    rw [show address m r ((J ⊕ A) ⊕ B) (a.symm j) = j from a.apply_symm_apply j]
    conv_rhs => rw [← show (b j).val = j from Net.enumerate_val hj]
    simp [enabled, mask]
  rw [physical, Net.packed, Net.run_index _ _ _ h d he]
  exact Net.run_index _ _ _ _ _ (fun j _ => by simp [h, a])

theorem masked [Finite O] [DecidableEq O] {D : Companion G} (l : P.LocalRule c.cut k)
    (hc : c.Margin) (hl : L.Writes c k) (hr : R.Correct c k) (hp : P.Aligned D)
    (u : Net G J A B) (hu : Completed D (front u))
    (a : Wire A Q) (f : Wire B Q → O) (d : Hardware G (Occurrence P L R r u))
    (F : Finset (Occurrence P L R r u)) (hg : coarse (locate P L R r u) k F = ∅) :
    (physical P L R r u).reports d (density (repetition S r a))
      (f ∘ R.ballot r B) (mask (fun _ => .actual) F) =
      expected u a f := by
  rw [Net.reports, masked_run, ← expected_front u]
  exact sparse_replaced l hc hl hr hp hu (initial J A B) (final J A B) a f
    ((classified _).mp hg) _

end Entrance

end

end FTQCLean.AharonovBenOr.LevelReduction
