/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Release.Cost
import FTQCLean.FT.AharonovBenOr.Network.Read.Replacement
import FTQCLean.FT.AharonovBenOr.Network.Response.Coherent

/-!
# Masking the entire released circuit

The mask uses the same occupied-leaf enumeration as the stochastic
law. Masked operations are arbitrary replacements, including
replacement of preparations, waits and erasures.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
open PhysicalClock

namespace Release

variable (P : Book G S m) (R : Reader G S m) [Nonempty S] [Nonempty B]

open SignedClock

variable [DecidableEq J]

def physical (r : ℕ) (u : Net G J A B) := (addressed P R r u).packed

theorem physical_numbered {u : Net G J A B} (hn : (executed P R r u).events.Nodup) :
    (physical P R r u).Numbered := by
  apply Net.packed_numbered
  rw [addressed, Net.events_index]
  exact hn.map (address m r (J ⊕ B)).injective

theorem physical_resources (r : ℕ) (u : Net G J A B) :
    (physical P R r u).ticks = (executed P R r u).ticks ∧
    (physical P R r u).space = (executed P R r u).space ∧
    (physical P R r u).events.length = (executed P R r u).events.length ∧
    ((physical P R r u).Timed ↔ (executed P R r u).Timed) := by
  simp [physical, Net.packed, addressed, Net.events_index, Net.ticks_index, Net.space_index,
    Net.timed_index]

variable [Fintype J]

theorem masked_run (u : Net G J A B) (d : Hardware G (Occurrence P R r u))
    (F : Finset (Occurrence P R r u)) :
    let a := address m r (J ⊕ B)
    let b := (addressed P R r u).enumerate
    (physical P R r u).run (enabled (mask (fun _ => .actual) F)) d =
      (executed P R r u).run (flags P R u F) ((d.via b).via a) := by
  intro a b
  let h := flags P R u F ∘ a.symm
  have he (j) (hj : j ∈ (addressed P R r u).events) :
      enabled (mask (fun _ => .actual) F) (b j) = h j := by
    rw [Bool.eq_iff_iff, show h j = flags P R u F (a.symm j) from rfl, struck]
    rw [show address m r (J ⊕ B) (a.symm j) = j from a.apply_symm_apply j]
    conv_rhs => rw [← show (b j).val = j from Net.enumerate_val hj]
    simp [enabled, mask]
  rw [physical, Net.packed, Net.run_index _ _ _ h d he]
  exact Net.run_index _ _ _ _ _ (fun j _ => by simp [h, a])

theorem masked [Finite O] [DecidableEq O] {D : Companion G} (l : P.LocalRule c.cut k)
    (hc : c.Margin) (hr : R.Correct c k) (u : Net G J start B) (hu : Completed D (front u))
    (f : Wire B Q → O) (d : Hardware G (Occurrence P R r u))
    (F : Finset (Occurrence P R r u)) (hg : coarse (locate P R r u) k F = ∅) :
    (physical P R r u).reports d 1 (f ∘ R.ballot r B) (mask (fun _ => .actual) F) =
      u.expected f := by
  rw [Net.reports, masked_run, ← expected u]
  exact Terminal.sparse_replaced l hc hr hu (leaf J B) f ((classified _).mp hg) _

end Release

end

end FTQCLean.AharonovBenOr.LevelReduction
