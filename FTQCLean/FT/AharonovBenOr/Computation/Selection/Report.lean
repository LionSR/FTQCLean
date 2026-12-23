/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selection.Layout

/-!
# The output law on the actual pins of the layout
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script K S S}
    {P : Book G S m} {R : Reader G S m}

open Selector Release

variable [Nonempty S] [Nonempty A] [Nonempty B] [DecidableEq J] [Fintype J]
    [DecidableEq (sites m r (J ⊕ B))] (P : Book G S m) (R : Reader G S m)
    (u : Net G J start (grid Q A)) (p : Net G J (grid Q A) B)
    {a : Net G (sites m r (J ⊕ B)) (region S r B) (region S r B)}
    (x : Q)

variable [Fintype O] [DecidableEq O]

theorem layout_report (hr : RecoveryRange c v)
    (hg : G.Bounded k) (hn : SignedClock.limit n ≤ tolerance Q k (strength m w))
    (hm : (original (bankOut P r u B) (receiving P r p) a).events.Nodup)
    (ht : (original (bankOut P r u B) (receiving P r p) a).Timed)
    (ha : (tail P R r (u.thenDo p)).body = some a)
    (Y : JointBackend (menu G x) H n)
    (q : Y.compiler.Schedule (beforeGates P u p x r a) true)
    (b : Wire A Q) (f : Wire B Q → O)
    (h : StrongTests c v P R (front (chosenRun u x b p)) (Release.leaf J B) w r) :
    (layout P R u p x Y q).Gives b f ((chosenRun u x b p).expected f) Y.threshold
      (2 * amount m w r (Fintype.card (J ⊕ B))) := by
  let _ : Nonempty Q := ⟨x⟩
  let _ := occupied (A := A) (S := S) r
  let _ := Fintype.ofEquiv ((J ⊕ B) × Address m r) (address m r (J ⊕ B)).symm
  let y : Wire (region S r start) Q := fun _ => x
  obtain ⟨t, U, s, ht'⟩ := h.bank ha y f
  have hh := ht'.connected t s _ (slots_once m r (J ⊕ B)) hg hm ht
    (hr.repeatedRead_tp r B) (Net.expected_dist _ _) hn Y q
  rw [atPins] at hh
  exact hh

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
