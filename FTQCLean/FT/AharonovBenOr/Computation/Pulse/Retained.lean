/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Pulse.Compare
import FTQCLean.FT.AharonovBenOr.Network.Basis.Paid

/-!
# Hiding the spare circuit while retaining the actual discard addresses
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

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script H S S}
    {P : Book G S m} {R : Reader G S m}

open Entrance

variable [DecidableEq J] [Fintype J] [Nonempty Q] [Nonempty S] [Nonempty A] [Nonempty B]
    {L : Reader G S m} {e : A ↪ J} {o : B ↪ J} {u : Net G J A B} {D : Companion G}

def Retains (c : Code Q S) (v : Script H S S) (P : Book G S m) (L : Reader G S m)
    (u : Net G J A B) (e : A ↪ J) (t : Chain m w r (gates e)) :=
  ∃ (D : Companion G) (C : Ports) (o : B → C) (y : Net G J A C) (p : J → Bool),
    P.Aligned D ∧ y.Simple ∧ Shadow D id o u y ∧
    (∀ i ∈ u.events, p i) ∧ (∀ i, p (e i)) ∧ Loaded c v P L y e p t

omit [Nonempty B] in
theorem Retains.compares {t : Chain m w r (gates e)}
    (h : Retains c v P L u e t) (hr : RecoveryRange c v) :
    Compares c v P L u e t := by
  obtain ⟨_, _, _, _, _, ha, hy, hx, hu, he, h⟩ := h
  exact h.compare hr hy hx ha hu he

theorem retention_recursion (hc : Corrects c q v)
    (hl : 1 < ℓ) (hk : ℓ ≤ q) (hp : Holds P c ℓ) (hd : Careful L c)
    (hw : Bounded G w) (h₁ : 1 ≤ w) (hs : P.Schedule d b) (ha : P.Aligned D)
    (r : ℕ) (hu : Completed D u) (hn : Paid e (Terminal.root G o) u) :
    ∃ t : Chain m w r (gates e), Retains c v P L u e t := by
  let i := Classical.arbitrary B
  let p := fun j => decide (j ≠ o i)
  have he (a) : p (e a) := decide_eq_true (show e a ≠ o i from hn.sep a i)
  have hc' (j) (hj : j ∈ u.events) : p j := by
    change decide (j ≠ o i) = true
    refine decide_eq_true (fun hj' => ?_)
    exact hn.right.fresh i (hj' ▸ hj)
  obtain ⟨C, f, y, hy, hx⟩ := hu
  obtain ⟨z, hz, hz', hm⟩ := hide_spares hx hy (o i) (by simp [p] : p (o i) = false)
  rw [List.filter_eq_self.mpr hc'] at hm
  have hh : Present z e p := ⟨he, by rw [hm]; exact hn.right.once, fun a => by
    rw [hm]
    exact hn.fresh a⟩
  obtain ⟨t, ht⟩ := input_recursion hc hl hk hp hd hw h₁ hs r z e hh
  exact ⟨t, D, C, f, z, p, ha, hz', hz, hc', he, ht⟩

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
