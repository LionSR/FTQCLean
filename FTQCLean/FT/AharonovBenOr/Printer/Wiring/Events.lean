/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Transport
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Law

/-!
# The bijection on the live fault ledger

The label types may contain unused names or even be infinite. Only
locations in the physical event lists enter the probability law.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

variable {f : J → ℕ} {g : I → ℕ} {i : A ≃ C} {o : B ≃ D}
    {u : Rows G J A B} {v : Rows G I C D}

theorem event_inverse {a : Net G I C D} (h : (a.events.map g).Perm (List.range n)) :
    ∃ r : ℕ → I, ∀ j ∈ a.events, r (g j) = j := by
  classical
  let p := fun x : a.Live => g x.val
  have hi : Function.Injective p := by
    intro x y e
    exact Subtype.ext (List.inj_on_of_nodup_map (h.nodup_iff.mpr List.nodup_range)
      (List.mem_toFinset.mp x.property) (List.mem_toFinset.mp y.property) e)
  refine ⟨Function.extend p Subtype.val (fun _ => a.has_event.choose), fun j hj => ?_⟩
  exact hi.extend_apply _ _ (⟨j, List.mem_toFinset.mpr hj⟩ : a.Live)

variable [DecidableEq J] [DecidableEq I]

theorem Exchange.locations (h : Exchange u v i o f g n) :
    ∃ e : u.net.Live ≃ v.net.Live, ∀ j, g (e j).val = f j.val := by
  have ha := List.inj_on_of_nodup_map (h.left.nodup_iff.mpr List.nodup_range)
  have hb := List.inj_on_of_nodup_map (h.right.nodup_iff.mpr List.nodup_range)
  have hp := h.left.trans h.right.symm
  have exists_event (j : u.net.Live) : ∃ k : v.net.Live, g k.val = f j.val := by
    have hm := hp.mem_iff.mp (List.mem_map_of_mem (f := f) (List.mem_toFinset.mp j.property))
    obtain ⟨k, hk, he⟩ := List.mem_map.mp hm
    exact ⟨⟨k, List.mem_toFinset.mpr hk⟩, he⟩
  choose e he using exists_event
  have hi : Function.Injective e := by
    intro a b hab
    apply Subtype.ext
    apply ha (List.mem_toFinset.mp a.property) (List.mem_toFinset.mp b.property)
    rw [← he, ← he, hab]
  have hs : Function.Surjective e := by
    intro b
    have hm := hp.mem_iff.mpr (List.mem_map_of_mem (f := g) (List.mem_toFinset.mp b.property))
    obtain ⟨a, ha, heq⟩ := List.mem_map.mp hm
    let x : u.net.Live := ⟨a, List.mem_toFinset.mpr ha⟩
    exact ⟨x, Subtype.ext (hb (List.mem_toFinset.mp (e x).property)
      (List.mem_toFinset.mp b.property) ((he x).trans heq))⟩
  exact ⟨Equiv.ofBijective e ⟨hi, hs⟩, he⟩

theorem same_flags (e : u.net.Live ≃ v.net.Live) (he : ∀ j, g (e j).val = f j.val)
    {r : ℕ → I} (hr : ∀ j ∈ v.net.events, r (g j) = j)
    (F : Finset u.net.Live) (j : J) (hj : j ∈ u.net.events) :
    v.flags (e.finsetCongr F) (r (f j)) = u.flags F j := by
  let x : u.net.Live := ⟨j, List.mem_toFinset.mpr hj⟩
  have hx : r (f j) = (e x).val :=
    (congrArg r (he x).symm).trans (hr _ (List.mem_toFinset.mp (e x).property))
  rw [hx]
  change decide (v.ledger (e x) ∈ (e.finsetCongr F).map v.ledger) =
    decide (u.ledger x ∈ F.map u.ledger)
  simp only [Finset.mem_map', Equiv.finsetCongr_apply]
  change decide (e.toEmbedding x ∈ F.map e.toEmbedding) = decide (x ∈ F)
  simp only [Finset.mem_map']

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
