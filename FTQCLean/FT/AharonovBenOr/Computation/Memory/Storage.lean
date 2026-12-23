/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Memory.Grid
import FTQCLean.FT.AharonovBenOr.Computation.Memory.Cost
import FTQCLean.FT.AharonovBenOr.Computation.Memory.Parallel

/-!
# The executed delay circuit and its simultaneous error certificate
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Stored

variable {x a : Q}

namespace Relay

variable (z : Relay x t) (S : Ports)

def coding (b : Wire S Q) : Wire (grid z.pins S) Q := fun i => b i.2

def tests : Family (S × z.names) S where
  dom _ := z.names
  event _ := z.bad
  embed i := label S z.names i
  apart _ _ h _ _ e := h (Prod.mk.inj e).1

def flags (F : Finset (S × z.names)) : Finset S := (z.tests S).flags F

theorem flag (F : Finset (S × z.names)) (i : S) :
    i ∈ z.flags S F ↔ z.bad (cut (label S z.names i) F) := by
  simp only [flags, Family.flags, mem_filter, mem_univ, true_and]
  rfl

variable [Nonempty S]

def net : Circuit x (S × z.names) (grid z.pins S) S :=
  (spread z.circuit S).net.wires (.refl _)
    ⟨fun i => ((), i), Prod.snd, fun _ => rfl, fun _ => rfl⟩

theorem timed_net : (z.net S).Timed := (spread z.circuit S).timed z.timed

theorem once_net : (z.net S).events.Nodup := spread_once z.circuit S z.once

theorem clock_net : (z.net S).ticks = t := (spread z.circuit S).time.trans z.clock

theorem width_net : (z.net S).space ≤ Fintype.card S * allowance t :=
  (spread z.circuit S).width.trans_le (Nat.mul_le_mul_left _ z.width)

theorem volume_net : (z.net S).events.length ≤ Fintype.card S * allowance t := by
  apply le_trans (List.Nodup.length_le_card (z.once_net S))
  rw [Fintype.card_prod]
  exact Nat.mul_le_mul_left _ z.slots

theorem delivers (b : Wire S Q) {F : Finset (S × z.names)}
    {h : S × z.names → Bool} (hd : Hits F h)
    {M : Act Q S (grid z.pins S)} (hm : M ∈ (z.net S).path h)
    {c : Wire S Q} (he : M c (z.coding S b) ≠ 0) :
    ∀ i ∉ z.flags S F, c i = b i := by
  obtain ⟨N, hn, rfl⟩ := hm
  let d : Wire (grid one S) Q := fun i => c i.2
  have hh : N d (z.coding S b) ≠ 0 := he
  intro i hi
  obtain ⟨L, hl, hh'⟩ := bunch_entry ((spread z.circuit S).paths h hn) hh i
  have hj : Hits (cut (label S z.names i) F) (h ∘ label S z.names i) :=
    fun j hj => mem_filter.mpr ⟨mem_univ _, hd _ hj⟩
  have hp := z.works _ (mt (z.flag S F i).mpr hi) _ hj
  exact pass_support _ z.circuit (a := b i) (p := fun _ => True) (fun _ _ => rfl)
    hl hh' () hp

end Relay

end Stored

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
