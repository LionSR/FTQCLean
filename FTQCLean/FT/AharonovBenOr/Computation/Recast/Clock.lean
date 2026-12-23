/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Recast.Slice
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Transport

/-!
# Transferring complete noisy channels between two cuts of one graph
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Recast

variable {E D : Ports} {W : Target.SetUp Q}

open CircuitCode

variable {u : Rows G J A B} {v : Rows G I A B} {f : J → ℕ} {g : I → ℕ}

theorem transfer [Nonempty Q] {w : Net G ℕ A B}
    (h : Reorders w (u.net.index f)) (k : Reorders w (v.net.index g)) (hn : w.events.Nodup)
    (p : ℕ → Bool) (a : J → Bool) (b : I → Bool)
    (ha : ∀ j, p (f j) = a j) (hb : ∀ j, p (g j) = b j)
    {L : Transfer Q A B} (hl : Permitted v b L) : Permitted u a L := by
  have ht := h.ticks.symm.trans k.ticks
  rw [Net.ticks_index, Net.ticks_index] at ht
  have he := (graph_preserved h).symm.trans (graph_preserved k)
  have hs : Synchronized f g u v (Equiv.refl A) (Equiv.refl B) := by
    refine Synchronized.of_diagram (E := A) (t := 0) (z := Sum.inl) (w := Sum.inl)
      ht (h.events.nodup_iff.mp hn) (k.events.nodup_iff.mp hn)
      Sum.inl_injective (fun _ => rfl) ?_ (congrArg Prod.snd he)
    exact congrFun (congrArg Prod.fst he)
  obtain ⟨d, rfl⟩ := hl
  obtain ⟨c, hc⟩ := hs.operate p a b (fun j _ => ha j) (fun j _ => hb j) d
  exact ⟨c, LinearMap.ext fun M => hc M⟩

theorem cuts [Nonempty Q] {w : Net G ℕ A B}
    (h : Reorders w (u.net.index f)) (k : Reorders w (v.net.index g)) (hn : w.events.Nodup)
    (p : ℕ → Bool) (a : J → Bool) (b : I → Bool)
    (ha : ∀ j, p (f j) = a j) (hb : ∀ j, p (g j) = b j)
    (L : Transfer Q A B) : Permitted u a L ↔ Permitted v b L :=
  ⟨transfer k h hn p b a hb ha, transfer h k hn p a b ha hb⟩

end Recast

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
