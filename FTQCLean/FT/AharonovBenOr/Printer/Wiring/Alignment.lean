/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Sync

/-!
# Induction on the common clock of two decoded schedules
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

theorem Synchronized.of_diagram [Nonempty Q] {u : Rows G J A B} {v : Rows G I C D}
    (ht : u.net.ticks = v.net.ticks)
    (hn : (u.net.index f).events.Nodup) (hm : (v.net.index g).events.Nodup)
    {z : A → Tip G ℕ E} {w : C → Tip G ℕ E}
    (hi : Function.Injective z) (hin : ∀ j, z j = w (i j))
    (hout : ∀ j, (diagram (u.net.index f) t z).1 j = (diagram (v.net.index g) t w).1 (o j))
    (he : (diagram (u.net.index f) t z).2 = (diagram (v.net.index g) t w).2) :
    Synchronized f g u v i o := by
  induction u generalizing C D t with
  | last u hu =>
    cases v with
    | last v hv => exact .last (TickMatch.of_diagram hu hv hn hi hin hout he)
    | cons v hv r =>
      have hp := r.net.ticks_pos
      rw [Rows.net, Rows.net, Net.ticks] at ht
      omega
  | cons u hu s ih =>
    cases v with
    | last v hv =>
      have hp := s.net.ticks_pos
      rw [Rows.net, Rows.net, Net.ticks] at ht
      omega
    | cons v hv r =>
      rw [Rows.net, Rows.net, Net.ticks, Net.ticks, hu, hv] at ht
      simp only [Rows.net, Net.index, Net.events] at hn hm
      obtain ⟨ha, hs, _⟩ := List.nodup_append.mp hn
      obtain ⟨hb, hr, _⟩ := List.nodup_append.mp hm
      have tu := (u.ticks_index f).trans hu
      have tv := (v.ticks_index g).trans hv
      have first : (diagram (u.index f) t z).2 = (diagram (v.index g) t w).2 := by
        rw [← front_tick _ (s.net.index f) tu, ← front_tick _ (r.net.index g) tv]
        exact congrArg (Multiset.filter (fun p : Node G ℕ E => p.1 = t)) he
      obtain ⟨p, hp⟩ := middle_order tu tv ha hb first
      refine .cons (TickMatch.of_diagram hu hv ha hi hin hp first) ?_
      simp only [Rows.net, Net.index, diagram, tu, tv, first] at he hout
      exact ih (add_left_cancel ht) hs hr (unique_pins _ ha t z) hp hout (add_left_cancel he)

variable {u : Rows G J A B} {v : Rows G I C D}

theorem Synchronized.resources (h : Synchronized f g u v i o) :
    v.net.Timed ∧ u.net.space = v.net.space := by
  induction h with
  | last a => exact ⟨a.timed, a.space⟩
  | cons a _ ih =>
    exact ⟨⟨a.timed, ih.1⟩, congrArg₂ max a.space ih.2⟩

theorem Synchronized.local_channels (h : Synchronized f g u v i o)
    (a : Bool) (d : Hardware G ℕ) :
    SameChannel (u.net.run (fun _ => a) (d.via f)) (v.net.run (fun _ => a) (d.via g)) i o := by
  induction h with
  | last k => exact k.run a d
  | cons k _ ih => exact (k.run a d).seq ih

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
