/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Factors
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Masks
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Slices

/-!
# Matching time slices with heterogeneous wire and location types
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

structure TickMatch (f : J → ℕ) (g : I → ℕ) (u : Net G J A B) (v : Net G I C D)
    (i : A ≃ C) (o : B ≃ D) : Prop where
  timed : v.Timed
  space : u.space = v.space
  run : ∀ (h : Bool) (d : Hardware G ℕ),
    SameChannel (u.run (fun _ => h) (d.via f)) (v.run (fun _ => h) (d.via g)) i o
  strikes : ∀ (m : ℕ → Bool) (a : J → Bool) (b : I → Bool),
    (∀ j ∈ u.events, m (f j) = a j) → (∀ j ∈ v.events, m (g j) = b j) →
    ∀ j, u.struck a j = v.struck b (o j)

variable {f : J → ℕ} {g : I → ℕ} {i : A ≃ C} {o : B ≃ D}

theorem TickMatch.of_diagram [Nonempty Q] {u : Net G J A B} {v : Net G I C D}
    (hu : u.ticks = 1) (hv : v.ticks = 1)
    (hn : (u.index f).events.Nodup)
    {z : A → Tip G ℕ E} {w : C → Tip G ℕ E}
    (hi : Function.Injective z) (hin : ∀ j, z j = w (i j))
    (hout : ∀ j, (diagram (u.index f) t z).1 j = (diagram (v.index g) t w).1 (o j))
    (he : (diagram (u.index f) t z).2 = (diagram (v.index g) t w).2) :
    TickMatch f g u v i o := by
  have ha := (u.ticks_index f).trans hu
  have hb := (v.ticks_index g).trans hv
  obtain ⟨_, hs⟩ := slice_resources (u.index f) ha t z
  obtain ⟨ht, hr⟩ := slice_resources (v.index g) hb t w
  rw [Net.space_index, he, ← hr, Net.space_index] at hs
  refine ⟨(v.timed_index g).mp ht, hs, ?_, ?_⟩
  · intro h d
    rw [← u.run_index f (fun _ => h) (fun _ => h) d (fun _ _ => rfl),
      ← v.run_index g (fun _ => h) (fun _ => h) d (fun _ _ => rfl)]
    exact tick_channel ha hb h d hi (unique_pins _ hn t z) hin hout he
  intro m a b h k j
  rw [← indexed_struck u f m a h, ← indexed_struck v g m b k]
  exact matching_strikes _ _ hout m j

inductive Synchronized {Q : Ports} {G : Alphabet Q} {J I : Type} (f : J → ℕ) (g : I → ℕ) :
    {A B C D : Ports} → Rows G J A B → Rows G I C D → (A ≃ C) → (B ≃ D) → Prop
  | last {A B C D : Ports} {u : Net G J A B} {v : Net G I C D} {i o}
      {hu : u.ticks = 1} {hv : v.ticks = 1} (h : TickMatch f g u v i o) :
      Synchronized f g (.last u hu) (.last v hv) i o
  | cons {A B C D X Y : Ports} {u : Net G J A X} {v : Net G I C Y} {i o p}
      {s : Rows G J X B} {r : Rows G I Y D}
      {hu : u.ticks = 1} {hv : v.ticks = 1} (h : TickMatch f g u v i p)
      (k : Synchronized f g s r p o) :
      Synchronized f g (.cons u hu s) (.cons v hv r) i o

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
