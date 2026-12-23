/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Alignment
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Joint

/-!
# Transport along every intermediate interface of a scheduled network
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

theorem Synchronized.operate (h : Synchronized f g u v i o)
    (m : ℕ → Bool) (a : J → Bool) (b : I → Bool)
    (ha : ∀ j ∈ u.net.events, m (f j) = a j)
    (hb : ∀ j ∈ v.net.events, m (g j) = b j) (d : v.Noise b) :
    ∃ c : u.Noise a, SameChannel (u.operate a c) (v.operate b d) i o := by
  induction h with
  | last k =>
    obtain ⟨c, hc⟩ := joint_transfer (k.strikes m a b ha hb) d
    exact ⟨c, (k.run false (G.intact ℕ)).seq hc⟩
  | cons k _ ih =>
    have h₀ := k.strikes m a b (fun _ he => ha _ (List.mem_append_left _ he))
      (fun _ he => hb _ (List.mem_append_left _ he))
    obtain ⟨c, hc⟩ := joint_transfer h₀ d.1
    obtain ⟨p, hp⟩ := ih (fun _ he => ha _ (List.mem_append_right _ he))
      (fun _ he => hb _ (List.mem_append_right _ he)) d.2
    exact ⟨(c, p), ((k.run false (G.intact ℕ)).seq hc).seq hp⟩

theorem Numbering.full {a : A → ℕ} (ha : Numbering (A := A) a) :
    Set.range a = Set.Iio (Fintype.card A) := by
  ext k
  constructor
  · rintro ⟨j, rfl⟩
    exact ha.lt j
  intro hk
  let j : Fin (Fintype.card A) := ⟨k, hk⟩
  exact ⟨ha.rank.symm j, congrArg Fin.val (ha.rank.apply_symm_apply j)⟩

variable {x : A → ℕ} {y : B → ℕ} {z : C → ℕ} {w : D → ℕ}

structure Exchange (u : Rows G J A B) (v : Rows G I C D) (i : A ≃ C) (o : B ≃ D)
    (f : J → ℕ) (g : I → ℕ) (n : ℕ) : Prop where
  left : (u.net.events.map f).Perm (List.range n)
  right : (v.net.events.map g).Perm (List.range n)
  clock : u.net.ticks = v.net.ticks
  sync : Synchronized f g u v i o

theorem SameGraph.exchange [Nonempty Q] (h : SameGraph u.net x y v.net z w n)
    (hx : Numbering (A := A) x) (hy : Numbering (A := B) y)
    (hz : Numbering (A := C) z) (hw : Numbering (A := D) w) :
    ∃ (i : A ≃ C) (o : B ≃ D) (f : J → ℕ) (g : I → ℕ),
      (∀ j, x j = z (i j)) ∧ (∀ j, y j = w (o j)) ∧ Exchange u v i o f g n := by
  obtain ⟨i, hi⟩ := matching_boundaries hx.inj hz.inj (by rw [hx.full, hz.full, h.inputs])
  obtain ⟨o, ho⟩ := matching_boundaries hy.inj hw.inj (by rw [hy.full, hw.full, h.outputs])
  obtain ⟨f, g, hf, hg, he⟩ := h.nodes
  obtain ⟨hk, hr⟩ := he 0 Sum.inl
  refine ⟨i, o, f, g, hi, ho, hf, hg, h.ticks, ?_⟩
  refine Synchronized.of_diagram (t := 0) (E := ℕ) (w := Sum.inl ∘ z) h.ticks ?_ ?_
    (Sum.inl_injective.comp hx.inj)
    (fun j => congrArg Sum.inl (hi j)) (fun j => hr j _ (ho j)) hk
  · rw [Net.events_index]
    exact hf.nodup_iff.mpr List.nodup_range
  rw [Net.events_index]
  exact hg.nodup_iff.mpr List.nodup_range

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
