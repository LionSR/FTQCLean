/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Printing.Library

/-!
# A single time-indexed substitution library on the physical occurrences
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision FinitePrecision.BitTime
open Turing

variable {Q A B C D : Ports} {G H : Alphabet Q} {I J E F : Type}
    {m n w t d : ℕ}

open Script

structure Bank (G H : Alphabet Q) (w d : ℕ) where
  impl : ∀ k, Implementation G H (slots w (clock w d k))
  fits : ∀ k, (impl k).Fits (clock w d k) w
  close : ∀ k, (impl k).Approximates (FinitePrecision.radius k)
  printed : ∀ g, Printed (fun k => ((impl k).body g).forget)

theorem synchronize {g : G.Symbol} (h : Choice G H g w d) :
    ∃ u : ℕ → Script H (G.input g) (G.output g), Printed u ∧
      ∀ k, (u k).Charge w (slots w (clock w d k)) ∧ (u k).ticks = clock w d k ∧
        Diamond ((u k).ideal.map - (G.gate g).map) (FinitePrecision.radius k) := by
  obtain ⟨v, hv, hp, he⟩ := h
  obtain ⟨r⟩ := wait_exists hp
  refine ⟨r.pad d v, r.padded _ hv, fun k => ?_⟩
  obtain ⟨hc, ht, ha⟩ := r.pad_spec (he k).1
  exact ⟨hc, ht, by rw [ha]; exact (he k).2⟩

theorem bank_of_choices [Finite G.Symbol] (hg : ∀ g, 0 < arity (G.input g) (G.output g))
    (hh : ∀ g, ∃ w d, Choice G H g w d) :
    ∃ w d, 0 < w ∧ Nonempty (Bank G H w d) := by
  obtain ⟨w, d, hc⟩ := uniform_nat (p := Choice G H) hh
    (fun _ _ _ _ _ h hw hd => h.mono hw hd)
  have prep (g : G.Symbol) := synchronize ((hc g).mono (Nat.le_succ _) le_rfl)
  choose u hu ht using prep
  let L (k : ℕ) : Implementation G H (slots (w + 1) (clock (w + 1) d k)) :=
    ⟨fun g => (u g k).place (ht g k).1.size⟩
  refine ⟨w + 1, d, Nat.succ_pos _, ⟨⟨L, fun k => ?_, ?_, ?_⟩⟩⟩
  · exact ⟨fun g => (u g k).place_once _, fun g => ((u g k).place_timed _).mpr (ht g k).1.timed,
      fun g => ((u g k).place_ticks _).trans (ht g k).2.1,
      fun g => ((u g k).place_space _).trans_le
        ((ht g k).1.space.trans (Nat.le_mul_of_pos_left _ (hg g)))⟩
  · intro k g
    simp only [L, place_ideal]
    exact (ht g k).2.2
  intro g
  simp only [L, place_forget]
  exact hu g

theorem build_bank [Finite G.Symbol] (hg : Source G) (hh : Realizes H) :
    ∃ w d, 0 < w ∧ Nonempty (Bank G H w d) :=
  bank_of_choices (fun g => (hg g).1) (choices hg hh)

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
