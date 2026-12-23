/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Algebraic.Padding
import FTQCLean.FT.AharonovBenOr.Numbers.Printing.Dilation

/-!
# Uniform clocks from bounded algebraic source menus
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision FinitePrecision.BitTime
open Turing

variable {Q A B C D : Ports} {G H : Alphabet Q} {I J E F : Type}
    {m n w t d : ℕ}

open Script Program

def Source (G : Alphabet Q) :=
  ∀ g, 0 < arity (G.input g) (G.output g) ∧ AlgebraicKraus (G.gate g)

def Realizes (H : Alphabet Q) :=
  (∀ A : Ports, Nonempty A → ∃ w, Pulse H A w) ∧
  ∀ {A B : Ports} (T : Device Q A B), T.IsTP → AlgebraicKraus T →
    Generates H (bus Q A) (bus Q B) T.map

def Choice (G H : Alphabet Q) (g : G.Symbol) (w d : ℕ) :=
  ∃ u : ℕ → Script H (G.input g) (G.output g), Printed u ∧
    (Pulse H (G.input g) w ∨ Pulse H (G.output g) w) ∧
    ∀ k, (u k).Charge w (clock w d k) ∧
      Diamond ((u k).ideal.map - (G.gate g).map) (FinitePrecision.radius k)

theorem Choice.mono {g : G.Symbol} {w' d' : ℕ}
    (h : Choice G H g w d) (hw : w ≤ w') (hd : d ≤ d') : Choice G H g w' d' := by
  obtain ⟨u, hu, hp, he⟩ := h
  exact ⟨u, hu, hp.imp (·.mono hw) (·.mono hw), fun k =>
    ⟨(he k).1.mono hw (clock_mono hw hd _), (he k).2⟩⟩

theorem choice_of_generation {g : G.Symbol}
    (hn : 0 < arity (G.input g) (G.output g))
    (hh : ∀ A : Ports, Nonempty A → ∃ w, Pulse H A w)
    (gen : Generates H (bus Q (G.input g)) (bus Q (G.output g)) (G.gate g).map) :
    ∃ w d, Choice G H g w d := by
  obtain ⟨w, d, P, _, hp, he⟩ := gen
  have hold : ∃ z, Pulse H (G.input g) z ∨ Pulse H (G.output g) z := by
    rcases lt_max_iff.mp hn with h | h
    · obtain ⟨z, hz⟩ := hh _ (Fintype.card_pos_iff.mp h)
      exact ⟨z, .inl hz⟩
    obtain ⟨z, hz⟩ := hh _ (Fintype.card_pos_iff.mp h)
    exact ⟨z, .inr hz⟩
  obtain ⟨z, hz⟩ := hold
  refine ⟨w + z, d, fun k => (P k).net, hp,
    hz.imp (·.mono (by omega)) (·.mono (by omega)), fun k => ?_⟩
  have h := (he k).1.mono (Nat.le_add_right w z) (clock_mono (Nat.le_add_right w z) le_rfl k)
  exact ⟨⟨(P k).timed, h.space, h.time, h.size⟩, (he k).2⟩

theorem choices (hg : Source G) (hh : Realizes H) (g : G.Symbol) :
    ∃ w d, Choice G H g w d :=
  choice_of_generation (hg g).1 hh.1 (hh.2 _ (G.complete g) (hg g).2)

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
