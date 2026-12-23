/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.OpenGrowth
import FTQCLean.FT.AharonovBenOr.Printer.File.Machine

/-!
# A polynomial-time finite-stack machine for the open channel
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

variable {W : Alphabet U}
    (a : Adapter Q (words X T)) (g : Adapter T (words Y U))
    (R : Bank (a.gates G) K w d) (P : Book K S m)
    (Z : Implementation (g.gates K) W t)

def openBody (c : ℕ) (p : Request G.Symbol) :=
  (growFile P)^[rounds c p.1.1 (count p.2)] (enter a R c p)

def openFile (c : ℕ) (p : Request G.Symbol) :=
  expandFile Z (digitFile g K (openBody a R P c p))

theorem openBody_fast (e : G.Symbol ≃ Fin n) (c : ℕ) (f : K.Symbol ≃ Fin r) :
    Fast (input (symbol e)) (file (symbol f)) (openBody a R P c) := by
  have hk : Fast (input (symbol e)) unary (fun p => p.1.1) := Fast.fst.comp Fast.fst
  have hv : Fast (input (symbol e)) unary (fun p => count p.2) := (count_fast _).comp Fast.snd
  exact internal_fast P f (enter_fast a R e c _) (rounds_fast c hk hv) (rounds_bound c hk hv)

theorem openFile_fast [Finite K.Symbol] (e : G.Symbol ≃ Fin n) (c : ℕ) (b : W.Symbol → Bits) :
    Fast (input (symbol e)) (file b) (openFile a g R P Z c) := by
  let := Fintype.ofFinite K.Symbol
  let f := Fintype.equivFin K.Symbol
  exact (expand_fast Z f b).comp ((digits_fast g K f).comp (openBody_fast a R P e c f))

theorem open_machine [Finite G.Symbol] [Finite K.Symbol] (c : ℕ) :
    ∃ M : Printer G W, ∀ p, M.Halts p (openFile a g R P Z c p) := by
  let := Fintype.ofFinite G.Symbol
  let e := Fintype.equivFin G.Symbol
  let : Finite (g.gates K).Symbol := inferInstanceAs (Finite K.Symbol)
  obtain ⟨S', hs, hv⟩ := finite_menu (bodyFile Z)
  obtain ⟨b, hb⟩ := dictionary hs
  have h := openFile_fast a g R P Z e c b
  obtain ⟨M, q, hq⟩ := h.budget (Bound.same _)
  exact ⟨⟨symbol e, b, S', M, q, input_inj (symbol_inj e), hs, restricted_file hb⟩,
    fun p => ⟨hv 1 _, hq p⟩⟩

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
