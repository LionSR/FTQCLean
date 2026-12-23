/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Raw.Fast
import FTQCLean.FT.AharonovBenOr.Printer.File.Machine

/-!
# A polynomial-time finite-stack machine for the raw-input hardware alphabet
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

open InputMap Entrance

variable {W : Alphabet T} {U' : Alphabet T} [Nonempty X] [Nonempty S]
    (a : Adapter T (words X Q)) (g : Adapter Q (words Y T))
    (D : Bank (a.gates U') G w d) (P : Book G S m) (L R : Reader G S m)
    (Z : Implementation (alphabet (g.gates G)) W t)

def rawBody (c : ℕ) (p : Request U'.Symbol) :=
  rawProtected g a L P R (rounds c p.1.1 (CircuitCode.count p.2) - 1)
    p.1.2.1 p.1.2.2 (enter a D c p)

def rawFile (c : ℕ) (p : Request U'.Symbol) := expandFile Z (rawBody a g D P L R c p)

theorem raw_body_fast (e : U'.Symbol ≃ Fin n) (c : ℕ) (f : G.Symbol ≃ Fin r)
    (b : (alphabet (g.gates G)).Symbol → Bits) :
    Fast (input (symbol e)) (file b) (rawBody a g D P L R c) := by
  have hk : Fast (input (symbol e)) unary (fun p => p.1.1) := Fast.fst.comp Fast.fst
  have hx : Fast (input (symbol e)) unary (fun p => p.1.2.1) :=
    Fast.fst.comp (Fast.snd.comp Fast.fst)
  have hy : Fast (input (symbol e)) unary (fun p => p.1.2.2) :=
    Fast.snd.comp (Fast.snd.comp Fast.fst)
  have hv : Fast (input (symbol e)) unary (fun p => CircuitCode.count p.2) :=
    (count_fast _).comp Fast.snd
  exact raw_fast g a L P R f b (enter_fast a D e c _) hx hy
    (Fast.pred.comp (rounds_fast c hk hv))
    ((rounds_bound c hk hv).mono fun _ => Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))

theorem input_symbols [Finite G.Symbol] : Finite (alphabet G).Symbol :=
  inferInstanceAs (Finite (Σ a : G.Symbol, Option (G.input a → Q → Q)))

theorem raw_machine [Finite U'.Symbol] [Finite G.Symbol] (c : ℕ) :
    ∃ M : Printer U' W, ∀ p, M.Halts p (rawFile a g D P L R Z c p) := by
  let := Fintype.ofFinite U'.Symbol
  let e := Fintype.equivFin U'.Symbol
  let := Fintype.ofFinite G.Symbol
  let f := Fintype.equivFin G.Symbol
  let : Finite (g.gates G).Symbol := inferInstanceAs (Finite G.Symbol)
  let : Finite (alphabet (g.gates G)).Symbol := input_symbols
  let := Fintype.ofFinite (alphabet (g.gates G)).Symbol
  let h := Fintype.equivFin (alphabet (g.gates G)).Symbol
  obtain ⟨S', hs, hv⟩ := finite_menu (bodyFile Z)
  obtain ⟨b, hb⟩ := dictionary hs
  have he := (expand_fast Z h b).comp (raw_body_fast a g D P L R e c f (symbol h))
  obtain ⟨M, q, hq⟩ := he.budget (Bound.same _)
  exact ⟨⟨symbol e, b, S', M, q, input_inj (symbol_inj e), hs, restricted_file hb⟩,
    fun p => ⟨hv 1 _, hq p⟩⟩

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
