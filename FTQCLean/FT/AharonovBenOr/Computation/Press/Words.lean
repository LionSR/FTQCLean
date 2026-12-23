/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Press.Proof
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Ballot
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Billing
import FTQCLean.FT.AharonovBenOr.Printer.Terminals.Program

/-!
# Handling ordered copies and decoding the physical ballot
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Press

open Stored CircuitCode FinitePrecision.BitTime

variable {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

def letters (b : Wire A Q) := symbols (natural_order A) b

theorem Raw.word {p : A → ℕ} {a : X → ℕ} {f : X → A}
    (h : Raw A X p f a n) (hp : Numbering (A := A) p) (ha : Numbering (A := X) a)
    (b : Wire A Q) :
    broadcast n (symbols hp b) = symbols ha (b ∘ f) := by
  refine symbols_eq ha _ ?_ (fun i => ?_)
  · rw [broadcast_length, symbols_length, h.width]
  have hv := broadcast_at (symbols_at hp b (f i)) (Nat.mod_lt (a i) h.positive)
  rw [← h.rank, Nat.div_add_mod' _ _] at hv
  exact hv

theorem ballot (R : Reader G S m) [Nonempty S] (x : Q) (r : ℕ)
    (e : Y ≃ region S r B) {p : Y → ℕ} (h : Numbering (A := Y) p)
    (he : ∀ i, p i = regionOrder S r (position B) (e i)) (y : Wire Y Q) :
    (groups S R.vote x)^[r] (symbols h y) =
      letters (A := B) (R.ballot r B (y ∘ e.symm)) := by
  rw [symbols_move h ((natural_order B).region S r) e he y, ballot_word]
  rfl

theorem repeat_symbols_fast {E : Type} (a : E → Bits) :
    Fast₂ unary a (lists a) (fun n x => List.replicate n x) := by
  have hn : Fast (both unary a) unary Prod.fst := Fast.fst
  have hh : Fast₂ (both unary a) unary a (fun p _ => p.2) := Fast.snd.comp Fast.fst
  apply Fast₂.mk
  apply ((indices_fast.comp hn).map hh).of_eq
  intro p
  exact List.map_const'.trans (by rw [List.length_range])

theorem duplicate_fast {E : Type} (a : E → Bits) :
    Fast₂ unary (lists a) (lists a) broadcast :=
  (Fast.snd (a := unary) (b := lists a)).flatMap
    ((repeat_symbols_fast a).comp (Fast.fst.comp Fast.fst) Fast.snd)

end Press

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
