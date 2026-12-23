/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Press.Routes

/-!
# The timed selector layer with both wire permutations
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

open Selector

variable (G : Alphabet Q) (x : Q)

def switchToken :=
  specify (picker G x) ((natural_order one).side (natural_order Q)) (natural_order Q)

def switchFile (n h : ℕ) :=
  repeatFile n (switchToken G x) ++
    [permute (layoutIn (Fintype.card Q) n h) (layoutOut (Fintype.card Q) n h)]

theorem switch_fast (b : (menu G x).Symbol → Bits) :
    Fast₂ unary unary (file b) (switchFile G x) :=
  Fast₂.append.comp ((repeat_fast b (switchToken G x)).comp Fast.fst)
    (permutation_fast b (layout_in_fast _) (layout_out_fast _))

theorem switch_script (S : Ports) (r : ℕ) [Nonempty (region S r A)]
    {p : A → ℕ} (hp : Numbering (A := A) p) :
    Spells ((spread (picker G x) (region S r A)).net.wires
      (connect Q (region S r A)) (.refl _))
      (concatenate (regionOrder S r p) (bankOrder (A := A) Q S r p))
      (bankOrder (A := A) Q S r p)
      (switchFile G x (Fintype.card (region S r A)) (Fintype.card S ^ r)) := by
  have ht := spread_file (region S r A)
    (specified (picker G x) ((natural_order one).side (natural_order Q))
      (natural_order Q)) (hp.region S r)
  exact (ht.wires (connect Q (region S r A)) (.refl _)).numbers
    (route_in Q S r hp) (route_out Q S r hp)

def stage (t n h : ℕ) (l : List (Token G.Symbol)) :=
  ((controls G x).translate (arrayFile x t n) ++
    (candidates G x).translate l ++ [adjacent]) ++
      switchFile G x n h ++ [CircuitCode.serial]

theorem stage_fast {D : Type} {a : D → Bits} (e : G.Symbol ≃ Fin m)
    (b : (menu G x).Symbol → Bits) {t n h : D → ℕ} {l : D → List (Token G.Symbol)}
    (ht : Fast a unary t) (hn : Fast a unary n) (hh : Fast a unary h)
    (hl : Fast a (file (symbol e)) l) :
    Fast a (file b) (fun d => stage G x (t d) (n d) (h d) (l d)) := by
  let f : (alphabet x).Symbol ≃ Fin (Fintype.card Op) := Fintype.equivFin Op
  have hc := ((controls G x).fast f b).comp ((array_fast x f).comp ht hn)
  have hu := ((candidates G x).fast e b).comp hl
  have hp := Fast₂.append.comp (Fast₂.append.comp hc hu)
    (Fast.const (b := file b) [adjacent])
  exact (serial_fast b).comp hp ((switch_fast G x b).comp hn hh)

end Press

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
