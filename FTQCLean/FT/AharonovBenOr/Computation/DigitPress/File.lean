/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.DigitPress.Duration
import FTQCLean.FT.AharonovBenOr.Computation.Press.Machine

/-!
# The complete file in the hardware and source alphabet dimension
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace DigitPress

open CircuitCode FinitePrecision.BitTime

variable {E : Ports} {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

open Selector Press

variable [Nonempty S] (x : Q) (g : Adapter Q (words E T)) (a : Adapter T (words X Q))
    [Nonempty X] {V Y : Alphabet T} (D : Bank (Launch.symbols (a.gates V) x) G w d)
    (P : Book G S m) (R : Reader G S m)
    (Z : Implementation (InputMap.alphabet (g.gates (menu G x))) Y s)
    (k c : ℕ) {period : ℕ} (ht : 0 < period)

def paper (k period c : ℕ) (u : Request V.Symbol) :=
  let v := size (G := V) (k * Fintype.card X) u
  let j := localPrecision c u.1.1 v
  let r := rounds c u.1.1 v
  let t := clock w d j * period ^ r
  let n := u.1.2.1 * Fintype.card X
  let l := expandFile (D.impl j) (inputFile (a.gates V) x n)
  let h := expandFile (D.impl j)
    (useFile (a.gates V) x n (digitFile a V (normalize u.2)))
  body x g a P R r t u.1.2.1 u.1.2.2 l h

def printed (k period c : ℕ) (u : Request V.Symbol) :=
  expandFile Z (paper x g a D P R k period c u)

include ht in
theorem paper_fast (e : V.Symbol ≃ Fin n) (f : G.Symbol ≃ Fin r)
    (b : (InputMap.alphabet (g.gates (menu G x))).Symbol → Bits) :
    Fast (input (symbol e)) (file b) (paper x g a D P R k period c) := by
  let _ := Fintype.ofEquiv (Fin n) e.symm
  let _ : Finite (a.gates V).Symbol := inferInstanceAs (Finite V.Symbol)
  let _ := finite_symbols (a.gates V) x
  let _ := Fintype.ofFinite (Launch.symbols (a.gates V) x).Symbol
  let h := Fintype.equivFin (Launch.symbols (a.gates V) x).Symbol
  have ha : Fast (input (symbol e)) unary (fun u => u.1.1) := Fast.fst.comp Fast.fst
  have hx : Fast (input (symbol e)) unary (fun u => u.1.2.1) :=
    Fast.fst.comp (Fast.snd.comp Fast.fst)
  have hy : Fast (input (symbol e)) unary (fun u => u.1.2.2) :=
    Fast.snd.comp (Fast.snd.comp Fast.fst)
  have hv := size_fast_at (G := V) (k * Fintype.card X) (symbol e)
  have hr := rounds_fast c ha hv
  have hb := rounds_bound c ha hv
  have hj := local_fast c ha hv
  have hd := Fast₂.mul.comp ((clock_fast w d).comp hj) (power_fast period ht hr hb)
  have hn := D.expand_fast h (symbol f)
  have hm := Fast₂.mul.comp hx (Fast.const (Fintype.card X))
  have hl := hn.comp hj ((input_fast (a.gates V) x (symbol h)).comp hm)
  have hu := hn.comp hj ((use_fast (a.gates V) x e (symbol h)).comp hm
    ((digits_fast a V e).comp ((normalize_fast _).comp Fast.snd)))
  exact body_fast x g a P R f b hr hb hd hx hy hl hu

end DigitPress

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
