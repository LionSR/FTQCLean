/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.DigitPress.Stage
import FTQCLean.FT.AharonovBenOr.Computation.Bridge.Schedule
import FTQCLean.FT.AharonovBenOr.Computation.Press.Protected

/-!
# Attaching the protected computation and measured terminal after the selectors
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

open Selector Press Seam

variable (x : Q) (g : Adapter Q (words E T)) (a : Adapter T (words X Q))
    [Nonempty X] {V : Alphabet T}

def connectFile (t n h : ℕ) (l k d : List (Token G.Symbol)) :=
  (stage (G := G) x g a t n h l ++ ordinary (G := G) x g k ++ [CircuitCode.serial]) ++
    ordinary (G := G) x g d ++ [CircuitCode.serial]

variable (S : Ports) (r : ℕ) [Nonempty S] [Nonempty A] [Nonempty (region S r (grid A X))]
    {p : A → ℕ} (hp : Numbering (A := A) p)
    {u : Net G J (region S r start) (grid Q (region S r (grid A X)))}
    {l : List (Token G.Symbol)} {c : region S r start → ℕ}
    {Z : Implementation (InputMap.alphabet (g.gates (menu G x))) V m}

include hp in
theorem connect_script (hc : Z.Fits d w) (hz : Vacant Z)
    {v : Net G J (grid Q (region S r (grid A X))) B}
    {d : Net G J B B} {y k f}
    (hu : Spells u c (bankOrder (A := grid A X) Q S r (CircuitCode.blocksOf X p)) l)
    (hv : Spells v (bankOrder (A := grid A X) Q S r (CircuitCode.blocksOf X p)) y k)
    (hd : Spells d y y f) :
    let z := Selector.memory x u.ticks u.ticks_pos
    ∃ b : z.pins → ℕ, Numbering (A := z.pins) b ∧
      RawRead g Z (finished z u v d) (Transit.recode g a (fromPin S _ r z))
        (concatenate (Press.byColumn (S := region S r (grid A X)) (A := z.pins)
          (order S X r p) b) c) y
        (connectFile (G := G) x g a u.ticks (Fintype.card A) (Fintype.card S ^ r)
          l k f) := by
  intro z
  obtain ⟨b, hb, h⟩ := stage_script x g a S r hp hc hz hu
  exact ⟨b, hb, (h.seq (((candidates G x).script hv).index (left z _ J))).seq
    (((candidates G x).script hd).index (left z _ J))⟩

def body {S : Ports} (P : Book G S m) (R : Reader G S m) (r t n b : ℕ)
    (l k : List (Token G.Symbol)) :=
  connectFile (G := G) x g a t n (Fintype.card S ^ r)
    ((growFile P)^[r] l) ((growFile P)^[r] k) (tailTape P R r (b * Fintype.card X))

end DigitPress

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
