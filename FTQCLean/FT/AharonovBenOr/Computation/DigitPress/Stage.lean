/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.DigitPress.Targets
import FTQCLean.FT.AharonovBenOr.Computation.Press.Stage
import FTQCLean.FT.AharonovBenOr.Computation.Bridge.Pins

/-!
# One selector tick after the recorded digit conversion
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

def ordinary (l : List (Token G.Symbol)) :=
  laterFile g (menu G x) ((candidates G x).translate l)

def stage (t n h : ℕ) (l : List (Token G.Symbol)) :=
  ((array G x g a t n h ++ ordinary (G := G) x g l ++ [adjacent]) ++
    laterFile g (menu G x) (switchFile G x (n * (Fintype.card X * h)) h) ++
    [CircuitCode.serial])

variable (S : Ports) (r : ℕ) [Nonempty S] [Nonempty A] [Nonempty (region S r (grid A X))]
    {p : A → ℕ} (hp : Numbering (A := A) p)
    {u : Net G J (region S r start) (grid Q (region S r (grid A X)))}
    {l : List (Token G.Symbol)} {c : region S r start → ℕ}
    {Z : Implementation (InputMap.alphabet (g.gates (menu G x))) V m}

include hp in
theorem stage_script (hc : Z.Fits d w) (hz : Vacant Z)
    (hu : Spells u c (bankOrder (A := grid A X) Q S r (CircuitCode.blocksOf X p)) l) :
    let z := Selector.memory x u.ticks u.ticks_pos
    ∃ b : z.pins → ℕ, Numbering (A := z.pins) b ∧
      RawRead g Z (board z _ J u)
        (Transit.recode g a (fromPin S _ r z))
        (concatenate (Press.byColumn (S := region S r (grid A X)) (A := z.pins)
          (order S X r p) b) c)
        (bankOrder (A := grid A X) Q S r (CircuitCode.blocksOf X p))
        (stage (G := G) x g a u.ticks (Fintype.card A) (Fintype.card S ^ r) l) := by
  intro z
  have ht := tags (S := S) (X := X) r p
  obtain ⟨_, b, hb, hh⟩ := array_script G x g a hc u.ticks_pos _
    ((hp.blocks X).region S r) ht
  have he := parallel (Transit.recode g a (fromPin S (grid A X) r z))
    ((hp.blocks X).region S r) (hh.index (cell z _ J))
    (prepared g hz (((candidates G x).script hu).index (left z _ J)) _
      (region_empty S start r ⟨fun i => Empty.elim i⟩))
  have hs := (switch_script G x S r (hp.blocks X)).index (tip z _ J)
  refine ⟨b, hb, ?_⟩
  have hj := he.seq hs
  rw [Net.index, ht.width] at hj
  exact hj

end DigitPress

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
