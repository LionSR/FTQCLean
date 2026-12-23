/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Press.Switch

/-!
# A script for every input preparation bank of the prescribed duration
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

variable (x : Q) (S : Ports) (r : ℕ) [Nonempty (region S r A)]
    {p : A → ℕ} (hp : Numbering (A := A) p)
    {u : Net G J C (grid Q (region S r A))} {l : List (Token G.Symbol)} {c : C → ℕ}

include hp in
theorem stage_script (h : Spells u c (bankOrder (A := A) Q S r p) l) :
    let z := Selector.memory x u.ticks u.ticks_pos
    ∃ a : z.pins → ℕ, Numbering (A := z.pins) a ∧
      Spells (board z (region S r A) J u)
        (concatenate (byColumn (S := region S r A) (A := z.pins) (regionOrder S r p) a) c)
        (bankOrder (A := A) Q S r p)
        (stage G x u.ticks (Fintype.card (region S r A)) (Fintype.card S ^ r) l) := by
  intro z
  obtain ⟨_, a, ha, hx⟩ :=
    array_script x u.ticks_pos (region S r A) (hp.region S r)
  have hc := (((controls G x).script hx).index (cell z _ J)).par
    (((candidates G x).script h).index (left z _ J))
  have hs := (switch_script G x S r hp).index (tip z _ J)
  refine ⟨a, ha, ?_⟩
  have he := hc.seq hs
  rw [Net.index] at he
  exact he

def connectFile (t n h : ℕ) (l k d : List (Token G.Symbol)) :=
  (stage G x t n h l ++ (candidates G x).translate k ++ [CircuitCode.serial]) ++
    (candidates G x).translate d ++ [CircuitCode.serial]

include hp in
theorem connect_script {v : Net G J (grid Q (region S r A)) B}
    {d : Net G J B B} {y k f}
    (hu : Spells u c (bankOrder (A := A) Q S r p) l)
    (hv : Spells v (bankOrder (A := A) Q S r p) y k) (hd : Spells d y y f) :
    let z := Selector.memory x u.ticks u.ticks_pos
    ∃ a : z.pins → ℕ, Numbering (A := z.pins) a ∧
      Spells (finished z u v d)
        (concatenate (byColumn (S := region S r A) (A := z.pins) (regionOrder S r p) a) c) y
        (connectFile (G := G) x u.ticks (Fintype.card (region S r A)) (Fintype.card S ^ r)
          l k f) := by
  intro z
  obtain ⟨a, ha, h⟩ := stage_script x S r hp hu
  exact ⟨a, ha, (h.seq (((candidates G x).script hv).index (left z _ J))).seq
    (((candidates G x).script hd).index (left z _ J))⟩

end Press

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
