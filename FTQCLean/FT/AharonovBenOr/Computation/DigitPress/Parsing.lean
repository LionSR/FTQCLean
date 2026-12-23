/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.DigitPress.Terminals
import FTQCLean.FT.AharonovBenOr.Computation.Press.Parsing

/-!
# The reported physical file and the two terminal programs fit together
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

open Seam Press

variable {V Y : Alphabet T} {g : Adapter Q (words E T)} {a : Adapter T (words X Q)}
    {Z : Installation W S H} {D : Transit.Backend Z g Y}
    {M : Printer V Y} {P R : Processor} {j : ℕ} {u : Net V J A B}
    {z : Seam.Panel Y A B} {l : List (Token Y.Symbol)}

theorem Matches.parse
    (hm : Matches D a (height w d (k * Fintype.card X) j u.events.length)
      (pins Z X E w d k (query u j)) z l)
    (he : Ends D a M P R w d k) :
    let r := height w d (k * Fintype.card X) j u.events.length
    ∃ p i b, p.Parses l ∧ Linked M P R u j z p i b ∧
      p.inputs = Fintype.card A * pins Z X E w d k (query u j) ∧
      p.outputs = Fintype.card B * Fintype.card X * Fintype.card S ^ r * Fintype.card E := by
  intro r
  obtain ⟨i, e, p, ha, hi, hy, hp, hn⟩ := hm
  let hb := (hardware_order X S E r B).along e
  obtain ⟨hl, hr⟩ := he u j
  refine ⟨p, _, _, hp, ⟨hn, hi, hb, ?_, ?_⟩, hn.inputs.trans ha.width,
    hn.outputs.trans ((Fintype.card_congr e).trans ?_)⟩
  · intro x
    have hh := hl x
    rw [letters, ha.word (natural_order A) hi] at hh
    exact hh
  · intro y
    have hh := hr (y ∘ e.symm)
    have h' := symbols_move hb (hardware_order X S E r B) e (fun _ => rfl) y
    rw [hy, h']
    exact hh
  rw [grid_card, Entrance.region_count, grid_card]

end DigitPress

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
