/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Memory.Rectangle

/-!
# One incoming deviation per certified block and one further faulty location
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Stored

variable {x a : Q}

attribute [local instance] cellPins rowPins

def Close (p : A → Prop) (b : grid A Cell → Prop) :=
  ∀ i, p i → Except 1 (fun j => b (i, j))

theorem Op.need_mono (g : Op) {p q : g.take → Prop} (hp : ∀ i, p i → q i)
    (h : g.need p) : g.need q := by
  cases g with
  | copy | rest => exact hp () h
  | vote => exact Except.weaken h hp le_rfl

theorem body_correct (x : Q) (g : Op) (e : Slots g.take ↪ Fin m)
    {p : g.take → Prop} {b : grid g.take Cell → Prop}
    (hb : Close p b) {h : Fin m → Bool} (hh : tally h ≤ 1) (hg : g.need p)
    (i : g.give) : Except 1 (fun j => pass h (body x g e) b (i, j)) := by
  let _ := input_pins g
  obtain ⟨hl, hr⟩ := clean_columns hh e
  apply hr.weaken _ le_rfl
  intro j hj
  apply (line_pass x g h (third e) (pass h (repair x e) b) i j).mpr
  refine ⟨hj.1, g.need_mono (p := p) ?_ hg⟩
  intro a ha
  apply (repair_pass x h e b a j).mpr
  exact ⟨hj.2 a, (hl.and (hb a ha)).weaken (fun k hk => ⟨hk.1 a, hk.2⟩) le_rfl⟩

theorem gate_correct {g : Op} {p : g.take → Prop} {b : grid g.take Cell → Prop}
    (hb : Close p b) (x : Q) (j : J) (h : J × Fin 55 → Bool) :
    Close (pass (Book.promote 1 h) (Net.gate (G := alphabet x) j g) p)
      (pass h ((book x).grow (Net.gate (G := alphabet x) j g)) b) := by
  change Close _ (pass h ((body x g (assign g)).index (Prod.mk j)) b)
  rw [pass_index]
  intro i hi
  have hh : tally (h ∘ Prod.mk j) ≤ 1 := by
    simpa only [Book.promote, decide_eq_false_iff_not, not_lt] using hi.1
  exact body_correct x g (assign g) hb hh hi.2 i

end Stored

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
