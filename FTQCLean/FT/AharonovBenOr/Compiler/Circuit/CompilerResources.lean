/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.Circuit.CompilerBudget
import FTQCLean.FT.AharonovBenOr.Network.Basis.Masked
import FTQCLean.FT.AharonovBenOr.Network.Basis.Volume

/-!
# Costs of the entire numbered simulation

All endpoints, storage, physical gates and idles are included. Costs refer
to the original source net before synthesis. Widths count physical qudits.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

open PhysicalClock Program

namespace Entrance

variable {I : Type} {p : ℕ}

structure Resources {T : Ports} {V : Alphabet T} (u : Net K J A B)
    (z : Net V I C D) (w d s m t p : ℕ) (ε : ℝ) : Prop where
  input : (Fintype.card C : ℝ) ≤ overhead w d s u.events.length ε (Fintype.card A)
  output : (Fintype.card D : ℝ) ≤ overhead w d s u.events.length ε (Fintype.card B)
  size : (z.events.length : ℝ) ≤ overhead w d m u.events.length ε u.events.length
  time : (z.ticks : ℝ) ≤ overhead w d t u.events.length ε u.ticks
  space : (z.space : ℝ) ≤ overhead w d p u.events.length ε u.space

variable (P : Book G S m) (L R : Reader G S m) [Nonempty S] [Nonempty A] [Nonempty B]

def cycleTime (L R : Reader G S m) (t : ℕ) := L.body.ticks + (t + R.body.ticks)
def workspace (L R : Reader G S m) (p : ℕ) := max L.body.space (max p R.body.space)

theorem resources [Fintype I] [DecidableEq I] {u : Net K J A B} {v : Net G I A B}
    (h : Translation u v w d ε) (hp : 0 < ε) (hm : 1 ≤ m) (ht : 1 ≤ t) (hs : 1 ≤ p)
    (hc : Bounds P L R t p 1 (ε / 2 / 2) r v) :
    Resources u (physical P L R r v) w d (Fintype.card S) m
      (cycleTime L R t) (workspace L R p) ε := by
  have hv := scale_bound h.size
  have ht' : 1 ≤ cycleTime L R t := ht.trans
    ((Nat.le_add_right t R.body.ticks).trans (Nat.le_add_left _ L.body.ticks))
  have hs' : 1 ≤ workspace L R p :=
    hs.trans ((le_max_left p R.body.space).trans (le_max_right L.body.space _))
  obtain ⟨et, es, en, _⟩ := physical_resources P L R r v
  refine ⟨hc.input.trans (overhead_bound hv (flat_bound _ _ _ _ _) hp Fintype.card_pos),
    hc.output.trans (overhead_bound hv (flat_bound _ _ _ _ _) hp Fintype.card_pos), ?_, ?_, ?_⟩
  · rw [en]
    exact hc.size.trans (overhead_bound hv hv hp hm)
  · rw [et]
    exact hc.time.trans (overhead_bound hv (h.time.le.trans
      (Nat.mul_le_mul_left _ (period_scale _ _ _ _))) hp ht')
  rw [es]
  exact hc.space.trans (overhead_bound hv (h.space.trans
    (Nat.mul_le_mul_left _ (width_scale _ _ _ _))) hp hs')

end Entrance

end

end FTQCLean.AharonovBenOr.LevelReduction
