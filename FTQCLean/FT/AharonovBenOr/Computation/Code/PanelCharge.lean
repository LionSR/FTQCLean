/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.NoisyRead

/-!
# The occurrence count of a parallel procedure is the sum over its blocks
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

structure ParallelRuns (u : Script G S S) (v : Script G (grid A S) (grid A S)) :
    Prop where
  size : v.events.length = Fintype.card A * u.events.length
  split : ∀ {n} {M}, Branch v n M →
    ∃ (w : A → ℕ) (H : A → Act Q S S), (∑ i, w i) = n ∧
      (∀ i, Branch u (w i) (H i)) ∧ blocks M = bank H

variable {u : Net G (Fin m) S S}

theorem single_runs (u : Net G (Fin m) S S) :
    ParallelRuns u.forget (Panel.single u (fun _ _ => ())).net := by
  constructor
  · change (u.index (fun _ => ())).events.length = _
    rw [Net.events_index, List.length_map, Net.forget, Net.events_index, List.length_map,
      show Fintype.card one = 1 from Fintype.card_unit, one_mul]
  rintro n _ ⟨M, hm, rfl⟩
  refine ⟨fun _ => n, fun _ => M, ?_, fun _ => hm, ?_⟩
  · change (∑ _ : Unit, n) = n
    rw [Fintype.sum_unique]
  exact (one_bank (Q := words S Q) (X := words S Q) M).symm

theorem ParallelRuns.pair
    {v : Panel u (B := A) (J := Unit) (fun _ _ => ())}
    {z : Panel u (B := B) (J := Unit) (fun _ _ => ())}
    (hv : ParallelRuns u.forget v.net) (hz : ParallelRuns u.forget z.net) :
    ParallelRuns u.forget
      (Panel.pair (B := A) (C := B) (fun _ _ => ()) v z).net := by
  constructor
  · change (v.net.events ++ z.net.events).length = Fintype.card (A ⊕ B) * _
    rw [List.length_append, hv.size, hz.size, Fintype.card_sum, add_mul]
  rintro _ _ ⟨_, ⟨a, b, X, Y, rfl, hx, hy, rfl⟩, rfl⟩
  obtain ⟨w, L, rfl, hl, e⟩ := hv.split hx
  obtain ⟨t, R, rfl, hr, f⟩ := hz.split hy
  refine ⟨Sum.elim w t, Sum.elim L R, ?_, ?_, ?_⟩
  · exact Fintype.sum_sum_type (Sum.elim w t)
  · rintro (i | j)
    · exact hl i
    exact hr j
  change beside (blocks X) (blocks Y) = _
  rw [e, f]
  exact beside_bank (Q := words S Q) (X := words S Q) L R

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
