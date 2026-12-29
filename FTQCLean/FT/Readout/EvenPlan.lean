/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.DirectPlan

/-!
# Direct plans without sign gates

A timetable with even crossings needs no correction stage. Delaying
all interactions by the same number of fanout ticks preserves this
property and the actual assignment of every control wire.
-/

open Finset

namespace PauliReadout

variable {n r h d : ℕ} {M : Fin r → Pauli (Fin n)} {a : Fin r → ℕ}

namespace Schedule

/-- Reserve `h` ticks for fanout. -/
def delay (τ : Schedule M a d) (h : ℕ) : Schedule M a (h + d) where
  link j i := ((τ.link j i).1, Fin.natAdd h (τ.link j i).2)
  control j := fun _ hi _ hk he => τ.control j hi hk
    (Prod.ext (Prod.mk.inj he).1 (Fin.natAdd_injective d h (Prod.mk.inj he).2))
  data i := fun _ hj _ hk he => τ.data i hj hk (Fin.natAdd_injective d h he)

theorem delay_during (τ : Schedule M a d) (hw : ∀ j, a j ≤ 2 ^ h) :
    (τ.delay h).DuringTree := by
  intro j i _
  have hl : a j ≤ 2 ^ (h + (τ.link j i).2.val) :=
    (hw j).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  have ht := (τ.link j i).1.isLt
  simp only [delay, available, ports, tick, Fin.val_natAdd, Fin.val_zero, ↓reduceIte]
  exact mem_filter.mpr ⟨mem_univ _, by omega⟩

theorem delay_crossing (τ : Schedule M a d) (h : ℕ) (j k : Fin r) :
    (τ.delay h).crossing j k = τ.crossing j k := by
  simp only [crossing, delay, tick, Fin.natAdd_lt_natAdd_iff]
  rfl

theorem Even.delay {τ : Schedule M a d} (ht : τ.Even) (h : ℕ) : (τ.delay h).Even := by
  intro j k hj
  rw [delay_crossing, ht j k hj]

end Schedule

theorem Plan.no_signs {P : Plan n} (he : P.data.Even) : P.corrections = 0 := by
  refine sum_eq_zero fun j _ => card_eq_zero.mpr (filter_eq_empty_iff.mpr fun k _ hk => ?_)
  exact zero_ne_one ((he _ _ hk.1).symm.trans hk.2)

/-- No CZ gates or layers are needed. The gate count includes every
copying CNOT as well as every incidence. -/
theorem Direct.of_even_during {S : StabCode (Fin n)} {k : ℕ} (hM : S.IsGeneratedBy M)
    (hd : S.DistGE 3) (hk : k ≤ S.numLogical) (ha : ∀ j, 0 < a j) (hw : ∀ j, a j ≤ 2 ^ h)
    {τ : Schedule M a d} (ht : h ≤ d) (hs : τ.DuringTree) (he : τ.Even) :
    Direct n k (∑ j, a j) ((∑ j, (M j).weight) + (∑ j, a j) - r) d := by
  let P : Plan n :=
    ⟨r, S, M, hM, hd, a, h, d, 0, ha, hw, ht, τ, hs, .inr ⟨he⟩⟩
  refine ⟨P, hk, le_rfl, ?_, le_rfl⟩
  have hh := P.gate_count
  rw [Plan.no_signs (P := P) he, add_zero] at hh
  change P.gates ≤ P.work + P.controls - P.r
  omega

theorem Direct.of_even {S : StabCode (Fin n)} {k : ℕ} (hM : S.IsGeneratedBy M)
    (hd : S.DistGE 3) (hk : k ≤ S.numLogical) (ha : ∀ j, 0 < a j) (hw : ∀ j, a j ≤ 2 ^ h)
    {τ : Schedule M a d} (he : τ.Even) :
    Direct n k (∑ j, a j) ((∑ j, (M j).weight) + (∑ j, a j) - r) (h + d) :=
  of_even_during hM hd hk ha hw (Nat.le_add_right _ _) (τ.delay_during hw) (he.delay h)

end PauliReadout
