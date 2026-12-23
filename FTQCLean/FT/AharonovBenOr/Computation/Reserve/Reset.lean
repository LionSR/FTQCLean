/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Reserve.Letter
import FTQCLean.FT.AharonovBenOr.Computation.Reserve.Guard

/-!
# A timed recovery with no assumption on faults in the standalone recovery circuit
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Target

namespace Reserve

variable {W : SetUp Q} {c : Code Q S} {D : Type}

def rest (W : SetUp Q) := Fintype.card W.arity - 1

def partition (h : W.Valid) : W.arity ≃ Unit ⊕ Fin (rest W) := by
  let _ := h.fan_in
  have ht := Fintype.one_lt_card (α := W.arity)
  exact Fintype.equivOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
    unfold rest
    omega)

theorem remaining (h : W.Valid) : Nonempty (Fin (rest W)) := by
  let _ := h.fan_in
  have ht := Fintype.one_lt_card (α := W.arity)
  exact ⟨0, by unfold rest; omega⟩

end Reserve

namespace Definition20

variable {W : SetUp Q} (h : Definition20 (alphabet W) W S q ℓ) [Nonempty S]

def reserved : Script (alphabet W).clocked S S :=
  let _ := Reserve.remaining h.universal
  (Reserve.guard h (Reserve.partition h.universal)
    (Classical.choice (Reserve.valid_gate h.universal))).net

theorem reserved_timed : h.reserved.Timed := by
  let _ := Reserve.remaining h.universal
  exact (Reserve.guard h (Reserve.partition h.universal)
    (Classical.choice (Reserve.valid_gate h.universal))).timed

theorem reserve_at (hl : 1 < ℓ) (hq : ℓ ≤ q) (hk : k ≤ ℓ)
    (hc : n = 0 ∨ (k + 1) * ℓ ≤ q)
    {M : Act Q S S} (hn : n ≤ 1) (hm : Branch h.reserved n M) :
    ∃ L T, Reads h.code k L ∧ T ∈ sector h.code (n * ℓ) ∧ M = T * L := by
  let _ := Reserve.remaining h.universal
  exact Reserve.restore h hl hq hk hc (e := Reserve.partition h.universal)
    (g := Classical.choice (Reserve.valid_gate h.universal)) hn hm

theorem reserve_reset (hl : 1 < ℓ) (hq : (ℓ + 1) * ℓ ≤ q)
    {M : Act Q S S} (hn : n ≤ 1) (hm : Branch h.reserved n M) :
    ∃ L T, Reads h.code ℓ L ∧ T ∈ sector h.code (n * ℓ) ∧ M = T * L := by
  exact h.reserve_at hl ((Nat.le_mul_of_pos_left ℓ (Nat.succ_pos ℓ)).trans hq) le_rfl
    (Or.inr hq) hn hm

end Definition20

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
