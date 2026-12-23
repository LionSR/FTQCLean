/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Supply.Plan
import FTQCLean.FT.AharonovBenOr.Computation.Input.Diamond

/-!
# Independent signed estimate on the very same expanded net
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q radius : ℕ}

open scoped ComplexOrder

open PhysicalClock Entrance

variable {E : Ports} {V : Alphabet T} {p : ℕ} {ε : ℝ}
    {P : Book G S m} {L R : Reader G S m} {c : Code Q S} {Z : Companion G}
    {ρ : Script H S S} [Nonempty Q] [Nonempty S] [Nonempty A] [Nonempty B]
    [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]

open SignedClock

theorem SupplyPlan.local_inputs (a : Adapter Q (words E T))
    {u : Net K J A B} {v : Net G I A B}
    (h : SupplyPlan P L R u v w d t p n r ε)
    (hc : Corrects c q ρ) (hr : RecoveryRange c ρ) (hb : radius + 1 ≤ q)
    (l : P.LocalRule (cut c radius) 1) (hl : Loads L c 1 radius) (hd : Consistent R c 1 radius)
    (ha : P.Aligned Z) (hv : Completed Z (front v))
    (x : Wire A Q) (f : Wire B Q → O)
    (j : InputMap.Plan T (grid (region S r A) E)) (y : Wire (grid (region S r A) E) T)
    (hy : InputMap.value j y = a.load (repetition S r x)) (he : 0 < ε) :
    ((a.expand (physical P L R r v)).primeInputs j).LocalOutput y
      (f ∘ R.ballot r B ∘ a.read) (expected u x f) (limit m) ε := by
  have hμ : 0 < min ε 1 := lt_min he zero_lt_one
  have hδ : min ε 1 / 2 / 2 ≤ 1 / 2 := by linarith [min_le_right ε 1]
  have ht : r = SignedClock.depth 1 (volume v) (min ε 1 / 2) := by
    rw [SignedClock.depth, min_eq_left hδ, h.depth_eq]
  have hg := hc.selected_diamond a hr hb l hl hd ha (by decide) v hv
    h.translation.numbered h.packed x f j y hy (by positivity) ht
  exact hg.transfer (source_error u v h.translation.close hμ.le x f)
    (by linarith [min_le_left ε 1])

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
