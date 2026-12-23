/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Input.Budget
import FTQCLean.FT.AharonovBenOr.Compiler.Circuit.CompilerResources

/-!
# Volume accounting for the packed circuit before hardware substitution
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Target PhysicalClock Entrance

variable {W : SetUp Q} {ε δ μ η : ℝ} {p : ℕ}

namespace InputCompiler

variable (Y : InputCompiler W S 1) [Nonempty S] [Nonempty A] [Nonempty B]
    [DecidableEq I] {u : Net K J A B} {y : Net (alphabet W).clocked I A B}

theorem footprint (hε : 0 < ε) (h : PriceBound u y w d ε)
    (he : r = depth 1 (volume y) (precision ε))
    (ho : Cost Y.book Y.loader Y.reader Y.period Y.width 1 (precision ε) r y) :
    Resources u (physical Y.book Y.loader Y.reader r y) (registerPrice W w) d
      (Fintype.card S) Y.slots (cycleTime Y.loader Y.reader Y.period)
      (workspace Y.loader Y.reader Y.width) (min ε 1) := by
  have hp := lt_min hε zero_lt_one
  have hv := h.volume_bound
  have hl := register_mono W w d u.events.length (min ε 1)
  have ht : 1 ≤ cycleTime Y.loader Y.reader Y.period :=
    Y.goodPeriod.trans ((Nat.le_add_right _ _).trans (Nat.le_add_left _ _))
  have hs : 1 ≤ workspace Y.loader Y.reader Y.width :=
    Y.goodWidth.trans ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨et, es, en, _⟩ := physical_resources Y.book Y.loader Y.reader r y
  have count (X : Ports) : (Fintype.card (region S r X) : ℝ) ≤
      overhead (registerPrice W w) d (Fintype.card S) u.events.length (min ε 1)
        (Fintype.card X) := by
    rw [region_count, he]
    exact (resource_at_depth _ (by decide : 0 < 1) _ _ _ Fintype.card_pos).trans
      (overhead_bound hv (flat_bound _ _ _ _ _) hp Fintype.card_pos)
  refine ⟨count A, count B, ?_, ?_, ?_⟩
  · rw [en]
    exact ho.size.trans (overhead_bound hv hv hp Y.goodSlots)
  · rw [et]
    exact ho.time.trans (overhead_bound hv (h.time.trans (Nat.mul_le_mul_left _ hl)) hp ht)
  rw [es]
  exact ho.space.trans (overhead_bound hv (h.space.trans (Nat.mul_le_mul_left _ hl)) hp hs)

end InputCompiler

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
