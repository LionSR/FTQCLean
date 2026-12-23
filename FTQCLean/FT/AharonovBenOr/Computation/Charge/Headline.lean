/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Charge.Recursive
import FTQCLean.FT.AharonovBenOr.Computation.Charge.Mass
import FTQCLean.FT.AharonovBenOr.Computation.Charge.Cancellation

/-!
# Uniform physical book and recursive signed control at the two-spread bound
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open SignedClock PhysicalClock RecordChronology

variable {N : Type} {δ : ℝ}

open Target

variable {W : SetUp Q}

/-- This circuit has an ideal comparison at each end. The physical reader
and repeated input require the distinct boundary charges. -/
theorem nested (h : Definition20 (alphabet W) W S q ℓ) (hf : W.letters.Finite)
    (hl : 1 < ℓ) (hq : 2 * ℓ ≤ q) :
    ∃ (m d p w : ℕ) (P : Book (alphabet W).clocked S m),
      0 < m ∧ 0 < d ∧ 0 < p ∧ 0 < strength m w ∧
        P.Schedule d p ∧ P.Aligned (counterpart W) ∧
      ∀ (J : Type) [DecidableEq J] [Fintype J] (A B : Ports)
        (u : Net (alphabet W).clocked J A B), u.events.Nodup →
        ∀ r, ∃ t : Chain m w r (univ : Finset J),
          Reduces h.code h.recovery P u t ∧
          ∀ (I : Type) [DecidableEq I] [Fintype I] (wire : J × Address m r → Option I),
            ReuseLE wire 1 →
            ∀ (N : Type) [AddCommGroup N] (g : Gauge N) (V : Finset I → N),
            SignedClock.Bounded g V 1 (strength m w) →
            g.size (∑ F with (t.coarse wire F).Nonempty, V F) ≤
              amount m w r (Fintype.card J) := by
  let _ := h.sites
  let _ := clockedFinite hf
  let L := prepared h hf hl hq
  let m := L.count + 1
  have hm : L.count ≤ m := Nat.le_succ _
  obtain ⟨w, hw⟩ := finite_width (G := (alphabet W).clocked)
  refine ⟨m, L.time, L.width, w, L.matched hm, Nat.succ_pos _, L.time_pos, L.width_pos,
    strength_pos _ _, L.schedule hm h.ports, L.aligned hm, ?_⟩
  intro J _ _ A B u hn r
  obtain ⟨t, ht⟩ := recursion h.corrects hl (by omega) W.blank (prepared_holds h hl hq hf hm)
    (L.schedule hm h.ports) hw r u hn
  exact ⟨t, ht, fun _ _ _ wire ho _ _ _ _ => t.estimate wire ho⟩

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
