/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Exposure.Agreement

/-!
# The local diamond estimate for actual hardware and repeated inputs
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel SignedClock RecordChronology

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script H S S}
    {P : Book G S m} {L R : Reader G S m}

open Entrance

variable [DecidableEq J] [Fintype J] [Nonempty S] [Nonempty A] [Nonempty B]
    [Fintype O] [DecidableEq O] {u : Net G J A B}
    {t : Chain m w r (gates (initial J A B))} {s : Chain m w r (gates (final J A B))}

theorem signed_distance [Nonempty Q] (hr : RecoveryRange c v)
    (ht : Compares c v P L (front u) (initial J A B) t)
    (hs : Observed c v P R (front u) (Terminal.root _ (final J A B)) s) (hn : u.Numbered)
    (ho : (executed P L R r u).events.Nodup) (x : Wire A Q) (f : Wire B Q → O)
    (d : Hardware G (Occurrence P L R r u)) (hd : d.Close (strength m w)) :
    statDist (measured P L R r u x f d) (expected u x f) ≤ 2 * amount m w r (volume u) := by
  let T := (physical P L R r u).reports d (density (repetition S r x)) (f ∘ R.ballot r B)
  let U := intermediate c v u d x f
  let wire := locate P L R r u
  have he : rectangularTraceNorm (density (repetition S r x)) = 1 := by
    rw [rectangularTraceNorm_eq_re_trace_of_posSemidef (density_psd _),
      density_trace, Complex.one_re]
  have hT := Net.inclusive_bound _ (physical_numbered P L R ho).once d hd
    (strength_pos m w).le (density (repetition S r x)) (f ∘ R.ballot r B)
  have hU := after_bound _ (holding_once ho) d hd (strength_pos m w).le
    (density (repetition S r x)) _ (hr.repeatedRead_tp r B) f
  rw [he] at hT hU
  have h₁ := s.distance wire (once P L R r u) T U hT hU
    (fun _ hF _ hE => read_masks hs hF hE x f)
  have h₂ := t.distance wire (once P L R r u) U (fun _ => expected u x f) hU
    (constant_bound _ (expected_dist u x f) (strength_pos m w).le)
    (fun _ hF _ hE => compare_masks ht hF hE x f)
  have hh : T (active _) = measured P L R r u x f d := by
    have hh : enabled (active (Occurrence P L R r u)) = fun _ => true := by
      funext i
      simp [enabled, active]
    unfold T
    rw [Net.reports, hh]
    rfl
  rw [← hh, volume_eq u hn, two_mul]
  exact (statDist_triangle _ (U (active _)) _).trans (add_le_add h₁ h₂)

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
