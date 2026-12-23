/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Digits.Masks
import FTQCLean.FT.AharonovBenOr.Computation.Exposure.Precision

/-!
# Two signed estimates after changing hardware dimension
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
    {E : Ports}

theorem digit_distance [Nonempty Q] (hr : RecoveryRange c v)
    (ht : Retains c v P L (front u) (initial J A B) t)
    (hs : Observed c v P R (front u) (Terminal.root _ (final J A B)) s)
    (hn : u.Numbered) (ho : (executed P L R r u).events.Nodup)
    (a : Adapter Q (words E T)) (x : Wire A Q) (f : Wire B Q → O)
    (j : InputMap.Plan T (grid (region S r A) E)) (y : Wire (grid (region S r A) E) T)
    (hy : InputMap.value j y = a.load (repetition S r x))
    (d : Hardware (InputMap.alphabet (a.gates G)) (Occurrence P L R r u))
    (hd : d.Close (strength m w)) :
    statDist (((a.expand (physical P L R r u)).primeInputs j).noisy d (density y)
      (f ∘ R.ballot r B ∘ a.read)) (expected u x f) ≤ 2 * amount m w r (volume u) := by
  let z := (a.expand (physical P L R r u)).primeInputs j
  let b := (a.expand (holding P L R r u)).primeInputs j
  have hz : z.events.Nodup := by
    unfold z
    rw [Net.prime_events, a.events]
    exact (physical_numbered P L R ho).once
  have hb : b.events.Nodup := by
    unfold b
    rw [Net.prime_events, a.events]
    exact holding_once ho
  let Z := z.reports d (density y) (f ∘ R.ballot r B ∘ a.read)
  let U := digitMiddle c v a u d j y f
  let wire := locate P L R r u
  have he : rectangularTraceNorm (density y) = 1 := by
    rw [rectangularTraceNorm_eq_re_trace_of_posSemidef (density_psd _),
      density_trace, Complex.one_re]
  have hZ := Net.inclusive_bound _ hz d hd (strength_pos m w).le (density y)
    (f ∘ R.ballot r B ∘ a.read)
  have hU := after_bound _ hb d hd (strength_pos m w).le (density y) _
    (extract_tp a (hr.repeatedRead_tp r B)) f
  rw [he] at hZ hU
  have h₁ := s.distance wire (once P L R r u) Z U hZ hU
    (fun _ hF _ hE => read_digits hs hF hE x f j y hy)
  have h₂ := t.distance wire (once P L R r u) U (fun _ => expected u x f) hU
    (constant_bound _ (expected_dist u x f) (strength_pos m w).le)
    (fun _ hF _ hE => compare_digits hr ht hF hE x f j y hy)
  have hh : Z (active _) = z.noisy d (density y) (f ∘ R.ballot r B ∘ a.read) := by
    have hh : enabled (active (Occurrence P L R r u)) = fun _ => true := by
      funext i
      simp [enabled, active]
    unfold Z
    rw [Net.reports, hh]
    rfl
  change statDist (z.noisy d _ _) _ ≤ _
  rw [← hh, volume_eq u hn, two_mul]
  exact (statDist_triangle _ (U (active _)) _).trans (add_le_add h₁ h₂)

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
