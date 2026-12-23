/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Response.Occupied
import FTQCLean.FT.AharonovBenOr.Network.Response.SignedError
import FTQCLean.FT.AharonovBenOr.Network.Response.VariationBound

/-!
# From a diamond bound at each vertex to a measured finite-depth bound

The executed channel always uses the actual local operations. Masking
the channels only defines the auxiliary finite differences.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
open SignedClock PhysicalClock SupportedChannel
open scoped ComplexOrder

theorem Hardware.Close.mono {d : Hardware G J} {a b : ℝ} (h : d.Close a) (h₀ : a ≤ b) :
    d.Close b := fun i g => (h i g).mono h₀

namespace Net

variable [DecidableEq J] [Fintype O] [DecidableEq O]

def noisy (u : Net G J A B) (d : Hardware G J) (M : Act Q A A) (f : Wire B Q → O) :
    O → ℝ :=
  born f ((u.run (fun _ => true) d).map M)

omit [DecidableEq J] in
theorem noisy_dist (u : Net G J A B) (d : Hardware G J)
    {M : Act Q A A} (hm : M.PosSemidef) (ht : M.trace.re = 1) (f : Wire B Q → O) :
    IsProbDist (u.noisy d M f) :=
  born_dist _ ((u.run _ d).map_posSemidef hm)
    (by rw [KrausFamily.trace_map (u.run_tp _ d), ht])

set_option maxHeartbeats 500000 in
-- Normalizing the finite sums on two label types exceeds the default budget.
theorem noisy_error [Finite J] {I : Type} [Fintype I] [DecidableEq I]
    (wire : I × Address m r → Option J)
    (hw : ReuseLE wire 1) (hk : 0 < k) (u : Net G J A B) (hu : u.events.Nodup)
    (d : Hardware G J) (h : d.Close (limit m))
    (M : Act Q A A) (ht : rectangularTraceNorm M = 1) (f : Wire B Q → O) (v : O → ℝ)
    (hg : ∀ F, coarse wire k F = ∅ → u.reports d M f (mask (fun _ => .actual) F) = v) :
    statDist (u.noisy d M f) v ≤
      (1 / 2) * ((1 + rate m k (limit m) r) ^ Fintype.card I - 1) := by
  let := Fintype.ofFinite J
  have he : enabled (fun _ : J => .actual) = (fun _ => true) := by
    ext j
    simp [enabled]
  have hh : u.noisy d M f = u.reports d M f (fun _ => .actual) := by
    rw [noisy, reports, he]
  rw [hh]
  have hb := u.inclusive_bound hu d h (limit_pos _).le M f
  rw [ht] at hb
  refine signed_error wire hw hk (u.reports d M f) v ?_ hg
  rwa [pow_one]

end Net

end

end FTQCLean.AharonovBenOr.LevelReduction
