/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Input.Sparse
import FTQCLean.FT.AharonovBenOr.Network.Basis.Coherent

/-!
# The signed expansion for the executed input circuit
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q radius : ℕ}

open scoped ComplexOrder

open PhysicalClock Entrance

variable {P : Book G S m} {c : Code Q S} {v : Script H S S} {L R : Reader G S m}
    {D : Companion G} [Nonempty Q] [Nonempty S] [Nonempty A] [Nonempty B]
    [DecidableEq J] [Fintype J]

open SignedClock

theorem Corrects.input_mask [Finite O] [DecidableEq O]
    (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hb : radius + 1 ≤ q) (hp : P.LocalRule (cut c radius) k) (hl : Loads L c k radius)
    (hv : Consistent R c k radius) (ha : P.Aligned D)
    (u : Net G J A B) (hu : Completed D (front u))
    (a : Wire A Q) (f : Wire B Q → O) (d : Hardware G (Occurrence P L R r u))
    (F : Finset (Occurrence P L R r u)) (hg : coarse (locate P L R r u) k F = ∅) :
    (physical P L R r u).reports d (density (repetition S r a))
      (f ∘ R.ballot r B) (mask (fun _ => .actual) F) =
      expected u a f := by
  rw [Net.reports, masked_run, ← expected_front u]
  exact hc.loaded_replaced hr hb hp hl hv ha hu (initial J A B) (final J A B) a f
    ((classified _).mp hg) _

variable [DecidableEq O]

theorem Corrects.input_error [Fintype O]
    (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hb : radius + 1 ≤ q) (hp : P.LocalRule (cut c radius) k) (hl : Loads L c k radius)
    (hv : Consistent R c k radius) (ha : P.Aligned D)
    (hk : 0 < k) (u : Net G J A B) (hu : Completed D (front u))
    (hn : (executed P L R r u).events.Nodup) (a : Wire A Q) (f : Wire B Q → O)
    (d : Hardware G (Occurrence P L R r u)) (hd : d.Close (limit m)) :
    statDist (measured P L R r u a f d) (expected u a f) ≤
      (1 / 2) * ((1 + rate m k (limit m) r) ^ Fintype.card ((J ⊕ A) ⊕ B) - 1) := by
  refine Net.noisy_error (locate P L R r u) (once P L R r u) hk (physical P L R r u)
    (physical_numbered P L R hn).once d hd (density (repetition S r a)) ?_ _ (expected u a f)
    (hc.input_mask hr hb hp hl hv ha u hu a f d)
  rw [rectangularTraceNorm_eq_re_trace_of_posSemidef (density_psd _),
    density_trace, Complex.one_re]

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
