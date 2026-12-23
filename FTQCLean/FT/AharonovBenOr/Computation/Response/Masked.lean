/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Response.ReplacedRead
import FTQCLean.FT.AharonovBenOr.Network.Release.Coherent

/-!
# Bounding the signed expansion of the entire circuit including the reader
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q ρ : ℕ}

open scoped ComplexOrder

open PhysicalClock Release

variable {P : Book G S m} {c : Code Q S} {v : Script H S S} {R : Reader G S m} {D : Companion G}
variable [Nonempty S] [Nonempty Q] [Nonempty B]
    [Fintype J] [DecidableEq J] [DecidableEq O]

open SignedClock

theorem Corrects.masked [Finite O] (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hb : ρ + 1 ≤ q) (hp : P.LocalRule (cut c ρ) k) (hv : Consistent R c k ρ)
    (u : Net G J start B) (hu : Completed D (front u))
    (f : Wire B Q → O) (d : Hardware G (Occurrence P R r u))
    (F : Finset (Occurrence P R r u)) (hg : coarse (locate P R r u) k F = ∅) :
    (physical P R r u).reports d 1 (f ∘ R.ballot r B) (mask (fun _ => .actual) F) =
      u.expected f := by
  rw [Net.reports, masked_run, ← Release.expected u]
  exact hc.sparse_replaced hr hb hp hv hu (leaf J B) f ((classified _).mp hg) _

theorem Corrects.coherent_error [Fintype O] (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hb : ρ + 1 ≤ q) (hp : P.LocalRule (cut c ρ) k) (hv : Consistent R c k ρ)
    (hk : 0 < k) (u : Net G J start B) (hu : Completed D (front u))
    (hn : (executed P R r u).events.Nodup) (f : Wire B Q → O)
    (d : Hardware G (Occurrence P R r u)) (hd : d.Close (limit m)) :
    statDist (measured P R r u f d) (u.expected f) ≤
      (1 / 2) * ((1 + rate m k (limit m) r) ^ Fintype.card (J ⊕ B) - 1) := by
  refine Net.noisy_error (locate P R r u) (once P R r u) hk (physical P R r u)
    (physical_numbered P R hn).once d hd 1 ?_ _ (u.expected f)
    (hc.masked hr hb hp hv u hu f d)
  rw [rectangularTraceNorm_eq_re_trace_of_posSemidef Matrix.PosSemidef.one,
    region_identity, Complex.one_re]

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
