/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Response.Noisy

/-!
# Recursive noisy accuracy on exactly the occupied physical sites

The rate and simulation depth are independent of the error channels.
The source may contain unobserved auxiliary outputs and discards.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
open SignedClock PhysicalClock SupportedChannel
open scoped ComplexOrder

namespace Book

variable [DecidableEq J] [DecidableEq O]

def executed (P : Book G S m) (c : Coding Q S) (r : ℕ) (u : Net G J start B)
    (f : Wire B Q → O) (d : Hardware G (P.Occurrence r u)) : O → ℝ :=
  (P.physical r u).noisy d 1 (f ∘ c.outcome r B)

def CoherentAccuracy [Fintype O] (P : Book G S m) (c : Coding Q S) (r : ℕ)
    (u : Net G J start B) (f : Wire B Q → O) (q ε : ℝ) : Prop :=
  ∀ η : ℝ, 0 ≤ η → η < q →
    ∀ d : Hardware G (P.Occurrence r u), d.Close η →
    IsProbDist (P.executed c r u f d) ∧ statDist (P.executed c r u f d) (u.expected f) ≤ ε

variable [Fintype J] [Fintype O] {R : Companion G}

omit [Fintype O] in
theorem LocalRule.masked (h : P.LocalRule c.cut k)
    (u : Net G J start B) (hu : Completed R u) (f : Wire B Q → O)
    (d : Hardware G (P.Occurrence r u)) (F : Finset (P.Occurrence r u))
    (hg : coarse (P.locate r u) k F = ∅) :
    (P.physical r u).reports d 1 (f ∘ c.outcome r B) (mask (fun _ => .actual) F) =
      u.expected f := by
  obtain ⟨D, o, v, hv, hs⟩ := hu
  rw [Net.reports, physical,
    Net.run_index _ _ _ _ d (P.physical_mask u F), P.flag_eq]
  exact h.output_of_extension hs.extension hv f _ _ ((classified _).mp hg)

theorem LocalRule.coherent_error (h : P.LocalRule c.cut k) (hk : 0 < k)
    (u : Net G J start B) (hu : Completed R u) (hn : (P.compile r u).events.Nodup)
    (f : Wire B Q → O) (d : Hardware G (P.Occurrence r u)) (hd : d.Close (limit m)) :
    statDist (P.executed c r u f d) (u.expected f) ≤
      (1 / 2) * ((1 + rate m k (limit m) r) ^ Fintype.card J - 1) := by
  refine Net.noisy_error (P.locate r u) (P.locate_once _ _) hk (P.physical r u)
    (P.physical_numbered hn).once d hd 1 ?_ _ (u.expected f) (h.masked u hu f d)
  rw [rectangularTraceNorm_eq_re_trace_of_posSemidef Matrix.PosSemidef.one,
    region_identity, Complex.one_re]

end Book

end

end FTQCLean.AharonovBenOr.LevelReduction
