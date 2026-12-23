/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Interface.Shadow
import FTQCLean.FT.AharonovBenOr.Computation.Run.RowLedger

/-!
# Reindex a joint replacement through the actual occupied timeline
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

variable {c : Coding Q S} {P : Book G S m} {u : Net G J A B} {D : Companion G}
    {z : J → Labels m r}
variable [DecidableEq J] [Fintype J] [DecidableEq (sites m r J)]

theorem supported_timeline {H : Alphabet T} {b : Net H (sites m r J) C F}
    {x : Rows H (sites m r J) C F} (h : Reorders b x.net)
    (s : Finset x.net.Live) {M : Device T C F}
    (hm : x.net.packed.Supports (H.intact _) (fun j => decide (j ∈ s)) M) :
    b.Supports (H.intact _) (flatten m r (marks (pull (rowLocation x) s))) M := by
  refine ⟨hm.tp, h.full _ _ ?_⟩
  rw [← row_marked x]
  have he (j) (hj : j ∈ x.net.events) :
      decide (x.net.enumerate j ∈ s) = x.flags s j := by
    rw [Bool.eq_iff_iff, Rows.flags, decide_eq_true_eq, decide_eq_true_eq, mem_map]
    constructor
    · exact fun hz => ⟨_, hz, Net.enumerate_val hj⟩
    rintro ⟨i, hi, he⟩
    have hh : x.net.enumerate j = i := Subtype.ext ((Net.enumerate_val hj).trans he.symm)
    rwa [hh]
  rw [← x.net.full_index x.net.enumerate (fun j => decide (j ∈ s)) _ he]
  exact hm.mem

theorem coding_respects (a : Adapter Q (words X T))
    (h : P.LocalRule c.cut 1) (hp : P.Aligned D) (hu : Completed D u)
    {t : Chain m 1 r (univ : Finset J)} (ht : Ordinary t)
    {x : Rows (a.gates G) (sites m r J) (grid (region S r A) X) (grid (region S r B) X)}
    (hx : Reorders (a.expand (P.compile r u)) x.net) :
    Respects ((injectDigits a _).comp (c.load r A))
      ((c.unpack r B).comp (readDigits a _)) u x.net.packed t (rowLocation x) := by
  intro s hs M hm
  rw [← bridgeMap_comp, digit_compress]
  have hv := supported_timeline hx s hm
  exact supported_exact a h hp hu (ht.sparse hs)
    (Net.unroll_supports (L := G.guard a) (u := (P.compile r u).guard a) hv)

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
