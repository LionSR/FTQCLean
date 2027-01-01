/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.BandDecoder.Cutoff
import FTQCLean.FT.Surface.Initialization.Ledger

/-!
# Physical support of the shortened detector graph

Each graph vertex is assigned a distinct node of the complete
physical schedule. The two input data bits of a check can still
be affected by the same physical gate. We use the original joint
contact relation and retain its fan-out bound.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Merged.Deadline

open Memory.Extraction
open Noise (DataBits basis)

variable {m T : ℕ}

namespace Short

open Time.Detector (pack)

variable {r : ℕ} (hr : r ≤ T)

def assign : Time.Detector.Slot m r ↪ Nodes m T where
  toFun
    | .inl (.inl (j, q)) => .inl ((index hr j).castSucc, q)
    | .inl (.inr (j, c)) => .inr (.inl (index hr j, c))
    | .inr q => .inl (Fin.last _, .inl q)
  inj' := by
    rintro ((⟨i, q⟩|⟨i, c⟩)|q) ((⟨j, v⟩|⟨j, d⟩)|v) h <;>
      simp_all [index, Fin.ext_iff] <;> omega

theorem visible (f : Ledger m T) (v : Time.Detector.Slot m r)
    (h : pack (shorten hr (errors f)) v ≠ 0) :
    ((checks m).series T).values f (assign hr v) ≠ 0 := by
  intro e
  apply h
  rcases v with (⟨i, q⟩|⟨i, c⟩)|q
  · exact congrArg Prod.fst ((data_value f (index hr i) q).symm.trans e)
  · exact congrArg Prod.fst (((checks m).active_round f (index hr i)
      (.inr (.inl c))).symm.trans e)
  rfl

variable {Ω : Type} (path : Ω → Support m T) (labels : Ω → Location m T → Stamp)

noncomputable def effective (ω : Ω) :=
  F2.support (pack (shorten hr (errors (Merged.draw path labels ω))))

theorem reached (ω : Ω) :
    effective hr path labels ω ⊆
      (Initialization.narrow (contacts m T) (assign hr)).reached path ω := by
  let : DecidableEq (Nodes m T) := Merged.nodesEq m T
  intro v h
  have mark := visible hr _ v (F2.mem_support.mp h)
  obtain ⟨l, hl, he⟩ := ((checks m).series T).hit ((table m T).path path)
    (fun w => (table m T).expand (labels w)) ω _ (mem_filter.mpr ⟨mem_univ _, Or.inr mark⟩)
  obtain ⟨x, hx, rfl⟩ := mem_map.mp he
  exact Bell.Contact.sees _ path hx hl

end Short

end LatticeSurgery.Seam.Parallel.Merged.Deadline
