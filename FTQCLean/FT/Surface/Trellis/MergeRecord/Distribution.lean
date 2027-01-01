/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.MergeRecord.Media
import FTQCLean.FT.Surface.Trellis.MergeRecord.Record

/-!
# The probability law of the physical merge

The support of the marked tape is exactly the Bernoulli draw on
the actual occurrence ledger. All other Pauli components remain
in the mass function when computing the response.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Merged.Deadline

open Memory.Extraction
open Noise (DataBits basis)

variable {m T : ℕ}

namespace Mixed

open ToggleLaw

namespace Source

variable {A : Type} [Fintype A] (M : Source A)

noncomputable def frequency := ∑ x : A with (M.readout x).1.1 = 1, M.labels x

noncomputable def rate := M.p * M.frequency

theorem rate_pos : 0 < M.rate := by
  obtain ⟨u, e, h⟩ := M.visible
  exact mul_pos M.pos (h.trans_le (single_le_sum (f := M.labels)
    (fun i _ => M.valid.nonneg i) (mem_filter.mpr ⟨mem_univ u, e⟩)))

theorem rate_le : M.rate ≤ M.p := by
  have t : M.frequency ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => M.valid.nonneg i)).trans
      M.valid.sum_eq_one.le
  exact mul_le_of_le_one_right M.pos.le t

theorem below : M.rate < 1 := M.rate_le.trans_lt M.bound

noncomputable def one := Marked.single M.p M.labels

theorem probability : IsProbDist M.one := by
  constructor
  · rintro (_|a)
    · exact sub_nonneg.mpr M.bound.le
    exact mul_nonneg M.pos.le (M.valid.nonneg a)
  rw [Fintype.sum_option]
  simp only [one, Marked.single, ← mul_sum, M.valid.sum_eq_one, mul_one, sub_add_cancel]

theorem tested : ∑ a with M.sensed a, M.one a = M.rate := by
  rw [sum_filter, Fintype.sum_option]
  unfold rate frequency
  rw [sum_filter, mul_sum]
  simp only [sensed, reports, pulse, Option.map, Option.getD, one, Marked.single, Prod.fst_zero,
    zero_ne_one, ↓reduceIte, zero_add, mul_ite, mul_zero]
  rfl

noncomputable def weight (z : Tape A m T) := Marked.law M.p M.labels z

theorem supported : IsLocalStochastic
    (fiberWeight Marked.support (M.weight (m := m) (T := T))) (fun _ => M.p) :=
  Marked.stochastic M.pos.le M.bound.le M.valid.sum_eq_one

theorem distribution : IsProbDist (M.weight (m := m) (T := T)) := by
  constructor
  · exact Marked.nonneg M.pos.le M.bound.le M.valid.nonneg
  change ∑ z : Tape A m T, ∏ i, M.one (z i) = 1
  rw [← Fintype.prod_sum]
  simp [M.probability.sum_eq_one]

noncomputable def raw (b : F2) (o : Reports m T) :=
  ∑ z, M.weight z * born (physical (M.record z)) b o

theorem raw_prob (b : F2) : IsProbDist (M.raw (m := m) (T := T) b) := by
  constructor
  · exact fun o => sum_nonneg fun z _ =>
      mul_nonneg (M.distribution.nonneg z) ((born_prob (physical (M.record z)) b).nonneg o)
  unfold raw
  rw [sum_comm]
  simp_rw [← mul_sum, fun f => (born_prob f b).sum_eq_one, mul_one]
  exact M.distribution.sum_eq_one

end Source

end Mixed

end LatticeSurgery.Seam.Parallel.Merged.Deadline
