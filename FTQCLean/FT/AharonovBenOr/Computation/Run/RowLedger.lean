/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Response.Stochastic
import FTQCLean.FT.AharonovBenOr.Threshold.Backend.Variation

/-!
# Actual occupied addresses in the reordered timed circuit
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open PhysicalClock SupportedChannel

variable [DecidableEq J] [DecidableEq (sites m r J)]

variable (z : Rows G (sites m r J) A B)

def rowLocation (j : J × Address m r) : Option z.net.Live :=
  if h : (address m r J).symm j ∈ z.net.events.toFinset then
    some ⟨(address m r J).symm j, h⟩ else none

omit [DecidableEq J] in
theorem rowLocation_iff (j : J × Address m r) (i : z.net.Live) :
    rowLocation z j = some i ↔ (address m r J).symm j = i.val := by
  constructor
  · unfold rowLocation
    split
    · exact fun h => congrArg Subtype.val (Option.some.inj h)
    simp
  intro he
  simp [rowLocation, he, i.property]

variable [Fintype J]

omit [DecidableEq J] in
theorem rowLocation_once : ReuseLE (rowLocation z) 1 :=
  reuseLE_one _ fun i j a hi hj =>
    (address m r J).symm.injective
      (((rowLocation_iff z i a).mp hi).trans ((rowLocation_iff z j a).mp hj).symm)

theorem row_marked (F : Finset z.net.Live) :
    z.flags F = flatten m r (marks (pull (rowLocation z) F)) := by
  funext i
  rw [Bool.eq_iff_iff, physical_hit]
  simp only [Rows.flags, decide_eq_true_eq, mem_map, rowLocation_iff, Equiv.symm_apply_apply,
    Rows.ledger, Function.Embedding.coeFn_mk]
  exact exists_congr fun j => and_congr_right fun _ => eq_comm

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
