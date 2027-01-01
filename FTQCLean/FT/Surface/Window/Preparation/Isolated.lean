/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Initialization.Residual

/-!
# A last-layer comparison creates no new residual sites

Each final data column is isolated because the preparation has no
terminal check. A connected component that contains only final faults
as its nonempty fault set must therefore be a singleton. Even if all
of a one-qubit patch lies in the footprint, the support cannot grow.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open FrameDem

namespace Checks

private theorem solitary {V : Type} {G : SimpleGraph V} {v u : V}
    (h : ∀ a, ¬ G.Adj v a) (p : G.Walk v u) : u = v := by
  cases p with
  | nil => rfl
  | cons e _ => exact (h _ e).elim

variable {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]
    (A : Checks P Q) (known : Bool)

omit [DecidableEq P] in
private theorem alone (q : P) (v : Site P Q) :
    ¬ (Detector.dem A.H known (Fintype.card P)).adjGraph.Adj
      (.inl (Fin.last _, q)) v := by
  rintro ⟨_, j, e, _⟩
  by_cases h : Detector.use known j.1
  · have ne : Fin.last (Fintype.card P + 1) ≠ j.1 := by
      intro g
      have t := h.1
      rw [← g, Fin.val_last] at t
      omega
    simp [Detector.dem, h, detMat, ne] at e
  simp [Detector.dem, h] at e

theorem local_end (g : Site P Q → F2)
    (last : ∀ v, g v ≠ 0 → ∃ p, v = .inl (Fin.last _, p)) :
    F2.support (A.residual known g) ⊆ F2.support (data g (Fin.last _)) := by
  intro q hq
  obtain ⟨W, pay, _, sub⟩ := (A.covered known g).choose_spec.2
  obtain ⟨C, hc, hit⟩ := mem_biUnion.mp (sub hq)
  obtain ⟨_, conn, density⟩ := pay C hc
  have pos := conn.nonempty.card_pos
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (C ∩ F2.support g).card by omega)
  obtain ⟨mem, fault⟩ := mem_inter.mp hv
  obtain ⟨p, rfl⟩ := last v (F2.mem_support.mp fault)
  have e : C = {Sum.inl (Fin.last _, p)} := by
    refine eq_singleton_iff_unique_mem.mpr ⟨mem, ?_⟩
    intro w hw
    obtain ⟨walk⟩ := conn.preconnected ⟨_, mem⟩ ⟨w, hw⟩
    exact congrArg Subtype.val (solitary (fun _ x => A.alone known p _ x) walk)
  change q ∈ EndLayer.foot C at hit
  rw [e, EndLayer.foot, card_singleton] at hit
  have eq : q = p := by
    split at hit
    · next z => exact Fintype.card_le_one_iff.mp z q p
    obtain ⟨⟨i, u⟩, h, rfl⟩ := mem_image.mp hit
    exact (Prod.mk.inj (Sum.inl.inj (mem_singleton.mp
      (mem_toLeft.mp (mem_filter.mp h).1)))).2
  subst q
  have hit := F2.mem_support.mp fault
  exact F2.mem_support.mpr hit

end Checks

end LatticeSurgery.Seam.Parallel.Initialization
