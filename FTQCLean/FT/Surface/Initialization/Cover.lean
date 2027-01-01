/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Initialization.Counting

/-!
# Simultaneous charges to many residual coordinates

The witnessing events need no stochastic independence. After choosing
a cluster we remove all its spacetime sites before paying for the
remaining qubits. A cluster can pay for several of the requested
coordinates at once.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

variable {Q V Ω : Type} [DecidableEq V] [DecidableEq Q]

namespace Shadow

variable (D : Shadow V Q) (G : SimpleGraph V)

def Covered (faults R : Finset V) (U : Finset Q) : Prop :=
  ∃ W : Finset (Finset V),
    (∀ C ∈ W, C ⊆ R ∧ G.IsConnectedFinset C ∧ C.card ≤ 2 * (C ∩ faults).card) ∧
    (∀ C ∈ W, ∀ C' ∈ W, C ≠ C' → Disjoint C C') ∧ U ⊆ W.biUnion D.foot

variable [Fintype V]

theorem peel {q : Q} {U : Finset Q} (hq : q ∈ U) {R F : Finset V} (h : D.Covered G F R U) :
    ∃ C ∈ (D.options G q).filter (· ⊆ R),
      C.card ≤ 2 * (C ∩ F).card ∧ D.Covered G F (R \ C) (U \ D.foot C) := by
  obtain ⟨W, good, sep, cov⟩ := h
  obtain ⟨C, hc, hit⟩ := mem_biUnion.mp (cov hq)
  obtain ⟨sub, conn, hC⟩ := good C hc
  refine ⟨C, mem_filter.mpr ⟨(D.mem_options G).mpr ⟨hit, conn⟩, sub⟩, hC, W.erase C,
    ?_, fun a ha b hb => sep a (mem_of_mem_erase ha) b (mem_of_mem_erase hb), ?_⟩
  · intro a ha
    obtain ⟨hne, ha'⟩ := mem_erase.mp ha
    refine ⟨?_, (good a ha').2⟩
    intro v hv
    exact mem_sdiff.mpr ⟨(good a ha').1 hv, disjoint_left.mp (sep a ha' C hc hne) hv⟩
  · intro u hu
    obtain ⟨ho, hn⟩ := mem_sdiff.mp hu
    obtain ⟨a, ha, h⟩ := mem_biUnion.mp (cov ho)
    exact mem_biUnion.mpr ⟨a, mem_erase.mpr ⟨fun e => hn (e ▸ h), ha⟩, h⟩

theorem witnessed [DecidableRel G.Adj] (degree : ∀ v, (G.neighborFinset v).card ≤ 10)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (path : Ω → Finset V) (R : Finset V) (U : Finset Q) :
    Witnessed path (fun _ => loss r) R (fun ω => D.Covered G (path ω) R U) (r ^ U.card) := by
  classical
  induction U using Finset.strongInductionOn generalizing R with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
    · exact (Witnessed.top R).mono (by rfl) (fun _ _ => trivial) (by simp)
    let S := (D.options G q).filter (· ⊆ R)
    let E (C : Finset V) (ω : Ω) :=
      C.card ≤ 2 * (C ∩ path ω).card ∧ D.Covered G (path ω) (R \ C) (U \ D.foot C)
    have pos (x : V) : 0 ≤ loss r := sq_nonneg _
    have step (C : Finset V) (hc : C ∈ S) :
        Witnessed path (fun _ => loss r) R (E C) ((1 / 2048) ^ C.card * r ^ U.card) := by
      obtain ⟨mem, sub⟩ := mem_filter.mp hc
      have hit := ((D.mem_options G).mp mem).1
      have lt : U \ D.foot C ⊂ U :=
        ⟨sdiff_subset, fun he => (mem_sdiff.mp (he hq)).2 hit⟩
      have next := ih _ lt (R \ C)
      refine ((half path hr hr' C).and pos
        (disjoint_left.mpr fun _ hv hw => (mem_sdiff.mp hw).2 hv) next).mono
        (union_subset sub sdiff_subset) (fun _ e => e) ?_
      have le : U.card ≤ C.card + (U \ D.foot C).card := by
        have h := card_le_card (show U ⊆ D.foot C ∪ U \ D.foot C by
          intro u hu
          by_cases t : u ∈ D.foot C
          · exact mem_union_left _ t
          · exact mem_union_right _ (mem_sdiff.mpr ⟨hu, t⟩))
        exact (h.trans (card_union_le _ _)).trans (Nat.add_le_add_right (D.size C) _)
      rw [show r / 2048 = 1 / 2048 * r by ring, mul_pow, mul_assoc, ← pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr hr' le) (by positivity)
    refine (Witnessed.biUnion pos S step).mono (biUnion_subset.mpr fun _ _ => Subset.rfl)
      (fun _ e => D.peel G hq e) ?_
    rw [← Finset.sum_mul]
    apply mul_le_of_le_one_left (by positivity)
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans
      (D.cost G degree q)

end Shadow

end LatticeSurgery.Seam.Parallel.Initialization
