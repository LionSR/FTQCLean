/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceInitCover

/-!
# Supported representatives of a decoded open boundary

Split the entire discrepancy of the minimum-weight decoder.
Each component has zero detector syndrome on its own. If its
observable can be represented on its footprint, the sum of those
representatives is covered by pairwise disjoint half-faulty clusters.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

variable {Q V J M : Type} [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q]
  [Fintype J] [AddCommMonoid M]

theorem twice {U : Type} (u : U → F2) : u + u = 0 := by
  funext i
  exact CharTwo.add_self_eq_zero _

namespace Shadow

variable (D : Shadow V Q) (G : SimpleGraph V)

omit [Fintype V] in
theorem join {F S C : Finset V} {x y : Q → F2} (hc : C ⊆ S)
    (conn : G.IsConnectedFinset C) (half : C.card ≤ 2 * (C ∩ F).card)
    (left : F2.support x ⊆ D.foot C) (right : D.Covered G F (S \ C) (F2.support y)) :
    D.Covered G F S (F2.support (x + y)) := by
  obtain ⟨W, spec, sep, cov⟩ := right
  have dis (A : Finset V) (ha : A ∈ W) : Disjoint C A := by
    exact disjoint_left.mpr fun _ h h' => (mem_sdiff.mp ((spec A ha).1 h')).2 h
  refine ⟨insert C W, ?_, ?_, ?_⟩
  · intro A ha
    rcases mem_insert.mp ha with rfl | h
    · exact ⟨hc, conn, half⟩
    exact ⟨(spec A h).1.trans sdiff_subset, (spec A h).2⟩
  · intro A ha B hb ne
    rcases mem_insert.mp ha with rfl | h <;> rcases mem_insert.mp hb with rfl | g
    · exact (ne rfl).elim
    · exact dis _ g
    · exact (dis _ h).symm
    · exact sep _ h _ g ne
  · rw [biUnion_insert]
    intro q h
    by_cases a : x q = 0
    · have b : y q ≠ 0 := by simpa only [F2.mem_support, Pi.add_apply, a, zero_add] using h
      exact mem_union_right _ (cov (F2.mem_support.mpr b))
    exact mem_union_left _ (left (F2.mem_support.mpr a))

variable (P : DistProblem J Unit V)
  (α : (V → F2) →+ M) (β : (Q → F2) →+ M)

def Isolated (S W : Finset V) : Prop :=
  ∀ i ∈ S, ∀ j ∈ W \ S, ¬ G.Adj i j

/-- Separate the component argument from the choice of minimizer. -/
theorem divideWith (dec : Decoder P) (ch : dec.IsClusterHalving)
    (localize : ∀ g, P.H *ᵥ g = 0 → ∃ x, β x = α g ∧ F2.support x ⊆ D.foot (F2.support g))
    (f : V → F2) :
    let e := f + dec.decode (P.H *ᵥ f)
    ∃ x, β x = α e ∧ D.Covered P.adjGraph (F2.support f) univ (F2.support x) := by
  let e := f + dec.decode (P.H *ᵥ f)
  let W := F2.support e
  have he : P.H *ᵥ e = 0 := by
    rw [show e = f + _ from rfl, Matrix.mulVec_add, ch.1, twice]
  have all (S : Finset V) (sub : S ⊆ W) (iso : Isolated P.adjGraph S W) :
      ∃ x, β x = α (F2.restrict S e) ∧ D.Covered P.adjGraph (F2.support f) S (F2.support x) := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      rcases S.eq_empty_or_nonempty with rfl | nonempty
      · have z : F2.restrict ∅ e = 0 := by ext; simp
        exact ⟨0, by rw [z, map_zero, map_zero], ∅, by simp, by simp, by simp [subset_iff]⟩
      have pos : ∑ _v ∈ S, (1 : ℕ) ≠ 0 := by simpa using nonempty.card_pos.ne'
      obtain ⟨C, hc, conn, cut, hn⟩ :=
        P.adjGraph.exists_isolated_connected_sum_ne_zero S (fun _ => (1 : ℕ)) pos
      have sep : Isolated P.adjGraph C W := by
        intro i hi j hj
        by_cases h : j ∈ S
        · exact cut i hi j (mem_sdiff.mpr ⟨h, (mem_sdiff.mp hj).2⟩)
        exact iso i (hc hi) j (mem_sdiff.mpr ⟨(mem_sdiff.mp hj).1, h⟩)
      have sep' : Isolated P.adjGraph (S \ C) W := by
        intro i hi j hj a
        by_cases h : j ∈ S
        · have jC : j ∈ C := by
            by_contra t
            exact (mem_sdiff.mp hj).2 (mem_sdiff.mpr ⟨h, t⟩)
          exact cut j jC i hi a.symm
        exact iso i (mem_sdiff.mp hi).1 j (mem_sdiff.mpr ⟨(mem_sdiff.mp hj).1, h⟩) a
      obtain ⟨x, hx, hx'⟩ := localize _ (P.mulVec_eq_zero_of_component he sep)
      rw [F2.support_restrict, inter_eq_left.mpr (hc.trans sub)] at hx'
      have lt : S \ C ⊂ S := by
        obtain ⟨v, hv⟩ := Finset.ne_empty_iff_nonempty.mp
          (show C ≠ ∅ from fun t => hn (by rw [t, sum_empty]))
        exact ⟨sdiff_subset, fun h => (mem_sdiff.mp (h (hc hv))).2 hv⟩
      obtain ⟨y, hy, hy'⟩ := ih _ lt (sdiff_subset.trans sub) sep'
      refine ⟨x + y, ?_, D.join _ hc conn (ch.2 f C (hc.trans sub) sep) hx' hy'⟩
      rw [map_add, hx, hy, ← map_add]
      congr 1
      funext i
      by_cases h : i ∈ C
      · simp [h, hc h]
      simp [h]
  obtain ⟨x, hx, hx'⟩ := all W Subset.rfl (by simp [Isolated])
  have ew : F2.restrict W e = e := (F2.restrict_eq_indicator_of_subset Subset.rfl).trans
    (F2.indicator_support _)
  rw [ew] at hx
  obtain ⟨A, h, d, c⟩ := hx'
  exact ⟨x, hx, A, fun C g => ⟨subset_univ C, (h C g).2⟩, d, c⟩

theorem divide
    (localize : ∀ g, P.H *ᵥ g = 0 → ∃ x, β x = α g ∧ F2.support x ⊆ D.foot (F2.support g))
    (f : V → F2) :
    let e := f + P.minWeightDecoder.decode (P.H *ᵥ f)
    ∃ x, β x = α e ∧ D.Covered P.adjGraph (F2.support f) univ (F2.support x) :=
  D.divideWith P α β _ P.isMinWeight_minWeightDecoder.isClusterHalving localize f

end Shadow

end LatticeSurgery.Seam.Parallel.Initialization
