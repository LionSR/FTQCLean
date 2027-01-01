/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepRule.HigherDimension.Threshold

/-!
# Toom's rule in several blocks, with linear gates between the blocks

There is a chain `network A N M t j` for every label `j` in a finite set. In every round the chains
are first added up with a matrix `A t` over `F₂`, for example that of a layer of transversal CNOT
gates. Then every chain gets new errors, a syndrome with errors, and the rule.

`mem_boundaries_network`: **if there is no crowded walk for the union of the noise points of all
labels, all chains are boundaries at the end.**

The proof needs no labels: a marked vertex of a sum is marked for one of the summands, so the union
of the marked vertices of all labels has excuses in the sense of `Excused`. The price is that the
noise of all labels is counted together. The proof on paper is in Part 5 of
`docs/research/surface-memory/dklp_logical_gates_theorem_a.md`.
-/

open Finset

namespace SweepRule.Dim

variable {d L : ℕ} {Λ : Type} [Fintype Λ]
  (φ : ℕ → (Cell d L → F2) → Vertex d L → Finset (Fin d) → F2) (A : ℕ → Λ → Λ → F2)
  (N M : ℕ → Λ → Cell d L → F2)

/-- The chain of the label `j` after the gates `a`. -/
def gateMix (a : Λ → Λ → F2) (E : Λ → Cell d L → F2) (j : Λ) : Cell d L → F2 := ∑ k, a j k • E k

/-- **The chains of all labels** after `t` rounds. -/
def network : ℕ → Λ → Cell d L → F2
  | 0 => 0
  | t + 1 => fun j => next (φ t) (gateMix (A t) (network t) j) (N t j) (M t j)

/-- The noise points of all labels. -/
def netNoise : ℕ → Set (Vertex d L)
  | 0 => ∅
  | t + 1 => {w | ∃ j, noisy (N t j) (M t j) w}

/-- The marked vertices and the noise points of all labels. -/
def netOcc (t : ℕ) : Set (Vertex d L) :=
  {w | ∃ j, Marked (boundary (network φ A N M t j)) w} ∪ netNoise N M t

variable {φ A N M}

theorem boundary_mix (a : Λ → Λ → F2) (E : Λ → Cell d L → F2) (j : Λ) :
    boundary (gateMix a E j) = ∑ k, a j k • boundary (E k) := by
  have h : ∀ (b : F2) (C : Cell d L → F2), boundary (b • C) = b • boundary C := fun b C => by
    rcases F2.eq_zero_or_eq_one b with rfl | rfl
    · rw [zero_smul, zero_smul, boundary_zero]
    · rw [one_smul, one_smul]
  rw [gateMix, ← sum_congr rfl fun k _ => h _ _]
  exact map_sum boundaryHom _ _

/-- An edge of the syndrome of a sum is one of a summand. -/
theorem exists_edge_mix {a : Λ → Λ → F2} {E : Λ → Cell d L → F2} {j : Λ} {c : Cell d L}
    (h : boundary (gateMix a E j) c ≠ 0) : ∃ k, boundary (E k) c ≠ 0 := by
  by_contra! h0
  refine h ?_
  rw [boundary_mix, Finset.sum_apply]
  exact sum_eq_zero fun k _ => by rw [Pi.smul_apply, h0 k, smul_zero]

theorem exists_marked_mix {a : Λ → Λ → F2} {E : Λ → Cell d L → F2} {j : Λ} {w : Vertex d L}
    (h : Marked (boundary (gateMix a E j)) w) : ∃ k, Marked (boundary (E k)) w := by
  obtain ⟨i, h | h⟩ := h
  · exact (exists_edge_mix h).imp fun _ h => ⟨i, .inl h⟩
  · exact (exists_edge_mix h).imp fun _ h => ⟨i, .inr h⟩

/-- **The union over all labels has excuses.** -/
theorem excused_network (hφ : ∀ t, IsEroding (φ t)) :
    Excused (netOcc φ A N M) (netNoise N M) where
  zero := by
    refine Set.union_subset ?_ subset_rfl
    rintro _ ⟨j, i, hi⟩
    rw [show network φ A N M 0 j = 0 from rfl, boundary_zero] at hi
    simp at hi
  excuse t w hw hz := by
    obtain ⟨j, hj⟩ := hw.resolve_right hz
    obtain ⟨h1, I, -, h2, h3⟩ := exists_excuses (hφ t) hj fun h => hz ⟨j, h⟩
    exact ⟨fun i => (h1 i).imp fun _ h => ⟨h.2.1, .inl (exists_marked_mix h.2.2)⟩,
      I, h2, .inl (exists_marked_mix h3)⟩

theorem isChain_mix {a : Λ → Λ → F2} {E : Λ → Cell d L → F2} {n : ℕ} (h : ∀ k, IsChain n (E k))
    (j : Λ) : IsChain n (gateMix a E j) := fun c hc => by
  by_contra h0
  refine hc ?_
  rw [gateMix, Finset.sum_apply]
  exact sum_eq_zero fun k _ => by
    rw [Pi.smul_apply, not_imp_comm.1 (h k c) h0, smul_zero]

theorem isChain_network (hN : ∀ t j, IsChain 2 (N t j)) :
    ∀ t j, IsChain 2 (network φ A N M t j)
  | 0, _ => fun _ h => absurd rfl h
  | t + 1, j => ((isChain_mix (isChain_network hN t) j).add (hN t j)).add (isChain_correction _ _)

variable [NeZero L]

/-- The logical class of a sum, for one set of vertices. -/
theorem Trivial.add {S : Set (Vertex d L)} {s : ℕ} {E E' : Cell d L → F2} (h : Trivial S s E)
    (h' : Trivial S s E') : Trivial S s (E + E') := by
  obtain ⟨D, h1, h2, h3, h4⟩ := h
  obtain ⟨D', h1', h2', h3', h4'⟩ := h'
  refine ⟨D + D', fun r => (h1 r).add (h1' r), fun r c hc => ?_, fun r => ?_, ?_⟩
  · by_cases h : D r c = 0
    · exact h2' r c fun h' => hc (by rw [Pi.add_apply, Pi.add_apply, h, h', add_zero])
    · exact h2 r c h
  · rw [Pi.add_apply, boundary_add, h3, h3', boundary_add]
    funext c
    simp only [part, Pi.add_apply]
    split_ifs <;> simp
  · have h5 := add_mem h4 h4'
    rwa [add_add_add_comm, ← sum_add_distrib] at h5

theorem Trivial.gateMix {S : Set (Vertex d L)} {s : ℕ} {E : Λ → Cell d L → F2}
    (h : ∀ k, Trivial S s (E k)) (a : Λ → Λ → F2) (j : Λ) : Trivial S s (gateMix a E j) := by
  classical
  refine sum_induction _ (Trivial S s) (fun _ _ => Trivial.add) (trivial_zero _ _) fun k _ => ?_
  rcases F2.eq_zero_or_eq_one (a j k) with h0 | h0
  · rw [h0, zero_smul]; exact trivial_zero _ _
  · rw [h0, one_smul]; exact h k

/-- **Without a crowded walk for the noise of all labels, all blocks are protected.** There are no
faults after `T` rounds, and `R` more rounds, in which there may be gates.

The set `Λ` of labels is any finite set and `A t` any matrix over `F₂`, so this covers any number
of blocks and any layers of CNOT gates. The noise of all labels is counted together. -/
theorem mem_boundaries_network (hφ : ∀ t, IsEroding (φ t)) (hN : ∀ t j, IsChain 2 (N t j))
    (hd : 0 < d) {m T R : ℕ} (hm : 0 < m) (hL : 4 * m ≤ L) (hL' : 7 < L) (hR : m ≤ R)
    (hT : ∀ t ≥ T, ∀ j, N t j = 0 ∧ M t j = 0) (hB : ¬ Crowded (netNoise N M) (rate d) m) (j : Λ) :
    network φ A N M (T + R) j ∈ boundaries d L := by
  have hE := excused_network (A := A) (N := N) (M := M) hφ
  have hnoise : ∀ s, (netNoise N M s).Nonempty → s ≤ T := by
    rintro s ⟨w, hw⟩
    by_contra! h
    obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    obtain ⟨j, I, -, ⟨i, h1⟩ | ⟨S, J, -, -, h1⟩⟩ := hw
    · rw [(hT s (by omega) j).2] at h1
      simp at h1
    · rw [(hT s (by omega) j).1] at h1
      simp at h1
  have hends : ∀ t j, EndsIn (boundary (network φ A N M t j)) (netOcc φ A N M t) :=
    fun _ j _ _ h => ⟨.inl ⟨j, (marked_of_edge h).1⟩, .inl ⟨j, (marked_of_edge h).2⟩⟩
  have hind : ∀ t j, Trivial (netOcc φ A N M t) (m / 2) (network φ A N M t j) := by
    intro t
    induction t with
    | zero => exact fun _ => trivial_zero _ _
    | succ t ih =>
      intro j
      set G := gateMix (A t) (network φ A N M t) j with hG
      have hX : network φ A N M (t + 1) j = G +
          (N t j + correction (φ t) (boundary (G + N t j) + M t j)) := add_assoc _ _ _
      have h1 := hends (t + 1) j
      rw [hX] at h1 ⊢
      refine (Trivial.gateMix ih (A t) j).step (by omega) (isChain_mix (isChain_network hN t) j)
        ((hN t j).add (isChain_correction _ _)) (hE.spread hm (by omega) hB t)
        Set.subset_union_left Set.subset_union_right (fun v i h => ?_) h1 fun v S hv => ?_
      · obtain ⟨k, hk⟩ := exists_edge_mix h
        exact hends t k v i hk
      · have h2 := corners_of_ne (hφ t) (hN t j) hv
        have key : ∀ w, noisy (N t j) (M t j) w ∨ Marked (boundary G) w →
            w ∈ netOcc φ A N M t ∪ netOcc φ A N M (t + 1) := fun w h =>
          h.elim (fun h => .inr (.inr ⟨j, h⟩)) fun h => .inl (.inl (exists_marked_mix h))
        exact ⟨key _ h2.1, fun i hi => key _ (h2.2 i hi)⟩
  refine (hind (T + R) j).isBoundary (by omega) ?_
  -- no syndrome is left
  funext ⟨v, S⟩
  by_contra hc
  obtain ⟨i, rfl⟩ := card_eq_one.1 ((isChain_network hN (T + R) j).boundary _ hc)
  obtain ⟨x, hx⟩ := exists_lift v
  have hx' : x ∈ activeOf (netOcc φ A N M) (T + R) := by
    change proj L x ∈ (netOcc φ A N M (T + R) ∪ netOcc φ A N M (T + R + 1) : Set _)
    rw [hx]
    exact .inl (hends _ j v i hc).1
  obtain ⟨-, s, hs, hts⟩ := hE.exists_short_walk hm (by omega) hB hx' .refl ⟨0, hd⟩
  have := hnoise s hs
  omega

end SweepRule.Dim
