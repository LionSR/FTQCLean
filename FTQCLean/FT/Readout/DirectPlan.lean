/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Clocks.LateSigns
import FTQCLean.FT.Readout.Staggered

/-!
# A complete one-error readout plan

A plan includes an actual stabilizer and generator list, a doubling
tree, data interactions that can start during fanout, and late
controlled signs. The time and gate counts are for two-qubit gates.
The starting controls are a product and the final basis change is a
product. This is an ideal, all-to-all extraction model.
-/

open Finset Matrix AncillaMeas

namespace PauliReadout

/-- A direct circuit for reporting the syndrome of a distance-three
code. `t` counts the joint time interval containing both the doubling
tree and the data schedule. `b` counts the final correction layers. -/
structure Plan (n : ℕ) where
  r : ℕ
  S : StabCode (Fin n)
  M : Fin r → Pauli (Fin n)
  generates : S.IsGeneratedBy M
  distance : S.DistGE 3
  a : Fin r → ℕ
  h : ℕ
  t : ℕ
  b : ℕ
  positive : ∀ j, 0 < a j
  capacity : ∀ j, a j ≤ 2 ^ h
  clock : h ≤ t
  data : Schedule M a t
  during : data.DuringTree
  /-- Either a clock for sign gates, or a proof that all signs vanish.
  The latter permits a zero-length correction stage. -/
  signs : PairClock a b ⊕ PLift data.Even

namespace Plan

variable {n : ℕ} (P : Plan n)

/-- Count only the pairs with a nonzero crossing sign. -/
def corrections : ℕ :=
  ∑ j : Fin P.r, #(univ.filter fun k => j < k ∧ P.data.crossing j k = 1)

def controls := ∑ j, P.a j

def work := ∑ j, (P.M j).weight

def gates := P.work + Layer.gates (tree P.a P.h) + P.corrections

def depth := P.t + P.b

theorem signs_le : P.corrections ≤ P.r.choose 2 := by
  rw [← PairClock.pair_count]
  exact sum_le_sum fun j _ => card_le_card fun i hi =>
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.1⟩

theorem gate_count : P.gates + P.r = P.work + P.controls + P.corrections := by
  have h := tree_gates P.positive P.capacity
  rw [Fintype.card_fin] at h
  unfold gates controls
  omega

theorem gate_bound : P.gates ≤ P.work + P.controls + P.r ^ 2 := by
  have := P.signs_le
  rw [Nat.choose_two_right] at this
  have := Nat.mul_le_mul_left P.r (show P.r - 1 ≤ P.r by omega)
  rw [sq]
  have := P.gate_count
  omega

/-- Chronological matrix, including the final product basis change. -/
noncomputable def matrix :=
  P.signs.elim (fun g => P.data.late g (tree P.a P.h))
    (fun _ => P.data.complete (tree P.a P.h))

theorem unitary : P.matrixᴴ * P.matrix = 1 := by
  unfold matrix
  cases P.signs
  · exact P.data.late_unitary _ _
  exact P.data.complete_unitary _

/-- **Exact syndrome projection for each raw measurement string**,
including its scalar factor. It holds for all vectors on the data. -/
theorem extract (ψ : (Fin n → F2) → ℂ) (i : Fin n → F2) (x : Wires P.a → F2) :
    (P.matrix *ᵥ Schedule.start P.M P.a ψ) (i, x) =
      unit (P.controls - P.r) * (synProj P.M (parity P.a x) *ᵥ ψ) i := by
  have he : P.controls = Fintype.card (Wires P.a) := (wires_card P.a).symm
  rw [he, matrix]
  cases P.signs with
  | inl g => exact P.data.late_extract g P.positive (tree_fanout P.capacity) _ _ _
  | inr ht => exact ht.down.extract P.positive (tree_fanout P.capacity) _ _ _

end Plan

/-- Feasibility in a relaxation that permits arbitrary interleaving,
deducts no time or gates for signs, and charges only data gates.
The list of generators need not be independent. -/
def Relaxed (n k A G T : ℕ) : Prop :=
  ∃ (r : ℕ) (S : StabCode (Fin n)) (M : Fin r → Pauli (Fin n))
    (a : Fin r → ℕ) (o d : ℕ) (τ : Schedule M a d),
    S.IsGeneratedBy M ∧ k ≤ S.numLogical ∧ S.DistGE 3 ∧ τ.Pipelined o ∧
    ∑ j, a j ≤ A ∧ ∑ j, (M j).weight ≤ G ∧ o + d ≤ T

/-- Feasibility with a concrete circuit, including fanout and signs. -/
def Direct (n k A G T : ℕ) : Prop :=
  ∃ P : Plan n, k ≤ P.S.numLogical ∧ P.controls ≤ A ∧ P.gates ≤ G ∧ P.depth ≤ T

variable {n k A G T : ℕ}

theorem Direct.relaxed (h : Direct n k A G T) : Relaxed n k A G T := by
  obtain ⟨P, hk, hA, hG, hT⟩ := h
  refine ⟨P.r, P.S, P.M, P.a, 0, P.t, P.data, P.generates, hk, P.distance, P.during.pipelined,
    hA, ?_, ?_⟩
  · change P.work ≤ G
    unfold Plan.gates at hG
    omega
  unfold Plan.depth at hT
  omega

theorem Direct.mono {k' A' G' T' : ℕ} (h : Direct n k A G T)
    (hk : k' ≤ k) (hA : A ≤ A') (hG : G ≤ G') (hT : T ≤ T') :
    Direct n k' A' G' T' := by
  obtain ⟨P, hp, ha, hg, ht⟩ := h
  exact ⟨P, hk.trans hp, ha.trans hA, hg.trans hG, ht.trans hT⟩

end PauliReadout
