/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Overlap
import FTQCLean.FT.Readout.Bounds.Budget

/-!
# A sharp end-to-end resource criterion at 15 two-qubit layers

These new results couple the noiseless readout circuit to the
local-stochastic memory model. Only the memory faults are noisy.
The direct readout is exact on all data inputs and its outcomes
are coarsened to the ordinary syndrome by taking parities.
-/

open PauliReadout IsLocalStochastic.Count

namespace StabCode.Memory

variable {J B : Type*} [Fintype J] [DecidableEq J] [DecidableEq B]
  {p ε : ℝ} {n A G T : ℕ}

/-- Direct extraction with a tree of depth `h+1` and `d` interaction
ticks. The first tick can coincide with the final CNOT layer. The
resource limits are `A` controls, `G` two-qubit gates and `T` layers. -/
def TreeReadout (n k A G T : ℕ) (block : J → B) (p ε : ℝ) : Prop :=
  ∃ (r : ℕ) (S : StabCode (Fin n)) (M : Fin r → Pauli (Fin n)) (a : Fin r → ℕ)
    (h d : ℕ) (s : Schedule M a d),
    S.IsGeneratedBy M ∧ k ≤ S.numLogical ∧ Reliable S M block p ε ∧
    (∀ j, 2 ^ h ≤ a j ∧ a j ≤ 2 ^ (h + 1)) ∧ s.Even ∧ s.Shares h ∧ 0 < d ∧
    ∑ j, a j ≤ A ∧ Layer.gates (tree a (h + 1)) + ∑ j, (M j).weight ≤ G ∧ h + d ≤ T

variable [Nonempty J]

/-- **Exact joint budget.** Optimize over blocks of length at most
1,000, with a payload of at least 988 and any joint decoder. All
lower bounds hold even in the relaxed growth model. -/
theorem optimal_overlap (block : J → B) (hn : n ≤ 1000) (ht : T ≤ 15)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (he : ε < 1) (hl : ε < Fintype.card J * p)
    (hu : Fintype.card J * ((1000 : ℕ).choose 2 * p ^ 2) ≤ ε) :
    TreeReadout n 988 A G T block p ε ↔
      n = 1000 ∧ T = 15 ∧ 904 ≤ A ∧ 8756 ≤ G := by
  constructor
  · rintro ⟨r, S, M, a, h, d, s, hM, hk, hr, ha, _, hs, _, hA, hG, hT⟩
    have hd := hr.distance_sharp hM hp hp' he (t := 1) (by rwa [pow_one])
    have hc := hs.pipelined ha
    obtain ⟨h₁, h₂, h₃, _⟩ := Overlap1000.minimum hn hk hd hM hc (hT.trans ht)
    have hb := Overlap1000.gates_lower hn hk hd hM hc (hT.trans ht)
      (fun j => lt_of_lt_of_le (by positivity) (ha j).1) (tree_fanout (fun j => (ha j).2))
    exact ⟨h₁, by omega, h₃.trans hA, hb.2.trans hG⟩
  rintro ⟨rfl, rfl, hA, hG⟩
  obtain ⟨S, M, s, hM, hk, _, hd, _, hw, _, _, hE, hs, _⟩ := Overlap1000.complete9
  refine ⟨12, S, M, Overlap1000.width, 6, 9, s, hM.isGeneratedBy, hk.ge,
    ?_, Overlap1000.widths, hE, hs, by decide, ?_, ?_, by decide⟩
  · refine (reliable_of_distance hM.isGeneratedBy block hp hp' (t := 2) (by simp) hd).mono ?_
    rw [Fintype.card_fin]
    exact (mul_le_mul_of_nonneg_left (sharp_le_choose (by decide) hp hp')
      (Nat.cast_nonneg _)).trans hu
  · rwa [Overlap1000.sum_width]
  rw [hw, Overlap1000.tree9.2.2]
  exact hG

/-- A trillion block-rounds, arbitrary assignment to blocks. -/
theorem trillion_fifteen (block : J → B) (hn : n ≤ 1000) (hJ : Fintype.card J = 10 ^ 12) :
    TreeReadout n 988 A G 15 block (1 / 10 ^ 16) (1 / 2 ^ 40) ↔
      n = 1000 ∧ 904 ≤ A ∧ 8756 ≤ G := by
  rw [optimal_overlap block hn le_rfl (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [hJ]) (by norm_num [hJ, Nat.choose_two_right])]
  simp

end StabCode.Memory
