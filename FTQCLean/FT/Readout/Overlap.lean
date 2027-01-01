/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Small.Overlap1000
import FTQCLean.FT.Readout.Clocks.Simultaneous
import FTQCLean.FT.Readout.Clocks.CompleteClock

/-!
# A jointly depth- and width-optimal pipelined readout

A new 988-qubit construction. The seventh layer of fanout and the first 632 interactions
take place simultaneously. The construction has depth 15, with
904 controls, 892 CNOTs and 7,864 controlled Pauli letters. The
converse allows arbitrary interleavings satisfying just the growth
constraint for copies of each row bit.
-/

open Finset PauliReadout Matrix AncillaMeas
open FTQCLean.Cert.SyndromeColumns FTQCLean.Cert.Clock

namespace Overlap1000

theorem widths (j : Fin 12) : 2 ^ 6 ≤ width j ∧ width j ≤ 2 ^ (6 + 1) :=
  range_width j

/-- The CNOT tree uses one gate for each additional wire. -/
theorem tree9 : Fanout width (tree width 7) ∧
    (tree width 7).length = 7 ∧ Layer.gates (tree width 7) = 892 := by
  have hh : ∀ j, width j ≤ 2 ^ 7 := fun j => (widths j).2
  have he := tree_gates width_pos hh
  rw [sum_width, Fintype.card_fin] at he
  exact ⟨tree_fanout hh, length_tree _ _, by omega⟩

/-- The 632 gates in the first tick can be assigned exclusively
to the control wires unused by the seventh CNOT layer. -/
theorem phase_free {M : Fin 12 → Pauli (Fin data.length)}
    (hm : ∀ j, (M j).toSymp = matrix 12 data j) :
    ∃ s : Schedule M width 9, s.Even ∧ s.Shares 6 ∧
      ∀ j i, s.tick (j, i) = time (by decide : 0 < 9) clock j i := by
  have hc (j : Fin 12) (t : Fin 9) : load 9 j t data clock ≤ #(ports width 6 j t) := by
    rw [loads, card_ports widths, limit]
    exact le_rfl
  obtain ⟨s, he, ht, hp⟩ := realize_ports hm width_pos (by decide) length_clock data_safe
    (ports width 6) hc even
  exact ⟨s, he, hp, ht⟩

/-- **An attained optimum with overlap.** The first six layers
contain only CNOTs, the seventh uses disjoint sets of controls for
both operations, and the last eight contain only data interactions.
`Schedule.Shares.idle` and `Schedule.Shares.commutes` justify the
shared layer, including its circuit matrix. -/
theorem complete9 :
    ∃ (S : StabCode (Fin 1000)) (M : Fin 12 → Pauli (Fin 1000))
      (s : Schedule M width 9),
      S.IsBasis M ∧ S.numLogical = 988 ∧ S.distance = 3 ∧ S.DistGE 3 ∧
      (∀ j, (M j).weight = 128 + 7 * width j) ∧ ∑ j, (M j).weight = 7864 ∧
      (∀ i, 7 ≤ #(rows M i) ∧ #(rows M i) ≤ 8) ∧
      (∀ j b, seedBit (M j) b = unit 1) ∧ s.Even ∧ s.Shares 6 ∧ s.Pipelined 6 ∧
      ∀ (ψ : (Fin 1000 → F2) → ℂ) i x,
        (s.complete (tree width 7) *ᵥ Schedule.start M width ψ) (i, x) =
          unit 892 * (synProj M (parity width x) *ᵥ ψ) i := by
  have he : ∃ (S : StabCode (Fin 1000)) (M : Fin 12 → Pauli (Fin 1000))
      (s : Schedule M width 9), S.IsGeneratedBy M ∧ S.DistGE 3 ∧
      (∀ j, (M j).weight = 128 + 7 * width j) ∧
      (∀ i, 7 ≤ #(rows M i) ∧ #(rows M i) ≤ 8) ∧
        (∀ j b, seedBit (M j) b = unit 1) ∧ s.Even ∧ s.Shares 6 := by
    have he' : ∃ (S : StabCode (Fin data.length)) (M : Fin 12 → Pauli (Fin data.length))
        (s : Schedule M width 9), S.IsGeneratedBy M ∧ S.DistGE 3 ∧
        (∀ j, (M j).weight = 128 + 7 * width j) ∧
        (∀ i, 7 ≤ #(rows M i) ∧ #(rows M i) ≤ 8) ∧
        (∀ j b, seedBit (M j) b = unit 1) ∧ s.Even ∧ s.Shares 6 := by
      obtain ⟨S, M, hM, hd, hm, hseed⟩ := plus_inputs length_data verified
      obtain ⟨s, hs, hp, _⟩ := phase_free hm
      refine ⟨S, M, s, hM, hd, fun j => ?_, fun i => ?_, hseed, hs, hp⟩
      · rw [GenPauli.weight_def, hm, ← touches_eq, row_weights]
      rw [rows, site_degree hm]
      exact of_decide_eq_true (List.all_eq_true.mp site_cap _ (List.get_mem _ _))
    rwa [length_data] at he'
  obtain ⟨S, M, s, hM, hd, hw, hi, hseed, hs, hp⟩ := he
  have hn := Fintype.card_fin 1000
  have hr := Light1000.rank_lower hn hd
  have hb := hM.rank_le_card
  rw [Fintype.card_fin] at hb
  have hk : S.numLogical = 988 := by have := S.rank_add_numLogical; omega
  refine ⟨S, M, s, hM.isBasis_of_card_eq (by rw [Fintype.card_fin]; omega), hk,
    Light1000.distance_eq hn hk.ge hd, hd, hw, ?_, hi, hseed, hs, hp, hp.pipelined widths,
    fun ψ i x => ?_⟩
  · simp_rw [hw]
    decide
  rw [hs.extract width_pos tree9.1, wires_card, sum_width]

section Converse

variable {κ : Type*} [Fintype κ] {n d o : ℕ}
  {M : κ → Pauli (Fin n)} {S : StabCode (Fin n)} {a : κ → ℕ}
  {s : Schedule M a d}

/-- **All cuts for the 988-qubit payload.** Only controls of an
independent subfamily are credited in this bound. -/
theorem work (hn : n ≤ 1000) (hk : 988 ≤ S.numLogical) (hd : S.DistGE 3)
    (hM : S.IsGeneratedBy M) (hs : s.Pipelined o) :
    ∃ e : Fin S.rank ↪ κ, S.IsBasis (M ∘ e) ∧
      ∀ q : ℕ, 7864 ≤ 12 * 2 ^ q + (o + d - (q + 1)) * min 1000 (∑ j, a (e j)) := by
  have he := Light1000.only_length hn hk hd
  subst n
  have hr : S.rank = 12 := by
    have ht := S.rank_add_numLogical
    have := Light1000.rank_lower (Fintype.card_fin _) hd
    rw [Fintype.card_fin] at ht
    omega
  obtain ⟨e, hb, _⟩ := hM.exists_basis_embedding
  refine ⟨e, hb, fun q => ?_⟩
  have hu := ((hs.restrict e).cut q)
  rw [Fintype.card_fin, Fintype.card_fin] at hu
  have hh := (Light1000.lower (Fintype.card_fin _) hk hd hb.isGeneratedBy).2.1.trans hu
  conv at hh => rhs; lhs; lhs; rw [hr]
  exact hh

/-- **No overlap strategy in the growth model beats 15 layers.**
At that depth it needs 904 controls even with redundant checks. -/
theorem minimum (hn : n ≤ 1000) (hk : 988 ≤ S.numLogical) (hd : S.DistGE 3)
    (hM : S.IsGeneratedBy M) (hs : s.Pipelined o) (ht : o + d ≤ 15) :
    n = 1000 ∧ o + d = 15 ∧ 904 ≤ ∑ j, a j ∧
      ∃ e : Fin S.rank ↪ κ, S.IsBasis (M ∘ e) ∧ 904 ≤ ∑ j, a (e j) := by
  classical
  obtain ⟨e, hb, h⟩ := work hn hk hd hM hs
  have hu := h 7
  have hv := Nat.mul_le_mul_right (min 1000 (∑ j, a (e j)))
    (show o + d - (7 + 1) ≤ 7 by omega)
  have hw := Nat.mul_le_mul_left (o + d - (7 + 1)) (min_le_left 1000 (∑ j, a (e j)))
  norm_num at hu hv hw
  have ha : 904 ≤ ∑ j, a (e j) := by omega
  refine ⟨Light1000.only_length hn hk hd, by omega, ha.trans ?_, e, hb, ha⟩
  have hle := sum_le_univ_sum_of_nonneg (s := univ.image e) (fun j => Nat.zero_le (a j))
  rwa [sum_image e.injective.injOn] at hle

/-- The total two-qubit gate bound includes every fanout CNOT.
No assumption about phase cancellation is needed. -/
theorem gates_lower [DecidableEq κ] {L : List (Layer (Wires a))}
    (hn : n ≤ 1000) (hk : 988 ≤ S.numLogical) (hd : S.DistGE 3)
    (hM : S.IsGeneratedBy M) (hs : s.Pipelined o) (ht : o + d ≤ 15)
    (ha : ∀ j, 0 < a j) (hL : Fanout a L) :
    892 ≤ Layer.gates L ∧ 8756 ≤ Layer.gates L + ∑ j, (M j).weight := by
  obtain ⟨hn, _, _, e, _, he⟩ := minimum hn hk hd hM hs ht
  subst n
  have hh := hL.subset ha e
  rw [Fintype.card_fin] at hh
  have h₁ := S.rank_add_numLogical
  rw [Fintype.card_fin] at h₁
  have h₂ := (Light1000.lower (Fintype.card_fin _) hk hd hM).2.1
  omega

end Converse
end Overlap1000
