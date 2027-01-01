/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Clocks.Assigned
import FTQCLean.FT.Readout.CopyCapacity
import FTQCLean.FT.Readout.Clocks.Simultaneous
import FTQCLean.FT.Readout.Clocks.VariableSlots

/-!
# Optimal pipelining with unequal register widths

Each group may start data interactions as soon as it has free
copies, even while doubling proceeds on other groups. The resulting
schedule has the same capacity test as arbitrary interleaving as
soon as the number of ticks after all fanouts finish covers the peak
site degree. This concerns scheduling, with the pair-phase correction
of `Schedule.corrected` treated separately.
-/

open Finset Matrix
open scoped Kronecker

namespace PauliReadout

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {M : κ → Pauli ι} {a : κ → ℕ} {T h D : ℕ}

/-- The free ports for interaction tick `t` during doubling. -/
def available (a : κ → ℕ) (j : κ) (t : ℕ) :=
  ports a t j (0 : Fin 1)

omit [Fintype κ] in
theorem card_available (a : κ → ℕ) (j : κ) (t : ℕ) :
    #(available a j t) = slots (a j) t := by
  by_cases hl : a j ≤ 2 ^ t
  · have h : available a j t = univ := by
      ext u
      have hu := u.isLt
      simp only [available, ports, Fin.val_zero, ↓reduceIte, mem_filter, mem_univ, true_and,
        iff_true]
      omega
    rw [h, card_univ, Fintype.card_fin, slots_full hl]
  by_cases hu : a j ≤ 2 ^ (t + 1)
  · rw [available, card_ports_at j ⟨le_of_not_ge hl, hu⟩, Fin.val_zero, ite_eq_left rfl,
      slots, pow_succ]
    omega
  have he : available a j t = ∅ := by
    apply eq_empty_of_forall_notMem
    intro u hu'
    simp only [available, ports, Fin.val_zero, ↓reduceIte, mem_filter, mem_univ, true_and] at hu'
    rw [pow_succ] at hu
    omega
  rw [he, card_empty, slots, Nat.sub_eq_zero_of_le (le_of_not_ge hu), min_eq_right (Nat.zero_le _)]

omit [Fintype κ] in
theorem available_mono (a : κ → ℕ) (j : κ) {t u : ℕ} (htu : t ≤ u) :
    available a j t ⊆ available a j u := by
  have hh : 2 ^ t ≤ 2 ^ u := Nat.pow_le_pow_right (by decide) htu
  intro k hk
  simp only [available, ports, Fin.val_zero, ↓reduceIte, mem_filter, mem_univ, true_and] at hk ⊢
  omega

namespace Schedule

/-- A schedule executable during the standard doubling tree.
No equal-width assumption. -/
def DuringTree (s : Schedule M a T) : Prop :=
  ∀ j i, i ∈ (M j).support → (s.link j i).1 ∈ available a j (s.tick (j, i)).val

variable {s : Schedule M a T}

/-- Every data gate is disjoint from all concurrent and later
doubling layers, on both CNOT endpoints. -/
theorem DuringTree.idle (hs : s.DuringTree) (e : κ × ι) (he : e.2 ∈ (M e.1).support)
    {u : ℕ} (ht : (s.tick e).val ≤ u) :
    (double a (2 ^ u)).idle (s.wire e) :=
  idle_of_port (t := (0 : Fin 1)) rfl (available_mono a e.1 ht (hs _ _ he))

theorem DuringTree.commutes {r : ℕ} {M : Fin r → Pauli ι} {a : Fin r → ℕ}
    {s : Schedule M a T} (hs : s.DuringTree) (e : Fin r × ι) {u : ℕ} (ht : (s.tick e).val ≤ u) :
    Commute ((1 : Matrix (ι → F2) (ι → F2) ℂ) ⊗ₖ Layer.matrix [double a (2 ^ u)]) (s.gate e) :=
  s.gate_commute e _ (fun he => (hs.idle e he ht).1)

theorem DuringTree.uses (hs : s.DuringTree) (j : κ) (t : ℕ) :
    s.uses 0 j t ≤ slots (a j) t := by
  rw [← card_available]
  apply s.uses_le_ports
  intro i hi
  obtain ⟨hi, ht⟩ := mem_filter.mp hi
  rw [zero_add] at ht
  rw [← ht]
  exact hs _ _ hi

theorem DuringTree.pipelined (hs : s.DuringTree) : s.Pipelined 0 := by
  intro j
  obtain ⟨f, h₀, h₁, h₂⟩ := slots_canGrow (a j)
  exact ⟨f, h₀, fun t => (hs.uses _ _).trans (h₁ t),
    fun t => (Nat.add_le_add_right (hs.uses j t) _).trans (h₂ t)⟩

/-- Even arbitrary early access to data qubits cannot exceed the
single-row throughput. -/
theorem Pipelined.weight {o : ℕ} (hs : s.Pipelined o) (j : κ) :
    (M j).weight ≤ throughput (a j) (o + T) := by
  rw [← s.uses_sum o j]
  exact (hs j).cut (s.uses_le o j) (o + T) (Nat.clog 2 (a j))

end Schedule

/-- **Achievability without a factor-of-two loss.** Available
wires may be used while other groups are still doubling. -/
theorem exists_during_tree (hd : 0 < D) (ha : ∀ j, 0 < a j)
    (hw : ∀ j, a j ≤ 2 ^ h) (hi : ∀ i, #(rows M i) ≤ D)
    (hs : ∀ j, (M j).weight ≤ throughput (a j) (D + h)) :
    ∃ s : Schedule M a (D + h), s.DuringTree := by
  let S := fun j => (M j).support
  let c := fun j => slots (a j)
  have hh (j : κ) : #(S j) ≤ ∑ t ∈ range (D + h), c j t := by
    have hl : Nat.clog 2 (a j) ≤ h := Nat.clog_le_of_le_pow (hw j)
    rw [slots_sum (ha j) (by omega : Nat.clog 2 (a j) < D + h)]
    exact (GenPauli.weight_eq_card_support _).symm.le.trans (hs j)
  have hfull (j : κ) (t : ℕ) (ht : h ≤ t) : c j t = a j :=
    slots_full ((hw j).trans (Nat.pow_le_pow_right (by decide) ht))
  obtain ⟨τ, hc, hdata⟩ := booking_of_tail (S := S) (c := c) hd ha hi
    (fun _ _ => min_le_left _ _) hfull hh
  have ht : Timetable M a τ := by
    constructor
    · exact fun j t => (hc j t).trans (min_le_left _ _)
    intro i j hj k hk he
    exact hdata i j k (mem_rows.mp hj) (mem_rows.mp hk) he
  obtain ⟨s, _, hp⟩ := ht.realize_ports ha (fun j t => available a j t.val)
    (fun j t => by rw [card_available]; exact hc j t)
  exact ⟨s, hp⟩

/-- **Exact depth criterion.** Under the site-degree condition, even
allowing arbitrary interleaving cannot improve the per-row test. -/
theorem pipeline_iff (hd : 0 < D) (ha : ∀ j, 0 < a j)
    (hw : ∀ j, a j ≤ 2 ^ h) (hi : ∀ i, #(rows M i) ≤ D) :
    (∃ s : Schedule M a (D + h), s.Pipelined 0) ↔
      ∀ j, (M j).weight ≤ throughput (a j) (D + h) := by
  constructor
  · rintro ⟨s, hs⟩ j
    simpa only [zero_add] using hs.weight j
  intro hh
  obtain ⟨s, hs⟩ := exists_during_tree hd ha hw hi hh
  exact ⟨s, hs.pipelined⟩

end PauliReadout
