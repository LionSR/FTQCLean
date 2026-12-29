/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.DisjointQuotas
import FTQCLean.FT.Readout.Pipeline

/-!
# Scheduling with an arbitrary initial sequence of control capacities

Allow each row its own sequence of available controls. Assume there
are at least as many final, unrestricted ticks as the peak data-site
degree. Then each row's total capacity is the only remaining test.
The proof schedules just the necessary number of early interactions
by Hall's theorem, followed by a bipartite edge colouring.
-/

open Finset

namespace PauliReadout

variable {ι κ : Type*} [Finite ι] [DecidableEq ι] [Fintype κ]
  {S : κ → Finset ι} {a : κ → ℕ} {D h : ℕ} {c : κ → ℕ → ℕ}

/-- Assign one tick to each requested incidence. Each site has
one port and each row has `c j t` ports on tick `t`. -/
def Booking (S : κ → Finset ι) (c : κ → ℕ → ℕ) (T : ℕ) : Prop :=
  ∃ τ : κ → ι → Fin T,
    (∀ j t, #((S j).filter fun i => τ j i = t) ≤ c j t.val) ∧
    ∀ i j k, i ∈ S j → i ∈ S k → τ j i = τ k i → j = k

private theorem book_full (hd : 0 < D) (ha : ∀ j, 0 < a j)
    (hc : ∀ j t, c j t = a j)
    (hs : ∀ j, #(S j) ≤ D * a j)
    (hi : ∀ i, #(univ.filter fun j => i ∈ S j) ≤ D) : Booking S c D := by
  let := Fintype.ofFinite ι
  let P := fun j => (⟨fun i => if i ∈ S j then 1 else 0, 0, 0⟩ : Pauli ι)
  have he (j : κ) : (P j).support = S j := by
    ext i
    simp [P, GenPauli.mem_support]
  have hw (j : κ) : (P j).weight ≤ D * a j := by
    rw [GenPauli.weight_eq_card_support, he]
    exact hs _
  obtain ⟨s⟩ := (schedule_iff P ha hd).mpr ⟨hw, fun i => by simpa [rows, he] using hi i⟩
  refine ⟨fun j i => s.tick (j, i), fun j t => ?_, ?_⟩
  · rw [hc]
    simpa [Schedule.uses, Schedule.slice, he, Fin.val_inj] using s.uses_le 0 j t.val
  intro i j k hj hk ht
  exact s.data i (mem_rows.mpr (by rwa [he])) (mem_rows.mpr (by rwa [he])) ht

omit [Finite ι] [Fintype κ] in
private theorem prepend {T : ℕ} {U : κ → Finset ι}
    (hb : ∀ j, #(U j) ≤ c j 0) (hd : ∀ i j k, i ∈ U j → i ∈ U k → j = k)
    (ht : Booking (fun j => S j \ U j) (fun j t => c j (t + 1)) T) :
    Booking S c (T + 1) := by
  obtain ⟨τ, hc, hi⟩ := ht
  let σ := fun j i => if i ∈ U j then (0 : Fin (T + 1)) else (τ j i).succ
  refine ⟨σ, fun j t => ?_, fun i j k hj hk he => ?_⟩
  · cases t using Fin.cases with
    | zero =>
      have h : (S j).filter (fun i => σ j i = 0) ⊆ U j := by
        intro i hi
        by_contra hne
        simpa [σ, hne] using (mem_filter.mp hi).2
      exact (card_le_card h).trans (hb j)
    | succ t =>
      refine le_trans (card_le_card ?_) (hc j t)
      intro i hi
      obtain ⟨hi, hh⟩ := mem_filter.mp hi
      by_cases hm : i ∈ U j
      · exact (Fin.succ_ne_zero t (by simpa [σ, hm] using hh.symm)).elim
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hi, hm⟩, by simpa [σ, hm] using hh⟩
  by_cases h₁ : i ∈ U j <;> by_cases h₂ : i ∈ U k
  · exact hd i j k h₁ h₂
  · exact (Fin.succ_ne_zero (τ k i) (by simpa [σ, h₁, h₂] using he.symm)).elim
  · simp [σ, h₁, h₂] at he
  exact hi i j k (mem_sdiff.mpr ⟨hj, h₁⟩) (mem_sdiff.mpr ⟨hk, h₂⟩)
    (by simpa [σ, h₁, h₂] using he)

omit [Fintype κ] in
private theorem tail_budget (hfull : ∀ j t, h + 1 ≤ t → c j t = a j) (j : κ) (D : ℕ) :
    D * a j ≤ ∑ t ∈ range (D + h), c j (t + 1) := by
  rw [add_comm D, sum_range_add]
  refine le_trans ?_ (Nat.le_add_left _ _)
  have he (t : ℕ) : c j (h + t + 1) = a j := hfull j _ (by omega)
  simp [he]

/-- **Variable-capacity scheduling.** With `D` full ticks at the
end covering the maximum site load, a total capacity test per row
suffices, irrespective of early capacity fluctuations. -/
theorem booking_of_tail (hd : 0 < D) (ha : ∀ j, 0 < a j)
    (hi : ∀ i, #(univ.filter fun j => i ∈ S j) ≤ D)
    (hc : ∀ j t, c j t ≤ a j) (hfull : ∀ j t, h ≤ t → c j t = a j)
    (hs : ∀ j, #(S j) ≤ ∑ t ∈ range (D + h), c j t) : Booking S c (D + h) := by
  induction h generalizing S c with
  | zero =>
    have he (j : κ) (t : ℕ) := hfull j t (Nat.zero_le _)
    refine book_full hd ha he (fun j => ?_) hi
    simpa [he] using hs j
  | succ h ih =>
    let r := fun j => ∑ t ∈ range (D + h), c j (t + 1)
    let b := fun j => #(S j) - r j
    have hb (j : κ) : b j ≤ c j 0 := by
      have hh := hs j
      rw [← Nat.add_assoc, sum_range_succ'] at hh
      exact Nat.sub_le_iff_le_add'.mpr hh
    have hm (j : κ) : D * b j ≤ #(S j) := by
      by_cases hh : #(S j) ≤ r j
      · simp [b, Nat.sub_eq_zero_of_le hh]
      have ht : D * a j ≤ r j := tail_budget hfull j D
      exact (Nat.mul_le_mul_left D ((hb j).trans (hc j 0))).trans (by omega)
    obtain ⟨U, hu, hcard, hdisj⟩ := exists_disjoint_quota S b hd hm hi
    rw [← Nat.add_assoc]
    refine prepend (U := U) (fun j => (hcard j).le.trans (hb j)) hdisj ?_
    refine ih (fun i => ?_) (fun j t => hc j (t + 1)) (fun j t ht => hfull j _ (by omega))
      (fun j => ?_)
    · refine le_trans (card_le_card ?_) (hi i)
      intro j hj
      exact mem_filter.mpr ⟨mem_univ _, (mem_sdiff.mp (mem_filter.mp hj).2).1⟩
    rw [card_sdiff_of_subset (hu j), hcard]
    change #(S j) - (#(S j) - r j) ≤ r j
    omega

end PauliReadout
