/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.LatinSquare.ReadoutWork
import FTQCLean.Stabilizer.CheckCost.LatinSquare.Corner

/-!
# A square-root overhead for every logical payload

An augmented Latin square on `b²+1` sites guarantees `b²-3b+1`
logical qubits. Split the payload into a large square and a
remainder of size at most `2⌊√k⌋`. The second square only costs
a fourth-root correction. Any unused space can be filled at one
incidence per qubit.
-/

open Finset

namespace StabCode.Work

/-- Simultaneous upper budgets for redundancy and excess work. -/
def Fits (k R e : ℕ) : Prop := ∃ n ≤ k + R, Work n k 3 (n + 2 * k + e)

variable {k l n R P e u b : ℕ}

theorem Fits.at_length (h : Fits k R e) (hn : k + R ≤ n) :
    Work n k 3 (n + 2 * k + e) := by
  obtain ⟨s, hs, hw⟩ := h
  have he := hw.extend (n - s)
  rw [Nat.add_sub_of_le (hs.trans hn)] at he
  exact he.mono le_rfl (by omega)

theorem Fits.mono (h : Fits k R e) (hr : R ≤ P) (he : e ≤ u) : Fits k P u := by
  obtain ⟨s, hs, hw⟩ := h
  exact ⟨s, by omega, hw.mono le_rfl (by omega)⟩

theorem Fits.add (h : Fits k R e) (h' : Fits l P u) : Fits (k + l) (R + P) (e + u) := by
  obtain ⟨s, hs, hw⟩ := h
  obtain ⟨t, ht, hv⟩ := h'
  exact ⟨s + t, by omega, (hw.add hv).mono le_rfl (by omega)⟩

/-- A single square, including its corner and any excess capacity. -/
theorem Fits.square (hb : 2 ≤ b) (hk : k + 3 * b ≤ b ^ 2 + 1)
    (hr : b ^ 2 + 1 ≤ k + R) (he : 2 * b ^ 2 + 3 * b ≤ 2 * k + e + 1) :
    Fits k R e := by
  obtain ⟨S, M, hm, hd, _, hl, hw⟩ := Symp.Checks.Latin.square_code hb
  refine ⟨_, hr, of_rows hm hd (by omega) ?_⟩
  simp only [hw, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  linarith

theorem Fits.one (k : ℕ) : Fits k (5 * k.sqrt + 10) (13 * k.sqrt + 26) := by
  have hh := Nat.sqrt_le k
  have hi := Nat.lt_succ_sqrt k
  rw [Nat.succ_eq_add_one] at hi
  by_cases h : k + 1 ≤ k.sqrt ^ 2 + k.sqrt
  · apply square (b := k.sqrt + 2) (by omega) <;> linarith
  apply square (b := k.sqrt + 3) (by omega) <;> linarith

private theorem split (hk : 4 ≤ k) :
    ∃ b l, 2 ≤ b ∧ b ≤ k.sqrt + 2 ∧ l ≤ 2 * k.sqrt ∧ l ≤ k ∧
      (k - l) + 3 * b = b ^ 2 + 1 := by
  have ht : 2 ≤ k.sqrt := Nat.le_sqrt.mpr hk
  have hh := Nat.sqrt_le k
  have hi := Nat.lt_succ_sqrt k
  rw [Nat.succ_eq_add_one] at hi
  by_cases h : k + 1 ≤ k.sqrt ^ 2 + k.sqrt
  · have h₁ : k.sqrt + 1 ≤ k.sqrt ^ 2 := by nlinarith
    refine ⟨k.sqrt + 1, k + k.sqrt + 1 - k.sqrt ^ 2, by omega, by omega, ?_, by omega, ?_⟩
    · omega
    rw [show (k.sqrt + 1) ^ 2 = k.sqrt ^ 2 + 2 * k.sqrt + 1 by ring]
    rw [← sq] at hh
    omega
  refine ⟨k.sqrt + 2, k + 1 - (k.sqrt ^ 2 + k.sqrt), by omega, by omega, ?_, by omega, ?_⟩
  · have : k < k.sqrt ^ 2 + 2 * k.sqrt + 1 := by linarith
    omega
  rw [show (k.sqrt + 2) ^ 2 = k.sqrt ^ 2 + 4 * k.sqrt + 4 by ring]
  omega

/-- **Two squares.** The costs of the first square are at most
`3√k + 6` extra sites and `9√k + 15` extra interactions. Only
the remaining `2√k` logical qubits need the rounding allowance. -/
theorem Fits.two (k : ℕ) :
    Fits k (3 * k.sqrt + 5 * (2 * k.sqrt).sqrt + 16)
      (9 * k.sqrt + 13 * (2 * k.sqrt).sqrt + 41) := by
  by_cases hk : 4 ≤ k
  · obtain ⟨b, l, hb, hb', hl, hl', he⟩ := split hk
    have hs : Fits (k - l) (3 * k.sqrt + 6) (9 * k.sqrt + 15) :=
      square hb he.le (by omega) (by omega)
    have ht := hs.add (one l)
    rw [Nat.sub_add_cancel hl'] at ht
    have hh := Nat.sqrt_le_sqrt hl
    exact ht.mono (by omega) (by omega)
  have : k.sqrt < 2 := Nat.sqrt_lt.mpr (by omega)
  exact (one k).mono (by omega) (by omega)

end StabCode.Work
