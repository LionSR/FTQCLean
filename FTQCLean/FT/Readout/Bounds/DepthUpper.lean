/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.DirectPlan
import FTQCLean.Stabilizer.CheckCost.Packets.PackedFamily
import Mathlib.Data.Nat.Sqrt

/-!
# Economical depth and gate count at all control widths

Equal groups of `c` controls can be used from `c = 1` up to one
control per data site in total. Both the depth and the number of
gates include fanout and correction of all nontrivial signs.
-/

open Finset

namespace PauliReadout

variable {n r d c s : ℕ}

private theorem rounded_work {x y : ℕ} (hy : 0 < y) : (x ⌈/⌉ y) * y ≤ x + y := by
  rw [mul_comm, Nat.ceilDiv_eq_add_pred_div]
  exact (Nat.mul_div_le _ _).trans (by omega)

/-- One construction for both the width-limited and the site-limited
regime. `d` bounds site degree and `d n / r` bounds check weight. -/
theorem balanced_plan {S : StabCode (Fin n)} {M : Fin r → Pauli (Fin n)}
    (hM : S.IsGeneratedBy M) (hd : S.DistGE 3) (hr : 0 < r) (hd' : 0 < d)
    (hi : ∀ i, #(rows M i) ≤ d) (hj : ∀ j, r * (M j).weight ≤ d * n)
    (hc : 0 < c) (ha : r * c ≤ n) :
    ∃ P : Plan n, P.S = S ∧ P.controls = r * c ∧ P.gates ≤ d * n + r * c + r ^ 2 ∧
      P.depth = (d * n ⌈/⌉ (r * c)) + Nat.clog 2 c + (r ⌈/⌉ c) ∧
      P.depth * (r * c) ≤ Nat.clog 2 c * (r * c) + d * n + 2 * (r * c) + r ^ 2 := by
  let D := (d * n) ⌈/⌉ (r * c)
  let h := Nat.clog 2 c
  have hp : 0 < r * c := by positivity
  have hD : d * n ≤ r * c * D := (ceilDiv_le_iff_le_mul hp).mp le_rfl
  have hD' : d ≤ D := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [mul_comm]
    exact (Nat.mul_le_mul_left d ha).trans hD
  have hp' := hd'.trans_le hD'
  let a := fun _ : Fin r => c
  have hh : c ≤ 2 ^ h := Nat.le_pow_clog (by decide) _
  have hu (j : Fin r) : (M j).weight ≤ throughput (a j) (D + h) := by
    have h₁ : (M j).weight ≤ D * c := by
      apply Nat.le_of_mul_le_mul_left _ hr
      exact (hj j).trans (hD.trans_eq (by ring))
    have h₂ := (startup_cost hc (show Nat.clog 2 c < D + h by unfold h; omega)).1
    rw [show D + h - Nat.clog 2 c = D by unfold h; omega] at h₂
    exact h₁.trans h₂
  obtain ⟨τ, hτ⟩ := exists_during_tree (M := M) (a := a) hp' (fun _ => hc) (fun _ => hh)
    (fun i => (hi i).trans hD') hu
  obtain ⟨g⟩ := PairClock.ceil_depth (a := a) hc (fun _ => le_rfl)
  let P : Plan n :=
    ⟨r, S, M, hM, hd, a, h, D + h, r ⌈/⌉ c, fun _ => hc, fun _ => hh,
      Nat.le_add_left _ _, τ, hτ, .inl g⟩
  have hctrl : P.controls = r * c := by
    change (∑ _ : Fin r, c) = r * c
    simp
  refine ⟨P, rfl, hctrl, ?_, rfl, ?_⟩
  · have hw : P.work ≤ d * n := by
      change ∑ j, (M j).weight ≤ _
      rw [sum_rows]
      simpa only [card_univ, Fintype.card_fin, smul_eq_mul, mul_comm] using
        sum_le_card_nsmul univ (fun i => #(rows M i)) d (fun i _ => hi i)
    exact P.gate_bound.trans (Nat.add_le_add_right (Nat.add_le_add hw hctrl.le) _)
  have h₁ : D * (r * c) ≤ d * n + r * c := rounded_work hp
  have h₂ := Nat.mul_le_mul_left r (rounded_work (x := r) hc)
  change (D + Nat.clog 2 c + (r ⌈/⌉ c)) * _ ≤ _
  linarith

/-- **Upper bound at every group size.** A single code and its
presentation permit this full range of widths. Even after charging
ancillas, CNOTs and CZs, both the gate budget and the depth save a
square-root term. -/
theorem packed_plans (hs : 4 ≤ s) (hn : 16 * s ^ 2 + 24 * s ≤ n) (hn' : 4 * n ≤ 4 ^ s) :
    ∃ S : StabCode (Fin n), n ≤ S.numLogical + (2 * s + 6) ∧ S.DistGE 3 ∧
      ¬ S.IsDegenerateFor 1 ∧ ∀ c : ℕ, 0 < c → (2 * s + 6) * c ≤ n →
      ∃ P : Plan n, P.S = S ∧ P.controls = (2 * s + 6) * c ∧
        2 * P.gates + s.sqrt / 2 * n ≤ (3 * s + 15) * n ∧
        2 * P.depth * P.controls + s.sqrt / 2 * n ≤
          2 * Nat.clog 2 c * P.controls + (3 * s + 17) * n := by
  let l := s.sqrt / 2
  have hl : 4 * l ^ 2 ≤ s := by
    have hh := Nat.pow_le_pow_left (show 2 * l ≤ s.sqrt by dsimp [l]; omega) 2
    linarith [Nat.sqrt_le' s]
  have hl' : 1 ≤ l := by
    have : 2 ≤ s.sqrt := Nat.le_sqrt'.mpr hs
    dsimp [l]
    omega
  obtain ⟨S, M, d, hM, hd, hp, hk, hd', hd'', hi, hj⟩ :=
    Symp.Checks.Packed.capacities hs hl hl' hn hn'
  refine ⟨S, hk, hd, hp, fun c hc ha => ?_⟩
  obtain ⟨P, hS, hA, hG, _, hT⟩ := balanced_plan (M := M) hM hd (by omega) hd' hi hj hc ha
  have hr : (2 * s + 6) ^ 2 ≤ n := by nlinarith
  have hh := Nat.mul_le_mul_right n hd''
  refine ⟨P, hS, hA, ?_, ?_⟩
  · change 2 * P.gates + l * n ≤ _
    linarith
  change 2 * P.depth * P.controls + l * n ≤ _
  rw [hA]
  linarith

end PauliReadout
