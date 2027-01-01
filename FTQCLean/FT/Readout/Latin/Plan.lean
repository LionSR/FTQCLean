/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.EvenPlan
import FTQCLean.FT.Readout.Latin.Clock

/-!
# Linear gate counts with a power-law redundancy budget

With `u` pairs of symbols per site, the redundancy fraction is at
most `3u / b^(2u-1)`. At any number `d ≥ 3u` of data ticks dividing
the even alphabet size `b`, we can use exactly `3u/d` controls per
data site, counting all groups. This is a complete readout plan
with a product input and no controlled signs.
-/

open Finset Function Symp.Checks.Latin

namespace PauliReadout.Latin

variable {u d b c h : ℕ}

private theorem regular {X : Type*} [AddCommGroup X] [Fintype X] [NeZero d]
    (hu : 2 ≤ u) (hb : Fintype.card X = b) (he : 2 ∣ b) (hd : 3 * u ≤ d) (hd' : d ∣ b)
    {π : X →+ Fin d} (hp : Surjective π) (hc : c * (b * d) = b ^ (2 * u)) :
    ∃ (S : StabCode (Fin (b ^ (2 * u)))) (M : Fin (3 * u * b) → Pauli (Fin (b ^ (2 * u))))
      (τ : Schedule M (fun _ => c) d),
      S.IsGeneratedBy M ∧ S.DistGE 3 ∧ ¬ S.IsDegenerateFor 1 ∧
      (∀ i, #(rows M i) = 3 * u) ∧ (∀ j, (M j).weight = c * d) ∧ τ.Even := by
  classical
  subst b
  let p := Fintype.equivFinOfCardEq (site_card u X)
  let e := (Fintype.equivFinOfCardEq (row_card u X)).symm
  have hs := (separate (X := X) (by omega : 0 < u)).relabel p e
  obtain ⟨S, M, hM, hD, hP, hm⟩ := hs.realize
    fun j k => (Symp.form_reindex p _ _).trans (orthogonal hu he (e j) (e k))
  obtain ⟨f⟩ := Embedding.nonempty_of_card_le (α := Bank u) (β := Fin d)
    (by rw [bank_card, Fintype.card_fin]; exact hd)
  have hpos : 0 < c := Nat.pos_of_mul_pos_right (hc.symm ▸
    (show 0 < Fintype.card X ^ (2 * u) by positivity))
  obtain ⟨τ, ht⟩ := (timetable hu hp hm hc f).realize (fun _ => hpos)
  refine ⟨S, M, τ, hM, hD, hP, fun i => ?_, fun j => ?_, sign_free hu he hd' hm ht⟩
  · refine Eq.trans ?_ (site_load (p.symm i))
    exact card_equiv e fun j => by
      rw [mem_rows, touches hm, mem_filter]
      simp only [mem_univ, true_and, mem]
  rw [GenPauli.weight_def, hm, Symp.weight_reindex]
  apply Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α := X))
  rw [row_load, ← hc]
  ring

/-- **Exact two-sided loads and sign-free timetable.** Each data
site needs only `3u` interactions. Each measured check has exactly
`b^(2u-1)` targets, divided equally over the `d` ticks. -/
theorem clock (hu : 2 ≤ u) (hb : 0 < b) (he : 2 ∣ b) (hd : 3 * u ≤ d) (hd' : d ∣ b)
    (hc : c * (b * d) = b ^ (2 * u)) :
    ∃ (S : StabCode (Fin (b ^ (2 * u)))) (M : Fin (3 * u * b) → Pauli (Fin (b ^ (2 * u))))
      (τ : Schedule M (fun _ => c) d),
      S.IsGeneratedBy M ∧ S.DistGE 3 ∧ ¬ S.IsDegenerateFor 1 ∧
      (∀ i, #(rows M i) = 3 * u) ∧ (∀ j, (M j).weight = c * d) ∧ τ.Even := by
  let : NeZero d := ⟨by omega⟩
  have h₀ : 0 < b / d := Nat.div_pos (Nat.le_of_dvd hb hd') (by omega)
  let : NeZero (b / d) := ⟨h₀.ne'⟩
  exact regular (X := Fin d × Fin (b / d)) (π := AddMonoidHom.fst _ _) hu
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_div_cancel' hd']) he
    hd hd' (fun t => ⟨(t, 0), rfl⟩) hc

/-- A complete readout plan. The time is `h` fanout layers plus
`d` data layers, with exactly one CNOT per additional control. -/
theorem direct (hu : 2 ≤ u) (hb : 0 < b) (he : 2 ∣ b) (hd : 3 * u ≤ d) (hd' : d ∣ b)
    (hc : c * (b * d) = b ^ (2 * u)) (hheight : c ≤ 2 ^ h) :
    let n := b ^ (2 * u)
    let r := 3 * u * b
    Direct n (n - r) (r * c) (3 * u * n + r * c - r) (h + d) := by
  obtain ⟨S, M, τ, hM, hD, _, hi, _, ht⟩ := clock hu hb he hd hd' hc
  have hpos : 0 < c := Nat.pos_of_mul_pos_right (hc.symm ▸ (by positivity : 0 < b ^ (2 * u)))
  have hr := hM.rank_le_card
  have hk := S.rank_add_numLogical
  rw [Fintype.card_fin] at hr hk
  have h := Direct.of_even hM hD (k := b ^ (2 * u) - 3 * u * b) (by omega)
    (fun _ => hpos) (fun _ => hheight) ht
  have hw : ∑ j, (M j).weight = 3 * u * b ^ (2 * u) := by
    simp only [sum_rows, hi, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  rwa [hw, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h

end PauliReadout.Latin
