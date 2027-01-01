/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Packets.Union

/-!
# Sparse one-error checks at every length

The controlling parameter is the size of a **binary** constant-weight
layer. For the basic construction it suffices for this layer to be
at least 54 times the number of data sites. An additional factor
of the number of rows allows balancing the loads on rows as well.
-/

open Finset Equiv Perm

namespace Symp.Checks.Packet

variable {r u l t n m : ℕ}

/-- A pure presentation with a bound on both sides of its incidence
graph. We scale the row bound by the number of checks. -/
def Budget (n r d W : ℕ) : Prop :=
  ∃ (S : StabCode (Fin n)) (M : Fin r → Pauli (Fin n)),
    S.IsGeneratedBy M ∧ S.DistGE 3 ∧ ¬ S.IsDegenerateFor 1 ∧
    (∀ i, #(univ.filter fun j => i ∈ (M j).support) ≤ d) ∧
    (∀ j, r * (M j).weight ≤ W) ∧ n ≤ S.numLogical + r

private theorem assemble {g : Fin (3 * u) → Symp (Fin l) F2}
    (ht : 6 ≤ t) (ht' : t ≤ 11) (hu : 2 ≤ u) (hr : 3 * u ≤ r)
    (hn : l * m + t = n) (hg : Packet g (2 * u)) (b : Bool)
    (hh : 9 * l * n * (if b then r else 1) ≤ r.choose (2 * u)) (hl : 0 < l) :
    Budget n r (3 * u)
      (if b then 3 * u * n + r * (l * ((m * (3 * u)).sqrt + 1) + t) else r * n) := by
  classical
  let : NeZero r := ⟨by omega⟩
  let : NeZero l := ⟨hl.ne'⟩
  obtain ⟨h₀, h₁, h₂⟩ := Presented.six ht (by omega : t ≤ 17)
  let e : Fin (3 * u) ↪ Fin r := Fin.castLEEmb hr
  let f : Fin 6 ↪ Fin r := Fin.castLEEmb (by omega)
  let g' := place g e
  let h := place h₀ f
  let P := univ.map e
  let C := if b then P else ∅
  have hp : #P = 3 * u := by rw [card_map, card_univ, Fintype.card_fin]
  have hf : factor C = if b then r else 1 := by
    have hv : P ≠ ∅ := fun h => by rw [h, card_empty] at hp; omega
    cases b <;> simp [factor, C, hv]
  have hu' (p : Fin l × Fin 3) : #(labels g' p) = 2 * u := by
    rw [show g' = place g e from rfl, labels_place, card_map]
    exact hg.uniform p
  have hc (i : Fin l) (j : Fin r) : i ∈ support (g' j) ↔ j ∈ P := by
    have he := congrArg (j ∈ ·) (hg.cover e i)
    simpa only [mem_filter, mem_univ, true_and] using he.to_iff
  have he : Fintype.card (Fin l × Fin 3) *
      ((Fintype.card (Fin t × Fin 3) + m * Fintype.card (Fin l × Fin 3)) * factor C) ≤
        r.choose (2 * u) := by
    simp only [Fintype.card_prod, Fintype.card_fin, hf]
    refine le_trans (le_of_eq ?_) hh
    rw [← hn]
    ring
  obtain ⟨F, hF, ha, hw⟩ := pack (labels g') (labels h) C hu' he
  have hs : Separate (combine F g' h) :=
    separate_combine (hg.separate.place_rows e) (h₁.place_rows f) ha
  have ho : ∀ j k, form (combine F g' h j) (combine F g' h k) = 0 :=
    orthogonal_combine (place_orthogonal hg.orthogonal e) (place_orthogonal h₂ f)
  have hn' : Fintype.card (Sites F (Fin l) (Fin t)) = n := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, hF, Fintype.card_fin,
      Fintype.card_fin, mul_comm, hn]
  let p := Fintype.equivFinOfCardEq hn'
  obtain ⟨S, M, hM, hD, hN, hwt, hi⟩ := hs.numbered ho p (Equiv.refl _)
  refine ⟨S, M, hM, hD, hN, fun i => ?_, fun j => ?_, ?_⟩
  · rw [hi]
    rcases p.symm i with ⟨σ, z⟩ | z
    · rw [load_copy hc, hp]
    rw [load_final]
    unfold h
    rw [used_places, card_map]
    exact (card_le_univ _).trans (by rw [Fintype.card_fin]; omega)
  · rw [hwt, Equiv.refl_apply]
    split
    · rename_i hb
      have hl := hw j
      rw [show C = P from ite_eq_left hb, hp] at hl
      have ht'' : weight (h j) ≤ t := (weight_le_card _).trans_eq (Fintype.card_fin _)
      rw [weight_combine hc, Fintype.card_fin, ← hn]
      linarith [Nat.mul_le_mul_left l hl, Nat.mul_le_mul_left r ht'', Nat.zero_le (u * t)]
    exact Nat.mul_le_mul_left _ ((weight_le_card _).trans_eq hn')
  have hr' := hM.rank_le_card
  have hS := S.rank_add_numLogical
  rw [Fintype.card_fin] at hr' hS
  omega

private theorem base (hu : 2 ≤ u) :
    ∃ l, 5 ≤ l ∧ l ≤ 6 ∧ (u = 2 → l = 5) ∧
      ∃ g : Fin (3 * u) → Symp (Fin l) F2, Packet g (2 * u) := by
  rcases hu.eq_or_lt with rfl | hu
  · exact ⟨5, le_rfl, by decide, fun _ => rfl, pentad, pentad_ok⟩
  exact ⟨6, by decide, le_rfl, fun h => by omega, general hu⟩

private theorem residue (hl : 5 ≤ l) (hl' : l ≤ 6) (hn : 6 ≤ n) :
    ∃ m t, 6 ≤ t ∧ t ≤ 11 ∧ l * m + t = n := by
  refine ⟨(n - 6) / l, (n - 6) % l + 6, by omega, ?_, ?_⟩
  · have := Nat.mod_lt (n - 6) (show 0 < l by omega)
    omega
  rw [← add_assoc, Nat.div_add_mod, Nat.sub_add_cancel hn]

/-- **Maximum degree `3u` from a binary layer of weight `2u`.**
This includes the finite even-weight boundary at `u=2`. The row
count need not be even, prime or a power of two. -/
theorem site_budget (hn : 6 ≤ n) (hu : 2 ≤ u) (hr : 3 * u ≤ r)
    (hh : (if u = 2 then 45 else 54) * n ≤ r.choose (2 * u)) :
    Budget n r (3 * u) (r * n) := by
  obtain ⟨l, hl, hl', hl₂, g, hg⟩ := base hu
  obtain ⟨m, t, ht, ht', he⟩ := residue hl hl' hn
  have hi : 9 * l ≤ if u = 2 then 45 else 54 := by split <;> grind
  exact assemble ht ht' hu hr he hg false
    (by simpa only [Bool.false_eq_true, ↓reduceIte, mul_one] using
      (Nat.mul_le_mul_right n hi).trans hh) (by omega)

/-- Balancing the rows as well costs a factor of at most `r` in
the layer size. The site bound is unchanged. -/
theorem both_budgets (hn : 6 ≤ n) (hu : 2 ≤ u) (hr : 3 * u ≤ r)
    (hh : 54 * n * r ≤ r.choose (2 * u)) :
    Budget n r (3 * u) (3 * u * n + r * (6 * (n * r).sqrt + 17)) := by
  obtain ⟨l, hl, hl', _, g, hg⟩ := base hu
  obtain ⟨m, t, ht, ht', he⟩ := residue hl hl' hn
  have h₁ : 9 * l * n * r ≤ r.choose (2 * u) :=
    (Nat.mul_le_mul_right r (Nat.mul_le_mul_right n (show 9 * l ≤ 54 by omega))).trans hh
  obtain ⟨S, M, hM, hD, hp, hi, hj, hk⟩ := assemble ht ht' hu hr he hg true h₁ (by omega)
  refine ⟨S, M, hM, hD, hp, hi, fun j => (hj j).trans ?_, hk⟩
  have hm : m ≤ n := (Nat.le_mul_of_pos_left m (by omega : 0 < l)).trans (by omega)
  have hs := Nat.sqrt_le_sqrt (Nat.mul_le_mul hm hr)
  simp only [↓reduceIte]
  have hx : l * ((m * (3 * u)).sqrt + 1) ≤ 6 * ((n * r).sqrt + 1) :=
    Nat.mul_le_mul hl' (by omega)
  exact Nat.add_le_add_left (Nat.mul_le_mul_left r (by omega)) _

end Symp.Checks.Packet
