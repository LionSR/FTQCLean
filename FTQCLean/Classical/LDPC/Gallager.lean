/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Powerset
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-!
# Gallager's ensemble of LDPC codes: the counting

Gallager's ensemble (R. G. Gallager, *Low-Density Parity-Check Codes*, MIT Press 1963,
Chapter 2) stacks `c` copies of the parity-check matrix whose rows are disjoint blocks of `r`
ones, each copy with its columns permuted at random. Every row has weight `r` and every column
weight `c`. This file proves the first-moment bound that gives such codes a large minimum
distance: for `c ≥ 4` and `16 D⁷ r⁴ ≤ n`, some choice of the `c` permutations leaves no nonzero
codeword of weight at most `D` (`exists_noSmallSupport`).

The bits are the points `Fin b × Fin r`, `n = b r`; block `j` is `{j} × Fin r`. A set `T` of
bits is **block-even** (`BlockEven`) if it meets every block in an even number of points; a set
`S` is a codeword support for the permutation `σ` exactly when `σ '' S` is block-even.

* `card_filter_map_mul_choose`: the fraction of permutations `σ` with `σ '' S` in a family `P`
  of sets is the fraction of `#S`-subsets in `P` (all images of `S` are equally likely).
* `card_blockEven_le`: a block-even set of `w` points lies in `w / 2` blocks.
* `exists_noSmallSupport`: the union bound.

Source: R. G. Gallager, *Low-Density Parity-Check Codes* (1963), Chapter 2 (the ensemble and the
minimum-distance bound); the constants here are chosen for a short proof, not for sharpness.
-/

open Finset Equiv Nat

namespace Gallager

/-! ### Images of a set under a random permutation -/

section Perm

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The permutations sending `S` onto `T`. -/
def fiber (S T : Finset α) : Finset (Perm α) :=
  univ.filter fun σ => S.map σ.toEmbedding = T

omit [Fintype α] [DecidableEq α] in
theorem exists_perm_map_eq [Finite α] {S T : Finset α} (h : #S = #T) :
    ∃ τ : Perm α, S.map τ.toEmbedding = T := by
  classical
  have := Fintype.ofFinite α
  have e : {x // x ∈ S} ≃ {x // x ∈ T} := Fintype.equivOfCardEq (by simp [h])
  refine ⟨Equiv.extendSubtype e, Finset.eq_of_subset_of_card_le ?_ (by simp [h])⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
  exact Equiv.extendSubtype_mem e x hx

omit [Fintype α] [DecidableEq α] in
theorem map_mul (S : Finset α) (τ σ : Perm α) :
    S.map (τ * σ).toEmbedding = (S.map σ.toEmbedding).map τ.toEmbedding := by
  rw [Finset.map_map]; rfl

theorem card_fiber_eq {S T : Finset α} (h : #S = #T) : #(fiber S T) = #(fiber S S) := by
  obtain ⟨τ, hτ⟩ := exists_perm_map_eq h
  symm
  refine Finset.card_nbij' (fun σ => τ * σ) (fun σ => τ⁻¹ * σ) ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [fiber, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hσ ⊢
    rw [map_mul, hσ, hτ]
  · intro σ hσ
    simp only [fiber, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hσ ⊢
    rw [map_mul, hσ, ← hτ, ← map_mul, inv_mul_cancel]
    ext x; simp only [mem_map_equiv]; rfl
  · intro σ _; exact inv_mul_cancel_left τ σ
  · intro σ _; exact mul_inv_cancel_left τ σ

theorem sum_card_fiber (S : Finset α) :
    ∑ T ∈ powersetCard #S univ, #(fiber S T) = (Fintype.card α)! := by
  rw [← Fintype.card_perm, ← Finset.card_univ]
  refine (Finset.card_eq_sum_card_fiberwise (f := fun σ : Perm α => S.map σ.toEmbedding)
    fun σ _ => ?_).symm
  simp

theorem card_fiber_mul_choose (S : Finset α) :
    #(fiber S S) * (Fintype.card α).choose #S = (Fintype.card α)! := by
  rw [← sum_card_fiber S, Finset.sum_congr rfl fun T hT =>
    card_fiber_eq (mem_powersetCard.1 hT).2.symm, Finset.sum_const, card_powersetCard,
    card_univ]
  simp [mul_comm]

/-- **All images of `S` are equally likely**: the number of permutations `σ` with `σ '' S` in
`P`, times `C(n, #S)`, is the number of `#S`-subsets in `P` times `n!`. -/
theorem card_filter_map_mul_choose (S : Finset α) (P : Finset α → Prop) [DecidablePred P] :
    #(univ.filter fun σ : Perm α => P (S.map σ.toEmbedding)) * (Fintype.card α).choose #S =
      #((powersetCard #S univ).filter P) * (Fintype.card α)! := by
  have hmem : ∀ σ ∈ univ.filter (fun σ : Perm α => P (S.map σ.toEmbedding)),
      S.map σ.toEmbedding ∈ (powersetCard #S univ).filter P := by
    intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ
    simp [hσ]
  have h : #(univ.filter fun σ : Perm α => P (S.map σ.toEmbedding)) =
      ∑ T ∈ (powersetCard #S univ).filter P, #(fiber S T) := by
    rw [Finset.card_eq_sum_card_fiberwise hmem]
    refine Finset.sum_congr rfl fun T hT => congrArg card ?_
    ext σ
    simp only [fiber, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; exact ⟨h ▸ (mem_filter.1 hT).2, h⟩
  rw [h, Finset.sum_congr rfl fun T hT =>
    card_fiber_eq (mem_powersetCard.1 (mem_filter.1 hT).1).2.symm, Finset.sum_const]
  simp only [nsmul_eq_mul, Nat.cast_id]
  rw [mul_assoc, card_fiber_mul_choose]

end Perm

/-! ### Block-even sets -/

section Blocks

variable {b r : ℕ}

/-- `T` meets every block `{j} × Fin r` in an even number of points. -/
def BlockEven (T : Finset (Fin b × Fin r)) : Prop := ∀ j, Even #(T.filter (·.1 = j))

instance : DecidablePred (BlockEven (b := b) (r := r)) := fun _ =>
  Fintype.decidableForallFintype

/-- A block-even set meets at most half as many blocks as it has points. -/
theorem two_mul_card_image_le {T : Finset (Fin b × Fin r)} (hT : BlockEven T) :
    2 * #(T.image Prod.fst) ≤ #T := by
  rw [Finset.card_eq_sum_card_image Prod.fst T, mul_comm]
  have := Finset.card_nsmul_le_sum (T.image Prod.fst) (fun j => #(T.filter (·.1 = j))) 2
    fun j hj => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hj
      have hne : #(T.filter (·.1 = x.1)) ≠ 0 :=
        Finset.card_ne_zero.2 ⟨x, mem_filter.2 ⟨hx, rfl⟩⟩
      obtain ⟨k, hk⟩ := hT x.1
      omega
  simpa [nsmul_eq_mul] using this

/-- **Block-even sets of `w` points lie in `w / 2` blocks**, so there are at most
`C(b, w / 2) · C(r (w / 2), w)` of them. -/
theorem card_blockEven_le {w : ℕ} (hw : w / 2 ≤ b) :
    #((powersetCard w (univ : Finset (Fin b × Fin r))).filter BlockEven) ≤
      b.choose (w / 2) * (w / 2 * r).choose w := by
  classical
  calc #((powersetCard w (univ : Finset (Fin b × Fin r))).filter BlockEven)
      ≤ #((powersetCard (w / 2) (univ : Finset (Fin b))).biUnion
          fun U => powersetCard w (U ×ˢ (univ : Finset (Fin r)))) := by
        refine card_le_card fun T hT => ?_
        obtain ⟨hTw, hTe⟩ := mem_filter.1 hT
        obtain ⟨-, hTw⟩ := mem_powersetCard.1 hTw
        have h1 : #(T.image Prod.fst) ≤ w / 2 := by
          have := two_mul_card_image_le hTe
          omega
        obtain ⟨U, hTU, -, hU⟩ := Finset.exists_subsuperset_card_eq (subset_univ _) h1
          (by simpa using hw)
        refine mem_biUnion.2 ⟨U, mem_powersetCard.2 ⟨subset_univ _, hU⟩,
          mem_powersetCard.2 ⟨fun x hx => ?_, hTw⟩⟩
        exact mem_product.2 ⟨hTU (mem_image_of_mem _ hx), mem_univ _⟩
    _ ≤ ∑ U ∈ powersetCard (w / 2) (univ : Finset (Fin b)),
          #(powersetCard w (U ×ˢ (univ : Finset (Fin r)))) := card_biUnion_le
    _ = b.choose (w / 2) * (w / 2 * r).choose w := by
        rw [Finset.sum_congr rfl fun U hU => by
          rw [card_powersetCard, card_product, (mem_powersetCard.1 hU).2, card_univ,
            Fintype.card_fin]]
        simp [nsmul_eq_mul]

end Blocks

/-! ### Arithmetic -/

theorem choose_le_pow' (n k : ℕ) : n.choose k ≤ n ^ k := by
  have h1 := Nat.descFactorial_eq_factorial_mul_choose n k
  have h2 := Nat.descFactorial_le_pow n k
  have h3 := Nat.factorial_pos k
  calc n.choose k ≤ k ! * n.choose k := Nat.le_mul_of_pos_left _ h3
    _ ≤ n ^ k := h1 ▸ h2

theorem pow_le_choose_mul {n w : ℕ} (h : 2 * w ≤ n + 2) : n ^ w ≤ n.choose w * (2 * w) ^ w := by
  have h1 := Nat.descFactorial_eq_factorial_mul_choose n w
  have h2 := Nat.pow_sub_le_descFactorial n w
  have h3 := Nat.factorial_le_pow w
  calc n ^ w ≤ (2 * (n + 1 - w)) ^ w := Nat.pow_le_pow_left (by omega) w
    _ = 2 ^ w * (n + 1 - w) ^ w := mul_pow _ _ _
    _ ≤ 2 ^ w * (w ! * n.choose w) := Nat.mul_le_mul_left _ (h1 ▸ h2)
    _ ≤ 2 ^ w * (w ^ w * n.choose w) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h3)
    _ = n.choose w * (2 * w) ^ w := by rw [mul_pow]; ring

theorem regroup (P A B w : ℕ) :
    2 ^ w * (P * A ^ (4 * w)) * (B ^ w) ^ 3 = P * (2 * A ^ 4 * B ^ 3) ^ w := by
  rw [pow_mul A 4 w, ← pow_mul B w 3, mul_comm w 3, pow_mul B 3 w, mul_pow, mul_pow]
  ac_rfl

/-- The per-weight estimate with four layers. -/
theorem two_pow_mul_bound_le {b r w : ℕ} (hr : 0 < r) (hw : 16 * w ^ 7 * r ^ 4 ≤ b * r) :
    2 ^ w * (b.choose (w / 2) * (w / 2 * r).choose w) ^ 4 ≤ ((b * r).choose w) ^ 3 := by
  set n := b * r
  set E := b.choose (w / 2) * (w / 2 * r).choose w
  set C := n.choose w
  rcases Nat.eq_zero_or_pos w with rfl | hw0
  · simp [E, C]
  have hn1 : 1 ≤ n := by
    have : 0 < 16 * w ^ 7 * r ^ 4 := by positivity
    omega
  have hbn : b ≤ n := Nat.le_mul_of_pos_right b hr
  have hwn : 2 * w ≤ n + 2 := by
    have : w ≤ w ^ 7 := Nat.le_self_pow (by norm_num) w
    have : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ hr
    nlinarith
  have hE : E ≤ n ^ (w / 2) * (w * r) ^ w := by
    refine Nat.mul_le_mul ((choose_le_pow' _ _).trans (Nat.pow_le_pow_left hbn _))
      ((choose_le_pow' _ _).trans (Nat.pow_le_pow_left ?_ _))
    exact Nat.mul_le_mul_right _ (Nat.div_le_self w 2)
  have hE4 : E ^ 4 ≤ n ^ (2 * w) * (w * r) ^ (4 * w) := by
    calc E ^ 4 ≤ (n ^ (w / 2) * (w * r) ^ w) ^ 4 := Nat.pow_le_pow_left hE 4
      _ = n ^ (4 * (w / 2)) * (w * r) ^ (4 * w) := by rw [mul_pow, ← pow_mul, ← pow_mul]; ring
      _ ≤ n ^ (2 * w) * (w * r) ^ (4 * w) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hn1 (by omega))
  have hC : n ^ w ≤ C * (2 * w) ^ w := pow_le_choose_mul hwn
  have hpos : 0 < ((2 * w) ^ w) ^ 3 := by positivity
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc 2 ^ w * E ^ 4 * ((2 * w) ^ w) ^ 3
      ≤ 2 ^ w * (n ^ (2 * w) * (w * r) ^ (4 * w)) * ((2 * w) ^ w) ^ 3 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hE4)
    _ = n ^ (2 * w) * (2 * (w * r) ^ 4 * (2 * w) ^ 3) ^ w := by
        exact regroup _ _ _ w
    _ = n ^ (2 * w) * (16 * w ^ 7 * r ^ 4) ^ w := by
        congr 2; ring
    _ ≤ n ^ (2 * w) * n ^ w := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw w)
    _ = (n ^ w) ^ 3 := by rw [← pow_mul, ← pow_add]; ring_nf
    _ ≤ (C * (2 * w) ^ w) ^ 3 := Nat.pow_le_pow_left hC 3
    _ = C ^ 3 * ((2 * w) ^ w) ^ 3 := mul_pow _ _ _

/-- A geometric sum: if `2 ^ w X_w ≤ M` for `1 ≤ w ≤ D` and `M > 0`, then
`∑_{w=1}^{D} X_w < M`. -/
theorem sum_lt_of_two_pow_mul_le {X : ℕ → ℕ} {M D : ℕ} (hM : 0 < M)
    (h : ∀ w, 1 ≤ w → w ≤ D → 2 ^ w * X w ≤ M) : ∑ w ∈ range D, X (w + 1) < M := by
  have key : ∀ D', D' ≤ D → 2 ^ D' * ∑ w ∈ range D', X (w + 1) + M ≤ 2 ^ D' * M := by
    intro D' hD'
    induction D' with
    | zero => simp
    | succ D' ih =>
      have ih := ih (by omega)
      have hX := h (D' + 1) (by omega) hD'
      rw [pow_succ] at hX
      rw [Finset.sum_range_succ, pow_succ]
      nlinarith
  have := key D le_rfl
  have h2 : 0 < 2 ^ D := by positivity
  by_contra hne
  push Not at hne
  have := Nat.mul_le_mul_left (2 ^ D) hne
  omega

/-! ### The union bound -/

section Union

variable {b r : ℕ}

/-- The permutations `σ` for which `S` is the support of a codeword of the layer `σ`. -/
def good (S : Finset (Fin b × Fin r)) : Finset (Perm (Fin b × Fin r)) :=
  univ.filter fun σ => BlockEven (S.map σ.toEmbedding)

theorem card_points : Fintype.card (Fin b × Fin r) = b * r := by simp

/-- The number of block-even sets of `w` points is at most `C(n, w)`. -/
theorem card_blockEven_le_choose (w : ℕ) :
    #((powersetCard w (univ : Finset (Fin b × Fin r))).filter BlockEven) ≤ (b * r).choose w := by
  refine (card_filter_le _ _).trans ?_
  rw [card_powersetCard, card_univ, card_points]

/-- **The per-set estimate**: for a set `S` of `w` points, `1 ≤ w`, `16 w⁷ r⁴ ≤ n` and `c ≥ 4`
layers, `2 ^ w · C(n, w) · #good(S) ^ c ≤ (n!) ^ c`. -/
theorem two_pow_mul_card_good_le {c w : ℕ} (hr : 0 < r) (hc : 4 ≤ c)
    (hw : 16 * w ^ 7 * r ^ 4 ≤ b * r) {S : Finset (Fin b × Fin r)} (hS : #S = w) :
    2 ^ w * (b * r).choose w * #(good S) ^ c ≤ ((b * r)!) ^ c := by
  set C := (b * r).choose w
  set EB := #((powersetCard w (univ : Finset (Fin b × Fin r))).filter BlockEven)
  have hcount : #(good S) * C = EB * (b * r)! := by
    have := card_filter_map_mul_choose S (BlockEven (b := b) (r := r))
    rwa [card_points, hS] at this
  have hbw : w ≤ b := by
    rcases Nat.eq_zero_or_pos w with rfl | hw0
    · exact Nat.zero_le _
    have : w * r ≤ 16 * w ^ 7 * r ^ 4 := by
      have h1 : w ≤ w ^ 7 := Nat.le_self_pow (by norm_num) w
      have h2 : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
      have h3 : w ^ 7 * r ^ 4 ≤ 16 * w ^ 7 * r ^ 4 := by
        rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by norm_num)
      exact (Nat.mul_le_mul h1 h2).trans h3
    exact Nat.le_of_mul_le_mul_right (this.trans hw) hr
  have hC : 0 < C := Nat.choose_pos (hbw.trans (Nat.le_mul_of_pos_right b hr))
  have hEB4 : 2 ^ w * EB ^ 4 ≤ C ^ 3 :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (card_blockEven_le (r := r) ((Nat.div_le_self w 2).trans hbw)) 4)).trans
      (two_pow_mul_bound_le hr hw)
  have hEBC : EB ≤ C := card_blockEven_le_choose w
  have hEBc : 2 ^ w * EB ^ c ≤ C ^ (c - 1) := by
    calc 2 ^ w * EB ^ c = 2 ^ w * EB ^ 4 * EB ^ (c - 4) := by
          rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hc]
      _ ≤ C ^ 3 * C ^ (c - 4) := Nat.mul_le_mul hEB4 (Nat.pow_le_pow_left hEBC _)
      _ = C ^ (c - 1) := by rw [← pow_add]; congr 1; omega
  have hpos : 0 < C ^ (c - 1) := by positivity
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc 2 ^ w * C * #(good S) ^ c * C ^ (c - 1) = 2 ^ w * (#(good S) * C) ^ c := by
        obtain ⟨k, hk⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
        rw [hk, Nat.add_sub_cancel]
        ring
    _ = 2 ^ w * EB ^ c * ((b * r)!) ^ c := by rw [hcount, mul_pow, mul_assoc]
    _ ≤ C ^ (c - 1) * ((b * r)!) ^ c := Nat.mul_le_mul_right _ hEBc
    _ = ((b * r)!) ^ c * C ^ (c - 1) := mul_comm _ _

/-- **Gallager's ensemble has no small codewords for some choice of permutations.** With
`c ≥ 4` layers, row weight `r > 0`, and `16 D⁷ r⁴ ≤ n = b r`, there are permutations
`σ₀, …, σ_{c-1}` of the `n` bits such that no nonempty set of at most `D` bits is a codeword
support of every layer. -/
theorem exists_noSmallSupport {c D : ℕ} (hr : 0 < r) (hc : 4 ≤ c)
    (hD : 16 * D ^ 7 * r ^ 4 ≤ b * r) :
    ∃ σ : Fin c → Perm (Fin b × Fin r), ∀ S : Finset (Fin b × Fin r), S.Nonempty → #S ≤ D →
      ∃ i, ¬ BlockEven (S.map (σ i).toEmbedding) := by
  classical
  set M := ((b * r)!) ^ c
  let bad : Finset (Fin c → Perm (Fin b × Fin r)) :=
    (range D).biUnion fun w => (powersetCard (w + 1) univ).biUnion fun S =>
      Fintype.piFinset fun _ => good S
  have hbad : #bad < Fintype.card (Fin c → Perm (Fin b × Fin r)) := by
    have hcard : Fintype.card (Fin c → Perm (Fin b × Fin r)) = M := by
      simp [M, Fintype.card_perm]
    rw [hcard]
    calc #bad ≤ ∑ w ∈ range D, #((powersetCard (w + 1) univ).biUnion fun S =>
          Fintype.piFinset fun _ : Fin c => good S) := card_biUnion_le
      _ ≤ ∑ w ∈ range D, ∑ S ∈ powersetCard (w + 1) (univ : Finset (Fin b × Fin r)),
          #(good S) ^ c := by
        refine Finset.sum_le_sum fun w _ => card_biUnion_le.trans (le_of_eq ?_)
        exact Finset.sum_congr rfl fun S _ => by rw [Fintype.card_piFinset_const]
      _ < M := by
        refine sum_lt_of_two_pow_mul_le (X := fun w => ∑ S ∈ powersetCard w
          (univ : Finset (Fin b × Fin r)), #(good S) ^ c) (by positivity) fun w hw1 hwD => ?_
        have hw : 16 * w ^ 7 * r ^ 4 ≤ b * r :=
          le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_left hwD 7))) hD
        have hC : 0 < (b * r).choose w := by
          have := two_pow_mul_card_good_le (c := c) hr hc hw (S := ∅)
          rcases Nat.eq_zero_or_pos ((b * r).choose w) with h | h
          · exfalso
            have hbr : w ≤ b * r := by
              have : w ≤ 16 * w ^ 7 * r ^ 4 := by
                have h1 : w ≤ w ^ 7 := Nat.le_self_pow (by norm_num) w
                have h2 : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ hr
                nlinarith
              omega
            exact absurd h (Nat.choose_pos hbr).ne'
          · exact h
        refine Nat.le_of_mul_le_mul_right ?_ hC
        calc 2 ^ w * (∑ S ∈ powersetCard w (univ : Finset (Fin b × Fin r)), #(good S) ^ c) *
              (b * r).choose w
            = ∑ S ∈ powersetCard w (univ : Finset (Fin b × Fin r)),
                2 ^ w * (b * r).choose w * #(good S) ^ c := by
              rw [Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun S _ => by ring
          _ ≤ ∑ _S ∈ powersetCard w (univ : Finset (Fin b × Fin r)), M :=
              Finset.sum_le_sum fun S hS =>
                two_pow_mul_card_good_le hr hc hw (mem_powersetCard.1 hS).2
          _ = M * (b * r).choose w := by
              rw [Finset.sum_const, card_powersetCard, card_univ, card_points, nsmul_eq_mul,
                Nat.cast_id,
                mul_comm]
  obtain ⟨σ, -, hσ⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := bad) (t := univ)
    (by simpa using hbad)
  refine ⟨σ, fun S hS hSD => ?_⟩
  by_contra hall
  push Not at hall
  apply hσ
  have hS1 : 1 ≤ #S := Finset.card_pos.2 hS
  refine mem_biUnion.2 ⟨#S - 1, mem_range.2 (by omega), mem_biUnion.2 ⟨S,
    mem_powersetCard.2 ⟨subset_univ _, by omega⟩, Fintype.mem_piFinset.2 fun i => ?_⟩⟩
  exact mem_filter.2 ⟨mem_univ _, hall i⟩

end Union

end Gallager
