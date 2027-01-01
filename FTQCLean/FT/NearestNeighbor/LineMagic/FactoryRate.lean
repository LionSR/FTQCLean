/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.NearestNeighbor.LineMagic.FactoryCirc
/-!
# The amplitude of the bad slots after rounds of distillation

Gottesman, Section 13.4 with Section 15.8.3. A round of distillation with at most thirty inputs
is bad when more than one of its inputs is bad. If the operators of the sets of bad raw inputs
are locally bounded with the rate `ω`, the operators of the sets of bad slots of the consumer
after `r` rounds are locally bounded with the rate `facRate r ω`, where one round maps the
rate `x` to `∑_{j ≥ 2} C(30, j) (j - 1) x^j ≤ 2700 x²`: the rate decreases doubly
exponentially in `r` below the threshold `ω ≤ 1/5400`.

## Main statements

* `BS5Fac.isLocallyBounded_sumBad`: local boundedness of the bad slots, in the presence of
  other locations whose faults are kept as they are.
* `BS5Fac.facRate_le`: `facRate r ω ≤ (1/2700) (1/2)^(2^r)` for `ω ≤ 1/5400`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 13.4, Section 15.8.3 (eq. (15.67)).
-/

open Finset
open BS5Tower (cellBad cellRate isLocallyBounded_cellBad)

set_option synthInstance.maxSize 1024

namespace BS5Fac

/-- **The rate of a bad round** with `n` inputs of rate `x`:
`∑_{2 ≤ j ≤ n} C(n, j) (j - 1) x^j`. -/
def cellPoly (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ (range (n + 1)).filter (1 < ·), (n.choose j : ℝ) * ((j - 1 : ℕ) : ℝ) * x ^ j

/-- **The rate of a bad slot of the consumer after `r` rounds**, from the rate `ω` of a bad raw
input. -/
def facRate : ℕ → ℝ → ℝ
  | 0, ω => ω
  | r + 1, ω => cellPoly 30 (facRate r ω)

theorem cellPoly_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ cellPoly n x :=
  sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (pow_nonneg hx _)

theorem facRate_nonneg : ∀ (r : ℕ) {ω : ℝ}, 0 ≤ ω → 0 ≤ facRate r ω
  | 0, _, h => h
  | r + 1, _, h => cellPoly_nonneg 30 (facRate_nonneg r h)

/-- A term of `cellPoly 30 x` for `x ≤ 1/5400`: `C(30, j) (j - 1) x^j ≤ 900 x² (1/90)^(j - 2)`,
from `C(30, j) ≤ 30^j` and `j - 1 ≤ 2^(j - 2)`. -/
theorem cellPoly_thirty_term_le {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ 1 / 5400) {j : ℕ} (hj : 1 < j) :
    ((30 : ℕ).choose j : ℝ) * ((j - 1 : ℕ) : ℝ) * x ^ j ≤ 900 * x ^ 2 * (1 / 90) ^ (j - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
  have h1 : ((30 : ℕ).choose (k + 2) : ℝ) ≤ 30 ^ (k + 2) := by
    exact_mod_cast Nat.choose_le_pow 30 (k + 2)
  have h2 : ((k + 2 - 1 : ℕ) : ℝ) ≤ 2 ^ k := by
    rw [show k + 2 - 1 = k + 1 by omega]
    exact_mod_cast Nat.lt_two_pow_self
  have h3 : x ^ (k + 2) ≤ x ^ 2 * (1 / 5400) ^ k := by
    rw [pow_add, mul_comm]
    gcongr
  have h4 : (1 / 90 : ℝ) ^ k = 30 ^ k * 2 ^ k * (1 / 5400) ^ k := by
    rw [← mul_pow, ← mul_pow]
    norm_num
  calc _ ≤ 30 ^ (k + 2) * 2 ^ k * (x ^ 2 * (1 / 5400) ^ k) := by gcongr
    _ = 900 * x ^ 2 * (1 / 90) ^ (k + 2 - 2) := by
      rw [Nat.add_sub_cancel, h4, pow_add]
      ring

/-- **One round squares the rate, up to a constant**: `cellPoly 30 x ≤ 2700 x²` for
`0 ≤ x ≤ 1/5400`. -/
theorem cellPoly_thirty_le {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ 1 / 5400) :
    cellPoly 30 x ≤ 2700 * x ^ 2 := by
  have hs : ∑ j ∈ (range 31).filter (1 < ·), (1 / 90 : ℝ) ^ (j - 2) ≤ 3 := by
    simp only [sum_filter, sum_range_succ, sum_range_zero]
    norm_num
  calc cellPoly 30 x ≤ ∑ j ∈ (range 31).filter (1 < ·), 900 * x ^ 2 * (1 / 90) ^ (j - 2) :=
        sum_le_sum fun j hj => cellPoly_thirty_term_le h0 hx (mem_filter.mp hj).2
    _ = 900 * x ^ 2 * ∑ j ∈ (range 31).filter (1 < ·), (1 / 90 : ℝ) ^ (j - 2) :=
        (mul_sum ..).symm
    _ ≤ 900 * x ^ 2 * 3 := by gcongr
    _ = 2700 * x ^ 2 := by ring

/-- **Below the threshold the rate decreases doubly exponentially**: for `ω ≤ 1/5400`,
`facRate r ω ≤ (1/2700) (1/2)^(2^r)`. -/
theorem facRate_le (r : ℕ) {ω : ℝ} (h0 : 0 ≤ ω) (hω : ω ≤ 1 / 5400) :
    facRate r ω ≤ 1 / 2700 * (1 / 2) ^ 2 ^ r := by
  induction r with
  | zero =>
    change ω ≤ _
    linarith
  | succ r ih =>
    have hn := facRate_nonneg r h0
    have hp : (1 / 2 : ℝ) ^ 2 ^ r ≤ 1 / 2 :=
      pow_le_of_le_one (by norm_num) (by norm_num) (by positivity)
    calc facRate (r + 1) ω = cellPoly 30 (facRate r ω) := rfl
      _ ≤ 2700 * facRate r ω ^ 2 := cellPoly_thirty_le hn (by linarith)
      _ ≤ 2700 * (1 / 2700 * (1 / 2) ^ 2 ^ r) ^ 2 := by gcongr
      _ = 1 / 2700 * (1 / 2) ^ 2 ^ (r + 1) := by
        rw [pow_succ 2 r, pow_mul]
        ring

/-- `cellPoly` is monotone in the number of inputs, for a nonnegative rate. -/
theorem cellPoly_mono {m n : ℕ} (hmn : m ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    cellPoly m x ≤ cellPoly n x := by
  unfold cellPoly
  calc ∑ j ∈ (range (m + 1)).filter (1 < ·), (m.choose j : ℝ) * ((j - 1 : ℕ) : ℝ) * x ^ j
      ≤ ∑ j ∈ (range (m + 1)).filter (1 < ·), (n.choose j : ℝ) * ((j - 1 : ℕ) : ℝ) * x ^ j :=
        sum_le_sum fun j _ => by gcongr
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (filter_subset_filter _ (range_subset_range.mpr (by omega))) fun _ _ _ => by positivity

/-- The amplitude of a cell of at most `n` locations of rate `x`, more than one of which is
faulty, is at most `cellPoly n x`. -/
theorem cellRate_const_le {L Cell : Type} (cell : Cell → Finset L) {n : ℕ} {x : ℝ}
    (hx : 0 ≤ x) (c : Cell) (hc : #(cell c) ≤ n) :
    cellRate cell (fun _ => 1) (fun _ => x) c ≤ cellPoly n x := by
  refine le_trans (le_of_eq ?_) (cellPoly_mono hc hx)
  rw [cellRate, cellPoly, sum_filter, sum_filter]
  simp only [prod_const, Nat.choose_one_right]
  rw [sum_powerset_apply_card (fun m => if 1 < m then ((m - 1 : ℕ) : ℝ) * x ^ m else 0)]
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> simp [nsmul_eq_mul, mul_assoc]

variable {Out : Type}

/-- **The bad slots of the consumer and the other faulty locations**: a set of raw inputs and
other locations is sent to the bad slots of the consumer (`FCirc.badR`) and the same other
locations. -/
noncomputable def sumBad (r : ℕ) (F : FCirc Out) {P : Type}
    (Ω : Finset ((FCirc.rounds r F).S ⊕ P)) : Finset (F.S ⊕ P) :=
  (FCirc.badR r F Ω.toLeft).disjSum Ω.toRight

/-- The intersection of a set of `α ⊕ β` with the left copy of a set `s` of `α` is the left copy
of the intersection of its left part with `s`. -/
theorem inter_map_inl {α β : Type*} [DecidableEq α] [DecidableEq β] (u : Finset (α ⊕ β))
    (s : Finset α) : u ∩ s.map .inl = (u.toLeft ∩ s).map .inl := by
  ext (a | b) <;> simp

/-- **The cells of one round, beside other locations**: the inputs of the round of a slot of
`F`, and every other location alone. -/
noncomputable def sumCell (F : FCirc Out) (P : Type) : F.S ⊕ P → Finset (F.distill.S ⊕ P)
  | .inl s => (F.cells s).map .inl
  | .inr p => {.inr p}

/-- The thresholds of the cells of `sumCell`: a round is bad with more than one bad input, another
location with one fault. -/
def sumThr (F : FCirc Out) (P : Type) : F.S ⊕ P → ℕ := Sum.elim (fun _ => 1) fun _ => 0

/-- The cells of `sumCell` are pairwise disjoint. -/
theorem sumCell_disjoint (F : FCirc Out) (P : Type) :
    ∀ a b, a ≠ b → Disjoint (sumCell F P a) (sumCell F P b)
  | .inl s, .inl s', h => (disjoint_map _).mpr
      (F.cells_disjoint s s' fun h' => h (congrArg Sum.inl h'))
  | .inl _, .inr _, _ => disjoint_singleton_right.mpr (by simp [sumCell])
  | .inr _, .inl _, _ => disjoint_singleton_left.mpr (by simp [sumCell])
  | .inr _, .inr _, h => disjoint_singleton.mpr fun h' =>
      h (congrArg Sum.inr (Sum.inr_injective h'))

/-- **The bad cells of `sumCell`** are the bad rounds of `F` and the faulty other locations. -/
theorem cellBad_sumCell (F : FCirc Out) {P : Type} [Fintype P] [DecidableEq P]
    (Φ : Finset (F.distill.S ⊕ P)) :
    cellBad (sumCell F P) (sumThr F P) Φ =
      (cellBad F.cells (fun _ => 1) Φ.toLeft).disjSum Φ.toRight := by
  ext (s | p)
  · rw [inl_mem_disjSum]
    simp only [cellBad, mem_filter, mem_univ, true_and]
    change 1 < #(Φ ∩ (F.cells s).map .inl) ↔ _
    rw [inter_map_inl, card_map]
  · rw [inr_mem_disjSum, mem_toRight]
    simp only [cellBad, mem_filter, mem_univ, true_and]
    change 0 < #(Φ ∩ {.inr p}) ↔ _
    by_cases h : Sum.inr p ∈ Φ
    · simp [h]
    · simp [h, inter_singleton_of_notMem h]

/-- **The amplitude of the cells of `sumCell`**: at most `cellPoly 30 x` for a round whose inputs
have the rate `x`, and the rate of the location for another location. -/
theorem cellRate_sumCell_le (F : FCirc Out) {P : Type} {x : ℝ} (hx : 0 ≤ x) (ρ : P → ℝ) :
    ∀ c, cellRate (sumCell F P) (sumThr F P) (Sum.elim (fun _ => x) ρ) c ≤
      Sum.elim (fun _ => cellPoly 30 x) ρ c
  | .inl s => by
    refine le_trans (le_of_eq ?_) (cellRate_const_le (sumCell F P) hx (.inl s) ?_)
    · refine sum_congr rfl fun T hT => congrArg _ (prod_congr rfl fun l hl => ?_)
      obtain ⟨a, -, rfl⟩ := mem_map.mp (mem_powerset.mp (mem_filter.mp hT).1 hl)
      rfl
    · simpa [sumCell] using F.card_cells_le s
  | .inr p => by
    have h : (({.inr p} : Finset (F.distill.S ⊕ P)).powerset.filter fun T => 0 < #T) =
        {{.inr p}} := by
      ext T
      simp only [mem_filter, mem_powerset, mem_singleton, subset_singleton_iff, card_pos]
      constructor
      · rintro ⟨rfl | rfl, h⟩
        · exact absurd h (by simp)
        · rfl
      · rintro rfl
        simp
    change ∑ T ∈ ({.inr p} : Finset (F.distill.S ⊕ P)).powerset.filter (fun T => 0 < #T),
      ((#T - 1).choose 0 : ℝ) * ∏ l ∈ T, Sum.elim (fun _ => x) ρ l ≤ ρ p
    rw [h, sum_singleton]
    simp

/-- **Fibres of a map fixing every set**: the operators of its fibres are those of the sets. -/
theorem isLocallyBounded_fibre_of_eq {X : Type} [Fintype X] [DecidableEq X] {E : Type*}
    [SeminormedAddCommGroup E] {W : Finset X → E} {p : X → ℝ} (g : Finset X → Finset X)
    (hg : ∀ Ω, g Ω = Ω) (hW : IsLocallyBounded W p) :
    IsLocallyBounded (fun Ω' => ∑ Ω with g Ω = Ω', W Ω) p := by
  have h : ∀ Ω', ∑ Ω with g Ω = Ω', W Ω = W Ω' := fun Ω' => by
    simp [hg, filter_eq']
  simpa only [h] using hW

/-- **One round, beside other locations.** Let `b` send a set of locations of `X` to a set of
inputs of the rounds of `F` and other locations, and let `g` send it to the bad rounds of `F`
and the same other locations. If the operators of the fibres of `b` are locally bounded with
the rate `x` on the inputs of the rounds and `ρ` on the other locations, the operators of the
fibres of `g` are locally bounded with the rate `cellPoly 30 x` on the slots of `F` and `ρ` on
the other locations. -/
theorem isLocallyBounded_round (F : FCirc Out) {P : Type} [Fintype P] [DecidableEq P]
    {X : Type} [Fintype X] {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {W : Finset X → E} (b : Finset X → Finset (F.distill.S ⊕ P))
    (g : Finset X → Finset (F.S ⊕ P))
    (hg : ∀ Ω, g Ω = (cellBad F.cells (fun _ => 1) (b Ω).toLeft).disjSum (b Ω).toRight)
    {x : ℝ} (hx : 0 ≤ x) {ρ : P → ℝ} (hρ : ∀ p, 0 ≤ ρ p)
    (hb : IsLocallyBounded (fun Φ => ∑ Ω with b Ω = Φ, W Ω) (Sum.elim (fun _ => x) ρ)) :
    IsLocallyBounded (fun Ω' => ∑ Ω with g Ω = Ω', W Ω)
      (Sum.elim (fun _ => cellPoly 30 x) ρ) := by
  have hr : ∀ l : F.distill.S ⊕ P, 0 ≤ Sum.elim (fun _ => x) ρ l := by
    rintro (_ | p)
    exacts [hx, hρ p]
  have h2 := isLocallyBounded_cellBad (sumCell F P) (sumCell_disjoint F P) (sumThr F P) hr hb
  have key : ∀ Ω' : Finset (F.S ⊕ P),
      ∑ Φ with cellBad (sumCell F P) (sumThr F P) Φ = Ω', ∑ Ω with b Ω = Φ, W Ω =
        ∑ Ω with g Ω = Ω', W Ω := fun Ω' => by
    rw [sum_fiberwise_eq_sum_filter]
    refine sum_congr (filter_congr fun Ω _ => ?_) fun _ _ => rfl
    rw [mem_filter, cellBad_sumCell, ← hg]
    exact and_iff_right (mem_univ _)
  have h3 : IsLocallyBounded (fun Ω' => ∑ Φ with cellBad (sumCell F P) (sumThr F P) Φ = Ω',
      ∑ Ω with b Ω = Φ, W Ω) (Sum.elim (fun _ => cellPoly 30 x) ρ) :=
    fun S => (h2 S).trans (prod_le_prod₀ (fun c _ => BS5Tower.cellRate_nonneg _ _ hr c)
      fun c _ => cellRate_sumCell_le F hx ρ c)
  simpa only [key] using h3

/-- **The bad slots after `r` rounds are locally bounded** (Gottesman, Section 13.4, with the
counting of eq. (15.67)). If the operators of the sets of raw inputs and other locations are
locally bounded with the rate `ω` on the raw inputs and `ρ` on the other locations, the
operators of the sets of bad slots of the consumer and other locations are locally bounded
with the rate `facRate r ω` on the slots and `ρ` on the other locations. -/
theorem isLocallyBounded_sumBad (r : ℕ) (F : FCirc Out) {P : Type} [Fintype P] [DecidableEq P]
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {ω : ℝ} (hω : 0 ≤ ω) {ρ : P → ℝ}
    (hρ : ∀ p, 0 ≤ ρ p) {W : Finset ((FCirc.rounds r F).S ⊕ P) → E}
    (hW : IsLocallyBounded W (Sum.elim (fun _ => ω) ρ)) :
    IsLocallyBounded (fun Ω' => ∑ Ω with sumBad r F Ω = Ω', W Ω)
      (Sum.elim (fun _ => facRate r ω) ρ) := by
  induction r generalizing F with
  | zero => exact isLocallyBounded_fibre_of_eq (sumBad 0 F) (fun _ => toLeft_disjSum_toRight) hW
  | succ r ih =>
    refine isLocallyBounded_round F (sumBad r F.distill) (sumBad (r + 1) F) (fun Ω => ?_)
      (facRate_nonneg r hω) hρ (ih F.distill hW)
    simp only [sumBad, toLeft_disjSum, toRight_disjSum]
    rfl

end BS5Fac
