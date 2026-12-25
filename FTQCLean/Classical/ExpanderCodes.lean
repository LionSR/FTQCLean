/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.F2
import FTQCLean.Classical.Linear

/-!
# Expander codes: the unique-neighbour distance bound and Sipser–Spielman bit flipping

A binary parity-check matrix `H : Matrix κ ι F2` is the biadjacency matrix of its *Tanner graph*:
bit `j` and check `i` are adjacent when `H i j ≠ 0`. For a set `S` of bits let `r_i(S)` be the
number of bits of `S` adjacent to check `i`, `N(S)` the checks with `r_i(S) ≥ 1` (the neighbours of
`S`) and `U(S)` the checks with `r_i(S) = 1` (the *unique neighbours*). Assume every bit is in at
most `c` checks.

* **Unique neighbours** (`ExpanderCode.two_mul_card_nbr_le`): `2 |N(S)| ≤ |U(S)| + c |S|`.
* **Distance** (`ExpanderCode.natCast_le_minDist`): if `2 |N(S)| > c |S|` for every nonempty `S`
  of at most `t` bits, the code `ker H` has distance at least `t + 1`: a nonzero word of weight at
  most `t` has a unique neighbour, which sees an odd number (one) of its bits.
* **Bit flipping** (Sipser–Spielman). The decoder repeatedly flips a bit that is in more
  unsatisfied than satisfied checks (`ExpanderCode.flipStep`). Each flip lowers the number of
  unsatisfied checks, so after `|H y|` steps it is stuck. If `4 |N(S)| > 3 c |S|` for every nonempty
  `S` of at most `t` bits, then for every codeword `x` and every error `e` of weight at most
  `t / 2`,
  the decoder run on `x + e` returns `x` (`ExpanderCode.flipDecode_add`).

The decoding proof: a nonzero error of weight at most `t` has more than `c |S| / 2` unique
neighbours, all unsatisfied, so some bit of the error sees more than `c / 2` unsatisfied checks and
can be flipped (`ExpanderCode.exists_canFlip`). The error weight changes by one per step and the
number of unsatisfied checks never grows; an error of weight exactly `t` would have more than
`c t / 2 ≥ c |e|` unsatisfied checks, more than at the start, so the weight stays at most `t`
(`ExpanderCode.hammingNorm_iterate_le`). When the decoder is stuck the error is therefore zero.

Source: M. Sipser and D. A. Spielman, *Expander codes*, IEEE Trans. Inf. Theory 42, 1710 (1996),
Theorems 10 and 11; R. M. Tanner, *A recursive approach to low complexity codes*, IEEE Trans.
Inf. Theory 27, 533 (1981).
-/

open Finset Matrix

namespace ExpanderCode

variable {κ ι : Type*} [Fintype κ] [Fintype ι]

/-! ### The Tanner graph -/

/-- The number of bits of `S` adjacent to the check `i`. -/
def deg (H : Matrix κ ι F2) (S : Finset ι) (i : κ) : ℕ := (S.filter fun j => H i j ≠ 0).card

/-- The neighbours of `S`: the checks adjacent to some bit of `S`. -/
def nbr (H : Matrix κ ι F2) (S : Finset ι) : Finset κ := univ.filter fun i => 1 ≤ deg H S i

/-- The unique neighbours of `S`: the checks adjacent to exactly one bit of `S`. -/
def uniq (H : Matrix κ ι F2) (S : Finset ι) : Finset κ := univ.filter fun i => deg H S i = 1

/-- The number of checks containing the bit `j`. -/
def colDeg (H : Matrix κ ι F2) (j : ι) : ℕ := (univ.filter fun i => H i j ≠ 0).card

variable (H : Matrix κ ι F2) {c : ℕ}

omit [Fintype κ] [Fintype ι] in
/-- Double counting of the edges between `A` and `B`. -/
theorem sum_card_filter_comm (A : Finset κ) (B : Finset ι) :
    ∑ i ∈ A, (B.filter fun j => H i j ≠ 0).card = ∑ j ∈ B, (A.filter fun i => H i j ≠ 0).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

omit [Fintype ι] in
/-- The edges at `S` number at most `c |S|`. -/
theorem sum_deg_le (hcol : ∀ j, colDeg H j ≤ c) (S : Finset ι) :
    ∑ i, deg H S i ≤ c * S.card := by
  unfold deg
  rw [sum_card_filter_comm H univ S]
  calc ∑ j ∈ S, (univ.filter fun i => H i j ≠ 0).card ≤ ∑ _j ∈ S, c :=
        Finset.sum_le_sum fun j _ => hcol j
    _ = c * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

omit [Fintype ι] in
/-- **Unique neighbours.** `2 |N(S)| ≤ |U(S)| + c |S|`. -/
theorem two_mul_card_nbr_le (hcol : ∀ j, colDeg H j ≤ c) (S : Finset ι) :
    2 * (nbr H S).card ≤ (uniq H S).card + c * S.card := by
  have h := sum_deg_le H hcol S
  have e1 : 2 * (nbr H S).card = ∑ i, 2 * (if 1 ≤ deg H S i then 1 else 0) := by
    rw [nbr, Finset.card_filter, Finset.mul_sum]
  have e2 : (uniq H S).card = ∑ i, (if deg H S i = 1 then 1 else 0) := by
    rw [uniq, Finset.card_filter]
  rw [e1, e2]
  calc ∑ i, 2 * (if 1 ≤ deg H S i then 1 else 0)
      ≤ ∑ i, ((if deg H S i = 1 then 1 else 0) + deg H S i) :=
        Finset.sum_le_sum fun i _ => by split_ifs <;> omega
    _ = (∑ i, if deg H S i = 1 then 1 else 0) + ∑ i, deg H S i := Finset.sum_add_distrib
    _ ≤ _ := Nat.add_le_add_left h _

omit [Fintype ι] in
/-- `S` has at most `c |S|` neighbours. -/
theorem card_nbr_le (hcol : ∀ j, colDeg H j ≤ c) (S : Finset ι) :
    (nbr H S).card ≤ c * S.card := by
  have h := sum_deg_le H hcol S
  unfold nbr
  rw [Finset.card_filter]
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) h
  split_ifs <;> omega

/-! ### Syndromes -/

/-- The support of a word. -/
def supp (e : ι → F2) : Finset ι := univ.filter fun j => e j ≠ 0

theorem card_supp (e : ι → F2) : (supp e).card = hammingNorm e := rfl

omit [Fintype κ] in
/-- The syndrome bit of a check is the parity of the bits of the error it sees. -/
theorem mulVec_apply_eq (e : ι → F2) (i : κ) : (H *ᵥ e) i = (deg H (supp e) i : F2) := by
  classical
  have hab : ∀ a b : F2, a * b = if a ≠ 0 ∧ b ≠ 0 then 1 else 0 := by decide
  rw [Matrix.mulVec, dotProduct]
  simp only [hab, Finset.sum_boole]
  congr 2
  ext j
  simp [supp, and_comm]

/-- A unique neighbour of the support of `e` is an unsatisfied check. -/
theorem mulVec_ne_zero_of_mem_uniq {e : ι → F2} {i : κ} (hi : i ∈ uniq H (supp e)) :
    (H *ᵥ e) i ≠ 0 := by
  rw [mulVec_apply_eq]
  simp only [uniq, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  rw [hi]
  decide

/-- An unsatisfied check is a neighbour of the support of `e`. -/
theorem mem_nbr_of_mulVec_ne_zero {e : ι → F2} {i : κ} (hi : (H *ᵥ e) i ≠ 0) :
    i ∈ nbr H (supp e) := by
  simp only [nbr, Finset.mem_filter, Finset.mem_univ, true_and]
  by_contra h
  rw [mulVec_apply_eq, show deg H (supp e) i = 0 by omega] at hi
  exact hi rfl

/-- The unique neighbours of the support are among the unsatisfied checks. -/
theorem card_uniq_le (e : ι → F2) : (uniq H (supp e)).card ≤ hammingNorm (H *ᵥ e) :=
  Finset.card_le_card fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact mulVec_ne_zero_of_mem_uniq H hi

/-- At most `c |e|` checks are unsatisfied. -/
theorem hammingNorm_mulVec_le (hcol : ∀ j, colDeg H j ≤ c) (e : ι → F2) :
    hammingNorm (H *ᵥ e) ≤ c * hammingNorm e := by
  rw [← card_supp e]
  refine le_trans (Finset.card_le_card fun i hi => ?_) (card_nbr_le H hcol (supp e))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact mem_nbr_of_mulVec_ne_zero H hi

/-! ### The distance -/

/-- **Expander codes have large distance.** If every nonempty set `S` of at most `t` bits has more
than `c |S| / 2` neighbours, the code `ker H` has distance at least `t + 1`. -/
theorem natCast_le_minDist (hcol : ∀ j, colDeg H j ≤ c) {t : ℕ}
    (hexp : ∀ S : Finset ι, S.Nonempty → S.card ≤ t → c * S.card < 2 * (nbr H S).card) :
    ((t + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (LinearCode.ofCheck H : Set (ι → F2)) := by
  rw [LinearCode.natCast_le_minDist_ofCheck_iff]
  intro x hx0 hxt hHx
  have hS : (supp x).Nonempty := by
    rw [← Finset.card_pos, card_supp]
    exact hammingNorm_pos_iff.mpr hx0
  have h1 := hexp (supp x) hS (by rw [card_supp]; omega)
  have h2 := two_mul_card_nbr_le H hcol (supp x)
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < (uniq H (supp x)).card by omega)
  exact mulVec_ne_zero_of_mem_uniq H hi (by rw [hHx]; rfl)

/-! ### Bit flipping -/

/-- The number of unsatisfied checks containing the bit `j`, for the syndrome `s`. -/
def unsatAt (s : κ → F2) (j : ι) : ℕ :=
  ((univ.filter fun i => H i j ≠ 0).filter fun i => s i ≠ 0).card

/-- The number of satisfied checks containing the bit `j`, for the syndrome `s`. -/
def satAt (s : κ → F2) (j : ι) : ℕ :=
  ((univ.filter fun i => H i j ≠ 0).filter fun i => s i = 0).card

omit [Fintype ι] in
theorem unsatAt_add_satAt (s : κ → F2) (j : ι) : unsatAt H s j + satAt H s j = colDeg H j := by
  unfold unsatAt satAt colDeg
  have := Finset.card_filter_add_card_filter_not (s := univ.filter fun i => H i j ≠ 0)
    (fun i => s i ≠ 0)
  simpa only [not_not] using this

/-- The bit `j` can be flipped: it is in more unsatisfied than satisfied checks. -/
def CanFlip (s : κ → F2) (j : ι) : Prop := satAt H s j < unsatAt H s j

instance (s : κ → F2) (j : ι) : Decidable (CanFlip H s j) :=
  inferInstanceAs (Decidable (_ < _))

omit [Fintype κ] in
theorem mulVec_add_single [DecidableEq ι] (e : ι → F2) (j : ι) :
    H *ᵥ (e + Pi.single j 1) = H *ᵥ e + fun i => H i j := by
  rw [Matrix.mulVec_add, Matrix.mulVec_single_one]
  rfl

omit [Fintype ι] in
/-- Flipping the bit `j` exchanges its unsatisfied and satisfied checks. -/
theorem hammingNorm_add_col (s : κ → F2) (j : ι) :
    hammingNorm (s + fun i => H i j) + unsatAt H s j = hammingNorm s + satAt H s j := by
  unfold hammingNorm unsatAt satAt
  simp only [Finset.filter_filter, Finset.card_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply]
  have hab : ∀ a b : F2, ((if b + a ≠ 0 then 1 else 0) + if a ≠ 0 ∧ b ≠ 0 then 1 else 0 : ℕ) =
      (if b ≠ 0 then 1 else 0) + if a ≠ 0 ∧ b = 0 then 1 else 0 := by decide
  exact hab _ _

variable [DecidableEq ι]

/-- A flip lowers the number of unsatisfied checks. -/
theorem hammingNorm_flip_lt {e : ι → F2} {j : ι} (hj : CanFlip H (H *ᵥ e) j) :
    hammingNorm (H *ᵥ (e + Pi.single j 1)) < hammingNorm (H *ᵥ e) := by
  have := hammingNorm_add_col H (H *ᵥ e) j
  rw [mulVec_add_single]
  unfold CanFlip at hj
  omega

/-- A flip changes the weight of a word by at most one. -/
theorem hammingNorm_add_single_le (e : ι → F2) (j : ι) :
    hammingNorm (e + Pi.single j 1) ≤ hammingNorm e + 1 ∧
      hammingNorm e ≤ hammingNorm (e + Pi.single j 1) + 1 := by
  have hsum : ∀ f : ι → F2, hammingNorm f = ∑ i, if f i ≠ 0 then 1 else 0 := fun f => by
    unfold hammingNorm
    rw [Finset.card_filter]
  have hone : (∑ i : ι, if i = j then 1 else 0) = 1 := by simp
  rw [hsum, hsum]
  constructor
  · rw [← hone, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hij : i = j
    · subst hij
      simp only [Pi.add_apply, Pi.single_eq_same, ite_true]
      split_ifs <;> omega
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hij, add_zero, hij, ite_false, le_refl]
  · rw [← hone, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hij : i = j
    · subst hij
      simp only [Pi.add_apply, Pi.single_eq_same, ite_true]
      split_ifs <;> omega
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hij, add_zero, hij, ite_false, le_refl]

omit [DecidableEq ι] in
/-- **A bit to flip.** If every nonempty set `S` of at most `t` bits has more than `3 c |S| / 4`
neighbours, every nonzero error of weight at most `t` has a bit in more unsatisfied than satisfied
checks. -/
theorem exists_canFlip (hcol : ∀ j, colDeg H j ≤ c) {t : ℕ}
    (hexp : ∀ S : Finset ι, S.Nonempty → S.card ≤ t → 3 * c * S.card < 4 * (nbr H S).card)
    {e : ι → F2} (he : e ≠ 0) (het : hammingNorm e ≤ t) : ∃ j, CanFlip H (H *ᵥ e) j := by
  set S := supp e
  have hS : S.Nonempty := by
    rw [← Finset.card_pos, card_supp]
    exact hammingNorm_pos_iff.mpr he
  have h1 := hexp S hS (by rw [card_supp]; exact het)
  have h2 := two_mul_card_nbr_le H hcol S
  set U := uniq H S
  -- more than `c |S| / 2` unique neighbours
  have h3c : 3 * c * S.card = 3 * (c * S.card) := by ring
  have hU : c * S.card < 2 * U.card := by omega
  -- each unique neighbour sees exactly one bit of `S`
  have hcount : ∑ j ∈ S, (U.filter fun i => H i j ≠ 0).card = U.card := by
    rw [← sum_card_filter_comm H U S]
    calc ∑ i ∈ U, (S.filter fun j => H i j ≠ 0).card = ∑ _i ∈ U, 1 :=
          Finset.sum_congr rfl fun i hi => by
            simp only [U, uniq, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact hi
      _ = U.card := by simp
  -- so some bit of `S` sees more than `c / 2` unique neighbours
  obtain ⟨j, -, hj⟩ : ∃ j ∈ S, c < 2 * (U.filter fun i => H i j ≠ 0).card := by
    by_contra hno
    push Not at hno
    have : 2 * U.card ≤ c * S.card := by
      rw [← hcount, Finset.mul_sum]
      calc ∑ j ∈ S, 2 * (U.filter fun i => H i j ≠ 0).card ≤ ∑ _j ∈ S, c :=
            Finset.sum_le_sum hno
        _ = c * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  refine ⟨j, ?_⟩
  have hsub : (U.filter fun i => H i j ≠ 0) ⊆
      ((univ.filter fun i => H i j ≠ 0).filter fun i => (H *ᵥ e) i ≠ 0) := by
    intro i hi
    obtain ⟨hiU, hij⟩ := Finset.mem_filter.mp hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hij, mulVec_ne_zero_of_mem_uniq H hiU⟩
  have h3 := Finset.card_le_card hsub
  have h4 := unsatAt_add_satAt H (H *ᵥ e) j
  have h5 := hcol j
  unfold CanFlip
  unfold unsatAt at h4 ⊢
  omega

/-- One step of the bit-flipping decoder: flip a bit in more unsatisfied than satisfied checks, if
there is one. The choice depends on the syndrome only. -/
noncomputable def flipStep (e : ι → F2) : ι → F2 :=
  open scoped Classical in
  if h : ∃ j, CanFlip H (H *ᵥ e) j then e + Pi.single h.choose 1 else e

/-- The bit-flipping decoder: `|H y|` steps of `flipStep`. -/
noncomputable def flipDecode (y : ι → F2) : ι → F2 :=
  (flipStep H)^[hammingNorm (H *ᵥ y)] y

theorem flipStep_of_canFlip {e : ι → F2} (h : ∃ j, CanFlip H (H *ᵥ e) j) :
    flipStep H e = e + Pi.single h.choose 1 := by
  unfold flipStep
  split_ifs
  rfl

theorem flipStep_of_not {e : ι → F2} (h : ¬ ∃ j, CanFlip H (H *ᵥ e) j) : flipStep H e = e := by
  unfold flipStep
  split_ifs
  rfl

theorem hammingNorm_flipStep_le (e : ι → F2) :
    hammingNorm (H *ᵥ flipStep H e) ≤ hammingNorm (H *ᵥ e) := by
  unfold flipStep
  split_ifs with h
  · exact (hammingNorm_flip_lt H h.choose_spec).le
  · exact le_rfl

theorem hammingNorm_iterate_flipStep_le (e : ι → F2) (k : ℕ) :
    hammingNorm (H *ᵥ (flipStep H)^[k] e) ≤ hammingNorm (H *ᵥ e) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (hammingNorm_flipStep_le H _).trans ih

/-- After `k` steps the decoder is stuck or has removed `k` unsatisfied checks. -/
theorem stuck_or_le (e : ι → F2) (k : ℕ) :
    (¬ ∃ j, CanFlip H (H *ᵥ (flipStep H)^[k] e) j) ∨
      hammingNorm (H *ᵥ (flipStep H)^[k] e) + k ≤ hammingNorm (H *ᵥ e) := by
  induction k with
  | zero => right; simp
  | succ k ih =>
    rcases ih with hst | hle
    · left
      have : (flipStep H)^[k + 1] e = (flipStep H)^[k] e := by
        rw [Function.iterate_succ_apply', flipStep_of_not H hst]
      rwa [this]
    · by_cases hc : ∃ j, CanFlip H (H *ᵥ (flipStep H)^[k] e) j
      · right
        have hlt : hammingNorm (H *ᵥ (flipStep H)^[k + 1] e) <
            hammingNorm (H *ᵥ (flipStep H)^[k] e) := by
          rw [Function.iterate_succ_apply', flipStep_of_canFlip H hc]
          exact hammingNorm_flip_lt H hc.choose_spec
        omega
      · left
        have : (flipStep H)^[k + 1] e = (flipStep H)^[k] e := by
          rw [Function.iterate_succ_apply', flipStep_of_not H hc]
        rwa [this]

/-- After `|H e|` steps the decoder is stuck. -/
theorem stuck_flipDecode (e : ι → F2) :
    ¬ ∃ j, CanFlip H (H *ᵥ flipDecode H e) j := by
  rcases stuck_or_le H e (hammingNorm (H *ᵥ e)) with h | h
  · exact h
  · have h0 : hammingNorm (H *ᵥ flipDecode H e) = 0 := by unfold flipDecode; omega
    rw [hammingNorm_eq_zero] at h0
    rintro ⟨j, hj⟩
    unfold CanFlip unsatAt at hj
    rw [h0] at hj
    simp at hj

/-- **The error stays small.** If small sets expand by more than `3 c / 4` and the error has
weight at most `t / 2`, every iterate of the decoder has weight at most `t`. -/
theorem hammingNorm_iterate_le (hcol : ∀ j, colDeg H j ≤ c) {t : ℕ}
    (hexp : ∀ S : Finset ι, S.Nonempty → S.card ≤ t → 3 * c * S.card < 4 * (nbr H S).card)
    {e : ι → F2} (he : 2 * hammingNorm e ≤ t) (k : ℕ) :
    hammingNorm ((flipStep H)^[k] e) ≤ t := by
  induction k with
  | zero => simp only [Function.iterate_zero, id_eq]; omega
  | succ k ih =>
    set f := (flipStep H)^[k] e
    rw [Function.iterate_succ_apply']
    by_cases hc : ∃ j, CanFlip H (H *ᵥ f) j
    · have hstep : flipStep H f = f + Pi.single hc.choose 1 := flipStep_of_canFlip H hc
      rw [hstep]
      have hw := (hammingNorm_add_single_le f hc.choose).1
      by_contra hgt
      have hft : hammingNorm f = t := by omega
      -- at weight `t` there are more than `c t / 2` unsatisfied checks
      have hf0 : f ≠ 0 := by
        intro hf
        rw [hf] at hc
        obtain ⟨j, hj⟩ := hc
        unfold CanFlip unsatAt at hj
        simp at hj
      have hS : (supp f).Nonempty := by
        rw [← Finset.card_pos, card_supp]
        exact hammingNorm_pos_iff.mpr hf0
      have h1 := hexp (supp f) hS (by rw [card_supp]; omega)
      have h2 := two_mul_card_nbr_le H hcol (supp f)
      have h3 := card_uniq_le H f
      rw [card_supp] at h1 h2
      -- but no more than at the start, at most `c |e| ≤ c t / 2`
      have h4 : hammingNorm (H *ᵥ f) ≤ hammingNorm (H *ᵥ e) :=
        hammingNorm_iterate_flipStep_le H e k
      have h5 := hammingNorm_mulVec_le H hcol e
      have h6 : 2 * (c * hammingNorm e) ≤ c * t := by
        calc 2 * (c * hammingNorm e) = c * (2 * hammingNorm e) := by ring
          _ ≤ c * t := Nat.mul_le_mul_left c he
      rw [hft] at h1 h2
      have h7 : 3 * c * t = 3 * (c * t) := by ring
      omega
    · rw [flipStep_of_not H hc]
      exact ih

/-- **Sipser–Spielman.** If every nonempty set `S` of at most `t` bits has more than `3 c |S| / 4`
neighbours, the bit-flipping decoder removes every error of weight at most `t / 2`. -/
theorem flipDecode_eq_zero (hcol : ∀ j, colDeg H j ≤ c) {t : ℕ}
    (hexp : ∀ S : Finset ι, S.Nonempty → S.card ≤ t → 3 * c * S.card < 4 * (nbr H S).card)
    {e : ι → F2} (he : 2 * hammingNorm e ≤ t) : flipDecode H e = 0 := by
  by_contra h0
  exact stuck_flipDecode H e
    (exists_canFlip H hcol hexp h0 (hammingNorm_iterate_le H hcol hexp he _))

/-- The decoder only sees the syndrome: adding a codeword commutes with every step. -/
theorem flipStep_add {x : ι → F2} (hx : H *ᵥ x = 0) (e : ι → F2) :
    flipStep H (x + e) = x + flipStep H e := by
  have hs : H *ᵥ (x + e) = H *ᵥ e := by rw [Matrix.mulVec_add, hx, zero_add]
  unfold flipStep
  simp only [hs]
  split_ifs <;> simp [add_assoc]

theorem iterate_flipStep_add {x : ι → F2} (hx : H *ᵥ x = 0) (e : ι → F2) (k : ℕ) :
    (flipStep H)^[k] (x + e) = x + (flipStep H)^[k] e := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      flipStep_add H hx]

/-- **Sipser–Spielman decoding.** If every nonempty set `S` of at most `t` bits has more than
`3 c |S| / 4` neighbours, the bit-flipping decoder run on a codeword `x` corrupted by an error of
weight at most `t / 2` returns `x`, after at most `c t / 2` flips. -/
theorem flipDecode_add (hcol : ∀ j, colDeg H j ≤ c) {t : ℕ}
    (hexp : ∀ S : Finset ι, S.Nonempty → S.card ≤ t → 3 * c * S.card < 4 * (nbr H S).card)
    {x : ι → F2} (hx : x ∈ LinearCode.ofCheck H) {e : ι → F2} (he : 2 * hammingNorm e ≤ t) :
    flipDecode H (x + e) = x := by
  rw [LinearCode.mem_ofCheck] at hx
  have hs : H *ᵥ (x + e) = H *ᵥ e := by rw [Matrix.mulVec_add, hx, zero_add]
  unfold flipDecode
  rw [hs, iterate_flipStep_add H hx]
  have := flipDecode_eq_zero H hcol hexp he
  unfold flipDecode at this
  rw [this, add_zero]

omit [DecidableEq ι] in
/-- The distance guaranteed by the decoding hypothesis: `3 c / 4`-expansion implies
`c / 2`-expansion, so the code has distance at least `t + 1`. -/
theorem natCast_le_minDist_of_expansion (hcol : ∀ j, colDeg H j ≤ c) {t : ℕ}
    (hexp : ∀ S : Finset ι, S.Nonempty → S.card ≤ t → 3 * c * S.card < 4 * (nbr H S).card) :
    ((t + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (LinearCode.ofCheck H : Set (ι → F2)) :=
  natCast_le_minDist H hcol fun S hS hSt => by
    have := hexp S hS hSt
    have : 2 * (c * S.card) ≤ 3 * c * S.card := by
      rw [show 3 * c * S.card = 3 * (c * S.card) by ring]
      omega
    omega

end ExpanderCode
