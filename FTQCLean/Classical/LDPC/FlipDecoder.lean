/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.LDPC.GallagerCode
import FTQCLean.ForMathlib.Coding.Hamming
import Mathlib.Logic.Relation
import Mathlib.Tactic.Ring

/-!
# The Sipser–Spielman flip decoder for expander codes

Let `H` be a binary parity-check matrix whose columns have weight at most `c`, read as the
bipartite graph between bits and checks. `H` is an **`(A, c)`-expander** (`FlipDecoder.Expands`)
if every nonempty set `S` of at most `A` bits has more than `3c|S|/4` neighbouring checks.

The **flip decoder** keeps a syndrome `σ` and a correction `C`. While some bit `q` sees more
unsatisfied checks than satisfied ones (`#(nbr H q) < 2 * unsat H σ q`), it flips `q`: it adds
the column `H.col q` to `σ` and the unit vector at `q` to `C` (`FlipDecoder.Step`). Each round
lowers the syndrome weight (`hammingNorm_step_lt`), so the decoder stops after at most `|σ|`
rounds (`exists_terminal`). The rule reads only the syndrome, never the error.

The main theorem is `flip_corrects`: **if `H` is an `(A, c)`-expander and the error `e` has
`2|e| ≤ A`, every run of the flip decoder from the syndrome `H e` that stops has corrected `e`
exactly.** Its proof is the unique-neighbour argument: a set `S` of at most `A` bits has more
than `c|S|/2` checks that see exactly one bit of `S` (`card_uniq`). These checks are
unsatisfied, so a nonzero residual error of weight at most `A` leaves a bit that the decoder
can flip (`exists_flip`), and it has syndrome weight more than `c/2` times its own weight
(`lt_hammingNorm_mulVec`). The syndrome weight never exceeds its initial value `≤ c|e|`, so the
residual weight cannot reach `A`.

The same argument shows that the code `ker H` has minimum distance greater than `A`
(`lt_hammingNorm_of_mulVec_eq_zero`). For the distance, more than `c|S|/2` checks suffice, as in
the source (`lt_hammingNorm_of_mulVec_eq_zero_of_half`).

Sipser and Spielman also show that the decoder runs in linear time; only the number of rounds is
bounded here.

Source: M. Sipser and D. A. Spielman, *Expander codes*, IEEE Trans. Inf. Theory 42 (1996),
1710–1722, Theorem 10.
-/

open Finset Matrix Relation

namespace FlipDecoder

open Gallager (sum_eq_card_supp)

variable {κ ι : Type*}

section Fintypeι

variable [Fintype ι]

theorem hammingNorm_eq_card_supp (x : ι → F2) : hammingNorm x = #(F2.support x) := rfl

theorem hammingNorm_single_le [DecidableEq ι] (q : ι) :
    hammingNorm (Pi.single q 1 : ι → F2) ≤ 1 := by
  refine (card_le_card (t := {q}) ?_).trans (card_singleton q).le
  intro a ha
  rw [mem_singleton]
  by_contra h
  simp [Pi.single_apply, h] at ha

theorem mulVec_apply_eq_card {H : Matrix κ ι F2} (x : ι → F2) (j : κ) :
    (H *ᵥ x) j = (#((F2.support x).filter (H j · ≠ 0)) : F2) := by
  simp only [mulVec, dotProduct]
  rw [sum_eq_card_supp, F2.support, filter_filter]
  congr 2
  ext q
  simp [and_comm]

end Fintypeι

section Fintypeκ

variable [Fintype κ]

/-- The checks of the bit `q`. -/
def nbr (H : Matrix κ ι F2) (q : ι) : Finset κ := univ.filter (H · q ≠ 0)

/-- The number of checks of the bit `q` that the syndrome `σ` marks as unsatisfied. -/
def unsat (H : Matrix κ ι F2) (σ : κ → F2) (q : ι) : ℕ := #((nbr H q).filter (σ · ≠ 0))

variable {H : Matrix κ ι F2}

/-! ### Flipping a bit -/

/-- **Flipping a bit changes the syndrome weight by `deg q - 2 unsat q`.** -/
theorem hammingNorm_add_col (H : Matrix κ ι F2) (σ : κ → F2) (q : ι) :
    hammingNorm (σ + H.col q) + 2 * unsat H σ q = hammingNorm σ + #(nbr H q) := by
  have key : ∀ j, ((if (σ + H.col q) j ≠ 0 then 1 else 0) +
      2 * (if H j q ≠ 0 ∧ σ j ≠ 0 then 1 else 0) : ℕ) =
      (if σ j ≠ 0 then 1 else 0) + (if H j q ≠ 0 then 1 else 0) := by
    intro j
    rcases F2.eq_zero_or_eq_one (H j q) with h | h <;>
      rcases F2.eq_zero_or_eq_one (σ j) with h' | h' <;>
      simp [h, h', F2.add_self]
  unfold unsat nbr hammingNorm
  rw [filter_filter, card_filter, card_filter, card_filter, card_filter, mul_sum,
    ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => key j

/-- A flip lowers the syndrome weight. -/
theorem hammingNorm_add_col_lt {σ : κ → F2} {q : ι} (hq : #(nbr H q) < 2 * unsat H σ q) :
    hammingNorm (σ + H.col q) < hammingNorm σ := by
  have := hammingNorm_add_col H σ q
  omega

theorem unsat_zero (q : ι) : unsat H 0 q = 0 := by
  simp [unsat]


theorem sum_card_nbr_le {c : ℕ} (hdeg : ∀ q, #(nbr H q) ≤ c) (S : Finset ι) :
    ∑ q ∈ S, #(nbr H q) ≤ c * #S :=
  (sum_le_sum fun q _ => hdeg q).trans (by simp [mul_comm])

/-- The decoder has stopped: no bit sees more unsatisfied checks than satisfied ones. -/
def Terminal (H : Matrix κ ι F2) (s : (κ → F2) × (ι → F2)) : Prop :=
  ∀ q, 2 * unsat H s.1 q ≤ #(nbr H q)

section DecidableEqκ

variable [DecidableEq κ]

/-- The checks of a set of bits. -/
def nbhd (H : Matrix κ ι F2) (S : Finset ι) : Finset κ := S.biUnion (nbr H)

/-- The unique neighbours of a set of bits: the checks that see exactly one of its bits. -/
def uniq (H : Matrix κ ι F2) (S : Finset ι) : Finset κ :=
  (nbhd H S).filter fun j => #(S.filter (H j · ≠ 0)) = 1

/-- `H` is an **`(A, c)`-expander**: every nonempty set `S` of at most `A` bits has more than
`3c|S|/4` checks. -/
def Expands (H : Matrix κ ι F2) (c A : ℕ) : Prop :=
  ∀ S : Finset ι, S.Nonempty → #S ≤ A → 3 * (c * #S) < 4 * #(nbhd H S)

/-! ### Unique neighbours -/

theorem sum_card_nbr (S : Finset ι) :
    ∑ q ∈ S, #(nbr H q) = ∑ j ∈ nbhd H S, #(S.filter (H j · ≠ 0)) := by
  have h : ∑ j ∈ nbhd H S, #(S.filter (H j · ≠ 0)) = ∑ q ∈ S, #((nbhd H S).filter (H · q ≠ 0)) := by
    simp only [card_filter]; exact sum_comm
  rw [h]
  refine sum_congr rfl fun q hq => congrArg card ?_
  ext j
  simp only [nbr, nbhd, mem_filter, mem_univ, true_and, mem_biUnion]
  exact ⟨fun h => ⟨⟨q, hq, h⟩, h⟩, And.right⟩

/-- **Unique-neighbour count**: `2 |N(S)| ≤ |U(S)| + Σ_{q ∈ S} deg q`. -/
theorem two_mul_card_nbhd_le (S : Finset ι) :
    2 * #(nbhd H S) ≤ #(uniq H S) + ∑ q ∈ S, #(nbr H q) := by
  rw [sum_card_nbr, uniq, card_filter, ← sum_add_distrib,
    show 2 * #(nbhd H S) = ∑ _j ∈ nbhd H S, 2 by simp [mul_comm]]
  refine sum_le_sum fun j hj => ?_
  have hpos : 0 < #(S.filter (H j · ≠ 0)) := by
    obtain ⟨a, ha, hja⟩ := mem_biUnion.1 hj
    exact card_pos.2 ⟨a, mem_filter.2 ⟨ha, (mem_filter.1 hja).2⟩⟩
  split_ifs <;> omega

/-- **A small set of bits of an expander has more than `c|S|/2` unique neighbours.** -/
theorem card_uniq {c A : ℕ} (hdeg : ∀ q, #(nbr H q) ≤ c) (hexp : Expands H c A)
    {S : Finset ι} (hS : S.Nonempty) (hA : #S ≤ A) : c * #S < 2 * #(uniq H S) := by
  have h1 := two_mul_card_nbhd_le (H := H) S
  have h2 := sum_card_nbr_le hdeg S
  have h3 := hexp S hS hA
  omega

/-! ### Syndromes -/

section Fintypeι

variable [Fintype ι]

/-- The unique neighbours of the support of `x` are unsatisfied checks of `H x`. -/
theorem uniq_subset_supp_mulVec (x : ι → F2) : uniq H (F2.support x) ⊆ F2.support (H *ᵥ x) := by
  intro j hj
  simp only [uniq, mem_filter] at hj
  simp only [F2.support, mem_filter, mem_univ, true_and]
  rw [mulVec_apply_eq_card, hj.2]
  simp

theorem supp_mulVec_subset_nbhd (x : ι → F2) : F2.support (H *ᵥ x) ⊆ nbhd H (F2.support x) := by
  intro j hj
  simp only [F2.support, mem_filter, mem_univ, true_and] at hj
  rw [mulVec_apply_eq_card] at hj
  obtain ⟨q, hq⟩ : ((F2.support x).filter (H j · ≠ 0)).Nonempty := by
    rw [← ne_empty_iff_nonempty]
    rintro h
    simp [h] at hj
  rw [mem_filter] at hq
  exact mem_biUnion.2 ⟨q, hq.1, by simp [nbr, hq.2]⟩

omit [DecidableEq κ] in
/-- **The syndrome weight is at most `c` times the error weight.** -/
theorem hammingNorm_mulVec_le {c : ℕ} (hdeg : ∀ q, #(nbr H q) ≤ c) (x : ι → F2) :
    hammingNorm (H *ᵥ x) ≤ c * hammingNorm x := by
  classical
  exact (card_le_card (supp_mulVec_subset_nbhd x)).trans
    (card_biUnion_le.trans (sum_card_nbr_le hdeg _))

/-- **A nonzero error of weight at most `A` has syndrome weight more than `c/2` times its own
weight.** -/
theorem lt_hammingNorm_mulVec {c A : ℕ} (hdeg : ∀ q, #(nbr H q) ≤ c) (hexp : Expands H c A)
    {x : ι → F2} (hx : x ≠ 0) (hA : hammingNorm x ≤ A) :
    c * hammingNorm x < 2 * hammingNorm (H *ᵥ x) :=
  (card_uniq hdeg hexp (card_pos.1 (hammingNorm_pos_iff.2 hx)) hA).trans_le
    (Nat.mul_le_mul_left 2 (card_le_card (uniq_subset_supp_mulVec x)))

/-- **The code `ker H` of an `(A, c)`-expander has minimum distance greater than `A`.** -/
theorem lt_hammingNorm_of_mulVec_eq_zero {c A : ℕ} (hdeg : ∀ q, #(nbr H q) ≤ c)
    (hexp : Expands H c A) {x : ι → F2} (hx : x ≠ 0) (hHx : H *ᵥ x = 0) :
    A < hammingNorm x := by
  by_contra hA
  have := lt_hammingNorm_mulVec hdeg hexp hx (not_lt.1 hA)
  simp [hHx] at this

/-- **Expansion by more than `c/2` bounds the distance** (Sipser–Spielman; Leverrier–Tillich–Zémor,
arXiv:1504.00822, Proposition 4, where `(γ, δ)`-expansion with `δ < 1/2` is assumed). If every
bit has degree at most `c` and every nonempty set `S` of at most `A` bits has more than `c|S|/2`
neighbouring checks, every nonzero word of `ker H` has weight greater than `A`. This needs only
half the expansion of `Expands`, which `lt_hammingNorm_of_mulVec_eq_zero` assumes. -/
theorem lt_hammingNorm_of_mulVec_eq_zero_of_half {c A : ℕ} (hdeg : ∀ q, #(nbr H q) ≤ c)
    (hexp : ∀ S : Finset ι, S.Nonempty → #S ≤ A → c * #S < 2 * #(nbhd H S))
    {x : ι → F2} (hx : x ≠ 0) (hHx : H *ᵥ x = 0) : A < hammingNorm x := by
  by_contra hA
  have hS : (F2.support x).Nonempty := card_pos.1 (hammingNorm_pos_iff.2 hx)
  have h1 := two_mul_card_nbhd_le (H := H) (F2.support x)
  have h2 := sum_card_nbr_le hdeg (F2.support x)
  have h3 := hexp (F2.support x) hS (not_lt.1 hA)
  have h4 : #(uniq H (F2.support x)) ≤ #(F2.support (H *ᵥ x)) := card_le_card
    (uniq_subset_supp_mulVec x)
  have h5 : #(F2.support (H *ᵥ x)) = 0 := by rw [← hammingNorm_eq_card_supp, hHx, hammingNorm_zero]
  omega

/-- **A nonzero residual error of weight at most `A` leaves a bit to flip.** -/
theorem exists_flip {c A : ℕ} (hdeg : ∀ q, #(nbr H q) ≤ c) (hexp : Expands H c A)
    {x : ι → F2} (hx : x ≠ 0) (hA : hammingNorm x ≤ A) :
    ∃ q ∈ F2.support x, #(nbr H q) < 2 * unsat H (H *ᵥ x) q := by
  by_contra hne
  simp only [not_exists, not_and, not_lt] at hne
  have h1 : #(uniq H (F2.support x)) ≤ ∑ q ∈ F2.support x, unsat H (H *ᵥ x) q := by
    calc #(uniq H (F2.support x)) = ∑ j ∈ uniq H (F2.support x), #((F2.support x).filter (H j · ≠
      0)) := by
          rw [card_eq_sum_ones]
          exact sum_congr rfl fun j hj => (mem_filter.1 hj).2.symm
      _ = ∑ q ∈ F2.support x, #((uniq H (F2.support x)).filter (H · q ≠ 0)) :=
          by simp only [card_filter]; exact sum_comm
      _ ≤ ∑ q ∈ F2.support x, unsat H (H *ᵥ x) q := by
          refine sum_le_sum fun q _ => card_le_card fun j hj => ?_
          rw [mem_filter] at hj
          have := uniq_subset_supp_mulVec x hj.1
          simp only [F2.support, mem_filter, mem_univ, true_and] at this
          simp [nbr, hj.2, this]
  have h2 := sum_card_nbr_le hdeg (F2.support x)
  have h3 := card_uniq (S := F2.support x) hdeg hexp (card_pos.1 (hammingNorm_pos_iff.2 hx)) hA
  have h4 : 2 * ∑ q ∈ F2.support x, unsat H (H *ᵥ x) q ≤ ∑ q ∈ F2.support x, #(nbr H q) := by
    rw [mul_sum]
    exact sum_le_sum fun q hq => hne q hq
  omega

end Fintypeι

end DecidableEqκ

/-! ### The decoder -/

section DecidableEqι

variable [DecidableEq ι]

/-- **One round of the flip decoder** on a syndrome and a correction: flip a bit `q` that sees
more unsatisfied checks than satisfied ones. -/
inductive Step (H : Matrix κ ι F2) : (κ → F2) × (ι → F2) → (κ → F2) × (ι → F2) → Prop
  | flip (σ : κ → F2) (C : ι → F2) (q : ι) (hq : #(nbr H q) < 2 * unsat H σ q) :
      Step H (σ, C) (σ + H.col q, C + Pi.single q 1)

theorem hammingNorm_step_lt {s t : (κ → F2) × (ι → F2)} (h : Step H s t) :
    hammingNorm t.1 < hammingNorm s.1 := by
  cases h with
  | flip σ C q hq => exact hammingNorm_add_col_lt hq

theorem hammingNorm_le_of_reflTransGen {s t : (κ → F2) × (ι → F2)}
    (h : ReflTransGen (Step H) s t) : hammingNorm t.1 ≤ hammingNorm s.1 := by
  induction h with
  | refl => exact le_rfl
  | tail _ hst ih => exact (hammingNorm_step_lt hst).le.trans ih

/-- **The flip decoder stops**: from every state a stopped state is reachable, after at most
`|σ|` rounds since each round lowers the syndrome weight. -/
theorem exists_terminal (H : Matrix κ ι F2) (s : (κ → F2) × (ι → F2)) :
    ∃ t, ReflTransGen (Step H) s t ∧ Terminal H t := by
  induction hn : hammingNorm s.1 using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    by_cases hs : Terminal H s
    · exact ⟨s, ReflTransGen.refl, hs⟩
    · simp only [Terminal, not_forall, not_le] at hs
      obtain ⟨q, hq⟩ := hs
      have hst : Step H s (s.1 + H.col q, s.2 + Pi.single q 1) := Step.flip s.1 s.2 q hq
      obtain ⟨u, hu, hterm⟩ := ih _ (hn ▸ hammingNorm_step_lt hst) _ rfl
      exact ⟨u, ReflTransGen.head hst hu, hterm⟩

variable [DecidableEq κ] [Fintype ι]

/-- The state of a run from the syndrome of `e`: the syndrome is that of the residual error
`e + C`, has not grown, and the residual error has weight at most `A`. -/
def Inv (H : Matrix κ ι F2) (A : ℕ) (e : ι → F2) (s : (κ → F2) × (ι → F2)) : Prop :=
  s.1 = H *ᵥ (e + s.2) ∧ hammingNorm s.1 ≤ hammingNorm (H *ᵥ e) ∧ hammingNorm (e + s.2) ≤ A

theorem inv_step {c A : ℕ} (hdeg : ∀ q, #(nbr H q) ≤ c) (hexp : Expands H c A)
    {e : ι → F2} (he : 2 * hammingNorm e ≤ A) {s t : (κ → F2) × (ι → F2)}
    (hst : Step H s t) (hs : Inv H A e s) : Inv H A e t := by
  cases hst with
  | flip σ C q hq =>
    obtain ⟨hσ, hσle, hr⟩ := hs
    dsimp only at hσ hσle hr
    refine ⟨?_, (hammingNorm_add_col_lt hq).le.trans hσle, ?_⟩
    · change σ + H.col q = H *ᵥ (e + (C + Pi.single q 1))
      rw [hσ, ← add_assoc, mulVec_add H (e + C) (Pi.single q 1), mulVec_single_one]
    · change hammingNorm (e + (C + Pi.single q 1)) ≤ A
      have hle : hammingNorm (e + (C + Pi.single q 1)) ≤ hammingNorm (e + C) + 1 := by
        rw [← add_assoc]
        exact (hammingNorm_add_le _ _).trans (by have := hammingNorm_single_le q; omega)
      by_cases hlt : hammingNorm (e + C) < A
      · omega
      · exfalso
        have hrA : hammingNorm (e + C) = A := le_antisymm hr (not_lt.1 hlt)
        by_cases hr0 : e + C = 0
        · rw [hσ, hr0, mulVec_zero, unsat_zero] at hq
          omega
        · have h1 := lt_hammingNorm_mulVec hdeg hexp hr0 hr
          have h2 := hammingNorm_mulVec_le hdeg e
          have h3 := Nat.mul_le_mul_left c he
          rw [← hσ, hrA] at h1
          have h4 : c * (2 * hammingNorm e) = 2 * (c * hammingNorm e) := by ring
          omega

theorem inv_of_reflTransGen {c A : ℕ} (hdeg : ∀ q, #(nbr H q) ≤ c) (hexp : Expands H c A)
    {e : ι → F2} (he : 2 * hammingNorm e ≤ A) {s : (κ → F2) × (ι → F2)}
    (h : ReflTransGen (Step H) (H *ᵥ e, 0) s) : Inv H A e s := by
  induction h with
  | refl => exact ⟨by simp, le_rfl, by simp; omega⟩
  | tail _ hst ih => exact inv_step hdeg hexp he hst ih

/-- **Sipser–Spielman.** If `H` has column weights at most `c` and is an `(A, c)`-expander,
and the error `e` has `2|e| ≤ A`, then every run of the flip decoder from the syndrome `H e`
and the correction `0` that stops ends with the correction `e`. -/
theorem flip_corrects {c A : ℕ} (hdeg : ∀ q, #(nbr H q) ≤ c) (hexp : Expands H c A)
    {e : ι → F2} (he : 2 * hammingNorm e ≤ A) {s : (κ → F2) × (ι → F2)}
    (hrun : ReflTransGen (Step H) (H *ᵥ e, 0) s) (hterm : Terminal H s) : s.2 = e := by
  obtain ⟨hσ, -, hr⟩ := inv_of_reflTransGen hdeg hexp he hrun
  by_cases hr0 : e + s.2 = 0
  · funext i
    have h := congrFun hr0 i
    rw [Pi.add_apply, Pi.zero_apply, add_eq_zero_iff_eq_neg, F2.neg_eq] at h
    exact h.symm
  · obtain ⟨q, -, hq⟩ := exists_flip hdeg hexp hr0 hr
    have := hterm q
    rw [hσ] at this
    omega

/-- **The flip decoder corrects every error of weight at most `A/2`**: a stopped state is
reachable from the syndrome, and every stopped state has the correction `e`. -/
theorem flip_decodes {c A : ℕ} (hdeg : ∀ q, #(nbr H q) ≤ c) (hexp : Expands H c A)
    {e : ι → F2} (he : 2 * hammingNorm e ≤ A) :
    (∃ s, ReflTransGen (Step H) (H *ᵥ e, 0) s ∧ Terminal H s) ∧
      ∀ s, ReflTransGen (Step H) (H *ᵥ e, 0) s → Terminal H s → s.2 = e :=
  ⟨exists_terminal H _, fun _ hrun hterm => flip_corrects hdeg hexp he hrun hterm⟩

end DecidableEqι

end Fintypeκ

end FlipDecoder
