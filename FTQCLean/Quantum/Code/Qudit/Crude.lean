/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Qudit.LiXing

/-!
# The crude count of the intersection of two Hamming balls, over any alphabet

For words over a finite abelian group `A` (the alphabet; `A = ZMod d × ZMod d` for qudit Paulis),
the number `c(z)` of words within distance `t` of both `0` and `−z` is bounded by counting each
word `y` according to:
- its set `Q` of nonzero coordinates off the support `T` of `z`;
- its set `R` of coordinates of `T` where it is neither `0` nor `−z`.

Then `#T + #R + 2 #Q ≤ wt y + wt (y + z) ≤ 2t`, and there are exactly
`(|A| − 2)^#R 2^(#T − #R) (|A| − 1)^#Q` words with given `Q` and `R`. This is the qubit count
`QHBGen.card_inter_le` (`Quantum/Code/HammingBound/Small.lean`) for any alphabet, with
`c = |A| − 1`.

* `QuditCrude.card_inter_le_Bq`:
  `c(z) ≤ B_c(t, n, s) = ∑_{j, r} C(n−s, j) C(s, r) [s + r + 2j ≤ 2t] (c−1)^r 2^(s−r) c^j`,
  with `s = wt z` (`docs/research/quantum-hamming/qhb_qudit.md` §1).
* `QuditPauli.card_twoCentre_le_Bq`: the set of the two-centre identity
  `QuditPauli.sum_lloyd_sq_mul_krawtchouk`, `{y : wt y ≤ t, wt (z − y) ≤ t}`, has at most
  `B_{d²−1}(t, n, wt z)` elements.

The analysis that proves `V_t(n) B_c(t, n, s) ≤ L_t(s)²` for every `d ≥ 5`
(`docs/research/quantum-hamming/qhb_qudit_uniform.md`) is not in Lean.
-/

open Finset

namespace QuditCrude

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [AddCommGroup A] [DecidableEq A]

/-- The words within distance `t` of both `0` and `−z`. -/
def inter (t : ℕ) (z : ι → A) : Finset (ι → A) :=
  univ.filter fun y => hammingNorm y ≤ t ∧ hammingNorm (y + z) ≤ t

/-- The nonzero coordinates of `y` off the support of `z`. -/
def outS (z y : ι → A) : Finset ι := univ.filter fun q => z q = 0 ∧ y q ≠ 0

/-- The coordinates of the support of `z` where `y` is neither `0` nor `−z`. -/
def badS (z y : ι → A) : Finset ι := univ.filter fun p => z p ≠ 0 ∧ y p ≠ 0 ∧ y p + z p ≠ 0

omit [Fintype A] [DecidableEq A] in
theorem pointwise (a b : A) [Decidable (b ≠ 0)] [Decidable (a ≠ 0)] [Decidable (a + b ≠ 0)]
    [Decidable (b ≠ 0 ∧ a ≠ 0 ∧ a + b ≠ 0)] [Decidable (b = 0 ∧ a ≠ 0)] :
    (if b ≠ 0 then 1 else 0) + (if b ≠ 0 ∧ a ≠ 0 ∧ a + b ≠ 0 then 1 else 0) +
        2 * (if b = 0 ∧ a ≠ 0 then 1 else 0) ≤
      (if a ≠ 0 then 1 else 0) + (if a + b ≠ 0 then 1 else 0) := by
  by_cases hb : b = 0
  · subst hb; by_cases ha : a = 0 <;> simp [ha]
  · by_cases ha : a = 0
    · simp [ha, hb]
    · by_cases hab : a + b = 0 <;> simp [ha, hb, hab]

omit [DecidableEq ι] [Fintype A] in
/-- **Counting the coordinates.** `#T + #bad + 2 #outside ≤ wt y + wt (y + z)`. -/
theorem card_add_card_add_two_mul_le (y z : ι → A) :
    #{p | z p ≠ 0} + #{p | z p ≠ 0 ∧ y p ≠ 0 ∧ y p + z p ≠ 0} + 2 * #{q | z q = 0 ∧ y q ≠ 0} ≤
      hammingNorm y + hammingNorm (y + z) := by
  simp only [hammingNorm, card_filter, mul_sum, ← sum_add_distrib, Pi.add_apply]
  exact sum_le_sum fun p _ => pointwise (y p) (z p)

omit [DecidableEq ι] [Fintype A] [AddCommGroup A] [DecidableEq A] in
/-- Words whose coordinates lie in given sets. -/
theorem card_le_prod {C : Finset (ι → A)} (S : ι → Finset A) (h : ∀ y ∈ C, ∀ p, y p ∈ S p) :
    #C ≤ ∏ p, #(S p) := by
  classical
  refine (card_le_card fun y hy => ?_).trans (Fintype.card_piFinset S).le
  exact Fintype.mem_piFinset.2 (h y hy)

omit [AddCommGroup A] in
theorem card_sdiff_pair {a b : A} (hab : a ≠ b) :
    #((univ : Finset A) \ {a, b}) = Fintype.card A - 2 := by
  rw [card_sdiff_of_subset (subset_univ _), card_univ, card_pair hab]

omit [AddCommGroup A] in
theorem card_sdiff_single (a : A) : #((univ : Finset A) \ {a}) = Fintype.card A - 1 := by
  rw [card_sdiff_of_subset (subset_univ _), card_univ, card_singleton]

/-- **The count of `c(z)`.** With `T` the support of `z`, `|A| = c + 1`:
`#(inter t z) ≤ ∑_{Q ⊆ Tᶜ} ∑_{R ⊆ T} [#T + #R + 2 #Q ≤ 2t] (c−1)^#R 2^(#T−#R) c^#Q`. -/
theorem card_inter_le (t : ℕ) (z : ι → A) :
    #(inter t z) ≤ ∑ Q ∈ (univ.filter fun q => z q = 0).powerset,
      ∑ R ∈ (univ.filter fun p => z p ≠ 0).powerset,
        if #{p | z p ≠ 0} + #R + 2 * #Q ≤ 2 * t then
          (Fintype.card A - 2) ^ #R * 2 ^ (#{p | z p ≠ 0} - #R) * (Fintype.card A - 1) ^ #Q
        else 0 := by
  set T := univ.filter fun p => z p ≠ 0
  set A0 := univ.filter fun q => z q = 0
  have hmaps : ∀ y ∈ inter t z, (outS z y, badS z y) ∈ A0.powerset ×ˢ T.powerset := by
    intro y _
    simp only [mem_product, mem_powerset]
    exact ⟨fun q hq => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hq).2.1⟩,
      fun p hp => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2.1⟩⟩
  rw [card_eq_sum_card_fiberwise hmaps, sum_product]
  refine sum_le_sum fun Q hQ => sum_le_sum fun R hR => ?_
  have hQA := mem_powerset.1 hQ
  have hRT := mem_powerset.1 hR
  split_ifs with hadm
  · set S : ι → Finset A := fun p => if z p ≠ 0 then
      (if p ∈ R then univ \ {0, -z p} else {0, -z p}) else (if p ∈ Q then univ \ {0} else {0})
    refine (card_le_prod S fun y hy p => ?_).trans (le_of_eq ?_)
    · obtain ⟨-, hyQR⟩ := mem_filter.1 hy
      simp only [Prod.mk.injEq] at hyQR
      obtain ⟨hO, hB⟩ := hyQR
      have hO' : ∀ q, q ∈ Q ↔ z q = 0 ∧ y q ≠ 0 := fun q => by rw [← hO]; simp [outS]
      have hB' : ∀ p, p ∈ R ↔ z p ≠ 0 ∧ y p ≠ 0 ∧ y p + z p ≠ 0 := fun p => by
        rw [← hB]; simp [badS]
      simp only [S]
      split_ifs with hp hpR hpQ
      · obtain ⟨-, h1, h2⟩ := (hB' p).1 hpR
        simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, not_or]
        exact ⟨h1, fun h => h2 (by rw [h, neg_add_cancel])⟩
      · have h := hB' p
        simp only [hpR, false_iff, not_and, not_not] at h
        by_cases hy0 : y p = 0
        · simp [hy0]
        · simp [eq_neg_of_add_eq_zero_left (h hp hy0)]
      · obtain ⟨-, h1⟩ := (hO' p).1 hpQ
        simp [h1]
      · have h := hO' p
        simp only [hpQ, false_iff, not_and, not_not] at h
        simp [h (not_not.1 hp)]
    · have hc : ∀ p, #(S p) = if z p ≠ 0 then (if p ∈ R then Fintype.card A - 2 else 2)
          else (if p ∈ Q then Fintype.card A - 1 else 1) := by
        intro p
        by_cases hp : z p ≠ 0
        · have hne : (0 : A) ≠ -z p := fun h => hp (neg_eq_zero.1 h.symm)
          simp only [S, hp, ne_eq, not_false_eq_true, ↓reduceIte]
          split_ifs
          · exact card_sdiff_pair hne
          · exact card_pair hne
        · simp only [S, hp, ↓reduceIte]
          split_ifs
          · exact card_sdiff_single 0
          · rfl
      rw [prod_congr rfl fun p _ => hc p, prod_ite, prod_ite, prod_ite, prod_const, prod_const,
        prod_const, prod_const_one, mul_one, filter_filter, filter_filter, filter_filter]
      have h1 : #{p | z p ≠ 0 ∧ p ∈ R} = #R := by
        congr 1; ext p; simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨(mem_filter.1 (hRT h)).2, h⟩⟩
      have h2 : #{p | z p ≠ 0 ∧ p ∉ R} = #T - #R := by
        have e := card_filter_add_card_filter_not (s := T) (fun p => p ∈ R)
        have e1 : T.filter (fun p => p ∈ R) = univ.filter (fun p => z p ≠ 0 ∧ p ∈ R) := by
          simp only [T, filter_filter]
        have e2 : T.filter (fun p => ¬p ∈ R) = univ.filter (fun p => z p ≠ 0 ∧ p ∉ R) := by
          simp only [T, filter_filter]
        rw [e1, e2, h1] at e
        omega
      have h3 : #{p | ¬z p ≠ 0 ∧ p ∈ Q} = #Q := by
        congr 1; ext p; simp only [mem_filter, mem_univ, true_and, not_not]
        exact ⟨fun h => h.2, fun h => ⟨(mem_filter.1 (hQA h)).2, h⟩⟩
      rw [h1, h2, h3]
  · refine le_of_eq (card_eq_zero.2 (eq_empty_of_forall_notMem fun y hy => hadm ?_))
    obtain ⟨hyi, hyQR⟩ := mem_filter.1 hy
    simp only [Prod.mk.injEq] at hyQR
    obtain ⟨hO, hB⟩ := hyQR
    have key := card_add_card_add_two_mul_le y z
    have h := (mem_filter.1 hyi).2
    rw [← hO, ← hB]
    have key' : #T + #(badS z y) + 2 * #(outS z y) ≤ hammingNorm y + hammingNorm (y + z) := key
    omega

/-- The crude count `B_c(t, n, s) = ∑_{j ≤ n−s} ∑_{r ≤ s} C(n−s, j) C(s, r)
[s + r + 2j ≤ 2t] (c−1)^r 2^(s−r) c^j` (`docs/research/quantum-hamming/qhb_qudit.md` §1). -/
def Bq (c t n s : ℕ) : ℕ :=
  ∑ j ∈ range (n - s + 1), ∑ r ∈ range (s + 1),
    (n - s).choose j * s.choose r *
      (if s + r + 2 * j ≤ 2 * t then (c - 1) ^ r * 2 ^ (s - r) * c ^ j else 0)

/-- **The crude count.** `#(inter t z) ≤ B_{|A|−1}(t, n, wt z)`. -/
theorem card_inter_le_Bq (t : ℕ) (z : ι → A) :
    #(inter t z) ≤ Bq (Fintype.card A - 1) t (Fintype.card ι) #{p | z p ≠ 0} := by
  refine (card_inter_le t z).trans (le_of_eq ?_)
  have hA : #{q | z q = 0} = Fintype.card ι - #{p | z p ≠ 0} := by
    have := card_filter_add_card_filter_not (s := (univ : Finset ι)) (fun p : ι => z p ≠ 0)
    simp only [not_not, card_univ] at this
    omega
  rw [Bq, ← hA, show Fintype.card A - 1 - 1 = Fintype.card A - 2 by omega]
  rw [sum_powerset_apply_card (f := fun j => ∑ R ∈ (univ.filter fun p => z p ≠ 0).powerset,
    if #{p | z p ≠ 0} + #R + 2 * j ≤ 2 * t then
      (Fintype.card A - 2) ^ #R * 2 ^ (#{p | z p ≠ 0} - #R) * (Fintype.card A - 1) ^ j else 0)]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_powerset_apply_card (f := fun r =>
    if #{p | z p ≠ 0} + r + 2 * j ≤ 2 * t then
      (Fintype.card A - 2) ^ r * 2 ^ (#{p | z p ≠ 0} - r) * (Fintype.card A - 1) ^ j else 0)]
  simp only [smul_eq_mul, mul_sum]
  refine sum_congr rfl fun r _ => by ring

end QuditCrude

namespace QuditPauli

variable {d : ℕ} [NeZero d] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [NeZero d] [Fintype ι] [DecidableEq ι] in
theorem sympWord_sub (v w : Symp ι (ZMod d)) :
    sympWord ι d (v - w) = sympWord ι d v - sympWord ι d w := rfl

omit [NeZero d] [Fintype ι] [DecidableEq ι] in
theorem sympWord_neg (v : Symp ι (ZMod d)) : sympWord ι d (-v) = -sympWord ι d v := rfl

/-- **The crude count for qudit Paulis.** The set of the two-centre identity has at most
`B_{d²−1}(t, n, wt z)` elements. -/
theorem card_twoCentre_le_Bq (t : ℕ) (z : Symp ι (ZMod d)) :
    #{y : Symp ι (ZMod d) | Symp.weight y ≤ t ∧ Symp.weight (z - y) ≤ t} ≤
      QuditCrude.Bq (d ^ 2 - 1) t (Fintype.card ι) (Symp.weight z) := by
  have hcard : Fintype.card (ZMod d × ZMod d) - 1 = d ^ 2 - 1 := by
    rw [Fintype.card_prod, ZMod.card, sq]
  have hw : #{p | sympWord ι d z p ≠ 0} = Symp.weight z := hammingNorm_sympWord z
  have h := QuditCrude.card_inter_le_Bq t (sympWord ι d z)
  rw [hcard, hw] at h
  refine le_trans (le_of_eq ?_) h
  refine card_bij (fun y _ => -sympWord ι d y) (fun y hy => ?_) (fun y _ y' _ hyy => ?_)
    (fun w hw => ?_)
  · obtain ⟨-, h1, h2⟩ := mem_filter.1 hy
    refine mem_filter.2 ⟨mem_univ _, ?_, ?_⟩
    · rw [← sympWord_neg, hammingNorm_sympWord, Symp.weight_neg]; exact h1
    · rw [neg_add_eq_sub, ← sympWord_sub, hammingNorm_sympWord]; exact h2
  · exact neg_injective ((sympWord ι d).injective (neg_injective (by simpa using hyy)))
  · obtain ⟨-, h1, h2⟩ := mem_filter.1 hw
    refine ⟨-(sympWord ι d).symm w, mem_filter.2 ⟨mem_univ _, ?_, ?_⟩, ?_⟩
    · rw [Symp.weight_neg, ← hammingNorm_sympWord, Equiv.apply_symm_apply]; exact h1
    · rw [← hammingNorm_sympWord, sympWord_sub, sympWord_neg, Equiv.apply_symm_apply,
        sub_neg_eq_add, add_comm]; exact h2
    · rw [sympWord_neg, Equiv.apply_symm_apply, neg_neg]

end QuditPauli
