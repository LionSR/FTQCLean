/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Bounds.HammingAndGilbertVarshamov

/-!
# Mutually orthogonal Latin squares and MDS codes with two information symbols

A **Latin square** of order `q` on the alphabet `α` (`|α| = q`) is a map `L : α → α → α`
bijective in each argument; two are **orthogonal** if `(x, y) ↦ (L x y, M x y)` is bijective.

**Codes from squares** (`LatinSquares.code`). A family `(L_a)_{a ∈ κ}` of mutually orthogonal
Latin squares gives the code `{(x, y, (L_a x y)_a)}` of length `2 + |κ|` with `q²` words, any two of
which agree in at most one coordinate (`LatinSquares.eq_of_agree_two`): it is an MDS code with
`2` information symbols, not necessarily linear.

**Bush's bound** (`LatinSquares.card_le_add_one`). A code of length `n ≥ 2` over `q ≥ 2` letters
with `q²` words, any two agreeing in at most one place, has `n ≤ q + 1`. For two coordinates
`i ≠ j` the projection to `(c_i, c_j)` is injective, hence bijective, so every letter occurs `q`
times in every coordinate (`LatinSquares.card_filter_eq`). Fix a codeword `c₀`: the other
codewords agreeing with `c₀` at `i` are `q - 1` in number, and these sets are disjoint for
different `i`, so `n (q - 1) ≤ q² - 1`.

**Corollary** (`LatinSquares.card_add_one_le`). There are at most `q - 1` mutually orthogonal Latin
squares of order `q ≥ 2`. Over a finite field the squares `L_a(x, y) = a x + y`, `a ≠ 0`,
attain this (`LatinSquares.exists_complete`).

## References

* R. C. Bose, *On the application of the properties of Galois fields to the problem of
  construction of hyper-Graeco-Latin squares*, Sankhyā 3 (1938).
* K. A. Bush, *Orthogonal arrays of index unity*, Ann. Math. Statist. 23 (1952).
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 11, §4.
-/

open Finset

namespace LatinSquares

variable {α : Type*} [Fintype α]

/-! ### Bush's bound for codes -/

section Bush

variable {ι : Type*} [Fintype ι] {C : Finset (ι → α)}

omit [Fintype ι] in
/-- **Every letter occurs `q` times in every coordinate** of a code with `q²` words any two of
which agree in at most one place. -/
theorem card_filter_eq [DecidableEq α] (hC : #C = Fintype.card α ^ 2)
    (hagree : ∀ c ∈ C, ∀ c' ∈ C, ∀ i j, i ≠ j → c i = c' i → c j = c' j → c = c')
    {i j : ι} (hij : i ≠ j) (a : α) : #(C.filter (· i = a)) = Fintype.card α := by
  have hle : ∀ b ∈ (univ : Finset α), #(C.filter (· i = b)) ≤ Fintype.card α := by
    intro b _
    refine (card_le_card_of_injOn (fun c => c j) (fun _ _ => mem_univ _) ?_).trans_eq card_univ
    intro c hc c' hc' h
    simp only [coe_filter, Set.mem_ofPred_eq] at hc hc'
    exact hagree c hc.1 c' hc'.1 i j hij (hc.2.trans hc'.2.symm) h
  have hsum : ∑ b, #(C.filter (· i = b)) = ∑ _b : α, Fintype.card α := by
    rw [← card_eq_sum_card_fiberwise (f := fun c : ι → α => c i) (fun _ _ => mem_univ _), hC,
      sum_const,
      card_univ, smul_eq_mul, sq]
  exact (sum_eq_sum_iff_of_le hle).1 hsum a (mem_univ a)

/-- **Bush's bound, counting form:** `n (q - 1) ≤ q² - 1`. -/
theorem card_mul_le (hC : #C = Fintype.card α ^ 2)
    (hagree : ∀ c ∈ C, ∀ c' ∈ C, ∀ i j, i ≠ j → c i = c' i → c j = c' j → c = c')
    (hι : 2 ≤ Fintype.card ι) :
    Fintype.card ι * (Fintype.card α - 1) ≤ Fintype.card α ^ 2 - 1 := by
  classical
  set q := Fintype.card α
  rcases Nat.eq_zero_or_pos q with hq | hq
  · simp [hq]
  obtain ⟨c₀, hc₀⟩ : C.Nonempty := by
    rw [← card_pos, hC]
    positivity
  set A : ι → Finset (ι → α) := fun i => (C.erase c₀).filter (· i = c₀ i)
  have hA : ∀ i, #(A i) = q - 1 := by
    intro i
    obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card (by omega) i
    simp only [A]
    rw [filter_erase, card_erase_of_mem (s := C.filter (· i = c₀ i)) (mem_filter.2 ⟨hc₀, rfl⟩),
      card_filter_eq hC hagree (Ne.symm hj)]
  have hdisj : ∀ i ∈ (univ : Finset ι), ∀ j ∈ (univ : Finset ι), i ≠ j →
      Disjoint (A i) (A j) := by
    intro i _ j _ hij
    rw [disjoint_left]
    intro c hci hcj
    simp only [A, mem_filter, mem_erase] at hci hcj
    exact hci.1.1 (hagree c hci.1.2 c₀ hc₀ i j hij hci.2 hcj.2)
  have hsub : univ.biUnion A ⊆ C.erase c₀ := by
    intro c hc
    obtain ⟨i, -, hci⟩ := mem_biUnion.1 hc
    exact (mem_filter.1 hci).1
  have := card_le_card hsub
  rw [card_biUnion hdisj, card_erase_of_mem hc₀, hC] at this
  simp only [hA, sum_const, card_univ, smul_eq_mul] at this
  exact this

/-- **Bush's bound:** a code of length `n ≥ 2` over `q ≥ 2` letters with `q²` words any two of
which agree in at most one place has `n ≤ q + 1`. -/
theorem card_le_add_one (hC : #C = Fintype.card α ^ 2)
    (hagree : ∀ c ∈ C, ∀ c' ∈ C, ∀ i j, i ≠ j → c i = c' i → c j = c' j → c = c')
    (hι : 2 ≤ Fintype.card ι) (hq : 2 ≤ Fintype.card α) :
    Fintype.card ι ≤ Fintype.card α + 1 := by
  classical
  have h := card_mul_le hC hagree hι
  obtain ⟨r, hr⟩ : ∃ r, Fintype.card α = r + 2 := ⟨Fintype.card α - 2, by omega⟩
  rw [hr] at h ⊢
  have e : (r + 2) ^ 2 - 1 = (r + 3) * (r + 1) := by
    ring_nf
    omega
  rw [e, show r + 2 - 1 = r + 1 by omega] at h
  have := Nat.le_of_mul_le_mul_right h (by omega : 0 < r + 1)
  omega

end Bush

/-! ### Latin squares -/

/-- A Latin square: bijective in each argument. -/
def IsLatin (L : α → α → α) : Prop :=
  (∀ x, Function.Bijective (L x)) ∧ ∀ y, Function.Bijective fun x => L x y

/-- Two orthogonal Latin squares: every pair of symbols occurs exactly once. -/
def Orthogonal (L M : α → α → α) : Prop :=
  Function.Bijective fun p : α × α => (L p.1 p.2, M p.1 p.2)

variable {κ : Type*} [Fintype κ]

/-- The codeword `(x, y, (L_a x y)_a)`. -/
def word (L : κ → α → α → α) (p : α × α) : Bool ⊕ κ → α :=
  Sum.elim (fun b => bif b then p.2 else p.1) fun a => L a p.1 p.2

/-- The code of a family of Latin squares. -/
noncomputable def code (L : κ → α → α → α) : Finset (Bool ⊕ κ → α) := by
  classical
  exact univ.image (word L)

omit [Fintype α] [Fintype κ] in
theorem word_injective (L : κ → α → α → α) : Function.Injective (word L) := by
  intro p p' h
  exact Prod.ext (congrFun h (Sum.inl false)) (congrFun h (Sum.inl true))

theorem mem_code {L : κ → α → α → α} {c : Bool ⊕ κ → α} :
    c ∈ code L ↔ ∃ p, word L p = c := by
  classical
  simp [code]

theorem card_code (L : κ → α → α → α) : #(code L) = Fintype.card α ^ 2 := by
  classical
  rw [code, card_image_of_injective _ (word_injective L), card_univ, Fintype.card_prod, sq]

variable {L : κ → α → α → α}

omit [Fintype α] [Fintype κ] in
/-- **Two codewords agreeing in two places are equal.** -/
theorem eq_of_agree_two (hL : ∀ a, IsLatin (L a))
    (horth : ∀ a b, a ≠ b → Orthogonal (L a) (L b)) {p p' : α × α} {i j : Bool ⊕ κ}
    (hij : i ≠ j) (hi : word L p i = word L p' i) (hj : word L p j = word L p' j) : p = p' := by
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := p'
  rcases i with (_ | _) | a <;> rcases j with (_ | _) | b <;>
    simp only [word, Sum.elim_inl, Sum.elim_inr, Bool.cond_false, Bool.cond_true] at hi hj
  · exact absurd rfl hij
  · rw [hi, hj]
  · subst hi
    rw [(hL b).1 x |>.1 hj]
  · rw [hi, hj]
  · exact absurd rfl hij
  · subst hi
    rw [(hL b).2 y |>.1 hj]
  · subst hj
    rw [(hL a).1 x |>.1 hi]
  · subst hj
    rw [(hL a).2 y |>.1 hi]
  · exact (horth a b fun h => hij (h ▸ rfl)).1 (Prod.ext hi hj)

/-- **At most `q - 1` mutually orthogonal Latin squares of order `q ≥ 2`.** -/
theorem card_add_one_le (hL : ∀ a, IsLatin (L a))
    (horth : ∀ a b, a ≠ b → Orthogonal (L a) (L b)) (hq : 2 ≤ Fintype.card α) :
    Fintype.card κ + 1 ≤ Fintype.card α := by
  have hagree : ∀ c ∈ code L, ∀ c' ∈ code L, ∀ i j, i ≠ j → c i = c' i → c j = c' j →
      c = c' := by
    intro c hc c' hc' i j hij hi hj
    obtain ⟨p, rfl⟩ := mem_code.1 hc
    obtain ⟨p', rfl⟩ := mem_code.1 hc'
    rw [eq_of_agree_two hL horth hij hi hj]
  have := card_le_add_one (card_code L) hagree (by simp) hq
  rw [Fintype.card_sum, Fintype.card_bool] at this
  omega

/-! ### The complete family over a finite field -/

/-- **Bose's construction:** over a finite field `K`, the squares `L_a(x, y) = a x + y` for
`a ≠ 0` are `q - 1` mutually orthogonal Latin squares. -/
theorem exists_complete (K : Type*) [Field K] [Fintype K] [DecidableEq K] :
    ∃ L : {a : K // a ≠ 0} → K → K → K, (∀ a, IsLatin (L a)) ∧
      (∀ a b, a ≠ b → Orthogonal (L a) (L b)) ∧
      Fintype.card {a : K // a ≠ 0} + 1 = Fintype.card K := by
  refine ⟨fun a x y => a.val * x + y, fun a => ⟨fun x => ?_, fun y => ?_⟩, fun a b hab => ?_, ?_⟩
  · exact (Equiv.addLeft (a.val * x)).bijective
  · refine Finite.injective_iff_bijective.1 fun x x' h => ?_
    simp only [add_left_inj] at h
    exact mul_left_cancel₀ a.property h
  · refine Finite.injective_iff_bijective.1 fun p p' h => ?_
    simp only [Prod.mk.injEq] at h
    have hx : (a.val - b.val) * (p.1 - p'.1) = 0 := by linear_combination h.1 - h.2
    have hab' : a.val - b.val ≠ 0 := sub_ne_zero.2 fun h' => hab (Subtype.ext h')
    have h1 : p.1 = p'.1 := sub_eq_zero.1 ((mul_eq_zero.1 hx).resolve_left hab')
    have h2 : p.2 = p'.2 := by
      have := h.2
      rw [h1] at this
      exact add_left_cancel this
    exact Prod.ext h1 h2
  · rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have : 0 < Fintype.card K := Fintype.card_pos
    omega

end LatinSquares
