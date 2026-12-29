/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.F2
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.FieldTheory.ChevalleyWarning

/-!
# Selecting a prescribed power of two by Chevalley–Warning

A list of `2^k + d` vectors in `𝔽₂^d` has a zero-sum sublist of
length exactly `2^k` if `d < 2^k`. The same additive overhead works
for every multiple of this length. We give a polynomial proof of
this binary zero-sum fact. As in the Chevalley–Warning argument
for Erdős–Ginzburg–Ziv, encode membership by field elements. The
additional equations are the low binary digits of the weight,
expressed by elementary symmetric polynomials using Lucas' theorem.
-/

open Finset MvPolynomial

namespace F2.PowerSelection

variable {ι κ : Type*} {k n : ℕ}

/-- The low `k` binary digits of a nonnegative integer vanish. -/
theorem divisible (h : ∀ j < k, 2 ∣ n.choose (2 ^ j)) : 2 ^ k ∣ n := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨r, rfl⟩ := ih (fun j hj => h j (by omega))
    have hs := Choose.choose_pow_mul_pow_mul_modEq_choose_nat
      (p := 2) (k := k) (a := r) (b := 1)
    rw [mul_one, Nat.choose_one_right] at hs
    have hd := (hs.dvd_iff (dvd_refl _)).mp (h k (by omega))
    rw [pow_succ]
    exact mul_dvd_mul_left _ hd

variable [Fintype ι]

/-- Support of a membership vector. -/
def active (x : ι → F2) := univ.filter fun i => x i ≠ 0

/-- Elementary symmetric polynomial in the membership variables. -/
noncomputable def count (ι : Type*) [Fintype ι] (d : ℕ) : MvPolynomial ι F2 :=
  ∑ s ∈ powersetCard d univ, ∏ i ∈ s, X i

theorem degree_count (d : ℕ) : (count ι d).totalDegree ≤ d := by
  refine totalDegree_finsetSum_le fun s hs => (totalDegree_finsetProd _ _).trans ?_
  simp [(mem_powersetCard.mp hs).2]

theorem eval_count (x : ι → F2) (d : ℕ) :
    eval x (count ι d) = ((active x).card.choose d : F2) := by
  classical
  rw [count, map_sum, ← card_powersetCard]
  simp_rw [map_prod, eval_X]
  rw [← sum_subset (powersetCard_mono (n := d) (subset_univ (active x))) (by
    intro s hs ht
    have hn : ¬ s ⊆ active x := fun h => ht (mem_powersetCard.mpr ⟨h, (mem_powersetCard.mp hs).2⟩)
    obtain ⟨i, hi, hh⟩ := not_subset.mp hn
    exact prod_eq_zero hi (by simpa [active] using hh))]
  rw [sum_congr rfl (g := fun _ => (1 : F2)) (by
    intro s hs
    exact prod_eq_one fun i hi => eq_one_of_ne_zero
      (mem_filter.mp ((mem_powersetCard.mp hs).1 hi)).2)]
  simp

/-- A coordinate of the sum, followed by all low weight digits. -/
noncomputable def equations (v : ι → κ → F2) (k : ℕ) : κ ⊕ Fin k → MvPolynomial ι F2
  | .inl j => ∑ i, v i j • X i
  | .inr j => count ι (2 ^ j.val)

theorem eval_linear (v : ι → κ → F2) (x : ι → F2) (j : κ) :
    eval x (equations v k (.inl j)) = ∑ i ∈ active x, v i j := by
  rw [equations, map_sum, active, sum_filter]
  apply sum_congr rfl
  intro i _
  rcases eq_zero_or_eq_one (x i) with hi | hi <;> simp [Algebra.smul_def, hi]

variable [Fintype κ]

theorem degree_equations (v : ι → κ → F2) :
    ∑ p, (equations v k p).totalDegree ≤ Fintype.card κ + (2 ^ k - 1) := by
  rw [Fintype.sum_sum_type]
  apply Nat.add_le_add
  · calc
      _ ≤ ∑ _j : κ, (1 : ℕ) := by
        refine sum_le_sum fun j _ => totalDegree_finsetSum_le fun i _ => ?_
        exact (totalDegree_smul_le _ _).trans (totalDegree_X _).le
      _ = _ := by simp
  calc
    _ ≤ ∑ i : Fin k, 2 ^ i.val := sum_le_sum fun _ _ => degree_count _
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range (fun j => 2 ^ j), Nat.geomSum_eq (by decide)]
      simp

/-- A nonempty zero sum of length divisible by the requested
power of two. No upper bound on the ambient list is needed. -/
theorem divisible_sum (v : ι → κ → F2) (hn : 2 ^ k + Fintype.card κ ≤ Fintype.card ι) :
    ∃ s : Finset ι, s.card ≠ 0 ∧ 2 ^ k ∣ s.card ∧ ∀ j, ∑ i ∈ s, v i j = 0 := by
  classical
  let Z := {x : ι → F2 // ∀ p, eval x (equations v k p) = 0}
  have hz : ∀ p, eval (0 : ι → F2) (equations v k p) = 0 := by
    rintro (j | j)
    · rw [eval_linear]
      simp [active]
    rw [equations, eval_count]
    simp [active, Nat.choose_eq_zero_of_lt (show 0 < 2 ^ j.val by positivity)]
  let z : Z := ⟨0, hz⟩
  have hp : 0 < Fintype.card Z := @Fintype.card_pos _ _ ⟨z⟩
  have hd : 2 ∣ Fintype.card Z := char_dvd_card_solutions_of_fintype_sum_lt 2
    ((degree_equations v (k := k)).trans_lt (by have := pow_pos (by decide : 0 < 2) k; omega))
  obtain ⟨x, hx⟩ := Fintype.exists_ne_of_one_lt_card (Nat.le_of_dvd hp hd : 1 < _) z
  refine ⟨active x.val, ?_, ?_, fun j => (eval_linear v x.val (k := k) j).symm.trans
    (x.property (.inl j))⟩
  · rw [Ne, card_eq_zero]
    intro he
    apply hx
    apply Subtype.ext
    funext i
    by_contra hi
    have : i ∈ active x.val := mem_filter.mpr ⟨mem_univ _, hi⟩
    simp [he] at this
  apply divisible
  intro j hj
  have hh := x.property (.inr ⟨j, hj⟩)
  rwa [equations, eval_count, ZMod.natCast_eq_zero_iff] at hh

/-- A zero-sum subsequence of length exactly `2^k`. -/
theorem exact_power (v : ι → κ → F2) (hn : 2 ^ k + Fintype.card κ ≤ Fintype.card ι)
    (hu : Fintype.card ι < 2 * 2 ^ k) :
    ∃ s : Finset ι, s.card = 2 ^ k ∧ ∀ j, ∑ i ∈ s, v i j = 0 := by
  obtain ⟨s, hs, hd, hz⟩ := divisible_sum v hn
  exact ⟨s, Nat.eq_of_dvd_of_lt_two_mul hs hd ((card_le_univ _).trans_lt hu), hz⟩

end F2.PowerSelection

namespace F2

variable {ι κ : Type*} {v : ι → κ → F2} {k n m d b : ℕ}

/-- Every list of at least `n+d` positions contains `n` positions
on which all the prescribed bits sum to zero. -/
def Selects (v : ι → κ → F2) (n d : ℕ) : Prop :=
  ∀ s : Finset ι, n + d ≤ s.card →
    ∃ t ⊆ s, t.card = n ∧ ∀ j, ∑ i ∈ t, v i j = 0

theorem Selects.of_exact (v : ι → κ → F2)
    (h : ∀ s : Finset ι, s.card = n + d →
      ∃ t : Finset s, t.card = n ∧ ∀ j, ∑ i ∈ t, v i j = 0) : Selects v n d := by
  intro s hs
  obtain ⟨u, hu, he⟩ := exists_subset_card_eq hs
  obtain ⟨t, ht, hz⟩ := h u he
  refine ⟨t.map (Function.Embedding.subtype (· ∈ u)), ?_, by rwa [card_map], fun j => ?_⟩
  · intro i hi
    obtain ⟨i, _, rfl⟩ := mem_map.mp hi
    exact hu i.property
  rw [sum_map]
  exact hz j

theorem Selects.mono (h : Selects v n d) (hd : d ≤ b) : Selects v n b :=
  fun s hs => h s (by omega)

/-- Combine disjoint zero sums, reusing the same spare positions. -/
theorem Selects.add (hn : Selects v n d) (hm : Selects v m d) : Selects v (n + m) d := by
  classical
  intro s hs
  obtain ⟨u, hu, h₁, h₂⟩ := hn s (by omega)
  obtain ⟨t, ht, h₃, h₄⟩ := hm (s \ u) (by rw [card_sdiff_of_subset hu]; omega)
  have hd : Disjoint u t := disjoint_left.mpr fun i hi hi' => (mem_sdiff.mp (ht hi')).2 hi
  refine ⟨u ∪ t, union_subset hu (ht.trans sdiff_subset), by rw [card_union_of_disjoint hd, h₁, h₃],
    fun j => ?_⟩
  rw [sum_union hd, h₂, h₄, add_zero]

theorem Selects.multiple (h : Selects v n d) (hm : n ∣ m) : Selects v m d := by
  obtain ⟨r, rfl⟩ := hm
  induction r with
  | zero => exact fun s _ => ⟨∅, empty_subset s, by simp⟩
  | succ r ih => rw [Nat.mul_succ]; exact ih.add h

/-- Return a list of distinct original positions. -/
theorem Selects.embedding [Fintype ι] (h : Selects v n d) (hn : n + d ≤ Fintype.card ι) :
    ∃ e : Fin n ↪ ι, ∀ j, ∑ i, v (e i) j = 0 := by
  classical
  obtain ⟨s, _, hs, hz⟩ := h univ (by simpa using hn)
  let e := (Fintype.equivFinOfCardEq (show Fintype.card s = n by simpa using hs)).symm
  refine ⟨e.toEmbedding.trans (Function.Embedding.subtype (· ∈ s)), fun j => ?_⟩
  change ∑ i, v (e i) j = 0
  rw [e.sum_comp (fun i : s => v i j)]
  exact (Finset.sum_attach s (fun i => v i j)).trans (hz j)

/-- An additive `d` extra positions suffice for any multiple of a
power of two greater than the number `d` of constraints. -/
theorem selects_power [Fintype κ] (v : ι → κ → F2)
    (hk : Fintype.card κ < 2 ^ k) (hn : 2 ^ k ∣ n) :
    Selects v n (Fintype.card κ) := by
  refine Selects.multiple (Selects.of_exact v fun s hs => ?_) hn
  exact PowerSelection.exact_power (fun i : s => v i)
    (by rw [Fintype.card_coe, hs]) (by rw [Fintype.card_coe, hs]; omega)

end F2
