/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepRule.Isotropic.Compare
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The Ising model in a box with a field: invariance and density

Configurations are the subsets `ζ` of a finite set `B` of faces of the plane, with the weight
`u ^ #ζ * l ^ cut ζ`, where `cut ζ` is the number of pairs of neighbours with different values.
There are no errors outside `B`.

* `sum_opBox`: the updates with the probabilities `heat u l` leave the weight invariant (Lemma 3 of
  `docs/research/surface-memory/dklp_no_threshold.md`).
* `density`: for `u > 1`, small `l` and a small boundary most of `B` is covered in the mean
  (Lemma 6). The proof uses only convexity of the exponential function and a count of the
  configurations by their pairs of different neighbours. No contours are used.
-/

open Finset

namespace SweepRule.Isotropic

variable {L : ℕ} [NeZero L]

/-! ### Pairs of different neighbours -/

open Classical in
/-- The faces `y` with different values at `y` and `y + a`. -/
noncomputable def cutSet (a : Site L) (A : Finset (Site L)) : Finset (Site L) :=
  univ.filter fun y => ¬ (y ∈ A ↔ y + a ∈ A)

/-- The number of pairs of neighbours with different values. -/
noncomputable def cut (A : Finset (Site L)) : ℕ := #(cutSet (1, 0) A) + #(cutSet (0, 1) A)

open Classical in
theorem card_cutSet_insert {a : Site L} (ha : a ≠ 0) {A : Finset (Site L)} {x : Site L}
    (hx : x ∉ A) : #(cutSet a (insert x A)) +
      2 * ((if x + a ∈ A then 1 else 0) + if x - a ∈ A then 1 else 0) = #(cutSet a A) + 2 := by
  have h1 : x - a ≠ x := fun h => ha (by simpa using h)
  have h2 : x + a ≠ x := fun h => ha (by simpa using h)
  have key : ∀ A' : Finset (Site L), #(cutSet a A') = (if (x ∈ A' ↔ x + a ∈ A') then 0 else 1) +
      ((if (x - a ∈ A' ↔ x ∈ A') then 0 else 1) +
        ∑ y ∈ (univ.erase x).erase (x - a), if (y ∈ A' ↔ y + a ∈ A') then 0 else 1) := by
    intro A'
    rw [cutSet, card_filter, ← add_sum_erase univ _ (mem_univ x),
      ← add_sum_erase (univ.erase x) _ (mem_erase.2 ⟨h1, mem_univ (x - a)⟩), sub_add_cancel]
    simp only [ite_not]
  have hr : ∀ y ∈ (univ.erase x).erase (x - a),
      (if (y ∈ insert x A ↔ y + a ∈ insert x A) then 0 else 1) =
        if (y ∈ A ↔ y + a ∈ A) then 0 else 1 := fun y hy => by
    have hy1 : y ≠ x := ne_of_mem_erase (mem_of_mem_erase hy)
    have hy2 : y + a ≠ x := fun h => ne_of_mem_erase hy (eq_sub_of_add_eq h)
    simp [hy1, hy2]
  rw [key, key, sum_congr rfl hr]
  simp only [mem_insert, h1, h2, hx, true_or, false_or, true_iff, iff_true, false_iff, iff_false]
  split_ifs <;> omega

omit [NeZero L] in
theorem nb_eq (A : Finset (Site L)) (x : Site L) : nb A x =
    ((open Classical in if x + (1, 0) ∈ A then 1 else 0) +
      open Classical in if x - (1, 0) ∈ A then 1 else 0) +
    ((open Classical in if x + (0, 1) ∈ A then 1 else 0) +
      open Classical in if x - (0, 1) ∈ A then 1 else 0) := by
  unfold nb
  have h1 : x + (1, 0) = (x.1 + 1, x.2) := by ext <;> simp
  have h2 : x - (1, 0) = (x.1 - 1, x.2) := by ext <;> simp
  have h3 : x + (0, 1) = (x.1, x.2 + 1) := by ext <;> simp
  have h4 : x - (0, 1) = (x.1, x.2 - 1) := by ext <;> simp
  rw [h1, h2, h3, h4]
  ring

theorem cut_insert (hL : 2 ≤ L) {A : Finset (Site L)} {x : Site L} (hx : x ∉ A) :
    cut (insert x A) + 2 * nb A x = cut A + 4 := by
  classical
  have : Fact (1 < L) := ⟨hL⟩
  have h1 := card_cutSet_insert (a := ((1, 0) : Site L)) (by simp) hx
  have h2 := card_cutSet_insert (a := ((0, 1) : Site L)) (by simp) hx
  rw [nb_eq, cut, cut]
  convert (by omega : ∀ {a b c d e f : ℕ}, a + 2 * c = d + 2 → b + 2 * e = f + 2 →
    a + b + 2 * (c + e) = d + f + 4) h1 h2

/-! ### The weight and the heat bath -/

/-- The weight of a configuration. -/
noncomputable def wt (u l : ℝ) (A : Finset (Site L)) : ℝ := u ^ #A * l ^ cut A

/-- The probability of an error after an update of the heat bath. -/
noncomputable def heat (u l : ℝ) (n : ℕ) : ℝ := u * l ^ (4 - n) / (u * l ^ (4 - n) + l ^ n)

variable {u l : ℝ}

theorem wt_pos (hu : 0 < u) (hl : 0 < l) (A : Finset (Site L)) : 0 < wt u l A := by
  unfold wt; positivity

/-- **One update leaves the weight invariant.** -/
theorem sum_update (hL : 2 ≤ L) (hu : 0 < u) (hl : 0 < l) {B : Finset (Site L)} {x : Site L}
    (hx : x ∈ B) (g : Finset (Site L) → ℝ) :
    ∑ A ∈ B.powerset, wt u l A *
      (heat u l (nb A x) * g (insert x A) + (1 - heat u l (nb A x)) * g (A.erase x)) =
      ∑ A ∈ B.powerset, wt u l A * g A := by
  classical
  rw [← insert_erase hx, sum_powerset_insert (notMem_erase x B),
    sum_powerset_insert (notMem_erase x B), ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun A hA => ?_
  have hxA : x ∉ A := fun h => notMem_erase x B (mem_powerset.1 hA h)
  have hnb : nb (insert x A) x = nb A x := nb_congr fun y hy => by
    have : y ≠ x := fun h => not_adj_self hL x (h ▸ hy : Adj x x)
    simp [this]
  have hn := nb_le A x
  have hc := cut_insert hL hxA
  have hw : wt u l (insert x A) * l ^ nb A x = wt u l A * (u * l ^ (4 - nb A x)) := by
    unfold wt
    rw [card_insert_of_notMem hxA, pow_succ, mul_assoc, ← pow_add,
      show cut (insert x A) + nb A x = cut A + (4 - nb A x) by omega, pow_add]
    ring
  rw [hnb, insert_idem, erase_insert hxA, erase_eq_of_notMem hxA]
  unfold heat
  have h1 : 0 < l ^ nb A x := pow_pos hl _
  have h2 : 0 < u * l ^ (4 - nb A x) := by positivity
  generalize l ^ nb A x = s at *
  generalize u * l ^ (4 - nb A x) = t at *
  have hts : t + s ≠ 0 := (add_pos h2 h1).ne'
  field_simp
  linear_combination (g A - g (insert x A)) * hw

/-- **The updates of a list leave the weight invariant.** -/
theorem sum_opBox (hL : 2 ≤ L) (hu : 0 < u) (hl : 0 < l) (B : Finset (Site L))
    (g : Finset (Site L) → ℝ) (ls : List (Site L)) :
    ∑ A ∈ B.powerset, wt u l A * opBox (heat u l) B g ls A = ∑ A ∈ B.powerset, wt u l A * g A := by
  induction ls with
  | nil => rfl
  | cons x ls ih =>
    unfold opBox
    split_ifs with hx
    · rw [sum_update hL hu hl hx, ih]
    · exact ih

/-! ### The density -/

/-- A configuration in `B` is determined by its pairs of different neighbours in one direction. -/
theorem cutSet_injOn {a : Site L} {B : Finset (Site L)} (hB : ∀ y, ∃ k : ℕ, y + k • a ∉ B) :
    Set.InjOn (cutSet a) (B.powerset : Set (Finset (Site L))) := by
  classical
  intro A hA A' hA' h
  have hA := mem_powerset.1 (mem_coe.1 hA)
  have hA' := mem_powerset.1 (mem_coe.1 hA')
  have key : ∀ (k : ℕ) (y : Site L), y + k • a ∉ B → (y ∈ A ↔ y ∈ A') := by
    intro k
    induction k with
    | zero =>
      intro y hy
      rw [zero_smul, add_zero] at hy
      exact iff_of_false (fun h => hy (hA h)) fun h => hy (hA' h)
    | succ k ih =>
      intro y hy
      have h1 := ih (y + a) (by rwa [add_assoc, ← succ_nsmul'])
      have h2 : y ∈ cutSet a A ↔ y ∈ cutSet a A' := by rw [h]
      simp only [cutSet, mem_filter, mem_univ, true_and] at h2
      tauto
  ext y
  obtain ⟨k, hk⟩ := hB y
  exact key k y hk

theorem cutSet_subset {a : Site L} {A B : Finset (Site L)} (h : A ⊆ B) :
    cutSet a A ⊆ B ∪ B.image (· - a) := fun y hy => by
  classical
  have hy := (mem_filter.1 hy).2
  rw [mem_union, mem_image]
  by_cases h1 : y ∈ A
  · exact .inl (h h1)
  · exact .inr ⟨y + a, h (by tauto), add_sub_cancel_right y a⟩

/-- The sum of the weights without field. -/
theorem sum_pow_cut_le (h0 : 0 ≤ l) (h1 : l ≤ 1) {B : Finset (Site L)}
    (hB : ∀ y, ∃ k : ℕ, y + k • ((1, 0) : Site L) ∉ B) :
    ∑ A ∈ B.powerset, l ^ cut A ≤ (1 + l) ^ (2 * #B) := by
  classical
  let S : Finset (Site L) := B ∪ B.image (· - (1, 0))
  have hS : #S ≤ 2 * #B := (card_union_le _ _).trans (by
    have := card_image_le (s := B) (f := (· - ((1, 0) : Site L)))
    omega)
  calc ∑ A ∈ B.powerset, l ^ cut A ≤ ∑ A ∈ B.powerset, l ^ #(cutSet (1, 0) A) :=
        sum_le_sum fun A _ => pow_le_pow_of_le_one h0 h1 (Nat.le_add_right _ _)
    _ = ∑ C ∈ B.powerset.image (cutSet (1, 0)), l ^ #C :=
        (sum_image (f := fun C => l ^ #C) (cutSet_injOn hB)).symm
    _ ≤ ∑ C ∈ S.powerset, l ^ #C := by
        refine sum_le_sum_of_subset_of_nonneg (fun C hC => ?_) fun _ _ _ => pow_nonneg h0 _
        obtain ⟨A, hA, rfl⟩ := mem_image.1 hC
        exact mem_powerset.2 (cutSet_subset (mem_powerset.1 hA))
    _ = (1 + l) ^ #S := by
        have := sum_pow_mul_eq_add_pow l 1 S
        simpa [add_comm] using this
    _ ≤ (1 + l) ^ (2 * #B) := pow_le_pow_right₀ (by linarith) hS

/-- **The mean number of uncovered faces of `B`**, by convexity of the exponential function. -/
theorem density (hu : 1 < u) (h0 : 0 < l) (h1 : l ≤ 1) {B : Finset (Site L)}
    (hB : ∀ y, ∃ k : ℕ, y + k • ((1, 0) : Site L) ∉ B) :
    Real.log u * ∑ A ∈ B.powerset, wt u l A * (#B - #A) ≤
      (2 * #B * l + cut B * Real.log l⁻¹) * ∑ A ∈ B.powerset, wt u l A := by
  have hu0 : 0 < u := one_pos.trans hu
  set Z := ∑ A ∈ B.powerset, wt u l A with hZ
  set M := ∑ A ∈ B.powerset, wt u l A * (#B - #A : ℝ) with hM
  have hZB : wt u l B ≤ Z :=
    single_le_sum (fun A _ => (wt_pos hu0 h0 A).le) (mem_powerset_self B)
  have hZ0 : 0 < Z := (wt_pos hu0 h0 B).trans_le hZB
  set a := Real.log u
  set m := M / Z with hm
  have hMm : M = m * Z := by rw [hm]; field_simp
  -- the convexity
  have h2 : Real.exp (a * m) * Z ≤ u ^ #B * ∑ A ∈ B.powerset, l ^ cut A := by
    have h3 : ∀ A ∈ B.powerset, Real.exp (a * m) * (wt u l A * (1 + a * (#B - #A - m))) ≤
        u ^ #B * l ^ cut A := by
      intro A hA
      have hc := card_le_card (mem_powerset.1 hA)
      have h4 : u ^ #B * l ^ cut A = wt u l A * Real.exp (a * (#B - #A)) := by
        rw [show a * (#B - #A : ℝ) = ((#B - #A : ℕ) : ℝ) * a by rw [Nat.cast_sub hc]; ring,
          Real.exp_natCast_mul, Real.exp_log hu0, wt, mul_right_comm, ← pow_add,
          Nat.add_sub_cancel' hc]
      rw [h4, show a * (#B - #A : ℝ) = a * m + a * (#B - #A - m) by ring, Real.exp_add,
        mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (wt_pos hu0 h0 A).le
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      linarith [Real.add_one_le_exp (a * (#B - #A - m))]
    have h5 := sum_le_sum h3
    rw [← mul_sum, ← mul_sum] at h5
    refine le_trans (le_of_eq ?_) h5
    congr 1
    have : ∀ A ∈ B.powerset, wt u l A * (1 + a * (#B - #A - m)) =
        (1 - a * m) * wt u l A + a * (wt u l A * (#B - #A)) := fun A _ => by ring
    rw [sum_congr rfl this, sum_add_distrib, ← mul_sum, ← mul_sum, ← hZ, ← hM, hMm]
    ring
  have h6 : Real.exp (a * m) * l ^ cut B ≤ (1 + l) ^ (2 * #B) := by
    have h7 : Real.exp (a * m) * (u ^ #B * l ^ cut B) ≤ u ^ #B * (1 + l) ^ (2 * #B) :=
      (mul_le_mul_of_nonneg_left hZB (Real.exp_pos _).le).trans
        (h2.trans (mul_le_mul_of_nonneg_left (sum_pow_cut_le h0.le h1 hB) (by positivity)))
    have h8 : 0 < u ^ #B := by positivity
    refine le_of_mul_le_mul_left ?_ h8
    linarith
  have h9 := Real.log_le_log (by positivity) h6
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow,
    Real.log_pow] at h9
  have h10 : Real.log (1 + l) ≤ l := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + l)]
  have h11 : a * m ≤ 2 * #B * l + cut B * Real.log l⁻¹ := by
    rw [Real.log_inv]
    have := mul_le_mul_of_nonneg_left h10 (Nat.cast_nonneg (α := ℝ) (2 * #B))
    push_cast at this h9
    linarith
  rw [hMm, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h11 hZ0.le

end SweepRule.Isotropic
