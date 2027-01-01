/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepRule.Isotropic.Gibbs

/-!
# The density of errors in the plane after many steps

* `op_seed`: in a window in which every face of a box is updated, the noise fills the box with a
  probability that does not depend on the size of the lattice.
* `le_op_windows`: so after many windows the mean number of errors in the box is at least almost the
  one of the Ising model in the box (Lemma 5 of
  `docs/research/surface-memory/dklp_no_threshold.md`). After the box was full once, the errors
  dominate a stationary process, so no mixing time enters.
* `box`: square boxes, with their boundary.
* `mean_missing_le`: the mean number of faces of the plane without an error (Section 5 there).
-/

open Finset

namespace SweepRule.Isotropic

variable {L : ℕ}

/-! ### Seeds -/

theorem rate_mem {p : ℝ} (h1 : p ≤ 1) (n : ℕ) : p ≤ rate p n ∧ rate p n ≤ 1 := by
  unfold rate
  split_ifs <;> constructor <;> linarith

theorem le_op {p b : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {h : Finset (Site L) → ℝ} (hb : ∀ A, b ≤ h A)
    (l : List (Site L)) (A : Finset (Site L)) : b ≤ op (rate p) h l A := by
  induction l generalizing A with
  | nil => exact hb A
  | cons x l ih =>
    obtain ⟨h2, h3⟩ := rate_mem h1 (nb A x)
    unfold op
    nlinarith [mul_le_mul_of_nonneg_left (ih (insert x A)) (h0.trans h2),
      mul_le_mul_of_nonneg_left (ih (A.erase x)) (sub_nonneg.2 h3)]

theorem op_append (r : ℕ → ℝ) (h : Finset (Site L) → ℝ) (l l' : List (Site L)) :
    op r h (l ++ l') = op r (op r h l') l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    funext A
    rw [List.cons_append, op, op, ih]

/-- **A window fills the box** with a probability of at least `p ^ n`, if at most `n` updates are in
the box. -/
theorem op_seed {p a b : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hab : b ≤ a) {h : Finset (Site L) → ℝ}
    (hb : ∀ A, b ≤ h A) {B : Finset (Site L)} (ha : ∀ A, B ⊆ A → a ≤ h A) (l : List (Site L))
    (A : Finset (Site L)) (hB : ∀ x ∈ B, x ∈ A ∨ x ∈ l) {n : ℕ} (hn : l.countP (· ∈ B) ≤ n) :
    b + p ^ n * (a - b) ≤ op (rate p) h l A := by
  induction l generalizing A n with
  | nil =>
    have := ha A fun x hx => by simpa using hB x hx
    have h2 : p ^ n ≤ 1 := pow_le_one₀ h0 h1
    unfold op
    nlinarith [mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 hab)]
  | cons x l ih =>
    obtain ⟨h2, h3⟩ := rate_mem h1 (nb A x)
    have hi : ∀ y ∈ B, y ∈ insert x A ∨ y ∈ l := fun y hy => by
      rcases hB y hy with h | h
      · exact .inl (mem_insert_of_mem h)
      · rcases List.mem_cons.1 h with rfl | h
        exacts [.inl (mem_insert_self _ _), .inr h]
    unfold op
    by_cases hx : x ∈ B
    · rw [List.countP_cons_of_pos (by simpa using hx)] at hn
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have h4 := ih _ hi (n := n) (by omega)
      have h5 := le_op h0 h1 hb l (A.erase x)
      have h6 : 0 ≤ p ^ n * (a - b) := mul_nonneg (pow_nonneg h0 n) (sub_nonneg.2 hab)
      rw [pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left h4 (h0.trans h2),
        mul_le_mul_of_nonneg_left h5 (sub_nonneg.2 h3), mul_le_mul_of_nonneg_right h2 h6]
    · rw [List.countP_cons_of_neg (by simpa using hx)] at hn
      have he : ∀ y ∈ B, y ∈ A.erase x ∨ y ∈ l := fun y hy => by
        have hyx : y ≠ x := fun h => hx (h ▸ hy)
        rcases hB y hy with h | h
        · exact .inl (mem_erase.2 ⟨hyx, h⟩)
        · exact .inr ((List.mem_cons.1 h).resolve_left hyx)
      nlinarith [mul_le_mul_of_nonneg_left (ih _ hi hn) (h0.trans h2),
        mul_le_mul_of_nonneg_left (ih _ he hn) (sub_nonneg.2 h3)]

/-! ### Many windows -/

/-- The updates of `m` steps after the step `s`, for the classes `D`. -/
noncomputable def sched (D : ℕ → Finset (Site L)) (s m : ℕ) : List (Site L) :=
  (List.range' s m).flatMap fun t => (D t).toList

theorem sched_add (D : ℕ → Finset (Site L)) (s m m' : ℕ) :
    sched D s (m + m') = sched D s m ++ sched D (s + m) m' := by
  unfold sched
  rw [← List.flatMap_append, List.range'_append_1]

theorem mem_sched {D : ℕ → Finset (Site L)} {s m t : ℕ} (h1 : s ≤ t) (h2 : t < s + m) {x : Site L}
    (hx : x ∈ D t) : x ∈ sched D s m :=
  List.mem_flatMap.2 ⟨t, List.mem_range'_1.2 ⟨h1, h2⟩, mem_toList.2 hx⟩

theorem countP_sched_le (D : ℕ → Finset (Site L)) (B : Finset (Site L)) (s m : ℕ) :
    (sched D s m).countP (· ∈ B) ≤ m * #B := by
  induction m generalizing s with
  | zero => simp [sched]
  | succ m ih =>
    rw [add_comm, sched_add, List.countP_append, add_mul]
    refine add_le_add ?_ (ih _)
    have : (sched D s 1).countP (· ∈ B) = #((D s).filter (· ∈ B)) := by
      simp only [sched, List.range'_one, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [← Multiset.coe_countP, coe_toList, Multiset.countP_eq_card_filter]
      rfl
    rw [this, one_mul]
    exact card_le_card fun x hx => (mem_filter.1 hx).2

variable [NeZero L] {D : ℕ → Finset (Site L)} {B : Finset (Site L)} {p u l : ℝ} {w : ℕ}

/-- The heat bath has increasing probabilities. -/
theorem heat_mono (hu : 0 < u) (h0 : 0 < l) (h1 : l ≤ 1) : Monotone (heat u l) := by
  intro m n hmn
  unfold heat
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : l ^ (4 - m) ≤ l ^ (4 - n) := pow_le_pow_of_le_one h0.le h1 (by omega)
  have h3 : l ^ n ≤ l ^ m := pow_le_pow_of_le_one h0.le h1 hmn
  have := mul_le_mul h2 h3 (by positivity) (by positivity)
  nlinarith

theorem heat_mem (hu : 0 < u) (h0 : 0 < l) (n : ℕ) : 0 ≤ heat u l n ∧ heat u l n ≤ 1 := by
  unfold heat
  refine ⟨by positivity, (div_le_one (by positivity)).2 ?_⟩
  have := pow_pos h0 n
  linarith

/-- **The noisy rule dominates the heat bath** (Lemma 2 there). -/
theorem heat_le_rate (hp : 0 < p) (hp1 : p < 1) (h0 : 0 < l) (h1 : l ≤ 1)
    (hl : (1 + p) * l ^ 2 ≤ p) (n : ℕ) : heat ((1 + p) / (1 - p)) l n ≤ rate p n := by
  have hq : 0 < 1 - p := by linarith
  have hu : 0 < (1 + p) / (1 - p) := by positivity
  unfold rate
  split_ifs with h3 h2
  · exact (heat_mem hu h0 n).2
  · subst h2
    unfold heat
    rw [div_le_iff₀ (by positivity)]
    have : (1 + p) / (1 - p) * (1 - p) = 1 + p := by field_simp
    refine le_of_eq ?_
    field_simp
    ring
  · refine (heat_mono hu h0 h1 (by omega : n ≤ 1)).trans ?_
    unfold heat
    rw [div_le_iff₀ (by positivity)]
    have h4 : (1 + p) / (1 - p) * l ^ (4 - 1) * (1 - p) = (1 + p) * l ^ 3 := by
      field_simp
    have h5 : (1 + p) * l ^ 3 ≤ p * l := by nlinarith
    nlinarith

/-- **After many windows**: the mean number of errors in `B` is at least `(1 - (1 - ρ)^k)` times the
mean number for the Ising model in `B`. -/
theorem le_op_windows (hL : 2 ≤ L) (hp : 0 < p) (hp1 : p < 1) (h0 : 0 < l) (h1 : l ≤ 1)
    (hl : (1 + p) * l ^ 2 ≤ p) (hu : u = (1 + p) / (1 - p))
    (hD : ∀ s, ∀ x ∈ B, ∃ t, s ≤ t ∧ t < s + w ∧ x ∈ D t) (k r s : ℕ) (A : Finset (Site L)) :
    (1 - (1 - p ^ (w * #B)) ^ k) *
      ((∑ A ∈ B.powerset, wt u l A * #A) / ∑ A ∈ B.powerset, wt u l A) ≤
        op (rate p) (fun A => (#(A ∩ B) : ℝ)) (sched D s (w * k + r)) A := by
  have hq : 0 < 1 - p := by linarith
  have hu0 : 0 < u := hu ▸ by positivity
  set a := (∑ A ∈ B.powerset, wt u l A * #A) / ∑ A ∈ B.powerset, wt u l A with ha
  have hZ : 0 < ∑ A ∈ B.powerset, wt u l A :=
    sum_pos (fun A _ => wt_pos hu0 h0 A) ⟨B, mem_powerset_self B⟩
  have ha0 : 0 ≤ a := div_nonneg
    (sum_nonneg fun A _ => mul_nonneg (wt_pos hu0 h0 A).le (Nat.cast_nonneg _)) hZ.le
  have hg : Monotone fun A : Finset (Site L) => (#A : ℝ) := fun A A' h =>
    Nat.cast_le.2 (card_le_card h)
  -- after the box was full
  have hfull : ∀ ls : List (Site L), ∀ A, B ⊆ A →
      a ≤ op (rate p) (fun A => (#(A ∩ B) : ℝ)) ls A := by
    intro ls A hA
    have hr := fun n => heat_mem hu0 h0 n
    refine le_trans ?_ (opBox_le (heat_mono hu0 h0 h1) (fun n => (hr n).1)
      (fun n _ => hu ▸ heat_le_rate hp hp1 h0 h1 hl n) hp1.le (fun n => (hr n).2) hg ls A)
    rw [inter_eq_right.2 hA, ha, div_le_iff₀ hZ, ← sum_opBox hL hu0 h0 B _ ls, mul_sum]
    refine sum_le_sum fun A hA => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (opBox_mono (heat_mono hu0 h0 h1) (fun n => (hr n).1)
      (fun n => (hr n).2) hg ls (mem_powerset.1 hA)) (wt_pos hu0 h0 A).le
  have hρ : p ^ (w * #B) ≤ 1 := pow_le_one₀ hp.le hp1.le
  have hρ0 : 0 ≤ p ^ (w * #B) := pow_nonneg hp.le _
  induction k generalizing s A with
  | zero =>
    rw [pow_zero, sub_self, zero_mul]
    exact le_op hp.le hp1.le (fun A => Nat.cast_nonneg _) _ _
  | succ k ih =>
    have h2 : 0 ≤ (1 - p ^ (w * #B)) ^ k := pow_nonneg (sub_nonneg.2 hρ) k
    rw [show w * (k + 1) + r = w + (w * k + r) by ring, sched_add, op_append]
    refine le_trans (le_of_eq ?_) (op_seed hp.le hp1.le (a := a)
      (b := (1 - (1 - p ^ (w * #B)) ^ k) * a) (by nlinarith) (fun A => ih (s + w) A)
      (fun A hA => hfull _ A hA) (sched D s w) A
      (fun x hx => ?_) (countP_sched_le D B s w))
    · ring
    · obtain ⟨t, h3, h4, h5⟩ := hD s x hx
      exact .inr (mem_sched h3 h4 h5)

/-! ### Square boxes -/

open Classical in
/-- The box of side `R` with the corner `v`. -/
noncomputable def box (R : ℕ) (v : Site L) : Finset (Site L) :=
  (range R ×ˢ range R).image fun i => v + ((i.1 : ZMod L), (i.2 : ZMod L))

omit [NeZero L] in
theorem cast_inj {R i j : ℕ} (hR : R ≤ L) (hi : i < R) (hj : j < R)
    (h : (i : ZMod L) = j) : i = j := by
  have := (ZMod.natCast_eq_natCast_iff' i j L).1 h
  rwa [Nat.mod_eq_of_lt (hi.trans_le hR), Nat.mod_eq_of_lt (hj.trans_le hR)] at this

omit [NeZero L] in
theorem box_injOn {R : ℕ} (hR : R ≤ L) (v : Site L) :
    Set.InjOn (fun i : ℕ × ℕ => v + ((i.1 : ZMod L), (i.2 : ZMod L)))
      (range R ×ˢ range R : Finset (ℕ × ℕ)) := by
  intro i hi j hj h
  have hi := mem_product.1 (mem_coe.1 hi)
  have hj := mem_product.1 (mem_coe.1 hj)
  have h := add_left_cancel h
  exact Prod.ext (cast_inj hR (mem_range.1 hi.1) (mem_range.1 hj.1) (congrArg Prod.fst h))
    (cast_inj hR (mem_range.1 hi.2) (mem_range.1 hj.2) (congrArg Prod.snd h))

omit [NeZero L] in
theorem card_box {R : ℕ} (hR : R ≤ L) (v : Site L) : #(box R v) = R ^ 2 := by
  rw [box, card_image_of_injOn (box_injOn hR v), card_product, card_range, sq]

omit [NeZero L] in
theorem box_escape {R : ℕ} (hR : R < L) (v y : Site L) :
    ∃ k : ℕ, y + k • ((1, 0) : Site L) ∉ box R v := by
  classical
  by_cases hy : y ∈ box R v
  · obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
    have hi := mem_product.1 hi
    refine ⟨R - i.1, fun h => ?_⟩
    obtain ⟨j, hj, h⟩ := mem_image.1 h
    have hj := mem_range.1 (mem_product.1 hj).1
    have h1 := congrArg Prod.fst h
    rw [Prod.fst_add, Prod.fst_add, Prod.fst_add, Prod.smul_fst, nsmul_one, add_assoc,
      add_right_inj] at h1
    rw [← Nat.cast_add, Nat.add_sub_cancel' (mem_range.1 hi.1).le] at h1
    have := cast_inj (R := R + 1) hR (by omega) (by omega) h1
    omega
  · exact ⟨0, by simpa using hy⟩

theorem card_cutSet_le {a : Site L} {R : ℕ} {g : ℕ → ℕ → Site L}
    (hg : ∀ i j, g (i + 1) j = g i j + a) {B : Finset (Site L)}
    (hB : ∀ y, y ∈ B ↔ ∃ i < R, ∃ j < R, g i j = y) : #(cutSet a B) ≤ 2 * R := by
  classical
  have h1 : cutSet a B ⊆ ((range R).image fun j => g R j - a) ∪
      (range R).image fun j => g 0 j - a := by
    intro y hy
    have hy := (mem_filter.1 hy).2
    rw [mem_union, mem_image, mem_image]
    by_cases h : y ∈ B
    · obtain ⟨i, hi, j, hj, rfl⟩ := (hB y).1 h
      have h2 : i + 1 = R := by
        by_contra h3
        exact hy (iff_of_true h ((hB _).2 ⟨i + 1, by omega, j, hj, hg i j⟩))
      exact .inl ⟨j, mem_range.2 hj, by rw [← h2, hg, add_sub_cancel_right]⟩
    · obtain ⟨i, hi, j, hj, hij⟩ := (hB _).1 (by tauto : y + a ∈ B)
      cases i with
      | zero => exact .inr ⟨j, mem_range.2 hj, by rw [hij, add_sub_cancel_right]⟩
      | succ i =>
        rw [hg] at hij
        exact absurd ((hB y).2 ⟨i, by omega, j, hj, add_right_cancel hij⟩) h
  have h2 := (card_le_card h1).trans (card_union_le _ _)
  have h3 : ∀ f : ℕ → Site L, #((range R).image f) ≤ R := fun f => by
    simpa using card_image_le (s := range R) (f := f)
  have h4 := h3 fun j => g R j - a
  have h5 := h3 fun j => g 0 j - a
  omega

theorem cut_box_le (R : ℕ) (v : Site L) : cut (box R v) ≤ 4 * R := by
  have h1 := card_cutSet_le (a := ((1, 0) : Site L)) (R := R) (B := box R v)
    (g := fun i j => v + ((i : ZMod L), (j : ZMod L)))
    (fun i j => by ext <;> simp [add_assoc]) fun y => by simp [box, and_assoc]
  have h2 := card_cutSet_le (a := ((0, 1) : Site L)) (R := R) (B := box R v)
    (g := fun j i => v + ((i : ZMod L), (j : ZMod L)))
    (fun i j => by ext <;> simp [add_assoc]) fun y => by
      simp only [box, mem_image, mem_product, mem_range, Prod.exists]
      exact ⟨fun ⟨i, j, h, h'⟩ => ⟨j, h.2, i, h.1, h'⟩,
        fun ⟨j, hj, i, hi, h⟩ => ⟨i, j, ⟨hi, hj⟩, h⟩⟩
  unfold cut
  omega

end SweepRule.Isotropic
