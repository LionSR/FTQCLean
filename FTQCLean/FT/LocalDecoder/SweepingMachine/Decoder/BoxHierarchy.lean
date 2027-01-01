/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.FaultPaths.SignedNoise
import FTQCLean.FT.LocalDecoder.SweepingMachine.Decoder.PlaneMemory

/-!
# Faults without bad boxes are hierarchical

The space-time of the toric code is divided into boxes of side `R^k`, `R = 128^20`, and a box is bad
if it contains two bad boxes of the level before (`SignedNoise.IsBad`). In contrast to the chunks of
`PlaneMemory.lean`, boxes of the same level are disjoint, so that this notion works for general
local noise.

* `rest`: the points that remain if isolated groups of points are removed level by level.
* `hierarchy_rest`: they form the hierarchy that the sweeping machine needs, if none remains.
* `rest_near`: **a point that remains after `20 k` levels is near a bad box of level `k`.** In every
  one of the `20` levels between, a remaining point has another remaining point at a distance of
  the scale of this level. This gives `19` different bad boxes nearby. They lie in at most `18`
  boxes of the next level, so that two of them lie in the same one.
-/

open Finset SignedNoise

namespace LocalDecoder.Sweep

variable {L : ℕ}

/-- The ratio of the sides of the boxes. -/
abbrev boxRatio : ℕ := 128 ^ 20

/-- The box of the next level. -/
def boxUp (b : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (b.1 / boxRatio, b.2.1 / boxRatio, b.2.2 / boxRatio)

/-- The box of level `0` of a point. -/
def boxOf (p : Pt₂ L) : ℕ × ℕ × ℕ := (p.1, p.2.1.val, p.2.2.val)

theorem boxUp_iterate (k : ℕ) (b : ℕ × ℕ × ℕ) :
    boxUp^[k] b = (b.1 / boxRatio ^ k, b.2.1 / boxRatio ^ k, b.2.2 / boxRatio ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, boxUp]
    simp only [Nat.div_div_eq_div_mul, pow_succ]

/-- At most `R³` boxes lie in a box of the next level. -/
theorem card_boxUp_le (b : ℕ × ℕ × ℕ) :
    ∃ B : Finset (ℕ × ℕ × ℕ), #B ≤ boxRatio ^ 3 ∧ ∀ c, boxUp c = b → c ∈ B := by
  refine ⟨(range boxRatio ×ˢ range boxRatio ×ˢ range boxRatio).image fun a =>
    (boxRatio * b.1 + a.1, boxRatio * b.2.1 + a.2.1, boxRatio * b.2.2 + a.2.2), ?_, ?_⟩
  · refine card_image_le.trans (le_of_eq ?_)
    rw [card_product, card_product, card_range]
    generalize boxRatio = r
    ring
  · rintro ⟨c1, c2, c3⟩ rfl
    have h : 0 < boxRatio := by positivity
    unfold boxUp
    generalize boxRatio = boxRatio at h ⊢
    refine mem_image.2 ⟨(c1 % boxRatio, c2 % boxRatio, c3 % boxRatio), ?_, ?_⟩
    · simp only [mem_product, mem_range]
      exact ⟨Nat.mod_lt _ h, Nat.mod_lt _ h, Nat.mod_lt _ h⟩
    · simp only [Nat.div_add_mod]

/-! ### Removing isolated points -/

open Classical in
/-- The points that remain after `j` levels: at the level `j` a point is removed if no remaining
point has a distance between `64 · 128^j` and `4032 · 128^j` from it. -/
noncomputable def rest (E : Finset (Pt₂ L)) : ℕ → Finset (Pt₂ L)
  | 0 => E
  | j + 1 => (rest E j).filter fun u => ∃ v ∈ rest E j, Nr₂ (4032 * 128 ^ j) u v ∧
      ¬ Nr₂ (64 * 128 ^ j) u v

theorem mem_rest_succ {E : Finset (Pt₂ L)} {j : ℕ} {u : Pt₂ L} : u ∈ rest E (j + 1) ↔
    u ∈ rest E j ∧ ∃ v ∈ rest E j, Nr₂ (4032 * 128 ^ j) u v ∧ ¬ Nr₂ (64 * 128 ^ j) u v := by
  classical
  exact mem_filter

theorem rest_anti (E : Finset (Pt₂ L)) : Antitone (rest E) :=
  antitone_nat_of_succ_le fun _ _ hu => (mem_rest_succ.1 hu).1

/-- If no point remains, the points form a hierarchy. -/
theorem hierarchy_rest {E : Finset (Pt₂ L)} {m : ℕ} (h : rest E (m + 1) = ∅) :
    Hierarchy₂ (rest E) m where
  isolated k _ u hu hu' v hv huv := by
    by_contra hno
    exact hu' (mem_rest_succ.2 ⟨hu, v, hv, huv, hno⟩)
  sub k _ := rest_anti E (Nat.le_succ k)
  final := h

/-! ### Boxes near a point -/

theorem div_mem_of_le {M lo hi x : ℕ} (hM : 0 < M) (h : hi < lo + M) (h1 : lo ≤ x) (h2 : x ≤ hi) :
    x / M = lo / M ∨ x / M = hi / M := by
  have h3 := Nat.div_le_div_right (c := M) h1
  have h4 := Nat.div_le_div_right (c := M) h2
  have h5 : hi / M ≤ lo / M + 1 := by
    rw [← Nat.add_div_right _ hM]
    exact Nat.div_le_div_right h.le
  omega

/-- The points near `a` on the ring lie in at most three intervals of length `M`. -/
theorem card_cyclic_le [NeZero L] {M ρ : ℕ} (hM : 2 * ρ < M) (hL : M ≤ L) (a : ZMod L) :
    ∃ B : Finset ℕ, #B ≤ 3 ∧ ∀ b : ZMod L, (∃ k : ℤ, |k| ≤ ρ ∧ b = a + (k : ZMod L)) →
      b.val / M ∈ B := by
  have ha := ZMod.val_lt a
  have hval : ∀ b : ZMod L, (∃ k : ℤ, |k| ≤ ρ ∧ b = a + (k : ZMod L)) →
      ∃ k : ℤ, |k| ≤ ρ ∧ ((b.val : ℤ) = a.val + k ∨ (b.val : ℤ) = a.val + k - L ∨
        (b.val : ℤ) = a.val + k + L) := by
    rintro b ⟨k, hk, rfl⟩
    refine ⟨k, hk, ?_⟩
    have hb := ZMod.val_lt (a + (k : ZMod L))
    have h1 : (((a + (k : ZMod L)).val : ℤ) : ZMod L) = ((a.val + k : ℤ) : ZMod L) := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h1
    obtain ⟨c, hc⟩ := h1
    rw [abs_le] at hk
    have hc1 : c < 2 := by
      by_contra hno
      have : (L : ℤ) * 2 ≤ L * c := mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    have hc2 : -2 < c := by
      by_contra hno
      have : (L : ℤ) * c ≤ L * (-2) := mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    have hc3 : c = -1 ∨ c = 0 ∨ c = 1 := by omega
    rcases hc3 with rfl | rfl | rfl <;> omega
  have hM0 : 0 < M := by omega
  by_cases h1 : a.val < ρ
  · refine ⟨{0, (L - ρ) / M, (L - 1) / M}, card_le_three, fun b hb => ?_⟩
    obtain ⟨k, hk, h2⟩ := hval b hb
    rw [abs_le] at hk
    have hb' := ZMod.val_lt b
    by_cases h3 : b.val < M
    · simp [Nat.div_eq_of_lt h3]
    · rcases div_mem_of_le hM0 (show L - 1 < L - ρ + M by omega) (show L - ρ ≤ b.val by omega)
        (by omega) with h | h <;> simp [h]
  · by_cases h2 : L ≤ a.val + ρ
    · refine ⟨{0, (a.val - ρ) / M, (L - 1) / M}, card_le_three, fun b hb => ?_⟩
      obtain ⟨k, hk, h3⟩ := hval b hb
      rw [abs_le] at hk
      have hb' := ZMod.val_lt b
      by_cases h4 : b.val < M
      · simp [Nat.div_eq_of_lt h4]
      · rcases div_mem_of_le hM0 (show L - 1 < a.val - ρ + M by omega)
          (show a.val - ρ ≤ b.val by omega) (by omega) with h | h <;> simp [h]
    · refine ⟨{(a.val - ρ) / M, (a.val + ρ) / M}, card_le_two.trans (by norm_num), fun b hb => ?_⟩
      obtain ⟨k, hk, h3⟩ := hval b hb
      rw [abs_le] at hk
      have hb' := ZMod.val_lt b
      rcases div_mem_of_le hM0 (show a.val + ρ < a.val - ρ + M by omega)
          (show a.val - ρ ≤ b.val by omega) (by omega) with h | h <;> simp [h]

/-- The points near `u` lie in at most `18` boxes of side `M`. -/
theorem card_near_boxes_le [NeZero L] {M ρ : ℕ} (hM : 2 * ρ < M) (hL : M ≤ L) (u : Pt₂ L) :
    ∃ B : Finset (ℕ × ℕ × ℕ), #B ≤ 18 ∧ ∀ q : Pt₂ L, Nr₂ ρ u q →
      (q.1 / M, q.2.1.val / M, q.2.2.val / M) ∈ B := by
  obtain ⟨B1, h1, h1'⟩ := card_cyclic_le hM hL u.2.1
  obtain ⟨B2, h2, h2'⟩ := card_cyclic_le hM hL u.2.2
  refine ⟨{(u.1 - ρ) / M, (u.1 + ρ) / M} ×ˢ B1 ×ˢ B2, ?_, fun q hq => ?_⟩
  · rw [card_product, card_product]
    calc _ ≤ 2 * (3 * 3) := Nat.mul_le_mul card_le_two (Nat.mul_le_mul h1 h2)
      _ = 18 := rfl
  · obtain ⟨h3, h4, h5, h6⟩ := hq
    refine mem_product.2 ⟨?_, mem_product.2 ⟨h1' _ h5, h2' _ h6⟩⟩
    rcases div_mem_of_le (show 0 < M by omega) (show u.1 + ρ < u.1 - ρ + M by omega)
      (show u.1 - ρ ≤ q.1 by omega) h4 with h | h <;> simp [h]

/-- Points in the same box are near. -/
theorem nr₂_of_box_eq [NeZero L] {M : ℕ} (hM : 0 < M) {p q : Pt₂ L} (h1 : p.1 / M = q.1 / M)
    (h2 : p.2.1.val / M = q.2.1.val / M) (h3 : p.2.2.val / M = q.2.2.val / M) : Nr₂ M p q := by
  have key : ∀ a b : ℕ, a / M = b / M → a ≤ b + M ∧ b ≤ a + M := by
    intro a b h
    have ha := Nat.div_add_mod a M
    have hb := Nat.div_add_mod b M
    have ha' := Nat.mod_lt a hM
    have hb' := Nat.mod_lt b hM
    rw [h] at ha
    omega
  have cyc : ∀ a b : ZMod L, a.val / M = b.val / M →
      ∃ k : ℤ, |k| ≤ M ∧ b = a + (k : ZMod L) := by
    intro a b h
    obtain ⟨h4, h5⟩ := key _ _ h
    refine ⟨(b.val : ℤ) - a.val, abs_le.2 ⟨by omega, by omega⟩, ?_⟩
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    ring
  exact ⟨(key _ _ h1).1, (key _ _ h1).2, cyc _ _ h2, cyc _ _ h3⟩

/-! ### Bad boxes -/

variable {Loc : Type*}

/-- **A point that remains after `20 k` levels is near a bad box of level `k`.** -/
theorem rest_near [NeZero L] {E : Finset (Pt₂ L)} {Φ : Finset Loc} {pos : Loc → Pt₂ L}
    (hE : ∀ p ∈ E, ∃ l ∈ Φ, Nr₂ 128 p (pos l)) (k : ℕ) (hL : boxRatio ^ k ≤ L) :
    ∀ u ∈ rest E (20 * k), ∃ q : Pt₂ L, Nr₂ (128 * boxRatio ^ k) u q ∧
      IsBad (fun l => boxOf (pos l)) boxUp k (boxUp^[k] (boxOf q)) Φ := by
  induction k with
  | zero =>
    intro u hu
    obtain ⟨l, hl, h⟩ := hE u hu
    exact ⟨pos l, by simpa using h, l, hl, rfl⟩
  | succ k ih =>
    intro u hu
    set r := boxRatio ^ k with hr
    have hr1 : boxRatio ^ (k + 1) = 128 ^ 18 * 16384 * r := by
      rw [pow_succ, ← hr, mul_comm]
      congr 1
    have hr0 : 0 < r := by positivity
    have ih' := ih (le_trans (Nat.pow_le_pow_right (by positivity) (Nat.le_succ k)) hL)
    have hs : ∀ i, 128 ^ (20 * k + i) = 128 ^ i * r := fun i => by
      rw [hr, pow_add, ← pow_mul, mul_comm]
    -- in every level there is a remaining point at the scale of the level
    have hv : ∀ i : Fin 19, ∃ q : Pt₂ L, ∃ v : Pt₂ L, Nr₂ (4032 * (128 ^ (i : ℕ) * r)) u v ∧
        ¬ Nr₂ (64 * (128 ^ (i : ℕ) * r)) u v ∧ Nr₂ (128 * r) v q ∧
        IsBad (fun l => boxOf (pos l)) boxUp k (boxUp^[k] (boxOf q)) Φ := by
      intro i
      have h1 : u ∈ rest E (20 * k + i + 1) := rest_anti E (by have := i.isLt; omega) hu
      obtain ⟨-, v, hv, h2, h3⟩ := mem_rest_succ.1 h1
      rw [hs] at h2 h3
      obtain ⟨q, h4, h5⟩ := ih' v (rest_anti E (Nat.le_add_right _ _) hv)
      exact ⟨q, v, h2, h3, h4, h5⟩
    choose q v h1 h2 h3 h4 using hv
    -- the bad boxes are different
    have hne : ∀ i j : Fin 19, i < j → boxUp^[k] (boxOf (q i)) ≠ boxUp^[k] (boxOf (q j)) := by
      intro i j hij heq
      rw [boxUp_iterate, boxUp_iterate] at heq
      obtain ⟨e1, e2⟩ := Prod.mk.inj heq
      obtain ⟨e2, e3⟩ := Prod.mk.inj e2
      have h5 : Nr₂ r (q i) (q j) := nr₂_of_box_eq hr0 e1 e2 e3
      refine h2 j (((((h1 i).trans (h3 i)).trans h5).trans (h3 j).symm).mono ?_)
      have h6 : 128 ^ (i : ℕ) * r * 128 ≤ 128 ^ (j : ℕ) * r := by
        have : 128 ^ ((i : ℕ) + 1) ≤ 128 ^ (j : ℕ) := Nat.pow_le_pow_right (by norm_num) hij
        calc _ = 128 ^ ((i : ℕ) + 1) * r := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ this
      have h7 : r ≤ 128 ^ (i : ℕ) * r := Nat.le_mul_of_pos_left _ (by positivity)
      omega
    -- they lie in few boxes of the next level
    have hnear : ∀ i, Nr₂ (4160 * (128 ^ 18 * r)) u (q i) := fun i => by
      refine ((h1 i).trans (h3 i)).mono ?_
      have h6 : 128 ^ (i : ℕ) * r ≤ 128 ^ 18 * r :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by have := i.isLt; omega))
      have h7 : r ≤ 128 ^ 18 * r := Nat.le_mul_of_pos_left _ (by positivity)
      omega
    obtain ⟨B, hB, hB'⟩ := card_near_boxes_le (M := boxRatio ^ (k + 1))
      (ρ := 4160 * (128 ^ 18 * r)) (by
        rw [hr1]
        have : 0 < 128 ^ 18 * r := by positivity
        calc 2 * (4160 * (128 ^ 18 * r)) < 16384 * (128 ^ 18 * r) := by omega
          _ = _ := by ring) hL u
    obtain ⟨i, -, j, -, hij, h5⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (s := (univ : Finset (Fin 19))) (t := B)
      (f := fun i => boxUp^[k + 1] (boxOf (q i)))
      (by rw [card_univ, Fintype.card_fin]; omega) fun i _ => by
        change boxUp^[k + 1] (boxOf (q i)) ∈ _
        rw [boxUp_iterate]
        exact hB' _ (hnear i)
    refine ⟨q i, (hnear i).mono ?_, boxUp^[k] (boxOf (q i)), boxUp^[k] (boxOf (q j)), ?_, ?_, ?_,
      h4 i, h4 j⟩
    · rw [hr1]
      calc 4160 * (128 ^ 18 * r) ≤ 128 * 16384 * (128 ^ 18 * r) :=
            Nat.mul_le_mul_right _ (by norm_num)
        _ = _ := by ring
    · rcases lt_or_gt_of_ne hij with h | h
      · exact hne i j h
      · exact (hne j i h).symm
    · exact (Function.iterate_succ_apply' _ _ _).symm
    · exact (Function.iterate_succ_apply' _ _ _).symm.trans h5.symm

/-- **Without bad boxes of level `K` the faults are hierarchical.** -/
theorem hierarchy_of_no_bad [NeZero L] {E : Finset (Pt₂ L)} {Φ : Finset Loc} {pos : Loc → Pt₂ L}
    (hE : ∀ p ∈ E, ∃ l ∈ Φ, Nr₂ 128 p (pos l)) {K m : ℕ} (hL : boxRatio ^ K ≤ L)
    (hm : m + 1 = 20 * K) (h : ∀ b, ¬ IsBad (fun l => boxOf (pos l)) boxUp K b Φ) :
    Hierarchy₂ (rest E) m := by
  refine hierarchy_rest (eq_empty_of_forall_notMem fun u hu => ?_)
  rw [hm] at hu
  obtain ⟨q, -, h1⟩ := rest_near hE K hL u hu
  exact h _ h1

end LocalDecoder.Sweep
