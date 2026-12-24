/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.TowerCode

/-!
# The letter of a computational word of a concatenated code

If the words of different letters of a code differ in at least two sites, then the words of the
concatenated code differ in many sites. A computational word near a code word therefore determines
its letter. A decoding channel can be refined so that its output is always the reported letter.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D F S X Y Z : Ports} {G H : Alphabet Q} {k q r t : ℕ}

/-! ### Distance between the words of different letters -/

/-- The words in the columns `a` and `b` of `M` differ in at least `e` sites for every site where
`a` and `b` differ. -/
def Separates (M : Act Q F A) (e : ℕ) : Prop :=
  ∀ x y a b, M x a ≠ 0 → M y b ≠ 0 → e * hammingDist a b ≤ hammingDist x y

theorem Separates.one : Separates (1 : Act Q A A) 1 := by
  intro x y a b hx hy
  obtain rfl : x = a := by_contra fun h => hx (Matrix.one_apply_ne h)
  obtain rfl : y = b := by_contra fun h => hy (Matrix.one_apply_ne h)
  rw [Nat.one_mul]

theorem Separates.mul {M : Act Q F B} {N : Act Q B A} {d e : ℕ} (hm : Separates M d)
    (hn : Separates N e) : Separates (M * N) (d * e) := by
  intro x y a b hx hy
  rw [Matrix.mul_apply] at hx hy
  obtain ⟨u, _, hu⟩ := exists_ne_zero_of_sum_ne_zero hx
  obtain ⟨v, _, hv⟩ := exists_ne_zero_of_sum_ne_zero hy
  have h₁ := hm x y u v (left_ne_zero_of_mul hu) (left_ne_zero_of_mul hv)
  have h₂ := hn u v a b (right_ne_zero_of_mul hu) (right_ne_zero_of_mul hv)
  rw [Nat.mul_assoc]
  exact (Nat.mul_le_mul_left d h₂).trans h₁

theorem hamming_sum (x y : Wire A Q) : hammingDist x y = ∑ i, if x i ≠ y i then 1 else 0 :=
  card_filter _ _

theorem hamming_grid (x y : Wire (grid A S) Q) :
    hammingDist x y = ∑ a, hammingDist (fun s => x (a, s)) fun s => y (a, s) := by
  rw [hamming_sum]
  simp only [hamming_sum]
  exact Fintype.sum_prod_type fun z : A × S => if x z ≠ y z then 1 else 0

theorem hamming_lone (a b : Wire one Q) : hammingDist a b = if a () ≠ b () then 1 else 0 := by
  rw [hamming_sum]
  exact Fintype.sum_unique (ι := Unit) fun i => if a i ≠ b i then 1 else 0

namespace ComputationCode

variable {c : Code Q S} {e : ℕ}

theorem separates_columns (h : Separates c.embed e) (A : Ports) : Separates (c.columns A) e := by
  intro x y a b hx hy
  have hx' := prod_ne_zero_iff.mp hx
  have hy' := prod_ne_zero_iff.mp hy
  rw [hamming_grid, hamming_sum, Finset.mul_sum]
  refine sum_le_sum fun i hi => ?_
  have := h _ _ (fun _ => a i) (fun _ => b i) (hx' i hi) (hy' i hi)
  rwa [hamming_lone] at this

theorem separates_deep (h : Separates c.embed e) (r : ℕ) (A : Ports) :
    Separates (c.deep r A) (e ^ r) := by
  induction r generalizing A with
  | zero => exact Separates.one
  | succ r ih => exact (pow_succ e r).symm ▸ (ih (grid A S)).mul (separates_columns h A)

theorem separates_tower (h : Separates c.embed e) (t r : ℕ) :
    Separates (c.tower t r).embed (e ^ t * e ^ (r + 1)) :=
  (separates_deep h t (block S r)).mul (separates_deep h (r + 1) one)

/-! ### The letter reported by a word -/

open _root_.Classical in
/-- A letter whose words contain one near `x`, if there is one. -/
def nearLetter (c : Code Q S) (o : Q) (q : ℕ) (x : Wire S Q) : Q :=
  if h : ∃ a y, hammingDist x y ≤ q ∧ c.embed y (fun _ => a) ≠ 0 then h.choose else o

theorem nearLetter_eq (h : Separates c.embed e) (he : 2 * q < e) (o : Q) {x y : Wire S Q} {a : Q}
    (hd : hammingDist x y ≤ q) (hy : c.embed y (fun _ => a) ≠ 0) : nearLetter c o q x = a := by
  have hs : ∃ a y, hammingDist x y ≤ q ∧ c.embed y (fun _ => a) ≠ 0 := ⟨a, y, hd, hy⟩
  rw [nearLetter, dite_eq_left hs]
  obtain ⟨z, hz, hn⟩ := hs.choose_spec
  by_contra hne
  have h₁ := h _ _ _ _ hn hy
  rw [hamming_lone, ite_eq_left hne, Nat.mul_one] at h₁
  have h₂ := hammingDist_triangle z x y
  rw [hammingDist_comm z x] at h₂
  omega

theorem adjacent_dist {x y : Wire S Q} (h : Adjacent x y) : hammingDist x y ≤ 1 := by
  obtain ⟨i, hi⟩ := h
  refine (card_le_card (t := {i}) fun j hj => ?_).trans_eq (card_singleton i)
  exact mem_singleton.mpr (by_contra fun hn => (mem_filter.mp hj).2 (hi j hn))

/-! ### Reading the letter together with the report -/

/-- The channel `K` with the additional condition that its output is the report of the word. The
remaining operators are those that `K` applies when the output and the report differ. -/
def reported (K : KrausFamily (words S Q) Q) (f : words S Q → Q) :
    KrausFamily (words S Q) Q where
  Index := K.Index ⊕ (K.Index × Q × Q)
  op
    | .inl i => Matrix.of fun y x => if f x = y then K.op i y x else 0
    | .inr (i, z, w) => Matrix.of fun y x => if y = z ∧ f x = z ∧ w ≠ z then K.op i w x else 0

variable {K : KrausFamily (words S Q) Q} {f : words S Q → Q}

theorem reported_support (i x y) (h : (reported K f).op i y x ≠ 0) : f x = y := by
  rcases i with i | ⟨i, z, w⟩
  · exact of_not_not fun hn => h (ite_eq_right hn)
  have hh : y = z ∧ f x = z ∧ w ≠ z := of_not_not fun hn => h (ite_eq_right hn)
  exact hh.2.1.trans hh.1.symm

theorem effect_entry {A B : Type} [Fintype B]
    (K : KrausFamily A B) (x y : A) :
    K.effect x y = ∑ i, ∑ z, star (K.op i z x) * K.op i z y := by
  rw [KrausFamily.effect, Matrix.sum_apply]
  rfl

theorem reported_effect (x y : words S Q) :
    (reported K f).effect x y = if f x = f y then K.effect x y else 0 := by
  rw [effect_entry, effect_entry]
  refine (Fintype.sum_sum_type _).trans ?_
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rw [← Finset.sum_add_distrib]
  split_ifs with h
  · refine sum_congr rfl fun i _ => ?_
    simp only [reported, Matrix.of_apply, h]
    have h₁ : ∑ z, star (if f y = z then K.op i z x else 0) * (if f y = z then K.op i z y else 0) =
        star (K.op i (f y) x) * K.op i (f y) y := by
      rw [Fintype.sum_eq_single (f y) fun z hz => by simp [hz.symm]]
      simp
    have h₂ : ∑ z, ∑ w, ∑ u, star (if u = z ∧ f y = z ∧ w ≠ z then K.op i w x else 0) *
        (if u = z ∧ f y = z ∧ w ≠ z then K.op i w y else 0) =
        ∑ w, if w ≠ f y then star (K.op i w x) * K.op i w y else 0 := by
      rw [Fintype.sum_eq_single (f y) fun z hz => sum_eq_zero fun w _ => sum_eq_zero fun u _ => by
        simp [hz.symm]]
      refine sum_congr rfl fun w _ => ?_
      rw [Fintype.sum_eq_single (f y) fun u hu => by simp [hu]]
      by_cases hw : w = f y <;> simp [hw]
    rw [h₁, h₂, ← Finset.sum_filter, Finset.filter_ne']
    exact Finset.add_sum_erase _ (fun z => star (K.op i z x) * K.op i z y) (mem_univ (f y))
  · refine sum_eq_zero fun i _ => ?_
    rw [sum_eq_zero, zero_add]
    · refine sum_eq_zero fun z _ => sum_eq_zero fun w _ => sum_eq_zero fun u _ => ?_
      by_cases hx : f x = z
      · have hy : f y ≠ z := fun hh => h (hx.trans hh.symm)
        simp [reported, hy]
      · simp [reported, hx]
    · intro z _
      by_cases hx : f x = z
      · have hy : f y ≠ z := fun hh => h (hx.trans hh.symm)
        simp [reported, hy]
      · simp [reported, hx]

theorem reported_tp (hk : K.IsTP) : (reported K f).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one] at hk ⊢
  ext x y
  rw [reported_effect, hk]
  refine ite_eq_left_iff.mpr fun h => (Matrix.one_apply_ne fun hh => h ?_).symm
  rw [hh]

theorem reported_reads {L : Set (Mat (words S Q) Q)}
    (hK : ∀ i, ∀ T ∈ L, ∃ z : ℂ, K.op i * T = z • (1 : Mat Q Q))
    (hf : ∀ T ∈ L, ∀ x a, T x a ≠ 0 → f x = a) (i) {T : Mat (words S Q) Q}
    (ht : T ∈ L) : ∃ z : ℂ, (reported K f).op i * T = z • (1 : Mat Q Q) := by
  rcases i with i | ⟨i, z, w⟩
  · obtain ⟨z, hz⟩ := hK i T ht
    refine ⟨z, ?_⟩
    rw [← hz]
    ext y a
    rw [Matrix.mul_apply, Matrix.mul_apply]
    by_cases hy : y = a
    · refine sum_congr rfl fun x _ => ?_
      by_cases h : T x a = 0
      · rw [h, mul_zero, mul_zero]
      change (if f x = y then _ else _) * _ = _
      rw [ite_eq_left ((hf T ht x a h).trans hy.symm)]
    · have h₀ := congrFun (congrFun hz y) a
      rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_ne hy, smul_zero] at h₀
      rw [h₀]
      refine sum_eq_zero fun x _ => ?_
      by_cases h : T x a = 0
      · rw [h, mul_zero]
      change (if f x = y then _ else _) * _ = _
      rw [ite_eq_right fun hh => hy (hh.symm.trans (hf T ht x a h)), zero_mul]
  · refine ⟨0, ?_⟩
    rw [zero_smul]
    ext y a
    rw [Matrix.mul_apply, Matrix.zero_apply]
    by_cases hh : y = z ∧ a = z ∧ w ≠ z
    · obtain ⟨z', hz⟩ := hK i T ht
      have h₀ := congrFun (congrFun hz w) a
      rw [Matrix.mul_apply, Matrix.smul_apply,
        Matrix.one_apply_ne fun h => hh.2.2 (h.trans hh.2.1), smul_zero] at h₀
      rw [← h₀]
      refine sum_congr rfl fun x _ => ?_
      by_cases h : T x a = 0
      · rw [h, mul_zero, mul_zero]
      change (if y = z ∧ f x = z ∧ w ≠ z then _ else _) * _ = _
      rw [ite_eq_left ⟨hh.1, (hf T ht x a h).trans hh.2.1, hh.2.2⟩]
    · refine sum_eq_zero fun x _ => ?_
      by_cases h : T x a = 0
      · rw [h, mul_zero]
      change (if y = z ∧ f x = z ∧ w ≠ z then _ else _) * _ = _
      rw [ite_eq_right fun hg => hh ⟨hg.1, (hf T ht x a h).symm.trans hg.2.1, hg.2.2⟩, zero_mul]

end ComputationCode

end

end FTQCLean.AharonovBenOr.LevelReduction
