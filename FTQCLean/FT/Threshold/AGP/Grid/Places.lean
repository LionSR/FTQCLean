/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Grid.Count
import FTQCLean.FT.Threshold.Postselection.PairsByPlace

/-!
# The count of the malignant pairs of places

This file states what the kernel computation of `FTQCLean.FT.Threshold.AGP.Grid.Count` proves: the
pairs of places whose faults flip a logical value are the counted ones
(`AGP.Grid.malRel_of_D`), no place is paired with itself (`AGP.Grid.not_malRel_self`), and the
polynomial of the total rates of the places over the ordered malignant pairs has the coefficients
`AGP.Grid.table` (`AGP.Grid.sum_malRel_eq`).

The locations of the gadgets are related to the places in
`FTQCLean.FT.Threshold.AGP.Grid.Loads`.

Source: K. M. Svore, D. P. DiVincenzo and B. M. Terhal, arXiv:quant-ph/0604090, Section 4;
P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §8.2.
-/

open Finset

namespace AGP

namespace Grid

/-! ### The masks -/

theorem look_spec {v : ℕ} : ∀ {K R : List ℕ} {b : ℕ}, (look v K R b).1 ≠ 0 →
    ∃ i, i < K.length ∧ K.getD i 0 = v ∧ look v K R b = (2 ^ i * b, R.getD i 0)
  | [], _, _, h => absurd rfl h
  | _ :: _, [], _, h => absurd rfl h
  | k :: K, r :: R, b, h => by
    rw [look] at h ⊢
    cases hb : Nat.beq k v with
    | true =>
      exact ⟨0, by simp, Nat.eq_of_beq_eq_true hb, by simp⟩
    | false =>
      rw [hb] at h
      obtain ⟨i, h1, h2, h3⟩ := look_spec (K := K) (R := R) (b := Nat.mul 2 b) h
      refine ⟨i + 1, by simpa using h1, by simpa using h2, ?_⟩
      have h4 : 2 ^ i * Nat.mul 2 b = 2 ^ (i + 1) * b := by
        change 2 ^ i * (2 * b) = _
        ring
      rw [Bool.cond_false, h3, h4]
      rfl

theorem testBit_mask {K R : List ℕ} {v j : ℕ} : ∀ {l : List ℕ}, v ∈ l →
    ((look v K R 1).1.testBit j = true → (mask K R l).1.testBit j = true) ∧
      ((look v K R 1).2.testBit j = true → (mask K R l).2.testBit j = true)
  | [], h => by simp at h
  | w :: l, h => by
    have hlor : ∀ a b : ℕ, (Nat.lor a b).testBit j = (a.testBit j || b.testBit j) :=
      fun a b => Nat.testBit_or a b j
    simp only [mask, hlor, Bool.or_eq_true]
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨Or.inl, Or.inl⟩
    · exact ⟨fun h1 => Or.inr ((testBit_mask h).1 h1), fun h1 => Or.inr ((testBit_mask h).2 h1)⟩

/-- Two lists with errors that flip a logical value together have masks that meet. -/
theorem exists_testBit_mask {D : ℕ → Bool} {K R l l' : List ℕ}
    (hR : K.map (fun x => MaskCount.rowOf D x K) = R) (hl : found K R l = true)
    (hl' : found K R l' = true) {v w : ℕ} (hv : v ∈ l) (hw : w ∈ l') (hD : D (v ^^^ w) = true) :
    ∃ j, (mask K R l).2.testBit j = true ∧ (mask K R l').1.testBit j = true := by
  have hne : ∀ {l v}, found K R l = true → v ∈ l → (look v K R 1).1 ≠ 0 := fun h hv =>
    Nat.one_le_iff_ne_zero.mp (Nat.le_of_ble_eq_true (List.all_eq_true.mp h _ hv))
  obtain ⟨i, hi, rfl, h1⟩ := look_spec (hne hl hv)
  obtain ⟨j, hj, rfl, h2⟩ := look_spec (hne hl' hw)
  refine ⟨j, (testBit_mask hv).2 ?_, (testBit_mask hw).1 ?_⟩
  · rw [h1, ← hR]
    simp only []
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, MaskCount.testBit_rowOf,
      ← List.getD_eq_getElem _ 0 hi, hD]
    simpa using hj
  · rw [h2, mul_one, Nat.testBit_two_pow_self]

theorem checks_eq : ∀ c : Bool, checks c = true
  | false => checks_one
  | true => checks_two

theorem found_spans (c : Bool) (p : Pic) {l : List ℕ} (h : l ∈ spans c p) :
    found (vals c p) (rows c p) l = true := by
  have h1 := checks_eq c
  simp only [checks, Bool.and_eq_true] at h1
  cases p
  · exact List.all_eq_true.mp h1.1.1.1.1 l h
  · exact List.all_eq_true.mp h1.1.1.1.2 l h

/-! ### The places -/

/-- The number of places of an exRec. -/
def size (c : Bool) : ℕ := if c then 471 else 225

theorem length_spans : ∀ (c : Bool), ∀ p ∈ [Pic.X, Pic.Z], (spans c p).length = size c := by
  decide +kernel

theorem length_kinds : ∀ c : Bool, (kinds c).length = size c ∧ ∀ k ∈ kinds c, k < 6 := by
  decide +kernel

theorem length_places (c : Bool) : (places c).length = size c := by
  rw [places, List.length_zip, List.length_map, List.length_zip, length_spans c .X (by simp),
    length_spans c .Z (by simp), (length_kinds c).1, min_self, min_self]

/-- The kind of the place `i`. -/
def kind (c : Bool) (i : ℕ) : ℕ := (kinds c).getD i 0

theorem kind_lt (c : Bool) (i : ℕ) : kind c i < 6 := by
  by_cases h : i < (kinds c).length
  · rw [kind, List.getD_eq_getElem _ _ h]
    exact (length_kinds c).2 _ (List.getElem_mem h)
  · rw [kind, List.getD_eq_default _ _ (not_lt.mp h)]
    norm_num

/-- **The pairs of places with faults that flip a logical value.** -/
def MalRel (c : Bool) (i j : ℕ) : Prop :=
  Nat.beq (Nat.land ((places c).getD i (0, 0, 0)).2.2 ((places c).getD j (0, 0, 0)).2.1) 0 = false

instance (c : Bool) : DecidableRel (MalRel c) := fun _ _ => inferInstanceAs (Decidable (_ = _))

theorem places_getD {c : Bool} {i : ℕ} (h : i < size c) : (places c).getD i (0, 0, 0) =
    (kind c i, mask2 c ((spans c .X).getD i [], (spans c .Z).getD i [])) := by
  have hX := length_spans c .X (by simp)
  have hZ := length_spans c .Z (by simp)
  have hk := (length_kinds c).1
  rw [List.getD_eq_getElem _ _ (by rwa [length_places])]
  simp only [places, List.getElem_zip, List.getElem_map, kind]
  rw [List.getD_eq_getElem _ _ (by rwa [hk]), List.getD_eq_getElem _ _ (by rwa [hX]),
    List.getD_eq_getElem _ _ (by rwa [hZ])]

theorem lt_size_of_mem {c : Bool} {p : Pic} {i v : ℕ} (h : v ∈ (spans c p).getD i []) :
    i < size c := by
  by_contra hi
  rw [List.getD_eq_default _ _ (by rw [length_spans c p (by cases p <;> simp)]; omega)] at h
  simp at h

/-- **Two places with faults that flip a logical value are counted.** -/
theorem malRel_of_D {c : Bool} {p : Pic} {i j v w : ℕ} (hv : v ∈ (spans c p).getD i [])
    (hw : w ∈ (spans c p).getD j []) (hD : D c p (v ^^^ w) = true) : MalRel c i j := by
  have hi := lt_size_of_mem hv
  have hj := lt_size_of_mem hw
  have hm : ∀ {i}, i < size c → (spans c p).getD i [] ∈ spans c p := fun {i} hi => by
    rw [List.getD_eq_getElem _ _ (by rwa [length_spans c p (by cases p <;> simp)])]
    exact List.getElem_mem _
  obtain ⟨b, h1, h2⟩ := exists_testBit_mask (rows_eq c p) (found_spans c p (hm hi))
    (found_spans c p (hm hj)) hv hw hD
  have hlor : ∀ a b i : ℕ, (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) :=
    Nat.testBit_or
  have hshl : ∀ a : ℕ, (Nat.shiftLeft a 186).testBit (186 + b) = a.testBit b := fun a => by
    change (a <<< 186).testBit (186 + b) = _
    rw [Nat.testBit_shiftLeft]
    simp
  have key : ∀ {x y n : ℕ}, x.testBit n = true → y.testBit n = true →
      Nat.beq (Nat.land x y) 0 = false := fun {x y n} hx hy => by
    rw [Bool.eq_false_iff]
    intro h
    have h3 : (x &&& y).testBit n = false := by
      rw [show x &&& y = 0 from Nat.eq_of_beq_eq_true h, Nat.zero_testBit]
    rw [Nat.testBit_and, hx, hy] at h3
    cases h3
  rw [MalRel, places_getD hi, places_getD hj]
  cases p
  · exact key (n := b) (by simp only [mask2, hlor, h1, Bool.true_or])
      (by simp only [mask2, hlor, h2, Bool.true_or])
  · exact key (n := 186 + b) (by simp only [mask2, hlor, hshl, h1, Bool.or_true])
      (by simp only [mask2, hlor, hshl, h2, Bool.or_true])

/-- **No place is paired with itself.** -/
theorem not_malRel_self (c : Bool) (i : ℕ) : ¬ MalRel c i i := by
  have h1 := checks_eq c
  simp only [checks, Bool.and_eq_true] at h1
  rw [MalRel, Bool.not_eq_false]
  by_cases h : i < (places c).length
  · rw [List.getD_eq_getElem _ _ h]
    exact List.all_eq_true.mp h1.1.1.2 _ (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ (not_lt.mp h)]
    rfl

/-! ### The polynomial of the pairs -/

theorem sum_map_eq_range {A : Type} (f : A → ℝ) (d : A) : ∀ l : List A,
    (l.map f).sum = ∑ i ∈ range l.length, f (l.getD i d)
  | [] => rfl
  | a :: l => by
    rw [List.map_cons, List.sum_cons, sum_map_eq_range f d l, List.length_cons,
      sum_range_succ']
    simp [add_comm]

theorem sum_ofKind (k : ℕ) (f : ℕ × ℕ → ℝ) : ∀ l : List (ℕ × ℕ × ℕ),
    ((ofKind k l).map f).sum = (l.map fun x => if x.1 = k then f x.2 else 0).sum
  | [] => rfl
  | x :: l => by
    have ih := sum_ofKind k f l
    simp only [ofKind, List.map_map] at ih ⊢
    by_cases h : x.1 = k
    · simp [h, ih]
    · simp [h, ih]

theorem meet_eq (a : ℕ) : ∀ l : List (ℕ × ℕ), (meet a l : ℝ) =
    (l.map fun b => if Nat.beq (Nat.land a b.1) 0 = false then (1 : ℝ) else 0).sum
  | [] => by simp [meet]
  | b :: l => by
    rw [meet, List.map_cons, List.sum_cons, ← meet_eq a l]
    cases h : Nat.beq (Nat.land a b.1) 0 <;> simp [add_comm]

theorem cast_pairs (l : List (ℕ × ℕ × ℕ)) (k k' : ℕ) : (pairs l k k' : ℝ) =
    ∑ i ∈ range l.length, ∑ j ∈ range l.length,
      if (l.getD i (0, 0, 0)).1 = k ∧ (l.getD j (0, 0, 0)).1 = k' ∧
        Nat.beq (Nat.land (l.getD i (0, 0, 0)).2.2 (l.getD j (0, 0, 0)).2.1) 0 = false
      then 1 else 0 := by
  have h1 : ∀ m : List ℕ, ((m.sum : ℕ) : ℝ) = (m.map (Nat.cast : ℕ → ℝ)).sum := fun m => by
    induction m with
    | nil => simp
    | cons a m ih => simp [ih]
  rw [pairs, h1, List.map_map, sum_ofKind, sum_map_eq_range _ (0, 0, 0)]
  refine sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · simp only [Function.comp_apply]
    rw [meet_eq, sum_ofKind, sum_map_eq_range _ (0, 0, 0)]
    refine sum_congr rfl fun j _ => ?_
    simp only [hi, true_and]
    split_ifs <;> simp_all
  · simp only [hi, false_and, ↓reduceIte, sum_const_zero]

/-- The polynomial of a table. -/
def quad (T : List ℕ) (X : ℕ → ℝ) : ℝ :=
  ∑ k ∈ range 6, ∑ k' ∈ range 6, (T.getD (6 * k + k') 0 : ℝ) * (X k * X k')

/-- **The polynomial of the malignant pairs**: the products of the rates `X` of the kinds over the
ordered malignant pairs of places. -/
theorem sum_malRel_eq (c : Bool) (X : ℕ → ℝ) :
    ∑ i ∈ range (size c), ∑ j ∈ range (size c),
      (if MalRel c i j then X (kind c i) * X (kind c j) else 0) = quad (table c) X := by
  have h1 := checks_eq c
  simp only [checks, Bool.and_eq_true] at h1
  have ht := eq_of_eqK h1.1.2
  have hT : ∀ k < 6, ∀ k' < 6, (table c).getD (6 * k + k') 0 = pairs (places c) k k' := by
    intro k hk k' hk'
    rw [← ht]
    interval_cases k <;> interval_cases k' <;> rfl
  have hk1 : ∀ i ∈ range (size c), ((places c).getD i (0, 0, 0)).1 = kind c i := fun i hi => by
    rw [places_getD (mem_range.mp hi)]
  have hs : ∀ i, X (kind c i) = ∑ k ∈ range 6, if kind c i = k then X k else 0 := fun i => by
    rw [sum_ite_eq, ite_eq_left (mem_range.mpr (kind_lt c i))]
  symm
  calc quad (table c) X
      = ∑ k ∈ range 6, ∑ k' ∈ range 6, ∑ i ∈ range (size c), ∑ j ∈ range (size c),
          if MalRel c i j then (if kind c i = k then X k else 0) *
            (if kind c j = k' then X k' else 0) else 0 := by
        refine sum_congr rfl fun k hk => sum_congr rfl fun k' hk' => ?_
        rw [hT k (mem_range.mp hk) k' (mem_range.mp hk'), cast_pairs, length_places, sum_mul]
        refine sum_congr rfl fun i hi => ?_
        rw [sum_mul]
        refine sum_congr rfl fun j hj => ?_
        rw [hk1 i hi, hk1 j hj]
        change (if _ ∧ _ ∧ MalRel c i j then (1 : ℝ) else 0) * _ = _
        by_cases ha : kind c i = k <;> by_cases hb : kind c j = k' <;>
          by_cases hm : MalRel c i j <;> simp only [ha, hb, hm, and_self, and_true, and_false,
            ↓reduceIte, one_mul, zero_mul, mul_zero]
    _ = ∑ i ∈ range (size c), ∑ j ∈ range (size c), ∑ k ∈ range 6, ∑ k' ∈ range 6,
          if MalRel c i j then (if kind c i = k then X k else 0) *
            (if kind c j = k' then X k' else 0) else 0 := by
        rw [sum_congr rfl fun k _ => sum_comm, sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_congr rfl fun k _ => sum_comm, sum_comm]
    _ = _ := by
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        split_ifs
        · rw [hs i, hs j, sum_mul_sum]
        · simp

/-- The total rate of the places, by kinds. -/
theorem sum_kind_eq (c : Bool) (X : ℕ → ℝ) : ∑ i ∈ range (size c), X (kind c i) =
    ∑ k ∈ range 6, ((number c).getD k 0 : ℝ) * X k := by
  have h1 := checks_eq c
  simp only [checks, Bool.and_eq_true] at h1
  have ht := eq_of_eqK h1.2
  have hT : ∀ k < 6, (number c).getD k 0 = (ofKind k (places c)).length := by
    intro k hk
    rw [← ht]
    interval_cases k <;> rfl
  have hl : ∀ k, ((ofKind k (places c)).length : ℝ) =
      ∑ i ∈ range (size c), if kind c i = k then 1 else 0 := fun k => by
    have h := sum_ofKind k (fun _ => (1 : ℝ)) (places c)
    rw [sum_map_eq_range _ (0, 0, 0), length_places] at h
    rw [show ((ofKind k (places c)).length : ℝ) =
      ((ofKind k (places c)).map fun _ => (1 : ℝ)).sum by simp, h]
    exact sum_congr rfl fun i hi => by rw [places_getD (mem_range.mp hi)]
  symm
  calc _ = ∑ k ∈ range 6, ∑ i ∈ range (size c), if kind c i = k then X k else 0 := by
        refine sum_congr rfl fun k hk => ?_
        rw [hT k (mem_range.mp hk), hl, sum_mul]
        exact sum_congr rfl fun i _ => by split_ifs <;> simp
    _ = _ := by
        rw [sum_comm]
        exact sum_congr rfl fun i _ => by
          rw [sum_ite_eq, ite_eq_left (mem_range.mpr (kind_lt c i))]

end Grid

end AGP
