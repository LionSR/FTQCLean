/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepRule.Isotropic.Plane
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.Linarith

/-!
# Mean values of the process in the plane, and comparison with a heat bath in a box

The coins and the hits are independent. A class of faces that are not neighbours can be updated one
face after the other. So the mean value of a function of the errors is given by a list of operators
for single faces (`iidExpect_foldl`). In an update the new value is an error with probability
`rate p n`, where `n` is the number of neighbours with errors.

`op_box_le`: if `r` is increasing and `r ≤ rate p`, the errors in a box dominate the process in the
box with the probabilities `r` and no errors outside. This is Lemma 4 of
`docs/research/surface-memory/dklp_no_threshold.md`, in terms of mean values of increasing
functions.
-/

open Finset

namespace SweepRule.Isotropic

open SweepRule.Dim hiding errors

variable {L : ℕ}

/-! ### Independent faults -/

section Ev

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem iidExpect_const (p a : ℝ) : iidExpect p (fun _ : Finset ι => a) = a := by
  rw [iidExpect, ← sum_mul, sum_faultWeight, one_mul]

theorem iidExpect_mono {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {f g : Finset ι → ℝ} (h : ∀ Φ, f Φ ≤ g Φ) :
    iidExpect p f ≤ iidExpect p g := sum_le_sum fun Φ _ =>
  mul_le_mul_of_nonneg_left (h Φ) (faultWeight_nonneg (fun _ => h0) (fun _ => h1) Φ)

/-- One location can be drawn separately. -/
theorem iidExpect_split (p : ℝ) (l : ι) (f : Finset ι → ℝ) :
    iidExpect p f = iidExpect p fun Φ => p * f (insert l Φ) + (1 - p) * f (Φ.erase l) := by
  have hU : (univ : Finset (Finset ι)) = (insert l (univ.erase l)).powerset := by
    rw [insert_erase (mem_univ l), powerset_univ]
  have hl : l ∉ univ.erase l := notMem_erase l _
  have h : ∀ g : Finset ι → ℝ, iidExpect p g = ∑ Φ ∈ (univ.erase l).powerset,
      p ^ #Φ * (1 - p) ^ #((univ.erase l) \ Φ) * ((1 - p) * g Φ + p * g (insert l Φ)) := by
    intro g
    rw [iidExpect, hU, sum_powerset_insert hl, ← sum_add_distrib]
    refine sum_congr rfl fun Φ hΦ => ?_
    have hΦ' : l ∉ Φ := fun h => hl (mem_powerset.1 hΦ h)
    have c1 : Φᶜ = insert l ((univ.erase l) \ Φ) := by
      ext x
      by_cases hx : x = l <;> simp [hx, hΦ']
    have c2 : (insert l Φ)ᶜ = (univ.erase l) \ Φ := by
      ext x
      simp
    rw [faultWeight, faultWeight, c1, c2, prod_insert (by simp), prod_insert hΦ']
    simp only [prod_const]
    ring
  rw [h, h]
  refine sum_congr rfl fun Φ hΦ => ?_
  have hΦ' : l ∉ Φ := fun h => hl (mem_powerset.1 hΦ h)
  rw [insert_idem, erase_insert hΦ', erase_eq_of_notMem hΦ']
  ring

end Ev

/-! ### One face after the other -/

theorem nb_congr {A A' : Finset (Site L)} {x : Site L}
    (h : ∀ y, y = (x.1 + 1, x.2) ∨ y = (x.1 - 1, x.2) ∨ y = (x.1, x.2 + 1) ∨ y = (x.1, x.2 - 1) →
      (y ∈ A ↔ y ∈ A')) : nb A x = nb A' x := by
  unfold nb
  simp only [h _ (.inl rfl), h _ (.inr (.inl rfl)), h _ (.inr (.inr (.inl rfl))),
    h _ (.inr (.inr (.inr rfl)))]

theorem nb_mono {A A' : Finset (Site L)} (h : A ⊆ A') (x : Site L) : nb A x ≤ nb A' x := by
  have : ∀ y, (open Classical in if y ∈ A then 1 else 0) ≤
      (open Classical in if y ∈ A' then 1 else 0 : ℕ) := fun y => by
    by_cases hy : y ∈ A
    · simp [hy, h hy]
    · simp [hy]
  exact add_le_add (add_le_add (add_le_add (this _) (this _)) (this _)) (this _)

/-- `y` is one of the four neighbours of `x`. -/
def Adj (x y : Site L) : Prop :=
  y = (x.1 + 1, x.2) ∨ y = (x.1 - 1, x.2) ∨ y = (x.1, x.2 + 1) ∨ y = (x.1, x.2 - 1)

theorem not_adj_self (hL : 2 ≤ L) (x : Site L) : ¬ Adj x x := by
  have : Fact (1 < L) := ⟨hL⟩
  rintro (h | h | h | h)
  · simpa using congrArg Prod.fst h
  · simpa using (congrArg Prod.fst h).symm
  · simpa using congrArg Prod.snd h
  · simpa using (congrArg Prod.snd h).symm

open Classical in
/-- The update of the face `x`. -/
noncomputable def upd (x : Site L) (g h : Prop) (A : Finset (Site L)) : Finset (Site L) :=
  if New (x ∈ A) (nb A x) g h then insert x A else A.erase x

theorem mem_upd {x y : Site L} {g h : Prop} {A : Finset (Site L)} (hxy : y ≠ x) :
    y ∈ upd x g h A ↔ y ∈ A := by
  unfold upd
  split_ifs <;> simp [hxy]

theorem self_mem_upd {x : Site L} {g h : Prop} {A : Finset (Site L)} :
    x ∈ upd x g h A ↔ New (x ∈ A) (nb A x) g h := by
  unfold upd
  split_ifs with h1 <;> simp [h1]

theorem mem_foldl_upd {g h : Site L → Prop} : ∀ (l : List (Site L)) (A : Finset (Site L)),
    l.Nodup → (∀ x ∈ l, ∀ y ∈ l, ¬ Adj x y) → ∀ y,
      y ∈ l.foldl (fun A x => upd x (g x) (h x) A) A ↔
        (y ∈ l ∧ New (y ∈ A) (nb A y) (g y) (h y)) ∨ (y ∉ l ∧ y ∈ A)
  | [], A, _, _, y => by simp
  | x :: l, A, hl, hadj, y => by
    have hx := (List.nodup_cons.1 hl)
    rw [List.foldl_cons, mem_foldl_upd l _ hx.2 fun a ha b hb =>
      hadj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)]
    by_cases hyx : y = x
    · subst hyx
      simp [hx.1, self_mem_upd]
    · by_cases hy : y ∈ l
      · have : nb (upd x (g x) (h x) A) y = nb A y := nb_congr fun z hz => mem_upd fun hzx =>
          hadj y (List.mem_cons_of_mem _ hy) x List.mem_cons_self (hzx ▸ hz)
        simp [hy, mem_upd hyx, this]
      · simp [hy, hyx, mem_upd hyx]

/-- **A class without neighbours can be updated one face after the other.** -/
theorem step_eq_foldl [NeZero L] {D : Finset (Site L)} (hD : ∀ x ∈ D, ∀ y ∈ D, ¬ Adj x y)
    (g h : Site L → Prop) (A : Finset (Site L)) :
    step D g h A = D.toList.foldl (fun A x => upd x (g x) (h x) A) A := by
  ext y
  rw [mem_foldl_upd _ _ (nodup_toList D) (by simpa using hD)]
  unfold step
  by_cases hy : y ∈ D <;> simp [hy]

/-! ### Mean values -/

/-- The probability of an error after the update of a face with `n` such neighbours. -/
noncomputable def rate (p : ℝ) (n : ℕ) : ℝ := if 3 ≤ n then 1 else if n = 2 then (1 + p) / 2 else p

/-- The operator of the updates of the faces in a list, when a face gets an error with the
probability `r n`. -/
noncomputable def op (r : ℕ → ℝ) (g : Finset (Site L) → ℝ) : List (Site L) → Finset (Site L) → ℝ
  | [], A => g A
  | x :: l, A => r (nb A x) * op r g l (insert x A) + (1 - r (nb A x)) * op r g l (A.erase x)

section Fold

variable {ι : Type*} [DecidableEq ι] {pos : ι → Site L}

/-- The errors after the updates at the positions of the list, with coins `Γ` and hits `H`. -/
noncomputable def fold (pos : ι → Site L) (Γ H : Finset ι) (l : List ι)
    (A : Finset (Site L)) : Finset (Site L) :=
  l.foldl (fun A z => upd (pos z) (z ∈ Γ) (z ∈ H) A) A

omit [DecidableEq ι] in
theorem fold_congr {Γ Γ' H H' : Finset ι} {l : List ι}
    (h : ∀ z ∈ l, (z ∈ Γ ↔ z ∈ Γ') ∧ (z ∈ H ↔ z ∈ H')) (A : Finset (Site L)) :
    fold pos Γ H l A = fold pos Γ' H' l A := by
  induction l generalizing A with
  | nil => rfl
  | cons z l ih =>
    have hz := h z List.mem_cons_self
    simp only [fold, List.foldl_cons, hz.1, hz.2]
    exact ih (fun w hw => h w (List.mem_cons_of_mem _ hw)) _

/-- **The mean value of a function of the errors.** -/
theorem iidExpect_foldl [Fintype ι] (p : ℝ) (g : Finset (Site L) → ℝ) (l : List ι)
    (hl : l.Nodup) (A : Finset (Site L)) :
    iidExpect (1 / 2) (fun Γ => iidExpect p fun H => g (fold pos Γ H l A))
        = op (rate p) g (l.map pos) A := by
  induction l generalizing A with
  | nil => simp only [fold, List.foldl_nil, iidExpect_const, List.map_nil, op]
  | cons z l ih =>
    obtain ⟨hz, hl⟩ := List.nodup_cons.1 hl
    have h1 : ∀ Γ H, fold pos Γ H (z :: l) A = fold pos Γ H l (upd (pos z) (z ∈ Γ) (z ∈ H) A) :=
      fun _ _ => rfl
    have h2 : ∀ Γ H Γ' H', (∀ w, w ≠ z → (w ∈ Γ ↔ w ∈ Γ') ∧ (w ∈ H ↔ w ∈ H')) → ∀ A,
        fold pos Γ H l A = fold pos Γ' H' l A := fun Γ H Γ' H' h =>
      fold_congr fun w hw => h w fun h' => hz (h' ▸ hw)
    rw [iidExpect_split _ z]
    have h3 : ∀ Γ, 1 / 2 * (iidExpect p fun H => g (fold pos (insert z Γ) H (z :: l) A)) +
        (1 - 1 / 2) * (iidExpect p fun H => g (fold pos (Γ.erase z) H (z :: l) A)) =
        rate p (nb A (pos z)) * (iidExpect p fun H => g (fold pos Γ H l (insert (pos z) A))) +
          (1 - rate p (nb A (pos z))) * (iidExpect p fun H
              => g (fold pos Γ H l (A.erase (pos z)))) := by
      intro Γ
      rw [iidExpect_split p z, iidExpect_split p z fun H => g (fold pos (Γ.erase z) H (z :: l) A)]
      simp only [iidExpect, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun H _ => ?_
      rw [h1, h1, h1, h1, h2 (insert z Γ) (insert z H) Γ H (by simp +contextual),
        h2 (insert z Γ) (H.erase z) Γ H (by simp +contextual),
        h2 (Γ.erase z) (insert z H) Γ H (by simp +contextual),
        h2 (Γ.erase z) (H.erase z) Γ H (by simp +contextual)]
      have hn := nb_le A (pos z)
      unfold upd rate New
      generalize nb A (pos z) = n at *
      by_cases ha : (pos z) ∈ A <;> interval_cases n <;> simp [ha] <;> ring
    rw [List.map_cons, op, ← ih hl, ← ih hl]
    simp only [h3]
    simp only [iidExpect, mul_add, sum_add_distrib, mul_sum]
    congr 1 <;> refine sum_congr rfl fun Γ _ => sum_congr rfl fun H _ => by ring

end Fold

/-! ### Comparison in a box -/

open Classical in
/-- The operator of the updates in the box `B`; updates outside do nothing. -/
noncomputable def opBox (r : ℕ → ℝ) (B : Finset (Site L)) (g : Finset (Site L) → ℝ) :
    List (Site L) → Finset (Site L) → ℝ
  | [], A => g A
  | x :: l, A => if x ∈ B then
      r (nb A x) * opBox r B g l (insert x A) + (1 - r (nb A x)) * opBox r B g l (A.erase x)
    else opBox r B g l A

/-- Mixtures with a larger weight on the larger value are larger. -/
theorem mix_le {a b x y x' y' : ℝ} (hab : a ≤ b) (h0 : 0 ≤ a) (h1 : b ≤ 1) (hyx : y ≤ x)
    (hx : x ≤ x') (hy : y ≤ y') : a * x + (1 - a) * y ≤ b * x' + (1 - b) * y' := by
  nlinarith [mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 hyx),
    mul_nonneg (h0.trans hab) (sub_nonneg.2 hx), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hy)]

variable {r : ℕ → ℝ} {B : Finset (Site L)} {g : Finset (Site L) → ℝ} {p : ℝ}

theorem opBox_mono (hr : Monotone r) (h0 : ∀ n, 0 ≤ r n) (h1 : ∀ n, r n ≤ 1) (hg : Monotone g)
    (l : List (Site L)) : Monotone (opBox r B g l) := by
  induction l with
  | nil => exact hg
  | cons x l ih =>
    intro A A' h
    unfold opBox
    split_ifs
    · exact mix_le (hr (nb_mono h x)) (h0 _) (h1 _)
        (ih ((erase_subset x A).trans (subset_insert x A))) (ih (insert_subset_insert x h))
        (ih (erase_subset_erase x h))
    · exact ih h

/-- **The errors in a box dominate the process in the box.** -/
theorem opBox_le (hr : Monotone r) (h0 : ∀ n, 0 ≤ r n) (hrate : ∀ n ≤ 4, r n ≤ rate p n)
    (hp : p ≤ 1) (h1 : ∀ n, r n ≤ 1) (hg : Monotone g) (l : List (Site L)) (A : Finset (Site L)) :
    opBox r B g l (A ∩ B) ≤ op (rate p) (fun A => g (A ∩ B)) l A := by
  classical
  induction l generalizing A with
  | nil => exact le_rfl
  | cons x l ih =>
    unfold opBox op
    split_ifs with hx
    · have e1 : insert x (A ∩ B) = insert x A ∩ B := (insert_inter_of_mem hx).symm
      have e2 : (A ∩ B).erase x = A.erase x ∩ B := (erase_inter x A B).symm
      have h2 : rate p (nb A x) ≤ 1 := by
        unfold rate
        split_ifs <;> linarith
      refine mix_le ((hr (nb_mono inter_subset_left x)).trans (hrate _ (nb_le A x))) (h0 _) h2
        (opBox_mono hr h0 h1 hg l ((erase_subset x _).trans (subset_insert x _))) ?_ ?_
      · rw [e1]; exact ih _
      · rw [e2]; exact ih _
    · have e1 : insert x A ∩ B = A ∩ B := insert_inter_of_notMem hx
      have e2 : A.erase x ∩ B = A ∩ B := by
        rw [erase_inter, erase_eq_of_notMem fun h => hx (mem_inter.1 h).2]
      have h3 := ih (insert x A)
      have h4 := ih (A.erase x)
      rw [e1] at h3
      rw [e2] at h4
      have h5 : 0 ≤ rate p (nb A x) := (h0 _).trans (hrate _ (nb_le A x))
      have h6 : rate p (nb A x) ≤ 1 := by
        unfold rate
        split_ifs <;> linarith
      nlinarith [mul_le_mul_of_nonneg_left h3 h5,
        mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 h6)]

end SweepRule.Isotropic
