/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Sums over bad fault paths with signed weights

For general local noise the weight `W Φ` of a fault path `Φ` is an operator, not a probability. What
is small is the sum of `W Φ` over all `Φ` that contain a given set `S`: its norm is at most
`p ^ #S` (`IsLocalBounded`), as for the local noise of P. Aliferis, D. Gottesman and J. Preskill,
arXiv:quant-ph/0504218. A union bound over the reasons for a failure is not possible, because the
weights may cancel or add up in any way. This file replaces the union bound.

* `Expands p V f ε`: the function `f` of the fault path is a combination of the indicators of
  `S ⊆ Φ` with `S ⊆ V`, and the coefficients, with weights `p ^ #S`, have sum at most `ε`.
* `Expands.norm_sum_le`: then `‖∑ Φ, f Φ • W Φ‖ ≤ C ε`.
* `Expands.mul`: for disjoint `V` and `V'` the bounds multiply.
* `expands_two`: **the event that two of many events in disjoint regions occur** has the bound
  `((1 + ε)^n - 1)²`.
* `IsBad`: a box is bad if it contains two bad boxes of the level before; `expands_isBad` bounds
  this event by `δ ^ 2^k`, as for independent faults.
-/

open Finset

namespace SignedNoise

variable {Loc : Type*}

/-- The number `1` if `P` holds, and `0` otherwise. -/
noncomputable def ind (P : Prop) : ℝ := by classical exact if P then 1 else 0

theorem ind_true {P : Prop} (h : P) : ind P = 1 := by classical exact ite_eq_left h

theorem ind_false {P : Prop} (h : ¬ P) : ind P = 0 := by classical exact ite_eq_right h

theorem ind_congr {P Q : Prop} (h : P ↔ Q) : ind P = ind Q := by rw [propext h]

/-- **Locally bounded weights**: the sum over all fault paths that contain `S` has norm at most
`C p ^ #S`. -/
def IsLocalBounded [Fintype Loc] [DecidableEq Loc] {V : Type*} [NormedAddCommGroup V]
    (W : Finset Loc → V) (C p : ℝ) : Prop :=
  ∀ S : Finset Loc, ‖∑ Φ with S ⊆ Φ, W Φ‖ ≤ C * p ^ #S

/-- **A function with an expansion** in the indicators of `S ⊆ Φ`, `S ⊆ V`, with total weight at
most `ε`. -/
def Expands (p : ℝ) (V : Set Loc) (f : Finset Loc → ℝ) (ε : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (a : ι → ℝ) (S : ι → Finset Loc), (∀ i, ∀ l ∈ S i, l ∈ V) ∧
    (∀ Φ, f Φ = ∑ i, a i * ind (S i ⊆ Φ)) ∧ ∑ i, |a i| * p ^ #(S i) ≤ ε

variable {p : ℝ} {V V' : Set Loc} {f g : Finset Loc → ℝ} {ε ε' : ℝ}

theorem Expands.mono (h : Expands p V f ε) (hV : V ⊆ V') (hε : ε ≤ ε') : Expands p V' f ε' := by
  obtain ⟨ι, _, a, S, h1, h2, h3⟩ := h
  exact ⟨ι, inferInstance, a, S, fun i l hl => hV (h1 i l hl), h2, h3.trans hε⟩

theorem Expands.congr (h : Expands p V f ε) (hfg : ∀ Φ, g Φ = f Φ) : Expands p V g ε := by
  rwa [funext hfg]

theorem expands_zero : Expands p V (fun _ => 0) 0 :=
  ⟨Empty, inferInstance, fun _ => 0, fun _ => ∅, fun i => i.elim, fun _ => by simp, by simp⟩

theorem expands_mem (l : Loc) : Expands p {l} (fun Φ => ind (l ∈ Φ)) p :=
  ⟨Unit, inferInstance, fun _ => 1, fun _ => {l}, fun _ _ h => mem_singleton.1 h,
    fun Φ => by simp, by simp⟩

theorem Expands.add (h : Expands p V f ε) (h' : Expands p V g ε') :
    Expands p V (fun Φ => f Φ + g Φ) (ε + ε') := by
  obtain ⟨ι, _, a, S, h1, h2, h3⟩ := h
  obtain ⟨κ, _, b, S', k1, k2, k3⟩ := h'
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim a b, Sum.elim S S', ?_, fun Φ => ?_, ?_⟩
  · rintro (i | i)
    exacts [h1 i, k1 i]
  · simp [Fintype.sum_sum_type, h2 Φ, k2 Φ]
  · simpa [Fintype.sum_sum_type] using add_le_add h3 k3

theorem Expands.neg (h : Expands p V f ε) : Expands p V (fun Φ => -f Φ) ε := by
  obtain ⟨ι, _, a, S, h1, h2, h3⟩ := h
  exact ⟨ι, inferInstance, fun i => -a i, S, h1, fun Φ => by simp [h2 Φ, sum_neg_distrib],
    by simpa using h3⟩

/-- **Functions of disjoint sets of locations multiply.** -/
theorem Expands.mul (hp : 0 ≤ p) (h : Expands p V f ε) (h' : Expands p V' g ε')
    (hV : Disjoint V V') : Expands p (V ∪ V') (fun Φ => f Φ * g Φ) (ε * ε') := by
  classical
  obtain ⟨ι, _, a, S, h1, h2, h3⟩ := h
  obtain ⟨κ, _, b, S', k1, k2, k3⟩ := h'
  have hd : ∀ i j, Disjoint (S i) (S' j) := fun i j =>
    Finset.disjoint_left.2 fun l hl hl' => Set.disjoint_left.1 hV (h1 i l hl) (k1 j l hl')
  refine ⟨ι × κ, inferInstance, fun i => a i.1 * b i.2, fun i => S i.1 ∪ S' i.2, ?_, fun Φ => ?_,
    ?_⟩
  · rintro ⟨i, j⟩ l hl
    rcases mem_union.1 hl with hl | hl
    exacts [Or.inl (h1 i l hl), Or.inr (k1 j l hl)]
  · change f Φ * g Φ = _
    rw [h2 Φ, k2 Φ, sum_mul_sum, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have : ind (S i ∪ S' j ⊆ Φ) = ind (S i ⊆ Φ) * ind (S' j ⊆ Φ) := by
      by_cases h4 : S i ⊆ Φ
      · rw [ind_true h4, one_mul]
        exact ind_congr ⟨fun h => subset_union_right.trans h, fun h => union_subset h4 h⟩
      · rw [ind_false h4, zero_mul]
        exact ind_false fun h => h4 (subset_union_left.trans h)
    rw [this]; ring
  · have h5 : ∑ i : ι × κ, |a i.1 * b i.2| * p ^ #(S i.1 ∪ S' i.2) =
        (∑ i, |a i| * p ^ #(S i)) * ∑ j, |b j| * p ^ #(S' j) := by
      rw [sum_mul_sum, Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [card_union_of_disjoint (hd i j), pow_add, abs_mul]; ring
    rw [h5]
    refine mul_le_mul h3 k3 (sum_nonneg fun j _ => by positivity) ?_
    exact (sum_nonneg fun i _ => by positivity).trans h3

/-- **The sum over fault paths**, weighted with an expanded function. -/
theorem Expands.norm_sum_le [Fintype Loc] [DecidableEq Loc] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {W : Finset Loc → X} {C : ℝ}
    (hW : IsLocalBounded W C p) (hC : 0 ≤ C) (h : Expands p V f ε) : ‖∑ Φ, f Φ • W Φ‖ ≤ C * ε := by
  obtain ⟨ι, _, a, S, -, h2, h3⟩ := h
  have h4 : ∑ Φ, f Φ • W Φ = ∑ i, a i • ∑ Φ with S i ⊆ Φ, W Φ := by
    simp only [h2, sum_smul, smul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_filter]
    refine sum_congr rfl fun Φ _ => ?_
    by_cases h5 : S i ⊆ Φ
    · rw [ind_true h5, ite_eq_left h5, mul_one]
    · rw [ind_false h5, ite_eq_right h5, mul_zero, zero_smul]
  rw [h4]
  refine (_root_.norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left h3 hC))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [norm_smul, Real.norm_eq_abs]
  calc |a i| * ‖∑ Φ with S i ⊆ Φ, W Φ‖ ≤ |a i| * (C * p ^ #(S i)) := by gcongr; exact hW _
    _ = _ := by ring

/-! ### Events in disjoint regions -/

section Regions

variable {β : Type*} {P : β → Finset Loc → Prop} {R : β → Set Loc}

/-- **One of many events, and two of many events**, in disjoint regions. -/
theorem expands_one_two (hp : 0 ≤ p) (hε : 0 ≤ ε) (B : Finset β)
    (hP : ∀ b ∈ B, Expands p (R b) (fun Φ => ind (P b Φ)) ε)
    (hR : ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → Disjoint (R b) (R b')) :
    Expands p {l | ∃ b ∈ B, l ∈ R b} (fun Φ => ind (∃ b ∈ B, P b Φ)) ((1 + ε) ^ #B - 1) ∧
    Expands p {l | ∃ b ∈ B, l ∈ R b}
      (fun Φ => ind (∃ b ∈ B, ∃ b' ∈ B, b ≠ b' ∧ P b Φ ∧ P b' Φ)) (((1 + ε) ^ #B - 1) ^ 2) := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    refine ⟨?_, ?_⟩
    · exact (expands_zero.congr fun Φ => ind_false (by simp)).mono (Set.Subset.refl _) (by simp)
    · exact (expands_zero.congr fun Φ => ind_false (by simp)).mono (Set.Subset.refl _) (by simp)
  | insert b B hb ih =>
    obtain ⟨h1, h2⟩ := ih (fun c hc => hP c (mem_insert_of_mem hc)) fun c hc c' hc' =>
      hR c (mem_insert_of_mem hc) c' (mem_insert_of_mem hc')
    set u := (1 + ε) ^ #B - 1 with hu
    have hu0 : 0 ≤ u := sub_nonneg.2 (one_le_pow₀ (by linarith))
    have hx := hP b (mem_insert_self _ _)
    have hdis : Disjoint (R b) {l | ∃ b ∈ B, l ∈ R b} := by
      refine Set.disjoint_left.2 fun l hl hl' => ?_
      obtain ⟨c, hc, hlc⟩ := hl'
      exact Set.disjoint_left.1 (hR b (mem_insert_self _ _) c (mem_insert_of_mem hc)
        fun h => hb (h ▸ hc)) hl hlc
    have hs1 : R b ⊆ {l | ∃ c ∈ insert b B, l ∈ R c} := fun l hl => ⟨b, mem_insert_self _ _, hl⟩
    have hs2 : {l | ∃ c ∈ B, l ∈ R c} ⊆ {l | ∃ c ∈ insert b B, l ∈ R c} :=
      fun l ⟨c, hc, hl⟩ => ⟨c, mem_insert_of_mem hc, hl⟩
    have hcard : (1 + ε) ^ #(insert b B) - 1 = u + ε + ε * u := by
      rw [card_insert_of_notMem hb, pow_succ, hu]; ring
    have e1 := (hx.mul hp h1 hdis).mono (Set.union_subset hs1 hs2) le_rfl
    have e2 := (hx.mul hp h2 hdis).mono (Set.union_subset hs1 hs2) le_rfl
    constructor
    · have h3 := ((h1.mono hs2 le_rfl).add (hx.mono hs1 le_rfl)).add e1.neg
      refine (h3.congr fun Φ => ?_).mono (Set.Subset.refl _) (by rw [hcard])
      have h4 : (∃ c ∈ insert b B, P c Φ) ↔ P b Φ ∨ ∃ c ∈ B, P c Φ := by simp
      rw [ind_congr h4]
      by_cases hb1 : P b Φ <;> by_cases ho : ∃ c ∈ B, P c Φ
      · rw [ind_true (Or.inl hb1), ind_true hb1, ind_true ho]; ring
      · rw [ind_true (Or.inl hb1), ind_true hb1, ind_false ho]; ring
      · rw [ind_true (Or.inr ho), ind_false hb1, ind_true ho]; ring
      · rw [ind_false fun h => h.elim hb1 ho, ind_false hb1, ind_false ho]; ring
    · have h3 := ((h2.mono hs2 le_rfl).add e1).add e2.neg
      refine (h3.congr fun Φ => ?_).mono (Set.Subset.refl _) ?_
      · have h4 : (∃ c ∈ insert b B, ∃ c' ∈ insert b B, c ≠ c' ∧ P c Φ ∧ P c' Φ) ↔
            (P b Φ ∧ ∃ c ∈ B, P c Φ) ∨ ∃ c ∈ B, ∃ c' ∈ B, c ≠ c' ∧ P c Φ ∧ P c' Φ := by
          constructor
          · rintro ⟨c, hc, c', hc', hne, h5, h6⟩
            rcases mem_insert.1 hc with rfl | hd <;> rcases mem_insert.1 hc' with rfl | hd'
            · exact absurd rfl hne
            · exact Or.inl ⟨h5, c', hd', h6⟩
            · exact Or.inl ⟨h6, c, hd, h5⟩
            · exact Or.inr ⟨c, hd, c', hd', hne, h5, h6⟩
          · rintro (⟨h5, c, hc, h6⟩ | ⟨c, hc, c', hc', h5⟩)
            · exact ⟨b, mem_insert_self _ _, c, mem_insert_of_mem hc,
                fun h => hb (h ▸ hc), h5, h6⟩
            · exact ⟨c, mem_insert_of_mem hc, c', mem_insert_of_mem hc', h5⟩
        rw [ind_congr h4]
        by_cases ht : ∃ c ∈ B, ∃ c' ∈ B, c ≠ c' ∧ P c Φ ∧ P c' Φ
        · have ho : ∃ c ∈ B, P c Φ := by
            obtain ⟨c, hc, -, -, -, h5, -⟩ := ht; exact ⟨c, hc, h5⟩
          rw [ind_true (Or.inr ht), ind_true ht, ind_true ho]; ring
        · by_cases hb1 : P b Φ <;> by_cases ho : ∃ c ∈ B, P c Φ
          · rw [ind_true (Or.inl ⟨hb1, ho⟩), ind_true hb1, ind_true ho, ind_false ht]; ring
          · rw [ind_false fun h => h.elim (fun h => ho h.2) ht,
              ind_true hb1, ind_false ho, ind_false ht]; ring
          · rw [ind_false fun h => h.elim (fun h => hb1 h.1) ht,
              ind_false hb1, ind_true ho, ind_false ht]; ring
          · rw [ind_false fun h => h.elim (fun h => hb1 h.1) ht,
              ind_false hb1, ind_false ho, ind_false ht]; ring
      · rw [hcard]
        nlinarith [mul_nonneg hε hu0, mul_nonneg (mul_nonneg hε hu0) hu0, sq_nonneg ε,
          mul_nonneg (mul_nonneg hε hε) hu0, mul_nonneg (mul_nonneg hε hε) (mul_nonneg hu0 hu0)]

end Regions

/-- `(1 + ε)^n - 1 ≤ 2 n ε` if `2 n ε ≤ 1`. -/
theorem pow_sub_one_le {n : ℕ} (hε : 0 ≤ ε) (h : 2 * (n * ε) ≤ 1) :
    (1 + ε) ^ n - 1 ≤ 2 * (n * ε) := by
  have h1 : (1 + ε) ^ n ≤ Real.exp (n * ε) := by
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp ε]) n
  have h2 := Real.add_one_le_exp (-(n * ε))
  have h3 : Real.exp (n * ε) * Real.exp (-(n * ε)) = 1 := by rw [← Real.exp_add]; simp
  have h4 := Real.exp_pos (n * ε)
  have hx : 0 ≤ n * ε := by positivity
  nlinarith

/-! ### Boxes -/

section Boxes

variable {β : Type*}

/-- **Bad boxes**: a box of level `0` is bad if it has a faulty location, a box of level `k + 1` if
it contains two bad boxes of level `k`. The box `b` lies in the box `up b`. -/
def IsBad (cell : Loc → β) (up : β → β) : ℕ → β → Finset Loc → Prop
  | 0, b, Φ => ∃ l ∈ Φ, cell l = b
  | k + 1, b, Φ => ∃ c c', c ≠ c' ∧ up c = b ∧ up c' = b ∧ IsBad cell up k c Φ ∧
      IsBad cell up k c' Φ

/-- **Bad boxes have small signed weight**: if a box of level `0` has at most `n` locations, and
every box at most `n` boxes in it, and `8 n³ p ≤ δ ≤ 1`, then the event that a box of level `k` is
bad has an expansion of weight `δ ^ 2^k / (4 n²)`. -/
theorem expands_isBad (hp : 0 ≤ p) {cell : Loc → β} {up : β → β} {n : ℕ} (hn : 1 ≤ n)
    (hcell : ∀ b, ∃ B : Finset Loc, #B ≤ n ∧ ∀ l, cell l = b → l ∈ B)
    (hup : ∀ b, ∃ B : Finset β, #B ≤ n ∧ ∀ c, up c = b → c ∈ B) {δ : ℝ} (hδ : δ ≤ 1)
    (hpδ : 8 * (n : ℝ) ^ 3 * p ≤ δ) (k : ℕ) : ∀ b,
    Expands p {l | up^[k] (cell l) = b} (fun Φ => ind (IsBad cell up k b Φ))
      (δ ^ 2 ^ k / (4 * (n : ℝ) ^ 2)) := by
  classical
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hδ0 : 0 ≤ δ := le_trans (by positivity) hpδ
  induction k with
  | zero =>
    intro b
    obtain ⟨B, hB, hB'⟩ := hcell b
    have h1 := (expands_one_two (P := fun l Φ => l ∈ Φ) (R := fun l => {l}) hp hp
      (B.filter fun l => cell l = b) (fun l _ => expands_mem l)
      fun l _ l' _ h => by simpa using h).1
    refine (h1.congr fun Φ => ind_congr ?_).mono ?_ ?_
    · constructor
      · rintro ⟨l, hl, h2⟩
        exact ⟨l, mem_filter.2 ⟨hB' l h2, h2⟩, hl⟩
      · rintro ⟨l, hl, h2⟩
        exact ⟨l, h2, (mem_filter.1 hl).2⟩
    · rintro l ⟨l', hl', rfl⟩
      exact (mem_filter.1 hl').2
    · have h2 : 2 * (n * p) ≤ δ / (4 * (n : ℝ) ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        calc 2 * (n * p) * (4 * (n : ℝ) ^ 2) = 8 * (n : ℝ) ^ 3 * p := by ring
          _ ≤ δ := hpδ
      have h3 : δ / (4 * (n : ℝ) ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith
      have h4 := pow_sub_one_le (n := n) hp (h2.trans h3)
      have h5 : (1 + p) ^ #(B.filter fun l => cell l = b) ≤ (1 + p) ^ n :=
        pow_le_pow_right₀ (by linarith) ((card_filter_le _ _).trans hB)
      rw [pow_zero, pow_one]
      linarith
  | succ k ih =>
    intro b
    obtain ⟨B, hB, hB'⟩ := hup b
    set η := δ ^ 2 ^ k / (4 * (n : ℝ) ^ 2) with hη
    have hη0 : 0 ≤ η := by positivity
    have hd1 : δ ^ 2 ^ k ≤ 1 := pow_le_one₀ hδ0 hδ
    have h1 := (expands_one_two (P := fun c Φ => IsBad cell up k c Φ)
      (R := fun c => {l | up^[k] (cell l) = c}) hp hη0 (B.filter fun c => up c = b)
      (fun c _ => ih c) fun c _ c' _ h => Set.disjoint_left.2 fun l (hl : _ = c) (hl' : _ = c') =>
        h (hl.symm.trans hl')).2
    refine (h1.congr fun Φ => ind_congr ?_).mono ?_ ?_
    · constructor
      · rintro ⟨c, c', hne, h2, h3, h4, h5⟩
        exact ⟨c, mem_filter.2 ⟨hB' c h2, h2⟩, c', mem_filter.2 ⟨hB' c' h3, h3⟩, hne, h4, h5⟩
      · rintro ⟨c, hc, c', hc', hne, h4, h5⟩
        exact ⟨c, c', hne, (mem_filter.1 hc).2, (mem_filter.1 hc').2, h4, h5⟩
    · rintro l ⟨c, hc, h2⟩
      have h3 : up^[k] (cell l) = c := h2
      change up^[k + 1] (cell l) = b
      rw [Function.iterate_succ_apply', h3]
      exact (mem_filter.1 hc).2
    · have h2 : 2 * (n * η) = δ ^ 2 ^ k / (2 * n) := by rw [hη]; field_simp; ring
      have h3 : 2 * (n * η) ≤ 1 := by
        rw [h2, div_le_one (by positivity)]; linarith
      have h4 := pow_sub_one_le (n := n) hη0 h3
      have h5 : (1 + η) ^ #(B.filter fun c => up c = b) ≤ (1 + η) ^ n :=
        pow_le_pow_right₀ (by linarith) ((card_filter_le _ _).trans hB)
      have h6 : 0 ≤ (1 + η) ^ #(B.filter fun c => up c = b) - 1 :=
        sub_nonneg.2 (one_le_pow₀ (by linarith))
      refine (pow_le_pow_left₀ h6 (by linarith : _ ≤ 2 * (n * η)) 2).trans (le_of_eq ?_)
      rw [h2, pow_succ 2 k, pow_mul]
      field_simp
      ring

/-- **Some bad box of level `k` among `N` boxes.** -/
theorem expands_exists_isBad (hp : 0 ≤ p) {cell : Loc → β} {up : β → β} {n : ℕ} (hn : 1 ≤ n)
    (hcell : ∀ b, ∃ B : Finset Loc, #B ≤ n ∧ ∀ l, cell l = b → l ∈ B)
    (hup : ∀ b, ∃ B : Finset β, #B ≤ n ∧ ∀ c, up c = b → c ∈ B) {δ : ℝ} (hδ : δ ≤ 1)
    (hpδ : 8 * (n : ℝ) ^ 3 * p ≤ δ) (k : ℕ) (B : Finset β) (hB : #B * δ ^ 2 ^ k ≤ 1) :
    Expands p Set.univ (fun Φ => ind (∃ b ∈ B, IsBad cell up k b Φ)) (#B * δ ^ 2 ^ k) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hδ0 : 0 ≤ δ := le_trans (by positivity) hpδ
  have h1 := (expands_one_two (P := fun c Φ => IsBad cell up k c Φ)
    (R := fun c => {l | up^[k] (cell l) = c}) hp (ε := δ ^ 2 ^ k / (4 * (n : ℝ) ^ 2))
    (by positivity) B (fun c _ => expands_isBad hp hn hcell hup hδ hpδ k c)
    fun c _ c' _ h => Set.disjoint_left.2 fun l (hl : _ = c) (hl' : _ = c') =>
      h (hl.symm.trans hl')).1
  refine h1.mono (Set.subset_univ _) ?_
  have h2 : δ ^ 2 ^ k / (4 * (n : ℝ) ^ 2) ≤ δ ^ 2 ^ k / 2 := by
    refine div_le_div_of_nonneg_left (by positivity) (by norm_num) (by nlinarith)
  have h3 : 2 * (#B * (δ ^ 2 ^ k / (4 * (n : ℝ) ^ 2))) ≤ #B * δ ^ 2 ^ k := by
    calc _ ≤ 2 * (#B * (δ ^ 2 ^ k / 2)) := by gcongr
      _ = _ := by ring
  exact (pow_sub_one_le (by positivity) (h3.trans hB)).trans h3

end Boxes

end SignedNoise
