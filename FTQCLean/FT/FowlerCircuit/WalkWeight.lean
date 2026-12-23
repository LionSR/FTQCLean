/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FowlerCircuit.WeightedMatching
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# The total weight of the paths in a matching graph

Fowler (`1206.0800`, p. 3) counts the paths of `n` lines in the matching graph of the surface code:
each vertex has at most twelve neighbours, and a path does not turn back, so there are at most
`11 ^ (n - 1)` ways to continue a first step. This file proves the corresponding bound if every line
`e` has a weight `b e` and a path has the product of the weights of its lines.

If the sum of `b e / (1 + b e)` over the lines at any vertex is at most `G ≤ 1`, then the paths of
`n` lines from a given vertex have total weight at most `2 G ^ n`. For equal weights `b` and twelve
lines at every vertex the condition `G = 1` reads `11 b = 1`, as in the count of the source.

## Main definitions

* `Fowler.walks ends n prev u`: the lists of the lines of the walks with `n` steps from the vertex
  `u` that never use the same line twice in succession.
* `Fowler.properCrossings ends left right`: the sets of lines of the proper crossings.

## Main results

* `Fowler.sum_walks_le`: the walks with `n` steps from a vertex have total weight at most `2 G ^ n`.
* `Fowler.sum_properCrossings_le`: the total weight of the crossings with at least `L` lines, where
  the weights of the lines at the boundary may be larger by a factor `κ`.
-/

open Finset

namespace Fowler

variable {W Line : Type*} [Fintype W] [DecidableEq W] [Fintype Line] [DecidableEq Line]
variable (ends : Line → W × W)

/-- The steps from the vertex `u`: the lines at `u`, each with its other end. -/
def stepsFrom (u : W) : Finset (Line × W) :=
  univ.filter fun p => s((ends p.1).1, (ends p.1).2) = s(u, p.2)

/-- The walks with `n` steps from the vertex `u`, as lists of lines. A walk never uses the same line
twice in succession, and its first line is not `prev`. -/
def walks : ℕ → Option Line → W → Finset (List Line)
  | 0, _, _ => {[]}
  | n + 1, prev, u => ((stepsFrom ends u).filter fun p => prev ≠ some p.1).biUnion fun p =>
      (walks n (some p.1) p.2).image (List.cons p.1)

variable {ends}

/-- A sum over a union is at most the sum of the sums. -/
theorem sum_biUnion_le_sum {ι α : Type*} [DecidableEq α] (s : Finset ι) (t : ι → Finset α)
    {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) : ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [biUnion_insert, sum_insert hi]
    have h := sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    have h1 : 0 ≤ ∑ a ∈ t i ∩ s.biUnion t, f a := sum_nonneg fun a _ => hf a
    linarith

omit [DecidableEq Line] in
/-- A sum over the steps from a vertex is at most the sum over the lines with this vertex as first
end and over those with this vertex as second end. -/
theorem sum_stepsFrom_le (u : W) {φ : Line → ℝ} (hφ : ∀ e, 0 ≤ φ e) :
    ∑ p ∈ stepsFrom ends u, φ p.1 ≤
      ∑ e with (ends e).1 = u, φ e + ∑ e with (ends e).2 = u, φ e := by
  classical
  have h1 : stepsFrom ends u ⊆
      (univ.filter fun e => (ends e).1 = u).image (fun e => (e, (ends e).2)) ∪
        (univ.filter fun e => (ends e).2 = u).image fun e => (e, (ends e).1) := by
    rintro ⟨e, v⟩ h
    rcases Sym2.eq_iff.1 (mem_filter.1 h).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact mem_union_left _ (mem_image.2 ⟨e, mem_filter.2 ⟨mem_univ _, h1⟩, by rw [h2]⟩)
    · exact mem_union_right _ (mem_image.2 ⟨e, mem_filter.2 ⟨mem_univ _, h2⟩, by rw [h1]⟩)
  refine (sum_le_sum_of_subset_of_nonneg h1 fun p _ _ => hφ p.1).trans ?_
  have h2 := sum_union_inter
    (s₁ := (univ.filter fun e => (ends e).1 = u).image fun e => (e, (ends e).2))
    (s₂ := (univ.filter fun e => (ends e).2 = u).image fun e => (e, (ends e).1))
    (f := fun p : Line × W => φ p.1)
  rw [sum_image fun _ _ _ _ h => congrArg Prod.fst h,
    sum_image fun _ _ _ _ h => congrArg Prod.fst h] at h2
  have h3 : 0 ≤ ∑ p ∈ (univ.filter fun e => (ends e).1 = u).image (fun e => (e, (ends e).2)) ∩
      (univ.filter fun e => (ends e).2 = u).image (fun e => (e, (ends e).1)), φ p.1 :=
    sum_nonneg fun p _ => hφ p.1
  linarith

section Weight

variable {b : Line → ℝ} {G : ℝ}

/-- One more step at the beginning of a walk. -/
theorem sum_walks_succ_le (hb0 : ∀ e, 0 ≤ b e) (n : ℕ) (prev : Option Line) (u : W) :
    ∑ l ∈ walks ends (n + 1) prev u, (l.map b).prod ≤
      ∑ p ∈ (stepsFrom ends u).filter fun p => prev ≠ some p.1,
        b p.1 * ∑ l ∈ walks ends n (some p.1) p.2, (l.map b).prod := by
  rw [walks]
  refine (sum_biUnion_le_sum _ _ fun l => List.prod_nonneg fun x hx => ?_).trans_eq ?_
  · obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx
    exact hb0 e
  · refine sum_congr rfl fun p _ => ?_
    rw [sum_image fun _ _ _ _ h => (List.cons.inj h).2, mul_sum]
    simp only [List.map_cons, List.prod_cons]

/-- **The walks with `n` steps from a vertex have total weight at most `2 G ^ n`**, and at most
`2 G ^ n / (1 + b e)` if the first step must not use the line `e` at the vertex. -/
theorem sum_walks_le (hb0 : ∀ e, 0 ≤ b e) (hb1 : ∀ e, b e ≤ 1) (hG1 : G ≤ 1)
    (hG : ∀ u, ∑ p ∈ stepsFrom ends u, b p.1 / (1 + b p.1) ≤ G) (n : ℕ) :
    (∀ u v e, (e, v) ∈ stepsFrom ends u →
        ∑ l ∈ walks ends n (some e) u, (l.map b).prod ≤ 2 * G ^ n / (1 + b e)) ∧
      ∀ u, ∑ l ∈ walks ends n none u, (l.map b).prod ≤ 2 * G ^ n := by
  have hpos : ∀ e, 0 < 1 + b e := fun e => by linarith [hb0 e]
  have hφ : ∀ e, 0 ≤ b e / (1 + b e) := fun e => div_nonneg (hb0 e) (hpos e).le
  induction n with
  | zero =>
    refine ⟨fun u v e _ => ?_, fun u => by simp [walks]⟩
    rw [le_div_iff₀ (hpos e)]
    simp only [walks, sum_singleton, List.map_nil, List.prod_nil, pow_zero]
    linarith [hb1 e]
  | succ n ih =>
    have hsymm : ∀ {u : W} {p : Line × W}, p ∈ stepsFrom ends u → (p.1, u) ∈ stepsFrom ends p.2 :=
      fun hp => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2.trans Sym2.eq_swap⟩
    have hstep : ∀ (u : W) (s : Finset (Line × W)), s ⊆ stepsFrom ends u →
        ∑ p ∈ s, b p.1 * ∑ l ∈ walks ends n (some p.1) p.2, (l.map b).prod ≤
          2 * G ^ n * ∑ p ∈ s, b p.1 / (1 + b p.1) := by
      intro u s hs
      rw [mul_sum]
      refine sum_le_sum fun p hp => ?_
      refine (mul_le_mul_of_nonneg_left (ih.1 p.2 u p.1 (hsymm (hs hp))) (hb0 _)).trans_eq ?_
      ring
    constructor
    · intro u v e he
      have hG0 : 0 ≤ G := (sum_nonneg fun p _ => hφ p.1).trans (hG u)
      refine (sum_walks_succ_le hb0 n _ u).trans ((hstep u _ (filter_subset _ _)).trans ?_)
      have h1 : ∑ p ∈ (stepsFrom ends u).filter fun p => some e ≠ some p.1, b p.1 / (1 + b p.1) ≤
          G - b e / (1 + b e) := by
        have h2 := sum_filter_add_sum_filter_not (stepsFrom ends u) (fun p => some e ≠ some p.1)
          fun p => b p.1 / (1 + b p.1)
        have h3 : b e / (1 + b e) ≤
            ∑ p ∈ (stepsFrom ends u).filter fun p => ¬ some e ≠ some p.1, b p.1 / (1 + b p.1) :=
          single_le_sum (f := fun p : Line × W => b p.1 / (1 + b p.1)) (fun p _ => hφ p.1)
            (mem_filter.2 ⟨he, not_not.2 rfl⟩)
        linarith [hG u]
      have h4 : G - b e / (1 + b e) ≤ G / (1 + b e) := by
        rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (hpos e)]
        nlinarith [hb0 e]
      calc 2 * G ^ n * _ ≤ 2 * G ^ n * (G / (1 + b e)) :=
            mul_le_mul_of_nonneg_left (h1.trans h4) (by positivity)
        _ = _ := by ring
    · intro u
      have hG0 : 0 ≤ G := (sum_nonneg fun p _ => hφ p.1).trans (hG u)
      refine (sum_walks_succ_le hb0 n _ u).trans ((hstep u _ (filter_subset _ _)).trans ?_)
      have h1 : ∑ p ∈ (stepsFrom ends u).filter fun p => none ≠ some p.1, b p.1 / (1 + b p.1) ≤
          G := (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ => hφ p.1).trans (hG u)
      calc 2 * G ^ n * _ ≤ 2 * G ^ n * G := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by ring

end Weight

/-! ### Crossings as walks -/

/-- The lines of a simple path form a walk. -/
theorem ofFn_mem_walks {n : ℕ} {v : Fin (n + 1) → W} {e : Fin n → Line}
    (hinj : Function.Injective e)
    (hstep : ∀ i, s((ends (e i)).1, (ends (e i)).2) = s(v i.castSucc, v i.succ))
    {prev : Option Line} (hprev : ∀ i, prev ≠ some (e i)) :
    List.ofFn e ∈ walks ends n prev (v 0) := by
  induction n generalizing prev with
  | zero => simp [walks]
  | succ n ih =>
    rw [walks, List.ofFn_succ]
    refine mem_biUnion.2 ⟨(e 0, v 1), mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hstep 0⟩, hprev 0⟩,
      mem_image_of_mem _ ?_⟩
    refine ih (v := fun i => v i.succ) (e := fun i => e i.succ)
      (fun i j h => Fin.succ_injective _ (hinj h)) (fun i => hstep i.succ) fun i h => ?_
    exact Fin.succ_ne_zero i (hinj (Option.some.inj h)).symm

open Classical in
/-- The sets of lines of the proper crossings from the left to the right boundary. -/
noncomputable def properCrossings (ends : Line → W × W) (left right : W → Prop) :
    Finset (Finset Line) :=
  univ.filter fun P => ∃ (n : ℕ) (v : Fin (n + 1) → W) (e : Fin n → Line),
    IsProperCrossing ends left right v e ∧ univ.image e = P

/-- A line is **interior** if neither of its ends is on the left or right boundary. -/
def IsInterior (ends : Line → W × W) (left right : W → Prop) (e : Line) : Prop :=
  ¬ left (ends e).1 ∧ ¬ right (ends e).1 ∧ ¬ left (ends e).2 ∧ ¬ right (ends e).2

omit [Fintype W] [DecidableEq W] [Fintype Line] [DecidableEq Line] in
/-- Only the first and the last line of a proper crossing are not interior. -/
theorem IsProperCrossing.isInterior {left right : W → Prop} {n : ℕ} {v : Fin (n + 1) → W}
    {e : Fin n → Line} (h : IsProperCrossing ends left right v e) (i : Fin n) (h0 : i.val ≠ 0)
    (h1 : i.val + 1 ≠ n) : IsInterior ends left right (e i) := by
  have hi := i.isLt
  have hc : ∀ j : Fin (n + 1), j.val ≠ 0 → j.val ≠ n → ¬ left (v j) ∧ ¬ right (v j) :=
    fun j hj hj' => ⟨fun hl => hj (congrArg Fin.val (h.eq_zero_of_left j hl)),
      fun hr => hj' (congrArg Fin.val (h.eq_last_of_right j hr))⟩
  have h2 := hc i.castSucc h0 (by simp only [Fin.val_castSucc]; omega)
  have h3 := hc i.succ (Nat.succ_ne_zero _) (by simpa using h1)
  rcases Sym2.eq_iff.1 (h.step i) with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;>
    rw [IsInterior, h4, h5]
  · exact ⟨h2.1, h2.2, h3.1, h3.2⟩
  · exact ⟨h3.1, h3.2, h2.1, h2.2⟩

/-- **The total weight of the crossings.** The weights `b'` are at most `b` on interior lines and at
most `κ b` on the other lines, of which a crossing has at most two, and every crossing has at least
`L` lines. -/
theorem sum_properCrossings_le {left right : W → Prop} [DecidablePred left] {b b' : Line → ℝ}
    {G κ : ℝ} {L : ℕ} (hb0 : ∀ e, 0 ≤ b e) (hb1 : ∀ e, b e ≤ 1) (hG1 : G < 1)
    (hG : ∀ u, ∑ p ∈ stepsFrom ends u, b p.1 / (1 + b p.1) ≤ G) (hκ : 1 ≤ κ)
    (hb'0 : ∀ e, 0 ≤ b' e) (hb' : ∀ e, IsInterior ends left right e → b' e ≤ b e)
    (hb'κ : ∀ e, b' e ≤ κ * b e)
    (hL : ∀ (n : ℕ) (v : Fin (n + 1) → W) (e : Fin n → Line),
      IsProperCrossing ends left right v e → L ≤ n) :
    ∑ P ∈ properCrossings ends left right, ∏ e ∈ P, b' e ≤
      2 * κ ^ 2 * (univ.filter left).card * G ^ L / (1 - G) := by
  classical
  rcases isEmpty_or_nonempty W with hW | ⟨⟨u₀⟩⟩
  · have h1 : properCrossings ends left right = ∅ := by
      refine filter_eq_empty_iff.2 ?_
      rintro P - ⟨n, v, -⟩
      exact hW.elim (v 0)
    have h2 : (univ.filter left).card = 0 := by simp
    rw [h1, h2]
    simp
  have hG0 : 0 ≤ G := (sum_nonneg fun p _ =>
    div_nonneg (hb0 p.1) (by linarith [hb0 p.1])).trans (hG u₀)
  have hlist0 : ∀ l : List Line, 0 ≤ (l.map b).prod := fun l => List.prod_nonneg fun x hx => by
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx
    exact hb0 e
  -- every crossing is a walk
  have h1 : ∀ P ∈ properCrossings ends left right, ∃ l : List Line, l.toFinset = P ∧
      (∃ n, L ≤ n ∧ n < Fintype.card Line + 1 ∧ ∃ u, left u ∧ l ∈ walks ends n none u) ∧
      ∏ e ∈ P, b' e ≤ κ ^ 2 * (l.map b).prod := by
    intro P hP
    obtain ⟨-, n, v, e, h, rfl⟩ := mem_filter.1 hP
    have hinj := h.toIsCrossing.injective_line
    refine ⟨List.ofFn e, by ext x; simp [List.mem_ofFn], ⟨n, hL n v e h, ?_, v 0, h.left_first,
      ofFn_mem_walks hinj h.step fun i hi => by simp at hi⟩, ?_⟩
    · have := Fintype.card_le_of_injective e hinj
      rw [Fintype.card_fin] at this
      omega
    · rw [prod_image fun i _ j _ hij => hinj hij, List.map_ofFn, List.prod_ofFn]
      let c : Fin n → ℝ := fun i => if i.val = 0 ∨ i.val + 1 = n then κ else 1
      have h2 : ∏ i, b' (e i) ≤ ∏ i, c i * b (e i) := by
        refine prod_le_prod₀ (fun i _ => hb'0 _) fun i _ => ?_
        by_cases hi : i.val = 0 ∨ i.val + 1 = n
        · simp only [c, ite_eq_left hi]; exact hb'κ _
        · simp only [c, ite_eq_right hi, one_mul]
          push Not at hi
          exact hb' _ (h.isInterior i hi.1 hi.2)
      refine h2.trans ?_
      rw [prod_mul_distrib]
      refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun i _ => hb0 _)
      have h3 : ∏ i, c i = κ ^ (univ.filter fun i : Fin n => i.val = 0 ∨ i.val + 1 = n).card := by
        rw [← prod_const, prod_filter]
      rw [h3]
      refine pow_le_pow_right₀ hκ ?_
      calc (univ.filter fun i : Fin n => i.val = 0 ∨ i.val + 1 = n).card
          ≤ (({0, n - 1} : Finset ℕ)).card := by
            refine card_le_card_of_injOn Fin.val (fun i hi => ?_) Fin.val_injective.injOn
            have h4 := (mem_filter.1 (mem_coe.1 hi)).2
            simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
            omega
        _ ≤ 2 := card_le_two
  choose! l hl using h1
  let B : Finset (List Line) := (Finset.Ico L (Fintype.card Line + 1)).biUnion fun n =>
    (univ.filter left).biUnion fun u => walks ends n none u
  have h2 : ∑ P ∈ properCrossings ends left right, ∏ e ∈ P, b' e ≤
      κ ^ 2 * ∑ x ∈ B, (x.map b).prod := by
    rw [mul_sum]
    refine (sum_le_sum fun P hP => (hl P hP).2.2).trans ?_
    have hinj : Set.InjOn l (properCrossings ends left right : Set (Finset Line)) := by
      intro P hP Q hQ h
      rw [← (hl P hP).1, ← (hl Q hQ).1, h]
    rw [← sum_image (f := fun x : List Line => κ ^ 2 * (x.map b).prod) hinj]
    refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ =>
      mul_nonneg (by positivity) (hlist0 x)
    obtain ⟨P, hP, rfl⟩ := mem_image.1 hx
    obtain ⟨n, hn, hn', u, hu, hw⟩ := (hl P hP).2.1
    exact mem_biUnion.2 ⟨n, mem_Ico.2 ⟨hn, hn'⟩,
      mem_biUnion.2 ⟨u, mem_filter.2 ⟨mem_univ _, hu⟩, hw⟩⟩
  have h3 : ∑ x ∈ B, (x.map b).prod ≤
      ∑ n ∈ Finset.Ico L (Fintype.card Line + 1), (univ.filter left).card * (2 * G ^ n) := by
    refine (sum_biUnion_le_sum _ _ hlist0).trans (sum_le_sum fun n _ => ?_)
    refine (sum_biUnion_le_sum _ _ hlist0).trans ?_
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun u _ => (sum_walks_le hb0 hb1 hG1.le hG n).2 u
  have h4 : ∑ n ∈ Finset.Ico L (Fintype.card Line + 1), G ^ n ≤ G ^ L / (1 - G) :=
    geom_sum_Ico_le_of_lt_one hG0 hG1
  calc _ ≤ _ := h2
    _ ≤ κ ^ 2 * ∑ n ∈ Finset.Ico L (Fintype.card Line + 1),
          (univ.filter left).card * (2 * G ^ n) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 2 * κ ^ 2 * (univ.filter left).card *
          ∑ n ∈ Finset.Ico L (Fintype.card Line + 1), G ^ n := by
        simp only [mul_sum]
        exact sum_congr rfl fun n _ => by ring
    _ ≤ 2 * κ ^ 2 * (univ.filter left).card * (G ^ L / (1 - G)) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by ring

end Fowler
