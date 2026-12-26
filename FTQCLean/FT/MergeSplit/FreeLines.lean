/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Injection.LocalDistance

/-!
# Path counting with free lines

A matching graph in which some lines `J` cost nothing, for example because two detectors are only
known together. Every vertex lies on at most one free line. A path that fails the decoder may use
free lines without any fault. Between two free lines it has another line, so the number of paths
with `n` other lines grows at most by a factor `2 ^ n`.

* `MatchingGraph.freeWords`: the words with `n` steps along other lines.
* `MatchingGraph.prob_freeBiased_le`: the probability of a failure is at most
  `|S| κ ^ 2 (2 s) ^ d / (1 - 2 s)`, where `s` bounds the sum of `2 √(ε e)` over the lines at a
  vertex that are not free, and `d` is the number of such lines on a path between the boundaries.
-/

open Finset Matrix

/-- A sum of nonnegative terms over a union is at most the sum over the parts. -/
theorem Finset.sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have h1 := sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have h2 : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := sum_nonneg fun b _ => hf b
    linarith

namespace MatchingGraph

variable {Con Obs ι V : Type*} [Fintype Con] [Fintype Obs] [Fintype ι]
  {P : DistProblem Con Obs ι} [AddCommGroup V] [DecidableEq V] (G : MatchingGraph P V)
  {ε : Sym2 V → ℝ} (J : Sym2 V → Prop) (σ : V → V)

open Classical in
/-- The words with `n` steps in `steps` along lines that are not free. Before each of them there may
be the step `σ u` along the free line at the present vertex `u`. -/
noncomputable def freeWords (steps : Finset V) : ℕ → V → Finset (List V)
  | 0, _ => {[]}
  | n + 1, u =>
    (steps.filter fun x => ¬ J s(u, u + x)).biUnion (fun x =>
        (freeWords steps n (u + x)).image (x :: ·)) ∪
      (steps.filter fun x => ¬ J s(u + σ u, u + σ u + x)).biUnion fun x =>
        (freeWords steps n (u + σ u + x)).image (σ u :: x :: ·)

open Classical in
/-- The weight of a line: `1` for a free line and `2 √(ε e)` for all others. -/
noncomputable def freeWeight (ε : Sym2 V → ℝ) (e : Sym2 V) : ℝ := if J e then 1 else 2 * √(ε e)

variable {J σ}

omit [AddCommGroup V] [DecidableEq V] in
theorem freeWeight_nonneg (e : Sym2 V) : 0 ≤ freeWeight J ε e := by
  unfold freeWeight
  split_ifs <;> positivity

open Classical in
/-- **The total weight of the words** with `n` steps along lines that are not free. -/
theorem sum_freeWords_le {steps : Finset V} {s : ℝ}
    (hs : ∀ u, ∑ x ∈ steps with ¬ J s(u, u + x), 2 * √(ε s(u, u + x)) ≤ s)
    (h1 : ∀ e, freeWeight J ε e ≤ 1) (n : ℕ) : ∀ u,
    ∑ l ∈ freeWords J σ steps n u, ((stepEdges u l).map (freeWeight J ε)).prod ≤ (2 * s) ^ n := by
  have hnn : ∀ (u : V) (l : List V), 0 ≤ ((stepEdges u l).map (freeWeight J ε)).prod :=
    fun u l => List.prod_nonneg fun y hy => by
      obtain ⟨e, -, rfl⟩ := List.mem_map.1 hy
      exact freeWeight_nonneg e
  have hs0 : ∀ _ : V, 0 ≤ s := fun u => (sum_nonneg fun x _ => by positivity).trans (hs u)
  induction n with
  | zero => intro u; simp [freeWords]
  | succ n ih =>
    intro u
    have hs0 := hs0 u
    -- one step along a line that is not free, and then a word
    have hone : ∀ v, ∑ x ∈ steps with ¬ J s(v, v + x), freeWeight J ε s(v, v + x) *
        ∑ l ∈ freeWords J σ steps n (v + x), ((stepEdges (v + x) l).map (freeWeight J ε)).prod ≤
          s * (2 * s) ^ n := by
      intro v
      calc _ ≤ ∑ x ∈ steps with ¬ J s(v, v + x), 2 * √(ε s(v, v + x)) * (2 * s) ^ n := by
            refine sum_le_sum fun x hx => ?_
            rw [freeWeight, ite_eq_right (mem_filter.1 hx).2]
            exact mul_le_mul_of_nonneg_left (ih _) (by positivity)
        _ ≤ _ := by
            rw [← sum_mul]
            exact mul_le_mul_of_nonneg_right (hs v) (by positivity)
    rw [freeWords]
    have hunion : ∀ A B : Finset (List V),
        ∑ l ∈ A ∪ B, ((stepEdges u l).map (freeWeight J ε)).prod ≤
          ∑ l ∈ A, ((stepEdges u l).map (freeWeight J ε)).prod +
            ∑ l ∈ B, ((stepEdges u l).map (freeWeight J ε)).prod := by
      intro A B
      rw [← sum_union_inter]
      exact le_add_of_nonneg_right (sum_nonneg fun l _ => hnn u l)
    refine (hunion _ _).trans ?_
    have hA := (sum_biUnion_le_of_nonneg (steps.filter fun x => ¬ J s(u, u + x)) (fun x =>
        (freeWords J σ steps n (u + x)).image (x :: ·)) (hnn u)).trans_eq
      (sum_congr rfl fun x _ => by
        rw [sum_image fun _ _ _ _ h => (List.cons.inj h).2, mul_sum]
        exact sum_congr rfl fun l _ => by rw [stepEdges_cons, List.map_cons, List.prod_cons])
      |>.trans (hone u)
    have hB : ∑ l ∈ (steps.filter fun x => ¬ J s(u + σ u, u + σ u + x)).biUnion (fun x =>
        (freeWords J σ steps n (u + σ u + x)).image (σ u :: x :: ·)),
          ((stepEdges u l).map (freeWeight J ε)).prod ≤ s * (2 * s) ^ n := by
      refine (sum_biUnion_le_of_nonneg _ _ (hnn u)).trans ((sum_le_sum fun x _ => ?_).trans
        (hone (u + σ u)))
      rw [sum_image fun _ _ _ _ h => (List.cons.inj (List.cons.inj h).2).2, mul_sum]
      refine sum_le_sum fun l _ => ?_
      rw [stepEdges_cons, stepEdges_cons, List.map_cons, List.map_cons, List.prod_cons,
        List.prod_cons]
      exact mul_le_of_le_one_left (mul_nonneg (freeWeight_nonneg _) (hnn _ l)) (h1 _)
    calc _ ≤ s * (2 * s) ^ n + s * (2 * s) ^ n := add_le_add hA hB
      _ = _ := by ring

open Classical in
/-- **A path without repeated lines is such a word.** Let the function `ξ` change by at most one on
a step and not at all on free lines. A path that does not end on a free line is a word with `n`
steps along other lines, where `n` is at least the difference of `ξ`. -/
theorem exists_mem_freeWords {steps : Finset V} {ξ : V → ℤ}
    (hξ : ∀ u, ∀ x ∈ steps, ξ (u + x) ≤ ξ u + 1) (hξJ : ∀ u x, J s(u, u + x) → ξ (u + x) = ξ u)
    (hσ : ∀ u x, J s(u, u + x) → x = σ u) (N : ℕ) : ∀ l : List V, l.length ≤ N → ∀ u,
      (∀ x ∈ l, x ∈ steps) → (stepEdges u l).Nodup → (∀ e, J e → u + l.sum ∉ e) →
        ∃ n ≤ l.length, l ∈ freeWords J σ steps n u ∧ ξ (u + l.sum) ≤ ξ u + n := by
  induction N with
  | zero =>
    intro l hl u _ _ _
    obtain rfl := List.length_eq_zero_iff.1 (by omega : l.length = 0)
    exact ⟨0, le_rfl, by simp [freeWords], by simp⟩
  | succ N ih =>
    intro l hl u hsteps hnd hend
    match l, hl, hsteps, hnd, hend with
    | [], _, _, _, _ => exact ⟨0, le_rfl, by simp [freeWords], by simp⟩
    | x :: l, hl, hsteps, hnd, hend =>
      rw [stepEdges_cons, List.nodup_cons] at hnd
      have hx := hsteps x List.mem_cons_self
      have hsum : u + (x :: l).sum = u + x + l.sum := by rw [List.sum_cons, add_assoc]
      rw [hsum] at hend ⊢
      by_cases hJ : J s(u, u + x)
      · -- a free line, followed by a line that is not free
        obtain rfl := hσ u x hJ
        match l, hl, hsteps, hnd, hend with
        | [], _, _, _, hend => exact absurd (by simp) (hend _ hJ)
        | y :: l, hl, hsteps, hnd, hend =>
          rw [stepEdges_cons] at hnd
          have hy := hsteps y (by simp)
          have hJ' : ¬ J s(u + σ u, u + σ u + y) := by
            intro h
            have h2 : J s(u + σ u, u + σ u + -σ u) := by
              rwa [add_neg_cancel_right, Sym2.eq_swap]
            have h3 : y = -σ u := (hσ _ _ h).trans (hσ _ _ h2).symm
            refine hnd.1 ?_
            rw [h3, add_neg_cancel_right, Sym2.eq_swap]
            exact List.mem_cons_self
          have hsum' : u + σ u + (y :: l).sum = u + σ u + y + l.sum := by
            rw [List.sum_cons, ← add_assoc]
          rw [hsum'] at hend ⊢
          obtain ⟨n, hn, hmem, hle⟩ := ih l (by simp at hl; omega) (u + σ u + y)
            (fun z hz => hsteps z (by simp [hz])) (List.nodup_cons.1 hnd.2).2 hend
          refine ⟨n + 1, by simp; omega, ?_, ?_⟩
          · rw [freeWords, mem_union]
            exact Or.inr (mem_biUnion.2 ⟨y, mem_filter.2 ⟨hy, hJ'⟩, mem_image.2 ⟨l, hmem, rfl⟩⟩)
          · have h4 := hξ (u + σ u) y hy
            have h5 := hξJ u _ hJ
            push_cast
            linarith
      · obtain ⟨n, hn, hmem, hle⟩ := ih l (by simp at hl; omega) (u + x)
          (fun z hz => hsteps z (by simp [hz])) hnd.2 hend
        refine ⟨n + 1, by simp; omega, ?_, ?_⟩
        · rw [freeWords, mem_union]
          exact Or.inl (mem_biUnion.2 ⟨x, mem_filter.2 ⟨hx, hJ⟩, mem_image.2 ⟨l, hmem, rfl⟩⟩)
        · have h4 := hξ u x hx
          push_cast
          linarith

variable (J)

/-- A wrong correction that is optimal if errors on free lines may be added to the faults. -/
def FreeBiased [DecidableEq ι] (ε : Sym2 V → ℝ) (Φ : Finset ι) : Prop :=
  ∃ (Φ' : Finset ι) (n : ι → F2), (∀ μ ∈ Φ', μ ∈ Φ ∨ ∃ e, G.lab μ = some e ∧ J e) ∧
    P.IsBiased (G.linkCost ε) 0 (F2.indicator Φ') n

variable {J}

open Classical in
/-- **The threshold bound with free lines.** -/
theorem prob_freeBiased_le [DecidableEq ι] {steps : Finset V}
    (hsteps : ∀ μ u v, G.lab μ = some s(u, v) → v - u ∈ steps)
    (hε0 : ∀ μ e, G.lab μ = some e → 0 < ε e) (hεJ : ∀ e, J e → ε e = 1)
    (hAB : ∀ v ∈ G.A, v ∉ G.B)
    {S : Finset V} (hS : ∀ a ∈ G.A, ∀ μ e, G.lab μ = some e → a ∈ e → a ∈ S) {ξ : V → ℤ}
    (hξ : ∀ u, ∀ x ∈ steps, ξ (u + x) ≤ ξ u + 1) (hξJ : ∀ u x, J s(u, u + x) → ξ (u + x) = ξ u)
    (hσ : ∀ u x, J s(u, u + x) → x = σ u) (hJB : ∀ e, J e → ∀ v ∈ G.B, v ∉ e) {d : ℕ}
    (hξA : ∀ a ∈ S, ξ a ≤ 0) (hξB : ∀ v ∈ G.B, (d : ℤ) ≤ ξ v)
    {w : Finset ι → ℝ} {q : ι → ℝ} (hw : IsLocalStochastic w q) {κ : ℝ} (hκ : 1 ≤ κ)
    (hrate : ∀ e, ¬ J e → linkRate G.lab q e ≤ G.boundaryFactor κ e * ε e) {s : ℝ}
    (hs : ∀ u, ∑ x ∈ steps with ¬ J s(u, u + x), 2 * √(ε s(u, u + x)) ≤ s)
    (h1 : ∀ e, freeWeight J ε e ≤ 1) (hs0 : 0 ≤ s) (hs1 : 2 * s < 1) :
    eventProb w (G.FreeBiased J ε) ≤ #S * (κ ^ 2 * ((2 * s) ^ d / (1 - 2 * s))) := by
  -- the event for one walk
  set W : V → List V → Finset ι → Prop := fun a l Φ =>
    ((∀ e ∈ stepEdges a l, ∃ μ, G.lab μ = some e) ∧ (stepEdges a l).Nodup ∧
      ((stepEdges a l).toFinset.filter fun e => ∃ v ∈ e, v ∈ G.A ∪ G.B).card ≤ 2) ∧
    ∃ C ⊆ (stepEdges a l).toFinset.filter fun e => ¬ J e, (∀ e ∈ C, ∃ μ ∈ Φ, G.lab μ = some e) ∧
      2 * ∑ e ∈ C, Real.log (ε e) ≤
        ∑ e ∈ (stepEdges a l).toFinset.filter fun e => ¬ J e, Real.log (ε e) + 0 with hW
  have hcase : ∀ Φ, G.FreeBiased J ε Φ → ∃ a ∈ S, ∃ n ∈ Icc d (Fintype.card ι),
      ∃ l ∈ freeWords J σ steps n a, W a l Φ := by
    rintro Φ ⟨Φ', n, hΦ', hb⟩
    obtain ⟨a, ha, ⟨μ, e, hμ, hae⟩, l, hl, hend, -, hl0, hlN, hlk, hnd, hT, C, hCE, hCΦ, hC⟩ :=
      G.exists_biased_path_end hsteps hAB hb
    have haS := hS a ha μ e hμ hae
    obtain ⟨n, hn, hmem, hle⟩ := exists_mem_freeWords (J := J) (σ := σ) hξ hξJ hσ l.length l le_rfl
      a hl hnd fun e he => hJB e he _ hend
    refine ⟨a, haS, n, mem_Icc.2 ⟨?_, hn.trans hlN⟩, l, hmem, ⟨hlk, hnd, hT⟩,
      C.filter fun e => ¬ J e, filter_subset_filter _ hCE, fun e he => ?_, ?_⟩
    · have h2 := hξA a haS
      have h3 := hξB _ hend
      omega
    · obtain ⟨μ, hμ, hlab⟩ := hCΦ e (mem_filter.1 he).1
      rcases hΦ' μ hμ with h | ⟨e', he', hJ⟩
      · exact ⟨μ, h, hlab⟩
      · rw [hlab] at he'
        exact absurd (Option.some.inj he' ▸ hJ) (mem_filter.1 he).2
    · have hfree : ∀ E : Finset (Sym2 V), ∑ e ∈ E, Real.log (ε e) =
          ∑ e ∈ E.filter fun e => ¬ J e, Real.log (ε e) := fun E =>
        (sum_subset (filter_subset _ _) fun e he hne => by
          have hJ : J e := by
            by_contra h
            exact hne (mem_filter.2 ⟨he, h⟩)
          rw [hεJ e hJ, Real.log_one]).symm
      rwa [hfree C, hfree (stepEdges a l).toFinset] at hC
  -- the probability of the event for one walk
  have hwalk : ∀ a l, eventProb w (W a l) ≤
      κ ^ 2 * ((stepEdges a l).map (freeWeight J ε)).prod := by
    intro a l
    have hnn : 0 ≤ ((stepEdges a l).map (freeWeight J ε)).prod := List.prod_nonneg fun y hy => by
      obtain ⟨e, -, rfl⟩ := List.mem_map.1 hy
      exact freeWeight_nonneg e
    by_cases hg : (∀ e ∈ stepEdges a l, ∃ μ, G.lab μ = some e) ∧ (stepEdges a l).Nodup ∧
        ((stepEdges a l).toFinset.filter fun e => ∃ v ∈ e, v ∈ G.A ∪ G.B).card ≤ 2
    · have h2 := prob_biased_set_le hw G.lab hκ (δ := 0)
        (E := (stepEdges a l).toFinset.filter fun e => ¬ J e) (ρ := ε)
        (T := fun e => ∃ v ∈ e, v ∈ G.A ∪ G.B)
        (fun e he => by
          obtain ⟨μ, hμ⟩ := hg.1 e (List.mem_toFinset.1 (mem_filter.1 he).1)
          exact hε0 μ e hμ)
        (fun e he => hrate e (mem_filter.1 he).2)
        ((card_le_card (filter_subset_filter _ (filter_subset _ _))).trans hg.2.2)
      refine (eventProb_mono hw.nonneg fun Φ h => h.2).trans (h2.trans_eq ?_)
      rw [zero_div, Real.exp_zero, one_mul, prod_filter, ← List.prod_toFinset _ hg.2.1]
      congr 1
      refine prod_congr rfl fun e _ => ?_
      unfold freeWeight
      by_cases hJ : J e <;> simp [hJ]
    · rw [eventProb_eq_zero fun Φ h => hg h.1]
      positivity
  refine (eventProb_le_sum hw.nonneg S _ hcase
    (b := fun _ => κ ^ 2 * ((2 * s) ^ d / (1 - 2 * s))) fun a _ => ?_).trans_eq
      (by rw [sum_const, nsmul_eq_mul])
  refine (eventProb_le_sum hw.nonneg _ _ (fun Φ h => h) (b := fun n => κ ^ 2 * (2 * s) ^ n)
    fun n _ => ?_).trans ?_
  · refine (eventProb_le_sum hw.nonneg _ _ (fun Φ h => h) fun l _ => hwalk a l).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_freeWords_le hs h1 n a) (by positivity)
  · rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∑ n ∈ Icc d (Fintype.card ι), (2 * s) ^ n
        = ∑ n ∈ Ico d (Fintype.card ι + 1), (2 * s) ^ n :=
          sum_congr (by ext n; simp only [mem_Icc, mem_Ico]; omega) fun _ _ => rfl
      _ ≤ _ := geom_sum_Ico_le_of_lt_one (by positivity) hs1

end MatchingGraph
