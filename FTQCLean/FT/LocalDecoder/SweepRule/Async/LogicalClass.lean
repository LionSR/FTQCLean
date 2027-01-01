/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepRule.Async.Size
import FTQCLean.FT.LocalDecoder.SweepRule.HigherDimension.Threshold

/-!
# The logical class in the asynchronous dynamics

* `exists_box_of_change`: a face that changes during a block is near an occupied box.
* `trivial_blocks`: **without a crowded walk of bad boxes the logical class is preserved** from
  block to block.
* `decoder`: a decoder that uses only the syndrome. It closes the components of the marked vertices
  in small boxes. `decoder_correct`: it returns the class that is preserved.
-/

open Finset

namespace SweepRule.Dim

variable {d L : ℕ}

/-! ### The decoder -/

/-- The marked vertices of a syndrome. -/
def markSet (σ : Cell d L → F2) : Set (Vertex d L) := {v | Marked σ v}

theorem endsIn_markSet (σ : Cell d L → F2) : EndsIn σ (markSet σ) := fun _ _ h => marked_of_edge h

/-- Faces `D r` near `r` that close the component of `r` of the syndrome `σ`. -/
def Closing (s : ℕ) (σ : Cell d L → F2) (D : Vertex d L → Cell d L → F2) : Prop :=
  (∀ r, IsChain 2 (D r)) ∧ (∀ r c, D r c ≠ 0 → Near s r c.1) ∧
    ∀ r, boundary (D r) = part (markSet σ) σ r

open Classical in
/-- **The decoder.** The correction for the syndrome `σ`: every component of the marked vertices is
closed at a distance of at most `s`, if this is possible. A fixed function, by choice. -/
noncomputable def decoder [NeZero L] (s : ℕ) (σ : Cell d L → F2) : Cell d L → F2 :=
  if h : ∃ D, Closing s σ D then ∑ r, h.choose r else 0

theorem decoder_correct [NeZero L] {s : ℕ} (hL : 2 * s + 1 < L) {E : Cell d L → F2}
    (h : Trivial (markSet (boundary E)) s E) : E + decoder s (boundary E) ∈ boundaries d L := by
  obtain ⟨D, h1, h2, h3, h4⟩ := h
  have hex : ∃ D, Closing s (boundary E) D := ⟨D, h1, h2, h3⟩
  obtain ⟨e1, e2, e3⟩ := hex.choose_spec
  rw [decoder, dite_eq_left hex]
  set D' := hex.choose
  have h5 : ∑ r, (D r + D' r) ∈ boundaries d L := sum_mem fun r _ =>
    mem_boundaries_of_near hL (r := r) ((h1 r).add (e1 r)) (fun c hc => by
      by_cases h : D r c = 0
      · exact e2 r c fun h' => hc (by rw [Pi.add_apply, h, h', add_zero])
      · exact h2 r c h) (by
        rw [boundary_add, h3, e3]
        funext c
        exact F2.add_self _)
  have h6 := (boundaries d L).add_mem h4 h5
  rw [sum_add_distrib] at h6
  convert h6 using 1
  exact funext fun x => (show ∀ a b c : F2, a + c = a + b + (b + c) by decide) _ _ _

/-! ### Occupied boxes are periodic -/

variable {n g R K B M : ℕ} {A : ℕ → Vertex d L → Finset (Fin d) → Prop}
  {N : ℕ → Cell d L → F2}

theorem Bad.add_mul {a b : ℕ} {x : Fin d → ℤ} (h : Bad A N g R a b x) (w : Fin d → ℤ) :
    Bad A N g R a b (x + fun i => (L : ℤ) * w i) := by
  rcases h with h | ⟨y, hy, h⟩ | h
  · exact .inl (h.proj (proj_add_mul L x w).symm)
  · refine .inr (.inl ⟨y + fun i => (L : ℤ) * w i, fun i => ?_, h.proj (proj_add_mul L y w).symm⟩)
    have := hy i
    simp only [Pi.add_apply]
    constructor <;> linarith
  · refine .inr (.inr fun hq => h fun t h1 h2 y hy => ?_)
    rw [← proj_add_mul L y w]
    refine hq t h1 h2 _ fun i => ?_
    have := hy i
    simp only [Pi.add_apply]
    constructor <;> linarith

variable [∀ t v S, Decidable (A t v S)]

theorem occBoxes_add_mul (hL : 0 < L) {m : ℕ} {c : Fin d → ℤ} (hc : c ∈ occBoxes A N g R n B m)
    (w : Fin d → ℤ) : (c + fun i => (n : ℤ) * w i) ∈ occBoxes A N g R n B m := by
  rcases hc with ⟨x, rfl, hx⟩ | hc
  · refine .inl ⟨_, box_add_mul hL n x w, ?_⟩
    unfold MarkedAt
    rwa [proj_add_mul]
  · cases m with
    | zero => exact absurd hc (Set.notMem_empty _)
    | succ m =>
      obtain ⟨x, rfl, hx⟩ := hc
      exact .inr ⟨_, box_add_mul hL n x w, hx.add_mul w⟩

variable (n g R K B A N) in
/-- The points near an occupied box of the blocks `m` or `m + 1`. -/
def region (m : ℕ) : Set (Fin d → ℤ) :=
  {x | ∃ c ∈ occBoxes A N g R n B m ∪ occBoxes A N g R n B (m + 1), ∀ i, |box L n x i - c i| ≤ K}

theorem mem_region_of_proj (hL : 0 < L) {m : ℕ} {x : Fin d → ℤ}
    (h : proj L x ∈ proj L '' region n g R K B A N m) : x ∈ region n g R K B A N m := by
  obtain ⟨y, ⟨c, hc, hy⟩, h⟩ := h
  obtain ⟨w, rfl⟩ := exists_of_proj_eq h.symm
  refine ⟨c + fun i => (n : ℤ) * w i, hc.imp (fun h => occBoxes_add_mul hL h w)
    fun h => occBoxes_add_mul hL h w, fun i => ?_⟩
  rw [box_add_mul hL, Pi.add_apply, Pi.add_apply, add_sub_add_right_eq_sub]
  exact hy i

/-- **The region of a block has small components.** -/
theorem spread_region {s' l m s : ℕ} (h : Params d L n s' g R K) (hnL : n ≤ L) (hl : 0 < l)
    (hn : 2 * l ≤ n) (hm : m + 1 ≤ M) (hs : (2 * K + l + 1) * L ≤ (s + 1) * n)
    (hC : ¬ Crowded (badUpTo n g R B M A N) (boxRate d K) l) :
    Spread (proj L '' region n g R K B A N m) s := by
  have hL := h.pos
  intro u v hu huv
  obtain ⟨x, rfl⟩ := exists_lift u
  obtain ⟨y, rfl, hp⟩ := exists_lift_path huv rfl
  choose! c hc hcx using fun z (hz : z ∈ region n g R K B A N m) => hz
  have hx := mem_region_of_proj hL hu
  have hpath : Relation.ReflTransGen (NextBox n g R K B A N m) (c x) (c y) := by
    refine Relation.ReflTransGen.lift c (fun a b hab => ?_) _ _ hp
    have ha := mem_region_of_proj hL hab.1
    have hb := mem_region_of_proj hL hab.2.1
    refine ⟨hc a ha, hc b hb, fun i => ?_⟩
    have e1 := abs_le.1 (hab.2.2 i)
    have e2 := abs_le.1 (hcx a ha i)
    have e3 := abs_le.1 (hcx b hb i)
    have e4 := box_le hL (n := n) (D := 1) (K := 2) (by omega) (x := a) (y := b) (i := i) (by
      push_cast; linarith)
    have e5 := box_le hL (n := n) (D := 1) (K := 2) (by omega) (x := b) (y := a) (i := i) (by
      push_cast; linarith)
    rw [abs_le]
    push_cast at e4 e5
    constructor <;> linarith
  have hy : y ∈ region n g R K B A N m := by
    rcases Relation.ReflTransGen.cases_tail hp with h' | ⟨z, -, hz⟩
    exacts [h' ▸ hx, mem_region_of_proj hL hz.2.1]
  refine ⟨y - x, fun i => ?_, by funext i; simp [proj]⟩
  have e1 := short_path h hl hn hm hC (hc x hx) hpath i
  have e2 := abs_le.1 (hcx x hx i)
  have e3 := abs_le.1 (hcx y hy i)
  have e0 := abs_le.1 (show |c x i - c y i| ≤ l by linarith [abs_nonneg (c x i - c y i)])
  have hL' : (0 : ℤ) < L := by exact_mod_cast hL
  have hs' : ((2 * K + l + 1 : ℤ)) * L ≤ (s + 1) * n := by exact_mod_cast hs
  -- the distance of points from the distance of their boxes
  have key : ∀ a b : Fin d → ℤ, box L n b i - box L n a i ≤ 2 * K + l → b i - a i ≤ s := by
    intro a b hab
    by_contra! hlt
    have f1 := Int.lt_ediv_add_one_mul_self (b i * n) hL'
    have f2 := Int.ediv_mul_le (a i * n) hL'.ne'
    have f3 := mul_le_mul_of_nonneg_right (show (s : ℤ) + 1 ≤ b i - a i by omega)
      (Int.natCast_nonneg n)
    have f4 := mul_le_mul_of_nonneg_right hab hL'.le
    unfold box at f4
    linarith
  rw [Pi.sub_apply, abs_le]
  exact ⟨by linarith [key y x (by linarith)], key x y (by linarith)⟩

/-! ### Faces that change -/

/-- **A face that changes in a block is near an occupied box.** -/
theorem exists_box_of_change (hd : 0 < d) (hN : ∀ t, IsChain 2 (N t)) {m : ℕ} {x : Fin d → ℤ}
    {S : Finset (Fin d)} (hne : asyncErrors A N ((m + 1) * B) (proj L x, S) ≠
      asyncErrors A N (m * B) (proj L x, S)) : ∃ y : Fin d → ℤ,
        box L n y ∈ occBoxes A N g R n B m ∪ occBoxes A N g R n B (m + 1) ∧
          ∀ i, y i ≤ x i ∧ x i ≤ y i + R := by
  by_cases hB : Bad A N g R (m * B) ((m + 1) * B) x
  · exact ⟨x, .inr (.inr ⟨x, rfl, hB⟩), fun i => ⟨le_rfl, by linarith [Int.natCast_nonneg R]⟩⟩
  -- the round in which the face changes
  obtain ⟨t, h1, h2, h3⟩ : ∃ t, m * B ≤ t ∧ t < (m + 1) * B ∧
      asyncErrors A N (t + 1) (proj L x, S) ≠ asyncErrors A N t (proj L x, S) := by
    by_contra! hc
    have : ∀ k, m * B + k ≤ (m + 1) * B →
        asyncErrors A N (m * B + k) (proj L x, S) = asyncErrors A N (m * B) (proj L x, S) := by
      intro k
      induction k with
      | zero => exact fun _ => rfl
      | succ k ih =>
        exact fun hk => (hc _ (Nat.le_add_right _ k) hk).trans (ih (Nat.le_of_succ_le hk))
    have h := this B (by rw [add_mul, one_mul])
    exact hne (by rwa [show m * B + B = (m + 1) * B by ring] at h)
  have hB' := hB
  unfold Bad at hB'
  push Not at hB'
  have hq : ∀ ρ ≤ g + R, Quiet (L := L) N (m * B) ((m + 1) * B) x ρ := fun ρ hρ t ht ht' z hz =>
    hB'.2.2 t ht ht' z fun i => ⟨(hz i).1, (hz i).2.trans (by
      have : (ρ : ℤ) ≤ (g + R : ℕ) := by exact_mod_cast hρ
      linarith)⟩
  have hF := (hq 0 (by omega)).self h1 h2
  have hT : ¬ Touched (N t) 0 (proj L x) := fun h =>
    hF ⟨∅, by simp, by rwa [shift_empty, sub_zero]⟩
  have hN0 : N t (proj L x, S) = 0 := by
    by_contra h0
    exact hT (.inr ⟨S, ∅, hN t _ h0, empty_subset _, by rwa [shift_empty, sub_zero]⟩)
  -- its corner is marked before this round
  have hm : MarkedAt A N t x := by
    have h4 : asyncErrors A N (t + 1) = asyncErrors A N t + N t +
      correction (asyncRule (A t)) (boundary (asyncErrors A N t + N t) + 0) := rfl
    rw [h4, Pi.add_apply, Pi.add_apply, hN0, add_zero] at h3
    have h5 : correction (asyncRule (A t)) (boundary (asyncErrors A N t + N t) + 0) (proj L x, S) ≠
        0 := fun h0 => h3 (by rw [h0, add_zero])
    unfold correction at h5
    split_ifs at h5 with hS
    · obtain ⟨i, hi⟩ := card_pos.1 (show 0 < #S by have : #S = 2 := hS; omega)
      have h6 := (of_asyncRule_ne_zero h5).2 i hi
      rw [(record_eq hT i).1] at h6
      exact (marked_of_edge h6).1
    · exact absurd rfl h5
  rcases exists_stay (R := R) h1 ⟨0, hd⟩ (fun r hr hr' => hq R (by omega) r hr (hr'.trans h2)) hm
    with h | ⟨y, hy, -, hyx⟩
  · exact absurd (h.mono h2.le) (hB'.2.1 x fun i => ⟨le_rfl, by linarith [Int.natCast_nonneg g]⟩)
  · exact ⟨y, .inl (.inl ⟨y, rfl, hy⟩), hyx⟩

variable [NeZero L]

/-- **The logical class is preserved from block to block.** -/
theorem trivial_blocks {s' l s : ℕ} (h : Params d L n s' g R K)
    (hK : (g + R + 2) * n + L ≤ K * L) (hnL : n ≤ L) (hN : ∀ t, IsChain 2 (N t)) (hl : 0 < l)
    (hn : 2 * l ≤ n) (hs : (2 * K + l + 1) * L ≤ (s + 1) * n) (hsL : 4 * s + 3 < L)
    (hC : ¬ Crowded (badUpTo n g R B M A N) (boxRate d K) l) : ∀ m ≤ M,
      Trivial (markSet (boundary (asyncErrors A N (m * B)))) s (asyncErrors A N (m * B)) := by
  have hL := h.pos
  -- points near a point in an occupied box
  have hnear : ∀ {m : ℕ} {x y : Fin d → ℤ},
      box L n y ∈ occBoxes A N g R n B m ∪ occBoxes A N g R n B (m + 1) →
      (∀ i, y i ≤ x i ∧ x i ≤ y i + (g + R + 2 : ℕ)) →
        proj L x ∈ proj L '' region n g R K B A N m := fun hy hx =>
    ⟨_, ⟨_, hy, fun i => by
      have e1 := box_mono (L := L) (n := n) (hx i).1
      have e2 := box_le hL hK (hx i).2
      rw [abs_le]
      constructor <;> linarith [Int.natCast_nonneg K]⟩, rfl⟩
  have hmark : ∀ m k, (k = m ∨ k = m + 1) →
      markSet (boundary (asyncErrors A N (k * B))) ⊆ proj L '' region n g R K B A N m := by
    intro m k hk v hv
    obtain ⟨x, rfl⟩ := exists_lift v
    refine hnear (y := x) ?_ fun i => ⟨le_rfl, by linarith [Int.natCast_nonneg (g + R + 2)]⟩
    rcases hk with rfl | rfl
    exacts [.inl (.inl ⟨x, rfl, hv⟩), .inr (.inl ⟨x, rfl, hv⟩)]
  intro m
  induction m with
  | zero => exact fun _ => by rw [zero_mul]; exact trivial_zero _ _
  | succ m ih =>
    intro hm
    have hX : asyncErrors A N ((m + 1) * B) = asyncErrors A N (m * B) +
        (asyncErrors A N (m * B) + asyncErrors A N ((m + 1) * B)) :=
      funext fun c => (show ∀ a b : F2, b = a + (a + b) by decide) _ _
    have hch : ∀ t, IsChain 2 (asyncErrors A N t) := isChain_errors hN
    have hends := endsIn_markSet (boundary (asyncErrors A N ((m + 1) * B)))
    have hsub := hmark m (m + 1) (.inr rfl)
    rw [hX] at hends hsub ⊢
    refine (ih (by omega)).step hsL (hch _) ((hch _).add (hch _))
      (spread_region h hnL hl hn hm hs hC) (hmark m m (.inl rfl)) hsub (endsIn_markSet _) hends
        fun v S hv => ?_
    obtain ⟨x, rfl⟩ := exists_lift v
    obtain ⟨y, hy, hyx⟩ := exists_box_of_change (g := g) (R := R) (n := n)
      (by have := h.two_le; omega) hN (m := m) (B := B) (x := x) (S := S) fun h0 => hv (by
        rw [Pi.add_apply, h0]
        exact F2.add_self _)
    refine ⟨hnear hy fun i => ⟨(hyx i).1, ?_⟩, fun j _ => ?_⟩
    · push_cast
      linarith [(hyx i).2, Int.natCast_nonneg g]
    · have hj : proj L x + e j = proj L (x + shiftZ {j}) := by
        funext i
        simp [proj, e, shiftZ, Pi.single_apply]
      refine hj ▸ hnear hy fun i => ?_
      have h1 := shiftZ_bounds {j} i
      rw [Pi.add_apply]
      push_cast
      constructor <;> linarith [(hyx i).1, (hyx i).2, Int.natCast_nonneg g]

end SweepRule.Dim
