/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepRule.Async.Trace

/-!
# Blocks in space and time for the asynchronous dynamics

Time is divided into blocks of `B` rounds, and the torus `(ℤ/L)^d` into `n^d` boxes with sides
`⌊L/n⌋` or `⌈L/n⌉`: the coordinate `z` belongs to the interval `⌊z n / L⌋`. The boxes with a marked
vertex at the end of a block form a system with excuses in the sense of `System`. In units of the
boxes the gain is `1` and all displacements are at most `K`.

* `Bad`: the local events in one block, for one vertex, that prevent the excuses.
* `blockSystem`: the system of boxes.
* `block_explains`: **the conditions for explanations**, with constants that depend only on `d` and
  `K`.
-/

open Finset

namespace SweepRule.Dim

variable {d L : ℕ}

/-! ### Boxes -/

/-- The box of a point of the infinite lattice. -/
def box (L n : ℕ) (x : Fin d → ℤ) : Fin d → ℤ := fun i => x i * n / L

theorem box_mono {n : ℕ} {x y : Fin d → ℤ} {i : Fin d} (h : y i ≤ x i) :
    box L n y i ≤ box L n x i := by
  unfold box
  rcases L.eq_zero_or_pos with rfl | hL
  · simp
  · exact Int.ediv_le_ediv (by exact_mod_cast hL)
      (mul_le_mul_of_nonneg_right h (Int.natCast_nonneg n))

/-- Points at a distance of at least `L / n` are in different boxes. -/
theorem box_lt (hL : 0 < L) {n s : ℕ} (hs : L ≤ s * n) {x y : Fin d → ℤ} {i : Fin d}
    (h : y i + s ≤ x i) : box L n y i + 1 ≤ box L n x i := by
  have hL' : (0 : ℤ) < L := by exact_mod_cast hL
  have hs' : (L : ℤ) ≤ s * n := by exact_mod_cast hs
  unfold box
  rw [Int.le_ediv_iff_mul_le hL']
  have h1 := Int.ediv_mul_le (y i * n) hL'.ne'
  have h2 := mul_le_mul_of_nonneg_right h (Int.natCast_nonneg n)
  linarith

/-- The distance of boxes. -/
theorem box_le (hL : 0 < L) {n D K : ℕ} (hK : D * n + L ≤ K * L) {x y : Fin d → ℤ} {i : Fin d}
    (h : x i ≤ y i + D) : box L n x i ≤ box L n y i + K := by
  have hL' : (0 : ℤ) < L := by exact_mod_cast hL
  have hK' : (D : ℤ) * n + L ≤ K * L := by exact_mod_cast hK
  unfold box
  rw [← Int.lt_add_one_iff, Int.ediv_lt_iff_lt_mul hL']
  have h1 := Int.lt_ediv_add_one_mul_self (y i * n) hL'
  have h2 := mul_le_mul_of_nonneg_right h (Int.natCast_nonneg n)
  linarith

/-! ### Points of space-time with a larger range -/

/-- Points with a distance of at most `K` in every coordinate and `1` in time. -/
def rangeGraph (d K : ℕ) : SimpleGraph (ℕ × (Fin d → ℤ)) where
  Adj p q := p ≠ q ∧ (p.1 ≤ q.1 + 1 ∧ q.1 ≤ p.1 + 1) ∧ ∀ i, |p.2 i - q.2 i| ≤ K
  symm := ⟨fun p q h => ⟨h.1.symm, h.2.1.symm, fun i => by rw [abs_sub_comm]; exact h.2.2 i⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The cost of a link with coordinates of at most `K`. -/
theorem linkCost_range {K : ℕ} (a b : ℕ × (Fin d → ℤ)) (h : ∀ i, |a.2 i - b.2 i| ≤ K) :
    LinkCost (fun k z => height k z.2) (K * d) a b := by
  intro P _
  rw [Fintype.sum_option]
  simp only [height]
  have hc : ∑ _i : Fin d, (-K : ℤ) = -(K * d) := by simp; ring
  rw [← hc]
  split_ifs with hP
  · rw [← sum_neg_distrib, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have := abs_le.1 (h i)
    split_ifs <;> linarith
  · rw [← sum_neg_distrib, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have := abs_le.1 (h i)
    split_ifs <;> linarith

/-! ### The system of boxes -/

section

variable (A : ℕ → Vertex d L → Finset (Fin d) → Prop) (N : ℕ → Cell d L → F2) (g R : ℕ)

/-- The local events between the times `a` and `b` that prevent the excuses of `x`: a slow path, a
fast path, or an error near. They do not depend on the marks. -/
def Bad (a b : ℕ) (x : Fin d → ℤ) : Prop :=
  Slow A a g x b ∨ (∃ y : Fin d → ℤ, (∀ i, y i ≤ x i ∧ x i ≤ y i + g) ∧ Fast A a R y b) ∨
    ¬ Quiet (L := L) N a b x (g + R)

end

variable {A : ℕ → Vertex d L → Finset (Fin d) → Prop} [∀ t v S, Decidable (A t v S)]
  {N : ℕ → Cell d L → F2} {g R a b : ℕ}

/-- **The excuses of a marked vertex that is not bad.** -/
theorem exists_block_excuses (hd : 2 ≤ d) (hab : a ≤ b) {x : Fin d → ℤ}
    (hx : MarkedAt A N b x) (hB : ¬ Bad A N g R a b x) :
    (∀ k, ∃ y, MarkedAt A N a y ∧ y k = x k ∧ ∀ i, y i ≤ x i ∧ x i ≤ y i + (g + R : ℕ)) ∧
      ∃ y, MarkedAt A N a y ∧ (g : ℤ) ≤ ∑ i, (x i - y i) ∧
        ∀ i, y i ≤ x i ∧ x i ≤ y i + (g + R : ℕ) := by
  unfold Bad at hB
  push Not at hB
  obtain ⟨h1, h2, h3⟩ := hB
  have hq : ∀ {b' : ℕ} {y : Fin d → ℤ} {ρ : ℕ}, b' ≤ b → (∀ i, y i ≤ x i ∧ x i ≤ y i + g) →
      ρ ≤ R → Quiet (L := L) N a b' y ρ := fun hb hy hρ t ht1 ht2 z hz =>
    h3 t ht1 (ht2.trans_le hb) z fun i => by
      have e1 := hy i
      have e2 := hz i
      have e3 : (_ : ℤ) ≤ R := Int.ofNat_le.2 hρ
      push_cast
      constructor <;> linarith
  have hself : ∀ i, x i ≤ x i ∧ x i ≤ x i + g := fun i =>
    ⟨le_rfl, by linarith [Int.natCast_nonneg g]⟩
  refine ⟨fun k => ?_, ?_⟩
  · obtain ⟨y, e1, e2, e3⟩ := (exists_stay hab k (hq le_rfl hself le_rfl) hx).resolve_left
      (h2 x hself)
    refine ⟨y, e1, e2, fun i => ⟨(e3 i).1, ?_⟩⟩
    push_cast
    linarith [(e3 i).2, Int.natCast_nonneg g]
  · have hq0 : Quiet (L := L) N a b x g := fun t ht1 ht2 z hz => h3 t ht1 ht2 z fun i => by
      push_cast
      exact ⟨(hz i).1, by linarith [(hz i).2, Int.natCast_nonneg R]⟩
    obtain ⟨s, y, e1, e2, e3, e4, e5⟩ := (exists_descend hd hab hq0 hx).resolve_left h1
    obtain ⟨y', f1, -, f3⟩ := (exists_stay e1 ⟨0, by omega⟩ (hq e2 e4 le_rfl) e3).resolve_left
      fun h => h2 y e4 (h.mono e2)
    refine ⟨y', f1, e5.trans (sum_le_sum fun i _ => ?_), fun i => ?_⟩
    · linarith [(f3 i).1]
    · push_cast
      constructor <;> linarith [(e4 i).1, (e4 i).2, (f3 i).1, (f3 i).2]

variable (A N g R) in
/-- The boxes that are bad in the block before the time `m`. -/
def badBoxes (n B : ℕ) : ℕ → Set (Fin d → ℤ)
  | 0 => ∅
  | m + 1 => {c | ∃ x, box L n x = c ∧ Bad A N g R (m * B) ((m + 1) * B) x}

variable (A N g R) in
/-- The boxes with a marked vertex at the end of the block `m`, and the bad boxes. -/
def occBoxes (n B m : ℕ) : Set (Fin d → ℤ) :=
  {c | ∃ x, box L n x = c ∧ MarkedAt A N (m * B) x} ∪ badBoxes A N g R n B m

/-- The excuses of a box, by one displacement for every function. -/
theorem exists_box_excuse (hd : 2 ≤ d) (hL : 0 < L) {n B K s : ℕ} (hs : L ≤ s * n)
    (hg : d * s ≤ g) (hK : (g + R) * n + L ≤ K * L) (m : ℕ) (c : Fin d → ℤ)
    (k : Option (Fin d)) : ∃ c' : Fin d → ℤ, (∀ i, |c' i - c i| ≤ K) ∧
      (c ∈ occBoxes A N g R n B (m + 1) → c ∉ badBoxes A N g R n B (m + 1) →
        c' ∈ occBoxes A N g R n B m ∧ height k c + (if k = none then 1 else 0) ≤ height k c') := by
  by_cases h : c ∈ occBoxes A N g R n B (m + 1) ∧ c ∉ badBoxes A N g R n B (m + 1)
  swap
  · exact ⟨c, by simp, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  obtain ⟨h1, h2⟩ := h
  obtain ⟨x, rfl, hx⟩ := h1.resolve_right h2
  obtain ⟨e1, e2⟩ := exists_block_excuses hd (Nat.mul_le_mul_right B m.le_succ) hx
    fun hB => h2 ⟨x, rfl, hB⟩
  have hnear : ∀ {y : Fin d → ℤ}, (∀ i, y i ≤ x i ∧ x i ≤ y i + (g + R : ℕ)) →
      ∀ i, |box L n y i - box L n x i| ≤ K := fun hy i => by
    have f1 := box_mono (L := L) (n := n) (hy i).1
    have f2 := box_le hL hK (hy i).2
    rw [abs_le]
    constructor <;> linarith
  cases k with
  | some k =>
    obtain ⟨y, hy, hk, hb⟩ := e1 k
    refine ⟨box L n y, hnear hb, fun _ _ => ⟨.inl ⟨y, rfl, hy⟩, ?_⟩⟩
    simp [height, box, hk]
  | none =>
    obtain ⟨y, hy, hsum, hb⟩ := e2
    refine ⟨box L n y, hnear hb, fun _ _ => ⟨.inl ⟨y, rfl, hy⟩, ?_⟩⟩
    -- one coordinate has decreased by at least `s`
    obtain ⟨i, hi⟩ : ∃ i, y i + s ≤ x i := by
      by_contra! hc
      have f1 : ∑ i, (x i - y i) < ∑ _i : Fin d, (s : ℤ) :=
        sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, mem_univ _⟩ fun i _ => by linarith [hc i]
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at f1
      have f2 : (d : ℤ) * s ≤ g := by exact_mod_cast hg
      linarith
    have f3 : ∑ i, box L n y i < ∑ i, box L n x i :=
      sum_lt_sum (fun i _ => box_mono (hb i).1)
        ⟨i, mem_univ _, by linarith [box_lt (d := d) hL hs hi]⟩
    simp only [height, ite_true]
    linarith

/-- The parameters of the boxes: `n` boxes in every direction with a side of at most `s`, a gain
`g`, paths of `R` steps, and links of at most `K` boxes. -/
structure Params (d L n s g R K : ℕ) : Prop where
  two_le : 2 ≤ d
  pos : 0 < L
  side : L ≤ s * n
  gain : d * s ≤ g
  range : (g + R) * n + L ≤ K * L

variable {n s K : ℕ}

/-- A chosen excuse of a box. -/
noncomputable def boxExcuse (h : Params d L n s g R K) (B m : ℕ) (c : Fin d → ℤ)
    (k : Option (Fin d)) : Fin d → ℤ :=
  (exists_box_excuse (A := A) (N := N) (B := B) h.two_le h.pos h.side h.gain h.range m c k).choose

theorem boxExcuse_spec (h : Params d L n s g R K) (B m : ℕ) (c : Fin d → ℤ)
    (k : Option (Fin d)) :
    (∀ i, |boxExcuse (A := A) (N := N) h B m c k i - c i| ≤ K) ∧
      (c ∈ occBoxes A N g R n B (m + 1) → c ∉ badBoxes A N g R n B (m + 1) →
        boxExcuse (A := A) (N := N) h B m c k ∈ occBoxes A N g R n B m ∧
          height k c + (if k = none then 1 else 0) ≤
            height k (boxExcuse (A := A) (N := N) h B m c k)) :=
  (exists_box_excuse (A := A) (N := N) (B := B) h.two_le h.pos h.side h.gain h.range m c
    k).choose_spec

variable (A N) in
/-- **The system of boxes.** -/
noncomputable def blockSystem (h : Params d L n s g R K) (B : ℕ) :
    System (Fin d → ℤ) (Option (Fin d)) where
  occ := occBoxes A N g R n B
  noise := badBoxes A N g R n B
  exc := boxExcuse (A := A) (N := N) h B
  occ_zero c hc := by
    refine hc.resolve_left ?_
    rintro ⟨x, -, i, hi⟩
    rw [zero_mul, show asyncErrors A N 0 = 0 from rfl, boundary_zero] at hi
    simp at hi
  exc_mem m c k h1 h2 := ((boxExcuse_spec h B m c k).2 h1 h2).1

/-- **The conditions for explanations.** -/
theorem block_explains (h : Params d L n s g R K) (B m : ℕ) :
    (blockSystem A N h B).Explains (rangeGraph d (2 * K)) height ((2 * K : ℕ) * d) m where
  sum_nonpos x := (sum_height x).le
  arrow c k _ := by
    refine ⟨fun h => by simpa using congrArg Prod.fst h, ⟨by simp only; omega, le_rfl⟩,
      fun i => ((boxExcuse_spec h B m c k).1 i).trans ?_⟩
    push_cast
    linarith [Int.natCast_nonneg K]
  fork c k k' _ hne := by
    refine ⟨fun h' => hne (congrArg Prod.snd h'), ⟨by simp, by simp⟩, fun i => ?_⟩
    have h1 := (boxExcuse_spec (A := A) (N := N) h B m c k).1 i
    have h2 := (boxExcuse_spec (A := A) (N := N) h B m c k').1 i
    change |boxExcuse (A := A) (N := N) h B m c k i - boxExcuse (A := A) (N := N) h B m c k' i| ≤ _
    rw [abs_le] at *
    push_cast
    constructor <;> linarith
  cost c k k' _ := linkCost_range _ _ fun i => by
    have h1 := (boxExcuse_spec (A := A) (N := N) h B m c k).1 i
    have h2 := (boxExcuse_spec (A := A) (N := N) h B m c k').1 i
    change |boxExcuse (A := A) (N := N) h B m c k i - boxExcuse (A := A) (N := N) h B m c k' i| ≤ _
    rw [abs_le] at *
    push_cast
    constructor <;> linarith
  progress u hu := by
    have h1 := fun k => ((boxExcuse_spec (A := A) (N := N) h B m (u k) k).2 (hu k).1 (hu k).2).2
    have h2 := sum_le_sum fun k (_ : k ∈ univ) => h1 k
    rw [sum_add_distrib, sum_ite_eq' univ, ite_eq_left (mem_univ _)] at h2
    exact h2

end SweepRule.Dim
