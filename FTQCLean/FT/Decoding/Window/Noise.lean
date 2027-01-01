/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.SyndromePacking.BranchThreshold
import FTQCLean.FT.Decoding.PhaseSymmetry
import FTQCLean.Stabilizer.Convolutional.WindowCode

/-!
# Local stochastic noise on overlapping windows

Divide the layers into blocks of `L`, with window size `2L`. Every
layer in block `i` sees all of a common word of `L` letters assigned
only to that block. Thus requiring even one specific site in each of
several blocks fixes an independent random word in every touched block.

A balanced mask in each block can exploit this factor to hide a fault
and its complement on the path at the same local stochastic rate.
-/

open Finset Matrix SmallSetFlip SyndromePacking.BranchCode.Blocks

namespace WindowCode

variable {b M n k L m : ℕ} [NeZero M]

/-- Absolute position of digit `d` in the window starting at `t`. -/
def index (t : ℕ) (d : Fin M) :=
  d.val + M * (t / M) + if d.val < t % M then M else 0

theorem index_range (t : ℕ) (d : Fin M) : t ≤ index t d ∧ index t d < t + M := by
  have := Nat.mod_add_div t M
  have := Nat.mod_lt t (NeZero.pos M)
  unfold index
  split <;> omega

@[simp]
theorem digit_index (t : ℕ) (d : Fin M) : digit M (index t d) = d := by
  apply Fin.ext
  unfold index digit
  split <;> simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]

private theorem same_digit {i j : ℕ} (hi : i ≤ j) (hj : j < i + M)
    (hd : digit M i = digit M j) : i = j := by
  have he : i % M = j % M := congrArg Fin.val hd
  have := Nat.mod_add_div i M
  have := Nat.mod_add_div j M
  have := Nat.mul_le_mul_left M (Nat.div_le_div_right (c := M) hi)
  by_cases h : j / M ≤ i / M
  · have := Nat.mul_le_mul_left M h
    omega
  · have hh := Nat.mul_le_mul_left M (show i / M + 1 ≤ j / M by omega)
    rw [Nat.mul_add, Nat.mul_one] at hh
    omega

theorem index_digit {t j : ℕ} (h : t ≤ j) (h' : j < t + M) :
    index t (digit M j) = j := by
  have := index_range t (digit M j)
  rcases le_total (index t (digit M j)) j with hi | hi
  · exact same_digit hi (by omega) (digit_index _ _)
  · exact (same_digit hi (by omega) (digit_index _ _).symm).symm

/-- Read overlapping windows of one string. -/
def windows (M n : ℕ) (w : ℕ → ZMod b) (t : Fin n) (d : Fin M) := w (index t.val d)

theorem windows_route (w : ℕ → ZMod b) : Route (windows M n w) := by
  intro i j hij
  refine clear_eq.mpr fun d hd => ?_
  obtain ⟨hi, hi'⟩ := index_range i.val d
  have hn : i.val ≠ index i.val d := by
    intro h
    exact hd (by rw [h, digit_index])
  have hj := index_digit (M := M) (t := j.val) (j := index i.val d) (by omega) (by omega)
  rw [digit_index] at hj
  simp only [windows, hj]

/-- The string has one independently chosen word per block, offset by
`L` so the entire word is visible even at the ends of the block. -/
def source (u : Fin k → State b L) (j : ℕ) : ZMod b :=
  if h : j - L < k * L then
    let f : Fin (k * L) := ⟨j - L, h⟩
    u f.divNat f.modNat
  else 0

theorem source_read (u : Fin k → State b L) (i : Fin k) (a : Fin L) :
    source u (L + (finProdFinEquiv (i, a)).val) = u i a := by
  have he := congrArg (fun x : Fin k × Fin L => u x.1 x.2)
    (finProdFinEquiv.symm_apply_apply (i, a))
  simpa only [source, Nat.add_sub_cancel_left, dite_eq_left (finProdFinEquiv (i, a)).isLt,
    finProdFinEquiv_symm_apply] using he

def trajectory (u : Fin k → State b L) := windows (2 * L) (k * L) (source u)


/-- A nonempty prescribed mask may use the whole label space.
An untouched block receives no such credit. -/
structure MaskBudget (N : ℝ) (μ : Finset (Fin L) → ℝ) (p : ℝ) : Prop where
  nonneg : ∀ T, 0 ≤ μ T
  total : ∑ T, μ T = 1
  rate : 0 ≤ p
  bound : ∀ U, U ≠ ∅ → (∑ T with U ⊆ T, μ T) ≤ N * p ^ #U

/-- The single strip uses a full word of `L` symbols per label. -/
abbrev Budget (b : ℕ) (μ : Finset (Fin L) → ℝ) (p : ℝ) :=
  MaskBudget ((b : ℝ) ^ L) μ p

namespace MaskBudget

variable {I Q W : Type*} [Fintype I] [Fintype Q] {μ : Finset (Fin L) → ℝ} {p : ℝ}

abbrev Draw (I Q : Type*) (L : ℕ) := (I → Q) × (I → Finset (Fin L))

noncomputable def mass (μ : Finset (Fin L) → ℝ) (a : Draw I Q L) :=
  (∏ i, μ (a.2 i)) / (Fintype.card Q : ℝ) ^ Fintype.card I

theorem mass_nn (h : MaskBudget (Fintype.card Q) μ p) (a : Draw I Q L) :
    0 ≤ mass μ a :=
  div_nonneg (prod_nonneg fun _ _ => h.nonneg _) (by positivity)

theorem sum_mass [Nonempty Q] [DecidableEq I] (h : MaskBudget (Fintype.card Q) μ p) :
    ∑ a : Draw I Q L, mass μ a = 1 := by
  have he : ∑ A : I → Finset (Fin L), ∏ i, μ (A i) = 1 := by
    simpa only [h.total, prod_const_one] using (Fintype.prod_sum (fun _ : I => μ)).symm
  rw [Fintype.sum_prod_type]
  simp only [mass, ← Finset.sum_div, he, sum_const, card_univ, nsmul_eq_mul]
  rw [Fintype.card_fun, Nat.cast_pow, mul_one, div_self (by positivity)]

variable [Nonempty Q] [DecidableEq I]

private theorem packed (h : MaskBudget (Fintype.card Q) μ p) (u : I → Q)
    (T : I → Finset (Fin L)) :
    ∑ a ∈ Fintype.piFinset (fun i => if T i = ∅ then univ else {u i}) ×ˢ
        Fintype.piFinset (fun i => univ.filter (fun A => T i ⊆ A)),
      mass μ a ≤ p ^ (∑ i, #(T i)) := by
  have he : ∑ A ∈ Fintype.piFinset (fun i => univ.filter (fun A => T i ⊆ A)),
      ∏ i, μ (A i) = ∏ i, ∑ A with T i ⊆ A, μ A := by
    rw [prod_univ_sum]
  rw [sum_product]
  simp only [mass, ← Finset.sum_div, he, sum_const, nsmul_eq_mul]
  rw [Fintype.card_piFinset, Nat.cast_prod, div_le_iff₀ (by positivity),
    ← prod_mul_distrib, ← prod_pow_eq_pow_sum,
    show (Fintype.card Q : ℝ) ^ Fintype.card I = ∏ _ : I, (Fintype.card Q : ℝ) by simp,
    ← prod_mul_distrib]
  refine prod_le_prod₀ ?_ ?_
  · intro i _
    exact mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => h.nonneg _)
  · intro i _
    by_cases hi : T i = ∅
    · simp [hi, h.total]
    · rw [ite_eq_right hi, card_singleton, Nat.cast_one, one_mul, mul_comm (p ^ _)]
      exact h.bound _ hi

/-- Independent uniform labels and independent masks suffice. The map
to the actual fault set can depend jointly on all the labels. For any
possible set of prescribed sites, count their layer offsets by block.
Each touched block's label must be determined by those sites. -/
theorem assigned [DecidableEq W] (h : MaskBudget (Fintype.card Q) μ p)
    (E : Draw I Q L → Finset W) (T : Finset W → I → Finset (Fin L))
    (count : ∀ D a, D ⊆ E a → ∑ i, #(T D i) = #D)
    (marked : ∀ D a, D ⊆ E a → ∀ i, T D i ⊆ a.2 i)
    (determines : ∀ D a a', D ⊆ E a → D ⊆ E a' → ∀ i, T D i ≠ ∅ → a.1 i = a'.1 i) :
    IsLocalStochasticSet (mass μ) E p := by
  intro D
  by_cases hn : (univ.filter fun a => D ⊆ E a).Nonempty
  · obtain ⟨a, ha⟩ := hn
    have hw := (mem_filter.mp ha).2
    have hb := h.packed a.1 (T D)
    rw [count D a hw] at hb
    refine (sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ => h.mass_nn z)).trans hb
    intro z hz
    have hu := (mem_filter.mp hz).2
    refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr (fun i => ?_),
      Fintype.mem_piFinset.mpr (fun i => mem_filter.mpr ⟨mem_univ _, marked D z hu i⟩)⟩
    split
    · exact mem_univ _
    · exact mem_singleton.mpr (determines D z a hu hw i ‹_›)
  · rw [not_nonempty_iff_eq_empty.mp hn, sum_empty]
    exact pow_nonneg h.rate _

end MaskBudget

variable [NeZero L]

/-- A single register value anywhere in the block reveals that block's
entire random word. -/
theorem read (u : Fin k → State b L) (i : Fin k) (a c : Fin L) :
    trajectory u (finProdFinEquiv (i, a)) (digit (2 * L) (L + (finProdFinEquiv (i, c)).val)) =
      u i c := by
  unfold trajectory windows
  rw [index_digit (by simp only [finProdFinEquiv_apply_val]; omega)
    (by simp only [finProdFinEquiv_apply_val]; omega), source_read]

/-- The physical fault set of a prescribed collection of marked layers. -/
def pattern (u : Fin k → State b L) (T : Finset (Fin (k * L))) :=
  T.image fun i => (i, trajectory u i)

omit [NeZero L] in
theorem mem_pattern {u : Fin k → State b L} {T : Finset (Fin (k * L))}
    {v : Site b (2 * L) (k * L)} :
    v ∈ pattern u T ↔ v.1 ∈ T ∧ trajectory u v.1 = v.2 := by
  rcases v with ⟨t, s⟩
  simp [pattern]

omit [NeZero L] in
theorem pattern_add (u : Fin k → State b L) (T : Finset (Fin (k * L))) :
    F2.indicator (pattern u T) + F2.indicator (pattern u (univ \ T)) = line (trajectory u) := by
  funext v
  by_cases h : trajectory u v.1 = v.2 <;> by_cases ht : v.1 ∈ T <;>
    simp [F2.indicator_apply, mem_pattern, h, ht, line, eq_comm (a := v.2)]

theorem determined {u v : Fin k → State b L} {T U : Finset (Fin (k * L))}
    {D : Finset (Site b (2 * L) (k * L))} (hu : D ⊆ pattern u T)
    (hv : D ⊆ pattern v U) (i : Fin k) (hi : slice (D.image Prod.fst) i ≠ ∅) :
    u i = v i := by
  obtain ⟨a, ha⟩ := ne_empty_iff_nonempty.mp hi
  obtain ⟨x, hx, he⟩ := mem_image.mp (mem_slice.mp ha)
  have ht := (mem_pattern.mp (hu hx)).2.trans (mem_pattern.mp (hv hx)).2.symm
  rw [he] at ht
  funext c
  rw [← read u i a c, ht, read]

/-! ## A one-block condition suffices for the full local stochastic hierarchy -/

abbrev Sample (b k L : ℕ) := (Fin k → State b L) × (Fin k → Finset (Fin L))

def marks (a : Sample b k L) := pattern a.1 (flatten a.2)

noncomputable def weight (μ : Finset (Fin L) → ℝ) (a : Sample b k L) :=
  product (fun _ => μ) a.2 / ((b : ℝ) ^ L) ^ k

variable {μ : Finset (Fin L) → ℝ} {p : ℝ} [NeZero b]

omit [NeZero L] [NeZero b] in
theorem Budget.nn (h : Budget b μ p) (a : Sample b k L) : 0 ≤ weight μ a :=
  div_nonneg (prod_nonneg fun _ _ => h.nonneg _) (by positivity)

omit [NeZero L] in
theorem Budget.normalized (h : Budget b μ p) (k : ℕ) :
    ∑ a : Sample b k L, weight μ a = 1 := by
  have hu : MaskBudget (Fintype.card (State b L)) μ p := by
    simpa only [State, Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow] using h
  simpa only [MaskBudget.mass, State, Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow,
    weight, product] using hu.sum_mass (I := Fin k)

theorem Budget.localStochastic (h : Budget b μ p) (k : ℕ) :
    IsLocalStochasticSet (weight (b := b) (k := k) μ) marks p := by
  have hu : MaskBudget (Fintype.card (State b L)) μ p := by
    simpa only [State, Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow] using h
  have he : weight (b := b) (k := k) μ =
      MaskBudget.mass (I := Fin k) (Q := State b L) μ := by
    funext a
    simp only [weight, product, MaskBudget.mass, State, Fintype.card_fun, Fintype.card_fin,
      ZMod.card, Nat.cast_pow]
  rw [he]
  refine hu.assigned marks (fun D => slice (D.image Prod.fst)) ?_ ?_ ?_
  · intro D a hw
    have hin : Set.InjOn Prod.fst (D : Set (Site b (2 * L) (k * L))) := by
      intro x hx y hy hh
      refine Prod.ext hh ?_
      exact (mem_pattern.mp (hw hx)).2.symm.trans
        ((congrArg (trajectory a.1) hh).trans (mem_pattern.mp (hw hy)).2)
    rw [sum_card_slice, card_image_of_injOn hin]
  · exact fun _ _ hw => subset_flatten.mp
      (image_subset_iff.mpr fun _ hx => (mem_pattern.mp (hw hx)).1)
  · exact fun _ _ _ hu hv => determined hu hv

/-- Probability of a marked support. -/
noncomputable def law (b k : ℕ) [NeZero b] (μ : Finset (Fin L) → ℝ)
    (D : Finset (Site b (2 * L) (k * L))) :=
  ∑ a : Sample b k L with marks a = D, weight μ a

theorem Budget.law (h : Budget b μ p) (k : ℕ) :
    IsLocalStochastic (WindowCode.law b k μ) (fun _ => p) :=
  (h.localStochastic k).isLocalStochastic h.nn (h.normalized _)

omit [NeZero b] in
theorem budget_of_gain (hp : 0 ≤ p) (hp' : p ≤ 1) (hg : 1 ≤ gain b m p) :
    Budget b (balanced m) p := by
  have hu := balanced_block m hp hp'
  refine ⟨hu.nonneg, hu.total, hp, fun U _ => ?_⟩
  have hn : 0 ≤ ∑ T with U ⊆ T, balanced m T := sum_nonneg fun _ _ => hu.nonneg _
  refine (le_mul_of_one_le_left hn hg).trans ?_
  rw [gain, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hu.bound _) (by positivity)

omit [NeZero b] in
/-- At low rates, the full marked half of a block is the tightest
constraint. This removes the Bernoulli conditioning loss. -/
theorem MaskBudget.sparse_iff {N : ℝ} (hN : 0 ≤ N) (hm : 0 < m) (hp : 0 < p)
    (hmp : 2 * (m : ℝ) * p ≤ 1) :
    MaskBudget N (balanced m) p ↔
      1 ≤ N * m.centralBinom * p ^ m := by
  have hc : 0 < (m.centralBinom : ℝ) := Nat.cast_pos.mpr (Nat.centralBinom_pos _)
  have hn (x) : 0 ≤ balanced m x := ite_nonneg (by positivity) le_rfl
  constructor
  · intro hb
    obtain ⟨U, hu⟩ := exists_subset_card_eq
      (show m ≤ #(univ : Finset (Fin (2 * m))) by simp only [card_univ, Fintype.card_fin]; omega)
    have h := (single_le_sum (f := balanced m) (fun x _ => hn x)
      (mem_filter.mpr ⟨mem_univ U, Subset.refl U⟩)).trans
      (hb.bound U (card_pos.mp (by omega)).ne_empty)
    rw [balanced, ite_eq_left hu.2, hu.2, inv_le_iff_one_le_mul₀ hc] at h
    exact h.trans_eq (by ring)
  · intro hg
    refine ⟨hn, balanced_total _, hp.le, fun U _ => ?_⟩
    by_cases hu : #U ≤ m
    · let j := m - #U
      have hcnt : #{x : Finset (Fin (2 * m)) | U ⊆ x ∧ #x = m} ≤ (2 * m) ^ j := by
        have hl : #(powersetCard j (univ : Finset (Fin (2 * m)))) ≤ (2 * m) ^ j := by
          rw [card_powersetCard, card_univ, Fintype.card_fin]
          exact Nat.choose_le_pow _ _
        refine (card_le_card_of_injOn (fun x => x \ U) ?_ ?_).trans hl
        · intro x hx
          obtain ⟨_, hux, hx⟩ := mem_filter.mp hx
          exact mem_powersetCard.mpr ⟨subset_univ _, by rw [card_sdiff_of_subset hux, hx]⟩
        · intro x hx y hy he
          exact (sdiff_union_of_subset (mem_filter.mp hx).2.1).symm.trans
            ((congrArg (· ∪ U) he).trans (sdiff_union_of_subset (mem_filter.mp hy).2.1))
      unfold balanced
      rw [← sum_filter, filter_filter, sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_iff₀ hc]
      refine (Nat.cast_le.mpr hcnt).trans ?_
      rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
      apply le_of_mul_le_mul_right _ (pow_pos hp j)
      rw [← mul_pow]
      refine (pow_le_one₀ (by positivity) hmp).trans (hg.trans_eq ?_)
      rw [show p ^ m = p ^ #U * p ^ j by rw [← pow_add, Nat.add_sub_of_le hu]]
      ring
    · rw [sum_eq_zero]
      · positivity
      · intro T hT
        have := card_le_card (mem_filter.mp hT).2
        exact ite_eq_right (by omega)

omit [NeZero b] in
theorem budget_sparse_iff (hm : 0 < m) (hp : 0 < p) (hmp : 2 * (m : ℝ) * p ≤ 1) :
    Budget b (balanced m) p ↔
      1 ≤ (b : ℝ) ^ (2 * m) * m.centralBinom * p ^ m :=
  MaskBudget.sparse_iff (by positivity) hm hp hmp

/-! ## The hidden logical phase -/

/-- Complement the marked layers along the same path. -/
def swap (b k L : ℕ) : Equiv.Perm (Sample b k L) := Equiv.prodCongr (Equiv.refl _) flip

/-- A reference longitudinal path. -/
def logicalZ (b M n : ℕ) : Site b M n → F2 := line (fun _ => 0)

omit [NeZero b] [NeZero L] in
theorem swap_marks (a : Sample b k L) :
    F2.indicator (marks (swap b k L a)) + F2.indicator (marks a) =
      line (trajectory a.1) := by
  change F2.indicator (pattern a.1 (flatten (flip a.2))) + _ = _
  rw [flip_flatten, add_comm]
  exact pattern_add _ _

variable [NeZero k]

/-- The whole fault law is invariant, modulo stabilizers, under
translation by a nontrivial phase logical. This holds separately at
every syndrome. -/
theorem hides (hμ : ∀ A : Fin k → Finset (Fin L),
    product (fun _ => μ) (flip A) = product (fun _ => μ) A) :
    (code b (2 * L) (k * L)).HidesPhase (law b k μ) (logicalZ b (2 * L) (k * L)) := by
  refine CSSCode.HidesPhase.of_pairs (weight μ) marks (swap b k L)
    (fun a => congrArg (· / ((b : ℝ) ^ L) ^ k) (hμ a.2)) (fixed 0).dual
    (line_nontrivial _) (fun a => ?_)
  rw [← add_assoc, swap_marks]
  have hu : Route (trajectory a.1) := windows_route _
  refine phase_trivial (Submodule.add_mem _ hu.dual (fixed 0).dual) 0 ?_
  rw [dotProduct_add, logicalZ, section_line, section_line, F2.add_self]

variable [NeZero m]

/-- Once the one-block budget holds, the construction gives a single
local stochastic law making a logical sign completely unpredictable
for any number of blocks. -/
theorem balanced_attack (h : Budget b (balanced m) p) (k : ℕ) [NeZero k] :
    IsLocalStochastic (law b k (balanced m)) (fun _ => p) ∧
    (code b (2 * (2 * m)) (k * (2 * m))).HidesPhase (law b k (balanced m))
      (logicalZ b (2 * (2 * m)) (k * (2 * m))) :=
  ⟨h.law k, hides flip_product⟩

end WindowCode
