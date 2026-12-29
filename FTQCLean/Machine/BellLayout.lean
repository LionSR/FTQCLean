/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.AtomArray

/-!
# A two-dimensional array of isolated pairs

Place one vertical unit pair per occupied cell. A pitch parameter
`g ≥ 2` gives separation at least `g` for atoms in different
cells. The array fits in a square of side `(g+1) L` if the number
of pairs is at most `L²`.
-/

open Finset

namespace AtomArray

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- One data–controller pair for each site. -/
def alignedPairs (ι : Type*) [Fintype ι] [DecidableEq ι] : Finset (Sym2 (ι ⊕ ι)) :=
  univ.image fun i => s(Sum.inl i, Sum.inr i)

omit [DecidableEq ι] [Fintype ι] in
theorem alignedPair_injective :
    Function.Injective fun i : ι => (s(Sum.inl i, Sum.inr i) : Sym2 (ι ⊕ ι)) := by
  intro i j h
  rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩
  · exact Sum.inl.inj h
  · cases h

private def row {ι : Type*} : ι ⊕ ι → ℤ := Sum.elim (fun _ => 0) (fun _ => 1)

private def pairPos {ι : Type*} (p : ι → ℤ × ℤ) (g : ℤ) (a : ι ⊕ ι) : Point :=
  (g * (p (Sum.elim id id a)).1, (g + 1) * (p (Sum.elim id id a)).2 + row a)

private theorem row_bounds {ι : Type*} (a : ι ⊕ ι) : 0 ≤ row a ∧ row a ≤ 1 := by
  cases a <;> simp [row]

private theorem coord_sep {x y a b g : ℤ} (hg : 2 ≤ g) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (h : x ≠ y) :
    g ^ 2 ≤ ((g + 1) * x + a - ((g + 1) * y + b)) ^ 2 := by
  rcases lt_or_gt_of_ne h with hl | hl
  · have hm : g ≤ (g + 1) * y + b - ((g + 1) * x + a) := by
      nlinarith [mul_le_mul_of_nonneg_left (show x + 1 ≤ y by omega) (show 0 ≤ g + 1 by omega)]
    nlinarith
  · have hm : g ≤ (g + 1) * x + a - ((g + 1) * y + b) := by
      nlinarith [mul_le_mul_of_nonneg_left (show y + 1 ≤ x by omega) (show 0 ≤ g + 1 by omega)]
    nlinarith

omit [Fintype ι] [DecidableEq ι] in
private theorem pairPos_sep {p : ι → ℤ × ℤ} (hp : Function.Injective p)
    {g : ℤ} (hg : 2 ≤ g) {a b : ι ⊕ ι} (hne : Sum.elim id id a ≠ Sum.elim id id b) :
    g ^ 2 ≤ distSq (pairPos p g a) (pairPos p g b) := by
  let x := p (Sum.elim id id a)
  let y := p (Sum.elim id id b)
  have hxy : x ≠ y := hp.ne hne
  change g ^ 2 ≤ (g * x.1 - g * y.1) ^ 2 +
    ((g + 1) * x.2 + row a - ((g + 1) * y.2 + row b)) ^ 2
  by_cases h : x.2 = y.2
  · have h₁ : x.1 ≠ y.1 := fun he => hxy (Prod.ext he h)
    have hd : 1 ≤ (x.1 - y.1) ^ 2 := by
      rcases lt_or_gt_of_ne h₁ with hl | hl <;> nlinarith
    rw [← mul_sub, mul_pow]
    exact (le_mul_of_one_le_right (sq_nonneg _) hd).trans
      (le_add_of_nonneg_right (sq_nonneg _))
  · exact (coord_sep hg (row_bounds a).1 (row_bounds a).2 (row_bounds b).1
      (row_bounds b).2 h).trans (le_add_of_nonneg_left (sq_nonneg _))

/-- Any injection into a grid of cells implements the matching
with squared gate radius one and squared safety radius `g² - 1`. -/
def pairConfig {p : ι → ℤ × ℤ} (hp : Function.Injective p) {g : ℤ} (hg : 2 ≤ g) :
    RydbergConfig (ι ⊕ ι) where
  pos := pairPos p g
  rGate2 := 1
  rSafe2 := g ^ 2 - 1
  hRad := by nlinarith
  pairs := alignedPairs ι
  no_diag := by
    intro e he
    obtain ⟨i, _, rfl⟩ := mem_image.mp he
    simp
  disjoint_pairs := by
    intro e he f hf hne a ha
    obtain ⟨i, _, rfl⟩ := mem_image.mp he
    obtain ⟨j, _, rfl⟩ := mem_image.mp hf
    have hi : Sum.elim id id a = i := by
      rcases Sym2.mem_iff.mp ha.1 with rfl | rfl <;> rfl
    have hj : Sum.elim id id a = j := by
      rcases Sym2.mem_iff.mp ha.2 with rfl | rfl <;> rfl
    exact hne (by rw [hi.symm.trans hj])
  gate_dist := by
    intro a b he
    obtain ⟨i, _, he⟩ := mem_image.mp he
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [pairPos, row, distSq]
  safe_dist := by
    intro a b hab he
    have hne : Sum.elim id id a ≠ Sum.elim id id b := by
      intro h
      cases a with
      | inl i =>
        cases b <;> simp only [Sum.elim_inl, Sum.elim_inr, id_eq] at h <;> rename_i j <;> subst j
        · exact hab rfl
        · exact he (mem_image.mpr ⟨i, mem_univ _, rfl⟩)
      | inr i =>
        cases b <;> simp only [Sum.elim_inl, Sum.elim_inr, id_eq] at h <;> rename_i j <;> subst j
        · exact he (mem_image.mpr ⟨i, mem_univ _, Sym2.eq_iff.mpr (.inr ⟨rfl, rfl⟩)⟩)
        · exact hab rfl
    exact (sub_lt_self _ one_pos).trans_le (pairPos_sep hp hg hne)

/-- **Square footprint.** The configuration fits in a square
with side `(g+1)L` in units of the distance inside each pair. -/
theorem exists_square_pairs {L : ℕ} (hL : Fintype.card ι ≤ L ^ 2) {g : ℤ} (hg : 2 ≤ g) :
    ∃ cfg : RydbergConfig (ι ⊕ ι), cfg.pairs = alignedPairs ι ∧
      cfg.rGate2 = 1 ∧ cfg.rSafe2 = g ^ 2 - 1 ∧ ∀ a,
        (cfg.pos a).1 ∈ Set.Ico 0 ((g + 1) * L) ∧ (cfg.pos a).2 ∈ Set.Ico 0 ((g + 1) * L) := by
  obtain ⟨e⟩ : Nonempty (ι ↪ Fin L × Fin L) :=
    Function.Embedding.nonempty_of_card_le (by
      simpa only [Fintype.card_prod, Fintype.card_fin, pow_two] using hL)
  let p (i : ι) : ℤ × ℤ := ((e i).1.val, (e i).2.val)
  have hp : Function.Injective p := by
    intro i j h
    apply e.injective
    exact Prod.ext (Fin.ext (Int.ofNat_inj.mp (congrArg Prod.fst h)))
      (Fin.ext (Int.ofNat_inj.mp (congrArg Prod.snd h)))
  refine ⟨pairConfig hp hg, rfl, rfl, rfl, fun a => ?_⟩
  let i := Sum.elim id id a
  have h₁ : 0 ≤ (p i).1 ∧ (p i).1 < L := by
    exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (e i).1.isLt⟩
  have h₂ : 0 ≤ (p i).2 ∧ (p i).2 < L := by
    exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (e i).2.isLt⟩
  change g * (p i).1 ∈ Set.Ico 0 ((g + 1) * L) ∧
    (g + 1) * (p i).2 + row a ∈ Set.Ico 0 ((g + 1) * L)
  obtain ⟨ha, ha'⟩ := row_bounds a
  refine ⟨⟨mul_nonneg (by omega) h₁.1, ?_⟩, ⟨add_nonneg (mul_nonneg (by omega) h₂.1) ha, ?_⟩⟩
  · nlinarith [mul_lt_mul_of_pos_left h₁.2 (show 0 < g by omega)]
  · nlinarith [mul_le_mul_of_nonneg_left (show (p i).2 + 1 ≤ L by omega)
      (show 0 ≤ g + 1 by omega)]

end AtomArray
