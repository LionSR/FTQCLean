/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic

/-!
# The Beck–Fiala theorem

**Theorem** (`BeckFiala.exists_coloring`). Let `F` be a family of subsets of a finite set `ι` in
which every point lies in at most `t ≥ 1` members. Then there is a colouring
`χ : ι → {±1}` with `|∑_{i ∈ S} χ i| ≤ 2t - 1` for every `S ∈ F`. The bound depends only on the
maximum degree, not on the number of sets or points.

**Proof** (floating variables). Start from `x = 0 ∈ [-1, 1]^ι`. Call a coordinate *floating*
if `|x i| < 1`, and a set *active* if it has more than `t` floating points. Counting incidences,
there are fewer active sets than floating points, so some `y ≠ 0`, supported on the floating
points, is orthogonal to every active set. Move `x` along `y` until a floating coordinate
reaches `±1`: active sums stay `0`, and fixed coordinates never move again. A set that becomes
inactive has sum `0` and at most `t` floating points at that moment; each of them moves by
less than `2` afterwards, so its final sum has absolute value `< 2t`, hence `≤ 2t - 1`.

The invariant (`BeckFiala.Inv`) records for an inactive set `S` a set `W ⊆ S` of at most `t`
points containing its floating points, and the values `c` they had when `S` became inactive.

## References

* J. Beck and T. Fiala, *"Integer-making" theorems*, Discrete Appl. Math. 3 (1981).
* N. Alon and J. Spencer, *The Probabilistic Method*, §13.1.
-/

open Finset

namespace BeckFiala

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The floating coordinates of `x`. -/
noncomputable def fl (x : ι → ℝ) : Finset ι := {i | |x i| < 1}

/-- The invariant of the floating-variables process. -/
def Inv (F : Finset (Finset ι)) (t : ℕ) (x : ι → ℝ) : Prop :=
  (∀ i, |x i| ≤ 1) ∧ ∀ S ∈ F, (t < #(S ∩ fl x) ∧ ∑ i ∈ S, x i = 0) ∨
    ∃ W ⊆ S, #W ≤ t ∧ S ∩ fl x ⊆ W ∧ ∃ c : ι → ℝ, (∀ i ∈ W, |c i| < 1) ∧
      ∑ i ∈ S \ W, x i + ∑ i ∈ W, c i = 0

theorem inv_zero (F : Finset (Finset ι)) (t : ℕ) : Inv F t 0 := by
  refine ⟨fun i => by simp, fun S _ => ?_⟩
  have hfl : S ∩ fl (0 : ι → ℝ) = S := by ext i; simp [fl]
  by_cases hS : t < #S
  · exact Or.inl ⟨by rwa [hfl], by simp⟩
  · exact Or.inr ⟨S, Subset.rfl, by omega, by rw [hfl], 0, fun _ _ => by simp, by simp⟩

omit [Fintype ι] in
/-- Fewer active sets than floating points. -/
theorem card_active_lt {F : Finset (Finset ι)} {t : ℕ} (hdeg : ∀ i, #{S ∈ F | i ∈ S} ≤ t)
    {V : Finset ι} (hV : V.Nonempty) : #{S ∈ F | t < #(S ∩ V)} < #V := by
  set A := F.filter fun S => t < #(S ∩ V)
  have h1 : #A * (t + 1) ≤ ∑ S ∈ A, #(S ∩ V) := by
    rw [← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun S hS => (mem_filter.1 hS).2
  have h2 : ∑ S ∈ A, #(S ∩ V) = ∑ i ∈ V, #{S ∈ A | i ∈ S} := by
    simp only [card_eq_sum_ones, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun S _ => ?_
    rw [← sum_filter]
    congr 1
    ext i; simp [and_comm]
  have h3 : ∑ i ∈ V, #{S ∈ A | i ∈ S} ≤ ∑ _i ∈ V, t := sum_le_sum fun i _ =>
    (card_le_card fun S hS => by
      simp only [mem_filter] at hS ⊢; exact ⟨(mem_filter.1 hS.1).1, hS.2⟩).trans (hdeg i)
  rw [sum_const, smul_eq_mul] at h3
  have := card_pos.2 hV
  nlinarith

omit [Fintype ι] [DecidableEq ι] in
/-- A nonzero direction supported on `V` and orthogonal to the sets in `A`, when `#A < #V`. -/
theorem exists_dir [Finite ι] {A : Finset (Finset ι)} {V : Finset ι} (hAV : #A < #V) :
    ∃ y : ι → ℝ, y ≠ 0 ∧ (∀ i ∉ V, y i = 0) ∧ ∀ S ∈ A, ∑ i ∈ S, y i = 0 := by
  classical
  cases nonempty_fintype ι
  let Φ : (ι → ℝ) →ₗ[ℝ] ({S // S ∈ A} → ℝ) × ({i // i ∈ Vᶜ} → ℝ) :=
    { toFun := fun y => (fun S => ∑ i ∈ S.val, y i, fun i => y i.val)
      map_add' := fun y z => by ext <;> simp [sum_add_distrib]
      map_smul' := fun c y => by ext <;> simp [mul_sum] }
  have hdim : Module.finrank ℝ (({S // S ∈ A} → ℝ) × ({i // i ∈ Vᶜ} → ℝ)) <
      Module.finrank ℝ (ι → ℝ) := by
    simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
      card_compl]
    have := card_le_univ V
    omega
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt
    (f := Φ) hdim)
  have hΦ := LinearMap.mem_ker.1 hy
  simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero, funext_iff,
    Pi.zero_apply] at hΦ
  exact ⟨y, hy0, fun i hi => hΦ.2 ⟨i, mem_compl.2 hi⟩, fun S hS => hΦ.1 ⟨S, hS⟩⟩

/-- **One step**: the number of floating coordinates strictly decreases. -/
theorem step {F : Finset (Finset ι)} {t : ℕ} (hdeg : ∀ i, #{S ∈ F | i ∈ S} ≤ t) {x : ι → ℝ}
    (hx : Inv F t x) (hV : (fl x).Nonempty) :
    ∃ x' : ι → ℝ, Inv F t x' ∧ #(fl x') < #(fl x) := by
  obtain ⟨hbox, hsets⟩ := hx
  obtain ⟨y, hy0, hyV, hyA⟩ := exists_dir (card_active_lt hdeg hV)
  have hfl : ∀ i, i ∈ fl x ↔ |x i| < 1 := fun i => by simp [fl]
  set P := univ.filter fun i => y i ≠ 0
  have hPne : P.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at h
    exact hy0 (funext fun i => by simpa using h (mem_univ i))
  have hPV : ∀ i ∈ P, |x i| < 1 := fun i hi => by
    by_contra h
    exact (mem_filter.1 hi).2 (hyV i fun hm => h ((hfl i).1 hm))
  set τ : ι → ℝ := fun i => if 0 < y i then (1 - x i) / y i else (-1 - x i) / y i
  have hτpos : ∀ i ∈ P, 0 < τ i := by
    intro i hi
    have hxi := abs_lt.1 (hPV i hi)
    have hyi := (mem_filter.1 hi).2
    simp only [τ]
    split_ifs with h
    · exact div_pos (by linarith) h
    · exact div_pos_of_neg_of_neg (by linarith) (lt_of_le_of_ne (not_lt.1 h) hyi)
  obtain ⟨i₀, hi₀, hmin⟩ := exists_min_image P τ hPne
  set lam := τ i₀
  have hlam : 0 < lam := hτpos i₀ hi₀
  set x' : ι → ℝ := fun i => x i + lam * y i
  -- the new point stays in the box
  have hbox' : ∀ i, |x' i| ≤ 1 := by
    intro i
    by_cases hyi : y i = 0
    · simp only [x', hyi, mul_zero, add_zero]; exact hbox i
    have hiP : i ∈ P := mem_filter.2 ⟨mem_univ _, hyi⟩
    have hxi := abs_lt.1 (hPV i hiP)
    have hle := hmin i hiP
    simp only [τ] at hle
    refine abs_le.2 ⟨?_, ?_⟩ <;> simp only [x']
    · split_ifs at hle with h
      · nlinarith
      · have hneg : y i < 0 := lt_of_le_of_ne (not_lt.1 h) hyi
        have := (le_div_iff_of_neg hneg).1 hle
        linarith
    · split_ifs at hle with h
      · have := (le_div_iff₀ h).1 hle
        linarith
      · have hneg : y i < 0 := lt_of_le_of_ne (not_lt.1 h) hyi
        nlinarith
  -- `i₀` is no longer floating, and fixed coordinates stay fixed
  have hi₀' : |x' i₀| = 1 := by
    have hyi := (mem_filter.1 hi₀).2
    simp only [x', lam, τ]
    split_ifs with h
    · rw [div_mul_cancel₀ _ hyi]; simp
    · rw [div_mul_cancel₀ _ hyi]; simp
  have hfix : ∀ i, i ∉ fl x → x' i = x i := fun i hi => by
    simp only [x', hyV i hi, mul_zero, add_zero]
  have hsub : fl x' ⊆ (fl x).erase i₀ := by
    intro i hi
    simp only [fl, mem_filter, mem_univ, true_and] at hi
    refine mem_erase.2 ⟨fun h => by rw [h, hi₀'] at hi; exact lt_irrefl _ hi, ?_⟩
    by_contra hni
    rw [hfix i hni] at hi
    exact hni ((hfl i).2 hi)
  have hcard : #(fl x') < #(fl x) :=
    (card_le_card hsub).trans_lt (card_erase_lt_of_mem (by
      rw [hfl]; exact hPV i₀ hi₀))
  refine ⟨x', ⟨hbox', fun S hS => ?_⟩, hcard⟩
  rcases hsets S hS with ⟨hact, hsum⟩ | ⟨W, hWS, hWt, hflW, c, hc, hsum⟩
  · -- an active set keeps sum zero
    have hy : ∑ i ∈ S, y i = 0 := hyA S (mem_filter.2 ⟨hS, hact⟩)
    have hsum' : ∑ i ∈ S, x' i = 0 := by
      simp only [x', sum_add_distrib, ← mul_sum, hy, hsum, mul_zero, add_zero]
    by_cases hact' : t < #(S ∩ fl x')
    · exact Or.inl ⟨hact', hsum'⟩
    · refine Or.inr ⟨S ∩ fl x', inter_subset_left, by omega, Subset.rfl, x', fun i hi => ?_, ?_⟩
      · have := (mem_inter.1 hi).2
        simpa [fl] using this
      · rw [sum_sdiff inter_subset_left, hsum']
  · -- an inactive set keeps its record
    refine Or.inr ⟨W, hWS, hWt, fun i hi => hflW (mem_inter.2 ⟨(mem_inter.1 hi).1, ?_⟩), c, hc, ?_⟩
    · have hi' := (mem_inter.1 hi).2
      by_contra hni
      have := hsub hi'
      exact hni (mem_erase.1 this).2
    · rw [← hsum]
      congr 1
      refine sum_congr rfl fun i hi => hfix i fun hfi => ?_
      have := mem_sdiff.1 hi
      exact this.2 (hflW (mem_inter.2 ⟨this.1, hfi⟩))

/-- Iterating the step reaches a point with no floating coordinates. -/
theorem exists_inv_fl_eq_empty {F : Finset (Finset ι)} {t : ℕ}
    (hdeg : ∀ i, #{S ∈ F | i ∈ S} ≤ t) :
    ∀ (N : ℕ) (x : ι → ℝ), #(fl x) ≤ N → Inv F t x → ∃ x', Inv F t x' ∧ fl x' = ∅
  | 0, x, hN, hx => ⟨x, hx, card_eq_zero.1 (by omega)⟩
  | N + 1, x, hN, hx => by
    rcases (fl x).eq_empty_or_nonempty with h | h
    · exact ⟨x, hx, h⟩
    · obtain ⟨x', hx', hlt⟩ := step hdeg hx h
      exact exists_inv_fl_eq_empty hdeg N x' (by omega) hx'

omit [Fintype ι] in
/-- **The Beck–Fiala theorem.** If every point lies in at most `t ≥ 1` sets of `F`, some
`±1`-colouring has discrepancy at most `2t - 1` on every set of `F`. -/
theorem exists_coloring [Finite ι] (F : Finset (Finset ι)) {t : ℕ} (ht : 1 ≤ t)
    (hdeg : ∀ i, #{S ∈ F | i ∈ S} ≤ t) :
    ∃ χ : ι → ℤ, (∀ i, χ i = 1 ∨ χ i = -1) ∧ ∀ S ∈ F, |∑ i ∈ S, χ i| ≤ 2 * t - 1 := by
  cases nonempty_fintype ι
  obtain ⟨x, ⟨hbox, hsets⟩, hfl⟩ :=
    exists_inv_fl_eq_empty hdeg _ 0 le_rfl (inv_zero F t)
  have hx1 : ∀ i, |x i| = 1 := fun i => by
    refine le_antisymm (hbox i) (not_lt.1 fun h => ?_)
    have : i ∈ fl x := by simp [fl, h]
    rw [hfl] at this; exact absurd this (notMem_empty _)
  set χ : ι → ℤ := fun i => if 0 ≤ x i then 1 else -1
  have hχ : ∀ i, (χ i : ℝ) = x i := by
    intro i
    have := hx1 i
    simp only [χ]
    split_ifs with h
    · rw [abs_of_nonneg h] at this; simp [this]
    · rw [abs_of_neg (not_le.1 h)] at this; push_cast; linarith
  refine ⟨χ, fun i => by simp only [χ]; split_ifs <;> simp, fun S hS => ?_⟩
  rcases hsets S hS with ⟨hact, -⟩ | ⟨W, hWS, hWt, -, c, hc, hsum⟩
  · rw [hfl, inter_empty, card_empty] at hact; omega
  have hreal : |∑ i ∈ S, (χ i : ℝ)| < 2 * t ∨ ∑ i ∈ S, (χ i : ℝ) = 0 := by
    simp only [hχ]
    have hsplit : ∑ i ∈ S, x i = ∑ i ∈ W, (x i - c i) := by
      rw [← sum_sdiff hWS, sum_sub_distrib]; linarith
    rw [hsplit]
    rcases W.eq_empty_or_nonempty with rfl | hWne
    · right; simp
    · left
      calc |∑ i ∈ W, (x i - c i)| ≤ ∑ i ∈ W, |x i - c i| := abs_sum_le_sum_abs _ _
        _ < ∑ _i ∈ W, (2 : ℝ) := sum_lt_sum_of_nonempty hWne fun i hi => by
            have h1 := abs_lt.1 (hc i hi)
            have h2 := abs_le.1 (hbox i)
            rw [abs_lt]; constructor <;> linarith
        _ = 2 * #W := by rw [sum_const, nsmul_eq_mul]; ring
        _ ≤ 2 * t := by gcongr
  have hcast : ((∑ i ∈ S, χ i : ℤ) : ℝ) = ∑ i ∈ S, (χ i : ℝ) := by push_cast; rfl
  rcases hreal with h | h
  · rw [← hcast] at h
    have : |∑ i ∈ S, χ i| < 2 * (t : ℤ) := by exact_mod_cast h
    omega
  · rw [← hcast] at h
    have : ∑ i ∈ S, χ i = 0 := by exact_mod_cast h
    rw [this, abs_zero]; omega

end BeckFiala
