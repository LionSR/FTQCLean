/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepingMachine.Circuit.CanonWords

/-!
# The vacuum kernel as a product over pairs of locations

On the words of the circuit, the vacuum kernel is `∏_e e^{u_e} = ∏_e (1 + E_e)` over the edges
`e`: the sets of one or two locations (`vacKernel_edges`). The factor `E_e` depends on the four
signs of the ket and the bra at the ends of `e` only, and is small: `|u_e|` is at most `5/2` times
the sum of `|⟨f_l, f_m⟩|` over the ordered pairs of ends of `e` (`norm_edgeExp_le`). Setting the
couplings of the locations of `Q` to `0` removes the edges that touch `Q` and changes no other
factor (`vacKernel_restrict`). This is `docs/research/baths/noncommuting_bath_proof.md`, Lemma 3 and
the first part of Lemma 5.
-/

open Finset Matrix Complex HistoryState WeylDephasing
open scoped InnerProductSpace

namespace LocalDecoder.Sweep.Circuit

open Torus Memory Memory.Invariant
open Toric.Extraction (Anc Bits Slot)

variable {L T : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The edges: the sets of one or two locations. -/
noncomputable def edges (L T : ℕ) : Finset (Finset (Fin T × Slot L)) :=
  univ.filter fun e => e.card = 1 ∨ e.card = 2

theorem pair_mem_edges (l m : Fin T × Slot L) : ({l, m} : Finset (Fin T × Slot L)) ∈ edges L T := by
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  by_cases h : l = m
  · subst h
    simp
  · exact Or.inr (card_pair h)

/-- The ordered pairs of ends of an edge. -/
noncomputable def ends (e : Finset (Fin T × Slot L)) :
    Finset ((Fin T × Slot L) × (Fin T × Slot L)) :=
  univ.filter fun p => ({p.1, p.2} : Finset (Fin T × Slot L)) = e

/-- The exponent of the factor of an edge, for the bits `z` of the ket and `z'` of the bra. -/
noncomputable def edgeExp (f : Fin T × Slot L → H) (e : Finset (Fin T × Slot L))
    (z z' : Fin T × Slot L → Bool) : ℂ :=
  ∑ p ∈ ends e, pairExp f p.1 p.2 (sval p.1 (z p.1)) (sval p.2 (z p.2)) (sval p.1 (z' p.1))
    (sval p.2 (z' p.2))

/-- **The vacuum kernel on the words of the circuit is a product over the edges.** -/
theorem vacKernel_edges (f : Fin T × Slot L → H) {w w' : FreeMonoid (Letter L T)}
    (hw : IsCanon w) (hw' : IsCanon w') :
    vacKernel (letterCoupling f) w w' =
      ∏ e ∈ edges L T, cexp (edgeExp f e (bitsOf w) (bitsOf w')) := by
  rw [vacKernel_canon f hw hw', ← Complex.exp_sum]
  congr 1
  unfold edgeExp ends
  rw [sum_fiberwise_of_maps_to (g := fun p : (Fin T × Slot L) × (Fin T × Slot L) =>
    ({p.1, p.2} : Finset (Fin T × Slot L))) (fun p _ => pair_mem_edges p.1 p.2)]
  simp only [lsSigns_canon hw, lsSigns_canon hw']
  exact (Fintype.sum_prod_type' _).symm

/-- The couplings with those of `Q` set to `0`. -/
noncomputable def restrictTo (f : Fin T × Slot L → H) (Q : Finset (Fin T × Slot L)) :
    Fin T × Slot L → H := fun l => if l ∈ Q then 0 else f l

theorem pairExp_eq_zero {f : Fin T × Slot L → H} {l m : Fin T × Slot L}
    (h : ⟪f l, f m⟫_ℂ = 0) (x y x' y' : ℝ) : pairExp f l m x y x' y' = 0 := by
  simp [pairExp, h]

/-- **Setting the couplings of `Q` to `0` removes the edges that touch `Q`.** -/
theorem edgeExp_restrict (f : Fin T × Slot L → H) (Q e : Finset (Fin T × Slot L))
    (z z' : Fin T × Slot L → Bool) :
    edgeExp (restrictTo f Q) e z z' = if Disjoint e Q then edgeExp f e z z' else 0 := by
  unfold edgeExp
  split_ifs with h
  · refine sum_congr rfl fun p hp => ?_
    have he := (mem_filter.1 hp).2
    have h1 : p.1 ∉ Q := fun h1 => Finset.disjoint_left.1 h (he ▸ by simp) h1
    have h2 : p.2 ∉ Q := fun h2 => Finset.disjoint_left.1 h (he ▸ by simp) h2
    simp [pairExp, restrictTo, h1, h2]
  · refine sum_eq_zero fun p hp => pairExp_eq_zero ?_ _ _ _ _
    have he := (mem_filter.1 hp).2
    obtain ⟨x, hx, hxQ⟩ := Finset.not_disjoint_iff.1 h
    rw [← he] at hx
    rcases mem_insert.1 hx with rfl | hx
    · simp [restrictTo, hxQ]
    · obtain rfl := mem_singleton.1 hx
      simp [restrictTo, hxQ]

/-- **The vacuum kernel of the couplings with those of `Q` set to `0`** is the product over the
edges that avoid `Q`. -/
theorem vacKernel_restrict (f : Fin T × Slot L → H) (Q : Finset (Fin T × Slot L))
    {w w' : FreeMonoid (Letter L T)} (hw : IsCanon w) (hw' : IsCanon w') :
    vacKernel (letterCoupling (restrictTo f Q)) w w' =
      ∏ e ∈ (edges L T).filter (Disjoint · Q), cexp (edgeExp f e (bitsOf w) (bitsOf w')) := by
  rw [vacKernel_edges _ hw hw', prod_filter]
  refine prod_congr rfl fun e _ => ?_
  rw [edgeExp_restrict]
  split_ifs <;> simp

theorem abs_sval_le (l : Fin T × Slot L) (b : Bool) : |sval l b| ≤ 1 := by
  unfold sval F2.boolSign
  split_ifs <;> norm_num

/-- **The exponent at an ordered pair is at most `5/2 |⟨f_l, f_m⟩|`.** -/
theorem norm_pairExp_le (f : Fin T × Slot L → H) (l m : Fin T × Slot L) {x y x' y' : ℝ}
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hx' : |x'| ≤ 1) (hy' : |y'| ≤ 1) :
    ‖pairExp f l m x y x' y'‖ ≤ 5 / 2 * ‖⟪f l, f m⟫_ℂ‖ := by
  set G := ⟪f l, f m⟫_ℂ
  have hi := Complex.abs_im_le_norm G
  have hr := Complex.abs_re_le_norm G
  have hxy : |x * y| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg y]
  have hxy' : |x' * y'| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg x', abs_nonneg y']
  have hx'y : |x' * y| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg x', abs_nonneg y]
  have hd : |x - x'| ≤ 2 := (abs_sub _ _).trans (by linarith)
  have hd' : |y - y'| ≤ 2 := (abs_sub _ _).trans (by linarith)
  have h1 : |(if perKey (locPer m) < perKey (locPer l) then G.im * (x * y - x' * y') else 0)| ≤
      2 * ‖G‖ := by
    split_ifs
    · rw [abs_mul]
      have : |x * y - x' * y'| ≤ 2 := (abs_sub _ _).trans (by linarith)
      nlinarith [abs_nonneg G.im, abs_nonneg (x * y - x' * y')]
    · rw [abs_zero]
      positivity
  have h2 : |G.im * x' * y| ≤ ‖G‖ := by
    rw [mul_assoc, abs_mul]
    nlinarith [abs_nonneg G.im, abs_nonneg (x' * y)]
  have h3 : |G.re * (x - x') * (y - y')| ≤ 4 * ‖G‖ := by
    rw [abs_mul, abs_mul]
    have := mul_le_mul hd hd' (abs_nonneg _) (by norm_num)
    nlinarith [abs_nonneg G.re, abs_nonneg (x - x'), abs_nonneg (y - y'),
      mul_nonneg (abs_nonneg (x - x')) (abs_nonneg (y - y'))]
  unfold pairExp
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  have h4 := abs_add_le (-(if perKey (locPer m) < perKey (locPer l) then
    G.im * (x * y - x' * y') else 0) / 2) (G.im * x' * y / 2)
  rw [abs_div, abs_div, abs_neg, abs_two] at h4
  rw [abs_div, show |(4 : ℝ)| = 4 by norm_num]
  linarith

/-- The sum of `|⟨f_l, f_m⟩|` over the ordered pairs of ends of an edge. -/
noncomputable def gsum (f : Fin T × Slot L → H) (e : Finset (Fin T × Slot L)) : ℝ :=
  ∑ p ∈ ends e, ‖⟪f p.1, f p.2⟫_ℂ‖

theorem norm_edgeExp_le (f : Fin T × Slot L → H) (e : Finset (Fin T × Slot L))
    (z z' : Fin T × Slot L → Bool) : ‖edgeExp f e z z'‖ ≤ 5 / 2 * gsum f e := by
  rw [gsum, mul_sum]
  exact (norm_sum_le _ _).trans (sum_le_sum fun p _ => norm_pairExp_le f _ _ (abs_sval_le _ _)
    (abs_sval_le _ _) (abs_sval_le _ _) (abs_sval_le _ _))

end LocalDecoder.Sweep.Circuit
