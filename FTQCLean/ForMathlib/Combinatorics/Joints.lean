/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Kakeya
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The joints problem

A **joint** of a finite set `L` of lines in `F³` is a point lying on three lines of `L` whose
directions are linearly independent.

**Theorem** (`Joints.card_sq_le`; Guth–Katz 2008, with the simplified proof of Quilodrán and of
Kaplan–Sharir–Shustin). Over a field of characteristic zero, `L` lines determine at most
`√6 |L|^{3/2}` joints: every finite set `J` of joints satisfies `|J|² ≤ 6 |L|³`.

**Proof** (the polynomial method).

* *Some line carries few joints* (`Joints.exists_line_few`). Let `C(d + 3, 3) > |J|` and let
  `p ≠ 0` vanish on `J` with the least possible degree, at most `d` by parameter counting
  (`Joints.exists_poly_vanish`). If every line carried more than `d` joints, `p` would vanish on
  every line (`Joints.restr_eq_zero`). At a joint the three directional derivatives of `p` along
  the lines vanish (`Joints.derivative_restr`), and the directions span `F³`, so all partial
  derivatives `∂ᵢ p` vanish on `J`. They have smaller degree, so by minimality they are zero, and
  `p` is a nonzero constant (`Joints.eq_C_of_pderiv_eq_zero`), which cannot vanish on `J`.
* *Induction* (`Joints.card_le_mul`). Removing a line carrying at most `d` joints keeps every
  other joint a joint, so `|J| ≤ |L| d`.
* *Choice of `d`*. With `d` least such that `C(d + 3, 3) > |J|`, `d³ ≤ 6 C(d + 2, 3) ≤ 6 |J|`,
  so `|J|³ ≤ |L|³ d³ ≤ 6 |L|³ |J|`.

## References

* L. Guth and N. H. Katz, *Algebraic methods in discrete analogs of the Kakeya problem*,
  Adv. Math. 225 (2010).
* R. Quilodrán, *The joints problem in ℝⁿ*, SIAM J. Discrete Math. 23 (2010).
* H. Kaplan, M. Sharir and E. Shustin, *On lines and joints*, Discrete Comput. Geom. 44 (2010).
-/

open Finset MvPolynomial

namespace Joints

section Poly

variable {F : Type*} [Field F] {σ : Type*}

/-- The coordinates `t ↦ xᵢ + t vᵢ` of a line. -/
noncomputable def lin (x v : σ → F) (i : σ) : Polynomial F :=
  Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X

/-- The restriction `t ↦ p(x + t v)` of a polynomial to a line. -/
noncomputable def restr (p : MvPolynomial σ F) (x v : σ → F) : Polynomial F := aeval (lin x v) p

theorem eval_restr (p : MvPolynomial σ F) (x v : σ → F) (t : F) :
    (restr p x v).eval t = eval (x + t • v) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [restr]
  | add p q hp hq => simp only [restr, map_add, Polynomial.eval_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [restr, map_mul, aeval_X, Polynomial.eval_mul] at hp ⊢
    rw [hp]
    simp [lin, mul_comm t]

theorem restr_eq_line [Fintype σ] (p : MvPolynomial σ F) (x v : σ → F) :
    restr p x v = Kakeya.line p x v := by
  rw [restr, aeval_def, eval₂_eq', Polynomial.algebraMap_eq]
  rfl

theorem natDegree_restr_le [Finite σ] (p : MvPolynomial σ F) (x v : σ → F) :
    (restr p x v).natDegree ≤ p.totalDegree := by
  cases nonempty_fintype σ
  rw [restr_eq_line]; exact Kakeya.natDegree_line_le p x v

/-- **Chain rule**: `d/dt p(x + t v) = ∑ᵢ vᵢ (∂ᵢ p)(x + t v)`. -/
theorem derivative_restr [Fintype σ] (p : MvPolynomial σ F) (x v : σ → F) :
    Polynomial.derivative (restr p x v) = ∑ i, restr (pderiv i p) x v * Polynomial.C (v i) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [restr]
  | add p q hp hq =>
    simp only [restr] at hp hq ⊢
    rw [map_add, Polynomial.derivative_add, hp, hq, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [map_add, map_add, add_mul]
  | mul_X p j hp =>
    simp only [restr] at hp ⊢
    have key : ∀ i, aeval (lin x v) (pderiv i (p * X j)) =
        aeval (lin x v) (pderiv i p) * lin x v j +
          aeval (lin x v) p * (if i = j then 1 else 0) := by
      intro i
      rw [pderiv_mul, map_add, map_mul, map_mul, aeval_X]
      by_cases hij : i = j
      · subst hij; simp
      · simp [pderiv_X_of_ne (Ne.symm hij), hij]
    have hlin : Polynomial.derivative (lin x v j) = Polynomial.C (v j) := by simp [lin]
    rw [map_mul, aeval_X, Polynomial.derivative_mul, hp, hlin]
    conv_rhs => arg 2; ext i; rw [key i]
    set P := aeval (lin x v) p
    set l := lin x v j
    calc (∑ i, aeval (lin x v) (pderiv i p) * Polynomial.C (v i)) * l + P * Polynomial.C (v j)
        = ∑ i, (aeval (lin x v) (pderiv i p) * Polynomial.C (v i) * l +
            (if i = j then P * Polynomial.C (v i) else 0)) := by
          rw [sum_add_distrib, sum_mul, sum_ite_eq']; simp
      _ = _ := sum_congr rfl fun i _ => by split_ifs <;> ring

/-- Partial derivatives lower the degree. -/
theorem totalDegree_pderiv_le (p : MvPolynomial σ F) (i : σ) :
    (pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
  classical
  refine Finset.sup_le fun m hm => ?_
  have hc : p.coeff (m + Finsupp.single i 1) ≠ 0 := by
    intro h
    rw [mem_support_iff, coeff_pderiv, h, zero_mul] at hm
    exact hm rfl
  have := le_totalDegree (mem_support_iff.mpr hc)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl] at this
  omega

/-- In characteristic zero, a polynomial with vanishing partial derivatives is constant. -/
theorem eq_C_of_pderiv_eq_zero [CharZero F] {p : MvPolynomial σ F} (h : ∀ i, pderiv i p = 0) :
    p = C (p.coeff 0) := by
  classical
  ext m
  rw [coeff_C]
  split_ifs with hm
  · rw [hm]
  · obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
      by_contra! h0; exact hm (Finsupp.ext fun i => (h0 i).symm)
    have hle : Finsupp.single i 1 ≤ m := by
      rw [Finsupp.single_le_iff]; omega
    have := congrArg (fun q => q.coeff (m - Finsupp.single i 1)) (h i)
    have hz : (0 : MvPolynomial σ F).coeff (m - Finsupp.single i 1) = 0 := by simp
    simp only [coeff_pderiv, tsub_add_cancel_of_le hle, hz] at this
    exact (mul_eq_zero.mp this).resolve_right (Nat.cast_add_one_ne_zero _)

/-- **Parameter counting**: fewer than `C(d + n, n)` points are the zeros of a nonzero
polynomial of degree at most `d`. -/
theorem exists_poly_vanish [Fintype σ] (K : Finset (σ → F)) (d : ℕ)
    (hK : #K < (d + Fintype.card σ).choose (Fintype.card σ)) :
    ∃ p : MvPolynomial σ F, p ≠ 0 ∧ p.totalDegree ≤ d ∧ ∀ x ∈ K, eval x p = 0 := by
  classical
  have hcard := Kakeya.card_monos (ι := σ) (q := d + 1) (by omega)
  rw [show d + 1 + Fintype.card σ - 1 = d + Fintype.card σ by omega] at hcard
  have hfin : Module.finrank F (K → F) <
      Module.finrank F (Kakeya.monos (ι := σ) (d + 1) → F) := by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    omega
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).mp
    (LinearMap.ker_ne_bot_of_finrank_lt (f := Kakeya.evalMap _ K) hfin)
  obtain ⟨s, hs⟩ : ∃ s, c s ≠ 0 := by
    by_contra! h; exact hc0 (funext h)
  refine ⟨Kakeya.poly c, fun h0 => hs (by rw [← Kakeya.coeff_poly c s, h0]; simp), ?_,
    fun x hx => congrFun (LinearMap.mem_ker.mp hc) ⟨x, hx⟩⟩
  refine totalDegree_finsetSum_le fun u _ => (totalDegree_monomial_le _ _).trans ?_
  have := Kakeya.mem_monos.mp u.property
  rw [Finsupp.degree_apply] at this
  change u.val.sum (fun _ => id) ≤ _
  rw [Finsupp.sum]
  simp only [id]
  omega

/-- A polynomial vanishing at more than `deg p` points of a line vanishes on the line. -/
theorem restr_eq_zero [Finite σ] {p : MvPolynomial σ F} {x v : σ → F}
    (K : Finset (σ → F)) (hK : ∀ y ∈ K, ∃ t : F, y = x + t • v) (hvan : ∀ y ∈ K, eval y p = 0)
    (hcard : p.totalDegree < #K) : restr p x v = 0 := by
  classical
  choose! τ hτ using hK
  have hinj : Set.InjOn τ K := by
    intro y hy y' hy' h
    rw [hτ y hy, hτ y' hy', h]
  refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (K.image τ) ?_ ?_
  · intro t ht
    obtain ⟨y, hy, rfl⟩ := mem_image.mp ht
    rw [eval_restr, ← hτ y hy, hvan y hy]
  · rw [card_image_of_injOn hinj]
    exact (natDegree_restr_le p x v).trans_lt hcard

/-- If `p` vanishes on the line through `y` with direction `v`, the derivative of `p` at `y` in
the direction `v` vanishes. -/
theorem sum_pderiv_mul_eq_zero [Fintype σ] [CharZero F] {p : MvPolynomial σ F}
    {y v : σ → F} (h : ∀ t : F, eval (y + t • v) p = 0) :
    ∑ i, eval y (pderiv i p) * v i = 0 := by
  have h0 : restr p y v = 0 := Polynomial.funext fun t => by simp [eval_restr, h]
  have := congrArg (Polynomial.eval 0) (derivative_restr p y v)
  rw [h0, map_zero, Polynomial.eval_zero, Polynomial.eval_finsetSum] at this
  simpa [eval_restr] using this.symm

end Poly

section Lines

variable {F : Type*} [Field F]

/-- A line in `F³`, given by a point and a direction. -/
abbrev Line (F : Type*) := (Fin 3 → F) × (Fin 3 → F)

/-- The point `y` lies on the line `ℓ`. -/
def OnLine (ℓ : Line F) (y : Fin 3 → F) : Prop := ∃ t : F, y = ℓ.1 + t • ℓ.2

/-- `y` is a joint of `L`: it lies on three lines of `L` with independent directions. -/
def IsJoint (L : Finset (Line F)) (y : Fin 3 → F) : Prop :=
  ∃ ℓ₁ ∈ L, ∃ ℓ₂ ∈ L, ∃ ℓ₃ ∈ L, OnLine ℓ₁ y ∧ OnLine ℓ₂ y ∧ OnLine ℓ₃ y ∧
    LinearIndependent F ![ℓ₁.2, ℓ₂.2, ℓ₃.2]

/-- A vector orthogonal to three independent vectors of `F³` is zero. -/
theorem eq_zero_of_orth {G : Fin 3 → F} {u : Fin 3 → Fin 3 → F} (hu : LinearIndependent F u)
    (h : ∀ k, ∑ i, G i * u k i = 0) : G = 0 := by
  let φ : (Fin 3 → F) →ₗ[F] F :=
    { toFun := fun w => ∑ i, G i * w i
      map_add' := fun w w' => by simp [mul_add, sum_add_distrib]
      map_smul' := fun r w => by simp [mul_sum, mul_left_comm] }
  have hspan := hu.span_eq_top_of_card_eq_finrank (by simp)
  have hφ : φ = 0 := LinearMap.ext_on_range hspan fun k => h k
  funext i
  have := LinearMap.congr_fun hφ (Pi.single i 1)
  simpa [φ, Pi.single_apply] using this

variable [CharZero F]

/-- **Some line carries at most `d` joints.** -/
theorem exists_line_few {L : Finset (Line F)} {J : Finset (Fin 3 → F)}
    (hJ : ∀ y ∈ J, IsJoint L y) (hne : J.Nonempty) {d : ℕ} (hd : #J < (d + 3).choose 3) :
    ∃ ℓ ∈ L, ∀ K ⊆ J, (∀ y ∈ K, OnLine ℓ y) → #K ≤ d := by
  classical
  by_contra! hmany'
  have hmany : ∀ ℓ ∈ L, d < #(J.filter (OnLine ℓ)) := by
    intro ℓ hℓ
    obtain ⟨K, hKJ, hKℓ, hK⟩ := hmany' ℓ hℓ
    refine hK.trans_le (card_le_card fun y hy => mem_filter.mpr ⟨hKJ hy, hKℓ y hy⟩)
  -- a nonzero polynomial of least degree vanishing on `J`
  have hex : ∃ n, ∃ p : MvPolynomial (Fin 3) F, p ≠ 0 ∧ p.totalDegree = n ∧
      ∀ x ∈ J, eval x p = 0 := by
    obtain ⟨p, hp, -, hvan⟩ := exists_poly_vanish J d (by simpa using hd)
    exact ⟨_, p, hp, rfl, hvan⟩
  obtain ⟨p, hp0, hpdeg, hvan⟩ := Nat.find_spec hex
  have hmin := fun n (h : n < Nat.find hex) => Nat.find_min hex h
  have hdeg : p.totalDegree ≤ d := by
    obtain ⟨q, hq, hqd, hqvan⟩ := exists_poly_vanish J d (by simpa using hd)
    rw [hpdeg]
    exact (Nat.find_min' hex ⟨q, hq, rfl, hqvan⟩).trans hqd
  -- `p` vanishes on every line of `L`
  have hline : ∀ ℓ ∈ L, ∀ t : F, eval (ℓ.1 + t • ℓ.2) p = 0 := by
    intro ℓ hℓ t
    have h0 := restr_eq_zero (J.filter (OnLine ℓ))
      (fun y hy => (mem_filter.mp hy).2) (fun y hy => hvan y (mem_filter.mp hy).1)
      (hdeg.trans_lt (hmany ℓ hℓ))
    rw [← eval_restr, h0, Polynomial.eval_zero]
  -- the gradient of `p` vanishes on `J`
  have hgrad : ∀ y ∈ J, ∀ i, eval y (pderiv i p) = 0 := by
    intro y hy
    obtain ⟨ℓ₁, h₁, ℓ₂, h₂, ℓ₃, h₃, ⟨t₁, e₁⟩, ⟨t₂, e₂⟩, ⟨t₃, e₃⟩, hind⟩ := hJ y hy
    have hdirz : ∀ ℓ ∈ L, ∀ t₀ : F, y = ℓ.1 + t₀ • ℓ.2 →
        ∑ i, eval y (pderiv i p) * ℓ.2 i = 0 := by
      intro ℓ hℓ t₀ e
      refine sum_pderiv_mul_eq_zero fun s => ?_
      have := hline ℓ hℓ (t₀ + s)
      rwa [add_smul, ← add_assoc, ← e] at this
    have := eq_zero_of_orth (G := fun i => eval y (pderiv i p)) hind fun k => by
      fin_cases k
      · exact hdirz ℓ₁ h₁ t₁ e₁
      · exact hdirz ℓ₂ h₂ t₂ e₂
      · exact hdirz ℓ₃ h₃ t₃ e₃
    exact fun i => congrFun this i
  -- by minimality the partial derivatives vanish, so `p` is constant
  have hpd : ∀ i, pderiv i p = 0 := by
    intro i
    by_contra hne0
    have hlt : (pderiv i p).totalDegree < Nat.find hex := by
      have h1 := totalDegree_pderiv_le p i
      have hpos : 0 < p.totalDegree := by
        by_contra h0
        push Not at h0
        have hz : p.totalDegree = 0 := by omega
        rw [totalDegree_eq_zero_iff_eq_C] at hz
        apply hne0
        rw [hz, pderiv_C]
      omega
    exact hmin _ hlt ⟨_, hne0, rfl, fun y hy => hgrad y hy i⟩
  have hC := eq_C_of_pderiv_eq_zero hpd
  obtain ⟨y, hy⟩ := hne
  have := hvan y hy
  rw [hC, eval_C] at this
  exact hp0 (by rw [hC, this, C_0])

/-- **Induction on the lines**: `|J| ≤ |L| d`. -/
theorem card_le_mul {d : ℕ} : ∀ (L : Finset (Line F)),
    ∀ J : Finset (Fin 3 → F), (∀ y ∈ J, IsJoint L y) → #J < (d + 3).choose 3 → #J ≤ #L * d := by
  classical
  intro L
  induction L using Finset.strongInduction with
  | H L ih =>
    intro J hJ hd
    rcases J.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨ℓ, hℓ, hfew'⟩ := exists_line_few hJ hne hd
    have hfew := hfew' (J.filter (OnLine ℓ)) (filter_subset _ _) fun y hy => (mem_filter.mp hy).2
    set J' := J.filter fun y => ¬ OnLine ℓ y
    have hJ' : ∀ y ∈ J', IsJoint (L.erase ℓ) y := by
      intro y hy
      obtain ⟨hyJ, hyℓ⟩ := mem_filter.mp hy
      obtain ⟨ℓ₁, h₁, ℓ₂, h₂, ℓ₃, h₃, o₁, o₂, o₃, hind⟩ := hJ y hyJ
      have hne' : ∀ ℓ' , OnLine ℓ' y → ℓ' ≠ ℓ := fun ℓ' o h => hyℓ (h ▸ o)
      exact ⟨ℓ₁, mem_erase.mpr ⟨hne' _ o₁, h₁⟩, ℓ₂, mem_erase.mpr ⟨hne' _ o₂, h₂⟩, ℓ₃,
        mem_erase.mpr ⟨hne' _ o₃, h₃⟩, o₁, o₂, o₃, hind⟩
    have hJ'card : #J' ≤ #J := card_filter_le _ _
    have ih' := ih (L.erase ℓ) (erase_ssubset hℓ) J' hJ' (hJ'card.trans_lt hd)
    have hsplit : #(J.filter (OnLine ℓ)) + #J' = #J := card_filter_add_card_filter_not _
    rw [card_erase_of_mem hℓ] at ih'
    have hL : 1 ≤ #L := card_pos.mpr ⟨ℓ, hℓ⟩
    have : (#L - 1) * d + d = #L * d := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left d hL)]
    omega

theorem cube_le_six_mul_choose (d : ℕ) : d ^ 3 ≤ 6 * (d + 2).choose 3 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (d + 2) 3
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial] at h
  have : (d + 2 - 2) * ((d + 2 - 1) * ((d + 2 - 0) * 1)) = d * (d + 1) * (d + 2) := by
    rw [show d + 2 - 2 = d by omega, show d + 2 - 1 = d + 1 by omega, Nat.sub_zero]; ring
  nlinarith

/-- **The joints theorem**: `|J|² ≤ 6 |L|³`. -/
theorem card_sq_le {L : Finset (Line F)} {J : Finset (Fin 3 → F)}
    (hJ : ∀ y ∈ J, IsJoint L y) : #J ^ 2 ≤ 6 * #L ^ 3 := by
  classical
  have hex : ∃ d, #J < (d + 3).choose 3 := ⟨#J, by
    have := cube_le_six_mul_choose (#J + 1)
    have hsq : #J ≤ #J ^ 2 := Nat.le_self_pow two_ne_zero _
    have h6 : 6 * #J < (#J + 1) ^ 3 := by nlinarith
    rw [show #J + 1 + 2 = #J + 3 by omega] at this
    omega⟩
  set d := Nat.find hex
  have hd : #J < (d + 3).choose 3 := Nat.find_spec hex
  have hJL := card_le_mul L J hJ hd
  rcases Nat.eq_zero_or_pos d with h0 | hpos
  · have h1 : (0 + 3).choose 3 = 1 := by decide
    rw [h0, h1] at hd
    have : #J = 0 := by omega
    rw [this]; simp
  · have hprev : (d - 1 + 3).choose 3 ≤ #J := by
      by_contra! h
      exact Nat.find_min hex (show d - 1 < d by omega) h
    rw [show d - 1 + 3 = d + 2 by omega] at hprev
    have hcube : d ^ 3 ≤ 6 * #J := (cube_le_six_mul_choose d).trans (by omega)
    rcases Nat.eq_zero_or_pos #J with hJ0 | hJpos
    · rw [hJ0]; simp
    have h3 : #J ^ 3 ≤ (#L * d) ^ 3 := Nat.pow_le_pow_left hJL 3
    rw [mul_pow] at h3
    have h4 : #J ^ 3 ≤ #L ^ 3 * (6 * #J) := h3.trans (Nat.mul_le_mul_left _ hcube)
    have h5 : #J * #J ^ 2 ≤ #J * (6 * #L ^ 3) := by
      calc #J * #J ^ 2 = #J ^ 3 := by ring
        _ ≤ #L ^ 3 * (6 * #J) := h4
        _ = #J * (6 * #L ^ 3) := by ring
    exact Nat.le_of_mul_le_mul_left h5 hJpos

end Lines

end Joints
