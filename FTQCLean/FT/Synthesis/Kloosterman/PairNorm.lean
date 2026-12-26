/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.CircleSum

/-!
# The norm form `x² + s x y + y²`

Writing `t = x + y ω` with `x, y ∈ ℤ[√2]` identifies `ℤ[ω]` with pairs over `ℤ[√2]`, and the
relative norm `t t̄` becomes the binary form `x² + √2 x y + y²` (`ω + ω̄ = √2`, `ω ω̄ = 1`). Over a
quotient ring of `ℤ[√2]` the form `pnorm s` is this binary form with `s` the image of `√2`.

Over a finite field `F` of odd characteristic with `s² = 2`, completing the square
`x² + s x y + y² = (x + s y / 2)² + (s y / 2)²` turns the conic `x² + s x y + y² = c`, `c ≠ 0`,
into a circle. So the conic has `q - 1` points if `-1` is a square in `F` and `q + 1` points
otherwise (`card_pnorm_of_isSquare`, `card_pnorm_of_not_isSquare`), and every nontrivial additive
character `φ` of `F²` satisfies `|∑_{x² + s x y + y² = c} φ (x, y)|⁴ ≤ 3 q² (q + 1)`
(`norm_sum_pnorm_pow_four_le`, from Kloosterman's argument for circles). These are the local
densities and local exponential sums of the norm equation `|u|² + |t|² = 2^k` at the odd primes
of `ℤ[√2]` (Gottesman, Theorem 15.2 (i); see `docs/paper-gaps/thm15_2_clause_i.tex`).
-/

namespace CliffordTExact.NormSum

open Finset

section Ring

variable {Q Q' : Type*} [CommRing Q] [CommRing Q']

/-- The norm form `x² + s x y + y²`. -/
def pnorm (s : Q) (v : Q × Q) : Q := v.1 ^ 2 + s * v.1 * v.2 + v.2 ^ 2

theorem map_pnorm (f : Q →+* Q') (s : Q) (v : Q × Q) :
    f (pnorm s v) = pnorm (f s) (f v.1, f v.2) := by
  simp only [pnorm, map_add, map_mul, map_pow]

/-- The norm form of a sum: `N(v + u) = N(v) + B(v, u) + N(u)` with the polar form
`B(v, u) = u₁ (2 v₁ + s v₂) + u₂ (s v₁ + 2 v₂)`. -/
theorem pnorm_add (s : Q) (v u : Q × Q) :
    pnorm s (v + u) = pnorm s v + (u.1 * (2 * v.1 + s * v.2) + u.2 * (s * v.1 + 2 * v.2)) +
      pnorm s u := by
  simp only [pnorm, Prod.fst_add, Prod.snd_add]
  ring

end Ring

section Field

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- An affine line `α x + β y = γ` in `F²` with `(α, β) ≠ 0` has `q` points. -/
theorem card_affine_line {α β : F} (h : α ≠ 0 ∨ β ≠ 0) (γ : F) :
    (univ.filter fun v : F × F => α * v.1 + β * v.2 = γ).card = Fintype.card F := by
  rw [← card_univ (α := F)]
  rcases h with hα | hβ
  · refine card_nbij' (fun v => v.2) (fun y => ((γ - β * y) / α, y)) (fun _ _ => mem_coe.2
      (mem_univ _)) ?_ ?_ (fun _ _ => rfl)
    · intro y _
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      rw [mul_div_cancel₀ _ hα]
      ring
    · intro v hv
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv
      ext
      · change (γ - β * v.2) / α = v.1
        rw [div_eq_iff hα]
        linear_combination -hv
      · rfl
  · refine card_nbij' (fun v => v.1) (fun x => (x, (γ - α * x) / β)) (fun _ _ => mem_coe.2
      (mem_univ _)) ?_ ?_ (fun _ _ => rfl)
    · intro x _
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      rw [mul_div_cancel₀ _ hβ]
      ring
    · intro v hv
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv
      ext
      · rfl
      · change (γ - α * v.1) / β = v.2
        rw [div_eq_iff hβ]
        linear_combination -hv

omit [Fintype F] [DecidableEq F] in
/-- Completing the square: `x² + s x y + y² = X² + Y²` with `X = x + s y / 2`, `Y = s y / 2`
when `s² = 2`. -/
theorem pnorm_eq_sq_add_sq (h2 : (2 : F) ≠ 0) {s : F} (hs : s ^ 2 = 2) (v : F × F) :
    pnorm s v = (v.1 + s * v.2 / 2) ^ 2 + (s * v.2 / 2) ^ 2 := by
  have e : (v.1 + s * v.2 / 2) ^ 2 + (s * v.2 / 2) ^ 2 =
      v.1 ^ 2 + s * v.1 * v.2 + s ^ 2 / 2 * v.2 ^ 2 := by
    field_simp
    ring
  rw [e, hs, div_self h2, one_mul]
  rfl

/-- The additive automorphism `(X, Y) ↦ (X - Y, s Y)` of `F²` taking the circle `X² + Y² = c` to
the conic `x² + s x y + y² = c`. -/
def ofCircle (s : F) : F × F →+ F × F where
  toFun w := (w.1 - w.2, s * w.2)
  map_zero' := by ext <;> simp
  map_add' w w' := by ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring

omit [Fintype F] [DecidableEq F] in
theorem ofCircle_apply (s : F) (w : F × F) : ofCircle s w = (w.1 - w.2, s * w.2) := rfl

omit [Fintype F] [DecidableEq F] in
theorem pnorm_ofCircle {s : F} (hs : s ^ 2 = 2) (w : F × F) :
    pnorm s (ofCircle s w) = w.1 ^ 2 + w.2 ^ 2 := by
  simp only [ofCircle_apply, pnorm]
  linear_combination (w.1 * w.2) * hs

omit [Fintype F] [DecidableEq F] in
theorem ofCircle_toCircle (h2 : (2 : F) ≠ 0) {s : F} (hs : s ^ 2 = 2) (v : F × F) :
    ofCircle s (v.1 + s * v.2 / 2, s * v.2 / 2) = v := by
  rw [ofCircle_apply]
  ext
  · change v.1 + s * v.2 / 2 - s * v.2 / 2 = v.1
    ring
  · change s * (s * v.2 / 2) = v.2
    rw [← mul_div_assoc, ← mul_assoc, ← sq, hs]
    field_simp

omit [Fintype F] [DecidableEq F] in
theorem toCircle_ofCircle (h2 : (2 : F) ≠ 0) {s : F} (hs : s ^ 2 = 2) (w : F × F) :
    ((ofCircle s w).1 + s * (ofCircle s w).2 / 2, s * (ofCircle s w).2 / 2) = w := by
  rw [ofCircle_apply]
  ext
  · change w.1 - w.2 + s * (s * w.2) / 2 = w.1
    rw [← mul_assoc, ← sq, hs]
    field_simp
    ring
  · change s * (s * w.2) / 2 = w.2
    rw [← mul_assoc, ← sq, hs]
    field_simp

/-- A sum over the conic `x² + s x y + y² = c` is a sum over the circle `X² + Y² = c`. -/
theorem sum_pnorm_eq_sum_circle {M : Type*} [AddCommMonoid M] (h2 : (2 : F) ≠ 0) {s : F}
    (hs : s ^ 2 = 2) (c : F) (f : F × F → M) :
    ∑ v ∈ univ.filter (fun v : F × F => pnorm s v = c), f v =
      ∑ w ∈ Kloosterman.circle c, f (ofCircle s w) := by
  refine sum_nbij' (fun v => (v.1 + s * v.2 / 2, s * v.2 / 2)) (fun w => ofCircle s w)
    ?_ ?_ ?_ ?_ ?_
  · intro v hv
    have hv' : pnorm s v = c := (mem_filter.1 (mem_coe.1 hv)).2
    exact mem_coe.2 (Kloosterman.mem_circle.2 (by rw [← hv', pnorm_eq_sq_add_sq h2 hs]))
  · intro w hw
    have hw' := Kloosterman.mem_circle.1 (mem_coe.1 hw)
    exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, by rw [pnorm_ofCircle hs, hw']⟩)
  · intro v _
    exact ofCircle_toCircle h2 hs v
  · intro w _
    exact toCircle_ofCircle h2 hs w
  · intro v _
    rw [ofCircle_toCircle h2 hs v]

theorem card_pnorm_eq_card_circle (h2 : (2 : F) ≠ 0) {s : F} (hs : s ^ 2 = 2) (c : F) :
    (univ.filter fun v : F × F => pnorm s v = c).card = (Kloosterman.circle c).card := by
  simpa using sum_pnorm_eq_sum_circle h2 hs c (fun _ => (1 : ℕ))

/-- The conic `x² + s x y + y² = c`, `c ≠ 0`, has `q - 1` points when `-1` is a square. -/
theorem card_pnorm_of_isSquare (h2 : (2 : F) ≠ 0) {s : F} (hs : s ^ 2 = 2)
    (hi : IsSquare (-1 : F)) {c : F} (hc : c ≠ 0) :
    (univ.filter fun v : F × F => pnorm s v = c).card = Fintype.card F - 1 := by
  rw [card_pnorm_eq_card_circle h2 hs, Kloosterman.card_circle_of_isSquare h2 hi hc]

/-- The conic `x² + s x y + y² = c`, `c ≠ 0`, has `q + 1` points when `-1` is not a square. -/
theorem card_pnorm_of_not_isSquare (h2 : (2 : F) ≠ 0) {s : F} (hs : s ^ 2 = 2)
    (hi : ¬IsSquare (-1 : F)) {c : F} (hc : c ≠ 0) :
    (univ.filter fun v : F × F => pnorm s v = c).card = Fintype.card F + 1 := by
  rw [card_pnorm_eq_card_circle h2 hs, Kloosterman.card_circle_of_not_isSquare h2 hi hc]

omit [Fintype F] [DecidableEq F] in
/-- Every additive character of `F²` is `r ↦ ψ (c₁ r₁ + c₂ r₂)` for a fixed nontrivial `ψ`. -/
theorem exists_eq_mulShift_pairChar [Finite F] {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    (φ : AddChar (F × F) ℂ) : ∃ c : F × F, φ = (Kloosterman.pairChar ψ).mulShift c := by
  have := Fintype.ofFinite F
  have hinj := AddChar.to_mulShift_inj_of_isPrimitive (Kloosterman.isPrimitive_pairChar hψ)
  have hbij : Function.Bijective (Kloosterman.pairChar ψ).mulShift :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by rw [AddChar.card_eq]⟩
  obtain ⟨c, hc⟩ := hbij.2 φ
  exact ⟨c, hc.symm⟩

/-- **Kloosterman's bound for the conic**: for a nontrivial additive character `φ` of `F²` and
`c ≠ 0`, `|∑_{x² + s x y + y² = c} φ (x, y)|⁴ ≤ 3 q² (q + 1)`. -/
theorem norm_sum_pnorm_pow_four_le (h2 : (2 : F) ≠ 0) {s : F} (hs : s ^ 2 = 2) {c : F}
    (hc : c ≠ 0) {φ : AddChar (F × F) ℂ} (hφ : φ ≠ 1) :
    ‖∑ v ∈ univ.filter (fun v : F × F => pnorm s v = c), φ v‖ ^ 4 ≤
      3 * (Fintype.card F : ℝ) ^ 2 * (Fintype.card F + 1) := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : AddChar F ℂ, ψ ≠ 1 := by
    have : 1 < Fintype.card (AddChar F ℂ) := by
      rw [AddChar.card_eq]
      exact Fintype.one_lt_card
    obtain ⟨ψ, hψ⟩ := Fintype.exists_ne_of_one_lt_card this 1
    exact ⟨ψ, hψ⟩
  set φ' : AddChar (F × F) ℂ := φ.compAddMonoidHom (ofCircle s)
  have hφ' : φ' ≠ 1 := by
    intro h
    refine hφ (AddChar.eq_one_iff.2 fun v => ?_)
    rw [← ofCircle_toCircle h2 hs v]
    exact AddChar.eq_one_iff.1 h _
  obtain ⟨c', hc'⟩ := exists_eq_mulShift_pairChar hψ φ'
  have hc'0 : c' ≠ 0 := by
    rintro rfl
    rw [AddChar.mulShift_zero] at hc'
    exact hφ' hc'
  have hsum : ∑ v ∈ univ.filter (fun v : F × F => pnorm s v = c), φ v =
      Kloosterman.expSum (Kloosterman.pairChar ψ) (Kloosterman.circle c) c' := by
    rw [sum_pnorm_eq_sum_circle h2 hs, Kloosterman.expSum]
    refine sum_congr rfl fun w _ => ?_
    change φ' w = _
    rw [hc', AddChar.mulShift_apply]
  rw [hsum]
  refine (Kloosterman.norm_expSum_circle_pow_four_le hψ h2 hc hc'0).trans ?_
  gcongr
  exact_mod_cast Kloosterman.card_circle_le h2 hc

end Field

end CliffordTExact.NormSum
