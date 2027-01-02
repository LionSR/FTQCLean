/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.CharP.Pi
import FTQCLean.FT.Surface.LatticeSurgery.MultiCornerPatch
import FTQCLean.Stabilizer.CSSLogicalBasis

/-!
# Full-distance planar surface-code patch with `2N + 2` corners

Litinski, *A Game of Surface Codes*, arXiv:1808.02892, Appendix "Extended rules"
(`parallelproducts.tex` lines 1103–1105 and Fig. `oldpatches`): a planar surface-code patch with
`2N + 2` corners represents `N` logical qubits, with alternating dashed (`X`) and solid (`Z`)
boundary segments carrying `X_1, X_1 X_2, …, X_{N-1} X_N, X_N` and `Z_1, …, Z_N, Z_1 ⋯ Z_N`.

Whereas `FTQCLean/FT/Surface/LatticeSurgery/MultiCornerPatchCode.lean` joins `N + 1` teeth by a
one-qubit-wide strip (yielding `d_X ≥ m + 1` but `d_Z = 1`), this file constructs a rectangular
planar surface-code patch `MultiCornerPatch.wideCode R m` representing `N = R + 1` logical qubits
(`2(R + 1) + 2` corners) with exact distance `d_X = d_Z = d = m + 2` in **both** sectors for every
`R m : ℕ` (resolving the distance-`1` neck restriction in
`docs/paper-gaps/litinski19_multicorner_patch.tex`).

## Geometry

Take the planar surface-code grid of height `H = (2R + 1)(m + 2)` rows and width `m + 2` columns,
partitioned vertically into `2R + 1` horizontal bands of height `d = m + 2`:
* On the left boundary (column `0`), the `R + 1` even bands `2k` (`k = 0, …, R`) keep their primal
  qubits (carrying the `R + 1` solid boundary segments `Z_1, …, Z_{R+1}`), while the `R` odd bands
  `2k + 1` delete column-`0` primal qubits and the `d + 1` touching column-`0` `X`-checks (turning
  those `R` left segments into dashed boundaries carrying `X_1 X_2, …, X_R X_{R+1}`).
* The top and bottom boundaries carry `X_1` and `X_{R+1}` (dashed); the entire right boundary
  (column `m + 1`) carries `Z_1 ⋯ Z_{R+1}` (solid).

## Main results

* `MultiCornerPatch.wideCode R m`: CSS code on `WideQubit R m`.
* `MultiCornerPatch.numLogical_wideCode`: encodes exactly `R + 1` logical qubits.
* `MultiCornerPatch.wideXStr`, `MultiCornerPatch.wideZStr`: the `R + 2` dashed and `R + 2` solid
  boundary strings, with `wideXStr_dotProduct_wideZStr` matching the tile-game edges
  `xEdge`, `zEdge`, and `sum_wideXStr_mem`, `sum_wideZStr_mem` showing each product is a stabilizer.
* `MultiCornerPatch.isLogicalBasis_wideCode`, `MultiCornerPatch.wideLogicalFrame`,
  `MultiCornerPatch.logicalHom_wideXStr`, `MultiCornerPatch.logicalHom_wideZStr`: explicit logical
  frame identifying `N(S)/S ≃* Pauli (Fin (R + 1))` and mapping every boundary string to
  `Pauli.ofX (xEdge j)` / `Pauli.ofZ (zEdge k)`.
* `MultiCornerPatch.xDistGE_wideCode`, `MultiCornerPatch.zDistGE_wideCode`,
  `MultiCornerPatch.xDistance_wideCode`, `MultiCornerPatch.zDistance_wideCode`,
  `MultiCornerPatch.distance_wideCode`: exact distances `d_X = d_Z = d = m + 2` in both sectors,
  proved by exhibiting `m + 2` pairwise disjoint equivalent representatives for every logical
  basis operator.
-/

open Matrix

namespace MultiCornerPatch

variable {R m : ℕ}

/-- Total number of primal rows `(2R + 1)(m + 2)` of the `2(R + 1) + 2`-corner planar patch. -/
abbrev wideH (R m : ℕ) : ℕ := (2 * R + 1) * (m + 2)

/-- Number of vertical row gaps `wideH R m - 1 = 2R(m + 2) + (m + 1)`. -/
abbrev wideHPred (R m : ℕ) : ℕ := 2 * R * (m + 2) + (m + 1)

/-- Qubit index type of the full-distance `2(R + 1) + 2`-corner planar patch:
* `Sum.inl (k, t)`: left-column (`c = 0`) primal qubit in even band `2k` at row `2k(m + 2) + t`;
* `Sum.inr (Sum.inl (r, c))`: interior/right primal qubit at row `r`, column `c + 1`;
* `Sum.inr (Sum.inr (r, c))`: dual qubit at vertical gap `r`, column gap `c`. -/
abbrev WideQubit (R m : ℕ) :=
  (Fin (R + 1) × Fin (m + 2)) ⊕
    ((Fin (wideH R m) × Fin (m + 1)) ⊕ (Fin (wideHPred R m) × Fin (m + 1)))

/-- `X`-check index type: `Sum.inl (k, s)` for column `0` inside even band `2k`, and
`Sum.inr (r, c)` for column `c + 1` at row gap `r`. -/
abbrev WideXCheck (R m : ℕ) :=
  (Fin (R + 1) × Fin (m + 1)) ⊕ (Fin (wideHPred R m) × Fin (m + 1))

/-- `Z`-check index type: every row `r` and horizontal gap `c`. -/
abbrev WideZCheck (R m : ℕ) := Fin (wideH R m) × Fin (m + 1)

private theorem wideHPred_add_one (R m : ℕ) : wideHPred R m + 1 = wideH R m := by
  simp only [wideHPred, wideH]; ring

private theorem sum_eq_add_of_two {α : Type*} {s : Finset α}
    {f : α → F2} {a b : α} (hab : a ≠ b) (ha : a ∈ s) (hb : b ∈ s)
    (h0 : ∀ x ∈ s, x ≠ a → x ≠ b → f x = 0) :
    ∑ x ∈ s, f x = f a + f b := by
  classical
  rw [← Finset.sum_pair hab]
  refine (Finset.sum_subset ?_ fun x hx hxm => ?_).symm
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxm
    exact h0 x hx hxm.1 hxm.2

/-- The `X`-check matrix of the full-distance `2(R + 1) + 2`-corner planar patch. -/
def wideHX (R m : ℕ) : Matrix (WideXCheck R m) (WideQubit R m) F2 :=
  Matrix.of fun x q =>
    match x, q with
    | Sum.inl (k, s), Sum.inl (k', t) =>
        if k' = k ∧ (t.val = s.val ∨ t.val = s.val + 1) then 1 else 0
    | Sum.inl _, Sum.inr (Sum.inl _) => 0
    | Sum.inl (k, s), Sum.inr (Sum.inr (r, c)) =>
        if r.val = 2 * k.val * (m + 2) + s.val ∧ c.val = 0 then 1 else 0
    | Sum.inr _, Sum.inl _ => 0
    | Sum.inr (r, c), Sum.inr (Sum.inl (r', c')) =>
        if (r'.val = r.val ∨ r'.val = r.val + 1) ∧ c' = c then 1 else 0
    | Sum.inr (r, c), Sum.inr (Sum.inr (r', c')) =>
        if r' = r ∧ (c'.val = c.val ∨ c'.val = c.val + 1) then 1 else 0

/-- The `Z`-check matrix of the full-distance `2(R + 1) + 2`-corner planar patch. -/
def wideHZ (R m : ℕ) : Matrix (WideZCheck R m) (WideQubit R m) F2 :=
  Matrix.of fun y q =>
    match y, q with
    | (r, c), Sum.inl (k, t) =>
        if c.val = 0 ∧ r.val = 2 * k.val * (m + 2) + t.val then 1 else 0
    | (r, c), Sum.inr (Sum.inl (r', c')) =>
        if r' = r ∧ (c'.val = c.val ∨ c'.val + 1 = c.val) then 1 else 0
    | (r, c), Sum.inr (Sum.inr (r', c')) =>
        if (r'.val = r.val ∨ r'.val + 1 = r.val) ∧ c' = c then 1 else 0

private theorem wideHX_inl_inl (k : Fin (R + 1)) (s : Fin (m + 1))
    (k' : Fin (R + 1)) (t : Fin (m + 2)) :
    wideHX R m (Sum.inl (k, s)) (Sum.inl (k', t)) =
      if k' = k ∧ (t.val = s.val ∨ t.val = s.val + 1) then 1 else 0 := rfl

private theorem wideHX_inl_inr_inl (p : Fin (R + 1) × Fin (m + 1))
    (q : Fin (wideH R m) × Fin (m + 1)) :
    wideHX R m (Sum.inl p) (Sum.inr (Sum.inl q)) = 0 := rfl

private theorem wideHX_inl_inr_inr (k : Fin (R + 1)) (s : Fin (m + 1))
    (r : Fin (wideHPred R m)) (c : Fin (m + 1)) :
    wideHX R m (Sum.inl (k, s)) (Sum.inr (Sum.inr (r, c))) =
      if r.val = 2 * k.val * (m + 2) + s.val ∧ c.val = 0 then 1 else 0 := rfl

private theorem wideHX_inr_inl (p : Fin (wideHPred R m) × Fin (m + 1))
    (q : Fin (R + 1) × Fin (m + 2)) :
    wideHX R m (Sum.inr p) (Sum.inl q) = 0 := rfl

private theorem wideHX_inr_inr_inl (r : Fin (wideHPred R m)) (c : Fin (m + 1))
    (r' : Fin (wideH R m)) (c' : Fin (m + 1)) :
    wideHX R m (Sum.inr (r, c)) (Sum.inr (Sum.inl (r', c'))) =
      if (r'.val = r.val ∨ r'.val = r.val + 1) ∧ c' = c then 1 else 0 := rfl

private theorem wideHX_inr_inr_inr (r : Fin (wideHPred R m)) (c : Fin (m + 1))
    (r' : Fin (wideHPred R m)) (c' : Fin (m + 1)) :
    wideHX R m (Sum.inr (r, c)) (Sum.inr (Sum.inr (r', c'))) =
      if r' = r ∧ (c'.val = c.val ∨ c'.val = c.val + 1) then 1 else 0 := rfl

private theorem wideHZ_inl (r : Fin (wideH R m)) (c : Fin (m + 1))
    (k : Fin (R + 1)) (t : Fin (m + 2)) :
    wideHZ R m (r, c) (Sum.inl (k, t)) =
      if c.val = 0 ∧ r.val = 2 * k.val * (m + 2) + t.val then 1 else 0 := rfl

private theorem wideHZ_inr_inl (r : Fin (wideH R m)) (c : Fin (m + 1))
    (r' : Fin (wideH R m)) (c' : Fin (m + 1)) :
    wideHZ R m (r, c) (Sum.inr (Sum.inl (r', c'))) =
      if r' = r ∧ (c'.val = c.val ∨ c'.val + 1 = c.val) then 1 else 0 := rfl

private theorem wideHZ_inr_inr (r : Fin (wideH R m)) (c : Fin (m + 1))
    (r' : Fin (wideHPred R m)) (c' : Fin (m + 1)) :
    wideHZ R m (r, c) (Sum.inr (Sum.inr (r', c'))) =
      if (r'.val = r.val ∨ r'.val + 1 = r.val) ∧ c' = c then 1 else 0 := rfl

/-- The `X` and `Z` checks of `wideCode R m` commute. -/
theorem wideHX_mul_wideHZ_transpose (R m : ℕ) : wideHX R m * (wideHZ R m)ᵀ = 0 := by
  ext x y
  rcases y with ⟨ry, cy⟩
  rw [Matrix.mul_apply', Matrix.zero_apply]
  change (∑ q : WideQubit R m, wideHX R m x q * wideHZ R m (ry, cy) q) = 0
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  rcases x with ⟨kx, sx⟩ | ⟨rx, cx⟩
  · have hmid : ∑ p : Fin (wideH R m) × Fin (m + 1),
        wideHX R m (Sum.inl (kx, sx)) (Sum.inr (Sum.inl p)) *
          wideHZ R m (ry, cy) (Sum.inr (Sum.inl p)) = 0 := by
      simp [wideHX_inl_inr_inl]
    have hlt : 2 * kx.val * (m + 2) + sx.val < wideHPred R m := by
      have hk := kx.isLt; have hs := sx.isLt
      simp only [wideHPred]
      have : 2 * kx.val * (m + 2) ≤ 2 * R * (m + 2) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      omega
    let r₀ : Fin (wideHPred R m) := ⟨2 * kx.val * (m + 2) + sx.val, hlt⟩
    let c₀ : Fin (m + 1) := ⟨0, Nat.succ_pos m⟩
    have hright : ∑ p : Fin (wideHPred R m) × Fin (m + 1),
        wideHX R m (Sum.inl (kx, sx)) (Sum.inr (Sum.inr p)) *
          wideHZ R m (ry, cy) (Sum.inr (Sum.inr p)) =
        if cy.val = 0 ∧ (ry.val = r₀.val ∨ ry.val = r₀.val + 1) then 1 else 0 := by
      rw [Finset.sum_eq_single (r₀, c₀)]
      · rw [wideHX_inl_inr_inr, wideHZ_inr_inr]
        have h1 : r₀.val = 2 * kx.val * (m + 2) + sx.val ∧ c₀.val = 0 := ⟨rfl, rfl⟩
        rw [ite_eq_left h1, one_mul]
        by_cases h : cy.val = 0 ∧ (ry.val = r₀.val ∨ ry.val = r₀.val + 1)
        · have h2 : (r₀.val = ry.val ∨ r₀.val + 1 = ry.val) ∧ c₀ = cy :=
            ⟨by omega, Fin.ext (by simp [c₀]; omega)⟩
          rw [ite_eq_left h2, ite_eq_left h]
        · have h2 : ¬ ((r₀.val = ry.val ∨ r₀.val + 1 = ry.val) ∧ c₀ = cy) := by
            rintro ⟨hr, hc⟩; apply h
            exact ⟨by have := congrArg Fin.val hc; simp [c₀] at this; omega, by omega⟩
          rw [ite_eq_right h2, ite_eq_right h]
      · rintro ⟨r', c'⟩ _ hne
        rw [wideHX_inl_inr_inr]
        have : ¬ (r'.val = 2 * kx.val * (m + 2) + sx.val ∧ c'.val = 0) := fun ⟨hr, hc⟩ =>
          hne (Prod.ext (Fin.ext hr) (Fin.ext hc))
        rw [ite_eq_right this, zero_mul]
      · simp
    let t₀ : Fin (m + 2) := ⟨sx.val, by omega⟩
    let t₁ : Fin (m + 2) := ⟨sx.val + 1, by omega⟩
    have htne : (kx, t₀) ≠ (kx, t₁) := fun h => by
      have := congrArg (fun p => p.2.val) h; simp [t₀, t₁] at this
    have hleft : ∑ p : Fin (R + 1) × Fin (m + 2),
        wideHX R m (Sum.inl (kx, sx)) (Sum.inl p) * wideHZ R m (ry, cy) (Sum.inl p) =
        if cy.val = 0 ∧ (ry.val = r₀.val ∨ ry.val = r₀.val + 1) then 1 else 0 := by
      rw [sum_eq_add_of_two htne (Finset.mem_univ _) (Finset.mem_univ _)]
      · rw [wideHX_inl_inl, wideHX_inl_inl, wideHZ_inl, wideHZ_inl]
        have ha : kx = kx ∧ (t₀.val = sx.val ∨ t₀.val = sx.val + 1) := ⟨rfl, Or.inl rfl⟩
        have hb : kx = kx ∧ (t₁.val = sx.val ∨ t₁.val = sx.val + 1) := ⟨rfl, Or.inr rfl⟩
        rw [ite_eq_left ha, ite_eq_left hb, one_mul, one_mul]
        by_cases hcy : cy.val = 0
        · by_cases h0 : ry.val = r₀.val
          · have h0' : cy.val = 0 ∧ ry.val = 2 * kx.val * (m + 2) + t₀.val := ⟨hcy, h0⟩
            have h1' : ¬ (cy.val = 0 ∧ ry.val = 2 * kx.val * (m + 2) + t₁.val) := by
              simp [t₁, r₀] at h0 ⊢; omega
            rw [ite_eq_left h0', ite_eq_right h1', add_zero, ite_eq_left ⟨hcy, Or.inl h0⟩]
          · by_cases h1 : ry.val = r₀.val + 1
            · have h0' : ¬ (cy.val = 0 ∧ ry.val = 2 * kx.val * (m + 2) + t₀.val) := by
                simp [t₀, r₀] at h0 ⊢; omega
              have h1' : cy.val = 0 ∧ ry.val = 2 * kx.val * (m + 2) + t₁.val :=
                ⟨hcy, by simp only [t₁, r₀] at h1 ⊢; omega⟩
              rw [ite_eq_right h0', ite_eq_left h1', zero_add, ite_eq_left ⟨hcy, Or.inr h1⟩]
            · have h0' : ¬ (cy.val = 0 ∧ ry.val = 2 * kx.val * (m + 2) + t₀.val) := by
                simp [t₀, r₀] at h0 ⊢; omega
              have h1' : ¬ (cy.val = 0 ∧ ry.val = 2 * kx.val * (m + 2) + t₁.val) := by
                simp [t₁, r₀] at h1 ⊢; omega
              have hn : ¬ (cy.val = 0 ∧ (ry.val = r₀.val ∨ ry.val = r₀.val + 1)) := by
                rintro ⟨_, h | h⟩ <;> contradiction
              rw [ite_eq_right h0', ite_eq_right h1', add_zero, ite_eq_right hn]
        · have h0' : ¬ (cy.val = 0 ∧ ry.val = 2 * kx.val * (m + 2) + t₀.val) := fun h => hcy h.1
          have h1' : ¬ (cy.val = 0 ∧ ry.val = 2 * kx.val * (m + 2) + t₁.val) := fun h => hcy h.1
          have hn : ¬ (cy.val = 0 ∧ (ry.val = r₀.val ∨ ry.val = r₀.val + 1)) := fun h => hcy h.1
          rw [ite_eq_right h0', ite_eq_right h1', add_zero, ite_eq_right hn]
      · rintro ⟨k', t⟩ _ hne0 hne1
        rw [wideHX_inl_inl]
        have : ¬ (k' = kx ∧ (t.val = sx.val ∨ t.val = sx.val + 1)) := by
          rintro ⟨rfl, ht | ht⟩
          · exact hne0 (Prod.ext rfl (Fin.ext ht))
          · exact hne1 (Prod.ext rfl (Fin.ext ht))
        rw [ite_eq_right this, zero_mul]
    rw [hleft, hmid, hright, zero_add, CharTwo.add_self_eq_zero]
  · have hleft : ∑ p : Fin (R + 1) × Fin (m + 2),
        wideHX R m (Sum.inr (rx, cx)) (Sum.inl p) * wideHZ R m (ry, cy) (Sum.inl p) = 0 := by
      simp [wideHX_inr_inl]
    have hmid : ∑ p : Fin (wideH R m) × Fin (m + 1),
        wideHX R m (Sum.inr (rx, cx)) (Sum.inr (Sum.inl p)) *
          wideHZ R m (ry, cy) (Sum.inr (Sum.inl p)) =
        if (ry.val = rx.val ∨ ry.val = rx.val + 1) ∧
            (cx.val = cy.val ∨ cx.val + 1 = cy.val) then 1 else 0 := by
      rw [Finset.sum_eq_single (ry, cx)]
      · rw [wideHX_inr_inr_inl, wideHZ_inr_inl]
        by_cases h1 : ry.val = rx.val ∨ ry.val = rx.val + 1
        · by_cases h2 : cx.val = cy.val ∨ cx.val + 1 = cy.val
          · rw [ite_eq_left ⟨h1, rfl⟩, ite_eq_left ⟨rfl, h2⟩, one_mul, ite_eq_left ⟨h1, h2⟩]
          · rw [ite_eq_left ⟨h1, rfl⟩, ite_eq_right (fun h => h2 h.2), mul_zero,
              ite_eq_right (fun h => h2 h.2)]
        · rw [ite_eq_right (fun h => h1 h.1), zero_mul, ite_eq_right (fun h => h1 h.1)]
      · rintro ⟨r', c'⟩ _ hne
        rw [wideHX_inr_inr_inl, wideHZ_inr_inl]
        by_cases hc : c' = cx
        · have hr : ¬ (r' = ry ∧ (c'.val = cy.val ∨ c'.val + 1 = cy.val)) :=
            fun h => hne (Prod.ext h.1 hc)
          rw [ite_eq_right hr, mul_zero]
        · have hcx : ¬ ((r'.val = rx.val ∨ r'.val = rx.val + 1) ∧ c' = cx) := fun h => hc h.2
          rw [ite_eq_right hcx, zero_mul]
      · simp
    have hright : ∑ p : Fin (wideHPred R m) × Fin (m + 1),
        wideHX R m (Sum.inr (rx, cx)) (Sum.inr (Sum.inr p)) *
          wideHZ R m (ry, cy) (Sum.inr (Sum.inr p)) =
        if (ry.val = rx.val ∨ ry.val = rx.val + 1) ∧
            (cx.val = cy.val ∨ cx.val + 1 = cy.val) then 1 else 0 := by
      rw [Finset.sum_eq_single (rx, cy)]
      · rw [wideHX_inr_inr_inr, wideHZ_inr_inr]
        by_cases h : (ry.val = rx.val ∨ ry.val = rx.val + 1) ∧
            (cx.val = cy.val ∨ cx.val + 1 = cy.val)
        · have h1 : rx = rx ∧ (cy.val = cx.val ∨ cy.val = cx.val + 1) := ⟨rfl, by omega⟩
          have h2 : (rx.val = ry.val ∨ rx.val + 1 = ry.val) ∧ cy = cy := ⟨by omega, rfl⟩
          rw [ite_eq_left h1, ite_eq_left h2, one_mul, ite_eq_left h]
        · by_cases h1 : cy.val = cx.val ∨ cy.val = cx.val + 1
          · have h2 : ¬ ((rx.val = ry.val ∨ rx.val + 1 = ry.val) ∧ cy = cy) := by
              rintro ⟨hr, _⟩; exact h ⟨by omega, by omega⟩
            rw [ite_eq_left ⟨rfl, h1⟩, ite_eq_right h2, mul_zero, ite_eq_right h]
          · rw [ite_eq_right (fun hx => h1 hx.2), zero_mul, ite_eq_right h]
      · rintro ⟨r', c'⟩ _ hne
        rw [wideHX_inr_inr_inr, wideHZ_inr_inr]
        by_cases hr : r' = rx
        · have hc : ¬ ((r'.val = ry.val ∨ r'.val + 1 = ry.val) ∧ c' = cy) :=
            fun h => hne (Prod.ext hr h.2)
          rw [ite_eq_right hc, mul_zero]
        · have hrx : ¬ (r' = rx ∧ (c'.val = cx.val ∨ c'.val = cx.val + 1)) := fun h => hr h.1
          rw [ite_eq_right hrx, zero_mul]
      · simp
    rw [hleft, zero_add, hmid, hright, CharTwo.add_self_eq_zero]

/-- **The full-distance `2(R + 1) + 2`-corner planar surface-code patch** (Litinski,
arXiv:1808.02892, Appendix "Extended rules", Fig. `oldpatches`): encodes `R + 1` logical qubits
with exact distance `m + 2` in both `X` and `Z` sectors. -/
def wideCode (R m : ℕ) : CSSCode (WideQubit R m) :=
  CSSCode.ofCheck (wideHX R m) (wideHZ R m) (wideHX_mul_wideHZ_transpose R m)

/-! ### Linear independence of checks and logical qubit count -/

/-- The `Z`-check rows of `wideCode R m` are linearly independent: reverse induction on column
`c` from `m` down to `0` isolates each `(r, c)` at primal qubit `(r, c + 1)`. -/
theorem linearIndependent_wideHZ_row (R m : ℕ) :
    LinearIndependent F2 (wideHZ R m).row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hcol : ∀ d (_ : d < m + 1) (r : Fin (wideH R m)),
      g (r, ⟨m - d, by omega⟩) = 0 := by
    intro d
    induction d with
    | zero =>
      intro _ r
      let c : Fin (m + 1) := ⟨m, by omega⟩
      have hq := congrFun hg (Sum.inr (Sum.inl (r, c)))
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Matrix.row_apply] at hq
      rw [Finset.sum_eq_single (r, c)] at hq
      · rw [wideHZ_inr_inl, ite_eq_left ⟨rfl, Or.inl rfl⟩, mul_one] at hq; exact hq
      · rintro ⟨r', c'⟩ _ hne
        rw [wideHZ_inr_inl]
        have : ¬ (r = r' ∧ (c.val = c'.val ∨ c.val + 1 = c'.val)) := by
          rintro ⟨rfl, hc0 | hc1⟩
          · exact hne (Prod.ext rfl (Fin.ext hc0.symm))
          · simp [c] at hc1; omega
        rw [ite_eq_right this, mul_zero]
      · simp
    | succ d ih =>
      intro hd r
      let c : Fin (m + 1) := ⟨m - (d + 1), by omega⟩
      let c' : Fin (m + 1) := ⟨m - d, by omega⟩
      have hq := congrFun hg (Sum.inr (Sum.inl (r, c)))
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Matrix.row_apply] at hq
      have hne : (r, c) ≠ (r, c') := fun h => by
        have := congrArg (fun p => p.2.val) h; simp [c, c'] at this; omega
      rw [sum_eq_add_of_two hne (Finset.mem_univ _) (Finset.mem_univ _)] at hq
      · rw [ih (by omega) r, zero_mul, add_zero, wideHZ_inr_inl,
          ite_eq_left ⟨rfl, Or.inl rfl⟩, mul_one] at hq
        exact hq
      · rintro ⟨ry, cy⟩ _ hne0 hne1
        rw [wideHZ_inr_inl]
        have : ¬ (r = ry ∧ (c.val = cy.val ∨ c.val + 1 = cy.val)) := by
          rintro ⟨rfl, hc0 | hc1⟩
          · exact hne0 (Prod.ext rfl (Fin.ext hc0.symm))
          · exact hne1 (Prod.ext rfl (Fin.ext (by simp [c, c'] at hc1 ⊢; omega)))
        rw [ite_eq_right this, mul_zero]
  rintro ⟨r, c⟩
  have h := hcol (m - c.val) (by omega) r
  have hc : (⟨m - (m - c.val), by omega⟩ : Fin (m + 1)) = c := Fin.ext (by dsimp; omega)
  rwa [hc] at h

/-- The `X`-check rows of `wideCode R m` are linearly independent: induction on row index isolates
every column-`0` check inside its even band and every interior/right check in its column. -/
theorem linearIndependent_wideHX_row (R m : ℕ) :
    LinearIndependent F2 (wideHX R m).row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hleft : ∀ k (s : ℕ) (hs : s < m + 1), g (Sum.inl (k, ⟨s, hs⟩)) = 0 := by
    intro k s
    induction s with
    | zero =>
      intro hs
      let s₀ : Fin (m + 1) := ⟨0, hs⟩
      let t₀ : Fin (m + 2) := ⟨0, Nat.succ_pos _⟩
      have hq := congrFun hg (Sum.inl (k, t₀))
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Matrix.row_apply, Fintype.sum_sum_type] at hq
      have hr0 : ∑ p : Fin (wideHPred R m) × Fin (m + 1),
          g (Sum.inr p) * wideHX R m (Sum.inr p) (Sum.inl (k, t₀)) = 0 := by
        simp [wideHX_inr_inl]
      rw [hr0, add_zero, Finset.sum_eq_single (k, s₀)] at hq
      · rw [wideHX_inl_inl, ite_eq_left ⟨rfl, Or.inl rfl⟩, mul_one] at hq; exact hq
      · rintro ⟨k', s'⟩ _ hne
        rw [wideHX_inl_inl]
        have : ¬ (k = k' ∧ (t₀.val = s'.val ∨ t₀.val = s'.val + 1)) := by
          rintro ⟨rfl, hs0 | hs1⟩
          · exact hne (Prod.ext rfl (Fin.ext hs0.symm))
          · simp [t₀] at hs1
        rw [ite_eq_right this, mul_zero]
      · simp
    | succ s ih =>
      intro hs
      let s₀ : Fin (m + 1) := ⟨s, by omega⟩
      let s₁ : Fin (m + 1) := ⟨s + 1, hs⟩
      let t₁ : Fin (m + 2) := ⟨s + 1, by omega⟩
      have hq := congrFun hg (Sum.inl (k, t₁))
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Matrix.row_apply, Fintype.sum_sum_type] at hq
      have hr0 : ∑ p : Fin (wideHPred R m) × Fin (m + 1),
          g (Sum.inr p) * wideHX R m (Sum.inr p) (Sum.inl (k, t₁)) = 0 := by
        simp [wideHX_inr_inl]
      rw [hr0, add_zero] at hq
      have hne : (k, s₀) ≠ (k, s₁) := fun h => by
        have := congrArg (fun p => p.2.val) h; simp [s₀, s₁] at this
      rw [sum_eq_add_of_two hne (Finset.mem_univ _) (Finset.mem_univ _)] at hq
      · rw [ih (by omega), zero_mul, zero_add, wideHX_inl_inl,
          ite_eq_left ⟨rfl, Or.inl rfl⟩, mul_one] at hq
        exact hq
      · rintro ⟨k', s'⟩ _ hne0 hne1
        rw [wideHX_inl_inl]
        have : ¬ (k = k' ∧ (t₁.val = s'.val ∨ t₁.val = s'.val + 1)) := by
          rintro ⟨rfl, h1 | h2⟩
          · exact hne1 (Prod.ext rfl (Fin.ext h1.symm))
          · exact hne0 (Prod.ext rfl (Fin.ext (by simp [s₀, t₁] at h2 ⊢; omega)))
        rw [ite_eq_right this, mul_zero]
  have hright : ∀ c (r : ℕ) (hr : r < wideHPred R m), g (Sum.inr (⟨r, hr⟩, c)) = 0 := by
    intro c r
    induction r with
    | zero =>
      intro hr
      let r₀ : Fin (wideHPred R m) := ⟨0, hr⟩
      let rq : Fin (wideH R m) := ⟨0, by rw [← wideHPred_add_one]; omega⟩
      have hq := congrFun hg (Sum.inr (Sum.inl (rq, c)))
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Matrix.row_apply, Fintype.sum_sum_type] at hq
      have hl0 : ∑ p : Fin (R + 1) × Fin (m + 1),
          g (Sum.inl p) * wideHX R m (Sum.inl p) (Sum.inr (Sum.inl (rq, c))) = 0 := by
        simp [wideHX_inl_inr_inl]
      rw [hl0, zero_add, Finset.sum_eq_single (r₀, c)] at hq
      · rw [wideHX_inr_inr_inl, ite_eq_left ⟨Or.inl rfl, rfl⟩, mul_one] at hq; exact hq
      · rintro ⟨r', c'⟩ _ hne
        rw [wideHX_inr_inr_inl]
        have : ¬ ((rq.val = r'.val ∨ rq.val = r'.val + 1) ∧ c = c') := by
          rintro ⟨h0 | h1, rfl⟩
          · exact hne (Prod.ext (Fin.ext h0.symm) rfl)
          · simp [rq] at h1
        rw [ite_eq_right this, mul_zero]
      · simp
    | succ r ih =>
      intro hr
      let r₀ : Fin (wideHPred R m) := ⟨r, by omega⟩
      let r₁ : Fin (wideHPred R m) := ⟨r + 1, hr⟩
      let rq : Fin (wideH R m) := ⟨r + 1, by rw [← wideHPred_add_one]; omega⟩
      have hq := congrFun hg (Sum.inr (Sum.inl (rq, c)))
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Matrix.row_apply, Fintype.sum_sum_type] at hq
      have hl0 : ∑ p : Fin (R + 1) × Fin (m + 1),
          g (Sum.inl p) * wideHX R m (Sum.inl p) (Sum.inr (Sum.inl (rq, c))) = 0 := by
        simp [wideHX_inl_inr_inl]
      rw [hl0, zero_add] at hq
      have hne : (r₀, c) ≠ (r₁, c) := fun h => by
        have := congrArg (fun p => p.1.val) h; simp [r₀, r₁] at this
      rw [sum_eq_add_of_two hne (Finset.mem_univ _) (Finset.mem_univ _)] at hq
      · rw [ih (by omega), zero_mul, zero_add, wideHX_inr_inr_inl,
          ite_eq_left ⟨Or.inl rfl, rfl⟩, mul_one] at hq
        exact hq
      · rintro ⟨r', c'⟩ _ hne0 hne1
        rw [wideHX_inr_inr_inl]
        have : ¬ ((rq.val = r'.val ∨ rq.val = r'.val + 1) ∧ c = c') := by
          rintro ⟨h1 | h2, rfl⟩
          · exact hne1 (Prod.ext (Fin.ext h1.symm) rfl)
          · exact hne0 (Prod.ext (Fin.ext (by simp [r₀, rq] at h2 ⊢; omega)) rfl)
        rw [ite_eq_right this, mul_zero]
  rintro (⟨k, s⟩ | ⟨r, c⟩)
  · exact hleft k s.val s.isLt
  · exact hright c r.val r.isLt

/-- **The full-distance `2(R + 1) + 2`-corner planar patch encodes `R + 1` logical qubits**
(Litinski, arXiv:1808.02892, Appendix "Extended rules", line 1103). -/
theorem numLogical_wideCode (R m : ℕ) : (wideCode R m).toStabCode.numLogical = R + 1 := by
  have h := CSSCode.numLogical_ofCheck_add (wideHX R m) (wideHZ R m)
    (wideHX_mul_wideHZ_transpose R m)
  rw [(linearIndependent_wideHX_row R m).rank_matrix,
    (linearIndependent_wideHZ_row R m).rank_matrix] at h
  change (wideCode R m).toStabCode.numLogical + _ + _ = _ at h
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
  have e : (R + 1) * (m + 2) + (wideH R m * (m + 1) + wideHPred R m * (m + 1)) =
      (R + 1) + ((R + 1) * (m + 1) + wideHPred R m * (m + 1)) + wideH R m * (m + 1) := by
    ring
  omega

/-! ### Boundary strings and logical basis -/

/-- Horizontal `X`-string across row `2k(m + 2) + t` inside even band `2k`. -/
def wideRowX (k : Fin (R + 1)) (t : Fin (m + 2)) : WideQubit R m → F2
  | Sum.inl (k', t') => if k' = k ∧ t' = t then 1 else 0
  | Sum.inr (Sum.inl (r, _)) => if r.val = 2 * k.val * (m + 2) + t.val then 1 else 0
  | Sum.inr (Sum.inr _) => 0

private theorem wideRowX_inl (k : Fin (R + 1)) (t : Fin (m + 2))
    (k' : Fin (R + 1)) (t' : Fin (m + 2)) :
    wideRowX (R := R) (m := m) k t (Sum.inl (k', t')) =
      if k' = k ∧ t' = t then 1 else 0 := rfl

private theorem wideRowX_inr_inl (k : Fin (R + 1)) (t : Fin (m + 2))
    (r : Fin (wideH R m)) (c : Fin (m + 1)) :
    wideRowX (R := R) (m := m) k t (Sum.inr (Sum.inl (r, c))) =
      if r.val = 2 * k.val * (m + 2) + t.val then 1 else 0 := rfl

private theorem wideRowX_inr_inr (k : Fin (R + 1)) (t : Fin (m + 2))
    (p : Fin (wideHPred R m) × Fin (m + 1)) :
    wideRowX (R := R) (m := m) k t (Sum.inr (Sum.inr p)) = 0 := rfl

/-- Solid boundary string `k : Fin (R + 2)`:
* for `k < R + 1`: the left boundary of even band `2k` (`Z_{k+1}`);
* for `k = R + 1`: the entire right column `c = m + 1` (`Z_1 ⋯ Z_{R+1}`). -/
def wideZStr (k : Fin (R + 2)) : WideQubit R m → F2 :=
  if k.val < R + 1 then
    fun q => match q with
      | Sum.inl (k', _) => if k'.val = k.val then 1 else 0
      | Sum.inr _ => 0
  else
    fun q => match q with
      | Sum.inr (Sum.inl (_, c)) => if c = Fin.last m then 1 else 0
      | _ => 0

/-- Dashed boundary string `j : Fin (R + 2)`:
* `j = 0`: the top row (`X_1`);
* `0 < j < R + 1`: the `j`-th left dashed segment along odd band `2j - 1` (`X_j X_{j+1}`);
* `j = R + 1`: the bottom row (`X_{R+1}`). -/
def wideXStr (j : Fin (R + 2)) : WideQubit R m → F2 :=
  if j.val = 0 then
    wideRowX (0 : Fin (R + 1)) (0 : Fin (m + 2))
  else if j.val = R + 1 then
    wideRowX (Fin.last R) (Fin.last (m + 1))
  else
    fun q => match q with
      | Sum.inl (k', t') =>
          if (k'.val + 1 = j.val ∧ t' = Fin.last (m + 1)) ∨
              (k'.val = j.val ∧ t' = (0 : Fin (m + 2))) then 1 else 0
      | Sum.inr (Sum.inl _) => 0
      | Sum.inr (Sum.inr (r, c)) =>
          if c.val = 0 ∧ (2 * j.val - 1) * (m + 2) - 1 ≤ r.val ∧
              r.val < 2 * j.val * (m + 2) then 1 else 0

/-- Every horizontal row string `wideRowX k t` commutes with every `Z`-check. -/
theorem wideRowX_mem (k : Fin (R + 1)) (t : Fin (m + 2)) :
    wideRowX (R := R) (m := m) k t ∈ (wideCode R m).C_Z.dual := by
  rw [wideCode, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
  funext ⟨ry, cy⟩
  change (∑ q : WideQubit R m, wideHZ R m (ry, cy) q * wideRowX k t q) = 0
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hright : ∑ p : Fin (wideHPred R m) × Fin (m + 1),
      wideHZ R m (ry, cy) (Sum.inr (Sum.inr p)) * wideRowX k t (Sum.inr (Sum.inr p)) = 0 := by
    simp [wideRowX_inr_inr]
  rw [hright, add_zero]
  have hleft : ∑ p : Fin (R + 1) × Fin (m + 2),
      wideHZ R m (ry, cy) (Sum.inl p) * wideRowX k t (Sum.inl p) =
      if cy.val = 0 ∧ ry.val = 2 * k.val * (m + 2) + t.val then 1 else 0 := by
    rw [Finset.sum_eq_single (k, t)]
    · have hkt : k = k ∧ t = t := ⟨rfl, rfl⟩
      rw [wideHZ_inl, wideRowX_inl, ite_eq_left hkt, mul_one]
    · rintro ⟨k', t'⟩ _ hne
      rw [wideRowX_inl, ite_eq_right (fun h => hne (Prod.ext h.1 h.2)), mul_zero]
    · simp
  by_cases hcy : cy.val = 0
  · have hmid : ∑ p : Fin (wideH R m) × Fin (m + 1),
        wideHZ R m (ry, cy) (Sum.inr (Sum.inl p)) * wideRowX k t (Sum.inr (Sum.inl p)) =
        if ry.val = 2 * k.val * (m + 2) + t.val then 1 else 0 := by
      rw [Finset.sum_eq_single (ry, cy)]
      · rw [wideHZ_inr_inl, wideRowX_inr_inl, ite_eq_left ⟨rfl, Or.inl rfl⟩, one_mul]
      · rintro ⟨r', c'⟩ _ hne
        rw [wideHZ_inr_inl]
        have : ¬ (r' = ry ∧ (c'.val = cy.val ∨ c'.val + 1 = cy.val)) := by
          rintro ⟨rfl, h1 | h2⟩
          · exact hne (Prod.ext rfl (Fin.ext h1))
          · omega
        rw [ite_eq_right this, zero_mul]
      · simp
    rw [hleft, hmid]
    by_cases hr : ry.val = 2 * k.val * (m + 2) + t.val
    · rw [ite_eq_left ⟨hcy, hr⟩, ite_eq_left hr, CharTwo.add_self_eq_zero]
    · rw [ite_eq_right (fun h => hr h.2), ite_eq_right hr, add_zero]
  · let cy' : Fin (m + 1) := ⟨cy.val - 1, by omega⟩
    have hne : (ry, cy') ≠ (ry, cy) := fun h => by
      have := congrArg (fun p => p.2.val) h; simp [cy'] at this; omega
    have hmid : ∑ p : Fin (wideH R m) × Fin (m + 1),
        wideHZ R m (ry, cy) (Sum.inr (Sum.inl p)) * wideRowX k t (Sum.inr (Sum.inl p)) = 0 := by
      rw [sum_eq_add_of_two hne (Finset.mem_univ _) (Finset.mem_univ _)]
      · rw [wideHZ_inr_inl, wideHZ_inr_inl, wideRowX_inr_inl, wideRowX_inr_inl]
        have h1 : ry = ry ∧ (cy'.val = cy.val ∨ cy'.val + 1 = cy.val) :=
          ⟨rfl, Or.inr (by simp [cy']; omega)⟩
        have h2 : ry = ry ∧ (cy.val = cy.val ∨ cy.val + 1 = cy.val) := ⟨rfl, Or.inl rfl⟩
        rw [ite_eq_left h1, ite_eq_left h2, one_mul, CharTwo.add_self_eq_zero]
      · rintro ⟨r', c'⟩ _ hne0 hne1
        rw [wideHZ_inr_inl]
        have : ¬ (r' = ry ∧ (c'.val = cy.val ∨ c'.val + 1 = cy.val)) := by
          rintro ⟨rfl, h1 | h2⟩
          · exact hne1 (Prod.ext rfl (Fin.ext h1))
          · exact hne0 (Prod.ext rfl (Fin.ext (by simp [cy']; omega)))
        rw [ite_eq_right this, zero_mul]
    rw [hleft, hmid, add_zero, ite_eq_right (fun h => hcy h.1)]

/-- Every solid boundary string commutes with every `X`-check. -/
theorem wideZStr_mem (k : Fin (R + 2)) :
    wideZStr (R := R) (m := m) k ∈ (wideCode R m).C_X.dual := by
  rw [wideCode, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
  funext x
  change (∑ q : WideQubit R m, wideHX R m x q * wideZStr k q) = 0
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  by_cases hk : k.val < R + 1
  · rcases x with ⟨kx, sx⟩ | ⟨rx, cx⟩
    · have hmid : ∑ p : Fin (wideH R m) × Fin (m + 1),
          wideHX R m (Sum.inl (kx, sx)) (Sum.inr (Sum.inl p)) *
            wideZStr k (Sum.inr (Sum.inl p)) = 0 := by simp [wideZStr, hk]
      have hright : ∑ p : Fin (wideHPred R m) × Fin (m + 1),
          wideHX R m (Sum.inl (kx, sx)) (Sum.inr (Sum.inr p)) *
            wideZStr k (Sum.inr (Sum.inr p)) = 0 := by simp [wideZStr, hk]
      rw [hmid, hright, add_zero, add_zero]
      let t₀ : Fin (m + 2) := ⟨sx.val, by omega⟩
      let t₁ : Fin (m + 2) := ⟨sx.val + 1, by omega⟩
      have hne : (kx, t₀) ≠ (kx, t₁) := fun h => by
        have := congrArg (fun p => p.2.val) h; simp [t₀, t₁] at this
      rw [sum_eq_add_of_two hne (Finset.mem_univ _) (Finset.mem_univ _)]
      · rw [wideHX_inl_inl, wideHX_inl_inl, ite_eq_left ⟨rfl, Or.inl rfl⟩,
          ite_eq_left ⟨rfl, Or.inr rfl⟩, one_mul, one_mul]
        simp [wideZStr, hk, CharTwo.add_self_eq_zero]
      · rintro ⟨k', t⟩ _ hne0 hne1
        rw [wideHX_inl_inl]
        have : ¬ (k' = kx ∧ (t.val = sx.val ∨ t.val = sx.val + 1)) := by
          rintro ⟨rfl, ht0 | ht1⟩
          · exact hne0 (Prod.ext rfl (Fin.ext ht0))
          · exact hne1 (Prod.ext rfl (Fin.ext ht1))
        rw [ite_eq_right this, zero_mul]
    · simp [wideHX_inr_inl, wideZStr, hk]
  · rcases x with ⟨kx, sx⟩ | ⟨rx, cx⟩
    · simp [wideHX_inl_inr_inl, wideZStr, hk]
    · have hleft : ∑ p : Fin (R + 1) × Fin (m + 2),
          wideHX R m (Sum.inr (rx, cx)) (Sum.inl p) * wideZStr k (Sum.inl p) = 0 := by
        simp [wideHX_inr_inl]
      have hright : ∑ p : Fin (wideHPred R m) × Fin (m + 1),
          wideHX R m (Sum.inr (rx, cx)) (Sum.inr (Sum.inr p)) *
            wideZStr k (Sum.inr (Sum.inr p)) = 0 := by simp [wideZStr, hk]
      rw [hleft, hright, zero_add, add_zero]
      let r₀ : Fin (wideH R m) := ⟨rx.val, by rw [← wideHPred_add_one]; omega⟩
      let r₁ : Fin (wideH R m) := ⟨rx.val + 1, by rw [← wideHPred_add_one]; omega⟩
      have hne : (r₀, cx) ≠ (r₁, cx) := fun h => by
        have := congrArg (fun p => p.1.val) h; simp [r₀, r₁] at this
      rw [sum_eq_add_of_two hne (Finset.mem_univ _) (Finset.mem_univ _)]
      · rw [wideHX_inr_inr_inl, wideHX_inr_inr_inl, ite_eq_left ⟨Or.inl rfl, rfl⟩,
          ite_eq_left ⟨Or.inr rfl, rfl⟩, one_mul, one_mul]
        simp [wideZStr, hk, CharTwo.add_self_eq_zero]
      · rintro ⟨r', c'⟩ _ hne0 hne1
        rw [wideHX_inr_inr_inl]
        have : ¬ ((r'.val = rx.val ∨ r'.val = rx.val + 1) ∧ c' = cx) := by
          rintro ⟨hr0 | hr1, rfl⟩
          · exact hne0 (Prod.ext (Fin.ext hr0) rfl)
          · exact hne1 (Prod.ext (Fin.ext hr1) rfl)
        rw [ite_eq_right this, zero_mul]

/-- **The product of all solid boundary strings equals the sum of all `Z`-checks**, hence lies in
`(wideCode R m).C_Z`. -/
theorem sum_wideZStr_eq_sum_wideHZ :
    ∑ k : Fin (R + 2), wideZStr (R := R) (m := m) k =
      ∑ y : WideZCheck R m, (wideHZ R m).row y := by
  funext q
  simp only [Finset.sum_apply, Matrix.row_apply]
  rcases q with ⟨k, t⟩ | (⟨r, c⟩ | ⟨r, c⟩)
  · have hL : ∑ j : Fin (R + 2), wideZStr (R := R) (m := m) j (Sum.inl (k, t)) = 1 := by
      rw [Finset.sum_eq_single (Fin.castSucc k)]
      · simp [wideZStr, k.isLt]
      · intro j _ hj
        simp only [wideZStr]
        split_ifs with h
        · have : k.val ≠ j.val := fun e => hj (Fin.ext e.symm)
          simp [this]
        · rfl
      · simp
    let r₀ : Fin (wideH R m) := ⟨2 * k.val * (m + 2) + t.val, by
      have hk := k.isLt; have ht := t.isLt
      simp only [wideH]
      have : 2 * k.val * (m + 2) ≤ 2 * R * (m + 2) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      nlinarith⟩
    let c₀ : Fin (m + 1) := ⟨0, Nat.succ_pos m⟩
    have hR : ∑ y : WideZCheck R m, wideHZ R m y (Sum.inl (k, t)) = 1 := by
      rw [Finset.sum_eq_single (r₀, c₀)]
      · rw [wideHZ_inl, ite_eq_left ⟨rfl, rfl⟩]
      · rintro ⟨ry, cy⟩ _ hne
        rw [wideHZ_inl]
        have : ¬ (cy.val = 0 ∧ ry.val = 2 * k.val * (m + 2) + t.val) := fun ⟨hc, hr⟩ =>
          hne (Prod.ext (Fin.ext hr) (Fin.ext hc))
        rw [ite_eq_right this]
      · simp
    rw [hL, hR]
  · have hL : ∑ j : Fin (R + 2), wideZStr (R := R) (m := m) j (Sum.inr (Sum.inl (r, c))) =
        if c = Fin.last m then 1 else 0 := by
      rw [Finset.sum_eq_single (Fin.last (R + 1))]
      · simp [wideZStr]
      · intro j _ hj
        have hlt : j.val < R + 1 := by
          have := j.isLt
          have hne : j.val ≠ R + 1 := fun e => hj (Fin.ext (by simpa using e))
          omega
        simp [wideZStr, hlt]
      · simp
    rw [hL]
    by_cases hc : c = Fin.last m
    · rw [ite_eq_left hc, Finset.sum_eq_single (r, c)]
      · rw [wideHZ_inr_inl, ite_eq_left ⟨rfl, Or.inl rfl⟩]
      · rintro ⟨ry, cy⟩ _ hne
        rw [wideHZ_inr_inl]
        have : ¬ (r = ry ∧ (c.val = cy.val ∨ c.val + 1 = cy.val)) := by
          rintro ⟨rfl, h1 | h2⟩
          · exact hne (Prod.ext rfl (Fin.ext h1.symm))
          · subst hc; simp at h2; omega
        rw [ite_eq_right this]
      · simp
    · rw [ite_eq_right hc]
      have hclt : c.val + 1 < m + 1 := by
        have := c.isLt
        have hne : c.val ≠ m := fun e => hc (Fin.ext (by simpa using e))
        omega
      let c₁ : Fin (m + 1) := ⟨c.val + 1, hclt⟩
      have hne : (r, c) ≠ (r, c₁) := fun h => by
        have := congrArg (fun p => p.2.val) h; simp [c₁] at this
      rw [sum_eq_add_of_two hne (Finset.mem_univ _) (Finset.mem_univ _)]
      · rw [wideHZ_inr_inl, wideHZ_inr_inl, ite_eq_left ⟨rfl, Or.inl rfl⟩,
          ite_eq_left ⟨rfl, Or.inr rfl⟩, CharTwo.add_self_eq_zero]
      · rintro ⟨ry, cy⟩ _ hne0 hne1
        rw [wideHZ_inr_inl]
        have : ¬ (r = ry ∧ (c.val = cy.val ∨ c.val + 1 = cy.val)) := by
          rintro ⟨rfl, h1 | h2⟩
          · exact hne0 (Prod.ext rfl (Fin.ext h1.symm))
          · exact hne1 (Prod.ext rfl (Fin.ext (by simp [c₁]; omega)))
        rw [ite_eq_right this]
  · have hL : ∑ j : Fin (R + 2), wideZStr (R := R) (m := m) j (Sum.inr (Sum.inr (r, c))) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      simp only [wideZStr]; split_ifs <;> rfl
    rw [hL]
    let r₀ : Fin (wideH R m) := ⟨r.val, by rw [← wideHPred_add_one]; omega⟩
    let r₁ : Fin (wideH R m) := ⟨r.val + 1, by rw [← wideHPred_add_one]; omega⟩
    have hne : (r₀, c) ≠ (r₁, c) := fun h => by
      have := congrArg (fun p => p.1.val) h; simp [r₀, r₁] at this
    rw [sum_eq_add_of_two hne (Finset.mem_univ _) (Finset.mem_univ _)]
    · rw [wideHZ_inr_inr, wideHZ_inr_inr, ite_eq_left ⟨Or.inl rfl, rfl⟩,
        ite_eq_left ⟨Or.inr rfl, rfl⟩, CharTwo.add_self_eq_zero]
    · rintro ⟨ry, cy⟩ _ hne0 hne1
      rw [wideHZ_inr_inr]
      have : ¬ ((r.val = ry.val ∨ r.val + 1 = ry.val) ∧ c = cy) := by
        rintro ⟨h0 | h1, rfl⟩
        · exact hne0 (Prod.ext (Fin.ext h0.symm) rfl)
        · exact hne1 (Prod.ext (Fin.ext (by simp [r₁]; omega)) rfl)
      rw [ite_eq_right this]

/-- The product of all solid boundary strings is a `Z`-stabilizer. -/
theorem sum_wideZStr_mem :
    ∑ k : Fin (R + 2), wideZStr (R := R) (m := m) k ∈ (wideCode R m).C_Z := by
  rw [sum_wideZStr_eq_sum_wideHZ, wideCode, CSSCode.ofCheck_C_Z]
  exact Submodule.sum_mem _ fun y _ => Submodule.subset_span ⟨y, rfl⟩

/-- Adjacent rows inside an even band differ by the sum of all `X`-checks along that row gap. -/
theorem wideRowX_add_succ_eq_sum_wideHX (k : Fin (R + 1)) (s : Fin (m + 1)) :
    wideRowX (R := R) (m := m) k ⟨s.val, by omega⟩ +
      wideRowX (R := R) (m := m) k ⟨s.val + 1, by omega⟩ =
      (wideHX R m).row (Sum.inl (k, s)) +
      ∑ c : Fin (m + 1), (wideHX R m).row
        (Sum.inr (⟨2 * k.val * (m + 2) + s.val, by
          have hk := k.isLt; have hs := s.isLt
          simp only [wideHPred]
          have : 2 * k.val * (m + 2) ≤ 2 * R * (m + 2) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
          omega⟩, c)) := by
  let r₀ : Fin (wideHPred R m) := ⟨2 * k.val * (m + 2) + s.val, by
    have hk := k.isLt; have hs := s.isLt
    simp only [wideHPred]
    have : 2 * k.val * (m + 2) ≤ 2 * R * (m + 2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    omega⟩
  funext q
  simp only [Pi.add_apply, Finset.sum_apply, Matrix.row_apply]
  rcases q with ⟨k', t'⟩ | (⟨r', c'⟩ | ⟨r', c'⟩)
  · have hr0 : ∑ c : Fin (m + 1), wideHX R m (Sum.inr (r₀, c)) (Sum.inl (k', t')) = 0 := by
      simp [wideHX_inr_inl]
    rw [hr0, add_zero, wideRowX_inl, wideRowX_inl, wideHX_inl_inl]
    by_cases hk : k' = k
    · subst hk
      by_cases h0 : t'.val = s.val
      · have ht0 : t' = ⟨s.val, by omega⟩ := Fin.ext h0
        have ht1 : t' ≠ ⟨s.val + 1, by omega⟩ := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        rw [ite_eq_left ⟨rfl, ht0⟩, ite_eq_right (fun h => ht1 h.2), add_zero,
          ite_eq_left ⟨rfl, Or.inl h0⟩]
      · by_cases h1 : t'.val = s.val + 1
        · have ht0 : t' ≠ ⟨s.val, by omega⟩ := fun h => h0 (congrArg Fin.val h)
          have ht1 : t' = ⟨s.val + 1, by omega⟩ := Fin.ext h1
          rw [ite_eq_right (fun h => ht0 h.2), ite_eq_left ⟨rfl, ht1⟩, zero_add,
            ite_eq_left ⟨rfl, Or.inr h1⟩]
        · have ht0 : t' ≠ ⟨s.val, by omega⟩ := fun h => h0 (congrArg Fin.val h)
          have ht1 : t' ≠ ⟨s.val + 1, by omega⟩ := fun h => h1 (congrArg Fin.val h)
          rw [ite_eq_right (fun h => ht0 h.2), ite_eq_right (fun h => ht1 h.2), add_zero,
            ite_eq_right (by rintro ⟨_, h | h⟩ <;> contradiction)]
    · rw [ite_eq_right (fun h => hk h.1), ite_eq_right (fun h => hk h.1), add_zero,
        ite_eq_right (fun h => hk h.1)]
  · rw [wideRowX_inr_inl, wideRowX_inr_inl, wideHX_inl_inr_inl, zero_add]
    rw [Finset.sum_eq_single c']
    · rw [wideHX_inr_inr_inl]
      by_cases h0 : r'.val = 2 * k.val * (m + 2) + s.val
      · have h1 : r'.val ≠ 2 * k.val * (m + 2) + (s.val + 1) := by omega
        rw [ite_eq_left h0, ite_eq_right h1, add_zero, ite_eq_left ⟨Or.inl h0, rfl⟩]
      · by_cases h1 : r'.val = 2 * k.val * (m + 2) + (s.val + 1)
        · have h1' : r'.val = r₀.val + 1 := by simp [r₀]; omega
          rw [ite_eq_right h0, ite_eq_left h1, zero_add, ite_eq_left ⟨Or.inr h1', rfl⟩]
        · have hn : ¬ ((r'.val = r₀.val ∨ r'.val = r₀.val + 1) ∧ c' = c') := by
            rintro ⟨hr0' | hr1', _⟩
            · exact h0 hr0'
            · simp only [r₀] at hr1'; omega
          rw [ite_eq_right h0, ite_eq_right h1, add_zero, ite_eq_right hn]
    · intro c _ hc; rw [wideHX_inr_inr_inl, ite_eq_right (fun h => hc h.2.symm)]
    · simp
  · rw [wideRowX_inr_inr, wideRowX_inr_inr, add_zero]
    by_cases hr : r' = r₀
    · subst hr
      by_cases hc : c'.val = 0
      · have hL : wideHX R m (Sum.inl (k, s)) (Sum.inr (Sum.inr (r₀, c'))) = 1 := by
          rw [wideHX_inl_inr_inr, ite_eq_left ⟨rfl, hc⟩]
        have hR : ∑ c : Fin (m + 1),
            wideHX R m (Sum.inr (r₀, c)) (Sum.inr (Sum.inr (r₀, c'))) = 1 := by
          rw [Finset.sum_eq_single c']
          · rw [wideHX_inr_inr_inr, ite_eq_left ⟨rfl, Or.inl rfl⟩]
          · intro c _ hne
            rw [wideHX_inr_inr_inr]
            have : ¬ (r₀ = r₀ ∧ (c'.val = c.val ∨ c'.val = c.val + 1)) := by
              rintro ⟨_, h1 | h2⟩
              · exact hne (Fin.ext h1.symm)
              · omega
            rw [ite_eq_right this]
          · simp
        rw [hL, hR, CharTwo.add_self_eq_zero]
      · have hL : wideHX R m (Sum.inl (k, s)) (Sum.inr (Sum.inr (r₀, c'))) = 0 := by
          rw [wideHX_inl_inr_inr, ite_eq_right (fun h => hc h.2)]
        let c₁ : Fin (m + 1) := ⟨c'.val - 1, by omega⟩
        have hne : c₁ ≠ c' := fun h => by
          have := congrArg Fin.val h; simp [c₁] at this; omega
        rw [hL, zero_add, sum_eq_add_of_two hne (Finset.mem_univ _) (Finset.mem_univ _)]
        · rw [wideHX_inr_inr_inr, wideHX_inr_inr_inr,
            ite_eq_left ⟨rfl, Or.inr (by simp [c₁]; omega)⟩,
            ite_eq_left ⟨rfl, Or.inl rfl⟩, CharTwo.add_self_eq_zero]
        · intro c _ hne0 hne1
          rw [wideHX_inr_inr_inr]
          have : ¬ (r₀ = r₀ ∧ (c'.val = c.val ∨ c'.val = c.val + 1)) := by
            rintro ⟨_, h1 | h2⟩
            · exact hne1 (Fin.ext h1.symm)
            · exact hne0 (Fin.ext (by simp [c₁]; omega))
          rw [ite_eq_right this]
    · have hL : wideHX R m (Sum.inl (k, s)) (Sum.inr (Sum.inr (r', c'))) = 0 := by
        rw [wideHX_inl_inr_inr, ite_eq_right (fun h => hr (Fin.ext h.1))]
      have hR : ∑ c : Fin (m + 1),
          wideHX R m (Sum.inr (r₀, c)) (Sum.inr (Sum.inr (r', c'))) = 0 :=
        Finset.sum_eq_zero fun c _ => by
          rw [wideHX_inr_inr_inr, ite_eq_right (fun h => hr h.1)]
      rw [hL, hR, add_zero]

/-- Any two horizontal row strings in the same even band differ by an `X`-stabilizer. -/
theorem wideRowX_add_wideRowX_zero_mem (k : Fin (R + 1)) (t : Fin (m + 2)) :
    wideRowX (R := R) (m := m) k (0 : Fin (m + 2)) + wideRowX (R := R) (m := m) k t ∈
      (wideCode R m).C_X := by
  obtain ⟨t, ht⟩ := t
  induction t with
  | zero =>
    rw [show (⟨0, ht⟩ : Fin (m + 2)) = 0 from rfl, CharTwo.add_self_eq_zero]
    exact (wideCode R m).C_X.zero_mem
  | succ s ih =>
    have hstep : wideRowX (R := R) (m := m) k ⟨s, by omega⟩ +
        wideRowX (R := R) (m := m) k ⟨s + 1, ht⟩ ∈ (wideCode R m).C_X := by
      rw [wideRowX_add_succ_eq_sum_wideHX k ⟨s, by omega⟩, wideCode, CSSCode.ofCheck_C_X]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨_, rfl⟩)
        (Submodule.sum_mem _ fun c _ => Submodule.subset_span ⟨_, rfl⟩)
    have hsum := (wideCode R m).C_X.add_mem (ih (by omega)) hstep
    have heq : (wideRowX (R := R) (m := m) k 0 + wideRowX k ⟨s, by omega⟩) +
        (wideRowX k ⟨s, by omega⟩ + wideRowX k ⟨s + 1, ht⟩) =
        wideRowX k 0 + wideRowX k ⟨s + 1, ht⟩ := by
      funext q; simp [add_assoc, ← add_assoc (wideRowX k ⟨s, by omega⟩ q),
        CharTwo.add_self_eq_zero]
    rwa [heq] at hsum

/-- An interior dashed boundary string `wideXStr j` (`0 < j < R + 1`) plus the bottom row of
even band `2(j - 1)` and the top row of even band `2j` equals the sum of all interior/right
`X`-checks across odd band `2j - 1`. -/
theorem wideXStr_interior_add_rows_eq_sum_wideHX {j : Fin (R + 2)}
    (hj0 : j.val ≠ 0) (hj1 : j.val ≠ R + 1) :
    wideXStr (R := R) (m := m) j +
      wideRowX (R := R) (m := m) ⟨j.val - 1, by omega⟩ (Fin.last (m + 1)) +
      wideRowX (R := R) (m := m) ⟨j.val, by omega⟩ (0 : Fin (m + 2)) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin (wideHPred R m) × Fin (m + 1) =>
        (2 * j.val - 1) * (m + 2) - 1 ≤ p.1.val ∧ p.1.val < 2 * j.val * (m + 2)),
        (wideHX R m).row (Sum.inr p) := by
  let k₀ : Fin (R + 1) := ⟨j.val - 1, by omega⟩
  let k₁ : Fin (R + 1) := ⟨j.val, by omega⟩
  let rTop : ℕ := (2 * j.val - 1) * (m + 2) - 1
  let rBot : ℕ := 2 * j.val * (m + 2)
  have hrTop_eq : 2 * k₀.val * (m + 2) + (Fin.last (m + 1)).val = rTop := by
    simp only [k₀, Fin.val_last, rTop]
    obtain ⟨j', hj'⟩ := Nat.exists_eq_add_of_le' (Nat.pos_of_ne_zero hj0)
    rw [hj']
    have h1 : 2 * (j' + 1) - 1 = 2 * j' + 1 := by omega
    have h2 : j' + 1 - 1 = j' := by omega
    rw [h1, h2]
    have h3 : (2 * j' + 1) * (m + 2) = 2 * j' * (m + 2) + (m + 1) + 1 := by ring
    omega
  have hrBot_eq : 2 * k₁.val * (m + 2) + (0 : Fin (m + 2)).val = rBot := by
    simp [k₁, rBot]
  have hrTop_lt_rBot : rTop < rBot := by
    simp only [rTop, rBot]
    have : (2 * j.val - 1) * (m + 2) < 2 * j.val * (m + 2) :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    omega
  have hrBot_le : rBot ≤ wideHPred R m := by
    simp only [rBot, wideHPred]
    have hjle : j.val ≤ R := by have := j.isLt; omega
    have : 2 * j.val * (m + 2) ≤ 2 * R * (m + 2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hjle)
    omega
  funext q
  simp only [Pi.add_apply, Finset.sum_apply, Matrix.row_apply]
  rcases q with ⟨k', t'⟩ | (⟨r', c'⟩ | ⟨r', c'⟩)
  · have hR : ∑ p ∈ Finset.univ.filter (fun p : Fin (wideHPred R m) × Fin (m + 1) =>
        rTop ≤ p.1.val ∧ p.1.val < rBot),
        wideHX R m (Sum.inr p) (Sum.inl (k', t')) = 0 := by
      simp [wideHX_inr_inl]
    rw [hR, wideRowX_inl, wideRowX_inl]
    simp only [wideXStr, hj0, hj1, ↓reduceIte]
    by_cases h1 : k'.val + 1 = j.val ∧ t' = Fin.last (m + 1)
    · have hk0 : k' = k₀ := Fin.ext (by simp [k₀]; omega)
      have hk1 : k' ≠ k₁ := fun e => by have := congrArg Fin.val e; simp [k₁] at this; omega
      rw [ite_eq_left (Or.inl h1), ite_eq_left ⟨hk0, h1.2⟩, ite_eq_right (fun h => hk1 h.1),
        add_zero, CharTwo.add_self_eq_zero]
    · by_cases h2 : k'.val = j.val ∧ t' = (0 : Fin (m + 2))
      · have hk0 : k' ≠ k₀ := fun e => by have := congrArg Fin.val e; simp [k₀] at this; omega
        have hk1 : k' = k₁ := Fin.ext (by simp [k₁]; omega)
        rw [ite_eq_left (Or.inr h2), ite_eq_right (fun h => hk0 h.1), add_zero,
          ite_eq_left ⟨hk1, h2.2⟩, CharTwo.add_self_eq_zero]
      · have ha : ¬ (k' = k₀ ∧ t' = Fin.last (m + 1)) := by
          rintro ⟨rfl, rfl⟩; exact h1 ⟨by simp [k₀]; omega, rfl⟩
        have hb : ¬ (k' = k₁ ∧ t' = 0) := by
          rintro ⟨rfl, rfl⟩; exact h2 ⟨by simp [k₁], rfl⟩
        rw [ite_eq_right (by rintro (h | h) <;> contradiction), ite_eq_right ha, ite_eq_right hb,
          add_zero, add_zero]
  · rw [wideRowX_inr_inl, wideRowX_inr_inl, hrTop_eq, hrBot_eq]
    simp only [wideXStr, hj0, hj1, ↓reduceIte, zero_add]
    by_cases hrT : r'.val = rTop
    · have hrB : r'.val ≠ rBot := by omega
      rw [ite_eq_left hrT, ite_eq_right hrB, add_zero]
      let p₀ : Fin (wideHPred R m) × Fin (m + 1) := (⟨rTop, by omega⟩, c')
      rw [Finset.sum_eq_single p₀]
      · rw [wideHX_inr_inr_inl, ite_eq_left ⟨Or.inl hrT, rfl⟩]
      · rintro ⟨rp, cp⟩ hp hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [wideHX_inr_inr_inl]
        have : ¬ ((r'.val = rp.val ∨ r'.val = rp.val + 1) ∧ c' = cp) := by
          rintro ⟨h0 | h1, rfl⟩
          · exact hne (Prod.ext (Fin.ext (by simp [p₀]; omega)) rfl)
          · omega
        rw [ite_eq_right this]
      · intro hnot; exfalso; apply hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, p₀]
        exact ⟨le_rfl, hrTop_lt_rBot⟩
    · by_cases hrB : r'.val = rBot
      · rw [ite_eq_right hrT, ite_eq_left hrB, zero_add]
        have hrb_pos : 0 < rBot := by omega
        let p₁ : Fin (wideHPred R m) × Fin (m + 1) := (⟨rBot - 1, by omega⟩, c')
        rw [Finset.sum_eq_single p₁]
        · have hp1' : r'.val = p₁.1.val + 1 := by simp only [p₁]; omega
          rw [wideHX_inr_inr_inl, ite_eq_left ⟨Or.inr hp1', rfl⟩]
        · rintro ⟨rp, cp⟩ hp hne
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          rw [wideHX_inr_inr_inl]
          have : ¬ ((r'.val = rp.val ∨ r'.val = rp.val + 1) ∧ c' = cp) := by
            rintro ⟨h0 | h1, rfl⟩
            · omega
            · exact hne (Prod.ext (Fin.ext (by simp [p₁]; omega)) rfl)
          rw [ite_eq_right this]
        · intro hnot; exfalso; apply hnot
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, p₁]
          omega
      · rw [ite_eq_right hrT, ite_eq_right hrB, add_zero]
        by_cases hin : rTop < r'.val ∧ r'.val < rBot
        · let p₀ : Fin (wideHPred R m) × Fin (m + 1) := (⟨r'.val - 1, by omega⟩, c')
          let p₁ : Fin (wideHPred R m) × Fin (m + 1) := (⟨r'.val, by omega⟩, c')
          have hne : p₀ ≠ p₁ := fun h => by
            have := congrArg (fun p => p.1.val) h; simp [p₀, p₁] at this; omega
          have hp0 : p₀ ∈ Finset.univ.filter (fun p : Fin (wideHPred R m) × Fin (m + 1) =>
              rTop ≤ p.1.val ∧ p.1.val < rBot) := by simp [p₀]; omega
          have hp1 : p₁ ∈ Finset.univ.filter (fun p : Fin (wideHPred R m) × Fin (m + 1) =>
              rTop ≤ p.1.val ∧ p.1.val < rBot) := by simp [p₁]; omega
          rw [sum_eq_add_of_two hne hp0 hp1]
          · have hp0' : r'.val = p₀.1.val + 1 := by simp only [p₀]; omega
            rw [wideHX_inr_inr_inl, wideHX_inr_inr_inl,
              ite_eq_left ⟨Or.inr hp0', rfl⟩,
              ite_eq_left ⟨Or.inl rfl, rfl⟩, CharTwo.add_self_eq_zero]
          · rintro ⟨rp, cp⟩ _ hne0 hne1
            rw [wideHX_inr_inr_inl]
            have : ¬ ((r'.val = rp.val ∨ r'.val = rp.val + 1) ∧ c' = cp) := by
              rintro ⟨h0 | h1, rfl⟩
              · exact hne1 (Prod.ext (Fin.ext (by simp [p₁]; omega)) rfl)
              · exact hne0 (Prod.ext (Fin.ext (by simp [p₀]; omega)) rfl)
            rw [ite_eq_right this]
        · symm
          refine Finset.sum_eq_zero fun p hp => ?_
          rcases p with ⟨rp, cp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          rw [wideHX_inr_inr_inl, ite_eq_right (by rintro ⟨h | h, _⟩ <;> omega)]
  · rw [wideRowX_inr_inr, wideRowX_inr_inr, add_zero, add_zero]
    simp only [wideXStr, hj0, hj1, ↓reduceIte]
    by_cases hrin : rTop ≤ r'.val ∧ r'.val < rBot
    · by_cases hc0 : c'.val = 0
      · rw [ite_eq_left ⟨hc0, hrin.1, hrin.2⟩]
        rw [Finset.sum_eq_single (r', c')]
        · rw [wideHX_inr_inr_inr, ite_eq_left ⟨rfl, Or.inl rfl⟩]
        · rintro ⟨rp, cp⟩ _ hne
          rw [wideHX_inr_inr_inr]
          have : ¬ (r' = rp ∧ (c'.val = cp.val ∨ c'.val = cp.val + 1)) := by
            rintro ⟨rfl, h1 | h2⟩
            · exact hne (Prod.ext rfl (Fin.ext h1.symm))
            · omega
          rw [ite_eq_right this]
        · intro hnot; exfalso; exact hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, hrin⟩)
      · rw [ite_eq_right (fun h => hc0 h.1)]
        let c₁ : Fin (m + 1) := ⟨c'.val - 1, by omega⟩
        have hne : (r', c₁) ≠ (r', c') := fun h => by
          have := congrArg (fun p => p.2.val) h; simp [c₁] at this; omega
        have hp0 : (r', c₁) ∈ Finset.univ.filter (fun p : Fin (wideHPred R m) × Fin (m + 1) =>
            rTop ≤ p.1.val ∧ p.1.val < rBot) := by simp [hrin]
        have hp1 : (r', c') ∈ Finset.univ.filter (fun p : Fin (wideHPred R m) × Fin (m + 1) =>
            rTop ≤ p.1.val ∧ p.1.val < rBot) := by simp [hrin]
        rw [sum_eq_add_of_two hne hp0 hp1]
        · rw [wideHX_inr_inr_inr, wideHX_inr_inr_inr,
            ite_eq_left ⟨rfl, Or.inr (by simp [c₁]; omega)⟩,
            ite_eq_left ⟨rfl, Or.inl rfl⟩, CharTwo.add_self_eq_zero]
        · rintro ⟨rp, cp⟩ _ hne0 hne1
          rw [wideHX_inr_inr_inr]
          have : ¬ (r' = rp ∧ (c'.val = cp.val ∨ c'.val = cp.val + 1)) := by
            rintro ⟨rfl, h1 | h2⟩
            · exact hne1 (Prod.ext rfl (Fin.ext h1.symm))
            · exact hne0 (Prod.ext rfl (Fin.ext (by simp [c₁]; omega)))
          rw [ite_eq_right this]
    · rw [ite_eq_right (fun h => hrin ⟨h.2.1, h.2.2⟩)]
      symm
      refine Finset.sum_eq_zero fun p hp => ?_
      rcases p with ⟨rp, cp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [wideHX_inr_inr_inr, ite_eq_right
        (fun h => by rcases h with ⟨h1, _⟩; subst h1; exact hrin hp)]

/-- Logical `X` basis string `k : Fin (R + 1)`: the top horizontal row of even band `2k`. -/
def wideLX (k : Fin (R + 1)) : WideQubit R m → F2 :=
  wideRowX k (0 : Fin (m + 2))

/-- Logical `Z` basis string `k : Fin (R + 1)`: the `k`-th left solid boundary segment. -/
def wideLZ (k : Fin (R + 1)) : WideQubit R m → F2 :=
  wideZStr (Fin.castSucc k)

/-- Every dashed boundary string `wideXStr j` differs from `∑ i, xEdge j i • wideLX i` by an
`X`-stabilizer. -/
theorem wideXStr_sub_sum_wideLX_mem (j : Fin (R + 2)) :
    wideXStr (R := R) (m := m) j - ∑ i : Fin (R + 1), xEdge j i • wideLX i ∈
      (wideCode R m).C_X := by
  by_cases hj0 : j.val = 0
  · have hxe : ∀ i : Fin (R + 1), xEdge j i = if i = 0 then 1 else 0 := by
      intro i
      simp only [xEdge, hj0, Fin.ext_iff, Fin.val_zero, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, or_false]
    simp only [hxe, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
      wideXStr, hj0, ↓reduceIte, wideLX, sub_self]
    exact (wideCode R m).C_X.zero_mem
  · by_cases hj1 : j.val = R + 1
    · have hxe : ∀ i : Fin (R + 1), xEdge j i = if i = Fin.last R then 1 else 0 := by
        intro i
        have := i.isLt
        simp only [xEdge, hj1, Fin.ext_iff, Fin.val_last]
        split_ifs <;> first | rfl | omega
      have hx_eq : wideXStr (R := R) (m := m) j = wideRowX (Fin.last R) (Fin.last (m + 1)) := by
        rw [wideXStr, ite_eq_right hj0, ite_eq_left hj1]
      simp only [hxe, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        hx_eq, wideLX]
      have hsub : wideRowX (R := R) (m := m) (Fin.last R) (Fin.last (m + 1)) -
          wideRowX (Fin.last R) 0 =
          wideRowX (Fin.last R) 0 + wideRowX (Fin.last R) (Fin.last (m + 1)) := by
        rw [sub_eq_add_neg, CharTwo.neg_eq, add_comm]
      rw [hsub]
      exact wideRowX_add_wideRowX_zero_mem (Fin.last R) (Fin.last (m + 1))
    · have hjlt : j.val < R + 1 := by have := j.isLt; omega
      let k₀ : Fin (R + 1) := ⟨j.val - 1, by omega⟩
      let k₁ : Fin (R + 1) := ⟨j.val, hjlt⟩
      have hxe : ∀ i : Fin (R + 1), xEdge j i =
          (if i = k₀ then 1 else 0) + (if i = k₁ then 1 else 0) := by
        intro i; simp only [xEdge, Fin.ext_iff, k₀, k₁]; split_ifs <;> first | rfl | omega
      simp only [hxe, add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hband : wideRowX (R := R) (m := m) k₀ 0 + wideRowX k₀ (Fin.last (m + 1)) ∈
          (wideCode R m).C_X := wideRowX_add_wideRowX_zero_mem k₀ (Fin.last (m + 1))
      have hodd : wideXStr (R := R) (m := m) j + wideRowX k₀ (Fin.last (m + 1)) +
          wideRowX k₁ 0 ∈ (wideCode R m).C_X := by
        rw [wideXStr_interior_add_rows_eq_sum_wideHX hj0 hj1, wideCode, CSSCode.ofCheck_C_X]
        exact Submodule.sum_mem _ fun p _ => Submodule.subset_span ⟨_, rfl⟩
      have hsum := (wideCode R m).C_X.add_mem hband hodd
      have heq : (wideRowX (R := R) (m := m) k₀ 0 + wideRowX k₀ (Fin.last (m + 1))) +
          (wideXStr j + wideRowX k₀ (Fin.last (m + 1)) + wideRowX k₁ 0) =
          wideXStr j - (wideLX k₀ + wideLX k₁) := by
        funext q
        simp only [Pi.add_apply, Pi.sub_apply, wideLX, sub_eq_add_neg, CharTwo.neg_eq]
        ring_nf
        simp [CharTwo.two_eq_zero]
      rwa [heq] at hsum

/-- Every dashed boundary string commutes with every `Z`-check. -/
theorem wideXStr_mem (j : Fin (R + 2)) :
    wideXStr (R := R) (m := m) j ∈ (wideCode R m).C_Z.dual := by
  have h1 : ∑ i : Fin (R + 1), xEdge j i • wideLX (R := R) (m := m) i ∈ (wideCode R m).C_Z.dual :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (wideRowX_mem i 0)
  have h2 : wideXStr (R := R) (m := m) j - ∑ i : Fin (R + 1), xEdge j i • wideLX i ∈
      (wideCode R m).C_Z.dual :=
    (wideCode R m).orth (wideXStr_sub_sum_wideLX_mem j)
  have heq : (wideXStr (R := R) (m := m) j - ∑ i : Fin (R + 1), xEdge j i • wideLX i) +
      ∑ i : Fin (R + 1), xEdge j i • wideLX i = wideXStr j := sub_add_cancel _ _
  rw [← heq]
  exact Submodule.add_mem _ h2 h1

/-- **The product of all dashed boundary strings is an `X`-stabilizer**. -/
theorem sum_wideXStr_mem :
    ∑ j : Fin (R + 2), wideXStr (R := R) (m := m) j ∈ (wideCode R m).C_X := by
  have h := Submodule.sum_mem (wideCode R m).C_X fun j (_ : j ∈ Finset.univ) =>
    wideXStr_sub_sum_wideLX_mem (R := R) (m := m) j
  have heq : (∑ j : Fin (R + 2), (wideXStr (R := R) (m := m) j -
      ∑ i : Fin (R + 1), xEdge j i • wideLX i)) =
      ∑ j : Fin (R + 2), wideXStr j := by
    rw [Finset.sum_sub_distrib, Finset.sum_comm]
    have h0 : (∑ i : Fin (R + 1), ∑ j : Fin (R + 2), xEdge j i • wideLX (R := R) (m := m) i) =
        0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.sum_smul]
      have hsum : ∑ j : Fin (R + 2), xEdge j i = 0 := by
        simpa [Finset.sum_apply] using congrFun (sum_xEdge (N := R + 1)) i
      rw [hsum, zero_smul]
    rw [h0, sub_zero]
  rwa [heq] at h

/-- Canonical pairing `wideLZ k ⬝ wideLX j = δ_{k j}`. -/
theorem wideLZ_dotProduct_wideLX (k j : Fin (R + 1)) :
    wideLZ (R := R) (m := m) k ⬝ᵥ wideLX j = if k = j then 1 else 0 := by
  change (∑ q : WideQubit R m, wideZStr (Fin.castSucc k) q * wideRowX j 0 q) = _
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hmid : ∑ p : Fin (wideH R m) × Fin (m + 1),
      wideZStr (R := R) (m := m) (Fin.castSucc k) (Sum.inr (Sum.inl p)) *
        wideRowX j 0 (Sum.inr (Sum.inl p)) = 0 := by simp [wideZStr, k.isLt]
  have hright : ∑ p : Fin (wideHPred R m) × Fin (m + 1),
      wideZStr (R := R) (m := m) (Fin.castSucc k) (Sum.inr (Sum.inr p)) *
        wideRowX j 0 (Sum.inr (Sum.inr p)) = 0 := by simp [wideRowX_inr_inr]
  rw [hmid, hright, add_zero, add_zero, Finset.sum_eq_single (j, (0 : Fin (m + 2)))]
  · rw [wideRowX_inl, ite_eq_left ⟨rfl, rfl⟩, mul_one]
    simp only [wideZStr, Fin.val_castSucc, k.isLt, ↓reduceIte, Fin.ext_iff]
    by_cases hkj : k.val = j.val <;> simp [hkj, eq_comm]
  · rintro ⟨k', t'⟩ _ hne
    rw [wideRowX_inl, ite_eq_right (fun h => hne (Prod.ext h.1 h.2)), mul_zero]
  · simp

/-- **Explicit CSS logical basis of the full-distance `2(R + 1) + 2`-corner planar patch**. -/
theorem isLogicalBasis_wideCode :
    (wideCode R m).IsLogicalBasis (wideLX (R := R) (m := m)) wideLZ :=
  CSSCode.IsLogicalBasis.ofPairing (fun j => wideRowX_mem j 0)
    (fun k => wideZStr_mem (Fin.castSucc k)) wideLZ_dotProduct_wideLX
    (by rw [Fintype.card_fin, numLogical_wideCode])

/-- **Explicit stabilizer logical frame** giving `N(S)/S ≃* Pauli (Fin (R + 1))`. -/
def wideLogicalFrame : (wideCode R m).toStabCode.LogicalFrame (Fin (R + 1)) :=
  (isLogicalBasis_wideCode (R := R) (m := m)).toLogicalFrame

/-- Every solid boundary string `wideZStr k` differs from `∑ i, zEdge k i • wideLZ i` by a
`Z`-stabilizer. -/
theorem wideZStr_sub_sum_wideLZ_mem (k : Fin (R + 2)) :
    wideZStr (R := R) (m := m) k - ∑ i : Fin (R + 1), zEdge k i • wideLZ i ∈
      (wideCode R m).C_Z := by
  induction k using Fin.lastCases with
  | last =>
    have hze : ∀ i : Fin (R + 1), zEdge (Fin.last (R + 1)) i = 1 := fun i => by simp [zEdge]
    simp only [hze, one_smul, wideLZ]
    have heq : wideZStr (R := R) (m := m) (Fin.last (R + 1)) -
        ∑ i : Fin (R + 1), wideZStr (Fin.castSucc i) = ∑ k : Fin (R + 2), wideZStr k := by
      conv_rhs => rw [Fin.sum_univ_castSucc]
      rw [sub_eq_add_neg, CharTwo.neg_eq, add_comm]
    rw [heq]
    exact sum_wideZStr_mem
  | cast i₀ =>
    rw [zEdge_castSucc]
    simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, wideLZ, sub_self]
    exact (wideCode R m).C_Z.zero_mem

/-- **The boundary strings meet exactly as the tile-game edges `xEdge`, `zEdge`**:
`wideXStr j ⬝ᵥ wideZStr k = xEdge j ⬝ᵥ zEdge k`. -/
theorem wideXStr_dotProduct_wideZStr (j k : Fin (R + 2)) :
    wideXStr (R := R) (m := m) j ⬝ᵥ wideZStr k = xEdge j ⬝ᵥ zEdge k := by
  have hx := wideXStr_sub_sum_wideLX_mem (R := R) (m := m) j
  have hz := wideZStr_sub_sum_wideLZ_mem (R := R) (m := m) k
  have h1 : (wideXStr (R := R) (m := m) j - ∑ i : Fin (R + 1), xEdge j i • wideLX i) ⬝ᵥ
      wideZStr k = 0 :=
    LinearCode.mem_dual.1 (wideZStr_mem k) _ hx
  have h2 : (∑ i : Fin (R + 1), xEdge j i • wideLX (R := R) (m := m) i) ⬝ᵥ
      (wideZStr k - ∑ l : Fin (R + 1), zEdge k l • wideLZ l) = 0 := by
    have hmem : ∑ i : Fin (R + 1), xEdge j i • wideLX (R := R) (m := m) i ∈
        (wideCode R m).C_Z.dual :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (wideRowX_mem i 0)
    rw [dotProduct_comm]
    exact LinearCode.mem_dual.1 hmem _ hz
  rw [sub_dotProduct, sub_eq_zero] at h1
  rw [dotProduct_sub, sub_eq_zero] at h2
  rw [h1, h2, sum_dotProduct]
  change ∑ i : Fin (R + 1), (xEdge j i • wideLX (R := R) (m := m) i) ⬝ᵥ
      (∑ l : Fin (R + 1), zEdge k l • wideLZ l) = ∑ i : Fin (R + 1), xEdge j i * zEdge k i
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_dotProduct, dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · rw [dotProduct_comm, wideLZ_dotProduct_wideLX]; simp
  · intro l _ hli
    rw [dotProduct_comm, wideLZ_dotProduct_wideLX]; simp [hli]
  · simp

private theorem toHom_ofX_wide (u : Fin (R + 1) → F2) :
    (wideLogicalFrame (R := R) (m := m)).toHom (Pauli.ofX u) =
      Pauli.ofX (∑ i : Fin (R + 1), u i • wideLX i) := by
  have haux : ∀ s : Finset (Fin (R + 1)),
      (wideLogicalFrame (R := R) (m := m)).toHom
        (Pauli.ofX (∑ i ∈ s, u i • Pi.single i (1 : F2))) =
        Pauli.ofX (∑ i ∈ s, u i • wideLX i) := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, GenPauli.ofX_add, GenPauli.ofX_add,
        map_mul, ih]
      congr 1
      rcases F2.eq_zero_or_eq_one (u a) with h0 | h1
      · simp [h0]
      · simp only [h1, one_smul]
        change (wideLogicalFrame (R := R) (m := m)).toHom (Pauli.X a) = Pauli.ofX (wideLX a)
        rw [StabCode.LogicalFrame.toHom_X]; rfl
  have hu : u = ∑ i : Fin (R + 1), u i • Pi.single i (1 : F2) := by
    funext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hu]
  exact haux Finset.univ

private theorem toHom_ofZ_wide (v : Fin (R + 1) → F2) :
    (wideLogicalFrame (R := R) (m := m)).toHom (Pauli.ofZ v) =
      Pauli.ofZ (∑ i : Fin (R + 1), v i • wideLZ i) := by
  have haux : ∀ s : Finset (Fin (R + 1)),
      (wideLogicalFrame (R := R) (m := m)).toHom
        (Pauli.ofZ (∑ i ∈ s, v i • Pi.single i (1 : F2))) =
        Pauli.ofZ (∑ i ∈ s, v i • wideLZ i) := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, GenPauli.ofZ_add, GenPauli.ofZ_add,
        map_mul, ih]
      congr 1
      rcases F2.eq_zero_or_eq_one (v a) with h0 | h1
      · simp [h0]
      · simp only [h1, one_smul]
        change (wideLogicalFrame (R := R) (m := m)).toHom (Pauli.Z a) = Pauli.ofZ (wideLZ a)
        rw [StabCode.LogicalFrame.toHom_Z]; rfl
  have hv : v = ∑ i : Fin (R + 1), v i • Pi.single i (1 : F2) := by
    funext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  exact haux Finset.univ

/-- **Every dashed boundary string performs `Pauli.ofX (xEdge j)`** under `wideLogicalFrame`. -/
theorem logicalHom_wideXStr (j : Fin (R + 2)) :
    (wideLogicalFrame (R := R) (m := m)).logicalHom
      ⟨Pauli.ofX (wideXStr j), CSSCode.ofX_mem_normalizer_toStabCode_iff.2 (wideXStr_mem j)⟩ =
      Pauli.ofX (xEdge j) := by
  let N : (wideCode R m).toStabCode.normalizer :=
    ⟨Pauli.ofX (wideXStr j), CSSCode.ofX_mem_normalizer_toStabCode_iff.2 (wideXStr_mem j)⟩
  let L := wideLogicalFrame (R := R) (m := m)
  let M : (wideCode R m).toStabCode.normalizer :=
    ⟨L.toHom (Pauli.ofX (xEdge j)), L.toHom_mem_normalizer _⟩⁻¹ * N
  have hM : (M : Pauli (WideQubit R m)) ∈ (wideCode R m).toStabCode := by
    change (L.toHom (Pauli.ofX (xEdge j)))⁻¹ * Pauli.ofX (wideXStr j) ∈ (wideCode R m).toStabCode
    rw [toHom_ofX_wide, GenPauli.ofX_inv, ← GenPauli.ofX_add]
    have hvec : -∑ i : Fin (R + 1), xEdge j i • wideLX (R := R) (m := m) i + wideXStr j =
        wideXStr j - ∑ i : Fin (R + 1), xEdge j i • wideLX i := by
      rw [sub_eq_add_neg, add_comm]
    rw [hvec]
    exact CSSCode.ofX_mem_toStabCode (wideXStr_sub_sum_wideLX_mem j)
  have h1 : L.logicalHom M = 1 := L.logicalHom_eq_one_iff.2 hM
  simp only [M, map_mul, map_inv, L.logicalHom_toHom] at h1
  exact (inv_mul_eq_one.mp h1).symm

/-- **Every solid boundary string performs `Pauli.ofZ (zEdge k)`** under `wideLogicalFrame`. -/
theorem logicalHom_wideZStr (k : Fin (R + 2)) :
    (wideLogicalFrame (R := R) (m := m)).logicalHom
      ⟨Pauli.ofZ (wideZStr k), CSSCode.ofZ_mem_normalizer_toStabCode_iff.2 (wideZStr_mem k)⟩ =
      Pauli.ofZ (zEdge k) := by
  let N : (wideCode R m).toStabCode.normalizer :=
    ⟨Pauli.ofZ (wideZStr k), CSSCode.ofZ_mem_normalizer_toStabCode_iff.2 (wideZStr_mem k)⟩
  let L := wideLogicalFrame (R := R) (m := m)
  let M : (wideCode R m).toStabCode.normalizer :=
    ⟨L.toHom (Pauli.ofZ (zEdge k)), L.toHom_mem_normalizer _⟩⁻¹ * N
  have hM : (M : Pauli (WideQubit R m)) ∈ (wideCode R m).toStabCode := by
    change (L.toHom (Pauli.ofZ (zEdge k)))⁻¹ * Pauli.ofZ (wideZStr k) ∈ (wideCode R m).toStabCode
    rw [toHom_ofZ_wide, GenPauli.ofZ_inv, ← GenPauli.ofZ_add]
    have hvec : -∑ i : Fin (R + 1), zEdge k i • wideLZ (R := R) (m := m) i + wideZStr k =
        wideZStr k - ∑ i : Fin (R + 1), zEdge k i • wideLZ i := by
      rw [sub_eq_add_neg, add_comm]
    rw [hvec]
    exact CSSCode.ofZ_mem_toStabCode (wideZStr_sub_sum_wideLZ_mem k)
  have h1 : L.logicalHom M = 1 := L.logicalHom_eq_one_iff.2 hM
  simp only [M, map_mul, map_inv, L.logicalHom_toHom] at h1
  exact (inv_mul_eq_one.mp h1).symm

/-! ### Exact distances `d_X = d_Z = d = m + 2` via disjoint representatives -/

/-- Pigeonhole lemma: if `d` vectors have pairwise disjoint supports and `hammingNorm v < d`,
then `v` is orthogonal to at least one of them. -/
private theorem exists_dotProduct_eq_zero_of_disjoint {ι : Type*} [Fintype ι]
    {d : ℕ} (f : Fin d → ι → F2)
    (hdisj : ∀ a b q, f a q ≠ 0 → f b q ≠ 0 → a = b)
    {v : ι → F2} (hv : hammingNorm v < d) :
    ∃ a : Fin d, v ⬝ᵥ f a = 0 := by
  classical
  by_contra hall
  push Not at hall
  have hex : ∀ a : Fin d, ∃ q : ι, v q ≠ 0 ∧ f a q ≠ 0 := by
    intro a
    by_contra hnone
    push Not at hnone
    apply hall a
    refine Finset.sum_eq_zero fun q _ => ?_
    by_cases hvq : v q = 0
    · simp [hvq]
    · simp [hnone q hvq]
  choose g hg1 hg2 using hex
  have hinj : Function.Injective g := fun a b hab => hdisj a b (g a) (hg2 a) (hab ▸ hg2 b)
  have hsub : (Finset.univ.image g) ⊆ Finset.univ.filter (fun q : ι => v q ≠ 0) := by
    intro q hq
    rcases Finset.mem_image.1 hq with ⟨a, _, rfl⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hg1 a⟩
  have hcard : d ≤ hammingNorm v := by
    calc d = Fintype.card (Fin d) := (Fintype.card_fin d).symm
      _ = (Finset.univ.image g).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (Finset.univ.filter (fun q : ι => v q ≠ 0)).card := Finset.card_le_card hsub
      _ = hammingNorm v := rfl
  omega

/-- **The `Z`-distance of `wideCode R m` is at least `m + 2`**: every logical `X` basis operator
`wideLX k` has `m + 2` pairwise disjoint horizontal representatives `wideRowX k t`. -/
theorem zDistGE_wideCode (R m : ℕ) : (wideCode R m).ZDistGE (m + 2) := by
  intro z hz hwt
  refine (isLogicalBasis_wideCode (R := R) (m := m)).dual.mem_C_X_of_forall hz fun k => ?_
  have hdisj : ∀ t₁ t₂ : Fin (m + 2), ∀ q : WideQubit R m,
      wideRowX (R := R) (m := m) k t₁ q ≠ 0 → wideRowX k t₂ q ≠ 0 → t₁ = t₂ := by
    intro t₁ t₂ q h1 h2
    rcases q with ⟨k', t'⟩ | (⟨r', c'⟩ | ⟨r', c'⟩)
    · rw [wideRowX_inl] at h1 h2
      have ha : k' = k ∧ t' = t₁ := by by_contra h; exact h1 (ite_eq_right h)
      have hb : k' = k ∧ t' = t₂ := by by_contra h; exact h2 (ite_eq_right h)
      exact ha.2.symm.trans hb.2
    · rw [wideRowX_inr_inl] at h1 h2
      have ha : r'.val = 2 * k.val * (m + 2) + t₁.val := by by_contra h; exact h1 (ite_eq_right h)
      have hb : r'.val = 2 * k.val * (m + 2) + t₂.val := by by_contra h; exact h2 (ite_eq_right h)
      exact Fin.ext (by omega)
    · rw [wideRowX_inr_inr] at h1; exact absurd rfl h1
  obtain ⟨t, ht⟩ := exists_dotProduct_eq_zero_of_disjoint (wideRowX (R := R) (m := m) k) hdisj hwt
  have hdiff : z ⬝ᵥ (wideRowX (R := R) (m := m) k 0 + wideRowX k t) = 0 := by
    rw [dotProduct_comm]
    exact LinearCode.mem_dual.1 hz _ (wideRowX_add_wideRowX_zero_mem k t)
  rw [dotProduct_add, ht, add_zero] at hdiff
  exact hdiff

/-- Lower row boundary `lo(k, c)` of the box pushed `c` columns rightward from even band `2k`. -/
private def zBoxLo (m : ℕ) (k : Fin (R + 1)) (c : Fin (m + 2)) : ℕ :=
  if k.val = 0 then 0 else 2 * k.val * (m + 2) - c.val

/-- Upper row boundary `hi(k, c)` of the box pushed `c` columns rightward from even band `2k`. -/
private def zBoxHi (R m : ℕ) (k : Fin (R + 1)) (c : Fin (m + 2)) : ℕ :=
  if k.val = R then wideHPred R m else (2 * k.val + 1) * (m + 2) - 1 + c.val

/-- The `c`-th pushed `Z`-representative of `wideLZ k`: `wideLZ k` plus the sum of `Z`-checks
in the box `[zBoxLo m k c, zBoxHi R m k c] × [0, c - 1]`. -/
private def wideZRep (k : Fin (R + 1)) (c : Fin (m + 2)) : WideQubit R m → F2 :=
  wideLZ (R := R) (m := m) k +
    ∑ y ∈ Finset.univ.filter (fun y : WideZCheck R m =>
      zBoxLo m k c ≤ y.1.val ∧ y.1.val ≤ zBoxHi R m k c ∧ y.2.val < c.val),
      (wideHZ R m).row y

private theorem wideZRep_add_wideLZ_mem (k : Fin (R + 1)) (c : Fin (m + 2)) :
    wideLZ (R := R) (m := m) k + wideZRep k c ∈ (wideCode R m).C_Z := by
  have heq : wideLZ (R := R) (m := m) k + wideZRep k c =
      ∑ y ∈ Finset.univ.filter (fun y : WideZCheck R m =>
        zBoxLo m k c ≤ y.1.val ∧ y.1.val ≤ zBoxHi R m k c ∧ y.2.val < c.val),
        (wideHZ R m).row y := by
    funext q; simp [wideZRep, ← add_assoc, CharTwo.add_self_eq_zero]
  rw [heq, wideCode, CSSCode.ofCheck_C_Z]
  exact Submodule.sum_mem _ fun y _ => Submodule.subset_span ⟨y, rfl⟩

private theorem wideZRep_support_inl (k : Fin (R + 1)) (c : Fin (m + 2))
    (p : Fin (R + 1) × Fin (m + 2))
    (hne : wideZRep (R := R) (m := m) k c (Sum.inl p) ≠ 0) : c.val = 0 := by
  rcases p with ⟨k', t'⟩
  have hlo_le : zBoxLo m k c ≤ 2 * k.val * (m + 2) := by simp only [zBoxLo]; split_ifs <;> omega
  have hhi_ge : (2 * k.val + 1) * (m + 2) - 1 ≤ zBoxHi R m k c := by
    simp only [zBoxHi]; split_ifs with hk
    · rw [hk]; simp only [wideHPred]
      have : (2 * R + 1) * (m + 2) = 2 * R * (m + 2) + (m + 2) := by ring
      omega
    · omega
  by_contra hc0
  have hcpos : 0 < c.val := Nat.pos_of_ne_zero hc0
  apply hne
  simp only [wideZRep, Pi.add_apply, Finset.sum_apply, Matrix.row_apply]
  let r₀ : Fin (wideH R m) := ⟨2 * k'.val * (m + 2) + t'.val, by
    have hk' := k'.isLt; have ht' := t'.isLt
    simp only [wideH]
    have : 2 * k'.val * (m + 2) ≤ 2 * R * (m + 2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    nlinarith⟩
  let c₀ : Fin (m + 1) := ⟨0, Nat.succ_pos m⟩
  by_cases hkk : k' = k
  · subst hkk
    have hL : wideLZ (R := R) (m := m) k' (Sum.inl (k', t')) = 1 := by
      simp [wideLZ, wideZStr, k'.isLt]
    have hmem : (r₀, c₀) ∈ Finset.univ.filter (fun y : WideZCheck R m =>
        zBoxLo m k' c ≤ y.1.val ∧ y.1.val ≤ zBoxHi R m k' c ∧ y.2.val < c.val) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, r₀, c₀]
      have ht' := t'.isLt
      have : (2 * k'.val + 1) * (m + 2) = 2 * k'.val * (m + 2) + (m + 2) := by ring
      exact ⟨by omega, by omega, hcpos⟩
    have hR : ∑ y ∈ Finset.univ.filter (fun y : WideZCheck R m =>
        zBoxLo m k' c ≤ y.1.val ∧ y.1.val ≤ zBoxHi R m k' c ∧ y.2.val < c.val),
        wideHZ R m y (Sum.inl (k', t')) = 1 := by
      rw [Finset.sum_eq_single (r₀, c₀)]
      · rw [wideHZ_inl, ite_eq_left ⟨rfl, rfl⟩]
      · rintro ⟨ry, cy⟩ _ hne'
        rw [wideHZ_inl]
        have : ¬ (cy.val = 0 ∧ ry.val = 2 * k'.val * (m + 2) + t'.val) := fun ⟨hc1, hr1⟩ =>
          hne' (Prod.ext (Fin.ext hr1) (Fin.ext hc1))
        rw [ite_eq_right this]
      · intro h; exact absurd hmem h
    rw [hL, hR, CharTwo.add_self_eq_zero]
  · have hL : wideLZ (R := R) (m := m) k (Sum.inl (k', t')) = 0 := by
      have : k'.val ≠ k.val := fun e => hkk (Fin.ext e)
      simp [wideLZ, wideZStr, k.isLt, this]
    have hR : ∑ y ∈ Finset.univ.filter (fun y : WideZCheck R m =>
        zBoxLo m k c ≤ y.1.val ∧ y.1.val ≤ zBoxHi R m k c ∧ y.2.val < c.val),
        wideHZ R m y (Sum.inl (k', t')) = 0 := by
      refine Finset.sum_eq_zero fun y hy => ?_
      rcases y with ⟨ry, cy⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      rw [wideHZ_inl]
      have hnot : ry.val ≠ 2 * k'.val * (m + 2) + t'.val := by
        have ht' := t'.isLt; have hc := c.isLt
        rcases lt_or_gt_of_ne (fun e => hkk (Fin.ext e)) with hlt | hgt
        · have hk0 : k.val ≠ 0 := by omega
          have hlo : zBoxLo m k c = 2 * k.val * (m + 2) - c.val := by simp [zBoxLo, hk0]
          have h1 : (2 * k'.val + 1) * (m + 2) + (m + 2) ≤ 2 * k.val * (m + 2) := by
            have := Nat.mul_le_mul_right (m + 2) (show 2 * k'.val + 2 ≤ 2 * k.val by omega)
            linarith
          have h2 : (2 * k'.val + 1) * (m + 2) = 2 * k'.val * (m + 2) + (m + 2) := by ring
          omega
        · have hkR : k.val ≠ R := by have := k'.isLt; omega
          have hhi : zBoxHi R m k c = (2 * k.val + 1) * (m + 2) - 1 + c.val := by
            simp [zBoxHi, hkR]
          have h1 : (2 * k.val + 1) * (m + 2) + (m + 2) ≤ 2 * k'.val * (m + 2) := by
            have := Nat.mul_le_mul_right (m + 2) (show 2 * k.val + 2 ≤ 2 * k'.val by omega)
            linarith
          omega
      rw [ite_eq_right (fun h => hnot h.2)]
    rw [hL, hR, add_zero]

private theorem wideZRep_support_inr_inl (k : Fin (R + 1)) (c : Fin (m + 2))
    (r : Fin (wideH R m)) (c' : Fin (m + 1))
    (hne : wideZRep (R := R) (m := m) k c (Sum.inr (Sum.inl (r, c'))) ≠ 0) :
    c'.val + 1 = c.val := by
  by_contra hcc
  apply hne
  simp only [wideZRep, Pi.add_apply, Finset.sum_apply, Matrix.row_apply]
  have hL : wideLZ (R := R) (m := m) k (Sum.inr (Sum.inl (r, c'))) = 0 := by
    simp [wideLZ, wideZStr, k.isLt]
  rw [hL, zero_add]
  by_cases hrin : zBoxLo m k c ≤ r.val ∧ r.val ≤ zBoxHi R m k c
  · by_cases hlt : c'.val + 1 < c.val
    · let c₁ : Fin (m + 1) := ⟨c'.val + 1, by omega⟩
      have hne' : (r, c') ≠ (r, c₁) := fun h => by
        have := congrArg (fun p => p.2.val) h; simp [c₁] at this
      have ha : (r, c') ∈ Finset.univ.filter (fun y : WideZCheck R m =>
          zBoxLo m k c ≤ y.1.val ∧ y.1.val ≤ zBoxHi R m k c ∧ y.2.val < c.val) := by
        simp [hrin]; omega
      have hb : (r, c₁) ∈ Finset.univ.filter (fun y : WideZCheck R m =>
          zBoxLo m k c ≤ y.1.val ∧ y.1.val ≤ zBoxHi R m k c ∧ y.2.val < c.val) := by
        simp [hrin, c₁]; omega
      rw [sum_eq_add_of_two hne' ha hb]
      · rw [wideHZ_inr_inl, wideHZ_inr_inl, ite_eq_left ⟨rfl, Or.inl rfl⟩,
          ite_eq_left ⟨rfl, Or.inr rfl⟩, CharTwo.add_self_eq_zero]
      · rintro ⟨ry, cy⟩ _ hne0 hne1
        rw [wideHZ_inr_inl]
        have : ¬ (r = ry ∧ (c'.val = cy.val ∨ c'.val + 1 = cy.val)) := by
          rintro ⟨rfl, h1 | h2⟩
          · exact hne0 (Prod.ext rfl (Fin.ext h1.symm))
          · exact hne1 (Prod.ext rfl (Fin.ext (by simp [c₁]; omega)))
        rw [ite_eq_right this]
    · refine Finset.sum_eq_zero fun y hy => ?_
      rcases y with ⟨ry, cy⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      rw [wideHZ_inr_inl, ite_eq_right (by rintro ⟨_, h1 | h2⟩ <;> omega)]
  · refine Finset.sum_eq_zero fun y hy => ?_
    rcases y with ⟨ry, cy⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rw [wideHZ_inr_inl, ite_eq_right
      (fun h => by rcases h with ⟨h1, _⟩; subst h1; exact hrin ⟨hy.1, hy.2.1⟩)]

private theorem wideZRep_support_inr_inr (k : Fin (R + 1)) (c : Fin (m + 2))
    (r : Fin (wideHPred R m)) (c' : Fin (m + 1))
    (hne : wideZRep (R := R) (m := m) k c (Sum.inr (Sum.inr (r, c'))) ≠ 0) :
    (k.val ≠ 0 ∧ r.val + 1 = 2 * k.val * (m + 2) - c.val) ∨
      (k.val ≠ R ∧ r.val = (2 * k.val + 1) * (m + 2) - 1 + c.val) := by
  by_contra hnot
  apply hne
  simp only [wideZRep, Pi.add_apply, Finset.sum_apply, Matrix.row_apply]
  have hL : wideLZ (R := R) (m := m) k (Sum.inr (Sum.inr (r, c'))) = 0 := by
    simp [wideLZ, wideZStr, k.isLt]
  rw [hL, zero_add]
  have hnot_lo : r.val + 1 ≠ zBoxLo m k c := by
    simp only [zBoxLo]; split_ifs with hk0
    · omega
    · intro h; exact hnot (Or.inl ⟨hk0, h⟩)
  have hnot_hi : r.val ≠ zBoxHi R m k c := by
    simp only [zBoxHi]; split_ifs with hkR
    · have := r.isLt; omega
    · intro h; exact hnot (Or.inr ⟨hkR, h⟩)
  by_cases hc' : c'.val < c.val
  · by_cases hrin : zBoxLo m k c ≤ r.val ∧ r.val < zBoxHi R m k c
    · let r₀ : Fin (wideH R m) := ⟨r.val, by rw [← wideHPred_add_one]; omega⟩
      let r₁ : Fin (wideH R m) := ⟨r.val + 1, by rw [← wideHPred_add_one]; omega⟩
      have hne' : (r₀, c') ≠ (r₁, c') := fun h => by
        have := congrArg (fun p => p.1.val) h; simp [r₀, r₁] at this
      have ha : (r₀, c') ∈ Finset.univ.filter (fun y : WideZCheck R m =>
          zBoxLo m k c ≤ y.1.val ∧ y.1.val ≤ zBoxHi R m k c ∧ y.2.val < c.val) := by
        simp [r₀]; omega
      have hb : (r₁, c') ∈ Finset.univ.filter (fun y : WideZCheck R m =>
          zBoxLo m k c ≤ y.1.val ∧ y.1.val ≤ zBoxHi R m k c ∧ y.2.val < c.val) := by
        simp [r₁]; omega
      rw [sum_eq_add_of_two hne' ha hb]
      · rw [wideHZ_inr_inr, wideHZ_inr_inr, ite_eq_left ⟨Or.inl rfl, rfl⟩,
          ite_eq_left ⟨Or.inr rfl, rfl⟩, CharTwo.add_self_eq_zero]
      · rintro ⟨ry, cy⟩ _ hne0 hne1
        rw [wideHZ_inr_inr]
        have : ¬ ((r.val = ry.val ∨ r.val + 1 = ry.val) ∧ c' = cy) := by
          rintro ⟨h0 | h1, rfl⟩
          · exact hne0 (Prod.ext (Fin.ext h0.symm) rfl)
          · exact hne1 (Prod.ext (Fin.ext (by simp [r₁]; omega)) rfl)
        rw [ite_eq_right this]
    · refine Finset.sum_eq_zero fun y hy => ?_
      rcases y with ⟨ry, cy⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      rw [wideHZ_inr_inr, ite_eq_right (by rintro ⟨h | h, _⟩ <;> omega)]
  · refine Finset.sum_eq_zero fun y hy => ?_
    rcases y with ⟨ry, cy⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rw [wideHZ_inr_inr, ite_eq_right
      (fun h => by rcases h with ⟨_, h2⟩; subst h2; exact hc' hy.2.2)]

/-- **The `X`-distance of `wideCode R m` is at least `m + 2`**: every logical `Z` basis operator
`wideLZ k` has `m + 2` pairwise disjoint equivalent representatives `wideZRep k c`. -/
theorem xDistGE_wideCode (R m : ℕ) : (wideCode R m).XDistGE (m + 2) := by
  intro x hx hwt
  refine (isLogicalBasis_wideCode (R := R) (m := m)).mem_C_X_of_forall hx fun k => ?_
  have hdisj : ∀ c₁ c₂ : Fin (m + 2), ∀ q : WideQubit R m,
      wideZRep (R := R) (m := m) k c₁ q ≠ 0 → wideZRep k c₂ q ≠ 0 → c₁ = c₂ := by
    intro c₁ c₂ q h1 h2
    rcases q with p | (⟨r, c'⟩ | ⟨r, c'⟩)
    · exact Fin.ext ((wideZRep_support_inl k c₁ p h1).trans (wideZRep_support_inl k c₂ p h2).symm)
    · have e1 := wideZRep_support_inr_inl k c₁ r c' h1
      have e2 := wideZRep_support_inr_inl k c₂ r c' h2
      exact Fin.ext (by omega)
    · have e1 := wideZRep_support_inr_inr k c₁ r c' h1
      have e2 := wideZRep_support_inr_inr k c₂ r c' h2
      have hmul : 2 * k.val * (m + 2) + (m + 2) = (2 * k.val + 1) * (m + 2) := by ring
      have hc1 := c₁.isLt; have hc2 := c₂.isLt
      rcases e1 with ⟨hk0, h1'⟩ | ⟨_, h1'⟩ <;> rcases e2 with ⟨_, h2'⟩ | ⟨_, h2'⟩
      · have hle1 : c₁.val ≤ 2 * k.val * (m + 2) := by
          have : 1 ≤ k.val := Nat.pos_of_ne_zero hk0; nlinarith
        have hle2 : c₂.val ≤ 2 * k.val * (m + 2) := by
          have : 1 ≤ k.val := Nat.pos_of_ne_zero hk0; nlinarith
        exact Fin.ext (by omega)
      · exfalso; omega
      · exfalso; omega
      · exact Fin.ext (by omega)
  obtain ⟨c, hc⟩ := exists_dotProduct_eq_zero_of_disjoint (wideZRep (R := R) (m := m) k) hdisj hwt
  have hdiff : x ⬝ᵥ (wideLZ (R := R) (m := m) k + wideZRep k c) = 0 := by
    rw [dotProduct_comm]
    exact LinearCode.mem_dual.1 hx _ (wideZRep_add_wideLZ_mem k c)
  rw [dotProduct_add, hc, add_zero] at hdiff
  exact hdiff

/-- Hamming weight of `wideLZ k` is `m + 2`. -/
theorem hammingNorm_wideLZ (k : Fin (R + 1)) :
    hammingNorm (wideLZ (R := R) (m := m) k) = m + 2 := by
  have hfilt : (Finset.univ.filter fun q : WideQubit R m => wideLZ k q ≠ 0) =
      Finset.univ.image (fun t : Fin (m + 2) => (Sum.inl (k, t) : WideQubit R m)) := by
    ext q
    rcases q with ⟨k', t'⟩ | (p | p)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        wideLZ, wideZStr, k.isLt, ↓reduceIte, Fin.val_castSucc, Sum.inl.injEq, Prod.mk.injEq]
      constructor
      · intro h
        have hk : k' = k := Fin.ext (by by_contra hne; simp [hne] at h)
        exact ⟨t', hk.symm, rfl⟩
      · rintro ⟨t, rfl, rfl⟩; simp
    · simp [wideLZ, wideZStr, k.isLt]
    · simp [wideLZ, wideZStr, k.isLt]
  change (Finset.univ.filter fun q : WideQubit R m => wideLZ k q ≠ 0).card = m + 2
  rw [hfilt, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Sum.inl.inj h)).2),
    Finset.card_fin]

/-- Hamming weight of `wideLX k` is `m + 2`. -/
theorem hammingNorm_wideLX (k : Fin (R + 1)) :
    hammingNorm (wideLX (R := R) (m := m) k) = m + 2 := by
  let r₀ : Fin (wideH R m) := ⟨2 * k.val * (m + 2), by
    have hk := k.isLt; simp only [wideH]
    have : 2 * k.val * (m + 2) ≤ 2 * R * (m + 2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    nlinarith⟩
  let q₀ : WideQubit R m := Sum.inl (k, (0 : Fin (m + 2)))
  let rest : Finset (WideQubit R m) :=
    Finset.univ.image (fun c : Fin (m + 1) => (Sum.inr (Sum.inl (r₀, c)) : WideQubit R m))
  have hnot : q₀ ∉ rest := by simp [q₀, rest]
  have hfilt : (Finset.univ.filter fun q : WideQubit R m => wideLX k q ≠ 0) =
      insert q₀ rest := by
    ext q
    rw [Finset.mem_filter, Finset.mem_insert]
    rcases q with ⟨k', t'⟩ | (⟨r', c'⟩ | ⟨r', c'⟩)
    · simp only [Finset.mem_univ, true_and, q₀, rest, Finset.mem_image, Sum.inl.injEq,
        Prod.mk.injEq, reduceCtorEq, and_false, exists_false, or_false, wideLX, wideRowX_inl]
      constructor
      · intro h; by_contra hn; exact h (ite_eq_right hn)
      · rintro ⟨rfl, rfl⟩; simp
    · simp only [Finset.mem_univ, true_and, q₀, rest, Finset.mem_image, reduceCtorEq, false_or,
        Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, wideLX, wideRowX_inr_inl, Fin.val_zero,
        add_zero]
      constructor
      · intro h
        have hr : r'.val = 2 * k.val * (m + 2) := by by_contra hn; exact h (ite_eq_right hn)
        exact ⟨c', Fin.ext hr.symm, rfl⟩
      · rintro ⟨c, rfl, rfl⟩; simp [r₀]
    · simp [q₀, rest, wideLX, wideRowX_inr_inr]
  change (Finset.univ.filter fun q : WideQubit R m => wideLX k q ≠ 0).card = m + 2
  rw [hfilt, Finset.card_insert_of_notMem hnot,
    Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2),
    Finset.card_fin]

/-- **The exact `Z`-distance of `wideCode R m` is `m + 2`**. -/
theorem zDistance_wideCode (R m : ℕ) : (wideCode R m).zDistance = m + 2 := by
  have hnot : wideLZ (R := R) (m := m) 0 ∉ (wideCode R m).C_Z := by
    intro hmem
    have h0 := LinearCode.mem_dual.1 (wideRowX_mem (R := R) (m := m) 0 0) _ hmem
    change wideLZ (R := R) (m := m) 0 ⬝ᵥ wideLX 0 = 0 at h0
    rw [wideLZ_dotProduct_wideLX] at h0
    simp at h0
  exact (zDistGE_wideCode R m).zDistance_eq (wideZStr_mem (Fin.castSucc 0)) hnot
    (hammingNorm_wideLZ 0)

/-- **The exact `X`-distance of `wideCode R m` is `m + 2`**. -/
theorem xDistance_wideCode (R m : ℕ) : (wideCode R m).xDistance = m + 2 := by
  have hnot : wideLX (R := R) (m := m) 0 ∉ (wideCode R m).C_X := by
    intro hmem
    have h0 := LinearCode.mem_dual.1 (wideZStr_mem (R := R) (m := m) (Fin.castSucc 0)) _ hmem
    rw [dotProduct_comm] at h0
    change wideLZ (R := R) (m := m) 0 ⬝ᵥ wideLX 0 = 0 at h0
    rw [wideLZ_dotProduct_wideLX] at h0
    simp at h0
  exact (xDistGE_wideCode R m).xDistance_eq (wideRowX_mem 0 0) hnot (hammingNorm_wideLX 0)

/-- **The exact stabilizer distance of the `2(R + 1) + 2`-corner planar patch `wideCode R m` is
`m + 2`** (in both `X` and `Z` sectors, for every `R m : ℕ`). -/
theorem distance_wideCode (R m : ℕ) : (wideCode R m).toStabCode.distance = m + 2 := by
  rw [CSSCode.distance_toStabCode, xDistance_wideCode, zDistance_wideCode, min_self]

end MultiCornerPatch
