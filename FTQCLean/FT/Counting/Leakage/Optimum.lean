/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Leakage.Budget

/-!
# Minimizing toric memory width with hidden or revealed leak starts

The optimum ranges over all record-only corrections, or over all
corrections given the full mechanism set. The constructive upper
bound in the second case uses only one bit per block. Both cases have
finite sizing bounds with the same leading term as their converse.
-/

namespace Toric.Extraction.Leakage

variable {L T ℓ m k u v r : ℕ} {p : ℝ} {f : Bool}

/-- Some decoder in this information model achieves the target. -/
def Feasible (T ℓ : ℕ) (f : Bool) (p : ℝ) (k L : ℕ) : Prop :=
  ∃ hL : 2 ≤ L, IndependentAt hL T ℓ f p (1 / 2 ^ k)

/-- Minimum side over all decoders, or the unused value zero if
no side works. -/
noncomputable def optimum (T ℓ : ℕ) (f : Bool) (p : ℝ) (k : ℕ) : ℕ := by
  classical
  exact if h : ∃ L, Feasible T ℓ f p k L then Nat.find h else 0

theorem Feasible.optimal (h : Feasible T ℓ f p k L) :
    Feasible T ℓ f p k (optimum T ℓ f p k) ∧ optimum T ℓ f p k ≤ L := by
  classical
  have he : ∃ j, Feasible T ℓ f p k j := ⟨L,h⟩
  rw [optimum, dite_eq_left he]
  exact ⟨Nat.find_spec he, Nat.find_min' he h⟩

theorem Feasible.ge_two (h : Feasible T ℓ f p k L) : 2 ≤ L := h.choose

/-- Finite lower bound by ruling out all smaller sizes with the
integer necessary test. -/
theorem Feasible.lower {a b j : ℕ} (h : Feasible T ℓ f ((a : ℝ) / b) k L)
    (hb : 0 < b) (hab : a ≤ b) (hk : 2 ≤ k) (hm : 2 ≤ m) (ht : m ≤ T) (hl : m ≤ ℓ)
    (test : ∀ i : Fin j, 2 ≤ i.val → ¬ Necessary f a b T m k i.val) : j ≤ L := by
  obtain ⟨hL, hh⟩ := h
  by_contra! he
  exact test ⟨L,he⟩ hL (hh.necessary hb hab hk hm ht hl)

/-- A finite certificate that identifies the optimum exactly. -/
theorem Feasible.exact {a b : ℕ} (h : Feasible T ℓ f ((a : ℝ) / b) k L)
    (hb : 0 < b) (hab : a ≤ b) (hk : 2 ≤ k) (hm : 2 ≤ m) (ht : m ≤ T) (hl : m ≤ ℓ)
    (test : ∀ i : Fin L, 2 ≤ i.val → ¬ Necessary f a b T m k i.val) :
    optimum T ℓ f ((a : ℝ) / b) k = L :=
  le_antisymm h.optimal.2 (h.optimal.1.lower hb hab hk hm ht hl test)

/-- Integer sufficient test for the chosen observation model. -/
def Sufficient (f : Bool) (u v w k L : ℕ) : Prop :=
  if f then Flags.Fits u v w k L else Fits u v w k L

instance {w : ℕ} : Decidable (Sufficient f u v w k L) := by
  cases f <;> simp only [Sufficient, Bool.false_eq_true, ↓reduceIte] <;> infer_instance

/-- Loss in bits per exponent in the power-of-two envelope.
`805 ≤ 2¹⁰` with flags and `647400 ≤ 2²⁰` without them. -/
def loss (f : Bool) : ℕ := if f then 10 else 20

/-- The rational sufficient ratio is this constant times the effective
leakage rate. -/
def factor (f : Bool) : ℕ := if f then 805 else 647400

theorem Sufficient.feasible (h : Sufficient f u v (windows T m) k L) (hm : m = min ℓ T)
    (hm' : 1 ≤ m) (hp : 0 ≤ p) (hp' : p ≤ 1) (huv : u < v)
    (hr : (factor f : ℝ) * m * p ≤ (u : ℝ) / v) :
    Feasible T ℓ f p k L := by
  cases f
  · refine ⟨_, independentAt_blind hm hm' hp hp' huv ?_ h⟩
    simpa [factor] using hr
  · refine ⟨_, independentAt_flags hm hm' hp hp' huv ?_ h⟩
    simpa [factor] using hr

/-- Smallest side passing the integer sizing test for this ratio. -/
def design (f : Bool) (u v w k : ℕ) (huv : u < v) : ℕ :=
  if f then Flags.sideFor u v w k huv else sideFor u v w k huv

theorem design_sufficient (f : Bool) (huv : u < v) (w k : ℕ) :
    Sufficient f u v w k (design f u v w k huv) := by
  cases f
  · exact sideFor_fits huv w k
  · exact Flags.sideFor_fits huv w k

theorem design_bound (f : Bool) (huv : u < v) (T m k : ℕ) {b : ℕ}
    (hb : 1 ≤ b) (hbits : u * 2 ^ b ≤ v) :
    b * design f u v (windows T m) k huv ≤
      stride f * (demand T m k + Nat.clog 2 (demand T m k + 1) + b) := by
  let w := windows T m
  let n := demand T m k
  let s := n + Nat.clog 2 (n + 1)
  let d := max 1 ((s - 2 + b - 1) / b)
  have hd : 1 ≤ d := le_max_left _ _
  have he : b * d ≤ s + b := by
    unfold d
    rcases le_total ((s - 2 + b - 1) / b) 1 with h | h
    · rw [max_eq_left h, mul_one]
      omega
    · rw [max_eq_right h, mul_comm]
      exact (Nat.div_mul_le_self _ _).trans (by omega)
  have hc : design f u v w k huv ≤ stride f * d := by
    have hside : sideBound w k b = max 2 (4 * d - 3) := rfl
    cases f
    · refine (sideFor_le_sideBound huv w k hb hbits).trans ?_
      rw [hside]
      change _ ≤ 4 * d
      omega
    · refine (Flags.sideFor_le_sideBound huv w k hb hbits).trans ?_
      rw [hside]
      change _ ≤ 2 * d
      omega
  refine (Nat.mul_le_mul_left b hc).trans ?_
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ he

/-- Explicit, computable side for `m p ≤ 2⁻ʳ`. Below the certified
regime it returns the fallback size two with no reliability claim. -/
def sized (f : Bool) (T m k r : ℕ) : ℕ :=
  if hv : factor f < 2 ^ r then design f (factor f) (2 ^ r) (windows T m) k hv else 2

private theorem factor_lt (hr : loss f < r) : factor f < 2 ^ r :=
  lt_of_le_of_lt (by cases f <;> decide : factor f ≤ 2 ^ loss f)
    (Nat.pow_lt_pow_right (by decide) hr)

/-- Feasibility of the computable design. -/
theorem sized_works (hm : m = min ℓ T) (hm' : 1 ≤ m)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : loss f < r) (hi : (m : ℝ) * p ≤ 1 / 2 ^ r) (k : ℕ) :
    Feasible T ℓ f p k (sized f T m k r) := by
  rw [sized, dite_eq_left (factor_lt hr)]
  apply (design_sufficient _ _ _ _).feasible hm hm' hp hp'
  · exact factor_lt hr
  · push_cast
    rw [mul_assoc]
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hi
      (Nat.cast_nonneg (α := ℝ) (factor f))

theorem sized_bound (hr : loss f < r) (T m k : ℕ) :
    (r - loss f) * sized f T m k r ≤
      stride f * (demand T m k + Nat.clog 2 (demand T m k + 1) + (r - loss f)) := by
  rw [sized, dite_eq_left (factor_lt hr)]
  refine design_bound f (factor_lt hr) T m k (by omega) ?_
  calc
    _ ≤ 2 ^ loss f * 2 ^ (r - loss f) :=
      Nat.mul_le_mul_right _ (by cases f <;> decide)
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le hr.le]

/-- **Finite resource bounds with matching leading constants.**
Both the optimum and the computable side satisfy the two inequalities.
Rounding costs less than one exponent step in the lower bound. -/
theorem optimum_bounds (hm : m = min ℓ T) (hm' : 2 ≤ m)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hk : 2 ≤ k) (hr : loss f < r)
    (lo : 1 / 2 ^ (r + 1) ≤ (m : ℝ) * p) (hi : (m : ℝ) * p ≤ 1 / 2 ^ r) :
    let O := optimum T ℓ f p k
    let D := sized f T m k r
    let n := demand T m k
    Feasible T ℓ f p k O ∧ O ≤ D ∧
      n ≤ (r + 3) * exponent f O + 2 ∧
      (r - loss f) * D ≤ stride f * (n + Nat.clog 2 (n + 1) + (r - loss f)) := by
  obtain ⟨hc, hw⟩ := (sized_works hm (by omega) hp hp' hr hi k).optimal
  refine ⟨hc, hw, ?_, sized_bound hr T m k⟩
  exact hc.choose_spec.bits_le hp hp' hk hm' (by omega) (by omega) lo

end Toric.Extraction.Leakage
