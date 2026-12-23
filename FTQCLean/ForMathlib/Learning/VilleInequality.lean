/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.Freedman

/-!
# Ville's maximal inequality

In the game-tree model of `FTQCLean.ForMathlib.Learning.EXP3`, a history `x` (most recent symbol
first) passes through the prefixes `x, x.tail, …, []`. `Ever Q x` says that some prefix of `x`
satisfies `Q`.

* `ev_le_of_super`: a supermartingale `Y` has `E Y_n ≤ Y_0`;
* `ville` (**Ville's inequality**, 1939): if `Z ≥ 0` is a supermartingale and `c > 0`, then
  `P(∃ k ≤ n, Z_k ≥ c) ≤ Z_0 / c`;
* `freedman_uniform`: **time-uniform Freedman inequality**: for `t, v > 0`,
  `P(∃ k ≤ n, M_k ≥ t ∧ V_k ≤ v) ≤ exp(-t² / (2 (v + b t / 3)))`, uniformly in the horizon `n`;
* `azuma_maximal`: **maximal Azuma–Hoeffding**:
  `P(max_{k ≤ n} M_k ≥ t) ≤ exp(-t² / (2 ∑_{k < n} c(k)²))`.

Ville's inequality is the basis of anytime-valid (sequential) testing with e-processes.

## References
* J. Ville, *Étude critique de la notion de collectif*, Gauthier-Villars (1939).
-/

open Finset Real Bandit

namespace Ville

variable {K : Type*} [Fintype K] {P : List K → K → ℝ}

/-- Some prefix of the history satisfies `Q`. -/
def Ever (Q : List K → Prop) : List K → Prop
  | [] => Q []
  | a :: h => Q (a :: h) ∨ Ever Q h

/-- **Supermartingales decrease in expectation**. -/
theorem ev_le_of_super (hπ0 : ∀ h a, 0 ≤ P h a) {Y : List K → ℝ}
    (hY : ∀ h, ∑ a, P h a * Y (a :: h) ≤ Y h) : ∀ n h, ev P n Y h ≤ Y h
  | 0, _ => le_rfl
  | n + 1, h => (sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (ev_le_of_super hπ0 hY n (a :: h)) (hπ0 h a)).trans (hY h)

omit [Fintype K] in
theorem ever_of_mem {Q : List K → Prop} {h : List K} (hh : Q h) : Ever Q h := by
  cases h with
  | nil => exact hh
  | cons a h => exact Or.inl hh

open Classical in
/-- **Ville's inequality**: a nonnegative supermartingale ever reaches the region `Q ⊆ {Z ≥ c}`
with probability at most `Z_0 / c`. -/
theorem ville (hπ0 : ∀ h a, 0 ≤ P h a) (hπ1 : ∀ h, ∑ a, P h a = 1) {Z : List K → ℝ}
    (hZ0 : ∀ h, 0 ≤ Z h) (hZ : ∀ h, ∑ a, P h a * Z (a :: h) ≤ Z h) {c : ℝ} (hc : 0 < c)
    {Q : List K → Prop} (hQ : ∀ h, Q h → c ≤ Z h) (n : ℕ) :
    ev P n (fun x => if Ever Q x then 1 else 0) [] ≤ Z [] / c := by
  set Y : List K → ℝ := fun x => if Ever Q x then 1 else Z x / c
  have hone : ∀ x, Q x → 1 ≤ Z x / c := fun x hx => by
    rw [le_div_iff₀ hc, one_mul]; exact hQ x hx
  have hsuper : ∀ h, ∑ a, P h a * Y (a :: h) ≤ Y h := by
    intro h
    by_cases hh : Ever Q h
    · have : ∀ a, Y (a :: h) = 1 := fun a => by simp only [Y, Ever, hh, or_true, ite_true]
      simp only [this, mul_one, hπ1]
      simp only [Y, hh, ite_true, le_refl]
    · have hle : ∀ a, Y (a :: h) ≤ Z (a :: h) / c := fun a => by
        simp only [Y]
        split_ifs with ha
        · simp only [Ever, hh, or_false] at ha
          exact hone _ ha
        · exact le_rfl
      calc ∑ a, P h a * Y (a :: h) ≤ ∑ a, P h a * (Z (a :: h) / c) :=
            sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hle a) (hπ0 h a)
        _ = (∑ a, P h a * Z (a :: h)) / c := by
            rw [sum_div]; exact sum_congr rfl fun a _ => by ring
        _ ≤ Z h / c := div_le_div_of_nonneg_right (hZ h) hc.le
        _ = Y h := by simp only [Y, hh, ite_false]
  have hpt : ∀ x, (if Ever Q x then (1 : ℝ) else 0) ≤ Y x := fun x => by
    simp only [Y]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (hZ0 x) hc.le
  refine (ev_mono hπ0 hpt n []).trans ((ev_le_of_super hπ0 hsuper n []).trans ?_)
  simp only [Y]
  split_ifs with h0
  · exact hone [] h0
  · exact le_rfl

omit [Fintype K] in
theorem ever_congr {Q Q' : List K → Prop} (n : ℕ) :
    ∀ x : List K, x.length ≤ n → (∀ y, y.length ≤ n → (Q y ↔ Q' y)) → (Ever Q x ↔ Ever Q' x)
  | [], _, h => h [] (Nat.zero_le _)
  | a :: x, hx, h => by
    simp only [Ever]
    rw [h (a :: x) hx, ever_congr n x (by simp at hx; omega) h]

theorem ev_congr {F G : List K → ℝ} :
    ∀ n h, (∀ x : List K, x.length = h.length + n → F x = G x) → ev P n F h = ev P n G h
  | 0, h, hFG => hFG h (by simp)
  | n + 1, h, hFG => sum_congr rfl fun a _ => by
      rw [ev_congr n (a :: h) fun x hx => hFG x (by simp at hx; omega)]

set_option maxHeartbeats 400000 in
-- The exponential supermartingale is unfolded inside the general inequality.
open Classical in
/-- **Time-uniform Freedman inequality**: with probability at least
`1 - exp(-t²/(2(v + bt/3)))`, *no* time `k ≤ n` has `M_k ≥ t` and `V_k ≤ v`. -/
theorem freedman_uniform (hπ0 : ∀ h a, 0 ≤ P h a) (hπ1 : ∀ h, ∑ a, P h a = 1)
    {g : List K → K → ℝ} (hg0 : ∀ h, ∑ a, P h a * g h a = 0) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ h a, |g h a| ≤ b) (n : ℕ) {t v : ℝ} (ht : 0 < t) (hv : 0 < v) :
    ev P n (fun x => if Ever (fun y => t ≤ pathSum g y ∧ Freedman.pathVar P g y ≤ v) x
      then 1 else 0) [] ≤ exp (-t ^ 2 / (2 * (v + b * t / 3))) := by
  set D := v + b * t / 3
  have hD : 0 < D := by positivity
  set l := t / D
  have hl : 0 < l := div_pos ht hD
  have hlb : l * b < 3 := by
    simp only [l]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hD]
    simp only [D]
    nlinarith
  set κ := Freedman.κ b l
  have hκ : 0 ≤ κ := div_nonneg (sq_nonneg _) (by linarith)
  set Z : List K → ℝ := fun x => exp (l * pathSum g x - κ * Freedman.pathVar P g x)
  have hZ : ∀ h, ∑ a, P h a * Z (a :: h) ≤ Z h := fun h =>
    Freedman.supermartingale hπ0 hπ1 hg0 hb hl.le hlb 1 h
  have hc : 0 < exp (l * t - κ * v) := exp_pos _
  have hQ : ∀ y, (t ≤ pathSum g y ∧ Freedman.pathVar P g y ≤ v) → exp (l * t - κ * v) ≤ Z y :=
    fun y hy => exp_le_exp.mpr (by
      nlinarith [mul_le_mul_of_nonneg_left hy.1 hl.le, mul_le_mul_of_nonneg_left hy.2 hκ])
  have hv := ville (Z := Z) (Q := fun y => t ≤ pathSum g y ∧ Freedman.pathVar P g y ≤ v)
    hπ0 hπ1 (fun x => (exp_pos (l * pathSum g x - κ * Freedman.pathVar P g x)).le) hZ hc hQ n
  refine hv.trans (le_of_eq ?_)
  simp only [Z, pathSum, Freedman.pathVar, mul_zero, sub_zero, exp_zero]
  rw [one_div, ← exp_neg]
  congr 1
  have h1 : 1 - l * b / 3 = v / D := by
    simp only [l, D]; field_simp; ring
  simp only [κ, Freedman.κ]
  rw [h1]
  simp only [l]
  field_simp
  ring

set_option maxHeartbeats 400000 in
-- The exponential supermartingale is unfolded inside the general inequality.
open Classical in
/-- **Maximal Azuma–Hoeffding inequality**:
`P(max_{k ≤ n} M_k ≥ t) ≤ exp(-t² / (2 ∑_{k < n} c(k)²))`. -/
theorem azuma_maximal (hπ0 : ∀ h a, 0 ≤ P h a) (hπ1 : ∀ h, ∑ a, P h a = 1)
    {g : List K → K → ℝ} (hg0 : ∀ h, ∑ a, P h a * g h a = 0) {c : ℕ → ℝ}
    (hc : ∀ h a, |g h a| ≤ c h.length) (n : ℕ) (hS : 0 < ∑ k ∈ range n, c k ^ 2)
    {t : ℝ} (ht : 0 ≤ t) :
    ev P n (fun x => if Ever (fun y => t ≤ pathSum g y) x then 1 else 0) [] ≤
      exp (-t ^ 2 / (2 * ∑ k ∈ range n, c k ^ 2)) := by
  set S := ∑ k ∈ range n, c k ^ 2
  set l := t / S
  have hl : 0 ≤ l := div_nonneg ht hS.le
  set Z : List K → ℝ := fun x =>
    exp (l * pathSum g x - l ^ 2 * (∑ k ∈ range x.length, c k ^ 2) / 2)
  have hZ : ∀ h, ∑ a, P h a * Z (a :: h) ≤ Z h := by
    intro h
    have hstep := BoundedDifferences.sum_exp_le (hπ0 h) (hπ1 h) (hg0 h) (hc h) l
    calc ∑ a, P h a * Z (a :: h)
        = Z h * exp (-(l ^ 2 * c h.length ^ 2 / 2)) * ∑ a, P h a * exp (l * g h a) := by
          rw [mul_sum]
          refine sum_congr rfl fun a _ => ?_
          simp only [Z, pathSum, List.length_cons, sum_range_succ]
          have e : l * (pathSum g h + g h a) -
              l ^ 2 * (∑ k ∈ range h.length, c k ^ 2 + c h.length ^ 2) / 2 =
              (l * pathSum g h - l ^ 2 * (∑ k ∈ range h.length, c k ^ 2) / 2) +
                (-(l ^ 2 * c h.length ^ 2 / 2)) + l * g h a := by ring
          rw [e, exp_add, exp_add]
          ring
      _ ≤ Z h * exp (-(l ^ 2 * c h.length ^ 2 / 2)) * exp (l ^ 2 * c h.length ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = Z h := by rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
  set Q : List K → Prop := fun y => t ≤ pathSum g y ∧ y.length ≤ n
  have hcpos : 0 < exp (l * t - l ^ 2 * S / 2) := exp_pos _
  have hQ : ∀ y, Q y → exp (l * t - l ^ 2 * S / 2) ≤ Z y := fun y hy => by
    refine exp_le_exp.mpr ?_
    have hmono : ∑ k ∈ range y.length, c k ^ 2 ≤ S :=
      sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hy.2) fun k _ _ => sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hy.1 hl, mul_le_mul_of_nonneg_left hmono (sq_nonneg l)]
  have hv := ville (Z := Z) (Q := Q) hπ0 hπ1
    (fun x => (exp_pos (l * pathSum g x - l ^ 2 * (∑ k ∈ range x.length, c k ^ 2) / 2)).le)
    hZ hcpos hQ n
  rw [ev_congr n [] fun x hx => by
    simp only [List.length_nil, zero_add] at hx
    rw [ever_congr n x hx.le fun y hy => (and_iff_left hy).symm]]
  refine hv.trans (le_of_eq ?_)
  simp only [Z, pathSum, List.length_nil, range_zero, sum_empty, mul_zero, zero_div, sub_zero,
    exp_zero]
  rw [one_div, ← exp_neg]
  congr 1
  simp only [l]
  field_simp
  ring

end Ville
