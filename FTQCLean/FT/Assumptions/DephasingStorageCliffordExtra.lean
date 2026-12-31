/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.DephasingStorageClifford
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import FTQCLean.Binary.F2

/-!
# Unconditional Clifford dephasing bounds, Fourier analysis, and R2 refutation

This module extends `FTQCLean.FT.Assumptions.DephasingStorageClifford` with the remaining
classical and algebraic theorems of `docs/new-results/bgh-log-clifford.tex` (on Ben-Or,
Gottesman and Hassidim, arXiv:1301.1995, Section 7):

* **Lemma `lem:func`(i),(ii)**: `leCam_le_tv` (`β ≤ δ`), `tv_sq_le_leCam` (`δ² ≤ β`), and
  general convolution data processing (`lam_conv_ge`, `leCam_conv_le_left`).
* **Theorem `thm:frame`(d) (algebraic core)**: `exists_logical_in_image_commMatrix` — for any
  commuting binary stabilizer generators on a reference qubit plus `n` code qubits, at least
  one of the three logical shift vectors `t_X, t_Y, t_Z` lies in the column span of the
  dephasing commutation matrix `M`; `exists_logical_damaged_third` gives the pigeonhole
  `T ≤ 3 * T_P` over `T` steps.
* **Theorem `thm:genie` (Genie bound)** & **Proposition `prop:partial`(a)**:
  `tv_runSteps_le_genie` (`δ_t(P_T) ≤ δ_t(P_0) ∏ (1 - 2 μ_{w_τ})`) and
  `leCam_stepNoise_decrement_ge` (`β - β' ≥ 2 μ_w β`).
* **Theorem `thm:fourier` (Fourier bound for all `ε < 1/2`)** & **Proposition `prop:partial`(c)**:
  Walsh–Hadamard analysis on `Fin r → ZMod 2`, giving
  `tv_runSteps_le_fourier` (`δ_t(P_T) ≤ 2^((r - 1)/2) (1 - 2 p)^T_P`),
  `clifford_storage_time_le_fourier` and `clifford_storage_time_le_linear` (valid for every
  `ε < 1 / 2`), and `leCam_stepNoise_le_of_uniform_sym` (`β' ≤ (1 - 2 p)^2 β` when the
  symmetrized frame is uniform).
* **Example `ex:mix` (R2 refutation of the per-step `Λ` conjecture)**:
  `perStep_lam_conjecture_false` constructs the explicit mixture `a U_W + (1 - a) δ_{e₃}` on
  `Fin 4 → ZMod 2` (`w = 3`) violating `ΔΛ ≥ c p exp (-C e / p) (1 - 2 Λ)` for every `c > 0`
  and `C ≥ 0`.
-/

open Finset Real

namespace DephasingStorageClifford

private lemma sum_zmod2 (f : ZMod 2 → ℝ) : ∑ x : ZMod 2, f x = f 0 + f 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]

private lemma prod_le_one_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h0' : ∀ i ∈ s, 0 ≤ f i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have h1' : ∀ i ∈ s, f i ≤ 1 := fun i hi => h1 i (Finset.mem_insert_of_mem hi)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hp0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg h0'
    have hp1 : ∏ i ∈ s, f i ≤ 1 := ih h0' h1'
    nlinarith

/-! ### Completing Lemma `lem:func`(i) and (ii) -/

section FuncComplete

variable {V : Type*} [AddCommGroup V] [Fintype V]

/-- `leCam t P ≤ tv t P` (Lemma `lem:func`(i) of `docs/new-results/bgh-log-clifford.tex`). -/
theorem leCam_le_tv (t : V) {P : V → ℝ} (hP : ∀ y, 0 ≤ P y) : leCam t P ≤ tv t P := by
  unfold leCam tv
  gcongr with y _
  have hab : |P y - P (y + t)| ≤ P y + P (y + t) := by
    rw [abs_le]; constructor <;> linarith [hP y, hP (y + t)]
  rcases (add_nonneg (hP y) (hP (y + t))).eq_or_lt with h | h
  · have h1 : P y = 0 := by linarith [hP y, hP (y + t)]
    have h2 : P (y + t) = 0 := by linarith [hP y, hP (y + t)]
    simp [h1, h2]
  · rw [div_le_iff₀ h]
    calc (P y - P (y + t)) ^ 2 = |P y - P (y + t)| * |P y - P (y + t)| := by
          rw [← sq, sq_abs]
      _ ≤ |P y - P (y + t)| * (P y + P (y + t)) :=
          mul_le_mul_of_nonneg_left hab (abs_nonneg _)

/-- `tv t P ^ 2 ≤ leCam t P` (Lemma `lem:func`(i) of `docs/new-results/bgh-log-clifford.tex`). -/
theorem tv_sq_le_leCam (t : V) {P : V → ℝ} (hP : ∀ y, 0 ≤ P y) (hsum : ∑ y, P y = 1) :
    tv t P ^ 2 ≤ leCam t P := by
  have hab : ∀ y ∈ (Finset.univ : Finset V), |(|P y - P (y + t)|)| ≤ P y + P (y + t) := by
    intro y _
    rw [abs_abs, abs_le]
    constructor <;> linarith [hP y, hP (y + t)]
  have hcs := Finset.sq_sum_div_le_sum_sq_div_of_abs_le (Finset.univ : Finset V)
    (fun y => |P y - P (y + t)|) (fun y => P y + P (y + t)) hab
  have hden : ∑ y : V, (P y + P (y + t)) = 2 := by
    rw [Finset.sum_add_distrib, sum_shift P t, hsum]; ring
  rw [hden] at hcs
  simp only [sq_abs] at hcs
  unfold tv leCam
  nlinarith

/-- General convolution data processing for `lam`: adding any independent frame `Q` cannot
lower the Bayes error (Lemma `lem:func`(ii)). -/
theorem lam_conv_ge (t : V) (P : V → ℝ) {Q : V → ℝ} (hQ : ∀ x, 0 ≤ Q x)
    (hQsum : ∑ x, Q x = 1) : lam t P ≤ lam t (conv P Q) := by
  unfold lam conv
  have hpt : ∀ y : V,
      ∑ x : V, Q x * min (P (y - x)) (P (y - x + t)) ≤
        min (∑ x : V, P x * Q (y - x)) (∑ x : V, P x * Q (y + t - x)) := by
    intro y
    have h1 : ∑ x : V, P x * Q (y - x) = ∑ x : V, Q x * P (y - x) := by
      rw [← Fintype.sum_equiv (Equiv.subLeft y) (fun x => Q x * P (y - x))
        (fun x => P x * Q (y - x))]
      intro x; simp [mul_comm]
    have h2 : ∑ x : V, P x * Q (y + t - x) = ∑ x : V, Q x * P (y - x + t) := by
      rw [← Fintype.sum_equiv (Equiv.subLeft (y + t)) (fun x => Q x * P (y - x + t))
        (fun x => P x * Q (y + t - x))]
      intro x
      simp only [Equiv.subLeft_apply, sub_sub_cancel]
      rw [mul_comm]; congr 2; abel
    rw [h1, h2]
    refine le_min ?_ ?_
    · exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (hQ x)
    · exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (hQ x)
  have hsum := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hpt y
  rw [Finset.sum_comm] at hsum
  have hinner : ∀ x : V,
      ∑ y : V, Q x * min (P (y - x)) (P (y - x + t)) =
        Q x * ∑ y : V, min (P y) (P (y + t)) := by
    intro x
    rw [← Finset.mul_sum, sum_sub_shift (fun z => min (P z) (P (z + t))) x]
  simp only [hinner, ← Finset.sum_mul, hQsum, one_mul] at hsum
  linarith

/-- General convolution data processing for `leCam`: adding any independent frame `Q` cannot
raise `leCam` (Lemma `lem:func`(ii)). -/
theorem leCam_conv_le_left {t : V} (ht : t + t = 0) {P Q : V → ℝ}
    (hP : ∀ y, 0 ≤ P y) (hQ : ∀ x, 0 ≤ Q x) (hQsum : ∑ x, Q x = 1) :
    leCam t (conv P Q) ≤ leCam t P := by
  have hle1 : leCam t Q ≤ 1 := by
    have h0 := two_lam_le_one_sub_leCam (t := t) hQ hQsum
    have hlam0 : 0 ≤ lam t Q := by
      unfold lam
      have : 0 ≤ ∑ y, min (Q y) (Q (y + t)) :=
        Finset.sum_nonneg fun y _ => le_min (hQ y) (hQ (y + t))
      linarith
    linarith
  have hP0 : 0 ≤ leCam t P := by
    unfold leCam
    have : 0 ≤ ∑ y, (P y - P (y + t)) ^ 2 / (P y + P (y + t)) :=
      Finset.sum_nonneg fun y _ => div_nonneg (sq_nonneg _) (add_nonneg (hP y) (hP (y + t)))
    linarith
  calc leCam t (conv P Q) ≤ leCam t P * leCam t Q := leCam_conv_le ht hP hQ
    _ ≤ leCam t P * 1 := mul_le_mul_of_nonneg_left hle1 hP0
    _ = leCam t P := mul_one _

/-- Data processing of `lam` under any additive group homomorphism `φ : U →+ V` mapping `s` to
`t`: pushing a frame distribution forward through `φ` cannot decrease its Bayes error. -/
theorem lam_pushforward_ge {U : Type*} [AddCommGroup U] [Fintype U] [DecidableEq V]
    (φ : U →+ V) (s : U) {P : U → ℝ} :
    lam s P ≤ lam (φ s) (fun y => ∑ u with φ u = y, P u) := by
  unfold lam
  have hpt : ∀ y : V,
      ∑ u with φ u = y, min (P u) (P (u + s)) ≤
        min (∑ u with φ u = y, P u) (∑ u with φ u = y + φ s, P u) := by
    intro y
    refine le_min ?_ ?_
    · exact Finset.sum_le_sum fun u _ => min_le_left _ _
    · have hshift :
          ∑ u with φ u = y + φ s, P u = ∑ u with φ u = y, P (u + s) := by
        refine Finset.sum_nbij' (fun u => u - s) (fun u => u + s) ?_ ?_ ?_ ?_ ?_
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          rw [map_sub, hu, add_sub_cancel_right]
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          rw [map_add, hu]
        · intro u _; abel
        · intro u _; abel
        · intro u _; congr 1; abel
      rw [hshift]
      exact Finset.sum_le_sum fun u _ => min_le_right _ _
  have hsum := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hpt y
  have hpart : ∑ y : V, ∑ u with φ u = y, min (P u) (P (u + s)) =
      ∑ u : U, min (P u) (P (u + s)) := by
    rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
  rw [hpart] at hsum
  linarith

end FuncComplete

/-! ### Multi-column noise layers and the Genie bound (Theorem `thm:genie`) -/

section Genie

variable {V : Type*} [AddCommGroup V]

/-- Delta distribution at `0 : V`. -/
def deltaZero [DecidableEq V] : V → ℝ := fun y => if y = 0 then 1 else 0

lemma deltaZero_nonneg [DecidableEq V] (y : V) : 0 ≤ deltaZero y := by
  unfold deltaZero; split_ifs <;> norm_num

lemma sum_deltaZero [Fintype V] [DecidableEq V] : ∑ y : V, deltaZero y = 1 := by
  simp [deltaZero]

lemma conv_deltaZero [Fintype V] [DecidableEq V] (P : V → ℝ) : conv P deltaZero = P := by
  funext y
  unfold conv deltaZero
  simp [sub_eq_zero]

lemma conv_comm [Fintype V] (P Q : V → ℝ) : conv P Q = conv Q P := by
  funext y
  unfold conv
  rw [← Fintype.sum_equiv (Equiv.subLeft y) (fun x => Q x * P (y - x))
    (fun x => P x * Q (y - x))]
  intro x; simp [mul_comm]

lemma conv_assoc [Fintype V] (P Q R : V → ℝ) : conv (conv P Q) R = conv P (conv Q R) := by
  funext y
  unfold conv
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Fintype.sum_equiv (Equiv.addLeft a) (fun b => P a * (Q b * R (y - a - b)))
    (fun x => P a * Q (x - a) * R (y - x))]
  intro b
  change P a * (Q b * R (y - a - b)) = P a * Q (a + b - a) * R (y - (a + b))
  rw [add_sub_cancel_left, mul_assoc]
  congr 3; abel

lemma conv_nonneg [Fintype V] {P Q : V → ℝ} (hP : ∀ y, 0 ≤ P y)
    (hQ : ∀ y, 0 ≤ Q y) (y : V) : 0 ≤ conv P Q y :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hP x) (hQ (y - x))

lemma sum_conv [Fintype V] (P Q : V → ℝ) : ∑ y, conv P Q y = (∑ x, P x) * (∑ z, Q z) := by
  unfold conv
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum, sum_sub_shift Q x]

/-- Two-point law `(1 - p) δ₀ + p δ_c`. -/
def twoPoint [DecidableEq V] (p : ℝ) (c : V) : V → ℝ :=
  fun y => (if y = 0 then 1 - p else 0) + (if y = c then p else 0)

lemma colNoise_comm (p : ℝ) (c₁ c₂ : V) (P : V → ℝ) :
    colNoise p c₁ (colNoise p c₂ P) = colNoise p c₂ (colNoise p c₁ P) := by
  funext y
  unfold colNoise
  rw [show y + c₁ + c₂ = y + c₂ + c₁ by abel]
  ring

lemma colNoise_eq_conv [Fintype V] [DecidableEq V] (h2 : ∀ x : V, x + x = 0)
    (p : ℝ) (c : V) (P : V → ℝ) : colNoise p c P = conv P (twoPoint p c) := by
  funext y
  unfold colNoise conv twoPoint
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
  have h1 : (∑ x : V, if y - x = 0 then P x * (1 - p) else 0) = (1 - p) * P y := by
    have : ∀ x : V, (y - x = 0) ↔ (x = y) := fun x => by
      rw [sub_eq_zero, eq_comm]
    simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_comm]
  have h2' : (∑ x : V, if y - x = c then P x * p else 0) = p * P (y + c) := by
    have : ∀ x : V, (y - x = c) ↔ (x = y + c) := fun x => by
      constructor
      · intro h
        calc x = y - c := by rw [← h]; abel
          _ = y + c := by
            have : -c = c := neg_eq_of_add_eq_zero_right (h2 c)
            rw [sub_eq_add_neg, this]
      · intro h
        rw [h]
        have : -c = c := neg_eq_of_add_eq_zero_right (h2 c)
        calc y - (y + c) = -c := by abel
          _ = c := this
    simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_comm]
  rw [h1, h2']

/-- Applying a list of independent Bernoulli(`p`) column noise steps to `P`. -/
def listNoise (p : ℝ) : List V → (V → ℝ) → (V → ℝ)
  | [], P => P
  | c :: cs, P => listNoise p cs (colNoise p c P)

lemma listNoise_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (cs : List V) {P : V → ℝ}
    (hP : ∀ y, 0 ≤ P y) (y : V) : 0 ≤ listNoise p cs P y := by
  induction cs generalizing P with
  | nil => exact hP y
  | cons c cs ih => exact ih (colNoise_nonneg hp0 hp1 hP c)

lemma sum_listNoise [Fintype V] (p : ℝ) (cs : List V) (P : V → ℝ) :
    ∑ y, listNoise p cs P y = ∑ y, P y := by
  induction cs generalizing P with
  | nil => rfl
  | cons c cs ih => rw [listNoise, ih, sum_colNoise]

lemma listNoise_append (p : ℝ) (l₁ l₂ : List V) (P : V → ℝ) :
    listNoise p (l₁ ++ l₂) P = listNoise p l₂ (listNoise p l₁ P) := by
  induction l₁ generalizing P with
  | nil => rfl
  | cons c cs ih => exact ih (colNoise p c P)

lemma listNoise_perm (p : ℝ) {l₁ l₂ : List V} (h : l₁.Perm l₂) (P : V → ℝ) :
    listNoise p l₁ P = listNoise p l₂ P := by
  induction h generalizing P with
  | nil => rfl
  | cons x _ ih => exact ih (colNoise p x P)
  | swap x y l => simp only [listNoise, colNoise_comm]
  | trans _ _ ih₁ ih₂ => exact (ih₁ P).trans (ih₂ P)

lemma listNoise_conv [Fintype V] (h2 : ∀ x : V, x + x = 0)
    (p : ℝ) (cs : List V) (P Q : V → ℝ) :
    listNoise p cs (conv P Q) = conv P (listNoise p cs Q) := by
  classical
  induction cs generalizing Q with
  | nil => rfl
  | cons c cs ih =>
    simp only [listNoise]
    rw [colNoise_eq_conv h2, conv_assoc, ← colNoise_eq_conv h2, ih]

/-- Applying one noise layer of `n` independent Bernoulli(`p`) columns `M : Fin n → V`. -/
def stepNoise (p : ℝ) {n : ℕ} (M : Fin n → V) (P : V → ℝ) : V → ℝ :=
  listNoise p (List.ofFn M) P

/-- The law of `∑ j, F j • M j` for i.i.d. Bernoulli(`p`) bits `F : Fin n → ZMod 2`. -/
def layerLaw [DecidableEq V] (p : ℝ) {n : ℕ} (M : Fin n → V) : V → ℝ :=
  stepNoise p M deltaZero

lemma stepNoise_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n : ℕ} (M : Fin n → V)
    {P : V → ℝ} (hP : ∀ y, 0 ≤ P y) (y : V) : 0 ≤ stepNoise p M P y :=
  listNoise_nonneg hp0 hp1 _ hP y

lemma sum_stepNoise [Fintype V] (p : ℝ) {n : ℕ} (M : Fin n → V) (P : V → ℝ) :
    ∑ y, stepNoise p M P y = ∑ y, P y :=
  sum_listNoise p _ P

lemma stepNoise_eq_conv [Fintype V] [DecidableEq V] (h2 : ∀ x : V, x + x = 0) (p : ℝ) {n : ℕ}
    (M : Fin n → V) (P : V → ℝ) : stepNoise p M P = conv P (layerLaw p M) := by
  unfold stepNoise layerLaw stepNoise
  have h := listNoise_conv h2 p (List.ofFn M) P deltaZero
  rwa [conv_deltaZero] at h

/-- Running `T` noise layers `M 0, ..., M (T - 1)` starting from `P₀`. -/
def runSteps (p : ℝ) {n : ℕ} :
    (T : ℕ) → (Fin T → Fin n → V) → (V → ℝ) → (V → ℝ)
  | 0, _, P₀ => P₀
  | T + 1, M, P₀ =>
    stepNoise p (M (Fin.last T)) (runSteps p T (fun τ => M τ.castSucc) P₀)

lemma runSteps_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n T : ℕ}
    (M : Fin T → Fin n → V) {P₀ : V → ℝ} (hP : ∀ y, 0 ≤ P₀ y) :
    ∀ y, 0 ≤ runSteps p T M P₀ y := by
  induction T with
  | zero => exact hP
  | succ T ih => exact fun y => stepNoise_nonneg hp0 hp1 _ (ih _) y

lemma sum_runSteps [Fintype V] (p : ℝ) {n T : ℕ} (M : Fin T → Fin n → V)
    (P₀ : V → ℝ) : ∑ y, runSteps p T M P₀ y = ∑ y, P₀ y := by
  induction T with
  | zero => rfl
  | succ T ih => rw [runSteps, sum_stepNoise, ih]

/-- Product Bernoulli(`p`) distribution on `Fin w → ZMod 2`. -/
def piBern (p : ℝ) (w : ℕ) (h : Fin w → ZMod 2) : ℝ :=
  ∏ i : Fin w, if h i = 0 then 1 - p else p

lemma piBern_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (w : ℕ) (h : Fin w → ZMod 2) :
    0 ≤ piBern p w h :=
  Finset.prod_nonneg fun i _ => by split_ifs <;> linarith

lemma sum_piBern (p : ℝ) (w : ℕ) : ∑ h : Fin w → ZMod 2, piBern p w h = 1 := by
  unfold piBern
  rw [← Fintype.prod_sum (fun (_ : Fin w) (x : ZMod 2) => if x = 0 then 1 - p else p)]
  simp only [sum_zmod2, ↓reduceIte, one_ne_zero]
  norm_num

/-- The `w`-bit genie error `μ_w = Λ_{1_w}(Bern(p)^⊗w)`
(`docs/new-results/bgh-log-clifford.tex`). -/
noncomputable def mu (p : ℝ) (w : ℕ) : ℝ :=
  lam (fun _ : Fin w => (1 : ZMod 2)) (piBern p w)

/-- Explicit value `μ₁ = p` for `0 ≤ p ≤ 1 / 2`. -/
theorem mu_one {p : ℝ} (hp1 : p ≤ 1 / 2) : mu p 1 = p := by
  unfold mu lam piBern
  have hcard : ∀ f : (Fin 1 → ZMod 2) → ℝ,
      ∑ h : Fin 1 → ZMod 2, f h = f (fun _ => 0) + f (fun _ => 1) := by
    intro f
    let e : ZMod 2 ≃ (Fin 1 → ZMod 2) :=
      { toFun := fun b _ => b
        invFun := fun g => g 0
        left_inv := fun _ => rfl
        right_inv := fun g => funext fun i => by fin_cases i; rfl }
    rw [← Fintype.sum_equiv e (fun b => f (e b)) f (fun _ => rfl), sum_zmod2]
    rfl
  rw [hcard]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, Pi.add_apply,
    zero_add, h11, ↓reduceIte, one_ne_zero]
  rw [min_eq_right (by linarith), min_eq_left (by linarith)]
  ring

/-- Explicit value `μ₃ = 3 p² - 2 p³` for `0 ≤ p ≤ 1 / 2` (used in Example `ex:mix`). -/
theorem mu_three {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    mu p 3 = 3 * p ^ 2 - 2 * p ^ 3 := by
  unfold mu lam piBern
  have h1p : p ≤ 1 - p := by linarith
  have h01 : 0 ≤ 1 - p := by linarith
  have hp2 : p ^ 2 * (1 - p) ≤ (1 - p) ^ 2 * p := by nlinarith [mul_nonneg hp0 h01]
  have hp3 : p ^ 3 ≤ (1 - p) ^ 3 := by nlinarith [sq_nonneg p, sq_nonneg (1 - p)]
  let e : (ZMod 2 × ZMod 2 × ZMod 2) ≃ (Fin 3 → ZMod 2) :=
    { toFun := fun ⟨a, b, c⟩ => ![a, b, c]
      invFun := fun h => (h 0, h 1, h 2)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun h => by funext i; fin_cases i <;> rfl }
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
  simp only [Fintype.sum_prod_type, sum_zmod2, Fin.prod_univ_three, e,
    Equiv.coe_fn_mk, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h01' : (0 : ZMod 2) + 1 = 1 := by decide
  have h11' : (1 : ZMod 2) + 1 = 0 := by decide
  simp only [h01', h11', ↓reduceIte, one_ne_zero]
  have m1 : min ((1 - p) * (1 - p) * (1 - p)) (p * p * p) = p ^ 3 := by
    rw [min_eq_right (by nlinarith)]; ring
  have m2 : min ((1 - p) * (1 - p) * p) (p * p * (1 - p)) = p ^ 2 * (1 - p) := by
    rw [min_eq_right (by nlinarith)]; ring
  have m3 : min ((1 - p) * p * (1 - p)) (p * (1 - p) * p) = p ^ 2 * (1 - p) := by
    rw [min_eq_right (by nlinarith)]; ring
  have m4 : min ((1 - p) * p * p) (p * (1 - p) * (1 - p)) = p ^ 2 * (1 - p) := by
    rw [min_eq_left (by nlinarith)]; ring
  have m5 : min (p * (1 - p) * (1 - p)) ((1 - p) * p * p) = p ^ 2 * (1 - p) := by
    rw [min_eq_right (by nlinarith)]; ring
  have m6 : min (p * (1 - p) * p) ((1 - p) * p * (1 - p)) = p ^ 2 * (1 - p) := by
    rw [min_eq_left (by nlinarith)]; ring
  have m7 : min (p * p * (1 - p)) ((1 - p) * (1 - p) * p) = p ^ 2 * (1 - p) := by
    rw [min_eq_left (by nlinarith)]; ring
  have m8 : min (p * p * p) ((1 - p) * (1 - p) * (1 - p)) = p ^ 3 := by
    rw [min_eq_left (by nlinarith)]; ring
  rw [m1, m2, m3, m4, m5, m6, m7, m8]
  ring

/-- Additive map from binary noise vectors `Fin n → ZMod 2` to `V` via columns `M`. -/
def colMap (h2 : ∀ x : V, x + x = 0) {n : ℕ} (M : Fin n → V) : (Fin n → ZMod 2) →+ V where
  toFun f := ∑ j : Fin n, if f j = 0 then 0 else M j
  map_zero' := by simp
  map_add' f g := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases F2.eq_zero_or_eq_one (f j) with hf | hf <;> rcases F2.eq_zero_or_eq_one (g j) with hg |
      hg
    · simp [hf, hg]
    · simp [hf, hg]
    · simp [hf, hg]
    · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      simp [hf, hg, h11, h2]

/-- The layer law `layerLaw p M` is the exact pushforward of `piBern p n` along `colMap h2 M`. -/
theorem layerLaw_eq_pushforward [Finite V] [DecidableEq V] (h2 : ∀ x : V, x + x = 0) (p : ℝ)
    {n : ℕ} (M : Fin n → V) (y : V) :
    layerLaw p M y = ∑ f : Fin n → ZMod 2 with colMap h2 M f = y, piBern p n f := by
  cases nonempty_fintype V
  induction n generalizing y with
  | zero =>
    unfold layerLaw stepNoise listNoise
    simp only [List.ofFn_zero, deltaZero, piBern, Finset.univ_eq_empty, Finset.prod_empty,
      colMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finset.sum_empty]
    by_cases hy : y = 0
    · subst hy; simp
    · have hne : (0 : V) ≠ y := Ne.symm hy
      simp [hy, hne]
  | succ n ih =>
    unfold layerLaw stepNoise
    rw [List.ofFn_succ, listNoise]
    have hcol : colNoise p (M 0) (deltaZero : V → ℝ) = twoPoint p (M 0) := by
      rw [colNoise_eq_conv h2, conv_comm, conv_deltaZero]
    rw [hcol]
    have hcomm : listNoise p (List.ofFn (fun i : Fin n => M i.succ)) (twoPoint p (M 0)) =
        colNoise p (M 0) (layerLaw p (fun i : Fin n => M i.succ)) := by
      have h1 := listNoise_conv h2 p (List.ofFn (fun i : Fin n => M i.succ))
        (twoPoint p (M 0)) deltaZero
      rw [conv_deltaZero] at h1
      rw [h1, conv_comm, ← colNoise_eq_conv h2]
      rfl
    rw [hcomm]
    unfold colNoise
    rw [ih (fun i => M i.succ) y, ih (fun i => M i.succ) (y + M 0)]
    let e : (ZMod 2 × (Fin n → ZMod 2)) ≃ (Fin (n + 1) → ZMod 2) :=
      { toFun := fun ⟨b, g⟩ => Fin.cons b g
        invFun := fun f => (f 0, fun i => f i.succ)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun f => Fin.cons_self_tail f }
    have h0 : ∀ g : Fin n → ZMod 2,
        colMap h2 M (e (0, g)) = colMap h2 (fun i => M i.succ) g := fun g => by
      change (∑ j : Fin (n + 1),
          if (Fin.cons (α := fun _ => ZMod 2) (0 : ZMod 2) g) j = 0 then 0 else M j) =
        ∑ i : Fin n, if g i = 0 then 0 else M i.succ
      rw [Fin.sum_univ_succ]; simp
    have h1 : ∀ g : Fin n → ZMod 2,
        colMap h2 M (e (1, g)) = M 0 + colMap h2 (fun i => M i.succ) g := fun g => by
      change (∑ j : Fin (n + 1),
          if (Fin.cons (α := fun _ => ZMod 2) (1 : ZMod 2) g) j = 0 then 0 else M j) =
        M 0 + ∑ i : Fin n, if g i = 0 then 0 else M i.succ
      rw [Fin.sum_univ_succ]; simp
    have hp0 : ∀ g : Fin n → ZMod 2,
        piBern p (n + 1) (e (0, g)) = (1 - p) * piBern p n g := fun g => by
      change (∏ j : Fin (n + 1),
          if (Fin.cons (α := fun _ => ZMod 2) (0 : ZMod 2) g) j = 0 then 1 - p else p) =
        (1 - p) * ∏ i : Fin n, if g i = 0 then 1 - p else p
      rw [Fin.prod_univ_succ]; simp
    have hp1 : ∀ g : Fin n → ZMod 2,
        piBern p (n + 1) (e (1, g)) = p * piBern p n g := fun g => by
      change (∏ j : Fin (n + 1),
          if (Fin.cons (α := fun _ => ZMod 2) (1 : ZMod 2) g) j = 0 then 1 - p else p) =
        p * ∏ i : Fin n, if g i = 0 then 1 - p else p
      rw [Fin.prod_univ_succ]; simp
    have hiff : ∀ g : Fin n → ZMod 2,
        (M 0 + colMap h2 (fun i => M i.succ) g = y) ↔
          (colMap h2 (fun i => M i.succ) g = y + M 0) := fun g => by
      constructor
      · intro h
        calc colMap h2 (fun i => M i.succ) g
            = M 0 + (M 0 + colMap h2 (fun i => M i.succ) g) := by
              rw [← add_assoc, h2, zero_add]
          _ = M 0 + y := by rw [h]
          _ = y + M 0 := add_comm _ _
      · intro h
        rw [h]
        calc M 0 + (y + M 0) = y + (M 0 + M 0) := by abel
          _ = y := by rw [h2, add_zero]
    symm
    calc (∑ f : Fin (n + 1) → ZMod 2 with colMap h2 M f = y, piBern p (n + 1) f)
        = ∑ bg : ZMod 2 × (Fin n → ZMod 2) with colMap h2 M (e bg) = y,
            piBern p (n + 1) (e bg) := by
          refine Finset.sum_nbij' (fun f => e.symm f) (fun bg => e bg) ?_ ?_ ?_ ?_ ?_
          · intro f hf
            simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Equiv.apply_symm_apply] at hf ⊢
            exact hf
          · intro bg hbg
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hbg ⊢
            exact hbg
          · intro f _; exact e.apply_symm_apply f
          · intro bg _; exact e.symm_apply_apply bg
          · intro f _; simp
      _ = ∑ bg : ZMod 2 × (Fin n → ZMod 2),
            if colMap h2 M (e bg) = y then piBern p (n + 1) (e bg) else 0 := by
          rw [Finset.sum_filter]
      _ = (∑ g : Fin n → ZMod 2,
            if colMap h2 M (e (0, g)) = y then piBern p (n + 1) (e (0, g)) else 0) +
          (∑ g : Fin n → ZMod 2,
            if colMap h2 M (e (1, g)) = y then piBern p (n + 1) (e (1, g)) else 0) := by
          rw [Fintype.sum_prod_type, sum_zmod2]
      _ = (1 - p) * (∑ g with colMap h2 (fun i => M i.succ) g = y, piBern p n g) +
          p * (∑ g with colMap h2 (fun i => M i.succ) g = y + M 0, piBern p n g) := by
          simp only [h0, h1, hp0, hp1, hiff, ← Finset.sum_filter, ← Finset.mul_sum]

/-- Lower bound on the single-layer Bayes error when a subset `J` of columns of size `w`
sums to `t`: `μ_w ≤ Λ_t(layerLaw p M)`. -/
theorem mu_le_lam_layerLaw [Fintype V] [DecidableEq V] (h2 : ∀ x : V, x + x = 0) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n : ℕ} (M : Fin n → V) (t : V)
    {J : Finset (Fin n)} (hJ : ∑ j ∈ J, M j = t) :
    mu p J.card ≤ lam t (layerLaw p M) := by
  let eJ : Fin J.card ≃ {j : Fin n // j ∈ J} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm
  let M_J : Fin J.card → V := fun i => M (eJ i).val
  let φ : (Fin J.card → ZMod 2) →+ V := colMap h2 M_J
  have hφ1 : φ (fun _ => 1) = t := by
    simp only [φ, colMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, one_ne_zero, ↓reduceIte, M_J]
    rw [Fintype.sum_equiv eJ (fun i => M (eJ i).val) (fun j : {j : Fin n // j ∈ J} => M j.val)
      (fun _ => rfl), Finset.univ_eq_attach, Finset.sum_attach J M]
    exact hJ
  have hpush : mu p J.card ≤ lam t (layerLaw p M_J) := by
    have h := lam_pushforward_ge φ (fun _ => 1) (P := piBern p J.card)
    rw [hφ1] at h
    refine h.trans (le_of_eq ?_)
    congr 1; funext y
    exact (layerLaw_eq_pushforward h2 p M_J y).symm
  -- Split `List.ofFn M` into the columns indexed by `J` and the remaining columns via `Perm`.
  let R : Finset (Fin n) := Finset.univ \ J
  let eR : Fin R.card ≃ {j : Fin n // j ∈ R} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe R)).symm
  let M_R : Fin R.card → V := fun i => M (eR i).val
  have hperm_idx :
      (List.finRange n).Perm
        ((List.ofFn fun i : Fin J.card => (eJ i).val) ++
          (List.ofFn fun i : Fin R.card => (eR i).val)) := by
    have hnodup_L : (List.finRange n).Nodup := List.nodup_finRange n
    have hnodup_J : (List.ofFn fun i : Fin J.card => (eJ i).val).Nodup := by
      rw [List.nodup_ofFn]
      intro i₁ i₂ h
      exact eJ.injective (Subtype.ext h)
    have hnodup_R : (List.ofFn fun i : Fin R.card => (eR i).val).Nodup := by
      rw [List.nodup_ofFn]
      intro i₁ i₂ h
      exact eR.injective (Subtype.ext h)
    have hdisj : List.Disjoint
        (List.ofFn fun i : Fin J.card => (eJ i).val)
        (List.ofFn fun i : Fin R.card => (eR i).val) := by
      intro x hxJ hxR
      rw [List.mem_ofFn] at hxJ hxR
      obtain ⟨i₁, rfl⟩ := hxJ
      obtain ⟨i₂, h2'⟩ := hxR
      have hmemJ : (eJ i₁).val ∈ J := (eJ i₁).property
      have hmemR : (eR i₂).val ∈ R := (eR i₂).property
      rw [h2'] at hmemR
      exact (Finset.mem_sdiff.mp hmemR).2 hmemJ
    have hnodup_rhs : ((List.ofFn fun i : Fin J.card => (eJ i).val) ++
        (List.ofFn fun i : Fin R.card => (eR i).val)).Nodup :=
      List.nodup_append.mpr ⟨hnodup_J, hnodup_R, fun a ha b hb hab => hdisj ha (hab ▸ hb)⟩
    refine (List.perm_ext_iff_of_nodup hnodup_L hnodup_rhs).mpr fun x => ?_
    simp only [List.mem_finRange, true_iff, List.mem_append, List.mem_ofFn]
    by_cases hx : x ∈ J
    · exact Or.inl ⟨eJ.symm ⟨x, hx⟩, by simp⟩
    · have hxR : x ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
      exact Or.inr ⟨eR.symm ⟨x, hxR⟩, by simp⟩
  have hperm_cols : (List.ofFn M).Perm (List.ofFn M_J ++ List.ofFn M_R) := by
    have h1 := hperm_idx.map M
    rwa [List.map_append, ← List.ofFn_eq_map, ← List.ofFn_comp', ← List.ofFn_comp'] at h1
  have hsplit : layerLaw p M = conv (layerLaw p M_J) (layerLaw p M_R) := by
    unfold layerLaw stepNoise
    rw [listNoise_perm p hperm_cols, listNoise_append]
    have h := listNoise_conv h2 p (List.ofFn M_R) (listNoise p (List.ofFn M_J) deltaZero) deltaZero
    rwa [conv_deltaZero] at h
  rw [hsplit]
  have hQ0 : ∀ x, 0 ≤ layerLaw p M_R x := fun x =>
    stepNoise_nonneg hp0 hp1 M_R deltaZero_nonneg x
  have hQsum : ∑ x, layerLaw p M_R x = 1 := by
    rw [layerLaw, sum_stepNoise, sum_deltaZero]
  exact hpush.trans (lam_conv_ge t (layerLaw p M_J) hQ0 hQsum)

/-- **Proposition `prop:partial`(a)** (`docs/new-results/bgh-log-clifford.tex`):
whenever a subset `J` of columns of size `w` sums to `t`, `β - β' ≥ 2 μ_w β`. -/
theorem leCam_stepNoise_decrement_ge [Fintype V] (h2 : ∀ x : V, x + x = 0) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n : ℕ} (M : Fin n → V) (t : V)
    {J : Finset (Fin n)} (hJ : ∑ j ∈ J, M j = t) {P : V → ℝ} (hP : ∀ y, 0 ≤ P y) :
    2 * mu p J.card * leCam t P ≤ leCam t P - leCam t (stepNoise p M P) := by
  classical
  have hL0 : ∀ y, 0 ≤ layerLaw p M y := fun y =>
    stepNoise_nonneg hp0 hp1 M deltaZero_nonneg y
  have hLsum : ∑ y, layerLaw p M y = 1 := by
    rw [layerLaw, sum_stepNoise, sum_deltaZero]
  have hmu := mu_le_lam_layerLaw h2 hp0 hp1 M t hJ
  have hleCamL : leCam t (layerLaw p M) ≤ 1 - 2 * mu p J.card := by
    linarith [two_lam_le_one_sub_leCam (t := t) hL0 hLsum]
  have hP0 : 0 ≤ leCam t P := by
    unfold leCam
    have : 0 ≤ ∑ y, (P y - P (y + t)) ^ 2 / (P y + P (y + t)) :=
      Finset.sum_nonneg fun y _ => div_nonneg (sq_nonneg _) (add_nonneg (hP y) (hP (y + t)))
    linarith
  have hprod : leCam t (stepNoise p M P) ≤ leCam t P * (1 - 2 * mu p J.card) := by
    rw [stepNoise_eq_conv h2]
    exact (leCam_conv_le (h2 t) hP hL0).trans (mul_le_mul_of_nonneg_left hleCamL hP0)
  linarith

/-- **Theorem `thm:genie` (Genie bound)** (`docs/new-results/bgh-log-clifford.tex`):
if at each step `τ < T` a subset `J τ` of columns of `M τ` sums to `t`, then
`tv t (runSteps p T M P₀) ≤ tv t P₀ * ∏ τ, (1 - 2 * mu p (J τ).card)`.
Steps where `t` is not in the column span are handled by allowing an optional witness `J τ`
with factor `1` on un-damaged steps. -/
theorem tv_runSteps_le_genie [Fintype V] (h2 : ∀ x : V, x + x = 0) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n T : ℕ} (M : Fin T → Fin n → V) (t : V)
    (P₀ : V → ℝ) (J : Fin T → Option (Finset (Fin n)))
    (hJ : ∀ τ s, J τ = some s → ∑ j ∈ s, M τ j = t) :
    tv t (runSteps p T M P₀) ≤
      tv t P₀ * ∏ τ : Fin T, match J τ with | none => 1 | some s => 1 - 2 * mu p s.card := by
  classical
  induction T with
  | zero => simp [runSteps]
  | succ T ih =>
    rw [runSteps, Fin.prod_univ_castSucc, ← mul_assoc]
    have hstep :
        tv t (stepNoise p (M (Fin.last T)) (runSteps p T (fun τ => M τ.castSucc) P₀)) ≤
        tv t (runSteps p T (fun τ => M τ.castSucc) P₀) *
          tv t (layerLaw p (M (Fin.last T))) := by
      rw [stepNoise_eq_conv h2]
      exact tv_conv_le (h2 t) _ _
    have hLsum : ∑ y, layerLaw p (M (Fin.last T)) y = 1 := by
      rw [layerLaw, sum_stepNoise, sum_deltaZero]
    have hL0 : ∀ y, 0 ≤ layerLaw p (M (Fin.last T)) y := fun y =>
      stepNoise_nonneg hp0 hp1 _ deltaZero_nonneg y
    have htv_last : tv t (layerLaw p (M (Fin.last T))) ≤
        match J (Fin.last T) with | none => 1 | some s => 1 - 2 * mu p s.card := by
      rw [tv_eq_one_sub_two_lam hLsum]
      cases hlast : J (Fin.last T) with
      | none =>
        have hlam0 : 0 ≤ lam t (layerLaw p (M (Fin.last T))) := by
          unfold lam
          have : 0 ≤ ∑ y, min (layerLaw p (M (Fin.last T)) y)
              (layerLaw p (M (Fin.last T)) (y + t)) :=
            Finset.sum_nonneg fun y _ => le_min (hL0 y) (hL0 (y + t))
          linarith
        linarith
      | some s =>
        have hmu := mu_le_lam_layerLaw h2 hp0 hp1 (M (Fin.last T)) t (hJ _ s hlast)
        linarith
    have htv_nonneg : 0 ≤ tv t (runSteps p T (fun τ => M τ.castSucc) P₀) := by
      unfold tv
      have : 0 ≤ ∑ y, |runSteps p T (fun τ => M τ.castSucc) P₀ y -
          runSteps p T (fun τ => M τ.castSucc) P₀ (y + t)| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    have hfac_nonneg : 0 ≤
        match J (Fin.last T) with | none => (1 : ℝ) | some s => 1 - 2 * mu p s.card := by
      have h0 : 0 ≤ tv t (layerLaw p (M (Fin.last T))) := by
        unfold tv
        have : 0 ≤ ∑ y, |layerLaw p (M (Fin.last T)) y -
            layerLaw p (M (Fin.last T)) (y + t)| :=
          Finset.sum_nonneg fun _ _ => abs_nonneg _
        linarith
      linarith
    have hih := ih (fun τ => M τ.castSucc) (fun τ => J τ.castSucc)
      (fun τ s hs => hJ τ.castSucc s hs)
    calc tv t (stepNoise p (M (Fin.last T)) (runSteps p T (fun τ => M τ.castSucc) P₀))
        ≤ tv t (runSteps p T (fun τ => M τ.castSucc) P₀) *
            tv t (layerLaw p (M (Fin.last T))) := hstep
      _ ≤ tv t (runSteps p T (fun τ => M τ.castSucc) P₀) *
            (match J (Fin.last T) with | none => 1 | some s => 1 - 2 * mu p s.card) :=
          mul_le_mul_of_nonneg_left htv_last htv_nonneg
      _ ≤ (tv t P₀ * ∏ τ : Fin T,
            match J τ.castSucc with | none => 1 | some s => 1 - 2 * mu p s.card) *
            (match J (Fin.last T) with | none => 1 | some s => 1 - 2 * mu p s.card) :=
          mul_le_mul_of_nonneg_right hih hfac_nonneg

end Genie

/-! ### Walsh–Hadamard analysis, Fourier bound (Theorem `thm:fourier`), and `prop:partial`(c) -/

section Fourier

/-- Binary inner product on `Fin r → ZMod 2`. -/
def binDot {r : ℕ} (χ y : Fin r → ZMod 2) : ZMod 2 := ∑ i : Fin r, χ i * y i

lemma binDot_add_right {r : ℕ} (χ x y : Fin r → ZMod 2) :
    binDot χ (x + y) = binDot χ x + binDot χ y := by
  simp [binDot, mul_add, Finset.sum_add_distrib]

lemma binDot_zero_left {r : ℕ} (y : Fin r → ZMod 2) : binDot (0 : Fin r → ZMod 2) y = 0 := by
  simp [binDot]

lemma binDot_comm {r : ℕ} (χ y : Fin r → ZMod 2) : binDot χ y = binDot y χ := by
  simp [binDot, mul_comm]

lemma zmod2_add_self {r : ℕ} (x : Fin r → ZMod 2) : x + x = 0 := by
  funext i
  change x i + x i = 0
  rcases F2.eq_zero_or_eq_one (x i) with h | h <;> rw [h] <;> decide

/-- Walsh character `(-1)^(χ · y)` on `Fin r → ZMod 2`. -/
def walsh {r : ℕ} (χ y : Fin r → ZMod 2) : ℝ :=
  if binDot χ y = 0 then 1 else -1

lemma walsh_abs {r : ℕ} (χ y : Fin r → ZMod 2) : |walsh χ y| = 1 := by
  unfold walsh; split_ifs <;> norm_num

lemma walsh_add_right {r : ℕ} (χ x y : Fin r → ZMod 2) :
    walsh χ (x + y) = walsh χ x * walsh χ y := by
  unfold walsh
  rw [binDot_add_right]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases F2.eq_zero_or_eq_one (binDot χ x) with hx | hx <;>
    rcases F2.eq_zero_or_eq_one (binDot χ y) with hy | hy <;>
    simp [hx, hy, h11]

lemma walsh_zero_left {r : ℕ} (y : Fin r → ZMod 2) : walsh (0 : Fin r → ZMod 2) y = 1 := by
  simp [walsh, binDot_zero_left]

lemma sum_walsh {r : ℕ} (χ : Fin r → ZMod 2) :
    ∑ y : Fin r → ZMod 2, walsh χ y = if χ = 0 then (2 : ℝ) ^ r else 0 := by
  by_cases hχ : χ = 0
  · subst hχ
    simp only [walsh_zero_left, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, ZMod.card, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  · simp only [hχ, ↓reduceIte]
    have hex : ∃ i : Fin r, χ i = 1 := by
      by_contra h
      push Not at h
      apply hχ; funext i
      rcases F2.eq_zero_or_eq_one (χ i) with hi | hi
      · exact hi
      · exact absurd hi (h i)
    obtain ⟨i₀, hi₀⟩ := hex
    let e : Fin r → ZMod 2 := Pi.single i₀ 1
    have hdot : binDot χ e = 1 := by
      unfold binDot e
      simp [Pi.single_apply, hi₀]
    have hw : walsh χ e = -1 := by simp [walsh, hdot]
    have hshift :
        ∑ y : Fin r → ZMod 2, walsh χ (y + e) = ∑ y : Fin r → ZMod 2, walsh χ y :=
      sum_shift (fun y => walsh χ y) e
    have hneg :
        ∑ y : Fin r → ZMod 2, walsh χ (y + e) = -(∑ y : Fin r → ZMod 2, walsh χ y) := by
      simp only [walsh_add_right, hw, mul_neg_one, Finset.sum_neg_distrib]
    linarith

/-- Walsh–Hadamard Fourier coefficient `f̂(χ) = ∑_y f(y) (-1)^(χ · y)`. -/
def hat {r : ℕ} (f : (Fin r → ZMod 2) → ℝ) (χ : Fin r → ZMod 2) : ℝ :=
  ∑ y : Fin r → ZMod 2, f y * walsh χ y

/-- **Parseval's identity** on `Fin r → ZMod 2`: `∑_χ f̂(χ)² = 2^r ∑_y f(y)²`. -/
theorem parseval {r : ℕ} (f : (Fin r → ZMod 2) → ℝ) :
    ∑ χ : Fin r → ZMod 2, hat f χ ^ 2 =
      (2 : ℝ) ^ r * ∑ y : Fin r → ZMod 2, f y ^ 2 := by
  unfold hat
  have hsq : ∀ χ, (∑ y, f y * walsh χ y) ^ 2 =
      ∑ y, ∑ z, (f y * f z) * walsh χ (y + z) := fun χ => by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [walsh_add_right]; ring
  simp_rw [hsq]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin r → ZMod 2)))
    (f := fun χ z => f _ * f z * walsh χ (_ + z))]
  have hinner : ∀ y z : Fin r → ZMod 2,
      ∑ χ : Fin r → ZMod 2, f y * f z * walsh χ (y + z) =
        if y + z = 0 then (2 : ℝ) ^ r * (f y * f z) else 0 := fun y z => by
    rw [← Finset.mul_sum]
    have hsw : ∑ χ : Fin r → ZMod 2, walsh χ (y + z) =
        ∑ χ : Fin r → ZMod 2, walsh (y + z) χ := by
      refine Finset.sum_congr rfl fun χ _ => ?_
      simp only [walsh, binDot_comm]
    rw [hsw, sum_walsh]
    split_ifs <;> ring
  simp_rw [hinner]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hiff : ∀ z : Fin r → ZMod 2, (y + z = 0) ↔ (z = y) := fun z => by
    constructor
    · intro h
      calc z = y + (y + z) := by rw [← add_assoc, zmod2_add_self, zero_add]
        _ = y := by rw [h, add_zero]
    · intro h; rw [h, zmod2_add_self]
  simp [hiff, sq]

lemma hat_colNoise {r : ℕ} (p : ℝ) (c : Fin r → ZMod 2) (P : (Fin r → ZMod 2) → ℝ)
    (χ : Fin r → ZMod 2) :
    hat (colNoise p c P) χ = (if binDot χ c = 0 then 1 else 1 - 2 * p) * hat P χ := by
  unfold hat colNoise
  simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  have hsh : ∑ y : Fin r → ZMod 2, P (y + c) * walsh χ y =
      walsh χ c * ∑ y : Fin r → ZMod 2, P y * walsh χ y := by
    rw [← sum_shift (fun y => P (y + c) * walsh χ y) c]
    simp only [add_assoc, zmod2_add_self, add_zero, walsh_add_right]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hsh]
  unfold walsh
  split_ifs <;> ring

lemma hat_listNoise {r : ℕ} (p : ℝ) (cs : List (Fin r → ZMod 2))
    (P : (Fin r → ZMod 2) → ℝ) (χ : Fin r → ZMod 2) :
    hat (listNoise p cs P) χ =
      (cs.map fun c => if binDot χ c = 0 then (1 : ℝ) else 1 - 2 * p).prod * hat P χ := by
  induction cs generalizing P with
  | nil => simp [listNoise]
  | cons c cs ih =>
    simp only [listNoise, List.map_cons, List.prod_cons]
    rw [ih, hat_colNoise]; ring

lemma hat_stepNoise {r n : ℕ} (p : ℝ) (M : Fin n → Fin r → ZMod 2)
    (P : (Fin r → ZMod 2) → ℝ) (χ : Fin r → ZMod 2) :
    hat (stepNoise p M P) χ =
      (∏ j : Fin n, if binDot χ (M j) = 0 then (1 : ℝ) else 1 - 2 * p) * hat P χ := by
  unfold stepNoise
  rw [hat_listNoise, List.map_ofFn, List.prod_ofFn]
  rfl

lemma hat_runSteps {r n T : ℕ} (p : ℝ) (M : Fin T → Fin n → Fin r → ZMod 2)
    (P₀ : (Fin r → ZMod 2) → ℝ) (χ : Fin r → ZMod 2) :
    hat (runSteps p T M P₀) χ =
      (∏ τ : Fin T, ∏ j : Fin n, if binDot χ (M τ j) = 0 then (1 : ℝ) else 1 - 2 * p) *
        hat P₀ χ := by
  induction T with
  | zero => simp [runSteps]
  | succ T ih =>
    rw [runSteps, hat_stepNoise, ih, Fin.prod_univ_castSucc]; ring

lemma abs_hat_le_one {r : ℕ} {P : (Fin r → ZMod 2) → ℝ} (hP : ∀ y, 0 ≤ P y)
    (hsum : ∑ y, P y = 1) (χ : Fin r → ZMod 2) : |hat P χ| ≤ 1 := by
  unfold hat
  calc |∑ y, P y * walsh χ y| ≤ ∑ y, |P y * walsh χ y| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y, P y := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [abs_mul, abs_of_nonneg (hP y), walsh_abs, mul_one]
    _ = 1 := hsum

lemma hat_sub_shift {r : ℕ} (t : Fin r → ZMod 2) (P : (Fin r → ZMod 2) → ℝ)
    (χ : Fin r → ZMod 2) :
    hat (fun y => P y - P (y + t)) χ = if binDot χ t = 0 then 0 else 2 * hat P χ := by
  unfold hat
  simp only [sub_mul, Finset.sum_sub_distrib]
  have hsh : ∑ y : Fin r → ZMod 2, P (y + t) * walsh χ y =
      walsh χ t * ∑ y : Fin r → ZMod 2, P y * walsh χ y := by
    rw [← sum_shift (fun y => P (y + t) * walsh χ y) t]
    simp only [add_assoc, zmod2_add_self, add_zero, walsh_add_right]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hsh]
  unfold walsh
  split_ifs <;> ring

lemma abs_step_factor_le {r n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (M : Fin n → Fin r → ZMod 2) (χ : Fin r → ZMod 2) :
    |∏ j : Fin n, if binDot χ (M j) = 0 then (1 : ℝ) else 1 - 2 * p| ≤ 1 := by
  rw [Finset.abs_prod]
  refine prod_le_one_real Finset.univ _ (fun _ _ => abs_nonneg _) (fun j _ => ?_)
  split_ifs
  · norm_num
  · rw [abs_of_nonneg (by linarith)]; linarith

/-- If `t` lies in the `F₂`-column span of `M` and `χ · t ≠ 0`, then at least one column `M j`
satisfies `χ · M j ≠ 0`, so the Fourier damping factor of step `M` is at most `1 - 2 p`. -/
lemma abs_step_factor_le_of_inSpan {r n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (M : Fin n → Fin r → ZMod 2) {t : Fin r → ZMod 2}
    (hspan : ∃ a : Fin n → ZMod 2, ∑ j : Fin n, a j • M j = t)
    {χ : Fin r → ZMod 2} (hχ : binDot χ t ≠ 0) :
    |∏ j : Fin n, if binDot χ (M j) = 0 then (1 : ℝ) else 1 - 2 * p| ≤ 1 - 2 * p := by
  obtain ⟨a, ha⟩ := hspan
  have hex : ∃ j₀ : Fin n, binDot χ (M j₀) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hχ
    rw [← ha]
    have hdot : binDot χ (∑ j : Fin n, a j • M j) = ∑ j : Fin n, a j * binDot χ (M j) := by
      unfold binDot
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hdot]
    simp [hall]
  obtain ⟨j₀, hj₀⟩ := hex
  rw [Finset.abs_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀)]
  have hrest : ∏ j ∈ Finset.univ.erase j₀,
      |if binDot χ (M j) = 0 then (1 : ℝ) else 1 - 2 * p| ≤ 1 := by
    refine prod_le_one_real (Finset.univ.erase j₀) _ (fun _ _ => abs_nonneg _) (fun _ _ => ?_)
    split_ifs
    · norm_num
    · rw [abs_of_nonneg (by linarith)]; linarith
  have h1 : |if binDot χ (M j₀) = 0 then (1 : ℝ) else 1 - 2 * p| = 1 - 2 * p := by
    simp [hj₀, abs_of_nonneg (by linarith : 0 ≤ 1 - 2 * p)]
  rw [h1]
  calc (1 - 2 * p) * ∏ j ∈ Finset.univ.erase j₀,
        |if binDot χ (M j) = 0 then (1 : ℝ) else 1 - 2 * p|
      ≤ (1 - 2 * p) * 1 := mul_le_mul_of_nonneg_left hrest (by linarith)
    _ = 1 - 2 * p := mul_one _

/-- For nonzero `t : Fin r → ZMod 2`, exactly `2^(r - 1)` characters satisfy `χ · t ≠ 0`. -/
lemma card_odd_chars {r : ℕ} {t : Fin r → ZMod 2} (ht : t ≠ 0) :
    (Finset.univ.filter fun χ : Fin r → ZMod 2 => binDot χ t ≠ 0).card = 2 ^ (r - 1) := by
  have hex : ∃ i₀ : Fin r, t i₀ = 1 := by
    by_contra h
    push Not at h
    apply ht; funext i
    rcases F2.eq_zero_or_eq_one (t i) with hi | hi
    · exact hi
    · exact absurd hi (h i)
  obtain ⟨i₀, hi₀⟩ := hex
  let e : Fin r → ZMod 2 := Pi.single i₀ 1
  have hdot : binDot e t = 1 := by simp [binDot, e, Pi.single_apply, hi₀]
  have hbij : (Finset.univ.filter fun χ : Fin r → ZMod 2 => binDot χ t ≠ 0).card =
      (Finset.univ.filter fun χ : Fin r → ZMod 2 => binDot χ t = 0).card := by
    refine Finset.card_bij (fun χ _ => χ + e) ?_ ?_ ?_
    · intro χ hχ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hχ ⊢
      have h1 : binDot (χ + e) t = binDot χ t + binDot e t := by
        rw [binDot_comm, binDot_add_right, binDot_comm, binDot_comm t e]
      rw [h1, hdot]
      rcases F2.eq_zero_or_eq_one (binDot χ t) with hc | hc
      · exact absurd hc hχ
      · rw [hc]; decide
    · intro χ₁ _ χ₂ _ h
      calc χ₁ = (χ₁ + e) + e := by rw [add_assoc, zmod2_add_self, add_zero]
        _ = (χ₂ + e) + e := by rw [h]
        _ = χ₂ := by rw [add_assoc, zmod2_add_self, add_zero]
    · intro χ hχ
      refine ⟨χ + e, ?_, by rw [add_assoc, zmod2_add_self, add_zero]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hχ ⊢
      have h1 : binDot (χ + e) t = binDot χ t + binDot e t := by
        rw [binDot_comm, binDot_add_right, binDot_comm, binDot_comm t e]
      rw [h1, hχ, hdot, zero_add]
      decide
  have htot : (Finset.univ.filter fun χ : Fin r → ZMod 2 => binDot χ t = 0).card +
      (Finset.univ.filter fun χ : Fin r → ZMod 2 => binDot χ t ≠ 0).card = 2 ^ r := by
    have := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin r → ZMod 2))) (p := fun χ => binDot χ t = 0)
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card] at this
    exact this
  have hr : 1 ≤ r := by
    rcases i₀ with ⟨_, hi⟩; omega
  have hpow : 2 ^ r = 2 * 2 ^ (r - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ, mul_comm]
  omega

/-- **Theorem `thm:fourier` (Fourier bias bound)** (`docs/new-results/bgh-log-clifford.tex`):
if `t ≠ 0`, `0 ≤ p ≤ 1 / 2`, `P₀` is a probability law on `Fin r → ZMod 2`, and `D` is a
set of steps whose column spans contain `t`, then
`tv t (runSteps p T M P₀) ≤ Real.sqrt (2 ^ (r - 1)) * (1 - 2 * p) ^ D.card`. -/
theorem tv_runSteps_le_fourier {r n T : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (M : Fin T → Fin n → Fin r → ZMod 2) {t : Fin r → ZMod 2} (ht : t ≠ 0)
    {P₀ : (Fin r → ZMod 2) → ℝ} (hP₀ : ∀ y, 0 ≤ P₀ y) (hP₀sum : ∑ y, P₀ y = 1)
    (D : Finset (Fin T))
    (hD : ∀ τ ∈ D, ∃ a : Fin n → ZMod 2, ∑ j : Fin n, a j • M τ j = t) :
    tv t (runSteps p T M P₀) ≤ Real.sqrt ((2 : ℝ) ^ (r - 1)) * (1 - 2 * p) ^ D.card := by
  set P := runSteps p T M P₀
  set f : (Fin r → ZMod 2) → ℝ := fun y => P y - P (y + t)
  have hhat_odd : ∀ χ : Fin r → ZMod 2, binDot χ t ≠ 0 →
      |hat P χ| ≤ (1 - 2 * p) ^ D.card := by
    intro χ hχ
    rw [hat_runSteps, abs_mul, Finset.abs_prod]
    have h1 : |hat P₀ χ| ≤ 1 := abs_hat_le_one hP₀ hP₀sum χ
    have hsplit : (∏ τ : Fin T,
        |∏ j : Fin n, if binDot χ (M τ j) = 0 then (1 : ℝ) else 1 - 2 * p|) =
        (∏ τ ∈ D, |∏ j : Fin n, if binDot χ (M τ j) = 0 then (1 : ℝ) else 1 - 2 * p|) *
        (∏ τ ∈ Finset.univ \ D,
          |∏ j : Fin n, if binDot χ (M τ j) = 0 then (1 : ℝ) else 1 - 2 * p|) := by
      rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset
        (Finset.subset_univ D)]
    rw [hsplit]
    have hDle : (∏ τ ∈ D,
        |∏ j : Fin n, if binDot χ (M τ j) = 0 then (1 : ℝ) else 1 - 2 * p|) ≤
        (1 - 2 * p) ^ D.card := by
      calc (∏ τ ∈ D, |∏ j : Fin n, if binDot χ (M τ j) = 0 then (1 : ℝ) else 1 - 2 * p|)
          ≤ ∏ _τ ∈ D, (1 - 2 * p) :=
            Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
              (fun τ hτ => abs_step_factor_le_of_inSpan hp0 hp1 (M τ) (hD τ hτ) hχ)
        _ = (1 - 2 * p) ^ D.card := by simp
    have hRle : (∏ τ ∈ Finset.univ \ D,
        |∏ j : Fin n, if binDot χ (M τ j) = 0 then (1 : ℝ) else 1 - 2 * p|) ≤ 1 :=
      prod_le_one_real (Finset.univ \ D) _ (fun _ _ => abs_nonneg _)
        (fun τ _ => abs_step_factor_le hp0 hp1 (M τ) χ)
    have hR0 : 0 ≤ ∏ τ ∈ Finset.univ \ D,
        |∏ j : Fin n, if binDot χ (M τ j) = 0 then (1 : ℝ) else 1 - 2 * p| :=
      Finset.prod_nonneg fun _ _ => abs_nonneg _
    have hprod_le : (∏ τ ∈ D,
        |∏ j : Fin n, if binDot χ (M τ j) = 0 then (1 : ℝ) else 1 - 2 * p|) *
        (∏ τ ∈ Finset.univ \ D,
          |∏ j : Fin n, if binDot χ (M τ j) = 0 then (1 : ℝ) else 1 - 2 * p|) ≤
        (1 - 2 * p) ^ D.card := by
      calc _ ≤ (1 - 2 * p) ^ D.card * 1 :=
            mul_le_mul hDle hRle hR0 (pow_nonneg (by linarith) _)
        _ = (1 - 2 * p) ^ D.card := mul_one _
    calc _ ≤ (1 - 2 * p) ^ D.card * 1 :=
          mul_le_mul hprod_le h1 (abs_nonneg _) (pow_nonneg (by linarith) _)
      _ = (1 - 2 * p) ^ D.card := mul_one _
  -- Cauchy–Schwarz + Parseval: `(∑ |f|)² ≤ 2^r ∑ f² = ∑ f̂²`.
  have hcs : (∑ y : Fin r → ZMod 2, |f y|) ^ 2 ≤
      (2 : ℝ) ^ r * ∑ y : Fin r → ZMod 2, f y ^ 2 := by
    have h := Finset.sq_sum_div_le_sum_sq_div
      (s := (Finset.univ : Finset (Fin r → ZMod 2)))
      (f := fun y => |f y|) (g := fun _ => (1 : ℝ)) (fun _ _ => zero_lt_one)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      ZMod.card, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat, div_one, sq_abs] at h
    have h2r : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    rw [div_le_iff₀ h2r] at h
    linarith
  have hpars : (2 : ℝ) ^ r * ∑ y : Fin r → ZMod 2, f y ^ 2 =
      ∑ χ : Fin r → ZMod 2, hat f χ ^ 2 := (parseval f).symm
  have hsumhat : ∑ χ : Fin r → ZMod 2, hat f χ ^ 2 ≤
      4 * (2 : ℝ) ^ (r - 1) * ((1 - 2 * p) ^ D.card) ^ 2 := by
    have hfilt : ∑ χ : Fin r → ZMod 2, hat f χ ^ 2 =
        ∑ χ ∈ Finset.univ.filter (fun χ : Fin r → ZMod 2 => binDot χ t ≠ 0),
          (2 * hat P χ) ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun χ _ => ?_
      rw [hat_sub_shift t P χ]
      by_cases h : binDot χ t = 0
      · simp [h]
      · simp [h]
    rw [hfilt]
    calc (∑ χ ∈ Finset.univ.filter (fun χ : Fin r → ZMod 2 => binDot χ t ≠ 0),
            (2 * hat P χ) ^ 2)
        ≤ ∑ _χ ∈ Finset.univ.filter (fun χ : Fin r → ZMod 2 => binDot χ t ≠ 0),
            4 * ((1 - 2 * p) ^ D.card) ^ 2 := by
          refine Finset.sum_le_sum fun χ hχ => ?_
          have hχ' := (Finset.mem_filter.mp hχ).2
          have hle := hhat_odd χ hχ'
          have hsq : hat P χ ^ 2 ≤ ((1 - 2 * p) ^ D.card) ^ 2 := by
            rw [← sq_abs (hat P χ)]
            exact pow_le_pow_left₀ (abs_nonneg _) hle 2
          linarith
      _ = ((Finset.univ.filter fun χ : Fin r → ZMod 2 => binDot χ t ≠ 0).card : ℝ) *
            (4 * ((1 - 2 * p) ^ D.card) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = 4 * (2 : ℝ) ^ (r - 1) * ((1 - 2 * p) ^ D.card) ^ 2 := by
          rw [card_odd_chars ht, Nat.cast_pow, Nat.cast_ofNat]; ring
  have htv_sq : tv t P ^ 2 ≤ (Real.sqrt ((2 : ℝ) ^ (r - 1)) * (1 - 2 * p) ^ D.card) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h1 : (∑ y : Fin r → ZMod 2, |f y|) ^ 2 ≤
        4 * (2 : ℝ) ^ (r - 1) * ((1 - 2 * p) ^ D.card) ^ 2 :=
      hcs.trans (hpars ▸ hsumhat)
    change ((1 / 2 : ℝ) * ∑ y, |f y|) ^ 2 ≤ _
    nlinarith
  have htv0 : 0 ≤ tv t P := by
    unfold tv
    have : 0 ≤ ∑ y, |P y - P (y + t)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hrhs0 : 0 ≤ Real.sqrt ((2 : ℝ) ^ (r - 1)) * (1 - 2 * p) ^ D.card :=
    mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (by linarith) _)
  nlinarith [sq_nonneg (tv t P - Real.sqrt ((2 : ℝ) ^ (r - 1)) * (1 - 2 * p) ^ D.card)]

/-- **Theorem `thm:fourier` (Storage time bound, logarithmic form)**
(`docs/new-results/bgh-log-clifford.tex`): for every `0 < p < 1 / 2` and every `0 ≤ ε < 1 / 2`,
if `r ≤ n + 1`, `T ≤ 3 * T_P`, and `1 - 2 * ε ≤ Real.sqrt (2 ^ (r - 1)) * (1 - 2 * p) ^ T_P`,
then
`T ≤ 3 * ((n / 2) * log 2 + log (1 / (1 - 2 * ε))) / log (1 / (1 - 2 * p))`. -/
theorem clifford_storage_time_le_fourier {n r T T_P : ℕ} {p ε : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1 / 2) (hε1 : ε < 1 / 2)
    (hr : r ≤ n + 1) (hT : T ≤ 3 * T_P)
    (hbound : 1 - 2 * ε ≤ Real.sqrt ((2 : ℝ) ^ (r - 1)) * (1 - 2 * p) ^ T_P) :
    (T : ℝ) ≤
      3 * (((n : ℝ) / 2) * Real.log 2 + Real.log (1 / (1 - 2 * ε))) /
        Real.log (1 / (1 - 2 * p)) := by
  have h12p : 0 < 1 - 2 * p := by linarith
  have h12p_lt1 : 1 - 2 * p < 1 := by linarith
  have h12e : 0 < 1 - 2 * ε := by linarith
  have hlogp : 0 < Real.log (1 / (1 - 2 * p)) :=
    Real.log_pos (one_lt_one_div h12p h12p_lt1)
  have hrm1 : r - 1 ≤ n := by omega
  have hpow_le : (2 : ℝ) ^ (r - 1) ≤ (2 : ℝ) ^ n :=
    pow_le_pow_right₀ (by norm_num) hrm1
  have hsqrt_le : Real.sqrt ((2 : ℝ) ^ (r - 1)) ≤ Real.sqrt ((2 : ℝ) ^ n) :=
    Real.sqrt_le_sqrt hpow_le
  have hbound' : 1 - 2 * ε ≤ Real.sqrt ((2 : ℝ) ^ n) * (1 - 2 * p) ^ T_P :=
    hbound.trans (mul_le_mul_of_nonneg_right hsqrt_le (pow_nonneg h12p.le _))
  have hlog_le : Real.log (1 - 2 * ε) ≤
      Real.log (Real.sqrt ((2 : ℝ) ^ n) * (1 - 2 * p) ^ T_P) :=
    Real.log_le_log h12e hbound'
  rw [Real.log_mul (by positivity) (by positivity), Real.log_sqrt (by positivity),
    Real.log_pow, Real.log_pow] at hlog_le
  have hneg_p : Real.log (1 / (1 - 2 * p)) = -Real.log (1 - 2 * p) := by
    rw [one_div, Real.log_inv]
  have hneg_e : Real.log (1 / (1 - 2 * ε)) = -Real.log (1 - 2 * ε) := by
    rw [one_div, Real.log_inv]
  have hTP : (T_P : ℝ) * Real.log (1 / (1 - 2 * p)) ≤
      ((n : ℝ) / 2) * Real.log 2 + Real.log (1 / (1 - 2 * ε)) := by
    rw [hneg_p, hneg_e]; linarith
  have hTcast : (T : ℝ) ≤ 3 * (T_P : ℝ) := by exact_mod_cast hT
  rw [le_div_iff₀ hlogp]
  nlinarith

/-- **Theorem `thm:fourier` (Storage time bound, explicit `O(n / p)` form for any `ε < 1 / 2`)**
(`docs/new-results/bgh-log-clifford.tex`):
`T ≤ (3 * log 2 / 4) * (n / p) + (3 / (2 * p)) * log (1 / (1 - 2 * ε))`. -/
theorem clifford_storage_time_le_linear {n r T T_P : ℕ} {p ε : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1 / 2) (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2)
    (hr : r ≤ n + 1) (hT : T ≤ 3 * T_P)
    (hbound : 1 - 2 * ε ≤ Real.sqrt ((2 : ℝ) ^ (r - 1)) * (1 - 2 * p) ^ T_P) :
    (T : ℝ) ≤
      (3 * Real.log 2 / 4) * ((n : ℝ) / p) +
        (3 / (2 * p)) * Real.log (1 / (1 - 2 * ε)) := by
  have h12p : 0 < 1 - 2 * p := by linarith
  have hlogp_ge : 2 * p ≤ Real.log (1 / (1 - 2 * p)) := by
    have h1 : 1 - 2 * p ≤ Real.exp (-(2 * p)) := by
      have := Real.add_one_le_exp (-(2 * p)); linarith
    have h2 : Real.log (1 - 2 * p) ≤ -(2 * p) := by
      calc Real.log (1 - 2 * p) ≤ Real.log (Real.exp (-(2 * p))) := Real.log_le_log h12p h1
        _ = -(2 * p) := Real.log_exp _
    rw [one_div, Real.log_inv]; linarith
  have hnum0 : 0 ≤ ((n : ℝ) / 2) * Real.log 2 + Real.log (1 / (1 - 2 * ε)) := by
    have h1 : 0 ≤ Real.log (1 / (1 - 2 * ε)) :=
      Real.log_nonneg (one_le_one_div (by linarith) (by linarith))
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  have hmain := clifford_storage_time_le_fourier hp0 hp1 hε1 hr hT hbound
  have hdiv : 3 * (((n : ℝ) / 2) * Real.log 2 + Real.log (1 / (1 - 2 * ε))) /
      Real.log (1 / (1 - 2 * p)) ≤
      3 * (((n : ℝ) / 2) * Real.log 2 + Real.log (1 / (1 - 2 * ε))) / (2 * p) :=
    div_le_div_of_nonneg_left (by linarith) (by positivity) hlogp_ge
  refine hmain.trans (hdiv.trans (le_of_eq ?_))
  field_simp
  ring

/-- **Proposition `prop:partial`(c)** (`docs/new-results/bgh-log-clifford.tex`):
if the symmetrized frame `(P y + P (y + t)) / 2` is uniform (`= 1 / 2 ^ r`) on
`Fin r → ZMod 2` and `t` lies in the `F₂`-column span of `B`, then
`leCam t (stepNoise p B P) ≤ (1 - 2 p)^2 * leCam t P`. -/
theorem leCam_stepNoise_le_of_uniform_sym {r n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (B : Fin n → Fin r → ZMod 2) {t : Fin r → ZMod 2}
    (hspan : ∃ a : Fin n → ZMod 2, ∑ j : Fin n, a j • B j = t)
    {P : (Fin r → ZMod 2) → ℝ}
    (hunif : ∀ y : Fin r → ZMod 2, P y + P (y + t) = 2 / (2 : ℝ) ^ r) :
    leCam t (stepNoise p B P) ≤ (1 - 2 * p) ^ 2 * leCam t P := by
  have hunif_col : ∀ (c : Fin r → ZMod 2) (Q : (Fin r → ZMod 2) → ℝ),
      (∀ y, Q y + Q (y + t) = 2 / (2 : ℝ) ^ r) →
      ∀ y, colNoise p c Q y + colNoise p c Q (y + t) = 2 / (2 : ℝ) ^ r := by
    intro c Q hQ y
    unfold colNoise
    calc (1 - p) * Q y + p * Q (y + c) + ((1 - p) * Q (y + t) + p * Q (y + t + c))
        = (1 - p) * (Q y + Q (y + t)) + p * (Q (y + c) + Q (y + c + t)) := by
          rw [show y + t + c = y + c + t by abel]; ring
      _ = (1 - p) * (2 / (2 : ℝ) ^ r) + p * (2 / (2 : ℝ) ^ r) := by rw [hQ y, hQ (y + c)]
      _ = 2 / (2 : ℝ) ^ r := by ring
  have hunif_list : ∀ (cs : List (Fin r → ZMod 2)) (Q : (Fin r → ZMod 2) → ℝ),
      (∀ y, Q y + Q (y + t) = 2 / (2 : ℝ) ^ r) →
      ∀ y, listNoise p cs Q y + listNoise p cs Q (y + t) = 2 / (2 : ℝ) ^ r := by
    intro cs
    induction cs with
    | nil => intro Q hQ; exact hQ
    | cons c cs ih => intro Q hQ; exact ih _ (hunif_col c Q hQ)
  have hunif' : ∀ y, stepNoise p B P y + stepNoise p B P (y + t) = 2 / (2 : ℝ) ^ r :=
    hunif_list _ P hunif
  have hleCam_eq : ∀ (Q : (Fin r → ZMod 2) → ℝ),
      (∀ y, Q y + Q (y + t) = 2 / (2 : ℝ) ^ r) →
      leCam t Q = (1 / 4) * ∑ χ : Fin r → ZMod 2, hat (fun y => Q y - Q (y + t)) χ ^ 2 := by
    intro Q hQ
    unfold leCam
    have hterm : ∀ y : Fin r → ZMod 2,
        (Q y - Q (y + t)) ^ 2 / (Q y + Q (y + t)) =
          ((2 : ℝ) ^ r / 2) * (Q y - Q (y + t)) ^ 2 := fun y => by
      have h2r : (2 : ℝ) ^ r ≠ 0 := by positivity
      rw [hQ y]; field_simp
    simp_rw [hterm, ← Finset.mul_sum]
    have hp := parseval (fun y => Q y - Q (y + t))
    linarith
  rw [hleCam_eq (stepNoise p B P) hunif', hleCam_eq P hunif]
  have hsum_le :
      ∑ χ : Fin r → ZMod 2,
        hat (fun y => stepNoise p B P y - stepNoise p B P (y + t)) χ ^ 2 ≤
      ∑ χ : Fin r → ZMod 2, (1 - 2 * p) ^ 2 * hat (fun y => P y - P (y + t)) χ ^ 2 := by
    refine Finset.sum_le_sum fun χ _ => ?_
    rw [hat_sub_shift t (stepNoise p B P) χ, hat_sub_shift t P χ]
    by_cases hχ : binDot χ t = 0
    · simp [hχ]
    · simp only [hχ, ↓reduceIte, hat_stepNoise]
      have hfac := abs_step_factor_le_of_inSpan hp0 hp1 B hspan hχ
      have hsq : (∏ j : Fin n, if binDot χ (B j) = 0 then (1 : ℝ) else 1 - 2 * p) ^ 2 ≤
          (1 - 2 * p) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hfac 2
      have h4 : 0 ≤ (2 * hat P χ) ^ 2 := sq_nonneg _
      set F := ∏ j : Fin n, if binDot χ (B j) = 0 then (1 : ℝ) else 1 - 2 * p
      have hprod : (2 * (F * hat P χ)) ^ 2 = F ^ 2 * (2 * hat P χ) ^ 2 := by ring
      rw [hprod]
      exact mul_le_mul_of_nonneg_right hsq h4
  rw [← Finset.mul_sum] at hsum_le
  linarith

end Fourier

/-! ### Theorem `thm:frame`(d): damaged logical direction and pigeonhole -/

section DamagedDirection

/-- A commuting family of `r` stabilizer generators on one reference qubit `R` and `n` code
qubits `C` is represented in symplectic `ZMod 2` form by `(rx, rz)` on `R` and `(cx, cz)` on `C`.
The commutation condition says that the symplectic inner product vanishes for every pair `(i, j)`.

**Theorem `thm:frame`(d)** (`docs/new-results/bgh-log-clifford.tex`): at least one of the three
logical shift vectors `t_X = rz`, `t_Z = rx`, `t_Y = rx + rz` lies in the `F₂`-column span of
the dephasing commutation matrix `M j i = cx i j`. -/
theorem exists_logical_in_image_commMatrix {r n : ℕ}
    (rx rz : Fin r → ZMod 2) (cx cz : Fin r → Fin n → ZMod 2)
    (hcomm : ∀ i j : Fin r,
      rx i * rz j + rz i * rx j + binDot (cx i) (cz j) + binDot (cz i) (cx j) = 0) :
    (∃ v : Fin n → ZMod 2, ∑ j : Fin n, v j • (fun i => cx i j) = rz) ∨
    (∃ v : Fin n → ZMod 2, ∑ j : Fin n, v j • (fun i => cx i j) = rx) ∨
    (∃ v : Fin n → ZMod 2, ∑ j : Fin n, v j • (fun i => cx i j) = rx + rz) := by
  let Mlin : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2) :=
    { toFun := fun v => ∑ j : Fin n, v j • (fun i => cx i j)
      map_add' := fun u v => by
        ext i; simp [Finset.sum_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        ext i; simp [Finset.sum_apply, mul_assoc, Finset.mul_sum] }
  let kerMT : Submodule (ZMod 2) (Fin r → ZMod 2) :=
    { carrier := {a | ∀ j : Fin n, ∑ i : Fin r, a i * cx i j = 0}
      add_mem' := fun ha hb j => by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ha j, hb j, add_zero]
      zero_mem' := fun j => by simp
      smul_mem' := fun c a ha j => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ha j, mul_zero] }
  have horth : ∀ t : Fin r → ZMod 2,
      (∀ a ∈ kerMT, binDot a t = 0) → ∃ v : Fin n → ZMod 2, Mlin v = t := by
    intro t ht
    by_contra hnot
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have ht_notMem : t ∉ LinearMap.range Mlin := hnot
    obtain ⟨φ, hφ_t, hφ_ker⟩ := Submodule.exists_le_ker_of_notMem ht_notMem
    let a : Fin r → ZMod 2 := fun i => φ (Pi.single i 1)
    have hφ_eq : ∀ b : Fin r → ZMod 2, φ b = binDot a b := by
      intro b
      have hb : b = ∑ i : Fin r, b i • Pi.single i (1 : ZMod 2) := by
        funext i; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hb]
      simp only [map_sum, map_smul, smul_eq_mul, binDot, a, mul_comm]
    have ha_ker : a ∈ kerMT := by
      intro j
      have h1 : φ (Mlin (Pi.single j 1)) = 0 := hφ_ker (LinearMap.mem_range_self Mlin _)
      have hM : Mlin (Pi.single j 1) = fun i => cx i j := by
        ext i
        simp [Mlin, Pi.single_apply, apply_ite (fun f : Fin r → ZMod 2 => f i)]
      rw [hM, hφ_eq] at h1
      exact h1
    have h0 : φ t = 0 := by rw [hφ_eq]; exact ht a ha_ker
    exact hφ_t h0
  have hRcomm : ∀ a ∈ kerMT, ∀ b ∈ kerMT,
      binDot a rx * binDot b rz + binDot a rz * binDot b rx = 0 := by
    intro a ha b hb
    have ha' : ∀ k : Fin n, ∑ i : Fin r, a i * cx i k = 0 := ha
    have hb' : ∀ k : Fin n, ∑ j : Fin r, b j * cx j k = 0 := hb
    have hsum :
        ∑ i : Fin r, ∑ j : Fin r, a i * b j *
          (rx i * rz j + rz i * rx j + binDot (cx i) (cz j) + binDot (cz i) (cx j)) = 0 := by
      simp [hcomm]
    have hC1 : ∑ i : Fin r, ∑ j : Fin r, a i * b j * binDot (cx i) (cz j) = 0 := by
      unfold binDot
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      trans ∑ j : Fin r, ∑ k : Fin n,
          (∑ i : Fin r, a i * cx i k) * (b j * cz j k)
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      · simp [ha']
    have hC2 : ∑ i : Fin r, ∑ j : Fin r, a i * b j * binDot (cz i) (cx j) = 0 := by
      unfold binDot
      simp_rw [Finset.mul_sum]
      trans ∑ i : Fin r, ∑ k : Fin n,
          (a i * cz i k) * (∑ j : Fin r, b j * cx j k)
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      · simp [hb']
    have hR1 : ∑ i : Fin r, ∑ j : Fin r, a i * b j * (rx i * rz j) =
        binDot a rx * binDot b rz := by
      unfold binDot
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hR2 : ∑ i : Fin r, ∑ j : Fin r, a i * b j * (rz i * rx j) =
        binDot a rz * binDot b rx := by
      unfold binDot
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hexpand :
        ∑ i : Fin r, ∑ j : Fin r, a i * b j *
          (rx i * rz j + rz i * rx j + binDot (cx i) (cz j) + binDot (cz i) (cx j)) =
        (∑ i, ∑ j, a i * b j * (rx i * rz j)) +
        (∑ i, ∑ j, a i * b j * (rz i * rx j)) +
        (∑ i, ∑ j, a i * b j * binDot (cx i) (cz j)) +
        (∑ i, ∑ j, a i * b j * binDot (cz i) (cx j)) := by
      simp only [mul_add, Finset.sum_add_distrib]
    rw [hexpand, hR1, hR2, hC1, hC2, add_zero, add_zero] at hsum
    exact hsum
  by_cases h1 : ∀ a ∈ kerMT, binDot a rz = 0
  · exact Or.inl (horth rz h1)
  · by_cases h2 : ∀ a ∈ kerMT, binDot a rx = 0
    · exact Or.inr (Or.inl (horth rx h2))
    · refine Or.inr (Or.inr (horth (rx + rz) ?_))
      push Not at h1 h2
      obtain ⟨a₀, ha₀, hrz0⟩ := h1
      obtain ⟨b₀, hb₀, hrx0⟩ := h2
      have hrz1 : binDot a₀ rz = 1 := by
        rcases F2.eq_zero_or_eq_one (binDot a₀ rz) with hv | hv
        · exact absurd hv hrz0
        · exact hv
      have hrx1 : binDot b₀ rx = 1 := by
        rcases F2.eq_zero_or_eq_one (binDot b₀ rx) with hv | hv
        · exact absurd hv hrx0
        · exact hv
      have hax1 : binDot a₀ rx = 1 := by
        have hc := hRcomm a₀ ha₀ b₀ hb₀
        rw [hrz1, hrx1, mul_one] at hc
        rcases F2.eq_zero_or_eq_one (binDot a₀ rx) with hax | hax
        · rw [hax, zero_mul, zero_add] at hc
          exact absurd hc (by decide)
        · exact hax
      intro a ha
      have hca := hRcomm a ha a₀ ha₀
      rw [hrz1, hax1, mul_one, mul_one] at hca
      rw [binDot_add_right]
      exact hca

/-- Pigeonhole over the three logical directions (`X, Y, Z`) across `T` steps: if at every
step `τ < T` at least one of `P₀ τ`, `P₁ τ`, `P₂ τ` holds, then one of the three holds on
a set of steps of size at least `T / 3` (`T ≤ 3 * card`). -/
theorem exists_logical_damaged_third {T : ℕ} (P₀ P₁ P₂ : Fin T → Prop)
    [DecidablePred P₀] [DecidablePred P₁] [DecidablePred P₂]
    (h : ∀ τ : Fin T, P₀ τ ∨ P₁ τ ∨ P₂ τ) :
    T ≤ 3 * (Finset.univ.filter P₀).card ∨
    T ≤ 3 * (Finset.univ.filter P₁).card ∨
    T ≤ 3 * (Finset.univ.filter P₂).card := by
  have hcov : (Finset.univ : Finset (Fin T)) ⊆
      (Finset.univ.filter P₀) ∪ ((Finset.univ.filter P₁) ∪ (Finset.univ.filter P₂)) := by
    intro τ _
    rcases h τ with h0 | h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩))
    · exact Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))
  have hcard : T ≤ (Finset.univ.filter P₀).card +
      (Finset.univ.filter P₁).card + (Finset.univ.filter P₂).card := by
    calc T = (Finset.univ : Finset (Fin T)).card := by simp
      _ ≤ ((Finset.univ.filter P₀) ∪
            ((Finset.univ.filter P₁) ∪ (Finset.univ.filter P₂))).card :=
          Finset.card_le_card hcov
      _ ≤ (Finset.univ.filter P₀).card +
            ((Finset.univ.filter P₁) ∪ (Finset.univ.filter P₂)).card :=
          Finset.card_union_le _ _
      _ ≤ (Finset.univ.filter P₀).card +
            ((Finset.univ.filter P₁).card + (Finset.univ.filter P₂).card) :=
          Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ = _ := by omega
  omega

end DamagedDirection

/-! ### Example `ex:mix` (R2 refutation of the per-step `Λ` conjecture) -/

section ExampleMix

/-- Classical Shannon entropy (in nats) `H(P) = ∑_y -P(y) log P(y)`. -/
noncomputable def shannonEntropy {V : Type*} [Fintype V] (P : V → ℝ) : ℝ :=
  ∑ y : V, Real.negMulLog (P y)

/-- Binary entropy `h(p) = -p log p - (1 - p) log (1 - p)`. -/
noncomputable def binEntropy (p : ℝ) : ℝ :=
  Real.negMulLog p + Real.negMulLog (1 - p)

/-- The `w = 3` coordinate block `B = {e₀, e₁, e₂}` in `Fin 4 → ZMod 2`. -/
def mixBlock : Fin 3 → Fin 4 → ZMod 2 := fun j => Pi.single j.castSucc 1

/-- The logical shift `t = e₀ + e₁ + e₂ = (1, 1, 1, 0)` in `Fin 4 → ZMod 2`. -/
def mixShift : Fin 4 → ZMod 2 := ![1, 1, 1, 0]

/-- The coset representative `e₃ = (0, 0, 0, 1)` in `Fin 4 → ZMod 2`. -/
def mixCoset : Fin 4 → ZMod 2 := ![0, 0, 0, 1]

/-- The mixture distribution `P_a = a U_W + (1 - a) δ_{e₃}` of Example `ex:mix`
(`docs/new-results/bgh-log-clifford.tex`), where `W = {y | y 3 = 0}`. -/
noncomputable def mixDist (a : ℝ) (y : Fin 4 → ZMod 2) : ℝ :=
  if y 3 = 0 then a / 8 else if y = mixCoset then 1 - a else 0

lemma mixDist_nonneg {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (y : Fin 4 → ZMod 2) :
    0 ≤ mixDist a y := by
  unfold mixDist; split_ifs <;> linarith

/-- Equivalence splitting `Fin 4 → ZMod 2` into its first 3 coordinates and last coordinate. -/
private def split4 : (Fin 3 → ZMod 2) × ZMod 2 ≃ (Fin 4 → ZMod 2) where
  toFun := fun ⟨u, b⟩ => ![u 0, u 1, u 2, b]
  invFun := fun y => (![y 0, y 1, y 2], y 3)
  left_inv := fun ⟨u, b⟩ => by
    ext i
    · fin_cases i <;> rfl
    · rfl
  right_inv := fun y => by
    funext i; fin_cases i <;> rfl

private lemma split4_last (u : Fin 3 → ZMod 2) (b : ZMod 2) : split4 (u, b) 3 = b := rfl

private lemma split4_eq_mixCoset_iff (u : Fin 3 → ZMod 2) :
    split4 (u, 1) = mixCoset ↔ u = 0 := by
  constructor
  · intro h
    funext i
    fin_cases i
    · exact congrFun h 0
    · exact congrFun h 1
    · exact congrFun h 2
  · intro h; subst h
    funext i; fin_cases i <;> rfl

lemma sum_mixDist (a : ℝ) : ∑ y : Fin 4 → ZMod 2, mixDist a y = 1 := by
  rw [← Fintype.sum_equiv split4 _ _ (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_comm,
    sum_zmod2]
  have h0 : ∀ u : Fin 3 → ZMod 2, mixDist a (split4 (u, 0)) = a / 8 := fun u => by
    simp [mixDist, split4_last]
  have h1 : ∀ u : Fin 3 → ZMod 2,
      mixDist a (split4 (u, 1)) = if u = 0 then 1 - a else 0 := fun u => by
    simp [mixDist, split4_last, split4_eq_mixCoset_iff]
  simp [h0, h1]
  ring

lemma mixDist_after_step (p a : ℝ) (y : Fin 4 → ZMod 2) :
    stepNoise p mixBlock (mixDist a) y =
      if y 3 = 0 then a / 8 else (1 - a) * piBern p 3 ![y 0, y 1, y 2] := by
  rw [stepNoise_eq_conv zmod2_add_self, conv_comm]
  unfold conv
  simp only [layerLaw_eq_pushforward zmod2_add_self]
  have hcol : ∀ f : Fin 3 → ZMod 2,
      colMap zmod2_add_self mixBlock f = split4 (f, 0) := fun f => by
    funext i
    simp only [colMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Fin.sum_univ_three]
    rcases F2.eq_zero_or_eq_one (f 0) with h0 | h0 <;>
      rcases F2.eq_zero_or_eq_one (f 1) with h1 | h1 <;>
      rcases F2.eq_zero_or_eq_one (f 2) with h2 | h2 <;>
      fin_cases i <;>
      simp [h0, h1, h2, split4, mixBlock]
  have hsub : ∀ f : Fin 3 → ZMod 2,
      y - split4 (f, 0) = split4 (![y 0, y 1, y 2] + f, y 3) := fun f => by
    have hneg : ∀ z : ZMod 2, -z = z := fun z => by
      rcases F2.eq_zero_or_eq_one z with h | h <;> rw [h] <;> decide
    funext i
    fin_cases i
    · change y 0 - f 0 = y 0 + f 0; rw [sub_eq_add_neg, hneg]
    · change y 1 - f 1 = y 1 + f 1; rw [sub_eq_add_neg, hneg]
    · change y 2 - f 2 = y 2 + f 2; rw [sub_eq_add_neg, hneg]
    · change y 3 - 0 = y 3; simp
  have hsum :
      (∑ x : Fin 4 → ZMod 2,
        (∑ f with colMap zmod2_add_self mixBlock f = x, piBern p 3 f) * mixDist a (y - x)) =
      ∑ f : Fin 3 → ZMod 2, piBern p 3 f * mixDist a (y - split4 (f, 0)) := by
    calc (∑ x : Fin 4 → ZMod 2,
            (∑ f with colMap zmod2_add_self mixBlock f = x, piBern p 3 f) * mixDist a (y - x))
        = ∑ x : Fin 4 → ZMod 2,
            ∑ f with split4 (f, 0) = x, piBern p 3 f * mixDist a (y - split4 (f, 0)) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_mul]
          simp only [hcol]
          refine Finset.sum_congr rfl fun f hf => ?_
          rw [(Finset.mem_filter.mp hf).2]
      _ = ∑ f : Fin 3 → ZMod 2, piBern p 3 f * mixDist a (y - split4 (f, 0)) := by
          rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
  rw [hsum]
  simp_rw [hsub]
  by_cases hy3 : y 3 = 0
  · simp only [hy3, ↓reduceIte]
    have hterm : ∀ f : Fin 3 → ZMod 2,
        mixDist a (split4 (![y 0, y 1, y 2] + f, 0)) = a / 8 := fun f => by
      simp [mixDist, split4_last]
    simp_rw [hterm, ← Finset.sum_mul, sum_piBern, one_mul]
  · simp only [hy3, ↓reduceIte]
    have hy3_1 : y 3 = 1 := by
      rcases F2.eq_zero_or_eq_one (y 3) with hv | hv
      · exact absurd hv hy3
      · exact hv
    have hterm : ∀ f : Fin 3 → ZMod 2,
        mixDist a (split4 (![y 0, y 1, y 2] + f, y 3)) =
          if f = ![y 0, y 1, y 2] then 1 - a else 0 := fun f => by
      rw [hy3_1]
      have heq : (![y 0, y 1, y 2] + f = 0) ↔ (f = ![y 0, y 1, y 2]) := by
        constructor
        · intro h
          calc f = ![y 0, y 1, y 2] + (![y 0, y 1, y 2] + f) := by
                rw [← add_assoc, zmod2_add_self, zero_add]
            _ = ![y 0, y 1, y 2] := by rw [h, add_zero]
        · intro h; rw [h, zmod2_add_self]
      simp only [mixDist, split4_last, one_ne_zero, ↓reduceIte, split4_eq_mixCoset_iff, heq]
    simp_rw [hterm, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq']
    simp [mul_comm]

/-- Exact Bayes error before the step: `Λ(P_a) = a / 2` (Example `ex:mix`). -/
theorem lam_mixDist {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    lam mixShift (mixDist a) = a / 2 := by
  unfold lam
  rw [← Fintype.sum_equiv split4 _ _ (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_comm,
    sum_zmod2]
  have hsh : ∀ u b, split4 (u, b) + mixShift = split4 (u + fun _ => 1, b) := fun u b => by
    funext i; fin_cases i <;> simp [split4, mixShift]
  have h0 : ∀ u : Fin 3 → ZMod 2,
      min (mixDist a (split4 (u, 0))) (mixDist a (split4 (u, 0) + mixShift)) = a / 8 :=
    fun u => by rw [hsh]; simp [mixDist, split4_last]
  have h1 : ∀ u : Fin 3 → ZMod 2,
      min (mixDist a (split4 (u, 1))) (mixDist a (split4 (u, 1) + mixShift)) = 0 := fun u => by
    rw [hsh]
    by_cases hu : u = 0
    · subst hu
      have hne3 : split4 (fun _ => 1, 1) ≠ mixCoset := by
        rw [ne_eq, split4_eq_mixCoset_iff]
        intro h
        have h0 := congrFun h 0
        revert h0; decide
      have heq : split4 (0, 1) = mixCoset := (split4_eq_mixCoset_iff 0).mpr rfl
      have hm1 : mixDist a (split4 (0, 1)) = 1 - a := by
        unfold mixDist; rw [split4_last, heq]; simp
      have hm2 : mixDist a (split4 ((0 : Fin 3 → ZMod 2) + fun _ => 1, 1)) = 0 := by
        rw [zero_add]; unfold mixDist; rw [split4_last]; simp [hne3]
      rw [hm1, hm2, min_eq_right (by linarith)]
    · have hne3 : split4 (u, 1) ≠ mixCoset := by
        rw [ne_eq, split4_eq_mixCoset_iff]; exact hu
      have hm1 : mixDist a (split4 (u, 1)) = 0 := by
        unfold mixDist; rw [split4_last]; simp [hne3]
      have hnonneg : 0 ≤ mixDist a (split4 (u + fun _ => 1, 1)) := mixDist_nonneg ha0 ha1 _
      rw [hm1, min_eq_left hnonneg]
  simp [h0, h1]
  ring

/-- Exact Bayes error after the step: `Λ(P_a * N_B) = a / 2 + (1 - a) μ₃` (Example `ex:mix`). -/
theorem lam_stepNoise_mixDist {p a : ℝ} (_ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    lam mixShift (stepNoise p mixBlock (mixDist a)) = a / 2 + (1 - a) * mu p 3 := by
  unfold lam
  rw [← Fintype.sum_equiv split4 _ _ (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_comm,
    sum_zmod2]
  have hsh : ∀ u b, split4 (u, b) + mixShift = split4 (u + fun _ => 1, b) := fun u b => by
    funext i; fin_cases i <;> simp [split4, mixShift]
  have h0 : ∀ u : Fin 3 → ZMod 2,
      min (stepNoise p mixBlock (mixDist a) (split4 (u, 0)))
        (stepNoise p mixBlock (mixDist a) (split4 (u, 0) + mixShift)) = a / 8 := fun u => by
    rw [hsh, mixDist_after_step, mixDist_after_step]
    simp [split4_last]
  have h1 : ∀ u : Fin 3 → ZMod 2,
      min (stepNoise p mixBlock (mixDist a) (split4 (u, 1)))
        (stepNoise p mixBlock (mixDist a) (split4 (u, 1) + mixShift)) =
        (1 - a) * min (piBern p 3 u) (piBern p 3 (u + fun _ => 1)) := fun u => by
    rw [hsh, mixDist_after_step, mixDist_after_step]
    have hi1 : ![split4 (u, 1) 0, split4 (u, 1) 1, split4 (u, 1) 2] = u := by
      funext i; fin_cases i <;> rfl
    have hi2 : ![split4 (u + fun _ => 1, 1) 0, split4 (u + fun _ => 1, 1) 1,
        split4 (u + fun _ => 1, 1) 2] = u + fun _ => 1 := by
      funext i; fin_cases i <;> rfl
    simp only [split4_last, one_ne_zero, ↓reduceIte, hi1, hi2]
    exact (mul_min_of_nonneg _ _ (by linarith)).symm
  simp_rw [h0, h1, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  unfold mu lam
  ring

/-- Exact entropy production of `P_a`: `H(P_a * N_B) - H(P_a) = (1 - a) * (3 * h(p))`
(Example `ex:mix`). -/
theorem entropy_diff_mixDist {p a : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ha1 : a < 1) :
    shannonEntropy (stepNoise p mixBlock (mixDist a)) - shannonEntropy (mixDist a) =
      (1 - a) * (3 * binEntropy p) := by
  have h1a : 0 < 1 - a := by linarith
  have h1p : 0 < 1 - p := by linarith
  unfold shannonEntropy
  have hsplit_sum : ∀ g : (Fin 4 → ZMod 2) → ℝ,
      ∑ y : Fin 4 → ZMod 2, g y =
        (∑ u : Fin 3 → ZMod 2, g (split4 (u, 0))) +
        (∑ u : Fin 3 → ZMod 2, g (split4 (u, 1))) := fun g => by
    rw [← Fintype.sum_equiv split4 _ _ (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_comm,
      sum_zmod2]
  rw [hsplit_sum (fun y => Real.negMulLog (stepNoise p mixBlock (mixDist a) y)),
    hsplit_sum (fun y => Real.negMulLog (mixDist a y))]
  have hW : ∀ u : Fin 3 → ZMod 2,
      stepNoise p mixBlock (mixDist a) (split4 (u, 0)) = mixDist a (split4 (u, 0)) := fun u => by
    rw [mixDist_after_step]; simp [mixDist, split4_last]
  simp_rw [hW]
  have hbefore :
      ∑ u : Fin 3 → ZMod 2, Real.negMulLog (mixDist a (split4 (u, 1))) =
        Real.negMulLog (1 - a) := by
    have h1 : ∀ u : Fin 3 → ZMod 2,
        Real.negMulLog (mixDist a (split4 (u, 1))) =
          if u = 0 then Real.negMulLog (1 - a) else 0 := fun u => by
      by_cases hu : u = 0
      · simp [mixDist, split4_last, split4_eq_mixCoset_iff, hu]
      · simp [mixDist, split4_last, split4_eq_mixCoset_iff, hu, Real.negMulLog_zero]
    simp [h1]
  have hafter :
      ∑ u : Fin 3 → ZMod 2, Real.negMulLog (stepNoise p mixBlock (mixDist a) (split4 (u, 1))) =
        Real.negMulLog (1 - a) +
          (1 - a) * ∑ u : Fin 3 → ZMod 2, Real.negMulLog (piBern p 3 u) := by
    have hterm : ∀ u : Fin 3 → ZMod 2,
        Real.negMulLog (stepNoise p mixBlock (mixDist a) (split4 (u, 1))) =
          piBern p 3 u * Real.negMulLog (1 - a) + (1 - a) * Real.negMulLog (piBern p 3 u) := by
      intro u
      rw [mixDist_after_step]
      have hi : ![split4 (u, 1) 0, split4 (u, 1) 1, split4 (u, 1) 2] = u := by
        funext i; fin_cases i <;> rfl
      simp only [split4_last, one_ne_zero, ↓reduceIte, hi]
      have hpi : 0 < piBern p 3 u :=
        Finset.prod_pos fun i _ => by split_ifs <;> linarith
      unfold Real.negMulLog
      rw [Real.log_mul h1a.ne' hpi.ne']
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, sum_piBern,
      one_mul]
  have hH3 : ∑ u : Fin 3 → ZMod 2, Real.negMulLog (piBern p 3 u) = 3 * binEntropy p := by
    let e : (ZMod 2 × ZMod 2 × ZMod 2) ≃ (Fin 3 → ZMod 2) :=
      { toFun := fun ⟨b₀, b₁, b₂⟩ => ![b₀, b₁, b₂]
        invFun := fun u => (u 0, u 1, u 2)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun u => by funext i; fin_cases i <;> rfl }
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
    simp only [Fintype.sum_prod_type, sum_zmod2, e, Equiv.coe_fn_mk, piBern,
      Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ↓reduceIte, one_ne_zero]
    unfold binEntropy Real.negMulLog
    have hmul : ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z →
        -(x * y * z) * Real.log (x * y * z) =
          -(x * y * z) * (Real.log x + Real.log y + Real.log z) := fun x y z hx hy hz => by
      rw [Real.log_mul (mul_pos hx hy).ne' hz.ne', Real.log_mul hx.ne' hy.ne']
    rw [hmul (1 - p) (1 - p) (1 - p) h1p h1p h1p,
      hmul (1 - p) (1 - p) p h1p h1p hp0,
      hmul (1 - p) p (1 - p) h1p hp0 h1p,
      hmul (1 - p) p p h1p hp0 hp0,
      hmul p (1 - p) (1 - p) hp0 h1p h1p,
      hmul p (1 - p) p hp0 h1p hp0,
      hmul p p (1 - p) hp0 hp0 h1p,
      hmul p p p hp0 hp0 hp0]
    ring
  rw [hbefore, hafter, hH3]
  ring

/-- The block `mixBlock` sums to `mixShift` and is `ZMod 2`-linearly independent. -/
theorem mixBlock_sum : ∑ j : Fin 3, mixBlock j = mixShift := by
  funext i; fin_cases i <;> decide

theorem mixBlock_linearIndependent : LinearIndependent (ZMod 2) mixBlock := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have hi := congrFun hg j.castSucc
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mixBlock, Pi.single_apply,
    Pi.zero_apply] at hi
  fin_cases j <;> simpa [Fin.sum_univ_three] using hi

/-- **Example `ex:mix` (Refutation of the per-step `Λ` conjecture, R2)**
(`docs/new-results/bgh-log-clifford.tex`): for EVERY `c > 0` and EVERY `C ≥ 0`, there exist
`p ∈ (0, 1 / 2)` and a probability distribution `P` on `Fin 4 → ZMod 2` such that for the
linearly independent block `mixBlock` summing to `mixShift`,
`Λ(P * N_B) - Λ(P) < c * p * exp (-C * (H(P * N_B) - H(P)) / p) * (1 - 2 Λ(P))`. -/
theorem perStep_lam_conjecture_false {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) :
    ∃ (p : ℝ) (P : (Fin 4 → ZMod 2) → ℝ),
      0 < p ∧ p < 1 / 2 ∧ (∀ y, 0 ≤ P y) ∧ (∑ y, P y = 1) ∧
      lam mixShift (stepNoise p mixBlock P) - lam mixShift P <
        c * p * Real.exp (-(C * (shannonEntropy (stepNoise p mixBlock P) - shannonEntropy P) / p)) *
          (1 - 2 * lam mixShift P) := by
  let p' : ℝ := min (1 / 4) (c / 7)
  have hp'0 : 0 < p' := lt_min (by norm_num) (by positivity)
  have hp'1 : p' < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have hp'c : 3 * p' < c / 2 := by
    have : p' ≤ c / 7 := min_le_right _ _
    linarith
  have hbp0 : 0 ≤ binEntropy p' := by
    unfold binEntropy
    exact add_nonneg (Real.negMulLog_nonneg hp'0.le (by linarith))
      (Real.negMulLog_nonneg (by linarith) (by linarith))
  let K : ℝ := C * (3 * binEntropy p') / p'
  have hK0 : 0 ≤ K := by positivity
  let a : ℝ := 1 - 1 / (2 * (K + 1))
  have ha0 : 0 ≤ a := by
    have : 1 / (2 * (K + 1)) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    linarith
  have ha1 : a < 1 := by
    have : 0 < 1 / (2 * (K + 1)) := by positivity
    linarith
  refine ⟨p', mixDist a, hp'0, hp'1, mixDist_nonneg ha0 ha1.le, sum_mixDist a, ?_⟩
  rw [lam_stepNoise_mixDist ha0 ha1.le, lam_mixDist ha0 ha1.le,
    entropy_diff_mixDist hp'0 (by linarith) ha1, mu_three hp'0.le hp'1.le]
  have h1a : 0 < 1 - a := by linarith
  have h1a_eq : 1 - a = 1 / (2 * (K + 1)) := by simp [a]
  have hexp_ge : (1 / 2 : ℝ) ≤ Real.exp (-(C * ((1 - a) * (3 * binEntropy p')) / p')) := by
    have harg : C * ((1 - a) * (3 * binEntropy p')) / p' = (1 - a) * K := by
      simp only [K]; ring
    rw [harg, h1a_eq]
    have hle : 1 / (2 * (K + 1)) * K ≤ 1 / 2 := by
      rw [one_div_mul_eq_div, div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have h1 := Real.add_one_le_exp (-(1 / (2 * (K + 1)) * K))
    linarith
  have hmu_lt : 3 * p' ^ 2 - 2 * p' ^ 3 < (c / 2) * p' := by
    have h1 : 3 * p' ^ 2 - 2 * p' ^ 3 < 3 * p' ^ 2 := by nlinarith [pow_pos hp'0 3]
    have h2 : 3 * p' ^ 2 < (c / 2) * p' := by nlinarith
    linarith
  have hstep1 : (1 - a) * (3 * p' ^ 2 - 2 * p' ^ 3) < (1 - a) * ((c / 2) * p') :=
    mul_lt_mul_of_pos_left hmu_lt h1a
  have hstep2 : (1 - a) * ((c / 2) * p') ≤
      c * p' * Real.exp (-(C * ((1 - a) * (3 * binEntropy p')) / p')) * (1 - 2 * (a / 2)) := by
    have : 1 - 2 * (a / 2) = 1 - a := by ring
    rw [this]
    have hcp0 : 0 ≤ c * p' := by positivity
    have hmul := mul_le_mul_of_nonneg_left hexp_ge (mul_nonneg h1a.le hcp0)
    linarith
  linarith

end ExampleMix

/-! ### Proposition `prop:partial`(b): Conditional variance identity for `β - β'` -/

section CondVarIdentity

variable {V : Type*} [AddCommGroup V] [Fintype V]

/-- The `t`-symmetrized law `Pbar(y) = (P(y) + P(y + t)) / 2`. -/
noncomputable def symLaw (t : V) (P : V → ℝ) (y : V) : ℝ :=
  (P y + P (y + t)) / 2

/-- The posterior bias `Δ(y) = (P(y) - P(y + t)) / (P(y) + P(y + t))` (`0` where the denominator
vanishes). -/
noncomputable def postBias (t : V) (P : V → ℝ) (y : V) : ℝ :=
  if P y + P (y + t) = 0 then 0 else (P y - P (y + t)) / (P y + P (y + t))

omit [Fintype V] in
lemma symLaw_mul_postBias {t : V} {P : V → ℝ} (hP : ∀ y, 0 ≤ P y) (y : V) :
    symLaw t P y * postBias t P y = (P y - P (y + t)) / 2 := by
  unfold symLaw postBias
  by_cases h0 : P y + P (y + t) = 0
  · have h1 : P y = 0 := by linarith [hP y, hP (y + t)]
    have h2 : P (y + t) = 0 := by linarith [hP y, hP (y + t)]
    simp [h1, h2]
  · rw [ite_eq_right h0]
    field_simp [h0]

omit [Fintype V] in
lemma symLaw_mul_postBias_sq {t : V} {P : V → ℝ} (y : V) :
    symLaw t P y * postBias t P y ^ 2 = (1 / 2) * ((P y - P (y + t)) ^ 2 / (P y + P (y + t))) := by
  unfold symLaw postBias
  by_cases h0 : P y + P (y + t) = 0
  · simp [h0]
  · rw [ite_eq_right h0]
    field_simp [h0]

/-- `β_t(P) = E_{X ∼ Pbar}[Δ(X)²]`. -/
theorem leCam_eq_expected_sq_postBias {t : V} {P : V → ℝ} :
    leCam t P = ∑ x : V, symLaw t P x * postBias t P x ^ 2 := by
  unfold leCam
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => (symLaw_mul_postBias_sq x).symm

/-- `conv (symLaw t P) Q = symLaw t (conv P Q)` for every `t` (`t + t = 0`). -/
lemma conv_symLaw {t : V} (ht : t + t = 0) (P Q : V → ℝ) (z : V) :
    conv (symLaw t P) Q z = symLaw t (conv P Q) z := by
  obtain ⟨h1, _, h3⟩ := conv_shift_sums ht P Q z
  change ∑ x, (P x + P (x + t)) / 2 * Q (z - x) = (conv P Q z + conv P Q (z + t)) / 2
  rw [h3, conv]
  have h : ∑ x, (P x + P (x + t)) / 2 * Q (z - x) =
      (∑ x, P x * Q (z - x) + ∑ x, P (x + t) * Q (z - x)) / 2 := by
    rw [← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [h, h1]

/-- Conditional expectation identity: `∑ x, Pbar(x) Q(z - x) Δ(x) = (Pbar * Q)(z) Δ'(z)`. -/
lemma sum_symLaw_mul_postBias_eq {t : V} (ht : t + t = 0) {P Q : V → ℝ}
    (hP : ∀ y, 0 ≤ P y) (hQ : ∀ y, 0 ≤ Q y) (z : V) :
    ∑ x : V, symLaw t P x * Q (z - x) * postBias t P x =
      symLaw t (conv P Q) z * postBias t (conv P Q) z := by
  have hPQ : ∀ y, 0 ≤ conv P Q y := fun y =>
    Finset.sum_nonneg fun x _ => mul_nonneg (hP x) (hQ (y - x))
  rw [symLaw_mul_postBias hPQ z]
  obtain ⟨h1, _, h3⟩ := conv_shift_sums ht P Q z
  rw [h3]
  have hterm : ∀ x : V, symLaw t P x * Q (z - x) * postBias t P x =
      (P x * Q (z - x) - P (x + t) * Q (z - x)) * (2 : ℝ)⁻¹ := fun x => by
    calc symLaw t P x * Q (z - x) * postBias t P x
        = (symLaw t P x * postBias t P x) * Q (z - x) := by ring
      _ = ((P x - P (x + t)) / 2) * Q (z - x) := by rw [symLaw_mul_postBias hP x]
      _ = (P x * Q (z - x) - P (x + t) * Q (z - x)) * (2 : ℝ)⁻¹ := by ring
  simp_rw [hterm, ← Finset.sum_mul, Finset.sum_sub_distrib, h1, conv, div_eq_mul_inv]

/-- **Proposition `prop:partial`(b)** (`docs/new-results/bgh-log-clifford.tex`): for independent
`X ∼ Pbar` and `F ∼ Q` (`∑ Q = 1`) and any involution `t` (`t + t = 0`),
`β_t(P) - β_t(P * Q) = E[Var(Δ(X) | X + F)] = ∑_{z, x} Pbar(x) Q(z - x) (Δ(x) - Δ'(z))²`. -/
theorem leCam_sub_conv_eq_expected_condVar {t : V} (ht : t + t = 0) {P Q : V → ℝ}
    (hP : ∀ y, 0 ≤ P y) (hQ : ∀ y, 0 ≤ Q y) (hQ1 : ∑ y, Q y = 1) :
    leCam t P - leCam t (conv P Q) =
      ∑ z : V, ∑ x : V,
        symLaw t P x * Q (z - x) * (postBias t P x - postBias t (conv P Q) z) ^ 2 := by
  rw [leCam_eq_expected_sq_postBias, leCam_eq_expected_sq_postBias]
  have hexp : ∀ z : V,
      ∑ x : V, symLaw t P x * Q (z - x) * (postBias t P x - postBias t (conv P Q) z) ^ 2 =
      (∑ x : V, symLaw t P x * Q (z - x) * postBias t P x ^ 2) -
        symLaw t (conv P Q) z * postBias t (conv P Q) z ^ 2 := fun z => by
    have h1 : ∀ x : V,
        symLaw t P x * Q (z - x) * (postBias t P x - postBias t (conv P Q) z) ^ 2 =
        symLaw t P x * Q (z - x) * postBias t P x ^ 2 -
          2 * postBias t (conv P Q) z * (symLaw t P x * Q (z - x) * postBias t P x) +
          postBias t (conv P Q) z ^ 2 * (symLaw t P x * Q (z - x)) := fun x => by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_symLaw_mul_postBias_eq ht hP hQ z]
    have hbar : ∑ x : V, symLaw t P x * Q (z - x) = symLaw t (conv P Q) z := conv_symLaw ht P Q z
    rw [hbar]
    ring
  simp_rw [hexp, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hpull : ∑ z : V, symLaw t P x * Q (z - x) * postBias t P x ^ 2 =
      symLaw t P x * postBias t P x ^ 2 * ∑ z : V, Q (z - x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => by ring
  rw [hpull, sum_sub_shift Q x, hQ1, mul_one]

/-- **Proposition `prop:partial`(b) for a protocol noise layer `stepNoise p M`**:
`β_t(P) - β_t(P * N_M) = E[Var(Δ(X) | X + F)]` with `X ∼ Pbar` and `F ∼ layerLaw p M`. -/
theorem leCam_sub_stepNoise_eq_expected_condVar [DecidableEq V] (h2 : ∀ x : V, x + x = 0)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n : ℕ} (M : Fin n → V) (t : V)
    {P : V → ℝ} (hP : ∀ y, 0 ≤ P y) :
    leCam t P - leCam t (stepNoise p M P) =
      ∑ z : V, ∑ x : V,
        symLaw t P x * layerLaw p M (z - x) *
          (postBias t P x - postBias t (stepNoise p M P) z) ^ 2 := by
  have hQ0 : ∀ y, 0 ≤ layerLaw p M y :=
    stepNoise_nonneg hp0 hp1 M fun y => by unfold deltaZero; split_ifs <;> norm_num
  have hQ1 : ∑ y : V, layerLaw p M y = 1 := by
    unfold layerLaw
    rw [sum_stepNoise]
    simp [deltaZero]
  rw [stepNoise_eq_conv h2 p M P]
  exact leCam_sub_conv_eq_expected_condVar (h2 t) hP hQ0 hQ1

end CondVarIdentity

/-! ### Theorem `thm:cond`: Full `T`, windowed form, and `O(n / (p log(n / ε)))` upper bound -/

section ConditionalTheorem

/-- **Theorem `thm:cond` (windowed form)** (`docs/new-results/bgh-log-clifford.tex`): if `m ≥ 1`
consecutive `K`-step windows (`K ≥ 1`) satisfy
`β (k + 1) ≤ β k * (1 - c * p * K * exp (-C * e k / (p * K)))` with `∑ e k ≤ E` and
`(1 - β m) / 4 ≤ ε < 1 / 8`, then `(m * K) * log (c * p * (m * K) / (8 * ε)) ≤ C * E / p`. -/
theorem storage_bound_of_window {m K : ℕ} (hm : 0 < m) (hK : 0 < K) {β e : ℕ → ℝ}
    {c C p E ε : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hp : 0 < p) (hcpK : c * p * K ≤ 1)
    (hβ0 : β 0 ≤ 1) (he : ∀ k, 0 ≤ e k)
    (hstep : ∀ k < m, β (k + 1) ≤ β k * (1 - c * p * K * exp (-(C * e k / (p * K)))))
    (hE : ∑ k ∈ Finset.range m, e k ≤ E) (hε : (1 - β m) / 4 ≤ ε) (hε8 : ε < 1 / 8) :
    ((m * K : ℕ) : ℝ) * log (c * p * ((m * K : ℕ) : ℝ) / (8 * ε)) ≤ C * E / p := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hpK : 0 < p * (K : ℝ) := mul_pos hp hKpos
  have hcpK' : c * (p * (K : ℝ)) ≤ 1 := by linarith
  have hstep' : ∀ k < m,
      β (k + 1) ≤ β k * (1 - c * (p * (K : ℝ)) * exp (-(C * e k / (p * (K : ℝ))))) := by
    intro k hk
    have h1 := hstep k hk
    have heq : c * p * (K : ℝ) = c * (p * (K : ℝ)) := by ring
    rwa [← heq]
  have h := storage_bound_of_step hm hc hC hpK hcpK' hβ0 he hstep' hE hε hε8
  have hmul := mul_le_mul_of_nonneg_right h hKpos.le
  have hL : (m : ℝ) * log (c * (p * (K : ℝ)) * (m : ℝ) / (8 * ε)) * (K : ℝ) =
      ((m * K : ℕ) : ℝ) * log (c * p * ((m * K : ℕ) : ℝ) / (8 * ε)) := by
    have harg : c * (p * (K : ℝ)) * (m : ℝ) / (8 * ε) =
        c * p * ((m * K : ℕ) : ℝ) / (8 * ε) := by rw [Nat.cast_mul]; ring
    rw [harg, Nat.cast_mul]; ring
  have hR : C * E / (p * (K : ℝ)) * (K : ℝ) = C * E / p := by
    field_simp [hp.ne', hKpos.ne']
  linarith

/-- **Theorem `thm:cond` (combining `T ≤ 3 T'` with the per-step bound)**: if `T' ≥ T / 3`
damaged steps satisfy `T' * log (c * p * T' / (8 * ε)) ≤ C * E / p`, then
`T * log (c * p * T / (24 * ε)) ≤ 3 * C * E / p`. -/
theorem clifford_storage_bound_of_third {T T' : ℕ} (h3 : T ≤ 3 * T')
    {c C p E ε : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hp : 0 < p) (hE : 0 ≤ E) (hε : 0 < ε)
    (hbound : (T' : ℝ) * log (c * p * (T' : ℝ) / (8 * ε)) ≤ C * E / p) :
    (T : ℝ) * log (c * p * (T : ℝ) / (24 * ε)) ≤ 3 * C * E / p := by
  by_cases hlog : log (c * p * (T : ℝ) / (24 * ε)) ≤ 0
  · have hT0 : 0 ≤ (T : ℝ) := Nat.cast_nonneg T
    have hL : (T : ℝ) * log (c * p * (T : ℝ) / (24 * ε)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hT0 hlog
    have hR : 0 ≤ 3 * C * E / p := by positivity
    linarith
  · push Not at hlog
    have hTpos : 0 < (T : ℝ) := by
      by_contra h
      push Not at h
      have hT0 : (T : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg T)
      rw [hT0] at hlog; simp at hlog
    have h3R : (T : ℝ) / 3 ≤ (T' : ℝ) := by
      have : (T : ℝ) ≤ 3 * (T' : ℝ) := by exact_mod_cast h3
      linarith
    have harg_pos : 0 < c * p * (T : ℝ) / (24 * ε) := by positivity
    have harg_eq : c * p * ((T : ℝ) / 3) / (8 * ε) = c * p * (T : ℝ) / (24 * ε) := by ring
    have harg_le : c * p * (T : ℝ) / (24 * ε) ≤ c * p * (T' : ℝ) / (8 * ε) := by
      rw [← harg_eq]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3R (by positivity))
        (by positivity)
    have hlog_le : log (c * p * (T : ℝ) / (24 * ε)) ≤ log (c * p * (T' : ℝ) / (8 * ε)) :=
      Real.log_le_log harg_pos harg_le
    have hprod : ((T : ℝ) / 3) * log (c * p * (T : ℝ) / (24 * ε)) ≤
        (T' : ℝ) * log (c * p * (T' : ℝ) / (8 * ε)) :=
      mul_le_mul h3R hlog_le hlog.le (by positivity)
    have h3CE : 3 * (C * E / p) = 3 * C * E / p := by ring
    linarith

/-- **Theorem `thm:cond` (asymptotic `O(n / (p log(n / ε)))` upper bound)**: for any `c > 0`
and `C`, there exist constants `A > 0` and `N₀ ≥ 2` such that whenever `n ≥ 1`,
`n / ε ≥ N₀`, `p > 0`, `ε > 0`, and `T_eff : ℝ` (`0 ≤ T_eff`) satisfies
`T_eff * log (c * p * T_eff / (24 * ε)) ≤ 3 * C * (2 * n * log 2) / p`, we have
`T_eff ≤ A * n / (p * log (n / ε))`. -/
theorem clifford_storage_time_theta_upper {c C : ℝ} (hc : 0 < c) :
    ∃ (A N₀ : ℝ), 0 < A ∧ 2 ≤ N₀ ∧
      ∀ {n : ℕ} {p ε T_eff : ℝ},
        1 ≤ n → 0 < p → 0 < ε → 0 ≤ T_eff → N₀ ≤ (n : ℝ) / ε →
        T_eff * log (c * p * T_eff / (24 * ε)) ≤ 3 * C * (2 * (n : ℝ) * log 2) / p →
        T_eff ≤ A * (n : ℝ) / (p * log ((n : ℝ) / ε)) := by
  let N₀ : ℝ := max (Real.exp 2) ((96 / c) ^ 4)
  let A : ℝ := max 1 (12 * C * Real.log 2)
  refine ⟨A, N₀, by positivity, ?_, ?_⟩
  · have h2 : (2 : ℝ) ≤ Real.exp 2 := by have := Real.add_one_le_exp (2 : ℝ); linarith
    exact h2.trans (le_max_left _ _)
  · intro n p ε T_eff hn hp hε hT0 hN₀ hbound
    set x : ℝ := (n : ℝ) / ε
    have hx_pos : 0 < x := by
      have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    have hlog_pos : 0 < Real.log x := by
      have hge : Real.exp 2 ≤ x := (le_max_left _ _).trans hN₀
      have : 2 ≤ Real.log x := by
        calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
          _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 2) hge
      linarith
    by_cases hbig : T_eff ≤ (n : ℝ) / (p * Real.log x)
    · have hA1 : 1 ≤ A := le_max_left _ _
      have hpos : 0 ≤ (n : ℝ) / (p * Real.log x) := by positivity
      have h1 : (n : ℝ) / (p * Real.log x) ≤ A * (n : ℝ) / (p * Real.log x) := by
        rw [mul_div_assoc]; exact le_mul_of_one_le_left hpos hA1
      exact hbig.trans h1
    · push Not at hbig
      have hN₀_le : (96 / c) ^ 4 ≤ x := (le_max_right _ _).trans hN₀
      have hlogx_le : Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
        have h1 : Real.log (x ^ (1 / 4 : ℝ)) ≤ x ^ (1 / 4 : ℝ) :=
          le_trans (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos _)) (by linarith)
        rw [Real.log_rpow hx_pos] at h1
        linarith
      have hx14 : 96 / c ≤ x ^ (1 / 4 : ℝ) := by
        have h1 : ((96 / c) ^ 4) ^ (1 / 4 : ℝ) ≤ x ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hN₀_le (by norm_num)
        have h2 : ((96 / c) ^ 4) ^ (1 / 4 : ℝ) = 96 / c := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        rwa [h2] at h1
      have hsqrt_le : Real.sqrt x ≤ (c / 24) * x / Real.log x := by
        rw [le_div_iff₀ hlog_pos, Real.sqrt_eq_rpow]
        have hpow : x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) = x := by
          rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; norm_num
        have h1 : x ^ (1 / 2 : ℝ) * Real.log x ≤ x ^ (1 / 2 : ℝ) * (4 * x ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlogx_le (Real.rpow_nonneg hx_pos.le _)
        have h2 : x ^ (1 / 2 : ℝ) * (4 * x ^ (1 / 4 : ℝ)) ≤ (c / 24) * x := by
          have h0 : 0 ≤ x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) := by positivity
          have hc96 : 4 ≤ (c / 24) * x ^ (1 / 4 : ℝ) := by
            have := mul_le_mul_of_nonneg_left hx14 (by positivity : (0 : ℝ) ≤ c / 24)
            have hmul : (c / 24) * (96 / c) = 4 := by field_simp [hc.ne']; ring
            linarith
          calc x ^ (1 / 2 : ℝ) * (4 * x ^ (1 / 4 : ℝ))
              = 4 * (x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ)) := by ring
            _ ≤ ((c / 24) * x ^ (1 / 4 : ℝ)) * (x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ)) :=
                mul_le_mul_of_nonneg_right hc96 h0
            _ = (c / 24) * (x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ)) := by ring
            _ = (c / 24) * x := by rw [hpow]
        exact h1.trans h2
      have harg : Real.sqrt x ≤ c * p * T_eff / (24 * ε) := by
        have h1 : (c / 24) * x / Real.log x < c * p * T_eff / (24 * ε) := by
          have h2 : (n : ℝ) / Real.log x < p * T_eff := by
            rw [div_lt_iff₀ hlog_pos]
            rw [div_lt_iff₀ (mul_pos hp hlog_pos)] at hbig
            linarith
          have h3 : (c / (24 * ε)) * ((n : ℝ) / Real.log x) < (c / (24 * ε)) * (p * T_eff) :=
            mul_lt_mul_of_pos_left h2 (by positivity)
          calc (c / 24) * x / Real.log x
              = (c / (24 * ε)) * ((n : ℝ) / Real.log x) := by simp only [x]; ring
            _ < (c / (24 * ε)) * (p * T_eff) := h3
            _ = c * p * T_eff / (24 * ε) := by ring
        exact hsqrt_le.trans h1.le
      have hlog_arg : Real.log x / 2 ≤ Real.log (c * p * T_eff / (24 * ε)) := by
        calc Real.log x / 2 = Real.log (Real.sqrt x) := (Real.log_sqrt hx_pos.le).symm
          _ ≤ Real.log (c * p * T_eff / (24 * ε)) :=
              Real.log_le_log (Real.sqrt_pos.mpr hx_pos) harg
      have hTlog : T_eff * (Real.log x / 2) ≤ 3 * C * (2 * (n : ℝ) * Real.log 2) / p :=
        (mul_le_mul_of_nonneg_left hlog_arg hT0).trans hbound
      have hTle : T_eff ≤ (12 * C * Real.log 2) * (n : ℝ) / (p * Real.log x) := by
        rw [le_div_iff₀ (mul_pos hp hlog_pos)]
        have hmul := mul_le_mul_of_nonneg_right hTlog hp.le
        rw [div_mul_cancel₀ _ hp.ne'] at hmul
        linarith
      refine hTle.trans (div_le_div_of_nonneg_right ?_ (mul_pos hp hlog_pos).le)
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end ConditionalTheorem

/-! ### Block reduction and classical entropy budget (Theorem `thm:frame`(e),(f)) -/

section BlockReduction

open Real

private lemma neg_mul_log_le_tangent {t c : ℝ} (ht : 0 ≤ t) (hc : 0 < c) :
    -(t * log t) ≤ -(t * log c) + c - t := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · simp [hc.le]
  · have h := Real.log_le_sub_one_of_pos (div_pos hc htpos)
    have hmul := mul_le_mul_of_nonneg_left h htpos.le
    rw [Real.log_div hc.ne' htpos.ne', mul_sub, mul_sub, mul_div_cancel₀ _ htpos.ne',
      mul_one] at hmul
    linarith

/-- Convolution with any probability law `Q` cannot decrease Shannon entropy:
`H(P) ≤ H(P * Q)`. -/
theorem shannonEntropy_le_conv {V : Type*} [AddCommGroup V] [Fintype V]
    {P Q : V → ℝ} (hP0 : ∀ x, 0 ≤ P x) (hQ0 : ∀ x, 0 ≤ Q x) (hQsum : ∑ x, Q x = 1) :
    shannonEntropy P ≤ shannonEntropy (conv P Q) := by
  have hpoint : ∀ y : V,
      ∑ z : V, Q z * (-(P (y - z) * log (P (y - z)))) ≤
        -(conv P Q y * log (conv P Q y)) := by
    intro y
    have hconv : conv P Q y = ∑ z : V, Q z * P (y - z) := by
      rw [conv_comm]; rfl
    have hc0 : 0 ≤ conv P Q y := conv_nonneg hP0 hQ0 y
    rcases eq_or_lt_of_le hc0 with hc_eq | hc_pos
    · rw [← hc_eq, zero_mul, neg_zero]
      have hzero : ∀ z : V, Q z * P (y - z) = 0 := fun z =>
        (Finset.sum_eq_zero_iff_of_nonneg fun w _ => mul_nonneg (hQ0 w) (hP0 (y - w))).mp
          (hconv.symm.trans hc_eq.symm) z (Finset.mem_univ z)
      refine le_of_eq (Finset.sum_eq_zero fun z _ => ?_)
      rcases mul_eq_zero.mp (hzero z) with hq | hp
      · simp [hq]
      · simp [hp]
    · calc ∑ z : V, Q z * (-(P (y - z) * log (P (y - z))))
          ≤ ∑ z : V, Q z * (-(P (y - z) * log (conv P Q y)) + conv P Q y - P (y - z)) :=
            Finset.sum_le_sum fun z _ =>
              mul_le_mul_of_nonneg_left (neg_mul_log_le_tangent (hP0 (y - z)) hc_pos) (hQ0 z)
        _ = -(∑ z : V, Q z * P (y - z)) * log (conv P Q y) +
            conv P Q y * (∑ z : V, Q z) - ∑ z : V, Q z * P (y - z) := by
            simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
              Finset.mul_sum]
            congr 1
            · congr 1
              · rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun z _ => by ring
              · refine Finset.sum_congr rfl fun z _ => by ring
        _ = -(conv P Q y * log (conv P Q y)) := by
            rw [← hconv, hQsum, mul_one]; ring
  calc shannonEntropy P
      = (∑ z : V, Q z) * shannonEntropy P := by rw [hQsum, one_mul]
    _ = ∑ z : V, Q z * ∑ y : V, -(P (y - z) * log (P (y - z))) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun z _ => ?_
        congr 1
        unfold shannonEntropy
        simp only [Real.negMulLog, neg_mul]
        exact (sum_sub_shift (fun u => -(P u * log (P u))) z).symm
    _ = ∑ y : V, ∑ z : V, Q z * (-(P (y - z) * log (P (y - z)))) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    _ ≤ ∑ y : V, -(conv P Q y * log (conv P Q y)) :=
        Finset.sum_le_sum fun y _ => hpoint y
    _ = shannonEntropy (conv P Q) := by
        unfold shannonEntropy; simp only [Real.negMulLog, neg_mul]

/-- Upper bound on Shannon entropy by `log |V|`. -/
theorem shannonEntropy_le_log_card {V : Type*} [Fintype V] [Nonempty V]
    {P : V → ℝ} (hP0 : ∀ x, 0 ≤ P x) (hPsum : ∑ x, P x = 1) :
    shannonEntropy P ≤ log (Fintype.card V : ℝ) := by
  set N : ℝ := (Fintype.card V : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hinv : 0 < N⁻¹ := inv_pos.mpr hN
  calc shannonEntropy P
      = ∑ y : V, -(P y * log (P y)) := by unfold shannonEntropy; simp only [Real.negMulLog, neg_mul]
    _ ≤ ∑ y : V, (-(P y * log N⁻¹) + N⁻¹ - P y) :=
        Finset.sum_le_sum fun y _ => neg_mul_log_le_tangent (hP0 y) hinv
    _ = (∑ y : V, P y) * log N + N * N⁻¹ - ∑ y : V, P y := by
        simp only [Real.log_inv, mul_neg, neg_neg, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_mul, N]
    _ = log N := by rw [hPsum, one_mul, mul_inv_cancel₀ hN.ne']; ring

/-- On `Fin r → ZMod 2`, Shannon entropy is at most `r * log 2`. -/
theorem shannonEntropy_le_mul_log_two {r : ℕ} {P : (Fin r → ZMod 2) → ℝ}
    (hP0 : ∀ x, 0 ≤ P x) (hPsum : ∑ x, P x = 1) :
    shannonEntropy P ≤ (r : ℝ) * log 2 := by
  have h := shannonEntropy_le_log_card hP0 hPsum
  have hcard : (Fintype.card (Fin r → ZMod 2) : ℝ) = (2 : ℝ) ^ r := by
    simp [Fintype.card_pi, ZMod.card]
  rw [hcard, Real.log_pow] at h
  exact h

/-- Splitting a noise layer `M : Fin n → V` along any subset `J : Finset (Fin n)` factors
`stepNoise p M P` as `conv (stepNoise p B P) (layerLaw p R)` where `B` lists the columns in `J`
and `R` lists the columns in `Jᶜ`. -/
theorem stepNoise_eq_conv_subset_compl {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
    (h2 : ∀ x : V, x + x = 0) {n : ℕ} (p : ℝ) (M : Fin n → V) (J : Finset (Fin n)) (P : V → ℝ) :
    let B : Fin J.card → V := fun i => M (J.equivFin.symm i).val
    let R : Fin Jᶜ.card → V := fun i => M (Jᶜ.equivFin.symm i).val
    stepNoise p M P = conv (stepNoise p B P) (layerLaw p R) := by
  intro B R
  let fB : Fin J.card → Fin n := fun i => (J.equivFin.symm i).val
  let fR : Fin Jᶜ.card → Fin n := fun i => (Jᶜ.equivFin.symm i).val
  have hfB_inj : Function.Injective fB := fun a b h =>
    J.equivFin.symm.injective (Subtype.ext h)
  have hfR_inj : Function.Injective fR := fun a b h =>
    Jᶜ.equivFin.symm.injective (Subtype.ext h)
  have hnodup_l : (List.finRange n).Nodup := List.nodup_finRange n
  have hnodup_r : ((List.finRange J.card).map fB ++ (List.finRange Jᶜ.card).map fR).Nodup := by
    rw [List.nodup_append]
    refine ⟨(List.nodup_finRange _).map hfB_inj, (List.nodup_finRange _).map hfR_inj, ?_⟩
    intro a ha b hb hab
    subst hab
    rw [List.mem_map] at ha hb
    obtain ⟨i, _, hi⟩ := ha
    obtain ⟨j, _, hj⟩ := hb
    have h1 : a ∈ J := hi ▸ (J.equivFin.symm i).property
    have h2' : a ∈ Jᶜ := hj ▸ (Jᶜ.equivFin.symm j).property
    exact (Finset.mem_compl.mp h2') h1
  have hperm_idx : (List.finRange n).Perm
      ((List.finRange J.card).map fB ++ (List.finRange Jᶜ.card).map fR) := by
    rw [List.perm_ext_iff_of_nodup hnodup_l hnodup_r]
    intro a
    simp only [List.mem_finRange, true_iff, List.mem_append, List.mem_map, true_and]
    by_cases ha : a ∈ J
    · left
      refine ⟨J.equivFin ⟨a, ha⟩, ?_⟩
      simp [fB]
    · right
      have hac : a ∈ Jᶜ := Finset.mem_compl.mpr ha
      refine ⟨Jᶜ.equivFin ⟨a, hac⟩, ?_⟩
      simp [fR]
  have hperm : (List.ofFn M).Perm (List.ofFn B ++ List.ofFn R) := by
    have hmap := hperm_idx.map M
    simpa only [List.ofFn_eq_map, List.map_append, List.map_map, Function.comp_def, B, R, fB, fR]
      using hmap
  calc stepNoise p M P
      = listNoise p (List.ofFn M) P := rfl
    _ = listNoise p (List.ofFn B ++ List.ofFn R) P := listNoise_perm p hperm P
    _ = listNoise p (List.ofFn R) (stepNoise p B P) := listNoise_append p _ _ P
    _ = listNoise p (List.ofFn R) (conv (stepNoise p B P) deltaZero) := by rw [conv_deltaZero]
    _ = conv (stepNoise p B P) (layerLaw p R) := listNoise_conv h2 p (List.ofFn R) _ deltaZero

/-- Data-processing monotonicity of total variation `tv t` under convolution with any probability
law `Q`. -/
theorem tv_conv_le_left {V : Type*} [AddCommGroup V] [Fintype V] (t : V)
    {P Q : V → ℝ} (hPsum : ∑ x, P x = 1) (hQ0 : ∀ x, 0 ≤ Q x) (hQsum : ∑ x, Q x = 1) :
    tv t (conv P Q) ≤ tv t P := by
  have hconv_sum : ∑ y, conv P Q y = 1 := by rw [sum_conv, hPsum, hQsum, mul_one]
  rw [tv_eq_one_sub_two_lam hconv_sum, tv_eq_one_sub_two_lam hPsum]
  have hlam := lam_conv_ge t P hQ0 hQsum
  linarith

/-- **Theorem `thm:frame`(e) (minimal linearly independent block)**
(`docs/new-results/bgh-log-clifford.tex`): if `t` lies in the `ZMod 2`-column span of
`M : Fin n → (Fin r → ZMod 2)`, then there is a subset `J : Finset (Fin n)` of minimum
cardinality with `∑ j ∈ J, M j = t`, and the columns `(M j)_{j ∈ J}` are linearly independent
over `ZMod 2`. -/
theorem exists_minimal_subset_sum_linearIndependent {r n : ℕ}
    (M : Fin n → (Fin r → ZMod 2)) (t : Fin r → ZMod 2)
    (ht : ∃ v : Fin n → ZMod 2, ∑ j : Fin n, v j • M j = t) :
    ∃ J : Finset (Fin n),
      ∑ i : Fin J.card, M (J.equivFin.symm i).val = t ∧
      LinearIndependent (ZMod 2) (fun i : Fin J.card => M (J.equivFin.symm i).val) := by
  classical
  obtain ⟨v, hv⟩ := ht
  let S : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun J => ∑ j ∈ J, M j = t
  have hS : S.Nonempty := by
    refine ⟨Finset.univ.filter fun j => v j = 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [← hv]
    have hterm : ∀ j : Fin n, v j • M j = if v j = 1 then M j else 0 := fun j => by
      rcases F2.eq_zero_or_eq_one (v j) with h0 | h1
      · simp [h0]
      · simp [h1]
    simp_rw [hterm, ← Finset.sum_filter]
  obtain ⟨J, hJmem, hJmin⟩ := Finset.exists_min_image S Finset.card hS
  have hJsum : ∑ j ∈ J, M j = t := (Finset.mem_filter.mp hJmem).2
  let B : Fin J.card → (Fin r → ZMod 2) := fun i => M (J.equivFin.symm i).val
  have hBsum : ∑ i : Fin J.card, B i = t := by
    have h1 : ∑ i : Fin J.card, B i = ∑ x : J, M x.val :=
      Fintype.sum_equiv J.equivFin.symm _ _ fun _ => rfl
    rw [h1, Finset.sum_coe_sort J M, hJsum]
  refine ⟨J, hBsum, Fintype.linearIndependent_iff.mpr ?_⟩
  intro g hg i₀
  by_contra hne
  have hg1 : g i₀ = 1 := (F2.eq_zero_or_eq_one (g i₀)).resolve_left hne
  let emb : Fin J.card ↪ Fin n :=
    ⟨fun i => (J.equivFin.symm i).val, fun a b h => J.equivFin.symm.injective (Subtype.ext h)⟩
  let K : Finset (Fin n) := (Finset.univ.filter fun i : Fin J.card => g i = 1).map emb
  have hKJ : K ⊆ J := by
    intro j hj
    rcases Finset.mem_map.mp hj with ⟨i, _, rfl⟩
    exact (J.equivFin.symm i).property
  have hKne : K.Nonempty :=
    ⟨emb i₀, Finset.mem_map.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg1⟩, rfl⟩⟩
  have hKsum : ∑ j ∈ K, M j = 0 := by
    calc ∑ j ∈ K, M j
        = ∑ i : Fin J.card, if g i = 1 then M (emb i) else 0 := by
          rw [Finset.sum_map, Finset.sum_filter]
      _ = ∑ i : Fin J.card, g i • M (J.equivFin.symm i).val := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rcases F2.eq_zero_or_eq_one (g i) with h0 | h1
          · simp [h0, show (0 : ZMod 2) ≠ 1 from by decide]
          · simp [h1, emb]; rfl
      _ = 0 := hg
  have hJK_sum : ∑ j ∈ J \ K, M j = t := by
    have hsplit := Finset.sum_sdiff hKJ (f := M)
    rw [hKsum, add_zero] at hsplit
    exact hsplit.trans hJsum
  have hJK_mem : J \ K ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJK_sum⟩
  have hle : J.card ≤ (J \ K).card := hJmin (J \ K) hJK_mem
  have hcard : (J \ K).card = J.card - K.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hKJ]
  have hKpos : 0 < K.card := Finset.card_pos.mpr hKne
  have hKle : K.card ≤ J.card := Finset.card_le_card hKJ
  omega

/-- **Theorem `thm:frame`(e) (block reduction)** (`docs/new-results/bgh-log-clifford.tex`):
if `t` lies in the `ZMod 2`-column span of `M : Fin n → (Fin r → ZMod 2)` and `p ∈ [0, 1]`,
then there is a linearly independent sub-block `B : Fin w → (Fin r → ZMod 2)` of `M` summing
to `t` such that for every probability law `P`:
1. every convolution-monotone functional `Ψ` satisfies `Ψ(P * N_M) ≤ Ψ(P * N_B)` (in particular
   `δ_t(P * N_M) ≤ δ_t(P * N_B)`, `β_t(P * N_M) ≤ β_t(P * N_B)`, and
   `Λ_t(P * N_B) ≤ Λ_t(P * N_M)`), and
2. the entropy increment of the sub-block is at most the full-step entropy increment:
   `H(P * N_B) - H(P) ≤ H(P * N_M) - H(P)`. -/
theorem block_reduction {r n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (M : Fin n → (Fin r → ZMod 2)) (t : Fin r → ZMod 2)
    (ht : ∃ v : Fin n → ZMod 2, ∑ j : Fin n, v j • M j = t) :
    ∃ (w : ℕ) (B : Fin w → (Fin r → ZMod 2)),
      (∑ i : Fin w, B i = t) ∧
      LinearIndependent (ZMod 2) B ∧
      (∀ (Ψ : ((Fin r → ZMod 2) → ℝ) → ℝ),
        (∀ P Q, (∀ x, 0 ≤ P x) → (∀ x, 0 ≤ Q x) → ∑ x, Q x = 1 → Ψ (conv P Q) ≤ Ψ P) →
        ∀ P, (∀ x, 0 ≤ P x) → Ψ (stepNoise p M P) ≤ Ψ (stepNoise p B P)) ∧
      (∀ P, (∀ x, 0 ≤ P x) → ∑ x, P x = 1 →
        tv t (stepNoise p M P) ≤ tv t (stepNoise p B P) ∧
        leCam t (stepNoise p M P) ≤ leCam t (stepNoise p B P) ∧
        lam t (stepNoise p B P) ≤ lam t (stepNoise p M P) ∧
        shannonEntropy (stepNoise p B P) - shannonEntropy P ≤
          shannonEntropy (stepNoise p M P) - shannonEntropy P) := by
  classical
  obtain ⟨J, hsum, hind⟩ := exists_minimal_subset_sum_linearIndependent M t ht
  let B : Fin J.card → (Fin r → ZMod 2) := fun i => M (J.equivFin.symm i).val
  let R : Fin Jᶜ.card → (Fin r → ZMod 2) := fun i => M (Jᶜ.equivFin.symm i).val
  have h2 : ∀ x : Fin r → ZMod 2, x + x = 0 := zmod2_add_self
  have hQ0 : ∀ x, 0 ≤ layerLaw p R x := fun x =>
    stepNoise_nonneg hp0 hp1 R deltaZero_nonneg x
  have hQsum : ∑ x, layerLaw p R x = 1 := by
    unfold layerLaw; rw [sum_stepNoise, sum_deltaZero]
  refine ⟨J.card, B, hsum, hind, ?_, ?_⟩
  · intro Ψ hΨ P hP0
    rw [stepNoise_eq_conv_subset_compl h2 p M J P]
    exact hΨ (stepNoise p B P) (layerLaw p R) (stepNoise_nonneg hp0 hp1 B hP0) hQ0 hQsum
  · intro P hP0 hPsum
    have hB0 : ∀ x, 0 ≤ stepNoise p B P x := stepNoise_nonneg hp0 hp1 B hP0
    have hBsum : ∑ x, stepNoise p B P x = 1 := by rw [sum_stepNoise, hPsum]
    rw [stepNoise_eq_conv_subset_compl h2 p M J P]
    refine ⟨tv_conv_le_left t hBsum hQ0 hQsum,
      leCam_conv_le_left (h2 t) hB0 hQ0 hQsum,
      lam_conv_ge t (stepNoise p B P) hQ0 hQsum, ?_⟩
    have hent := shannonEntropy_le_conv hB0 hQ0 hQsum
    linarith

/-- **Theorem `thm:frame`(f) (classical entropy budget)** (`docs/new-results/bgh-log-clifford.tex`):
for any sequence of probability laws `P : ℕ → (Fin r → ZMod 2) → ℝ`, the cumulative Shannon
entropy increments over `T` steps telescope and are bounded by `r * log 2 - H(P 0)`. -/
theorem sum_shannonEntropy_increment_le {r T : ℕ} (P : ℕ → (Fin r → ZMod 2) → ℝ)
    (hPT0 : ∀ x, 0 ≤ P T x) (hPTsum : ∑ x, P T x = 1) :
    ∑ τ ∈ Finset.range T, (shannonEntropy (P (τ + 1)) - shannonEntropy (P τ)) ≤
      (r : ℝ) * log 2 - shannonEntropy (P 0) := by
  rw [Finset.sum_range_sub (fun τ => shannonEntropy (P τ))]
  have h := shannonEntropy_le_mul_log_two hPT0 hPTsum
  linarith

end BlockReduction

end DephasingStorageClifford
