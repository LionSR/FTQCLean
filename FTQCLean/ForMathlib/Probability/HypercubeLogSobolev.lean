/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Probability.TwoPointLogSobolev
import Mathlib.Algebra.BigOperators.Field

/-!
# The log-Sobolev inequality on the hypercube

We prove Gross' logarithmic Sobolev inequality for the uniform measure on `{0,1}ⁿ`:
`Ent(f²) ≤ ½ ∑ᵢ 𝔼 (f(x) - f(x ⊕ eᵢ))²`.

The proof tensorizes the two-point inequality `LogSobolev.two_point`:

* `young`, `gibbs`: the variational (Gibbs) lower bound for two-point entropy `Φ`;
* `Φ_avg_le`: Jensen's inequality `Φ(𝔼u, 𝔼v) ≤ 𝔼 Φ(u, v)` (convexity of `Φ`);
* `tensorization`: `Ent g ≤ ∑ᵢ 𝔼 Entᵢ g` for `g ≥ 0`, by induction on `n` via the chain rule;
* `logSobolev`: the hypercube log-Sobolev inequality.
-/

open Finset Real

namespace LogSobolev

/-- Young's inequality for `t log t`: `t y ≤ t log t - t + e^y` for `t ≥ 0`. -/
lemma young {t : ℝ} (ht : 0 ≤ t) (y : ℝ) : t * y ≤ t * log t - t + exp y := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [(exp_pos y).le]
  · have h := add_one_le_exp (y - log t)
    rw [exp_sub, exp_log ht] at h
    have := mul_le_mul_of_nonneg_left h ht.le
    rw [mul_div_cancel₀ _ ht.ne'] at this
    nlinarith

lemma mul_log_div {u m : ℝ} (hu : 0 ≤ u) (hm : 0 < m) :
    u * log (u / m) = u * log u - u * log m := by
  rcases hu.eq_or_lt with rfl | hu
  · simp
  · rw [log_div hu.ne' hm.ne']; ring

/-- **Gibbs' inequality** for two points: if `(e^α + e^β)/2 ≤ 1` then `(uα + vβ)/2 ≤ Φ(u, v)`. -/
lemma gibbs {u v α β : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : exp α + exp β ≤ 2) :
    (u * α + v * β) / 2 ≤ Φ u v := by
  set m := (u + v) / 2
  rcases (show 0 ≤ m by positivity).eq_or_lt with hm | hm
  · have hu0 : u = 0 := by simp only [m] at hm; linarith
    have hv0 : v = 0 := by simp only [m] at hm; linarith
    simp [Φ, hu0, hv0]
  have h1 := young (div_nonneg hu hm.le) α
  have h2 := young (div_nonneg hv hm.le) β
  have hl : ∀ {w : ℝ}, 0 ≤ w → w / m * log (w / m) = (w * log w - w * log m) / m := by
    intro w hw; rw [← mul_log_div hw hm]; ring
  have hm' : (u + v) / 2 = m := rfl
  have e : Φ u v = m * ((u / m * log (u / m) + v / m * log (v / m)) / 2) := by
    rw [hl hu, hl hv, Φ, hm']
    field_simp; ring
  rw [e]
  have huv : u + v ≠ 0 := by simp only [m] at hm; linarith
  have hsum : u / m + v / m = 2 := by simp only [m]; field_simp
  have key : (u / m * α + v / m * β) / 2 ≤ (u / m * log (u / m) + v / m * log (v / m)) / 2 := by
    linarith
  have := mul_le_mul_of_nonneg_left key hm.le
  calc (u * α + v * β) / 2 = m * ((u / m * α + v / m * β) / 2) := by field_simp
    _ ≤ _ := this

lemma Φ_zero_left {v : ℝ} (hv : 0 ≤ v) : Φ 0 v = v / 2 * log 2 := by
  rcases hv.eq_or_lt with rfl | hv
  · simp [Φ]
  · simp only [Φ, zero_mul, zero_add]
    rw [log_div hv.ne' two_ne_zero]; ring

lemma Φ_comm (u v : ℝ) : Φ u v = Φ v u := by simp only [Φ]; ring_nf

/-- **Jensen for the two-point entropy**: `Φ(𝔼u, 𝔼v) ≤ 𝔼Φ(u, v)` for `u, v ≥ 0` and an average
over a nonempty finite set. -/
lemma Φ_avg_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (u v : ι → ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i) (hv : ∀ i ∈ s, 0 ≤ v i) :
    Φ ((∑ i ∈ s, u i) / #s) ((∑ i ∈ s, v i) / #s) ≤ (∑ i ∈ s, Φ (u i) (v i)) / #s := by
  have hc : (0 : ℝ) < #s := by exact_mod_cast hs.card_pos
  set U := (∑ i ∈ s, u i) / #s
  set V := (∑ i ∈ s, v i) / #s
  have hU : 0 ≤ U := div_nonneg (sum_nonneg hu) hc.le
  have hV : 0 ≤ V := div_nonneg (sum_nonneg hv) hc.le
  -- degenerate cases
  have hzero : ∀ (u v : ι → ℝ), (∀ i ∈ s, 0 ≤ u i) → (∀ i ∈ s, 0 ≤ v i) →
      ∑ i ∈ s, u i = 0 →
      Φ ((∑ i ∈ s, u i) / #s) ((∑ i ∈ s, v i) / #s) ≤ (∑ i ∈ s, Φ (u i) (v i)) / #s := by
    intro u v hu hv h0
    have hu0 : ∀ i ∈ s, u i = 0 := (sum_eq_zero_iff_of_nonneg hu).mp h0
    rw [h0, zero_div, Φ_zero_left (div_nonneg (sum_nonneg hv) hc.le),
      (show ∑ i ∈ s, Φ (u i) (v i) = ∑ i ∈ s, v i / 2 * log 2 from
        sum_congr rfl fun i hi => by rw [hu0 i hi, Φ_zero_left (hv i hi)]), ← sum_mul,
      ← Finset.sum_div]
    apply le_of_eq; ring
  rcases (sum_nonneg hu).eq_or_lt with h0 | hUpos
  · exact hzero u v hu hv h0.symm
  rcases (sum_nonneg hv).eq_or_lt with h0 | hVpos
  · rw [Φ_comm, sum_congr rfl fun i _ => Φ_comm (u i) (v i)]
    exact hzero v u hv hu h0.symm
  have hU' : 0 < U := div_pos hUpos hc
  have hV' : 0 < V := div_pos hVpos hc
  set M := (U + V) / 2
  have hM : 0 < M := by positivity
  set α := log (U / M)
  set β := log (V / M)
  have hαβ : exp α + exp β ≤ 2 := by
    simp only [α, β]
    rw [exp_log (div_pos hU' hM), exp_log (div_pos hV' hM)]
    apply le_of_eq; simp only [M]; field_simp
  have hΦ : Φ U V = (U * α + V * β) / 2 := by
    simp only [Φ, α, β]
    rw [mul_log_div hU hM, mul_log_div hV hM]; ring
  rw [hΦ]
  have hpt : ∀ i ∈ s, (u i * α + v i * β) / 2 ≤ Φ (u i) (v i) := fun i hi =>
    gibbs (hu i hi) (hv i hi) hαβ
  have := sum_le_sum hpt
  rw [← Finset.sum_div, sum_add_distrib, ← sum_mul, ← sum_mul] at this
  have e : (U * α + V * β) / 2 = ((∑ i ∈ s, u i) * α + (∑ i ∈ s, v i) * β) / 2 / #s := by
    simp only [U, V]; field_simp
  rw [e]
  exact div_le_div_of_nonneg_right this hc.le


/-! ### The hypercube -/

/-- Uniform average over the hypercube `{0,1}ⁿ`. -/
noncomputable def E {n : ℕ} (g : (Fin n → Bool) → ℝ) : ℝ := (∑ x, g x) / 2 ^ n

/-- Entropy of a function on the hypercube under the uniform measure. -/
noncomputable def Ent {n : ℕ} (g : (Fin n → Bool) → ℝ) : ℝ :=
  E (fun x => g x * log (g x)) - E g * log (E g)

/-- Average entropy along coordinate `i`. -/
noncomputable def coordEnt {n : ℕ} (g : (Fin n → Bool) → ℝ) (i : Fin n) : ℝ :=
  E (fun x => Φ (g (Function.update x i false)) (g (Function.update x i true)))

lemma sum_succ {n : ℕ} (h : (Fin (n + 1) → Bool) → ℝ) :
    ∑ x, h x = ∑ y, h (Fin.cons false y) + ∑ y, h (Fin.cons true y) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    add_comm]
  rfl

lemma E_succ {n : ℕ} (h : (Fin (n + 1) → Bool) → ℝ) :
    E h = (E (fun y => h (Fin.cons false y)) + E (fun y => h (Fin.cons true y))) / 2 := by
  simp only [E]; rw [sum_succ, pow_succ]; field_simp

lemma E_zero (h : (Fin 0 → Bool) → ℝ) : E h = h Fin.elim0 := by
  simp [E, Subsingleton.elim _ (Fin.elim0 : Fin 0 → Bool)]

lemma E_mono {n : ℕ} {g h : (Fin n → Bool) → ℝ} (hgh : ∀ x, g x ≤ h x) : E g ≤ E h :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => hgh x) (by positivity)

lemma E_div_two {n : ℕ} (g : (Fin n → Bool) → ℝ) : E (fun x => g x / 2) = E g / 2 := by
  simp only [E, ← Finset.sum_div]; ring

lemma Φ_le_coordEnt_zero {n : ℕ} (g : (Fin (n + 1) → Bool) → ℝ) (hg : ∀ x, 0 ≤ g x) :
    Φ (E fun y => g (Fin.cons false y)) (E fun y => g (Fin.cons true y)) ≤ coordEnt g 0 := by
  have := Φ_avg_le univ univ_nonempty (fun y => g (Fin.cons false y))
    (fun y => g (Fin.cons true y)) (fun _ _ => hg _) (fun _ _ => hg _)
  have hc : ((#(univ : Finset (Fin n → Bool)) : ℕ) : ℝ) = 2 ^ n := by
    rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; push_cast; rfl
  rw [hc] at this
  simp only [coordEnt]
  rw [E_succ]
  simp only [Fin.update_cons_zero]
  simp only [E]
  linarith

lemma coordEnt_succ {n : ℕ} (g : (Fin (n + 1) → Bool) → ℝ) (i : Fin n) :
    coordEnt g i.succ =
      (coordEnt (fun y => g (Fin.cons false y)) i + coordEnt (fun y => g (Fin.cons true y)) i) /
        2 := by
  simp only [coordEnt]; rw [E_succ]; simp only [← Fin.cons_update]

/-- **Tensorization of entropy** on the hypercube: the entropy of a nonnegative function is at
most the sum of its average coordinate entropies. -/
theorem tensorization : ∀ {n : ℕ} (g : (Fin n → Bool) → ℝ), (∀ x, 0 ≤ g x) →
    Ent g ≤ ∑ i, coordEnt g i
  | 0, g, _ => by simp [Ent, E_zero]
  | n + 1, g, hg => by
    have h0 := tensorization (fun y => g (Fin.cons false y)) fun _ => hg _
    have h1 := tensorization (fun y => g (Fin.cons true y)) fun _ => hg _
    have hEnt : Ent g = (Ent (fun y => g (Fin.cons false y)) + Ent fun y => g (Fin.cons true y))
        / 2 + Φ (E fun y => g (Fin.cons false y)) (E fun y => g (Fin.cons true y)) := by
      simp only [Ent, Φ]; rw [E_succ (fun x => g x * log (g x)), E_succ g]; ring
    have hJ := Φ_le_coordEnt_zero g hg
    rw [Fin.sum_univ_succ, hEnt]
    simp only [coordEnt_succ, ← Finset.sum_div, sum_add_distrib]
    linarith

lemma sq_update_sub {n : ℕ} (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) (i : Fin n) :
    (f (Function.update x i false) - f (Function.update x i true)) ^ 2 =
      (f x - f (Function.update x i (!x i))) ^ 2 := by
  have hx : ∀ b, x i = b → Function.update x i b = x := fun b hb => by
    rw [← hb, Function.update_eq_self]
  cases h : x i
  · rw [hx false h, Bool.not_false]
  · rw [hx true h, Bool.not_true]; ring

/-- **Gross' log-Sobolev inequality on the hypercube**: for every `f : {0,1}ⁿ → ℝ`,
`Ent(f²) ≤ ½ ∑ᵢ 𝔼 (f(x) - f(x ⊕ eᵢ))²`. -/
theorem logSobolev {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    Ent (fun x => f x ^ 2) ≤ ∑ i, E (fun x => (f x - f (Function.update x i (!x i))) ^ 2) / 2 := by
  refine (tensorization _ fun x => sq_nonneg (f x)).trans (sum_le_sum fun i _ => ?_)
  rw [← E_div_two]
  refine E_mono fun x => ?_
  rw [← sq_update_sub]
  exact two_point _ _

end LogSobolev
