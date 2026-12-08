/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.LocalStochastic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FieldSimp

/-!
# Windowed noise: local stochastic noise that defeats slow decoders

Yamasaki and Koashi point out that local stochastic noise of rate `p` may be correlated in time
in such a way that every period of `1/p` time steps of every qubit contains exactly one fault,
at a uniformly random step of the period. A decoder that runs longer than `1/p` steps, during
which the qubits wait, then sees an error on every qubit with probability one, which no code
corrects. This is the reason why constant-overhead schemes whose decoding time grows with the
code need a scheduling argument.

Here the time steps of a qubit are grouped into windows of `m` steps. The windows are indexed by
a finite type `A` (in the application, pairs of a qubit and the number of a window), and a
location is a window together with a step of the window, `A × Fin m`. The hidden variable is a
function `f : A → Fin m`, uniformly distributed, which chooses the faulty step of every window;
windows are therefore independent, and the fault path is the graph of `f`.

Source: Yamasaki, Koashi, *Time-Efficient Constant-Space-Overhead Fault-Tolerant Quantum
Computation*, arXiv:2207.08826v3, Section "Proof of existence of threshold", the paragraph of
eq. `growing_runtime`.

**Local fix (Yamasaki–Koashi, eq. `growing_runtime`):** the source states that a wait longer than
`1/p` steps puts a fault on every qubit with probability one. This holds when the wait contains a
whole window, for instance when it starts at the beginning of a window; a wait of `T` steps that
starts in the middle of a window contains a whole window as soon as `T ≥ 2m - 1`, but not in
general for `m ≤ T < 2m - 1`. Both statements are proved. Documented in
`docs/paper-gaps/yamasaki_koashi_windowed_noise.tex`.

## Main definitions

* `WindowedNoise.path f`: the fault path chosen by `f`, the graph of `f`.
* `WindowedNoise.weight m`: the distribution of the fault path.
* `WindowedNoise.time`: the time step of a location when `A = Q × Fin n`.

## Main statements

* `WindowedNoise.isLocalStochastic_weight`: windowed noise is local stochastic with rate `1 / m`.
* `WindowedNoise.isLocalStochastic_weight_natCeil`: with `m = ⌈1/p⌉` it is local stochastic
  with rate `p`.
* `WindowedNoise.sum_weight_faulty_window`: with probability one every qubit is faulty during
  every window.
* `WindowedNoise.sum_weight_faulty_wait_of_window_le`,
  `WindowedNoise.sum_weight_faulty_wait`: a wait that contains a window, in particular any wait of
  at least `2m - 1` steps, has a fault on every qubit with probability one.
-/

open Finset

namespace WindowedNoise

variable {A : Type*} [Fintype A] [DecidableEq A] {m : ℕ}

/-- The fault path chosen by `f`: in every window `a`, the step `f a` is faulty, and no other
location is. -/
def path (f : A → Fin m) : Finset (A × Fin m) :=
  univ.image fun a => (a, f a)

theorem mem_path {f : A → Fin m} {x : A × Fin m} : x ∈ path f ↔ f x.1 = x.2 := by
  constructor
  · intro h
    obtain ⟨a, -, rfl⟩ := mem_image.mp h
    rfl
  · intro h
    exact mem_image.mpr ⟨x.1, mem_univ _, by rw [h]⟩

theorem subset_path_iff {f : A → Fin m} {S : Finset (A × Fin m)} :
    S ⊆ path f ↔ ∀ x ∈ S, f x.1 = x.2 :=
  ⟨fun h _ hx => mem_path.mp (h hx), fun h x hx => mem_path.mpr (h x hx)⟩

/-- The distribution of the fault path of windowed noise with windows of `m` steps: the function
`f` choosing the faulty step of every window is uniform, so every `f` has probability
`(1 / m) ^ |A|` (Yamasaki–Koashi, arXiv:2207.08826v3, the paragraph of eq. `growing_runtime`:
"exactly one faulty location, uniformly at random over the `1/p` locations"). -/
noncomputable def weight (m : ℕ) (Φ : Finset (A × Fin m)) : ℝ :=
  ∑ f : A → Fin m with path f = Φ, (1 / (m : ℝ)) ^ Fintype.card A

/-- The probability of an event of the fault path, computed on the hidden variable `f`. -/
theorem sum_weight_filter (E : Finset (A × Fin m) → Prop) [DecidablePred E] :
    ∑ Φ with E Φ, weight m Φ = ∑ f : A → Fin m with E (path f), (1 / (m : ℝ)) ^ Fintype.card A := by
  rw [← sum_fiberwise_of_maps_to (s := univ.filter fun f : A → Fin m => E (path f))
    (t := univ.filter E) (g := path) (fun f hf => by simpa using hf)]
  refine sum_congr rfl fun Φ hΦ => ?_
  rw [weight, filter_filter]
  congr 1
  ext f
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro h
    exact ⟨by rw [h]; exact (mem_filter.mp hΦ).2, h⟩
  · exact fun h => h.2

/-- The weights of all the choices `f` sum to one. -/
theorem sum_univ_one_div_pow (hm : 0 < m) :
    ∑ _f : A → Fin m, (1 / (m : ℝ)) ^ Fintype.card A = 1 := by
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    div_pow, one_pow, mul_one_div_cancel]
  exact pow_ne_zero _ (by exact_mod_cast hm.ne')

/-- The per-window count: the steps `b` of the window `a` compatible with the faults required
by `S` have total weight at most `(1/m) ^ #{x ∈ S | x.1 = a}`. -/
private theorem sum_compatible_le (hm : 0 < m) (S : Finset (A × Fin m)) (a : A) :
    ∑ b : Fin m, (if ∀ x ∈ S, x.1 = a → b = x.2 then 1 / (m : ℝ) else 0)
      ≤ (1 / (m : ℝ)) ^ #{x ∈ S | x.1 = a} := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set T := S.filter fun x => x.1 = a with hT
  rcases Nat.lt_or_ge (#T) 2 with h2 | h2
  · rcases Nat.lt_or_ge (#T) 1 with h1 | h1
    · have hT0 : T = ∅ := card_eq_zero.mp (by omega)
      have hall : ∀ b : Fin m, ∀ x ∈ S, x.1 = a → b = x.2 := fun b x hx hxa => by
        have : x ∈ T := mem_filter.mpr ⟨hx, hxa⟩
        rw [hT0] at this
        exact absurd this (notMem_empty x)
      rw [sum_congr rfl fun b _ => ite_eq_left (hall b), sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul, show #T = 0 by omega, pow_zero]
      field_simp
      exact le_rfl
    · obtain ⟨x₀, hx₀⟩ := card_pos.mp (by omega : 0 < #T)
      have hx₀' := mem_filter.mp hx₀
      calc ∑ b : Fin m, (if ∀ x ∈ S, x.1 = a → b = x.2 then 1 / (m : ℝ) else 0)
          ≤ ∑ b : Fin m, (if b = x₀.2 then 1 / (m : ℝ) else 0) := by
            refine sum_le_sum fun b _ => ?_
            split_ifs with h h' h'
            · exact le_rfl
            · exact absurd (h x₀ hx₀'.1 hx₀'.2) h'
            · positivity
            · exact le_rfl
        _ = 1 / (m : ℝ) := by simp
        _ = (1 / (m : ℝ)) ^ #T := by rw [show #T = 1 by omega, pow_one]
  · obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := one_lt_card.mp (by omega : 1 < #T)
    have h1 := mem_filter.mp hx₁
    have h2' := mem_filter.mp hx₂
    have hzero : ∀ b : Fin m, ¬ ∀ x ∈ S, x.1 = a → b = x.2 := fun b h => by
      have e1 := h x₁ h1.1 h1.2
      have e2 := h x₂ h2'.1 h2'.2
      exact hne (Prod.ext (h1.2.trans h2'.2.symm) (e1.symm.trans e2))
    simp only [hzero, ite_false, sum_const_zero]
    positivity

/-- **Windowed noise is local stochastic with rate `1 / m`** (Yamasaki–Koashi,
arXiv:2207.08826v3, the paragraph of eq. `growing_runtime`: the time-correlated noise "at
physical error rate `p`" is an instance of the local stochastic model). -/
theorem isLocalStochastic_weight (hm : 0 < m) :
    IsLocalStochastic (weight (A := A) m) fun _ => 1 / (m : ℝ) where
  nonneg Φ := sum_nonneg fun _ _ => by positivity
  sum_eq_one := by
    have h := sum_weight_filter (A := A) (m := m) fun _ => True
    simp only [filter_true] at h
    rw [h, sum_univ_one_div_pow hm]
  sum_superset_le S := by
    rw [sum_weight_filter fun Φ => S ⊆ Φ, prod_const]
    have hcond : ∀ f : A → Fin m, (S ⊆ path f ↔
        ∀ a, ∀ x ∈ S, x.1 = a → f a = x.2) := fun f => by
      rw [subset_path_iff]
      exact ⟨fun h a x hx hxa => hxa ▸ h x hx, fun h x hx => h x.1 x hx rfl⟩
    calc ∑ f : A → Fin m with S ⊆ path f, (1 / (m : ℝ)) ^ Fintype.card A
        = ∑ f : A → Fin m, ∏ a,
            (if ∀ x ∈ S, x.1 = a → f a = x.2 then 1 / (m : ℝ) else 0) := by
          rw [sum_filter]
          refine sum_congr rfl fun f _ => ?_
          by_cases h : S ⊆ path f
          · rw [ite_eq_left h, ← card_univ, ← prod_const]
            exact prod_congr rfl fun a _ => (ite_eq_left ((hcond f).mp h a)).symm
          · rw [ite_eq_right h]
            obtain ⟨a, ha⟩ := not_forall.mp (mt (hcond f).mpr h)
            exact (prod_eq_zero (mem_univ a) (ite_eq_right ha)).symm
      _ = ∏ a : A, ∑ b : Fin m,
            (if ∀ x ∈ S, x.1 = a → b = x.2 then 1 / (m : ℝ) else 0) := by
          rw [← sum_prod_piFinset, Fintype.piFinset_univ]
      _ ≤ ∏ a : A, (1 / (m : ℝ)) ^ #{x ∈ S | x.1 = a} :=
          prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => by positivity)
            fun a _ => sum_compatible_le hm S a
      _ = (1 / (m : ℝ)) ^ #S := by
          rw [prod_pow_eq_pow_sum, ← card_eq_sum_card_fiberwise (fun x _ => mem_coe.mpr
            (mem_univ x.1))]

/-- `1 / ⌈1/p⌉ ≤ p` for `p > 0`. -/
theorem one_div_natCeil_le {p : ℝ} (hp : 0 < p) : 1 / (⌈1 / p⌉₊ : ℝ) ≤ p := by
  have h : 1 / p ≤ ⌈1 / p⌉₊ := Nat.le_ceil _
  have hpos : (0 : ℝ) < 1 / p := by positivity
  rw [div_le_iff₀ (hpos.trans_le h)]
  calc (1 : ℝ) = 1 / p * p := by field_simp
    _ ≤ ⌈1 / p⌉₊ * p := by gcongr
    _ = p * ⌈1 / p⌉₊ := mul_comm _ _

theorem natCeil_pos {p : ℝ} (hp : 0 < p) : 0 < ⌈1 / p⌉₊ :=
  Nat.ceil_pos.mpr (by positivity)

/-- **Windowed noise with windows of `⌈1/p⌉` steps is local stochastic with rate `p`**
(Yamasaki–Koashi, arXiv:2207.08826v3, the paragraph of eq. `growing_runtime`). -/
theorem isLocalStochastic_weight_natCeil {p : ℝ} (hp : 0 < p) :
    IsLocalStochastic (weight (A := A) ⌈1 / p⌉₊) fun _ => p :=
  (isLocalStochastic_weight (natCeil_pos hp)).mono fun _ => one_div_natCeil_le hp

/-! ### Waiting on windowed noise -/

variable {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ}

/-- The time step of a location `((q, j), t)`: the step `t` of the `j`-th window of the qubit
`q`, that is `j * m + t`. -/
def time (x : (Q × Fin n) × Fin m) : ℕ := x.1.2 * m + x.2

/-- The probability that the event `E` holds for every fault path chosen by some `f` is one. -/
private theorem sum_weight_eq_one_of_forall (hm : 0 < m) (E : Finset ((Q × Fin n) × Fin m) → Prop)
    [DecidablePred E] (hE : ∀ f : Q × Fin n → Fin m, E (path f)) :
    ∑ Φ with E Φ, weight (A := Q × Fin n) m Φ = 1 := by
  rw [sum_weight_filter, filter_true_of_mem fun f _ => hE f, sum_univ_one_div_pow hm]

/-- **Every qubit is faulty during every window, with probability one** (Yamasaki–Koashi,
arXiv:2207.08826v3, the paragraph of eq. `growing_runtime`). -/
theorem sum_weight_faulty_window (hm : 0 < m) (j : Fin n) :
    ∑ Φ with (∀ q : Q, ∃ x ∈ Φ, x.1 = (q, j)), weight (A := Q × Fin n) m Φ = 1 :=
  sum_weight_eq_one_of_forall hm _ fun f q => ⟨((q, j), f (q, j)), mem_path.mpr rfl, rfl⟩

/-- **A wait that contains a window has a fault on every qubit, with probability one**
(Yamasaki–Koashi, arXiv:2207.08826v3, eq. `growing_runtime`, for a wait of `T` steps from the
step `s` containing the `j`-th window; for instance `s = j m` and `T ≥ m = ⌈1/p⌉`). -/
theorem sum_weight_faulty_wait_of_window_le (hm : 0 < m) {s T : ℕ} (j : Fin n)
    (hs : s ≤ j * m) (hT : j * m + m ≤ s + T) :
    ∑ Φ with (∀ q : Q, ∃ x ∈ Φ, x.1.1 = q ∧ s ≤ time x ∧ time x < s + T),
      weight (A := Q × Fin n) m Φ = 1 :=
  sum_weight_eq_one_of_forall hm _ fun f q =>
    ⟨((q, j), f (q, j)), mem_path.mpr rfl, rfl, hs.trans (Nat.le_add_right _ _), by
      have := (f (q, j)).isLt
      simp only [time]
      omega⟩

/-- **A wait of at least `2m - 1` steps has a fault on every qubit, with probability one**,
wherever it starts inside the `n` windows (Yamasaki–Koashi, arXiv:2207.08826v3, eq.
`growing_runtime`, with the length of the wait corrected for waits that do not start at the
beginning of a window). -/
theorem sum_weight_faulty_wait (hm : 0 < m) {s T : ℕ} (hT : 2 * m - 1 ≤ T)
    (hsn : s + (2 * m - 1) ≤ n * m) :
    ∑ Φ with (∀ q : Q, ∃ x ∈ Φ, x.1.1 = q ∧ s ≤ time x ∧ time x < s + T),
      weight (A := Q × Fin n) m Φ = 1 := by
  set j := (s + m - 1) / m with hj
  have h1 : s ≤ j * m := by
    have h3 : s + m - 1 < j * m + m := Nat.lt_div_mul_add hm
    generalize j * m = t at h3
    omega
  have h2 : j * m ≤ s + m - 1 := Nat.div_mul_le_self _ _
  have hjn : j < n := by
    by_contra h
    have : n * m ≤ j * m := Nat.mul_le_mul_right m (not_lt.mp h)
    omega
  exact sum_weight_faulty_wait_of_window_le hm ⟨j, hjn⟩ h1 (by simp only; omega)

end WindowedNoise
