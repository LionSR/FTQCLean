/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Magic.Cultivation.CoherentCheck
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Repeat-until-success under coherent noise with a bath

A long postselected circuit under coherent noise with a bath can accept only failing runs
(`FTQCLean.FT.Postselection.CoherentNoThreshold`): the error of the accepted output is divided by
the acceptance amplitude, which can be exponentially small. Aliferis, Gottesman and Preskill
(quant-ph/0703264, Sections 2 and 8) postselect only ancilla preparations, whose size does not
depend on the computation, and repeat a rejected preparation until it is accepted. This file
shows that repeat-until-success turns a postselected unit that rejects with amplitude at most
`r < 1`, for every bath state, into a factory whose output is close to a correct one **in operator
norm, with only the factor `1 / (1 - r)`**. For AGP's preparations `r < 1` is not proved: the
crude bound `(1 + q) ^ L - 1` needs `q L < ln 2` (see
`docs/research/coherent-noise/coherent_teleportation_scoping.md`).

## The model

* **One attempt** is a pair of maps: `Tacc : E → F`, the accepted branch, from the bath to the
  ancilla and the bath, and `R : E → E`, the rejected branch, after which the discarded qubits
  and the outcome records have been absorbed into the bath. The maps need not be linear.
* **The factory** makes at most `N` attempts. The record `j` of the first accepted attempt is kept
  coherently, so the output is the family `Tacc (R^[j] x)` for `j < N`, in orthogonal records,
  and the failure branch `R^[N] x`. Its squared norm is the sum of the squared norms.
* **Hypotheses.** `‖R x‖ ≤ r ‖x‖` with `r < 1`, and `Tacc = A + B` with `‖B x‖ ≤ β ‖x‖`, where
  `A` is any target map. With `A` the ideal preparation tensored with a bath operator, or such a
  map after an ideal decoder, `A (R^[j] x)` is the ideal output tensored with a bath vector.

## Results

* `RepeatUntilSuccess.factory_norm`: the factory is within `β / (1 - r) + r ^ N` of the
  ideal factory `x ↦ (A (R^[j] x))_{j < N}`, in the norm of the direct sum of the records and
  the failure branch, relative to `‖x‖`. `factory_sq` is the sharper squared form
  `β ^ 2 / (1 - r ^ 2) + r ^ (2 N)`.
* `RepeatUntilSuccess.cultivation_factory`: the instance for the cultivation check stage of
  `FTQCLean.FT.Magic.Cultivation.CoherentCheck`. Repeating the stage until it accepts gives every
  record within the bound of the correct outputs `CultivationCoherent.corr`, with
  `β = C(L, t + 1) (2 e q) ^ (t + 1)` and `r = √(1 - (2 - (1 + q) ^ L) ^ 2)`.

## What is not proved

* **The rejection bound in the instance is the weaker one.** The stage has mid-circuit ideal
  projectors, so its rejected branch is a hypothesis: any map `R` with
  `‖Tacc x‖ ^ 2 + ‖R x‖ ^ 2 ≤ ‖x‖ ^ 2` (the attempt does not increase the norm). This gives
  `r = √(1 - (1 - r') ^ 2) ≈ √(2 r')` with `r' = (1 + q) ^ L - 1`. With the outcomes recorded
  coherently and one final acceptance test, `r = r'`
  (`CoherentPostselection.norm_reject_le`); that deferred-measurement form is not built here.
* **The factory is a location of the decoded level, not a physical `QNoise` location.** A fault
  after the last check is never detected, so the correct outputs are defined through the code
  states (`corr`), as an ideal decoder would see them. Using factories inside AGP's architecture
  needs a coherent version of the level reduction of the teleportation gadgets (AGP, Lemma 6 and
  Section 9). The library does not have it. See
  `docs/research/postselection/coherent_postselection.md`, (F).
* The input of each attempt is the checked magic state `ψ` itself, as in `stage_bound`;
  injection and the other stages of cultivation are not covered.

Sources: P. Aliferis, D. Gottesman and J. Preskill, quant-ph/0703264, Sections 9 and 14;
C. Gidney, N. Shutty and C. Jones, arXiv:2409.17595, Sections 2-3; D. Gottesman, *Surviving as a
Quantum Computer in a Classical World* (2026 draft), Section 15.2.
-/

open Finset

namespace RepeatUntilSuccess

section Abstract

variable {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]

/-- Repeated rejections shrink the norm geometrically. -/
theorem norm_iterate_le {R : E → E} {r : ℝ} (hr0 : 0 ≤ r) (hR : ∀ x, ‖R x‖ ≤ r * ‖x‖) (j : ℕ)
    (x : E) : ‖R^[j] x‖ ≤ r ^ j * ‖x‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    calc ‖R (R^[j] x)‖ ≤ r * ‖R^[j] x‖ := hR _
      _ ≤ r * (r ^ j * ‖x‖) := mul_le_mul_of_nonneg_left ih hr0
      _ = r * r ^ j * ‖x‖ := by ring

/-- **The factory lemma, squared form.** If every attempt rejects with amplitude at most `r < 1`
and its accepted branch is within `β` of a target map `A`, then the deviations of the `N`
records of the factory, `Tacc (R^[j] x) - A (R^[j] x)`, and its failure branch `R^[N] x` have
total squared norm at most `(β ^ 2 / (1 - r ^ 2) + r ^ (2 N)) ‖x‖ ^ 2`. -/
theorem factory_sq (Tacc A : E → F) (R : E → E) {r β : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hβ : 0 ≤ β) (hR : ∀ x, ‖R x‖ ≤ r * ‖x‖) (hB : ∀ x, ‖Tacc x - A x‖ ≤ β * ‖x‖) (N : ℕ)
    (x : E) :
    ∑ j ∈ range N, ‖Tacc (R^[j] x) - A (R^[j] x)‖ ^ 2 + ‖R^[N] x‖ ^ 2 ≤
      (β ^ 2 / (1 - r ^ 2) + r ^ (2 * N)) * ‖x‖ ^ 2 := by
  have hdev : ∀ j, ‖Tacc (R^[j] x) - A (R^[j] x)‖ ^ 2 ≤ β ^ 2 * ‖x‖ ^ 2 * (r ^ 2) ^ j := by
    intro j
    have h1 := (hB (R^[j] x)).trans
      (mul_le_mul_of_nonneg_left (norm_iterate_le hr0 hR j x) hβ)
    calc _ ≤ (β * (r ^ j * ‖x‖)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = _ := by ring
  have hgeom : ∑ j ∈ range N, (r ^ 2) ^ j ≤ 1 / (1 - r ^ 2) := by
    have := geom_sum_Ico_le_of_lt_one (m := 0) (n := N) (sq_nonneg r)
      (by nlinarith : r ^ 2 < 1)
    rwa [← range_eq_Ico, pow_zero] at this
  have hfail : ‖R^[N] x‖ ^ 2 ≤ r ^ (2 * N) * ‖x‖ ^ 2 := by
    calc _ ≤ (r ^ N * ‖x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_iterate_le hr0 hR N x) 2
      _ = _ := by ring
  have hsum := sum_le_sum fun j (_ : j ∈ range N) => hdev j
  rw [← mul_sum] at hsum
  have hc : 0 ≤ β ^ 2 * ‖x‖ ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left hgeom hc
  calc _ ≤ β ^ 2 * ‖x‖ ^ 2 * (1 / (1 - r ^ 2)) + r ^ (2 * N) * ‖x‖ ^ 2 := by linarith
    _ = _ := by ring

/-- **The factory lemma.** Under the hypotheses of `factory_sq`, the factory is within
`β / (1 - r) + r ^ N` of the ideal factory `x ↦ (A (R^[j] x))_{j < N}`, relative to `‖x‖`, in
the norm of the direct sum of the records and the failure branch. The factor `1 / (1 - r)`
replaces the division by the acceptance amplitude of a single postselected run. -/
theorem factory_norm (Tacc A : E → F) (R : E → E) {r β : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hβ : 0 ≤ β) (hR : ∀ x, ‖R x‖ ≤ r * ‖x‖) (hB : ∀ x, ‖Tacc x - A x‖ ≤ β * ‖x‖) (N : ℕ)
    (x : E) :
    √(∑ j ∈ range N, ‖Tacc (R^[j] x) - A (R^[j] x)‖ ^ 2 + ‖R^[N] x‖ ^ 2) ≤
      (β / (1 - r) + r ^ N) * ‖x‖ := by
  have h1r : 0 < 1 - r := by linarith
  rw [Real.sqrt_le_left (by positivity)]
  refine (factory_sq Tacc A R hr0 hr1 hβ hR hB N x).trans ?_
  have hdiv : β ^ 2 / (1 - r ^ 2) ≤ (β / (1 - r)) ^ 2 := by
    rw [div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg β) (by positivity) (by nlinarith)
  have ha : 0 ≤ β / (1 - r) := div_nonneg hβ h1r.le
  have hb : 0 ≤ r ^ N := pow_nonneg hr0 N
  have : β ^ 2 / (1 - r ^ 2) + r ^ (2 * N) ≤ (β / (1 - r) + r ^ N) ^ 2 := by
    rw [pow_mul', sq (r ^ N)]
    nlinarith [mul_nonneg ha hb]
  calc _ ≤ (β / (1 - r) + r ^ N) ^ 2 * ‖x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right this (sq_nonneg _)
    _ = _ := by ring

/-- **The factory lemma, with a set of correct outputs.** If every accepted branch is within
`β ‖x‖` of some correct output in `S`, then the factory is within `β / (1 - r) + r ^ N` of a
family of correct outputs, one per record. -/
theorem factory_exists (Tacc : E → F) (S : Set F) (R : E → E) {r β : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) (hβ : 0 ≤ β) (hR : ∀ x, ‖R x‖ ≤ r * ‖x‖)
    (hacc : ∀ x, ∃ g ∈ S, ‖Tacc x - g‖ ≤ β * ‖x‖) (N : ℕ) (x : E) :
    ∃ g : ℕ → F, (∀ j, g j ∈ S) ∧
      √(∑ j ∈ range N, ‖Tacc (R^[j] x) - g j‖ ^ 2 + ‖R^[N] x‖ ^ 2) ≤
        (β / (1 - r) + r ^ N) * ‖x‖ := by
  choose A hA hAB using hacc
  exact ⟨fun j => A (R^[j] x), fun j => hA _, factory_norm Tacc A R hr0 hr1 hβ hR hAB N x⟩

end Abstract

section Scale

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F]

omit [NormedSpace ℂ E] in
private theorem norm_ofReal_norm (x : E) : ‖((‖x‖ : ℝ) : ℂ)‖ = ‖x‖ := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_norm]

private theorem eq_smul_unit {x : E} (hx : x ≠ 0) :
    x = ((‖x‖ : ℝ) : ℂ) • (((‖x‖⁻¹ : ℝ) : ℂ) • x) ∧ ‖((‖x‖⁻¹ : ℝ) : ℂ) • x‖ = 1 := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  refine ⟨?_, ?_⟩
  · rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hn, Complex.ofReal_one, one_smul]
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hn]

/-- A homogeneous map within `β` of a subspace on unit vectors is within `β ‖x‖` everywhere. -/
theorem exists_mem_of_unit (S : Submodule ℂ F) {f : E → F} (hf : ∀ (c : ℂ) x, f (c • x) = c • f x)
    {β : ℝ} (h1 : ∀ x, ‖x‖ = 1 → ∃ g ∈ S, ‖f x - g‖ ≤ β) (x : E) :
    ∃ g ∈ S, ‖f x - g‖ ≤ β * ‖x‖ := by
  by_cases hx : x = 0
  · refine ⟨0, S.zero_mem, ?_⟩
    have := hf 0 0
    rw [zero_smul, zero_smul] at this
    simp [hx, this]
  obtain ⟨e, hu⟩ := eq_smul_unit hx
  obtain ⟨g, hg, hb⟩ := h1 _ hu
  refine ⟨((‖x‖ : ℝ) : ℂ) • g, S.smul_mem _ hg, ?_⟩
  rw [congrArg f e, hf, ← smul_sub, norm_smul, norm_ofReal_norm, mul_comm]
  exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

/-- A homogeneous map with norm at least `a` on unit vectors has norm at least `a ‖x‖`. -/
theorem le_norm_of_unit {f : E → F} (hf : ∀ (c : ℂ) x, f (c • x) = c • f x) {a : ℝ}
    (h1 : ∀ x, ‖x‖ = 1 → a ≤ ‖f x‖) (x : E) : a * ‖x‖ ≤ ‖f x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨e, hu⟩ := eq_smul_unit hx
  rw [congrArg f e, hf, norm_smul, norm_ofReal_norm, mul_comm]
  exact mul_le_mul_of_nonneg_left (h1 _ hu) (norm_nonneg _)

end Scale

/-! ### The instance: the cultivation check stage repeated until it accepts -/

section Cultivation

open Matrix CultivationCoherent Cultivation

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {M : Matrix (∀ i, X i) (∀ i, X i) ℂ} {q : ℝ} {n : ℕ}

/-- The accepted branch of one attempt of the check stage, on the magic state `ψ` and the bath
vector `h`. -/
noncomputable def acc (N : Stage H M q n) (ψ : (∀ i, X i) → ℂ) (h : H) : Sp X H :=
  MultilinearMap.mkPiAlgebraFin ℂ (n + 1) _ N.V (vecT ψ h)

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] in
theorem vecT_smul (ψ : (∀ i, X i) → ℂ) (c : ℂ) (h : H) :
    vecT ψ (c • h) = c • vecT ψ h := by
  ext x
  simp [vecT, smul_comm c (ψ x) h]

theorem acc_smul (N : Stage H M q n) (ψ : (∀ i, X i) → ℂ) (c : ℂ) (h : H) :
    acc N ψ (c • h) = c • acc N ψ h := by
  rw [acc, vecT_smul, map_smul, acc]

/-- **One attempt, on a unit bath vector: the accepted branch is within `β` of a correct
output**, with `β = C(n + 1, t + 1) (2 e q) ^ (t + 1)`, without normalization. -/
theorem acc_split_unit [Nontrivial (Sp X H)] (hM : IsTransversalCheck M) {Q : QCode (∀ i, X i)}
    (hMQ : ∀ ψ ∈ Q, M *ᵥ ψ ∈ Q) {t : ℕ} (hQ : QCode.DistGE Q (t + 1)) (hq : 0 ≤ q)
    (N : Stage H M q n) {ψ : (∀ i, X i) → ℂ} (hψ : ψ ∈ Q) (hψ1 : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (hsmall : 2 * q * (((n + 1 : ℕ) : ℝ) - t - 1) ≤ t + 1) {h : H} (hh : ‖h‖ = 1) :
    ∃ g ∈ corr (H := H) M Q ψ,
      ‖acc N ψ h - g‖ ≤ ((n + 1).choose (t + 1) : ℝ) * (Real.exp 1 * (2 * q)) ^ (t + 1) := by
  set W := CoherentPostselection.markovOut N.G N.D (vecT ψ h) with hWdef
  have hv1 : ‖vecT ψ h‖ ≤ 1 := by
    have := norm_vecT ψ h
    rw [hψ1, hh, one_pow, one_mul] at this
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this.le
  have hN : ∀ l, ‖N.D l + N.G l‖ ≤ 1 := fun l => by
    cases hk : N.kind l with
    | none => rw [N.D_check l hk, zero_add, N.G_of_none hk]; exact norm_tens_proj_le hM
    | some s => rw [N.G_of_some hk]; exact N.norm_V_le l s hk
  have hWq : IsLocallyBounded W fun _ => q := fun S =>
    (CoherentPostselection.isLocallyBounded_markovOut N.G N.D hN hv1 S).trans
      (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun l _ => N.norm_D_le l)
  have hsum : ∑ Φ, W Φ = acc N ψ h := by
    simp only [hWdef, CoherentPostselection.markovOut, ← sum_apply,
      MarkovianNoise.sum_markovWeight]
    rfl
  refine ⟨∑ Φ with ¬ t + 1 ≤ #Φ, W Φ, Submodule.sum_mem _ fun Φ hΦ =>
    N.markovOut_mem_corr hM hMQ hQ hψ h (by simpa using hΦ), ?_⟩
  rw [← hsum, ← sum_filter_add_sum_filter_not univ (fun Φ => t + 1 ≤ #Φ), add_sub_cancel_right]
  exact CoherentPostselection.norm_sum_card_ge_le hWq hq (A := n + 1) (by simp) hsmall

/-- **Magic state cultivation, repeated until success, under coherent noise with a bath.**
Let `M` be a transversal check preserving a code `Q` of distance at least `t + 1`, and `ψ ∈ Q`
a normalized `+1` eigenvector of `M`. One attempt runs the check stage `N` (`n + 1` locations,
ideal checks and single-site slots with faults of norm at most `q`, a bath with memory) on
`ψ ⊗ h`. Its accepted branch is `acc N ψ`, and its rejected branch is any map `R` on the bath
with `‖acc N ψ h‖ ^ 2 + ‖R h‖ ^ 2 ≤ ‖h‖ ^ 2`. Let `r' = (1 + q) ^ (n + 1) - 1 < 1` and
`2 q (n + 1 - t - 1) ≤ t + 1`, as in `Stage.stage_bound`.

Then for every bath vector `h` and every number `K` of attempts, the records
`acc N ψ (R^[j] h)`, `j < K`, are within `C(n + 1, t + 1) (2 e q) ^ (t + 1) / (1 - r) + r ^ K`
of correct outputs (`corr M Q ψ`), with `r = √(1 - (1 - r') ^ 2)`, counting the failure branch
`R^[K] h`, in the norm of the direct sum and relative to `‖h‖`. -/
theorem cultivation_factory [Nontrivial (Sp X H)] (hM : IsTransversalCheck M)
    {Q : QCode (∀ i, X i)} (hMQ : ∀ ψ ∈ Q, M *ᵥ ψ ∈ Q) {t : ℕ} (hQ : QCode.DistGE Q (t + 1))
    (hq : 0 ≤ q) (N : Stage H M q n) {ψ : (∀ i, X i) → ℂ} (hψ : ψ ∈ Q) (hMψ : M *ᵥ ψ = ψ)
    (hψ1 : ∑ x, ‖ψ x‖ ^ 2 = 1) (hc : (1 + q) ^ (n + 1) - 1 < 1)
    (hsmall : 2 * q * (((n + 1 : ℕ) : ℝ) - t - 1) ≤ t + 1) (R : H → H)
    (hR : ∀ h, ‖acc N ψ h‖ ^ 2 + ‖R h‖ ^ 2 ≤ ‖h‖ ^ 2) (K : ℕ) (h : H) :
    ∃ g : ℕ → Sp X H, (∀ j, g j ∈ corr (H := H) M Q ψ) ∧
      √(∑ j ∈ range K, ‖acc N ψ (R^[j] h) - g j‖ ^ 2 + ‖R^[K] h‖ ^ 2) ≤
        (((n + 1).choose (t + 1) : ℝ) * (Real.exp 1 * (2 * q)) ^ (t + 1) /
            (1 - √(1 - (1 - ((1 + q) ^ (n + 1) - 1)) ^ 2)) +
          √(1 - (1 - ((1 + q) ^ (n + 1) - 1)) ^ 2) ^ K) * ‖h‖ := by
  set r' := (1 + q) ^ (n + 1) - 1 with hr'
  have hr'0 : 0 ≤ r' := by
    have : 1 ≤ (1 + q) ^ (n + 1) := one_le_pow₀ (by linarith)
    linarith
  have ha : 0 ≤ 1 - r' := by linarith
  -- the accepted norm, for every bath vector
  have hlow : ∀ h : H, (1 - r') * ‖h‖ ≤ ‖acc N ψ h‖ :=
    le_norm_of_unit (acc_smul N ψ) (fun h hh =>
      (N.stage_bound hM hMQ hQ hq hψ hMψ hψ1 hh hc hsmall).1)
  -- the rejected amplitude
  have hR' : ∀ h, ‖R h‖ ≤ √(1 - (1 - r') ^ 2) * ‖h‖ := fun h => by
    rw [← Real.sqrt_sq (norm_nonneg h), ← Real.sqrt_mul (by nlinarith)]
    refine Real.le_sqrt_of_sq_le ?_
    have h1 := pow_le_pow_left₀ (by positivity) (hlow h) 2
    nlinarith [hR h]
  have hr1 : √(1 - (1 - r') ^ 2) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    have : 0 < 1 - r' := by linarith
    nlinarith
  exact factory_exists (acc N ψ) _ R (Real.sqrt_nonneg _) hr1 (by positivity) hR'
    (exists_mem_of_unit (corr (H := H) M Q ψ) (acc_smul N ψ) fun h hh =>
      acc_split_unit hM hMQ hQ hq N hψ hψ1 hsmall hh) K h

end Cultivation

end RepeatUntilSuccess
