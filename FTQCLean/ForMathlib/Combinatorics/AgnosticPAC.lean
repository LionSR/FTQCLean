/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.VCUniform

/-!
# Agnostic PAC learning by empirical risk minimisation

Labelled examples are pairs `(a, b) ∈ α × Bool` drawn from an arbitrary distribution `r`; no
target concept is assumed. A hypothesis `h ⊆ α` predicts the label `a ∈ h`, and it errs on the
**loss set** `{(a, b) : (a ∈ h) ↔ b = false}`. Its **risk** is the mass of the loss set, and its
empirical loss on a sample is the number of sample points in the loss set.

**Theorem** (`AgnosticPAC.erm`). For a hypothesis class `𝒞` of VC dimension at most `d` and
`ε² m ≥ 2`, with probability at least `1 - 4 Φ_d(2m) e^{-ε² m/8}` over `m` samples, every
empirical risk minimiser `ĥ ∈ 𝒞` has risk less than `risk h + 2ε` for every `h ∈ 𝒞`.

**Proof.** The loss sets of `𝒞` have VC dimension at most that of `𝒞`
(`AgnosticPAC.vcDim_loss_le`): a shattered set of labelled points cannot contain both labels of
one point, and its projection is shattered by `𝒞`. By the VC inequality, with the stated
probability all empirical losses are within `ε m` of `m` times the risks, and then an empirical
minimiser loses at most `2ε` against any competitor.

## References

* D. Haussler, *Decision theoretic generalizations of the PAC model for neural net and other
  learning applications*, Inform. and Comput. 100 (1992).
* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning*, Theorem 6.7.
-/

open Finset DiscreteEntropy Real

namespace AgnosticPAC

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The loss set of `h`: the labelled points on which `h` predicts the wrong label. -/
def loss (h : Finset α) : Finset (α × Bool) := univ.filter fun p => (p.1 ∈ h ↔ p.2 = false)

theorem mem_loss {h : Finset α} {p : α × Bool} : p ∈ loss h ↔ (p.1 ∈ h ↔ p.2 = false) := by
  simp [loss]

/-- Loss sets do not increase the VC dimension. -/
theorem vcDim_loss_le (𝒞 : Finset (Finset α)) : (𝒞.image loss).vcDim ≤ 𝒞.vcDim := by
  refine Finset.sup_le fun S hS => ?_
  have hsh := mem_shatterer.1 hS
  have key : ∀ t ⊆ S, ∃ h ∈ 𝒞, ∀ p ∈ S, ((p.1 ∈ h ↔ p.2 = false) ↔ p ∈ t) := by
    intro t ht
    obtain ⟨u, hu, hut⟩ := hsh ht
    obtain ⟨h, hh, rfl⟩ := mem_image.1 hu
    refine ⟨h, hh, fun p hp => ?_⟩
    rw [← hut, mem_inter, mem_loss]
    tauto
  have hinj : Set.InjOn Prod.fst (S : Set (α × Bool)) := by
    intro p hp q hq hpq
    by_contra hne
    obtain ⟨h, -, hh⟩ := key {p, q} (by
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact hp
      · rw [mem_singleton.1 hx]; exact hq)
    have h1 := (hh p hp).2 (mem_insert_self p {q})
    have h2 := (hh q hq).2 (mem_insert_of_mem (mem_singleton_self q))
    rw [hpq] at h1
    apply hne
    refine Prod.ext hpq ?_
    cases hp2 : p.2 <;> cases hq2 : q.2 <;> simp_all
  rw [← card_image_of_injOn hinj]
  refine Shatters.card_le_vcDim fun t' ht' => ?_
  obtain ⟨h, hh, hht⟩ := key (S.filter fun p => (p.1 ∈ t' ↔ p.2 = false)) (filter_subset _ _)
  refine ⟨h, hh, ?_⟩
  ext a
  simp only [mem_inter, mem_image]
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, ha⟩
    have := hht p hp
    rw [mem_filter] at this
    tauto
  · intro ha
    obtain ⟨p, hp, rfl⟩ := mem_image.1 (ht' ha)
    refine ⟨⟨p, hp, rfl⟩, ?_⟩
    have := hht p hp
    rw [mem_filter] at this
    tauto

/-- The risk of `h` under `r`. -/
def risk (r : α × Bool → ℝ) (h : Finset α) : ℝ := ∑ p ∈ loss h, r p

/-- The empirical loss of `h` on the sample `x`. -/
def empLoss {m : ℕ} (x : Fin m → α × Bool) (h : Finset α) : ℕ :=
  #(univ.filter fun i => x i ∈ loss h)

/-- **Agnostic PAC learning by ERM.** With probability at least `1 - 4 Φ_d(2m) e^{-ε² m/8}`, every
empirical risk minimiser over `𝒞` has risk within `2ε` of every hypothesis in `𝒞`. -/
theorem erm {r : α × Bool → ℝ} (hr0 : ∀ p, 0 ≤ r p) (hr1 : ∑ p, r p = 1)
    (𝒞 : Finset (Finset α)) {d : ℕ} (hd : 𝒞.vcDim ≤ d) {ε : ℝ} (hε : 0 < ε) {m : ℕ}
    (hm : 2 ≤ ε ^ 2 * m) :
    ∑ x : Fin m → α × Bool, iid r x *
        (if ∃ h ∈ 𝒞, ∃ h' ∈ 𝒞, (∀ g ∈ 𝒞, empLoss x h ≤ empLoss x g) ∧
          risk r h' + 2 * ε ≤ risk r h then 1 else 0) ≤
      4 * (∑ i ∈ Iic d, (2 * m).choose i : ℕ) * exp (-(ε ^ 2 * m / 8)) := by
  have hm0 : (0 : ℝ) < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, Nat.cast_zero, mul_zero] at hm; norm_num at hm
    · exact Nat.cast_pos.2 h
  refine le_trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (iid_nonneg hr0 x))
    (UniformConvergence.vc_inequality hr0 hr1 (𝒞.image loss) ((vcDim_loss_le 𝒞).trans hd) hε hm)
  split_ifs with h1 h2 <;> try norm_num
  obtain ⟨h, hh, h', hh', hmin, hrisk⟩ := h1
  push Not at h2
  have dev : ∀ g ∈ 𝒞, |(empLoss x g : ℝ) - m * risk r g| < ε * m := fun g hg =>
    h2 _ (mem_image_of_mem _ hg)
  have hle : (empLoss x h : ℝ) ≤ empLoss x h' := by exact_mod_cast hmin h' hh'
  have d1 := (abs_lt.1 (dev h hh)).1
  have d2 := (abs_lt.1 (dev h' hh')).2
  have : m * (risk r h' + 2 * ε) ≤ m * risk r h := mul_le_mul_of_nonneg_left hrisk hm0.le
  nlinarith

end AgnosticPAC
