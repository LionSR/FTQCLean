/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.LocalWork

/-!
# Data-dependent partitions from a local work density

Start with a grid at any dyadic scale. Only regions with at least
`d` data qubits need to be subdivided. Use a fresh shift in each
region, so the price of further refinement depends only on the
outgoing work density and the number of data qubits.
-/

open Finset

namespace AtomArray.Transport.LinkMeasure

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {pos : ι → Point} {d : ℕ}
  {U : Finset Point} {μ : LinkMeasure} {B k : ℝ}

private def Covers (pos : ι → Point) (μ : LinkMeasure) (d : ℕ) (U : Finset Point)
    (m : ℝ) : Prop :=
  ∃ P : Finpartition U, Light pos d P.parts (sites pos U) ∧
    d * (∑ V ∈ P.parts, μ.boundary V) ≤ m

private theorem Covers.single (hm : Monotone μ) (hu : (sites pos U).card < d)
    {m : ℝ} (hv : 0 ≤ m) : Covers pos μ d U (d * μ.boundary U + m) := by
  let P : Finpartition U := ⊤
  obtain ⟨he, hd⟩ := sites_partition pos P
  refine ⟨P, ⟨he, hd, fun V hV => ?_⟩, ?_⟩
  · rwa [(Finpartition.mem_parts_top.mp hV).1]
  refine le_trans ?_ (le_add_of_nonneg_right hv)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
  simpa using sum_le_sum_of_subset_of_nonneg (Finpartition.parts_top_subset U)
    (f := μ.boundary) (fun _ _ _ => cost_nonneg hm _)

private theorem Covers.combine (P : Finpartition U) {m : Finset Point → ℝ}
    (h : ∀ V ∈ P.parts, Covers pos μ d V (m V)) :
    Covers pos μ d U (∑ V ∈ P.parts, m V) := by
  choose Q hq hc using h
  obtain ⟨he, hd⟩ := sites_partition pos (P.bind Q)
  refine ⟨P.bind Q, ⟨he, hd, ?_⟩, ?_⟩
  · intro W hW
    obtain ⟨V, hV, hw⟩ := Finpartition.mem_bind.mp hW
    exact (hq V hV).small W hw
  have hs : ∑ W ∈ (P.bind Q).parts, μ.boundary W =
      ∑ V ∈ P.parts.attach, ∑ W ∈ (Q V.val V.property).parts, μ.boundary W :=
    Finpartition.sum_combine (fun V : P.parts => Q V.val V.property)
      P.supIndep.attach μ.boundary
  rw [hs, mul_sum, ← sum_attach P.parts m]
  exact sum_le_sum fun V _ => hc V.val V.property

private theorem Covers.refine (P : Finpartition U) (x : ℝ)
    (h : ∀ V ∈ P.parts,
      Covers pos μ d V (d * μ.boundary V + x * (sites pos V).card)) :
    Covers pos μ d U
      (d * (∑ V ∈ P.parts, μ.boundary V) + x * (sites pos U).card) := by
  have hc := Covers.combine (pos := pos) (μ := μ) (d := d)
    (m := fun V => d * μ.boundary V + x * (sites pos V).card) P h
  have hd := sites_partition pos P
  have he : ∑ V ∈ P.parts, (sites pos V).card = (sites pos U).card :=
    (card_biUnion hd.2).symm.trans (congrArg card hd.1)
  rwa [sum_add_distrib, ← mul_sum, ← mul_sum, ← Nat.cast_sum, he] at hc

private theorem Covers.mono {m n : ℝ} (h : Covers pos μ d U m) (hl : m ≤ n) :
    Covers pos μ d U n := by
  obtain ⟨P, hp, hc⟩ := h
  exact ⟨P, hp, hc.trans hl⟩

private theorem subdivide (hd : 2 ≤ d) (hp : Function.Injective pos) (hm : Monotone μ)
    (hB : 0 ≤ B) (hb : ∀ U, μ.outgoing U ≤ B * U.card) (t : ℕ)
    (hu : U.card ≤ (2 ^ t) ^ 2) :
    Covers pos μ d U (d * μ.boundary U + 8 * B * 2 ^ t * (sites pos U).card) := by
  induction t generalizing U with
  | zero =>
    have hn := card_sites_le hp U
    norm_num at hu
    exact .single hm (by omega) (by positivity)
  | succ t ih =>
    by_cases h : (sites pos U).card < d
    · exact .single hm h (by positivity)
    obtain ⟨P, hP, hc⟩ := split hm (show 0 < 2 ^ t by positivity) U
    have hm' := Covers.refine (pos := pos) (μ := μ) (d := d) P (8 * B * 2 ^ t)
      (fun _ hV => ih (hP _ hV))
    refine hm'.mono ?_
    have hu' : (U.card : ℝ) ≤ (2 ^ (t + 1)) ^ 2 := by exact_mod_cast hu
    have hd' : (d : ℝ) ≤ (sites pos U).card := by exact_mod_cast le_of_not_gt h
    push_cast at hc
    have hu'' := (hb U).trans (mul_le_mul_of_nonneg_left hu' hB)
    have hx : (∑ V ∈ P.parts, μ.boundary V) ≤ μ.boundary U + 8 * B * 2 ^ t := by
      apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2 ^ t by positivity)
      rw [pow_succ (2 : ℝ) t] at hu''
      linarith only [hu'', hc]
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg d),
      mul_le_mul_of_nonneg_left hd' (by positivity : 0 ≤ 8 * B * 2 ^ t)]

/-- A lower bound on the cost of every partition into light regions. -/
def Requires (pos : ι → Point) (μ : LinkMeasure) (d : ℕ) (U : Finset Point) (k : ℝ) : Prop :=
  ∀ P : Finpartition U, Light pos d P.parts univ → k ≤ μ.cost (incidences P)

theorem Requires.one (h : Requires pos μ d U k) (hd : 2 ≤ d)
    (hp : Function.Injective pos) (hm : Monotone μ)
    (hu : sites pos U = univ) (hc : μ.boundary U = 0) :
    k ≤ 2 * μ.cost length := by
  obtain ⟨P, hP, hx⟩ := split hm (show 0 < 1 by decide) U
  obtain ⟨he, hj⟩ := sites_partition pos P
  have hh : Light pos d P.parts univ := by
    refine ⟨he.trans hu, hj, fun V hV => ?_⟩
    exact (card_sites_le hp _).trans_lt ((hP V hV).trans_lt (by norm_num; omega))
  simp only [Nat.cast_one, one_mul, hc, zero_add] at hx
  exact (h P hh).trans ((μ.incidence_cost P).trans_le (hx.trans
    (mul_le_mul_of_nonneg_left (outgoing_le hm U) (by norm_num))))

/-- A work constraint at every dyadic scale. The boundary hypotheses
refer only to the finite region containing the whole network. -/
theorem Requires.scales (h : Requires pos μ d U k) (hd : 2 ≤ d)
    (hp : Function.Injective pos) (hm : Monotone μ)
    (hB : 0 ≤ B) (hb : ∀ V, μ.outgoing V ≤ B * V.card)
    (hu : sites pos U = univ) (hc : μ.boundary U = 0) (t : ℕ) :
    d * k * 2 ^ t ≤ 2 * d * μ.cost length + 8 * (B * Fintype.card ι) * (2 ^ t) ^ 2 := by
  obtain ⟨P, hP, hx⟩ := split hm (show 0 < 2 ^ t by positivity) U
  have hs := Covers.refine (pos := pos) (μ := μ) (d := d) P (8 * B * 2 ^ t)
    (fun _ hV => subdivide hd hp hm hB hb t (hP _ hV))
  rw [hu, card_univ] at hs
  obtain ⟨Q, hQ, hprice⟩ := hs
  rw [hu] at hQ
  have hlow := (h Q hQ).trans_eq (μ.incidence_cost Q)
  have hl := (mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg d)).trans hprice
  rw [hc, mul_zero, zero_add] at hx
  push_cast at hx
  have ha := hx.trans (mul_le_mul_of_nonneg_left (outgoing_le hm U) (by norm_num))
  linarith only [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg d),
    mul_le_mul_of_nonneg_right hl (by positivity : (0 : ℝ) ≤ 2 ^ t)]

private theorem balance {D W : ℝ} (hd : 0 ≤ D) (hB : 0 ≤ B) (hk : 0 ≤ k)
    (hk' : k ≤ 2 * W)
    (h : ∀ t : ℕ, D * k * 2 ^ t ≤ 2 * D * W + 8 * B * (2 ^ t) ^ 2) :
    k ^ 2 * D ≤ 72 * B * W := by
  have hW : 0 ≤ W := by linarith
  rcases hk.eq_or_lt with h₀ | h₀
  · rw [← h₀, zero_pow (by decide : 2 ≠ 0), zero_mul]
    positivity
  have hv : 1 ≤ 6 * W / k := (le_div_iff₀ h₀).mpr (by linarith)
  obtain ⟨t, ht, ht'⟩ := exists_nat_pow_near hv (by norm_num : (1 : ℝ) < 2)
  rw [le_div_iff₀ h₀] at ht
  rw [div_lt_iff₀ h₀, pow_succ] at ht'
  have hs := mul_nonneg (sub_nonneg.mpr ht)
    (sub_nonneg.mpr (by linarith : 3 * W ≤ 2 ^ t * k))
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < (2 ^ t) ^ 2)
  linarith only [mul_nonneg hd hs, mul_le_mul_of_nonneg_right (h t) hW]

/-- **Quadratic work-density tradeoff.** No deterministic interaction
range, boundary congestion estimate, or tail moment above the first
is assumed. In particular the weights may be survival probabilities. -/
theorem Requires.work_bound (h : Requires pos μ d U k) (hd : 2 ≤ d)
    (hp : Function.Injective pos) (hm : Monotone μ) (hk : 0 ≤ k)
    (hB : 0 ≤ B) (hb : ∀ V, μ.outgoing V ≤ B * V.card)
    (hu : sites pos U = univ) (hc : μ.boundary U = 0) :
    k ^ 2 * d ≤ 72 * (B * Fintype.card ι) * μ.cost length :=
  balance (Nat.cast_nonneg _) (by positivity) hk (h.one hd hp hm hu hc)
    (h.scales hd hp hm hB hb hu hc)

end AtomArray.Transport.LinkMeasure
