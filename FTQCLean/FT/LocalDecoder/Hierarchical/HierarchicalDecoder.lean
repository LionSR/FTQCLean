/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.Latency.CoarseNoise

/-!
# Hierarchical decoders on the space-time graph

A decoder for the memory on `(ℤ/L)^D` with noisy measurements is composed of a local decoder with
parameter `R` and a decoder for the blocks of side `b ≥ 14R + 3`:

1. correct with the local decoder, which reads the syndrome within distance `6R`;
2. move the remaining syndrome of every block to the corner of the block;
3. apply the decoder for blocks to the parities of the blocks, and use straight paths between
   corners.

* `corrects_compose`: this corrects an error if the decoder for blocks corrects a certain error on
  the coarse faults.
* `suppresses_compose`: a bound for the failure probability of the decoder for blocks, for all local
  stochastic noise of rate `p'`, is a bound for the composed decoder at the rate `p`, with the
  relation between `p` and `p'` of `isLocalStochastic_coarse`.
-/

open Finset Peeling UnionFind

namespace LocalDecoder.Memory

open Torus

variable {D L T L' T' b : ℕ} [NeZero L] [NeZero L']

theorem relBd_st_eq (z : Fault D L T → F2) : relBd stEnds stOpen z = bd stEnds z := by
  funext v; rw [relBd_eq_ite, ite_eq_right not_false]

/-- A decoder: a correction for every syndrome on the space-time graph. -/
abbrev StDecoder (D L T : ℕ) : Type := (Vert D L T → F2) → Fault D L T → F2

/-- The residual error has no syndrome and does not wind around the torus. -/
def Corrects (dec : StDecoder D L T) (z : Fault D L T → F2) : Prop :=
  bd stEnds (z + dec (bd stEnds z)) = 0 ∧ z + dec (bd stEnds z) ∈ stNoWinding D L T

open Classical in
/-- For all local stochastic noise of rate `p` the probability that the decoder fails for some error
on the faults is at most `δ`. -/
def Suppresses (dec : StDecoder D L T) (p δ : ℝ) : Prop :=
  ∀ w : Finset (Fault D L T) → ℝ, IsLocalStochastic w (fun _ => p) →
    ∑ Φ with ∃ z : Fault D L T → F2, (∀ e, z e ≠ 0 → e ∈ Φ) ∧ ¬ Corrects dec z, w Φ ≤ δ

/-- The local decoder on the space-time graph. -/
noncomputable def localDecoder (D L T R : ℕ) [NeZero L] : StDecoder D L T :=
  localCorr stEnds stOpen stNumber R

/-- **The composed decoder.** -/
noncomputable def compose (hT : T + 1 = b * (T' + 1)) (hb : 0 < b) (hL : L = b * L') (R : ℕ)
    (dec' : StDecoder D L' T') : StDecoder D L T := fun σ =>
  let c := localDecoder D L T R σ
  let τ := σ + bd stEnds c
  c + ((coarsen hT hb hL).clean τ +
    (coarsen hT hb hL).lift (dec' ((coarsen hT hb hL).pushV τ)))

/-- A cycle near a vertex does not wind around the torus. -/
theorem mem_stNoWinding_of_close {R : ℕ} (hR : 2 * R + 1 < L) {c : Fault D L T → F2}
    (hc : bd stEnds c = 0) (h : ∃ v, ∀ e, c e ≠ 0 → Close stEnds R v (stEnds e).1) :
    c ∈ stNoWinding D L T := by
  obtain ⟨v, hv⟩ := h
  rw [mem_stNoWinding_iff]
  intro i
  -- a plane that the cycle does not cross
  rw [← stFlux_eq hc i (v.1 i + ((R + 1 : ℕ) : ZMod L))]
  unfold stFlux
  refine sum_eq_zero fun e _ => ?_
  by_cases h0 : c e = 0
  · rw [h0, zero_mul]
  obtain ⟨⟨x, j⟩, s⟩ | ⟨x, s⟩ := e
  · simp only
    rw [ite_eq_right, mul_zero]
    rintro ⟨rfl, hx⟩
    obtain ⟨k, hk, hki⟩ := (stNear_of_close (hv _ h0)).1 j
    change x j = v.1 j + k at hki
    rw [hx] at hki
    have h1 : (((R + 1 : ℕ) - k : ℤ) : ZMod L) = 0 := by
      have := add_left_cancel hki
      push_cast at this ⊢
      rw [this, sub_self]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
    have h2 := abs_le.1 hk
    have h3 := Int.le_of_dvd (by push_cast; omega) h1
    push_cast at h3
    omega
  · exact mul_zero _

/-- **The composed decoder is right if the decoder for blocks is right** for a certain error on the
coarse faults. -/
theorem corrects_compose (hT : T + 1 = b * (T' + 1)) (hb : 0 < b) (hL : L = b * L') {R : ℕ}
    (hR : 2 * R + 1 < L) (dec' : StDecoder D L' T') {z : Fault D L T → F2}
    {Φ : Finset (Fault D L T)} (hz : ∀ e, z e ≠ 0 → e ∈ Φ) :
    ∃ z' : Fault D L' T' → F2, (∀ e, z' e ≠ 0 → e ∈ coarseFaults hT L' R Φ) ∧
      (Corrects dec' z' → Corrects (compose hT hb hL R dec') z) := by
  classical
  set Q := coarsen (D := D) hT hb hL with hQ
  set w := residual stEnds stOpen stNumber R z with hw
  -- the cycles near a vertex
  let S : Submodule F2 (Fault D L T → F2) := stNoWinding D L T
  obtain ⟨z₁, hbad, hS, hbd⟩ := exists_residual (ends := stEnds (D := D) (L := L) (T := T))
    (O := stOpen) (num := stNumber) (fun _ => not_false) stNumber_injective (R := R) hz (S := S)
    (fun c hc hv => mem_stNoWinding_of_close hR (by rwa [relBd_st_eq] at hc) hv)
  rw [← hw] at hS hbd
  rw [relBd_st_eq, relBd_st_eq] at hbd
  refine ⟨Q.push z₁, fun e' he' => ?_, fun hc => ?_⟩
  · obtain ⟨e, h1, h2⟩ := Q.exists_of_push_ne he'
    refine mem_coarseFaults.2 ⟨(stEnds e).1, ?_, hbad e h1 false⟩
    rw [Q.over e e' h2]
    rfl
  -- the total residual error
  set c := dec' (Q.pushV (bd stEnds w)) with hcdef
  have hsyn : bd stEnds (Q.push z₁) = Q.pushV (bd stEnds w) := by rw [Q.bd_push, hbd]
  have hc' : bd stEnds (Q.push z₁ + c) = 0 ∧ Q.push z₁ + c ∈ stNoWinding D L' T' := by
    have := hc
    unfold Corrects at this
    rwa [hsyn] at this
  have hw0 : bd stEnds (w + z₁) = 0 := by rw [map_add, hbd, F2.vec_add_self]
  have hsplit : Q.push w + c = Q.push (w + z₁) + (Q.push z₁ + c) := by
    rw [map_add, add_assoc, ← add_assoc (Q.push z₁), F2.vec_add_self, zero_add]
  have h1 : bd stEnds (Q.push w + c) = 0 := by
    rw [hsplit, map_add, Q.bd_push, hw0, map_zero, hc'.1, add_zero]
  have h2 : Q.push w + c ∈ stNoWinding D L' T' := by
    rw [hsplit]
    exact Submodule.add_mem _ ((push_mem_stNoWinding hT hb hL hw0).2 hS) hc'.2
  have htotal : z + compose hT hb hL R dec' (bd stEnds z) = Q.total w c := by
    have h3 : bd stEnds z + bd stEnds (localDecoder D L T R (bd stEnds z)) = bd stEnds w := by
      rw [hw, UnionFind.residual, relBd_st_eq, map_add]; rfl
    unfold compose
    simp only [h3, ← hQ]
    rw [← hcdef, ← add_assoc]
    unfold Coarsening.total
    rw [hw, UnionFind.residual, relBd_st_eq]
    rfl
  unfold Corrects
  rw [htotal]
  have h3 := Q.bd_total h1
  exact ⟨h3, (push_mem_stNoWinding hT hb hL h3).1 (by rw [← hQ, Q.push_total]; exact h2)⟩

/-- **Bounds for the decoder for blocks are bounds for the composed decoder.** -/
theorem suppresses_compose (hD : 0 < D) (hT : T + 1 = b * (T' + 1)) (hb : 0 < b)
    (hL : L = b * L') {R : ℕ} (hbR : 14 * R + 3 ≤ b) {p q p' δ : ℝ} (hp0 : 0 ≤ p) (hq0 : 0 ≤ q)
    (hpq : p ≤ q ^ 10) (hq : 16 * Real.exp 1 * (D + 1) * q ≤ 1) (hp0' : 0 ≤ p') (hp1' : p' ≤ 1)
    (hrate : (3 * b : ℝ) ^ (D + 1) * (8 * Real.exp 1 * (D + 1) * q) ^ (R + 1) ≤
      p' ^ ((D + 1) * 3 ^ (D + 1))) {dec' : StDecoder D L' T'} (h : Suppresses dec' p' δ) :
    Suppresses (compose hT hb hL R dec') p δ := by
  classical
  intro w hw
  have h1 := h _ (isLocalStochastic_coarse hD hT hL hbR hw hp0 hq0 hpq hq hp0' hp1' hrate)
  rw [sum_pathPushWeight] at h1
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ => hw.nonneg Φ) h1
  simp only [mem_filter, mem_univ, true_and] at hΦ ⊢
  obtain ⟨z, hz, hfail⟩ := hΦ
  have hL' : 0 < L' := Nat.pos_of_ne_zero (NeZero.ne L')
  have hRL : 2 * R + 1 < L := by
    rw [hL]
    calc 2 * R + 1 < b := by omega
      _ ≤ b * L' := Nat.le_mul_of_pos_right b hL'
  obtain ⟨z', h2, h3⟩ := corrects_compose hT hb hL hRL dec' hz
  exact ⟨z', h2, fun h4 => hfail (h3 h4)⟩

/-- **One level.** The local decoder with parameter `R` fails with probability at most
`(T+1) L^D (r^L + r^(R+1))`, `r = 8 e (D+1) q`. -/
theorem suppresses_local (hD : 0 < D) (hL : 2 ≤ L) {R : ℕ} {p q : ℝ} (hp0 : 0 ≤ p) (hq0 : 0 ≤ q)
    (hpq : p ≤ q ^ 10) (hq : 16 * Real.exp 1 * (D + 1) * q ≤ 1) :
    Suppresses (localDecoder D L T R) p ((T + 1) * (L : ℝ) ^ D *
      ((8 * Real.exp 1 * (D + 1) * q) ^ L + (8 * Real.exp 1 * (D + 1) * q) ^ (R + 1))) := by
  classical
  intro w h
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  set r := 8 * Real.exp 1 * (D + 1) * q with hr
  have hr0 : 0 ≤ r := by positivity
  have hr2 : r ≤ 1 / 2 := by rw [hr]; linarith
  have hrr : 2 * Real.exp 1 * ((4 * (D + 1) : ℕ) : ℝ) * q = r := by rw [hr]; push_cast; ring
  have hq1 : q ≤ 1 := by
    have h1 : (1 : ℝ) ≤ 16 * Real.exp 1 * (D + 1) := by nlinarith
    nlinarith
  have hr1 : 2 * Real.exp 1 * ((4 * (D + 1) : ℕ) : ℝ) * q < 1 := by rw [hrr]; linarith
  have hdeg := st_card_neighbor_le (L := L) (T := T) hD
  have hpre := prefactor_le D L T hr0 hr2
  have hdense := SimpleGraph.prob_exists_fracFaulty_connected_le
    (edgeGraph (stEnds (D := D) (L := L) (T := T)) stOpen) (M := 10) (by norm_num) hdeg (by omega)
    (Nat.succ_le_succ (Nat.zero_le R)) h hp0 hq0 hq1 hpq hr1
  have hfail := Automaton.prob_run_fail_le (O := stOpen) (num := stNumber)
    (stNumber_injective (D := D) (L := L) (T := T)) hL
    (fun w hw hw' => mem_stNoWinding hw hw') hdeg (by omega) h hp0 hq0 hq1
    (hpq.trans (pow_le_pow_of_le_one hq0 hq1 (by norm_num))) hr1 0 0
  rw [hrr] at hdense hfail
  rw [mul_add]
  refine le_trans ?_ (add_le_add (hfail.trans (hpre _)) (hdense.trans (hpre _)))
  rw [← sum_union_inter]
  refine le_add_of_le_of_nonneg (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_)
    fun Φ _ _ => h.nonneg Φ) (sum_nonneg fun Φ _ => h.nonneg Φ)
  simp only [mem_union, mem_filter, mem_univ, true_and] at hΦ ⊢
  obtain ⟨z, hz, hno⟩ := hΦ
  have hsub : faults z ∅ ⊆ Φ := fun e he => hz e (by simpa [faults] using he)
  by_cases hdn : Dense stEnds stOpen R (faults z ∅)
  · right
    obtain ⟨A, h1, h2, h3⟩ := hdn
    exact ⟨A, h1, h2, h3.trans (Nat.mul_le_mul_left _
      (card_le_card (inter_subset_inter_left hsub)))⟩
  · left
    by_contra hgood
    refine hno ?_
    have h1 : localDecoder D L T R (bd stEnds z) =
        Automaton.ufCorr stEnds stOpen stNumber (relBd stEnds stOpen z) ∅ := by
      rw [← relBd_st_eq]
      exact funext (localCorr_eq_ufCorr (fun _ => not_false) hdn)
    have h2 := Automaton.run_out_final (ends := stEnds (D := D) (L := L) (T := T)) (O := stOpen)
      (σ := relBd stEnds stOpen z) (ε := ∅) stNumber_injective 0 0 le_rfl
    have h3 := Automaton.relBd_run_out (ends := stEnds (D := D) (L := L) (T := T)) (O := stOpen)
      stNumber_injective 0 0 le_rfl z ∅
    unfold Corrects
    rw [h1, ← h2]
    refine ⟨?_, ?_⟩
    · rw [relBd_st_eq] at h3 ⊢
      rw [map_add, ← relBd_st_eq (Automaton.run _ _ _ _ _ _ _ _).out, relBd_st_eq, h3,
        F2.vec_add_self]
    · by_contra hne
      exact hgood ⟨z, ∅, _, hsub, le_rfl, hne⟩

end LocalDecoder.Memory
