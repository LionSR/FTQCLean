/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.QuantumTannerSingleShot

/-!
# Repeated rounds of single-shot decoding

The decoder reads only the syndromes, which do not change when a word of `C_Z^⊥` is added to the
error. So a round of single-shot decoding applies to any error equivalent modulo `C_X` to a
small one. Iterating, with fresh data errors `f t` and syndrome noise `η t` in each round, the
accumulated error stays equivalent to a word of weight at most `b`, provided
`(1 + Δ K) |η t| + |f t| ≤ b` in every round and `b` lies within the decoding radius. The number
of rounds is unbounded: one noisy syndrome measurement per round suffices.

## Main results

* `QuantumTanner.noisySyn_add_of_mem_dual_C_Z`: the noisy syndromes depend on the error only
  modulo `C_Z^⊥`.
* `QuantumTanner.singleShot_round_of_equiv`: one round for an error equivalent to a small one.
* `QuantumTanner.singleShot_rounds`: the accumulated error stays bounded over all rounds.
-/

open Finset LinearCode

namespace QuantumTanner

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {A B : Finset G}
variable {CA : LinearCode F2 A} {CB : LinearCode F2 B} {ρ : ℝ} {Δ : ℕ}

/-- The noisy syndromes depend on the error only modulo `C_Z^⊥`. -/
theorem noisySyn_add_of_mem_dual_C_Z (e : Sq A B → F2) (η : Bool × G → A × B → F2)
    {z : Sq A B → F2} (hz : z ∈ (code CA CB).C_Z.dual) :
    noisySyn CA CB (e + z) η = noisySyn CA CB e η := by
  funext v
  simp only [noisySyn]
  rw [Submodule.Quotient.eq]
  have : chkView (e + z) v + η v - (chkView e v + η v) = chkView z v := by
    rcases v with ⟨_ | _, h⟩ <;> (funext p; simp [chkView, view])
  rw [this]
  rcases v with ⟨_ | _, h⟩
  · exact ((mem_dual_C_Z_iff z).1 hz h).1
  · exact ((mem_dual_C_Z_iff z).1 hz h).2

/-- The noisy syndromes of errors equivalent modulo `C_X` agree. -/
theorem noisySyn_eq_of_add_mem (η : Bool × G → A × B → F2) {x y : Sq A B → F2}
    (hxy : x + y ∈ (code CA CB).C_X) : noisySyn CA CB x η = noisySyn CA CB y η := by
  have hx : x = y + (x + y) := by
    rw [add_comm x y, ← add_assoc, F2.vec_add_self, zero_add]
  rw [hx, noisySyn_add_of_mem_dual_C_Z y η ((code CA CB).orth hxy)]

/-- **One round for an error equivalent to a small one.** If `x + y ∈ C_X` and `y` satisfies the
hypotheses of `singleShot_round`, the decoder run on the noisy syndromes of `x` stops, and at any
stop `x + ê + s ∈ C_X` for a word `s` of weight at most `(1 + Δ K) |η|`. -/
theorem singleShot_round_of_equiv {ε α δ L lamA lamB : ℝ} {d : ℕ} (hε : 0 < ε) (hε1 : ε < 1)
    (hρ : 0 < ρ) (hα : 0 < α) (hδ : 0 < δ) (hpe : IsProductExpanding CA CB ρ)
    (hA : A.card = Δ) (hB : B.card = Δ) (hΔ : 0 < Δ) (hδd : δ * Δ ≤ d)
    (hdA : ∀ x ∈ CA, x ≠ 0 → d ≤ hammingNorm x) (hdB : ∀ x ∈ CB, x ≠ 0 → d ≤ hammingNorm x)
    (hL : 0 ≤ L) (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB) (hlA : lamA ^ 2 ≤ L * Δ)
    (hlB : lamB ^ 2 ≤ L * Δ)
    (hspA : ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, leftOp A w g ^ 2 ≤ lamA ^ 2 * ∑ g, w g ^ 2)
    (hspB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lamB ^ 2 * ∑ g, v g ^ 2)
    (hαL : 512 * L * α ≤ (ε * δ) ^ 2) (hαδ : 8 * α ≤ ε * δ)
    (hbig : 768 * L ^ 2 ≤ (ε * ρ * α) ^ 2 * Δ)
    {dX : ℝ} (hdist : ∀ x ∈ (code CA CB).C_Z.dual, (hammingNorm x : ℝ) < dX →
      x ∈ (code CA CB).C_X)
    (x y : Sq A B → F2) (hxy : x + y ∈ (code CA CB).C_X) (η : Bool × G → A × B → F2)
    (hn1 : 8 * ((4 * hammingNorm y + 2 * noiseWt η) / (ρ * Δ) +
        (2 * hammingNorm y + noiseWt η) / ((1 - ε) * ρ * Δ)) ≤ ε * ρ * α * Fintype.card G)
    (hn2 : 8 * ((4 * hammingNorm y + 2 * noiseWt η) / (ρ * Δ) +
        (2 * hammingNorm y + noiseWt η) / ((1 - ε) * ρ * Δ)) ≤ ε * δ * Fintype.card G)
    (hX : 2 * hammingNorm y + noiseWt η + 2 * (2 * hammingNorm y + noiseWt η) / ((1 - ε) * ρ) +
        (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ))) * noiseWt η < dX) :
    (∃ L, Relation.ReflTransGen (Step CA CB (mismatch CA CB (noisySyn CA CB x η)) ε ρ)
        (Lines.zero CA CB) L ∧
      ∀ L', ¬ Step CA CB (mismatch CA CB (noisySyn CA CB x η)) ε ρ L L') ∧
    ∀ L, Relation.ReflTransGen (Step CA CB (mismatch CA CB (noisySyn CA CB x η)) ε ρ)
        (Lines.zero CA CB) L →
      (∀ L', ¬ Step CA CB (mismatch CA CB (noisySyn CA CB x η)) ε ρ L L') →
      ∃ s : Sq A B → F2,
        (hammingNorm s : ℝ) ≤ (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ))) * noiseWt η ∧
        x + output CA CB (noisySyn CA CB x η) L + s ∈ (code CA CB).C_X := by
  rw [noisySyn_eq_of_add_mem η hxy]
  obtain ⟨h1, h2⟩ := singleShot_round hε hε1 hρ hα hδ hpe hA hB hΔ hδd hdA hdB hL hlamA hlamB hlA
    hlB hspA hspB hαL hαδ hbig hdist y η hn1 hn2 hX
  refine ⟨h1, fun Lf hr hf => ?_⟩
  obtain ⟨s, hs, hmem⟩ := h2 Lf hr hf
  refine ⟨s, hs, ?_⟩
  set o := output CA CB (noisySyn CA CB y η) Lf
  have e1 : (x + y) + (y + o + s) = x + o + s := by
    rw [show (x + y) + (y + o + s) = x + (y + y) + o + s by abel, F2.vec_add_self, add_zero]
  rw [← e1]
  exact Submodule.add_mem _ hxy hmem

/-- **Repeated rounds of single-shot decoding.** In round `t` the accumulated error `x t` is
decoded from its noisy syndromes with noise `η t`, the decoder stops at `Lf t`, and a fresh data
error `f t` occurs: `x (t + 1) = x t + ê t + f t`. If `|x 0| ≤ b`, every round has
`(1 + Δ K) |η t| + |f t| ≤ b`, and the hypotheses of `singleShot_round` hold at error weight `b`
in every round, then in every round the accumulated error is equivalent modulo `C_X` to a word of
weight at most `b`. -/
theorem singleShot_rounds {ε α δ L lamA lamB : ℝ} {d : ℕ} (hε : 0 < ε) (hε1 : ε < 1)
    (hρ : 0 < ρ) (hα : 0 < α) (hδ : 0 < δ) (hpe : IsProductExpanding CA CB ρ)
    (hA : A.card = Δ) (hB : B.card = Δ) (hΔ : 0 < Δ) (hδd : δ * Δ ≤ d)
    (hdA : ∀ x ∈ CA, x ≠ 0 → d ≤ hammingNorm x) (hdB : ∀ x ∈ CB, x ≠ 0 → d ≤ hammingNorm x)
    (hL : 0 ≤ L) (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB) (hlA : lamA ^ 2 ≤ L * Δ)
    (hlB : lamB ^ 2 ≤ L * Δ)
    (hspA : ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, leftOp A w g ^ 2 ≤ lamA ^ 2 * ∑ g, w g ^ 2)
    (hspB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lamB ^ 2 * ∑ g, v g ^ 2)
    (hαL : 512 * L * α ≤ (ε * δ) ^ 2) (hαδ : 8 * α ≤ ε * δ)
    (hbig : 768 * L ^ 2 ≤ (ε * ρ * α) ^ 2 * Δ)
    {dX : ℝ} (hdist : ∀ x ∈ (code CA CB).C_Z.dual, (hammingNorm x : ℝ) < dX →
      x ∈ (code CA CB).C_X)
    (x : ℕ → Sq A B → F2) (η : ℕ → Bool × G → A × B → F2) (f : ℕ → Sq A B → F2)
    (Lf : ℕ → Lines CA CB)
    (hreach : ∀ t, Relation.ReflTransGen
      (Step CA CB (mismatch CA CB (noisySyn CA CB (x t) (η t))) ε ρ) (Lines.zero CA CB) (Lf t))
    (hfinal : ∀ t L', ¬ Step CA CB (mismatch CA CB (noisySyn CA CB (x t) (η t))) ε ρ (Lf t) L')
    (hx : ∀ t, x (t + 1) = x t + output CA CB (noisySyn CA CB (x t) (η t)) (Lf t) + f t)
    {b : ℝ} (hx0 : (hammingNorm (x 0) : ℝ) ≤ b)
    (hb : ∀ t, (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ))) * noiseWt (η t) +
      hammingNorm (f t) ≤ b)
    (hn1 : ∀ t, 8 * ((4 * b + 2 * noiseWt (η t)) / (ρ * Δ) +
        (2 * b + noiseWt (η t)) / ((1 - ε) * ρ * Δ)) ≤ ε * ρ * α * Fintype.card G)
    (hn2 : ∀ t, 8 * ((4 * b + 2 * noiseWt (η t)) / (ρ * Δ) +
        (2 * b + noiseWt (η t)) / ((1 - ε) * ρ * Δ)) ≤ ε * δ * Fintype.card G)
    (hX : ∀ t, 2 * b + noiseWt (η t) + 2 * (2 * b + noiseWt (η t)) / ((1 - ε) * ρ) +
        (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ))) * noiseWt (η t) < dX) :
    ∀ t, ∃ y : Sq A B → F2, x t + y ∈ (code CA CB).C_X ∧ (hammingNorm y : ℝ) ≤ b := by
  have hΔr : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  have h1ε : 0 < 1 - ε := by linarith
  intro t
  induction t with
  | zero => exact ⟨x 0, by rw [F2.vec_add_self]; exact Submodule.zero_mem _, hx0⟩
  | succ t ih =>
    obtain ⟨y, hxy, hy⟩ := ih
    have hd1 : (0 : ℝ) < ρ * Δ := by positivity
    have hd2 : (0 : ℝ) < (1 - ε) * ρ * Δ := by positivity
    have hd3 : (0 : ℝ) < (1 - ε) * ρ := by positivity
    have hmono : (4 * hammingNorm y + 2 * noiseWt (η t)) / (ρ * Δ) +
        (2 * hammingNorm y + noiseWt (η t)) / ((1 - ε) * ρ * Δ) ≤
        (4 * b + 2 * noiseWt (η t)) / (ρ * Δ) + (2 * b + noiseWt (η t)) / ((1 - ε) * ρ * Δ) := by
      gcongr
    have hmonoX : 2 * hammingNorm y + noiseWt (η t) +
        2 * (2 * hammingNorm y + noiseWt (η t)) / ((1 - ε) * ρ) ≤
        2 * b + noiseWt (η t) + 2 * (2 * b + noiseWt (η t)) / ((1 - ε) * ρ) := by
      gcongr
    obtain ⟨-, h2⟩ := singleShot_round_of_equiv hε hε1 hρ hα hδ hpe hA hB hΔ hδd hdA hdB hL hlamA
      hlamB hlA hlB hspA hspB hαL hαδ hbig hdist (x t) y hxy (η t)
      ((mul_le_mul_of_nonneg_left hmono (by norm_num)).trans (hn1 t))
      ((mul_le_mul_of_nonneg_left hmono (by norm_num)).trans (hn2 t))
      (lt_of_le_of_lt (by linarith) (hX t))
    obtain ⟨s, hs, hmem⟩ := h2 (Lf t) (hreach t) (hfinal t)
    refine ⟨s + f t, ?_, ?_⟩
    · rw [hx t]
      set o := output CA CB (noisySyn CA CB (x t) (η t)) (Lf t)
      rw [show x t + o + f t + (s + f t) = x t + o + s + (f t + f t) by abel, F2.vec_add_self,
        add_zero]
      exact hmem
    · have h1 : (hammingNorm (s + f t) : ℝ) ≤ hammingNorm s + hammingNorm (f t) := by
        exact_mod_cast _root_.hammingNorm_add_le _ _
      linarith [hb t]

end QuantumTanner
