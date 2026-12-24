/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.QuantumTannerDecoder
import FTQCLean.Stabilizer.QuantumTannerStallNoisy

/-!
# Single-shot decoding of quantum Tanner codes

One round of the sequential decoder with noisy syndromes. The decoder receives, at each check
vertex `v`, the local syndrome of `e` shifted by a noise array `η v`, so the local syndrome of
`chkView e v + η v`. It runs as before on the mismatch of these syndromes. At any state where it
stops, the residual error `e + ê` is a word of `C_Z^⊥` plus a word of weight at most
`(1 + Δ K) |η|`, where `K = 96 / (ε ρ α) + 128 / (ε δ)` is the single-shot constant of the
noisy Theorem 12. With a distance bound this places `e + ê + s` in `C_X` for a word `s` of weight
`O(Δ |η|)`: the residual error is equivalent to an error of weight linear in the syndrome noise,
whatever the weight of `e` within the decoding radius.

## Main results

* `QuantumTanner.mismatch_noisySyn_eq`: the noisy mismatch is a sum of placed local dual-tensor
  words plus the placed noise.
* `QuantumTanner.residual_mem`: at any state, the residual error, corrected by the column and row
  parts of a decomposition and by the placed noise, lies in `C_Z^⊥`.
* `QuantumTanner.singleShot_round`: one round of single-shot decoding.
-/

open Finset LinearCode

namespace QuantumTanner

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {A B : Finset G}
variable {CA : LinearCode F2 A} {CB : LinearCode F2 B} {ρ : ℝ} {Δ : ℕ}

omit [DecidableEq G] in
/-- A decomposition has at most `Δ ‖D‖` squares in its columns of family `i` and rows of family
`j`. -/
theorem Decomp.hammingNorm_C_add_R_le {W : Sq A B → F2} (D : Decomp CA CB W)
    (hA : A.card = Δ) (hB : B.card = Δ) (i j : Bool) :
    hammingNorm (D.C i + D.R j) ≤ Δ * D.norm := by
  have h1 := hammingNorm_le_colCnt i (D.C i)
  have h2 := hammingNorm_le_rowCnt j (D.R j)
  have h3 := _root_.hammingNorm_add_le (D.C i) (D.R j)
  have h4 : colCnt i (D.C i) + rowCnt j (D.R j) ≤ D.norm := by
    cases i <;> cases j <;> (simp only [Decomp.norm]; omega)
  calc hammingNorm (D.C i + D.R j)
      ≤ A.card * colCnt i (D.C i) + B.card * rowCnt j (D.R j) := h3.trans (add_le_add h1 h2)
    _ = Δ * (colCnt i (D.C i) + rowCnt j (D.R j)) := by rw [hA, hB, mul_add]
    _ ≤ Δ * D.norm := Nat.mul_le_mul_left _ h4

variable {ε α δ L lamA lamB : ℝ} {d : ℕ} (hε : 0 < ε) (hε1 : ε < 1) (hρ : 0 < ρ) (hα : 0 < α)
  (hδ : 0 < δ) (hpe : IsProductExpanding CA CB ρ) (hA : A.card = Δ) (hB : B.card = Δ)
  (hΔ : 0 < Δ) (hδd : δ * Δ ≤ d) (hdA : ∀ x ∈ CA, x ≠ 0 → d ≤ hammingNorm x)
  (hdB : ∀ x ∈ CB, x ≠ 0 → d ≤ hammingNorm x) (hL : 0 ≤ L) (hlamA : 0 ≤ lamA)
  (hlamB : 0 ≤ lamB) (hlA : lamA ^ 2 ≤ L * Δ) (hlB : lamB ^ 2 ≤ L * Δ)
  (hspA : ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, leftOp A w g ^ 2 ≤ lamA ^ 2 * ∑ g, w g ^ 2)
  (hspB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lamB ^ 2 * ∑ g, v g ^ 2)
  (hαL : 512 * L * α ≤ (ε * δ) ^ 2) (hαδ : 8 * α ≤ ε * δ)
  (hbig : 768 * L ^ 2 ≤ (ε * ρ * α) ^ 2 * Δ)

include hε hε1 hρ hα hδ hpe hA hB hΔ hδd hdA hdB hL hlamA hlamB hlA hlB hspA hspB hαL hαδ hbig

/-! ### One round for check types `τ₀`, `diag τ₀` -/

/-- **One round of single-shot decoding for check types `τ₀`, `diag τ₀`.** The decoder stops, and
at any stop there is a word `s` of weight at most `(1 + Δ K) |η|` such that every local view of
`e + ê + s` at a check vertex lies in the dual tensor code, and `e + ê + s` has weight at most
`2 |e| + |η| + 2 (2 |e| + |η|) / ((1 - ε) ρ) + (1 + Δ K) |η|`. -/
theorem singleShotU_round (τ₀ : Bool × Bool)
    (e : Sq A B → F2) (η : Bool × G → A × B → F2)
    (hn1 : 8 * ((4 * hammingNorm e + 2 * noiseWt η) / (ρ * Δ) +
        (2 * hammingNorm e + noiseWt η) / ((1 - ε) * ρ * Δ)) ≤ ε * ρ * α * Fintype.card G)
    (hn2 : 8 * ((4 * hammingNorm e + 2 * noiseWt η) / (ρ * Δ) +
        (2 * hammingNorm e + noiseWt η) / ((1 - ε) * ρ * Δ)) ≤ ε * δ * Fintype.card G) :
    (∃ L, Relation.ReflTransGen
        (Step CA CB (mismatchU CA CB τ₀ (noisySynU CA CB τ₀ e η)) ε ρ) (Lines.zero CA CB) L ∧
      ∀ L', ¬ Step CA CB (mismatchU CA CB τ₀ (noisySynU CA CB τ₀ e η)) ε ρ L L') ∧
    ∀ L, Relation.ReflTransGen
        (Step CA CB (mismatchU CA CB τ₀ (noisySynU CA CB τ₀ e η)) ε ρ) (Lines.zero CA CB) L →
      (∀ L', ¬ Step CA CB (mismatchU CA CB τ₀ (noisySynU CA CB τ₀ e η)) ε ρ L L') →
      ∃ s : Sq A B → F2,
        (hammingNorm s : ℝ) ≤ (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ))) * noiseWt η ∧
        (∀ g, vw τ₀ g (e + outputU CA CB τ₀ (noisySynU CA CB τ₀ e η) L + s) ∈ dualTensor CA CB ∧
          vw (diag τ₀) g (e + outputU CA CB τ₀ (noisySynU CA CB τ₀ e η) L + s) ∈
            dualTensor CA CB) ∧
        (hammingNorm (e + outputU CA CB τ₀ (noisySynU CA CB τ₀ e η) L + s) : ℝ) ≤
          2 * hammingNorm e + noiseWt η + 2 * (2 * hammingNorm e + noiseWt η) / ((1 - ε) * ρ) +
            (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ))) * noiseWt η := by
  refine ⟨exists_final hε1 _, fun Lf hreach hfinal => ?_⟩
  set Z := mismatchU CA CB τ₀ (noisySynU CA CB τ₀ e η)
  set K := 96 / (ε * ρ * α) + 128 / (ε * δ)
  have hΔr : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  have h1ε : 0 < 1 - ε := by linarith
  have hn0 : 0 ≤ (noiseWt η : ℝ) := Nat.cast_nonneg _
  have hE0 : 0 ≤ (hammingNorm e : ℝ) := Nat.cast_nonneg _
  have hK0 : 0 ≤ K := by positivity
  -- the recorded lines are few
  have hpot := potential_le_of_reach hε1.le hρ.le hA hB hreach
  rw [Lines.norm_zero, Lines.sum_zero, add_zero, Nat.cast_zero, mul_zero, zero_add] at hpot
  have hZe : (hammingNorm Z : ℝ) ≤ 2 * (hammingNorm e : ℝ) + (noiseWt η : ℝ) := by
    exact_mod_cast hammingNorm_mismatchU_noisySynU_le (CA := CA) (CB := CB) τ₀ e η
  have hLn : (Lf.norm : ℝ) ≤
      (2 * (hammingNorm e : ℝ) + (noiseWt η : ℝ)) / ((1 - ε) * ρ * Δ) := by
    rw [le_div_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ hammingNorm (Z + Lf.sum) := Nat.cast_nonneg _
    nlinarith
  -- a small decomposition of the running mismatch, without the noise
  obtain ⟨DP, hDP⟩ := exists_decomp_noisyU τ₀ hρ.le hpe hA hB e η
  have hDPn : (DP.norm : ℝ) ≤ (4 * (hammingNorm e : ℝ) + 2 * (noiseWt η : ℝ)) / (ρ * Δ) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  obtain ⟨D, hDmin, hDle⟩ := (DP.add Lf.toDecomp).exists_isMin
  have hDn : (D.norm : ℝ) ≤ (4 * (hammingNorm e : ℝ) + 2 * (noiseWt η : ℝ)) / (ρ * Δ) +
      (2 * (hammingNorm e : ℝ) + (noiseWt η : ℝ)) / ((1 - ε) * ρ * Δ) := by
    have : D.norm ≤ DP.norm + Lf.norm := hDle.trans (Decomp.norm_add_le _ _)
    have : (D.norm : ℝ) ≤ DP.norm + Lf.norm := by exact_mod_cast this
    linarith
  -- the stall, with the noise split off
  have hW : Z + Lf.sum = (∑ v : Bool × G, plc (ckT τ₀ v.1) v.2 (noisyPartU CA CB τ₀ e η v) +
      Lf.sum) + noiseWordU τ₀ η := by
    simp only [Z, mismatchU_noisySynU_eq]
    abel
  have hs := stalled_of_final hpe hfinal
  rw [hW] at hs
  have hDK := D.norm_le_of_stalled_noisy_large_degree hDmin hs hε hρ hα hδ hpe hA hB hΔ hδd hdA
    hdB hL hlamA hlamB hlA hlB hspA hspB hαL hαδ hbig
    ((mul_le_mul_of_nonneg_left hDn (by norm_num)).trans hn1)
    ((mul_le_mul_of_nonneg_left hDn (by norm_num)).trans hn2)
  have hNn : (hammingNorm (noiseWordU τ₀ η) : ℝ) ≤ (noiseWt η : ℝ) := by
    exact_mod_cast hammingNorm_noiseWordU_le τ₀ η
  have hDK' : (D.norm : ℝ) ≤ K * (noiseWt η : ℝ) :=
    hDK.trans (mul_le_mul_of_nonneg_left hNn hK0)
  have h1 : (hammingNorm (D.C τ₀.1 + D.R τ₀.2) : ℝ) ≤ Δ * D.norm := by
    exact_mod_cast D.hammingNorm_C_add_R_le hA hB τ₀.1 τ₀.2
  have h2 : (hammingNorm (noiseWordU0 τ₀ η) : ℝ) ≤ (noiseWt η : ℝ) := by
    exact_mod_cast hammingNorm_noiseWordU0_le τ₀ η
  have h4 := mul_le_mul_of_nonneg_left hDK' hΔr.le
  have hsw : (hammingNorm (D.C τ₀.1 + D.R τ₀.2 + noiseWordU0 τ₀ η) : ℝ) ≤
      (1 + Δ * K) * (noiseWt η : ℝ) := by
    have h3 : (hammingNorm (D.C τ₀.1 + D.R τ₀.2 + noiseWordU0 τ₀ η) : ℝ) ≤
        hammingNorm (D.C τ₀.1 + D.R τ₀.2) + hammingNorm (noiseWordU0 τ₀ η) := by
      exact_mod_cast _root_.hammingNorm_add_le _ _
    nlinarith
  -- the correction word
  refine ⟨D.C τ₀.1 + D.R τ₀.2 + noiseWordU0 τ₀ η, hsw, fun g => ?_, ?_⟩
  · rw [← add_assoc]
    exact residualU_views τ₀ e η Lf D hW g
  · set o := outputU CA CB τ₀ (noisySynU CA CB τ₀ e η) Lf
    have h3 := hammingNorm_outputU_noisy_le τ₀ e η Lf
    rw [hA, hB] at h3
    have h3' : (hammingNorm o : ℝ) ≤
        (hammingNorm e : ℝ) + (noiseWt η : ℝ) + 2 * Δ * Lf.norm := by
      have : (hammingNorm o : ℝ) ≤
          (hammingNorm e : ℝ) + (noiseWt η : ℝ) + Δ * Lf.norm + Δ * Lf.norm := by
        exact_mod_cast h3
      linarith
    have h5 : (hammingNorm (e + o + (D.C τ₀.1 + D.R τ₀.2 + noiseWordU0 τ₀ η)) : ℝ) ≤
        (hammingNorm e : ℝ) + hammingNorm o +
          hammingNorm (D.C τ₀.1 + D.R τ₀.2 + noiseWordU0 τ₀ η) := by
      have a1 := _root_.hammingNorm_add_le e o
      have a2 := _root_.hammingNorm_add_le (e + o) (D.C τ₀.1 + D.R τ₀.2 + noiseWordU0 τ₀ η)
      have : hammingNorm (e + o + (D.C τ₀.1 + D.R τ₀.2 + noiseWordU0 τ₀ η)) ≤
          hammingNorm e + hammingNorm o +
            hammingNorm (D.C τ₀.1 + D.R τ₀.2 + noiseWordU0 τ₀ η) := by omega
      exact_mod_cast this
    have heq : 2 * (Δ : ℝ) * ((2 * (hammingNorm e : ℝ) + (noiseWt η : ℝ)) /
        ((1 - ε) * ρ * Δ)) = 2 * (2 * (hammingNorm e : ℝ) + (noiseWt η : ℝ)) / ((1 - ε) * ρ) := by
      field_simp
    have h6 := mul_le_mul_of_nonneg_left hLn (by positivity : (0 : ℝ) ≤ 2 * Δ)
    rw [heq] at h6
    linarith

/-- **One round of single-shot decoding for an error equivalent to a small one.** Let `S` be a space
of errors with trivial syndromes that contains every such error of weight below `dS`. If `x` is
equivalent modulo `S` to an error `y` with `|y| ≤ b`, and the syndrome noise has `|η| ≤ k`, then
at every stop of the decoder on the noisy syndromes of `x` there is a word `s` of weight at most
`(1 + Δ K) |η|` with `x + ê + s ∈ S`. -/
theorem singleShotU_round_of_equiv (τ₀ : Bool × Bool) {S : Submodule F2 (Sq A B → F2)} {dS : ℝ}
    (hS : ∀ z ∈ S, ∀ g, vw τ₀ g z ∈ dualTensor CA CB ∧ vw (diag τ₀) g z ∈ dualTensor CA CB)
    (hdist : ∀ z : Sq A B → F2,
      (∀ g, vw τ₀ g z ∈ dualTensor CA CB ∧ vw (diag τ₀) g z ∈ dualTensor CA CB) →
      (hammingNorm z : ℝ) < dS → z ∈ S)
    {x y : Sq A B → F2} (hxy : x + y ∈ S) {η : Bool × G → A × B → F2} {b k : ℝ}
    (hy : (hammingNorm y : ℝ) ≤ b) (hη : (noiseWt η : ℝ) ≤ k)
    (hn1 : 8 * ((4 * b + 2 * k) / (ρ * Δ) + (2 * b + k) / ((1 - ε) * ρ * Δ)) ≤
      ε * ρ * α * Fintype.card G)
    (hn2 : 8 * ((4 * b + 2 * k) / (ρ * Δ) + (2 * b + k) / ((1 - ε) * ρ * Δ)) ≤
      ε * δ * Fintype.card G)
    (hX : 2 * b + k + 2 * (2 * b + k) / ((1 - ε) * ρ) +
      (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ))) * k < dS)
    {Lf : Lines CA CB}
    (hreach : Relation.ReflTransGen
      (Step CA CB (mismatchU CA CB τ₀ (noisySynU CA CB τ₀ x η)) ε ρ) (Lines.zero CA CB) Lf)
    (hfinal : ∀ L', ¬ Step CA CB (mismatchU CA CB τ₀ (noisySynU CA CB τ₀ x η)) ε ρ Lf L') :
    ∃ s : Sq A B → F2,
      (hammingNorm s : ℝ) ≤ (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ))) * noiseWt η ∧
      x + outputU CA CB τ₀ (noisySynU CA CB τ₀ x η) Lf + s ∈ S := by
  have hΔr : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  have h1ε : 0 < 1 - ε := by linarith
  have hd1 : (0 : ℝ) < ρ * Δ := by positivity
  have hd2 : (0 : ℝ) < (1 - ε) * ρ * Δ := by positivity
  have hd3 : (0 : ℝ) < (1 - ε) * ρ := by positivity
  have hmono : (4 * hammingNorm y + 2 * noiseWt η) / (ρ * Δ) +
      (2 * hammingNorm y + noiseWt η) / ((1 - ε) * ρ * Δ) ≤
      (4 * b + 2 * k) / (ρ * Δ) + (2 * b + k) / ((1 - ε) * ρ * Δ) := by
    gcongr
  rw [noisySynU_eq_of_views τ₀ η (hS _ hxy)] at hreach hfinal ⊢
  obtain ⟨-, hall⟩ := singleShotU_round hε hε1 hρ hα hδ hpe hA hB hΔ hδd hdA hdB hL hlamA hlamB
      hlA hlB hspA hspB hαL hαδ hbig τ₀ y η
    ((mul_le_mul_of_nonneg_left hmono (by norm_num)).trans hn1)
    ((mul_le_mul_of_nonneg_left hmono (by norm_num)).trans hn2)
  obtain ⟨s, hs, hviews, hwt⟩ := hall Lf hreach hfinal
  refine ⟨s, hs, ?_⟩
  have hmem := Submodule.add_mem _ hxy (hdist _ hviews (lt_of_le_of_lt (hwt.trans ?_) hX))
  · rwa [show ∀ o, (x + y) + (y + o + s) = x + o + s + (y + y) from fun o => by abel,
      add_self_F2, add_zero] at hmem
  · gcongr

/-! ### Bit flips -/

omit hε hε1 hρ hα hδ hpe hA hB hΔ hδd hdA hdB hL hlamA hlamB hlA hlB hspA hspB hαL hαδ hbig

variable (CA CB) in
/-- **The noisy local syndromes**: at each check vertex, the local syndrome of `e` shifted by the
noise array `η v`. -/
def noisySyn (e : Sq A B → F2) (η : Bool × G → A × B → F2) (v : Bool × G) : LocSyn CA CB :=
  Submodule.Quotient.mk (chkView e v + η v)

omit [Fintype G] [DecidableEq G] in
theorem noisySyn_eq_noisySynU (e : Sq A B → F2) (η : Bool × G → A × B → F2) :
    noisySyn CA CB e η = noisySynU CA CB (true, false) e η := by
  funext ⟨b, h⟩
  cases b <;> rfl

include hε hε1 hρ hα hδ hpe hA hB hΔ hδd hdA hdB hL hlamA hlamB hlA hlB hspA hspB hαL hαδ hbig

/-- **One round of single-shot decoding.** Under the hypotheses of the large-degree noisy
Theorem 12, the decoder run on noisy syndromes stops, and at any state where it stops there is a
word `s` of weight at most `(1 + Δ K) |η|`, `K = 96 / (ε ρ α) + 128 / (ε δ)`, with
`e + ê + s ∈ C_X`. The smallness conditions are on
`N₀ = (4 |e| + 2 |η|) / (ρ Δ) + (2 |e| + |η|) / ((1 - ε) ρ Δ)`, a bound on the norm of the
running decomposition; `hX` bounds the weight of `e + ê + s` below the weight from which
low-weight words of `C_Z^⊥` lie in `C_X`. -/
theorem singleShot_round {dX : ℝ}
    (hdist : ∀ x ∈ (code CA CB).C_Z.dual, (hammingNorm x : ℝ) < dX → x ∈ (code CA CB).C_X)
    (e : Sq A B → F2) (η : Bool × G → A × B → F2)
    (hn1 : 8 * ((4 * hammingNorm e + 2 * noiseWt η) / (ρ * Δ) +
        (2 * hammingNorm e + noiseWt η) / ((1 - ε) * ρ * Δ)) ≤ ε * ρ * α * Fintype.card G)
    (hn2 : 8 * ((4 * hammingNorm e + 2 * noiseWt η) / (ρ * Δ) +
        (2 * hammingNorm e + noiseWt η) / ((1 - ε) * ρ * Δ)) ≤ ε * δ * Fintype.card G)
    (hX : 2 * hammingNorm e + noiseWt η + 2 * (2 * hammingNorm e + noiseWt η) / ((1 - ε) * ρ) +
        (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ))) * noiseWt η < dX) :
    (∃ L, Relation.ReflTransGen (Step CA CB (mismatch CA CB (noisySyn CA CB e η)) ε ρ)
        (Lines.zero CA CB) L ∧
      ∀ L', ¬ Step CA CB (mismatch CA CB (noisySyn CA CB e η)) ε ρ L L') ∧
    ∀ L, Relation.ReflTransGen (Step CA CB (mismatch CA CB (noisySyn CA CB e η)) ε ρ)
        (Lines.zero CA CB) L →
      (∀ L', ¬ Step CA CB (mismatch CA CB (noisySyn CA CB e η)) ε ρ L L') →
      ∃ s : Sq A B → F2,
        (hammingNorm s : ℝ) ≤ (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ))) * noiseWt η ∧
        e + output CA CB (noisySyn CA CB e η) L + s ∈ (code CA CB).C_X := by
  simp only [mismatch_eq_mismatchU, noisySyn_eq_noisySynU, output_eq_outputU]
  exact ⟨exists_final hε1 _, fun Lf hreach hfinal => singleShotU_round_of_equiv hε hε1 hρ hα hδ
    hpe hA hB hΔ hδd hdA hdB hL hlamA hlamB hlA hlB hspA hspB hαL hαδ hbig (true, false)
    (fun z hz => (mem_dual_C_Z_iff z).1 ((code CA CB).orth hz))
    (fun z hz => hdist z ((mem_dual_C_Z_iff z).2 hz))
    (y := e) (by rw [add_self_F2]; exact Submodule.zero_mem _) le_rfl le_rfl hn1 hn2 hX hreach
    hfinal⟩

end QuantumTanner
