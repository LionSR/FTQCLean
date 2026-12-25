/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.QuantumTannerSingleShotMemory
import FTQCLean.Stabilizer.QuantumTannerSingleShotZ

/-!
# A quantum memory from single-shot decoding of phase flips

The phase-flip counterpart of `FTQCLean.Stabilizer.QuantumTannerSingleShotMemory`. The decoder
runs with check vertices of types `00` and `11` and the dual local codes. `T` rounds use noisy
syndromes. A final round uses noiseless syndromes. After it, the accumulated phase-flip error,
corrected by the decoder output, lies in `C_Z`, so no logical error has occurred.

## Main results

* `QuantumTanner.decoder_correct_Z_of_large_degree`: the phase-flip decoder corrects errors of
  weight `Θ(Δ |G|)` for large degree, with the hypotheses of `decoder_correct_of_large_degree`
  for the dual local codes.
* `QuantumTanner.decode_Z_of_equiv`: it corrects any phase-flip error equivalent modulo `C_Z` to
  a small one.
* `QuantumTanner.singleShot_rounds_Z_of_faults`: `T` noisy rounds with at most `k` faults each.
* `QuantumTanner.singleShot_memory_Z_of_faults`, `QuantumTanner.singleShot_memory_Z_stochastic`:
  the memory, deterministically and under local stochastic noise of rate `p` with
  `2 e (3 |G| Δ²) p ≤ k + 1` (failure probability at most `T · 2^{-(k+1)}`).
-/

open Finset LinearCode

namespace QuantumTanner

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {A B : Finset G}
variable {CA : LinearCode F2 A} {CB : LinearCode F2 B} {ρ : ℝ} {Δ : ℕ}

/-- **The phase-flip decoder corrects errors of weight `Θ(Δ |G|)` for large degree.** -/
theorem decoder_correct_Z_of_large_degree {ε α δ L lamA lamB : ℝ} {d : ℕ} (hε : 0 < ε)
    (hε1 : ε < 1) (hρ : 0 < ρ) (hα : 0 < α) (hδ : 0 < δ)
    (hpe : IsProductExpanding CA.dual CB.dual ρ)
    (hA : A.card = Δ) (hB : B.card = Δ) (hΔ : 0 < Δ) (hδd : δ * Δ ≤ d)
    (hdA : ∀ x ∈ CA.dual, x ≠ 0 → d ≤ hammingNorm x)
    (hdB : ∀ x ∈ CB.dual, x ≠ 0 → d ≤ hammingNorm x)
    (hL : 0 ≤ L) (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB) (hlA : lamA ^ 2 ≤ L * Δ)
    (hlB : lamB ^ 2 ≤ L * Δ)
    (hspA : ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, leftOp A w g ^ 2 ≤ lamA ^ 2 * ∑ g, w g ^ 2)
    (hspB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lamB ^ 2 * ∑ g, v g ^ 2)
    (hαL : 512 * L * α ≤ (ε * δ) ^ 2) (hαδ : 4 * α ≤ ε * δ)
    (hbig : 64 * L ^ 2 < (ε * ρ * α) ^ 2 * Δ)
    {dZ : ℝ} (hdist : ∀ z ∈ (code CA CB).C_X.dual, (hammingNorm z : ℝ) < dZ →
      z ∈ (code CA CB).C_Z)
    (e : Sq A B → F2)
    (he1 : 32 * hammingNorm e ≤ ε * (1 - ε) * ρ ^ 2 * α * Δ * Fintype.card G)
    (he2 : 64 * hammingNorm e ≤ ε * (1 - ε) * ρ * δ * Δ * Fintype.card G)
    (hX : 2 * hammingNorm e + 8 * hammingNorm e / ((1 - ε) * ρ) < dZ) :
    (∃ L, Relation.ReflTransGen (Step CA.dual CB.dual
        (mismatchU CA.dual CB.dual (false, false) (locSynU CA.dual CB.dual (false, false) e))
        ε ρ) (Lines.zero CA.dual CB.dual) L ∧
      ∀ L', ¬ Step CA.dual CB.dual
        (mismatchU CA.dual CB.dual (false, false) (locSynU CA.dual CB.dual (false, false) e))
        ε ρ L L') ∧
    ∀ L, Relation.ReflTransGen (Step CA.dual CB.dual
        (mismatchU CA.dual CB.dual (false, false) (locSynU CA.dual CB.dual (false, false) e))
        ε ρ) (Lines.zero CA.dual CB.dual) L →
      (∀ L', ¬ Step CA.dual CB.dual
        (mismatchU CA.dual CB.dual (false, false) (locSynU CA.dual CB.dual (false, false) e))
        ε ρ L L') →
      e + outputU CA.dual CB.dual (false, false)
        (locSynU CA.dual CB.dual (false, false) e) L ∈ (code CA CB).C_Z := by
  have hΔr : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have h1ε : 0 < 1 - ε := by linarith
  set E := (hammingNorm e : ℝ) with hE
  have hE0 : 0 ≤ E := Nat.cast_nonneg _
  have hN : 4 * E / (ρ * Δ) + 4 * E / ((1 - ε) * ρ * Δ) =
      4 * E * (2 - ε) / ((1 - ε) * ρ * Δ) := by
    field_simp
    ring
  refine decoder_correct_Z (m := ε * δ * Δ / 4) hε hε1 hρ hα hpe hA hB hΔ hdA hdB hlamA hlamB
    hspA hspB (by positivity) ?_ (hK_of_large_degree hε hρ hα hδ hΔ hL hlA hlB hαL hbig)
    hdist e ?_ ?_ hX
  · have h1 : ε * (δ * Δ) ≤ ε * d := mul_le_mul_of_nonneg_left hδd hε.le
    have h2 : 4 * α * Δ ≤ ε * δ * Δ := mul_le_mul_of_nonneg_right hαδ hΔr.le
    nlinarith
  · rw [hN]
    have e1 : 2 * ((Δ : ℝ) ^ 2 / Fintype.card G) * (4 * E * (2 - ε) / ((1 - ε) * ρ * Δ)) =
        8 * Δ * E * (2 - ε) / ((1 - ε) * ρ * Fintype.card G) := by
      field_simp
      ring
    rw [e1, div_le_iff₀ (by positivity)]
    have h3 := mul_le_mul_of_nonneg_left he1 (by positivity : (0 : ℝ) ≤ Δ / 2)
    have h4 : 0 ≤ Δ * E * ε := by positivity
    nlinarith
  · rw [hN]
    have e1 : 2 * ((Δ : ℝ) / Fintype.card G) * (4 * E * (2 - ε) / ((1 - ε) * ρ * Δ)) =
        8 * E * (2 - ε) / ((1 - ε) * ρ * Fintype.card G) := by
      field_simp
      ring
    rw [e1, div_le_iff₀ (by positivity)]
    have h4 : 0 ≤ E * ε := by positivity
    nlinarith

omit [Fintype G] [DecidableEq G] in
/-- The noiseless phase-flip syndromes are the noisy ones with zero noise. -/
theorem locSynU_eq_noisySynU_zero (e : Sq A B → F2) :
    locSynU CA.dual CB.dual (false, false) e = noisySynU CA.dual CB.dual (false, false) e 0 := by
  funext v
  simp [locSynU, noisySynU]

/-- The noisy phase-flip syndromes of errors equivalent modulo `C_Z` agree. -/
theorem noisySynU_eq_of_add_mem_C_Z {x y : Sq A B → F2} (hxy : x + y ∈ (code CA CB).C_Z)
    (η : Bool × G → A × B → F2) :
    noisySynU CA.dual CB.dual (false, false) x η =
      noisySynU CA.dual CB.dual (false, false) y η := by
  have hx : x = y + (x + y) := by
    rw [add_comm x y, ← add_assoc, F2.vec_add_self, zero_add]
  rw [hx, noisySynU_add_of_mem_dual_C_X y η ((code CA CB).C_Z_le_C_X_dual hxy)]

/-- The noiseless phase-flip syndromes of errors equivalent modulo `C_Z` agree. -/
theorem locSynU_eq_of_add_mem_C_Z {x y : Sq A B → F2} (hxy : x + y ∈ (code CA CB).C_Z) :
    locSynU CA.dual CB.dual (false, false) x = locSynU CA.dual CB.dual (false, false) y := by
  rw [locSynU_eq_noisySynU_zero, locSynU_eq_noisySynU_zero, noisySynU_eq_of_add_mem_C_Z hxy]

/-- **The noiseless phase-flip decoder corrects any error equivalent to a small one.** -/
theorem decode_Z_of_equiv {ε α δ L lamA lamB : ℝ} {d : ℕ} (hε : 0 < ε) (hε1 : ε < 1)
    (hρ : 0 < ρ) (hα : 0 < α) (hδ : 0 < δ) (hpe : IsProductExpanding CA.dual CB.dual ρ)
    (hA : A.card = Δ) (hB : B.card = Δ) (hΔ : 0 < Δ) (hδd : δ * Δ ≤ d)
    (hdA : ∀ x ∈ CA.dual, x ≠ 0 → d ≤ hammingNorm x)
    (hdB : ∀ x ∈ CB.dual, x ≠ 0 → d ≤ hammingNorm x)
    (hL : 0 ≤ L) (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB) (hlA : lamA ^ 2 ≤ L * Δ)
    (hlB : lamB ^ 2 ≤ L * Δ)
    (hspA : ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, leftOp A w g ^ 2 ≤ lamA ^ 2 * ∑ g, w g ^ 2)
    (hspB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lamB ^ 2 * ∑ g, v g ^ 2)
    (hαL : 512 * L * α ≤ (ε * δ) ^ 2) (hαδ : 8 * α ≤ ε * δ)
    (hbig : 768 * L ^ 2 ≤ (ε * ρ * α) ^ 2 * Δ)
    {dZ : ℝ} (hdist : ∀ z ∈ (code CA CB).C_X.dual, (hammingNorm z : ℝ) < dZ →
      z ∈ (code CA CB).C_Z)
    (x y : Sq A B → F2) (hxy : x + y ∈ (code CA CB).C_Z)
    (he1 : 32 * hammingNorm y ≤ ε * (1 - ε) * ρ ^ 2 * α * Δ * Fintype.card G)
    (he2 : 64 * hammingNorm y ≤ ε * (1 - ε) * ρ * δ * Δ * Fintype.card G)
    (hX : 2 * hammingNorm y + 8 * hammingNorm y / ((1 - ε) * ρ) < dZ)
    (LF : Lines CA.dual CB.dual)
    (hreach : Relation.ReflTransGen (Step CA.dual CB.dual
      (mismatchU CA.dual CB.dual (false, false) (locSynU CA.dual CB.dual (false, false) x))
      ε ρ) (Lines.zero CA.dual CB.dual) LF)
    (hfinal : ∀ L', ¬ Step CA.dual CB.dual
      (mismatchU CA.dual CB.dual (false, false) (locSynU CA.dual CB.dual (false, false) x))
      ε ρ LF L') :
    x + outputU CA.dual CB.dual (false, false) (locSynU CA.dual CB.dual (false, false) x) LF ∈
      (code CA CB).C_Z := by
  have hΔr : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  have hbig' : 64 * L ^ 2 < (ε * ρ * α) ^ 2 * Δ := by
    rcases hL.lt_or_eq with hL0 | hL0
    · nlinarith [sq_nonneg L, mul_pos hL0 hL0]
    · have : 0 < (ε * ρ * α) ^ 2 * Δ := by positivity
      rw [← hL0]; linarith
  rw [locSynU_eq_of_add_mem_C_Z hxy] at hreach hfinal ⊢
  obtain ⟨-, h2⟩ := decoder_correct_Z_of_large_degree hε hε1 hρ hα hδ hpe hA hB hΔ hδd hdA hdB hL
    hlamA hlamB hlA hlB hspA hspB hαL (by linarith) hbig' hdist y he1 he2 hX
  have hmem := h2 LF hreach hfinal
  set o := outputU CA.dual CB.dual (false, false) (locSynU CA.dual CB.dual (false, false) y) LF
  have e1 : (x + y) + (y + o) = x + o := by
    rw [show (x + y) + (y + o) = x + (y + y) + o by abel, F2.vec_add_self, add_zero]
  rw [← e1]
  exact Submodule.add_mem _ hxy hmem

/-- **Single-shot rounds of phase-flip decoding with few faults per round.** -/
theorem singleShot_rounds_Z_of_faults {ε α δ L lamA lamB : ℝ} {d : ℕ} (hε : 0 < ε)
    (hε1 : ε < 1) (hρ : 0 < ρ) (hα : 0 < α) (hδ : 0 < δ)
    (hpe : IsProductExpanding CA.dual CB.dual ρ)
    (hA : A.card = Δ) (hB : B.card = Δ) (hΔ : 0 < Δ) (hδd : δ * Δ ≤ d)
    (hdA : ∀ x ∈ CA.dual, x ≠ 0 → d ≤ hammingNorm x)
    (hdB : ∀ x ∈ CB.dual, x ≠ 0 → d ≤ hammingNorm x)
    (hL : 0 ≤ L) (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB) (hlA : lamA ^ 2 ≤ L * Δ)
    (hlB : lamB ^ 2 ≤ L * Δ)
    (hspA : ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, leftOp A w g ^ 2 ≤ lamA ^ 2 * ∑ g, w g ^ 2)
    (hspB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lamB ^ 2 * ∑ g, v g ^ 2)
    (hαL : 512 * L * α ≤ (ε * δ) ^ 2) (hαδ : 8 * α ≤ ε * δ)
    (hbig : 768 * L ^ 2 ≤ (ε * ρ * α) ^ 2 * Δ)
    {dZ : ℝ} (hdist : ∀ z ∈ (code CA CB).C_X.dual, (hammingNorm z : ℝ) < dZ →
      z ∈ (code CA CB).C_Z)
    (T : ℕ) (x : ℕ → Sq A B → F2) (η : ℕ → Bool × G → A × B → F2) (f : ℕ → Sq A B → F2)
    (Lf : ℕ → Lines CA.dual CB.dual)
    (hreach : ∀ t < T, Relation.ReflTransGen (Step CA.dual CB.dual (mismatchU CA.dual CB.dual
      (false, false) (noisySynU CA.dual CB.dual (false, false) (x t) (η t))) ε ρ)
      (Lines.zero CA.dual CB.dual) (Lf t))
    (hfinal : ∀ t < T, ∀ L', ¬ Step CA.dual CB.dual (mismatchU CA.dual CB.dual (false, false)
      (noisySynU CA.dual CB.dual (false, false) (x t) (η t))) ε ρ (Lf t) L')
    (hx : ∀ t < T, x (t + 1) = x t + outputU CA.dual CB.dual (false, false)
      (noisySynU CA.dual CB.dual (false, false) (x t) (η t)) (Lf t) + f t)
    {b k : ℝ} (hx0 : (hammingNorm (x 0) : ℝ) ≤ b)
    (hfault : ∀ t < T, (hammingNorm (f t) : ℝ) + noiseWt (η t) ≤ k)
    (hbk : (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ))) * k ≤ b)
    (hn1 : 8 * ((4 * b + 2 * k) / (ρ * Δ) + (2 * b + k) / ((1 - ε) * ρ * Δ)) ≤
      ε * ρ * α * Fintype.card G)
    (hn2 : 8 * ((4 * b + 2 * k) / (ρ * Δ) + (2 * b + k) / ((1 - ε) * ρ * Δ)) ≤
      ε * δ * Fintype.card G)
    (hX : 2 * b + k + 2 * (2 * b + k) / ((1 - ε) * ρ) +
      (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ))) * k < dZ) :
    ∀ t ≤ T, ∃ y : Sq A B → F2, x t + y ∈ (code CA CB).C_Z ∧ (hammingNorm y : ℝ) ≤ b := by
  have hΔr : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  have h1ε : 0 < 1 - ε := by linarith
  have hK0 : 0 ≤ 1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ)) := by positivity
  intro t
  induction t with
  | zero => exact fun _ => ⟨x 0, by rw [F2.vec_add_self]; exact Submodule.zero_mem _, hx0⟩
  | succ t ih =>
    intro ht
    have htT : t < T := by omega
    obtain ⟨y, hxy, hy⟩ := ih (by omega)
    have hd1 : (0 : ℝ) < ρ * Δ := by positivity
    have hd2 : (0 : ℝ) < (1 - ε) * ρ * Δ := by positivity
    have hd3 : (0 : ℝ) < (1 - ε) * ρ := by positivity
    have hf0 : (0 : ℝ) ≤ hammingNorm (f t) := Nat.cast_nonneg _
    have hnk : (noiseWt (η t) : ℝ) ≤ k := by linarith [hfault t htT]
    have hmono : (4 * hammingNorm y + 2 * noiseWt (η t)) / (ρ * Δ) +
        (2 * hammingNorm y + noiseWt (η t)) / ((1 - ε) * ρ * Δ) ≤
        (4 * b + 2 * k) / (ρ * Δ) + (2 * b + k) / ((1 - ε) * ρ * Δ) := by
      gcongr
    have hmonoX : 2 * hammingNorm y + noiseWt (η t) +
        2 * (2 * hammingNorm y + noiseWt (η t)) / ((1 - ε) * ρ) +
          (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ))) * noiseWt (η t) ≤
        2 * b + k + 2 * (2 * b + k) / ((1 - ε) * ρ) +
          (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ))) * k := by
      gcongr
    have hsyn := noisySynU_eq_of_add_mem_C_Z hxy (η t)
    obtain ⟨-, h2⟩ := singleShot_round_Z hε hε1 hρ hα hδ hpe hA hB hΔ hδd hdA hdB hL hlamA hlamB
      hlA hlB hspA hspB hαL hαδ hbig hdist y (η t)
      ((mul_le_mul_of_nonneg_left hmono (by norm_num)).trans hn1)
      ((mul_le_mul_of_nonneg_left hmono (by norm_num)).trans hn2)
      (lt_of_le_of_lt hmonoX hX)
    have hr := hreach t htT
    have hf := hfinal t htT
    rw [hsyn] at hr hf
    obtain ⟨s, hs, hmem⟩ := h2 (Lf t) hr hf
    refine ⟨s + f t, ?_, ?_⟩
    · rw [hx t htT, hsyn]
      set o := outputU CA.dual CB.dual (false, false)
        (noisySynU CA.dual CB.dual (false, false) y (η t)) (Lf t)
      rw [show x t + o + f t + (s + f t) = (x t + y) + (y + o + s) + (f t + f t) by
        rw [show (x t + y) + (y + o + s) + (f t + f t) = x t + (y + y) + o + s + (f t + f t) by
          abel, F2.vec_add_self, add_zero]; abel, F2.vec_add_self, add_zero]
      exact Submodule.add_mem _ hxy hmem
    · have h1 : (hammingNorm (s + f t) : ℝ) ≤ hammingNorm s + hammingNorm (f t) := by
        exact_mod_cast _root_.hammingNorm_add_le _ _
      have h4 := hfault t htT
      have hK1 : 1 ≤ 1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ)) := by
        have : 0 ≤ Δ * (96 / (ε * ρ * α) + 128 / (ε * δ)) := by positivity
        linarith
      have h5 : (hammingNorm (f t) : ℝ) ≤
          (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ))) * hammingNorm (f t) :=
        le_mul_of_one_le_left hf0 hK1
      have h6 := mul_le_mul_of_nonneg_left h4 hK0
      nlinarith

/-- **A phase-flip single-shot memory with few faults per round.** After `T` rounds with at most
`k` faults each, a final noiseless round returns the state to the code space without a logical
error. -/
theorem singleShot_memory_Z_of_faults {ε α δ L lamA lamB : ℝ} {d : ℕ} (hε : 0 < ε)
    (hε1 : ε < 1) (hρ : 0 < ρ) (hα : 0 < α) (hδ : 0 < δ)
    (hpe : IsProductExpanding CA.dual CB.dual ρ)
    (hA : A.card = Δ) (hB : B.card = Δ) (hΔ : 0 < Δ) (hδd : δ * Δ ≤ d)
    (hdA : ∀ x ∈ CA.dual, x ≠ 0 → d ≤ hammingNorm x)
    (hdB : ∀ x ∈ CB.dual, x ≠ 0 → d ≤ hammingNorm x)
    (hL : 0 ≤ L) (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB) (hlA : lamA ^ 2 ≤ L * Δ)
    (hlB : lamB ^ 2 ≤ L * Δ)
    (hspA : ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, leftOp A w g ^ 2 ≤ lamA ^ 2 * ∑ g, w g ^ 2)
    (hspB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lamB ^ 2 * ∑ g, v g ^ 2)
    (hαL : 512 * L * α ≤ (ε * δ) ^ 2) (hαδ : 8 * α ≤ ε * δ)
    (hbig : 768 * L ^ 2 ≤ (ε * ρ * α) ^ 2 * Δ)
    {dZ : ℝ} (hdist : ∀ z ∈ (code CA CB).C_X.dual, (hammingNorm z : ℝ) < dZ →
      z ∈ (code CA CB).C_Z)
    (T : ℕ) (x : ℕ → Sq A B → F2) (η : ℕ → Bool × G → A × B → F2) (f : ℕ → Sq A B → F2)
    (Lf : ℕ → Lines CA.dual CB.dual)
    (hreach : ∀ t < T, Relation.ReflTransGen (Step CA.dual CB.dual (mismatchU CA.dual CB.dual
      (false, false) (noisySynU CA.dual CB.dual (false, false) (x t) (η t))) ε ρ)
      (Lines.zero CA.dual CB.dual) (Lf t))
    (hfinal : ∀ t < T, ∀ L', ¬ Step CA.dual CB.dual (mismatchU CA.dual CB.dual (false, false)
      (noisySynU CA.dual CB.dual (false, false) (x t) (η t))) ε ρ (Lf t) L')
    (hx : ∀ t < T, x (t + 1) = x t + outputU CA.dual CB.dual (false, false)
      (noisySynU CA.dual CB.dual (false, false) (x t) (η t)) (Lf t) + f t)
    {b k : ℝ} (hx0 : (hammingNorm (x 0) : ℝ) ≤ b)
    (hfault : ∀ t < T, (hammingNorm (f t) : ℝ) + noiseWt (η t) ≤ k)
    (hbk : (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ))) * k ≤ b)
    (hn1 : 8 * ((4 * b + 2 * k) / (ρ * Δ) + (2 * b + k) / ((1 - ε) * ρ * Δ)) ≤
      ε * ρ * α * Fintype.card G)
    (hn2 : 8 * ((4 * b + 2 * k) / (ρ * Δ) + (2 * b + k) / ((1 - ε) * ρ * Δ)) ≤
      ε * δ * Fintype.card G)
    (hX : 2 * b + k + 2 * (2 * b + k) / ((1 - ε) * ρ) +
      (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ))) * k < dZ)
    (hb1 : 32 * b ≤ ε * (1 - ε) * ρ ^ 2 * α * Δ * Fintype.card G)
    (hb2 : 64 * b ≤ ε * (1 - ε) * ρ * δ * Δ * Fintype.card G)
    (hbX : 2 * b + 8 * b / ((1 - ε) * ρ) < dZ)
    (LF : Lines CA.dual CB.dual)
    (hreachF : Relation.ReflTransGen (Step CA.dual CB.dual
      (mismatchU CA.dual CB.dual (false, false) (locSynU CA.dual CB.dual (false, false) (x T)))
      ε ρ) (Lines.zero CA.dual CB.dual) LF)
    (hfinalF : ∀ L', ¬ Step CA.dual CB.dual
      (mismatchU CA.dual CB.dual (false, false) (locSynU CA.dual CB.dual (false, false) (x T)))
      ε ρ LF L') :
    x T + outputU CA.dual CB.dual (false, false)
      (locSynU CA.dual CB.dual (false, false) (x T)) LF ∈ (code CA CB).C_Z := by
  have h1ε : 0 < 1 - ε := by linarith
  obtain ⟨y, hxy, hy⟩ := singleShot_rounds_Z_of_faults hε hε1 hρ hα hδ hpe hA hB hΔ hδd hdA hdB
    hL hlamA hlamB hlA hlB hspA hspB hαL hαδ hbig hdist T x η f Lf hreach hfinal hx hx0 hfault
    hbk hn1 hn2 hX T le_rfl
  have hd : (0 : ℝ) < (1 - ε) * ρ := by positivity
  have hyX : 2 * (hammingNorm y : ℝ) + 8 * hammingNorm y / ((1 - ε) * ρ) ≤
      2 * b + 8 * b / ((1 - ε) * ρ) := by
    gcongr
  exact decode_Z_of_equiv hε hε1 hρ hα hδ hpe hA hB hΔ hδd hdA hdB hL hlamA hlamB hlA hlB hspA
    hspB hαL hαδ hbig hdist (x T) y hxy (by linarith) (by linarith) (lt_of_le_of_lt hyX hbX) LF
    hreachF hfinalF

omit [Group G] [DecidableEq G] in
/-- The fault paths with more than `k` faults in some round have probability at most
`T · 2^{-(k+1)}` when `2 e (3 |G| Δ²) p ≤ k + 1`. -/
theorem sum_bad_roundLoc_le (hA : A.card = Δ) (hB : B.card = Δ) {T : ℕ}
    [DecidableEq (RoundLoc A B)] {w : Finset (Fin T × RoundLoc A B) → ℝ}
    {p : ℝ} (hw : IsLocalStochastic w fun _ => p) (hp0 : 0 ≤ p) (k : ℕ)
    (hp : 2 * Real.exp 1 * (3 * Fintype.card G * Δ ^ 2 : ℕ) * p ≤ k + 1) :
    ∑ Φ with (∃ t : Fin T, k < #(Φ.filter (·.1 = t))), w Φ ≤ T * (1 / 2) ^ (k + 1) := by
  refine (sum_bad_le hw k).trans ?_
  rw [card_roundLoc hA hB]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact choose_mul_pow_le_half_pow _ _ (Nat.succ_pos k) hp0 (by push_cast at hp ⊢; linarith)

/-- **A phase-flip single-shot memory under local stochastic noise.** The fault paths with more
than `k` faults in some round have probability at most `T · 2^{-(k+1)}`. On every other fault
path, for any phase-flip errors and syndrome noise supported on the faults and any decoder runs,
the final noiseless round returns the state to the code space without a logical error. -/
theorem singleShot_memory_Z_stochastic {ε α δ L lamA lamB : ℝ} {d : ℕ} (hε : 0 < ε)
    (hε1 : ε < 1) (hρ : 0 < ρ) (hα : 0 < α) (hδ : 0 < δ)
    (hpe : IsProductExpanding CA.dual CB.dual ρ)
    (hA : A.card = Δ) (hB : B.card = Δ) (hΔ : 0 < Δ) (hδd : δ * Δ ≤ d)
    (hdA : ∀ x ∈ CA.dual, x ≠ 0 → d ≤ hammingNorm x)
    (hdB : ∀ x ∈ CB.dual, x ≠ 0 → d ≤ hammingNorm x)
    (hL : 0 ≤ L) (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB) (hlA : lamA ^ 2 ≤ L * Δ)
    (hlB : lamB ^ 2 ≤ L * Δ)
    (hspA : ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, leftOp A w g ^ 2 ≤ lamA ^ 2 * ∑ g, w g ^ 2)
    (hspB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lamB ^ 2 * ∑ g, v g ^ 2)
    (hαL : 512 * L * α ≤ (ε * δ) ^ 2) (hαδ : 8 * α ≤ ε * δ)
    (hbig : 768 * L ^ 2 ≤ (ε * ρ * α) ^ 2 * Δ)
    {dZ : ℝ} (hdist : ∀ z ∈ (code CA CB).C_X.dual, (hammingNorm z : ℝ) < dZ →
      z ∈ (code CA CB).C_Z)
    {T : ℕ} [DecidableEq (RoundLoc A B)] {w : Finset (Fin T × RoundLoc A B) → ℝ}
    {p : ℝ} (hw : IsLocalStochastic w fun _ => p) (hp0 : 0 ≤ p) (k : ℕ) {b : ℝ}
    (hp : 2 * Real.exp 1 * (3 * Fintype.card G * Δ ^ 2 : ℕ) * p ≤ k + 1)
    (hbk : (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ))) * k ≤ b)
    (hn1 : 8 * ((4 * b + 2 * k) / (ρ * Δ) + (2 * b + k) / ((1 - ε) * ρ * Δ)) ≤
      ε * ρ * α * Fintype.card G)
    (hn2 : 8 * ((4 * b + 2 * k) / (ρ * Δ) + (2 * b + k) / ((1 - ε) * ρ * Δ)) ≤
      ε * δ * Fintype.card G)
    (hX : 2 * b + k + 2 * (2 * b + k) / ((1 - ε) * ρ) +
      (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ))) * k < dZ)
    (hb1 : 32 * b ≤ ε * (1 - ε) * ρ ^ 2 * α * Δ * Fintype.card G)
    (hb2 : 64 * b ≤ ε * (1 - ε) * ρ * δ * Δ * Fintype.card G)
    (hbX : 2 * b + 8 * b / ((1 - ε) * ρ) < dZ) :
    ∑ Φ with (∃ t : Fin T, k < #(Φ.filter (·.1 = t))), w Φ ≤ T * (1 / 2) ^ (k + 1) ∧
    ∀ Φ : Finset (Fin T × RoundLoc A B), (∀ t : Fin T, #(Φ.filter (·.1 = t)) ≤ k) →
      ∀ (x : ℕ → Sq A B → F2) (η : ℕ → Bool × G → A × B → F2) (f : ℕ → Sq A B → F2)
        (Lf : ℕ → Lines CA.dual CB.dual) (LF : Lines CA.dual CB.dual),
      (∀ (t : Fin T) q, f t q ≠ 0 → (t, Sum.inl q) ∈ Φ) →
      (∀ (t : Fin T) v p, η t v p ≠ 0 → (t, Sum.inr (v, p)) ∈ Φ) →
      (∀ t < T, Relation.ReflTransGen (Step CA.dual CB.dual (mismatchU CA.dual CB.dual
        (false, false) (noisySynU CA.dual CB.dual (false, false) (x t) (η t))) ε ρ)
        (Lines.zero CA.dual CB.dual) (Lf t)) →
      (∀ t < T, ∀ L', ¬ Step CA.dual CB.dual (mismatchU CA.dual CB.dual (false, false)
        (noisySynU CA.dual CB.dual (false, false) (x t) (η t))) ε ρ (Lf t) L') →
      (∀ t < T, x (t + 1) = x t + outputU CA.dual CB.dual (false, false)
        (noisySynU CA.dual CB.dual (false, false) (x t) (η t)) (Lf t) + f t) →
      (hammingNorm (x 0) : ℝ) ≤ b →
      Relation.ReflTransGen (Step CA.dual CB.dual
        (mismatchU CA.dual CB.dual (false, false) (locSynU CA.dual CB.dual (false, false) (x T)))
        ε ρ) (Lines.zero CA.dual CB.dual) LF →
      (∀ L', ¬ Step CA.dual CB.dual
        (mismatchU CA.dual CB.dual (false, false) (locSynU CA.dual CB.dual (false, false) (x T)))
        ε ρ LF L') →
      x T + outputU CA.dual CB.dual (false, false)
        (locSynU CA.dual CB.dual (false, false) (x T)) LF ∈ (code CA CB).C_Z := by
  refine ⟨sum_bad_roundLoc_le hA hB hw hp0 k hp,
    fun Φ hΦ x η f Lf LF hf hη hreach hfinal hx hx0 hreachF hfinalF => ?_⟩
  refine singleShot_memory_Z_of_faults hε hε1 hρ hα hδ hpe hA hB hΔ hδd hdA hdB hL hlamA hlamB
    hlA hlB hspA hspB hαL hαδ hbig hdist T x η f Lf hreach hfinal hx hx0 (fun t ht => ?_) hbk
    hn1 hn2 hX hb1 hb2 hbX LF hreachF hfinalF
  have h := hammingNorm_add_noiseWt_le Φ ⟨t, ht⟩ (f t) (η t) (fun q hq => hf ⟨t, ht⟩ q hq)
    (fun v p hp => hη ⟨t, ht⟩ v p hp)
  exact_mod_cast h.trans (hΦ ⟨t, ht⟩)

end QuantumTanner
