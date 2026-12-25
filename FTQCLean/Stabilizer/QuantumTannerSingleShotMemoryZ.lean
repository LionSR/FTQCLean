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
  exact ⟨exists_final hε1 _, fun Lf hreach hfinal => decoderU_correct_of_large_degree
    (false, false) hε hε1 hρ hα hδ hpe hA hB hΔ hδd hdA hdB hL hlamA hlamB hlA hlB hspA hspB hαL hαδ
    hbig (fun z hz => (mem_dual_C_X_iff z).1 ((code CA CB).C_Z_le_C_X_dual hz))
    (fun z hz => hdist z ((mem_dual_C_X_iff z).2 hz))
    (y := e) (by rw [add_self_F2]; exact Submodule.zero_mem _) he1 he2 hX hreach hfinal⟩

variable {ε α δ L lamA lamB : ℝ} {d : ℕ} (hε : 0 < ε) (hε1 : ε < 1) (hρ : 0 < ρ) (hα : 0 < α)
  (hδ : 0 < δ) (hpe : IsProductExpanding CA.dual CB.dual ρ) (hA : A.card = Δ) (hB : B.card = Δ)
  (hΔ : 0 < Δ) (hδd : δ * Δ ≤ d) (hdA : ∀ x ∈ CA.dual, x ≠ 0 → d ≤ hammingNorm x)
  (hdB : ∀ x ∈ CB.dual, x ≠ 0 → d ≤ hammingNorm x) (hL : 0 ≤ L) (hlamA : 0 ≤ lamA)
  (hlamB : 0 ≤ lamB) (hlA : lamA ^ 2 ≤ L * Δ) (hlB : lamB ^ 2 ≤ L * Δ)
  (hspA : ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, leftOp A w g ^ 2 ≤ lamA ^ 2 * ∑ g, w g ^ 2)
  (hspB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lamB ^ 2 * ∑ g, v g ^ 2)
  (hαL : 512 * L * α ≤ (ε * δ) ^ 2) (hαδ : 8 * α ≤ ε * δ)
  (hbig : 768 * L ^ 2 ≤ (ε * ρ * α) ^ 2 * Δ)

include hε hε1 hρ hα hδ hpe hA hB hΔ hδd hdA hdB hL hlamA hlamB hlA hlB hspA hspB hαL hαδ hbig

/-- **The noiseless phase-flip decoder corrects any error equivalent to a small one.** -/
theorem decode_Z_of_equiv {dZ : ℝ}
    (hdist : ∀ z ∈ (code CA CB).C_X.dual, (hammingNorm z : ℝ) < dZ → z ∈ (code CA CB).C_Z)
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
  exact decoderU_correct_of_large_degree (false, false) hε hε1 hρ hα hδ hpe hA hB hΔ hδd hdA
    hdB hL hlamA hlamB hlA hlB hspA hspB hαL (by linarith)
    (lt_of_large_degree hε hρ hα hΔ hbig)
    (fun z hz => (mem_dual_C_X_iff z).1 ((code CA CB).C_Z_le_C_X_dual hz))
    (fun z hz => hdist z ((mem_dual_C_X_iff z).2 hz)) hxy he1 he2 hX hreach hfinal

/-- **Single-shot rounds of phase-flip decoding with few faults per round.** -/
theorem singleShot_rounds_Z_of_faults {dZ : ℝ}
    (hdist : ∀ z ∈ (code CA CB).C_X.dual, (hammingNorm z : ℝ) < dZ → z ∈ (code CA CB).C_Z)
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
  refine exists_equiv_of_rounds hx hx0 (fun t ht => ?_) fun t ht y hxy hy =>
    singleShotU_round_of_equiv hε hε1 hρ hα hδ hpe hA hB hΔ hδd hdA hdB hL hlamA hlamB
      hlA hlB hspA hspB hαL hαδ hbig (false, false)
      (fun z hz => (mem_dual_C_X_iff z).1 ((code CA CB).C_Z_le_C_X_dual hz))
      (fun z hz => hdist z ((mem_dual_C_X_iff z).2 hz))
      hxy hy ?_ hn1 hn2 hX (hreach t ht) (hfinal t ht)
  · exact (mul_add_le_of_faults hε hρ hα hδ (Nat.cast_nonneg _) (hfault t ht)).trans hbk
  · linarith [hfault t ht, (Nat.cast_nonneg (hammingNorm (f t)) : (0 : ℝ) ≤ hammingNorm (f t))]

/-- **A phase-flip single-shot memory with few faults per round.** After `T` rounds with at most
`k` faults each, a final noiseless round returns the state to the code space without a logical
error. -/
theorem singleShot_memory_Z_of_faults {dZ : ℝ}
    (hdist : ∀ z ∈ (code CA CB).C_X.dual, (hammingNorm z : ℝ) < dZ → z ∈ (code CA CB).C_Z)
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

/-- **A phase-flip single-shot memory under local stochastic noise.** The fault paths with more
than `k` faults in some round have probability at most `T · 2^{-(k+1)}`. On every other fault
path, for any phase-flip errors and syndrome noise supported on the faults and any decoder runs,
the final noiseless round returns the state to the code space without a logical error. -/
theorem singleShot_memory_Z_stochastic {dZ : ℝ}
    (hdist : ∀ z ∈ (code CA CB).C_X.dual, (hammingNorm z : ℝ) < dZ → z ∈ (code CA CB).C_Z)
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
