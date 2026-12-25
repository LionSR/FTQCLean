/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.QuantumTannerDecoderRadius
import FTQCLean.Stabilizer.QuantumTannerSingleShotStochastic

/-!
# A quantum memory from single-shot decoding

`T` rounds of single-shot decoding with noisy syndromes, followed by one round with noiseless
syndromes decoded by the sequential decoder (`QuantumTanner.decoder_correct_of_large_degree`).
The final round returns the state to the code space without a logical error: the final
accumulated error `x T`, corrected by the decoder output, lies in `C_X`.

* Deterministically, if no round has more than `k` faults (`singleShot_memory_of_faults`).
* Under local stochastic noise of rate `p` with `2 e (3 |G| Δ²) p ≤ k + 1`, the fault paths on
  which some round has more than `k` faults have probability at most `T · 2^{-(k+1)}`; on all
  other fault paths the memory succeeds whatever the adversary does
  (`singleShot_memory_stochastic`).

## Main results

* `QuantumTanner.decode_of_equiv`: the noiseless decoder corrects any error equivalent modulo
  `C_X` to a small one.
* `QuantumTanner.singleShot_memory_of_faults`, `QuantumTanner.singleShot_memory_stochastic`.
-/

open Finset LinearCode

namespace QuantumTanner

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {A B : Finset G}
variable {CA : LinearCode F2 A} {CB : LinearCode F2 B} {ρ : ℝ} {Δ : ℕ}

/-- The local syndromes of errors equivalent modulo `C_X` agree. -/
theorem locSyn_eq_of_add_mem {x y : Sq A B → F2} (hxy : x + y ∈ (code CA CB).C_X) :
    locSyn CA CB x = locSyn CA CB y := by
  have hx : x = y + (x + y) := by
    rw [add_comm x y, ← add_assoc, F2.vec_add_self, zero_add]
  rw [hx, locSyn_add_of_mem_dual_C_Z CA CB y ((code CA CB).orth hxy)]

/-- **The noiseless decoder corrects any error equivalent to a small one.** If `x + y ∈ C_X` and
`y` is within the decoding radius of `decoder_correct_of_large_degree`, then at every stop of the
decoder run on the local syndromes of `x`, `x + ê ∈ C_X`. -/
theorem decode_of_equiv {ε α δ L lamA lamB : ℝ} {d : ℕ} (hε : 0 < ε) (hε1 : ε < 1)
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
    (x y : Sq A B → F2) (hxy : x + y ∈ (code CA CB).C_X)
    (he1 : 32 * hammingNorm y ≤ ε * (1 - ε) * ρ ^ 2 * α * Δ * Fintype.card G)
    (he2 : 64 * hammingNorm y ≤ ε * (1 - ε) * ρ * δ * Δ * Fintype.card G)
    (hX : 2 * hammingNorm y + 8 * hammingNorm y / ((1 - ε) * ρ) < dX)
    (LF : Lines CA CB)
    (hreach : Relation.ReflTransGen (Step CA CB (mismatch CA CB (locSyn CA CB x)) ε ρ)
      (Lines.zero CA CB) LF)
    (hfinal : ∀ L', ¬ Step CA CB (mismatch CA CB (locSyn CA CB x)) ε ρ LF L') :
    x + output CA CB (locSyn CA CB x) LF ∈ (code CA CB).C_X := by
  have hΔr : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  have hbig' : 64 * L ^ 2 < (ε * ρ * α) ^ 2 * Δ := by
    rcases hL.lt_or_eq with hL0 | hL0
    · nlinarith [sq_nonneg L, mul_pos hL0 hL0]
    · have : 0 < (ε * ρ * α) ^ 2 * Δ := by positivity
      rw [← hL0]; linarith
  rw [locSyn_eq_of_add_mem hxy] at hreach hfinal ⊢
  obtain ⟨-, h2⟩ := decoder_correct_of_large_degree hε hε1 hρ hα hδ hpe hA hB hΔ hδd hdA hdB hL
    hlamA hlamB hlA hlB hspA hspB hαL (by linarith) hbig' hdist y he1 he2 hX
  have hmem := h2 LF hreach hfinal
  set o := output CA CB (locSyn CA CB y) LF
  have e1 : (x + y) + (y + o) = x + o := by
    rw [show (x + y) + (y + o) = x + (y + y) + o by abel, F2.vec_add_self, add_zero]
  rw [← e1]
  exact Submodule.add_mem _ hxy hmem

/-- **A single-shot memory with few faults per round.** After `T` rounds of single-shot decoding
with at most `k` faults per round, a final noiseless round returns the state to the code space
without a logical error. -/
theorem singleShot_memory_of_faults {ε α δ L lamA lamB : ℝ} {d : ℕ} (hε : 0 < ε) (hε1 : ε < 1)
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
    (T : ℕ) (x : ℕ → Sq A B → F2) (η : ℕ → Bool × G → A × B → F2) (f : ℕ → Sq A B → F2)
    (Lf : ℕ → Lines CA CB)
    (hreach : ∀ t < T, Relation.ReflTransGen
      (Step CA CB (mismatch CA CB (noisySyn CA CB (x t) (η t))) ε ρ) (Lines.zero CA CB) (Lf t))
    (hfinal : ∀ t < T, ∀ L',
      ¬ Step CA CB (mismatch CA CB (noisySyn CA CB (x t) (η t))) ε ρ (Lf t) L')
    (hx : ∀ t < T, x (t + 1) = x t + output CA CB (noisySyn CA CB (x t) (η t)) (Lf t) + f t)
    {b k : ℝ} (hx0 : (hammingNorm (x 0) : ℝ) ≤ b)
    (hfault : ∀ t < T, (hammingNorm (f t) : ℝ) + noiseWt (η t) ≤ k)
    (hbk : (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ))) * k ≤ b)
    (hn1 : 8 * ((4 * b + 2 * k) / (ρ * Δ) + (2 * b + k) / ((1 - ε) * ρ * Δ)) ≤
      ε * ρ * α * Fintype.card G)
    (hn2 : 8 * ((4 * b + 2 * k) / (ρ * Δ) + (2 * b + k) / ((1 - ε) * ρ * Δ)) ≤
      ε * δ * Fintype.card G)
    (hX : 2 * b + k + 2 * (2 * b + k) / ((1 - ε) * ρ) +
      (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ))) * k < dX)
    (hb1 : 32 * b ≤ ε * (1 - ε) * ρ ^ 2 * α * Δ * Fintype.card G)
    (hb2 : 64 * b ≤ ε * (1 - ε) * ρ * δ * Δ * Fintype.card G)
    (hbX : 2 * b + 8 * b / ((1 - ε) * ρ) < dX)
    (LF : Lines CA CB)
    (hreachF : Relation.ReflTransGen (Step CA CB (mismatch CA CB (locSyn CA CB (x T))) ε ρ)
      (Lines.zero CA CB) LF)
    (hfinalF : ∀ L', ¬ Step CA CB (mismatch CA CB (locSyn CA CB (x T))) ε ρ LF L') :
    x T + output CA CB (locSyn CA CB (x T)) LF ∈ (code CA CB).C_X := by
  have h1ε : 0 < 1 - ε := by linarith
  obtain ⟨y, hxy, hy⟩ := singleShot_rounds_of_faults hε hε1 hρ hα hδ hpe hA hB hΔ hδd hdA hdB hL
    hlamA hlamB hlA hlB hspA hspB hαL hαδ hbig hdist T x η f Lf hreach hfinal hx hx0 hfault hbk
    hn1 hn2 hX T le_rfl
  have hd : (0 : ℝ) < (1 - ε) * ρ := by positivity
  have hyX : 2 * (hammingNorm y : ℝ) + 8 * hammingNorm y / ((1 - ε) * ρ) ≤
      2 * b + 8 * b / ((1 - ε) * ρ) := by
    gcongr
  exact decode_of_equiv hε hε1 hρ hα hδ hpe hA hB hΔ hδd hdA hdB hL hlamA hlamB hlA hlB hspA hspB
    hαL hαδ hbig hdist (x T) y hxy (by linarith) (by linarith) (lt_of_le_of_lt hyX hbX) LF
    hreachF hfinalF

/-- **A single-shot memory under local stochastic noise.** Faults in the `T` noisy rounds are
drawn from a local stochastic distribution of rate `p` with `2 e (3 |G| Δ²) p ≤ k + 1`. The fault
paths with more than `k` faults in some round have probability at most `T · 2^{-(k+1)}`. On every
other fault path, for any data errors and syndrome noise supported on the faults and any decoder
runs, the final noiseless round returns the state to the code space without a logical error. -/
theorem singleShot_memory_stochastic {ε α δ L lamA lamB : ℝ} {d : ℕ} (hε : 0 < ε) (hε1 : ε < 1)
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
    {T : ℕ} [DecidableEq (RoundLoc A B)] {w : Finset (Fin T × RoundLoc A B) → ℝ}
    {p : ℝ} (hw : IsLocalStochastic w fun _ => p) (hp0 : 0 ≤ p) (k : ℕ) {b : ℝ}
    (hp : 2 * Real.exp 1 * (3 * Fintype.card G * Δ ^ 2 : ℕ) * p ≤ k + 1)
    (hbk : (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ))) * k ≤ b)
    (hn1 : 8 * ((4 * b + 2 * k) / (ρ * Δ) + (2 * b + k) / ((1 - ε) * ρ * Δ)) ≤
      ε * ρ * α * Fintype.card G)
    (hn2 : 8 * ((4 * b + 2 * k) / (ρ * Δ) + (2 * b + k) / ((1 - ε) * ρ * Δ)) ≤
      ε * δ * Fintype.card G)
    (hX : 2 * b + k + 2 * (2 * b + k) / ((1 - ε) * ρ) +
      (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ))) * k < dX)
    (hb1 : 32 * b ≤ ε * (1 - ε) * ρ ^ 2 * α * Δ * Fintype.card G)
    (hb2 : 64 * b ≤ ε * (1 - ε) * ρ * δ * Δ * Fintype.card G)
    (hbX : 2 * b + 8 * b / ((1 - ε) * ρ) < dX) :
    ∑ Φ with (∃ t : Fin T, k < #(Φ.filter (·.1 = t))), w Φ ≤ T * (1 / 2) ^ (k + 1) ∧
    ∀ Φ : Finset (Fin T × RoundLoc A B), (∀ t : Fin T, #(Φ.filter (·.1 = t)) ≤ k) →
      ∀ (x : ℕ → Sq A B → F2) (η : ℕ → Bool × G → A × B → F2) (f : ℕ → Sq A B → F2)
        (Lf : ℕ → Lines CA CB) (LF : Lines CA CB),
      (∀ (t : Fin T) q, f t q ≠ 0 → (t, Sum.inl q) ∈ Φ) →
      (∀ (t : Fin T) v p, η t v p ≠ 0 → (t, Sum.inr (v, p)) ∈ Φ) →
      (∀ t < T, Relation.ReflTransGen
        (Step CA CB (mismatch CA CB (noisySyn CA CB (x t) (η t))) ε ρ) (Lines.zero CA CB)
          (Lf t)) →
      (∀ t < T, ∀ L',
        ¬ Step CA CB (mismatch CA CB (noisySyn CA CB (x t) (η t))) ε ρ (Lf t) L') →
      (∀ t < T, x (t + 1) = x t + output CA CB (noisySyn CA CB (x t) (η t)) (Lf t) + f t) →
      (hammingNorm (x 0) : ℝ) ≤ b →
      Relation.ReflTransGen (Step CA CB (mismatch CA CB (locSyn CA CB (x T))) ε ρ)
        (Lines.zero CA CB) LF →
      (∀ L', ¬ Step CA CB (mismatch CA CB (locSyn CA CB (x T))) ε ρ LF L') →
      x T + output CA CB (locSyn CA CB (x T)) LF ∈ (code CA CB).C_X := by
  obtain ⟨h1, -⟩ := singleShot_stochastic_exp hε hε1 hρ hα hδ hpe hA hB hΔ hδd hdA hdB hL hlamA
    hlamB hlA hlB hspA hspB hαL hαδ hbig hdist hw hp0 k hp hbk hn1 hn2 hX
  refine ⟨h1, fun Φ hΦ x η f Lf LF hf hη hreach hfinal hx hx0 hreachF hfinalF => ?_⟩
  refine singleShot_memory_of_faults hε hε1 hρ hα hδ hpe hA hB hΔ hδd hdA hdB hL hlamA hlamB hlA
    hlB hspA hspB hαL hαδ hbig hdist T x η f Lf hreach hfinal hx hx0 (fun t ht => ?_) hbk hn1
    hn2 hX hb1 hb2 hbX LF hreachF hfinalF
  have h := hammingNorm_add_noiseWt_le Φ ⟨t, ht⟩ (f t) (η t) (fun q hq => hf ⟨t, ht⟩ q hq)
    (fun v p hp => hη ⟨t, ht⟩ v p hp)
  exact_mod_cast h.trans (hΦ ⟨t, ht⟩)

end QuantumTanner
