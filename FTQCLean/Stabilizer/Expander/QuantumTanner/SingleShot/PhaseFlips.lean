/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Expander.QuantumTanner.DecoderZ
import FTQCLean.Stabilizer.Expander.QuantumTanner.SingleShot.Rounds

/-!
# Single-shot decoding of phase flips

`QuantumTanner.singleShotU_round_of_equiv` for phase flips: check vertices of types `00` and `11`
with the dual local codes. One round leaves a residual phase-flip error that is a product of
`Z`-stabilizers up to a word of weight `(1 + Δ K) |η|`, and over repeated rounds with fresh errors
and syndrome noise the accumulated phase-flip error stays equivalent modulo `C_Z` to a word of
weight at most `b`.

## Main results

* `QuantumTanner.singleShot_round_Z`, `QuantumTanner.singleShot_rounds_Z`.
-/

open Finset LinearCode

namespace QuantumTanner

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {A B : Finset G}
variable {CA : LinearCode F2 A} {CB : LinearCode F2 B} {ρ : ℝ} {Δ : ℕ}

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

/-- **One round of single-shot decoding of phase flips.** The decoder, run with check vertices of
types `00` and `11` and the dual local codes on noisy syndromes, stops; at any stop there is a
word `s` of weight at most `(1 + Δ K) |η|` with `e + ê + s ∈ C_Z`. -/
theorem singleShot_round_Z {dZ : ℝ}
    (hdist : ∀ z ∈ (code CA CB).C_X.dual, (hammingNorm z : ℝ) < dZ → z ∈ (code CA CB).C_Z)
    (e : Sq A B → F2) (η : Bool × G → A × B → F2)
    (hn1 : 8 * ((4 * hammingNorm e + 2 * noiseWt η) / (ρ * Δ) +
        (2 * hammingNorm e + noiseWt η) / ((1 - ε) * ρ * Δ)) ≤ ε * ρ * α * Fintype.card G)
    (hn2 : 8 * ((4 * hammingNorm e + 2 * noiseWt η) / (ρ * Δ) +
        (2 * hammingNorm e + noiseWt η) / ((1 - ε) * ρ * Δ)) ≤ ε * δ * Fintype.card G)
    (hX : 2 * hammingNorm e + noiseWt η + 2 * (2 * hammingNorm e + noiseWt η) / ((1 - ε) * ρ) +
        (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ))) * noiseWt η < dZ) :
    (∃ L, Relation.ReflTransGen (Step CA.dual CB.dual
        (mismatchU CA.dual CB.dual (false, false) (noisySynU CA.dual CB.dual (false, false) e η))
        ε ρ) (Lines.zero CA.dual CB.dual) L ∧
      ∀ L', ¬ Step CA.dual CB.dual
        (mismatchU CA.dual CB.dual (false, false) (noisySynU CA.dual CB.dual (false, false) e η))
        ε ρ L L') ∧
    ∀ L, Relation.ReflTransGen (Step CA.dual CB.dual
        (mismatchU CA.dual CB.dual (false, false) (noisySynU CA.dual CB.dual (false, false) e η))
        ε ρ) (Lines.zero CA.dual CB.dual) L →
      (∀ L', ¬ Step CA.dual CB.dual
        (mismatchU CA.dual CB.dual (false, false) (noisySynU CA.dual CB.dual (false, false) e η))
        ε ρ L L') →
      ∃ s : Sq A B → F2,
        (hammingNorm s : ℝ) ≤ (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ))) * noiseWt η ∧
        e + outputU CA.dual CB.dual (false, false)
          (noisySynU CA.dual CB.dual (false, false) e η) L + s ∈ (code CA CB).C_Z := by
  exact ⟨exists_final hε1 _, fun Lf hreach hfinal => singleShotU_round_of_equiv hε hε1 hρ hα hδ
    hpe hA hB hΔ hδd hdA hdB hL hlamA hlamB hlA hlB hspA hspB hαL hαδ hbig (false, false)
    (fun z hz => (mem_dual_C_X_iff z).1 ((code CA CB).C_Z_le_C_X_dual hz))
    (fun z hz => hdist z ((mem_dual_C_X_iff z).2 hz))
    (y := e) (by rw [F2.vec_add_self]; exact Submodule.zero_mem _) le_rfl le_rfl hn1 hn2 hX hreach
    hfinal⟩

/-- **Repeated rounds of single-shot decoding of phase flips.** In round `t` the accumulated
phase-flip error `x t` is decoded from its noisy syndromes, the decoder stops at `Lf t`, and a
fresh error `f t` occurs. Under the hypotheses of `singleShot_round_Z` at error weight `b` in
every round, and `(1 + Δ K) |η t| + |f t| ≤ b`, the accumulated error is in every round
equivalent modulo `C_Z` to a word of weight at most `b`. -/
theorem singleShot_rounds_Z {dZ : ℝ}
    (hdist : ∀ z ∈ (code CA CB).C_X.dual, (hammingNorm z : ℝ) < dZ → z ∈ (code CA CB).C_Z)
    (x : ℕ → Sq A B → F2) (η : ℕ → Bool × G → A × B → F2) (f : ℕ → Sq A B → F2)
    (Lf : ℕ → Lines CA.dual CB.dual)
    (hreach : ∀ t, Relation.ReflTransGen (Step CA.dual CB.dual (mismatchU CA.dual CB.dual
      (false, false) (noisySynU CA.dual CB.dual (false, false) (x t) (η t))) ε ρ)
      (Lines.zero CA.dual CB.dual) (Lf t))
    (hfinal : ∀ t L', ¬ Step CA.dual CB.dual (mismatchU CA.dual CB.dual (false, false)
      (noisySynU CA.dual CB.dual (false, false) (x t) (η t))) ε ρ (Lf t) L')
    (hx : ∀ t, x (t + 1) = x t + outputU CA.dual CB.dual (false, false)
      (noisySynU CA.dual CB.dual (false, false) (x t) (η t)) (Lf t) + f t)
    {b : ℝ} (hx0 : (hammingNorm (x 0) : ℝ) ≤ b)
    (hb : ∀ t, (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ))) * noiseWt (η t) +
      hammingNorm (f t) ≤ b)
    (hn1 : ∀ t, 8 * ((4 * b + 2 * noiseWt (η t)) / (ρ * Δ) +
        (2 * b + noiseWt (η t)) / ((1 - ε) * ρ * Δ)) ≤ ε * ρ * α * Fintype.card G)
    (hn2 : ∀ t, 8 * ((4 * b + 2 * noiseWt (η t)) / (ρ * Δ) +
        (2 * b + noiseWt (η t)) / ((1 - ε) * ρ * Δ)) ≤ ε * δ * Fintype.card G)
    (hX : ∀ t, 2 * b + noiseWt (η t) + 2 * (2 * b + noiseWt (η t)) / ((1 - ε) * ρ) +
        (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ))) * noiseWt (η t) < dZ) :
    ∀ t, ∃ y : Sq A B → F2, x t + y ∈ (code CA CB).C_Z ∧ (hammingNorm y : ℝ) ≤ b := by
  exact fun t => exists_equiv_of_rounds (T := t) (fun t _ => hx t) hx0 (fun t _ => hb t)
    (fun t _ y hxy hy => singleShotU_round_of_equiv hε hε1 hρ hα hδ hpe hA hB hΔ hδd hdA hdB hL
      hlamA hlamB hlA hlB hspA hspB hαL hαδ hbig (false, false)
      (fun z hz => (mem_dual_C_X_iff z).1 ((code CA CB).C_Z_le_C_X_dual hz))
      (fun z hz => hdist z ((mem_dual_C_X_iff z).2 hz))
      hxy hy le_rfl (hn1 t) (hn2 t) (hX t) (hreach t) (hfinal t)) t le_rfl

end QuantumTanner
