/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Expander.QuantumTanner.Decoder

/-!
# The sequential decoder for phase flips

A `Z`-error is seen by the `X`-checks at the vertices of types `00` and `11`, through its local
views modulo `C_A^⊥ ⊞ C_B^⊥` (`QuantumTanner.mem_dual_C_X_iff`). The phase-flip decoder is the
sequential decoder with these check vertices and the dual local codes, the case `τ₀ = 00` of
`QuantumTanner.decoderU_correct`.

## Main results

* `QuantumTanner.decoder_correct_Z`: **the phase-flip decoder** corrects `e` up to
  `e + ê ∈ C_Z`.
-/

open Finset LinearCode

namespace QuantumTanner

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {A B : Finset G}
variable {CA : LinearCode F2 A} {CB : LinearCode F2 B} {ρ : ℝ} {Δ : ℕ} {ε : ℝ}

/-- **The phase-flip decoder.** Run with check vertices of types `00` and `11` and the dual local
codes, the sequential decoder corrects a `Z`-error `e`: the decoder stops, and at every state
where it stops, `e + ê ∈ C_Z` (the residual error is a product of `Z`-stabilizers), provided
`(2 + 8 / ((1 - ε) ρ)) |e|` is below the weight `d_Z` from which low-weight words of `C_X^⊥`
lie in `C_Z`. The remaining hypotheses are those of Theorem 13 for `C_A^⊥` and `C_B^⊥`. -/
theorem decoder_correct_Z {α lamA lamB : ℝ} {d : ℕ} (hε : 0 < ε) (hε1 : ε < 1) (hρ : 0 < ρ)
    (hα : 0 < α) (hpe : IsProductExpanding CA.dual CB.dual ρ)
    (hA : A.card = Δ) (hB : B.card = Δ) (hΔ : 0 < Δ)
    (hdA : ∀ x ∈ CA.dual, x ≠ 0 → d ≤ hammingNorm x)
    (hdB : ∀ x ∈ CB.dual, x ≠ 0 → d ≤ hammingNorm x) (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB)
    (hspA : ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, leftOp A w g ^ 2 ≤ lamA ^ 2 * ∑ g, w g ^ 2)
    (hspB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lamB ^ 2 * ∑ g, v g ^ 2)
    {m : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ ε * d / 2 - α * Δ)
    (hK : 4 * (lamA * lamB) ^ 2 * (1 + 2 * Δ) * m ^ 2 +
        4 * α * Δ * (lamA ^ 2 + lamB ^ 2) * (ε * ρ * α * Δ ^ 2 / 2) ^ 2 <
      (ε * ρ * α * Δ ^ 2 / 2) ^ 2 * m ^ 2)
    {dZ : ℝ} (hdist : ∀ z ∈ (code CA CB).C_X.dual, (hammingNorm z : ℝ) < dZ →
      z ∈ (code CA CB).C_Z)
    (e : Sq A B → F2)
    (hNw : 2 * (Δ ^ 2 / Fintype.card G) *
        (4 * hammingNorm e / (ρ * Δ) + 4 * hammingNorm e / ((1 - ε) * ρ * Δ)) ≤
      ε * ρ * α * Δ ^ 2 / 2)
    (hNm : 2 * (Δ / Fintype.card G) *
        (4 * hammingNorm e / (ρ * Δ) + 4 * hammingNorm e / ((1 - ε) * ρ * Δ)) ≤ m)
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
  obtain ⟨hex, hall⟩ := decoderU_correct (false, false) hε hε1 hρ hα hpe hA hB hΔ hdA hdB hlamA
    hlamB hspA hspB hm0 hm hK e hNw hNm
  refine ⟨hex, fun L hreach hfinal => ?_⟩
  obtain ⟨hviews, hwt⟩ := hall L hreach hfinal
  refine hdist _ ((mem_dual_C_X_iff _).2 fun g => hviews g) (lt_of_le_of_lt hwt hX)

end QuantumTanner
