/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Postselection.CheckFlaggedBound
import FTQCLean.FT.Postselection.CheckGSJWitness
import FTQCLean.FT.Postselection.CheckGSJAccepted

/-!
# The flagged bound is not vacuous: three faults give a wrong magic component

The fault terms `22` (`Y` on qubit 8 before the first CNOT layer), `235` (`Y` on qubit 11 after
the fourth layer of the forward half) and `532` (`Y` on qubit 11 just after the root reset). No
postselection rejects them, and together they act on the data as `X_{4,5,6} Z_5` (labels of
`tri7`; `CheckGSJWitness.F0`) between the `T` layers, up to a phase (`out_S3`). The output has
a component of modulus `8` along the code vector `CheckGSJWitness.mperp ⊥ m̄` (`wrong_triple`),
so the order `q³` of `CheckFlaggedBound.flagged_bound` is attained by a single term.

`out_empty`: with no fault the output is exactly the magic state. `flagged_relative`: the wrong
component relative to the accepted magic component is at most `e (912 q)³ / (1 - e · 912 q)`
(for `φ` of the norm of `m̄`).
-/

open Matrix hiding vec
open Finset Pauli Cultivation ColorCode2D CheckCircuit FlaggedCertificate CheckFlagged
  CheckFlaggedBound

namespace CheckFlaggedWitness

/-- **No rejection: the faults act as their data frame between the `T` layers.** -/
theorem out_eq {S : Finset (Fin N)} (hs : (frun gA (insP S true)).z 6 = 0)
    (hz : (fin S).z ∘ pq = 0) (hx : (fin S).x ∘ fq = 0) :
    out S = tN *ᵥ (toMatrix (restr (fin S)) *ᵥ (tNᴴ *ᵥ mag)) := by
  rw [out, full, full_lift, hs]
  simp only [zero_ne_one, ↓reduceIte]
  change (1 / 64 : ℂ) • (tN *ᵥ readout (toMatrix (fin S) *ᵥ lift (tNᴴ *ᵥ mag))) = _
  rw [toMatrix_mulVec_lift _ hz hx, readout_lift, mulVec_smul, smul_smul]
  norm_num

theorem toMatrix_phase (a b : Fin 7 → F2) (k : ZMod 4) :
    toMatrix (⟨a, b, k⟩ : Pauli (Fin 7)) = Complex.I ^ k.val • toMatrix ⟨a, b, 0⟩ := by
  ext s t; simp [toMatrix_apply]

theorem frun_one (L : CliffordCircuit (Fin 15)) : frun L (fun _ => 1) = 1 := by
  induction L with
  | nil => rfl
  | cons g L ih => rw [frun, ih, ← CliffordCircuit.toPauliAut_apply, map_one, one_mul]

/-- **No fault: the output is the magic state.** -/
theorem out_empty : out ∅ = mag := by
  have h0 : insP ∅ = fun _ _ => 1 := by funext b n; simp [insP]
  have hf : fin ∅ = 1 := by
    rw [fin, h0, frun_one, frun_one, show clr 1 = 1 by ext i <;> simp [clr],
      ← CliffordCircuit.toPauliAut_apply, map_one, one_mul]
  rw [out_eq (by rw [h0, frun_one]; rfl) (by rw [hf]; rfl) (by rw [hf]; rfl), hf,
    show restr 1 = 1 from rfl, map_one, one_mulVec, mulVec_mulVec,
    CheckGSJBound.tN_mul_conjTranspose, one_mulVec]

/-- The three fault terms. -/
def S3 : Finset (Fin N) := {22, 235, 532}

theorem fm_S3 : fm ((22 : Fin N) : ℕ) = (true, 256, 352) ∧
    fm ((235 : Fin N) : ℕ) = (true, 3584, 2144) ∧
    fm ((532 : Fin N) : ℕ) = (false, 32256, 2048) := by decide +kernel

theorem fin_S3 : (frun gA (insP S3 true)).z 6 = 0 ∧ (fin S3).x = maskVec 28928 ∧
    (fin S3).z = maskVec 256 := by
  obtain ⟨h1, h2, h3⟩ := fm_S3
  have e := fun k => frame_fault k
  have hsum : ∀ {M : Type} [AddCommMonoid M] (f : Fin N → M),
      (∑ k, if k ∈ S3 then f k else 0) = f 22 + f 235 + f 532 := fun f => by
    rw [sum_ite_mem, univ_inter, S3, sum_insert (by decide), sum_pair (by decide), add_assoc]
  have hs := symp_fin S3
  rw [hsum, (e 22).2, (e 235).2, (e 532).2, h1, h2, h3] at hs
  refine ⟨?_, ?_, ?_⟩
  · rw [syn_eq, hsum, (e 22).1, (e 235).1, (e 532).1, h1, h2, h3]; decide
  · have := congrArg Symp.x hs; simp only [Symp.x_mk, map_add] at this
    rw [show (fin S3).x = Symp.x (fin S3).toSymp from rfl, this, ← vec_xor, ← vec_xor]; rfl
  · have := congrArg Symp.z hs; simp only [Symp.z_mk, map_add] at this
    rw [show (fin S3).z = Symp.z (fin S3).toSymp from rfl, this, ← vec_xor, ← vec_xor]; rfl

/-- **The three faults act as `F0` between the `T` layers**, up to a phase. -/
theorem out_S3 : ∃ k : ZMod 4, out S3 =
    Complex.I ^ k.val • (tN *ᵥ (toMatrix CheckGSJWitness.F0 *ᵥ (tNᴴ *ᵥ mag))) := by
  obtain ⟨h1, h2, h3⟩ := fin_S3
  refine ⟨(fin S3).phase, ?_⟩
  rw [out_eq h1 (by rw [h3]; decide) (by rw [h2]; decide)]
  have hr : restr (fin S3) = ⟨CheckGSJWitness.F0.x, CheckGSJWitness.F0.z, (fin S3).phase⟩ := by
    simp only [restr, h2, h3]; congr 1 <;> decide
  rw [hr, toMatrix_phase, smul_mulVec, mulVec_smul]; rfl

/-- **Three faults give a wrong magic component**: with the fault terms `22`, `235`, `532`
(none rejected), the accepted output has a component of modulus `8` along the code vector
`mperp ⊥ m̄` (`CheckGSJWitness.mperp_mem`, `mperp_orth`). So the `q³` term of
`CheckFlaggedBound.flagged_bound` is attained. -/
theorem wrong_triple : ‖star CheckGSJWitness.mperp ⬝ᵥ out S3‖ = 8 := by
  obtain ⟨k, hk⟩ := out_S3
  have h := CheckGSJWitness.wrong_pair
  rw [CheckGSJWitness.out_pair] at h
  rw [hk, dotProduct_smul, smul_eq_mul, h, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
  norm_num

/-- **The flagged check, relative to the accepted magic component.** With the expansion of
`CheckFlaggedBound.flagged_bound` and `c ∅ = 1`, the accepted magic component is at least
`(1 - e · 912 q) ‖m̄‖²` (`CheckGSJAccepted.accepted_close_of`), so for `φ ⊥ m̄` in the code
`|⟨φ, out⟩| · (1 - e · 912 q) ‖m̄‖² ≤ e (912 q)³ ‖φ‖ ‖m̄‖ · |⟨m̄, out⟩|`. -/
theorem flagged_relative (c : Finset (Fin N) → ℂ) (hc0 : c ∅ = 1) {q : ℝ}
    (hc : ∀ S, ‖c S‖ ≤ q ^ S.card) (hq0 : 0 ≤ q) (hq : 912 * q ≤ 1) {φ : (Fin 7 → F2) → ℂ}
    (hφ : φ ∈ tri7.toStabCode.codeSpace) (hφm : star φ ⬝ᵥ mag = 0) :
    ‖star φ ⬝ᵥ ∑ S, c S • out S‖ * ((1 - Real.exp 1 * (912 * q)) * CheckGSJBound.sq mag) ≤
      Real.exp 1 * (912 * q) ^ 3 * Real.sqrt (CheckGSJBound.sq φ * CheckGSJBound.sq mag) *
        ‖star mag ⬝ᵥ ∑ S, c S • out S‖ := by
  have hw := flagged_bound c hc hq0 hq hφ hφm
  have ha := CheckGSJAccepted.accepted_close_of (M := N) (by norm_num) out out_empty sq_out_le c
    hc0 hc hq0 (by simpa [N] using hq)
  simp only [N, Nat.cast_ofNat] at ha
  have hm : 0 ≤ CheckGSJBound.sq mag := sum_nonneg fun _ _ => by positivity
  have hmm : ‖star mag ⬝ᵥ mag‖ = CheckGSJBound.sq mag := by
    rw [show star mag ⬝ᵥ mag = ((CheckGSJBound.sq mag : ℝ) : ℂ) by
      simp [dotProduct, CheckGSJBound.sq, Complex.conj_mul'], Complex.norm_of_nonneg hm]
  have h1 := norm_sub_norm_le (star mag ⬝ᵥ mag) (star mag ⬝ᵥ ∑ S, c S • out S)
  rw [norm_sub_rev, hmm] at h1
  have h2 := norm_nonneg (star mag ⬝ᵥ ∑ S, c S • out S)
  have h3 := norm_nonneg (star φ ⬝ᵥ ∑ S, c S • out S)
  have h4 : 0 ≤ Real.exp 1 * (912 * q) ^ 3 *
      Real.sqrt (CheckGSJBound.sq φ * CheckGSJBound.sq mag) := by positivity
  generalize ‖star mag ⬝ᵥ ∑ S, c S • out S - star mag ⬝ᵥ mag‖ = D at ha h1
  generalize ‖star mag ⬝ᵥ ∑ S, c S • out S‖ = A at h1 h2 ⊢
  generalize ‖star φ ⬝ᵥ ∑ S, c S • out S‖ = w at hw h3 ⊢
  generalize Real.exp 1 * (912 * q) ^ 3 * Real.sqrt (CheckGSJBound.sq φ * CheckGSJBound.sq mag) =
    W at hw h4 ⊢
  generalize Real.exp 1 * (912 * q) = E at ha ⊢
  generalize CheckGSJBound.sq mag = m at ha h1 hm ⊢
  have hA : (1 - E) * m ≤ A := by nlinarith
  by_cases hT : 0 ≤ (1 - E) * m
  · exact mul_le_mul hw hA hT (h3.trans hw)
  · nlinarith

end CheckFlaggedWitness
