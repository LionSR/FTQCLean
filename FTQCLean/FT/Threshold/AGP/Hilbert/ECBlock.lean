/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Hilbert.ECFault

/-!
# The EC gadget with attempts on a padded block, at most one fault

The EC gadget `AGP.Compile.ecLoc` placed on a padded Steane block reads the syndrome of the
Pauli operator `P₀` of its outcome bits (`HilbertMB.MemTower.isSyndromeOp_ecLoc`). A branch with
one fault is a Pauli operator `E` after the ideal operator of the gadget with the outcome bits
of the branch (Sections 6.4 and 14.3.3). When the recorded bits are the outcome bits plus the
flips of the fault (the flips of the Pauli frames removed, Section 10.1.3), the data part of `E`
is the leader of the recorded syndrome (Section 12.5.2) plus the data part of the fault moved to
the end of the gadget, and the chosen attempts are the first accepted ones of the recorded
verifier words (Section 14.5.2), the branch satisfies the ECRP and the ECCP for one fault
(Definitions 10.17 and 10.18). Without faults the same holds with zero faults.

## Main statements

* `HilbertMB.MemTower.selW_recorded`: the chosen attempts are those of the flips of the fault.
* `HilbertMB.MemTower.ecLoc_isECb_one`: one fault.
* `HilbertMB.MemTower.ecLoc_isECb_zero`: no fault.
-/

open Finset Matrix

namespace HilbertMB

namespace MemTower

open CSSTower Hamming743 Stab AGP.Compile

variable {X : Type} [Fintype X] [DecidableEq X] {κ : Fin 105 ↪ Fin 7 ⊕ X}

/-- The `X` part of the syndrome Pauli operator of the outcome bits has the syndrome read off the
bits of the `|+̄⟩` slot. -/
theorem checkMatrix_mulVec_ecSynP_x (b : ℕ → Bool) :
    checkMatrix *ᵥ (ecSynP b).x = synM false b :=
  rfl

/-- The `Z` part of the syndrome Pauli operator of the outcome bits has the syndrome read off the
bits of the `|0̄⟩` slot. -/
theorem checkMatrix_mulVec_ecSynP_z (b : ℕ → Bool) :
    checkMatrix *ᵥ (ecSynP b).z = synM true b :=
  rfl

/-- The syndrome read off a sum of bits is the sum of the syndromes. -/
theorem synM_xor (zs : Bool) (b M : ℕ → Bool) :
    synM zs (fun k => xor (b k) (M k)) = synM zs b + synM zs M := by
  rw [synM, synM, synM, ← mulVec_add]
  congr 1
  funext j
  exact F2.ofBool_xor _ _

/-- A binary vector added twice cancels. -/
theorem add_add_add_cancel_left (a m d : Fin 3 → F2) : a + (a + m + d) = m + d := by
  rw [add_assoc a m d, ← add_assoc, F2.vec_add_self, zero_add]

/-- **An ideal operator that is not zero has accepted verifier words** (Sections 5.1 and
14.5.2): a verifier word outside the code kills it. -/
theorem accW_measBits_of_pathK_ne_zero {z : Bool} {a₀ aP : ℕ} (ha₀ : a₀ < 3)
    (haP : aP < 3) (L : List (RLoc (Fin 7 ⊕ X) × Bool))
    (hL : L.map Prod.fst = (ecLoc z a₀ aP).map (RLoc.map κ)) (hK : pathK L ≠ 0) (zs : Bool)
    {a : ℕ} (ha : a < 3) :
    accW (fun t => (measBits L).getD (vBase zs + a + 3 * t) false) = true := by
  by_contra hw
  refine hK (pathK_eq_zero_of_not_code ha₀ haP L hL ha zs fun hc => hw ?_)
  simp only [accW, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  exact hc

/-- **The chosen attempts read off the recorded verifier words are those of the flips of a
fault** (Section 14.5.2): the recorded words are the outcome words, accepted when the ideal
operator is not zero, plus the flips of the Pauli frame before the gadget, accepted
(`AGP.Compile.accW_flips_ecLoc`), plus the flips `M` of the fault. -/
theorem selW_recorded {z : Bool} {a₀ aP : ℕ} (ha₀ : a₀ < 3) (haP : aP < 3)
    (L : List (RLoc (Fin 7 ⊕ X) × Bool)) (hL : L.map Prod.fst = (ecLoc z a₀ aP).map (RLoc.map κ))
    (hK : pathK L ≠ 0) (f : SP (Fin 105)) (M : ℕ → Bool) (zs : Bool) :
    (selW fun a => accW fun t => xor (xor ((measBits L).getD (vBase zs + a + 3 * t) false)
        ((flips (ecLoc z a₀ aP) f).getD (vBase zs + a + 3 * t) false)) (M (vBase zs + a + 3 * t))) =
      selW fun a => accW fun t => M (vBase zs + a + 3 * t) := by
  have gen : ∀ I Fw Mw : W7, accW I = true → accW Fw = true →
      accW (fun t => xor (xor (I t) (Fw t)) (Mw t)) = accW Mw := fun I Fw Mw hI hF => by
    have hIF : accW (fun t => xor (Fw t) (I t)) = true := (accW_xor I hI Fw).trans hF
    rw [← accW_xor _ hIF Mw]
    congr 1
    funext t
    cases I t <;> cases Fw t <;> cases Mw t <;> rfl
  have key : ∀ a < 3, (accW fun t : Fin 7 => xor (xor ((measBits L).getD (vBase zs + a + 3 * t)
      false) ((flips (ecLoc z a₀ aP) f).getD (vBase zs + a + 3 * t) false))
        (M (vBase zs + a + 3 * t))) = accW fun t => M (vBase zs + a + 3 * t) := fun a ha =>
    gen _ _ _ (accW_measBits_of_pathK_ne_zero ha₀ haP L hL hK zs ha)
      (accW_flips_ecLoc z ha₀ haP f zs ha)
  simp only [selW, key 0 (by norm_num), key 1 (by norm_num)]

/-- **One fault in the EC gadget on a padded block satisfies the ECRP and the ECCP** (Definitions
10.17 and 10.18 at `t = 1`, Sections 10.1.3, 12.5.2 and 14.5.2). The ideal operator has the
outcome bits of `L`; the fault at the location `p` is the Pauli operator `v` left after it, its
outcome flipped by `δ`; the recorded bits are the outcome bits plus the flips of the fault; the
attempts are the first accepted ones of the recorded verifier words; and the data part of `E` is
the leader of the recorded syndrome plus the data part of the fault at the end of the gadget. -/
theorem ecLoc_isECb_one (h : IsDataEmb κ) {z : Bool} {a₀ aP p : ℕ} (ha₀ : a₀ < 3)
    (haP : aP < 3) (hp : p < (ecLoc z a₀ aP).length) (L : List (RLoc (Fin 7 ⊕ X) × Bool))
    (hL : L.map Prod.fst = (ecLoc z a₀ aP).map (RLoc.map κ)) (v : SP (Fin 105))
    (hv : ∀ q : Fin 105, (q : ℕ) ∉ faultQ p ((ecLoc z a₀ aP)[p]) → v.1 q = 0 ∧ v.2 q = 0)
    (δ : Bool)
    (hsel : ∀ zs : Bool, (bif zs then aP else a₀) = selW fun a => accW fun t =>
      faultFlips (ecLoc z a₀ aP) p v δ (vBase zs + a + 3 * t))
    (E : Pauli (Fin 7 ⊕ X)) (c : ℂ)
    (hE : ∀ zs : Bool, sideOf zs ((dataPart X E).x, (dataPart X E).z) =
      hamLeader (synM zs fun k =>
          xor ((measBits L).getD k false) (faultFlips (ecLoc z a₀ aP) p v δ k)) +
        dataS zs (pathPush ((ecLoc z a₀ aP).drop (p + 1)) v)) :
    (sCodeF.padded X).IsECb 1 (c • Pauli.toMatrix E * pathK L) 1 := by
  obtain ⟨hlight, hdual⟩ := ecLoc_one_fault z ha₀ haP hp v hv δ hsel
  have hEx := hE false
  have hEz := hE true
  simp only [sideOf, Bool.cond_false, Bool.cond_true, synM_xor] at hEx hEz
  refine (isSyndromeOp_ecLoc h ha₀ haP L hL).isECb_one E c (fun h => absurd h one_ne_zero)
    (fun _ => ⟨?_, fun h0x h0z => ⟨?_, ?_⟩⟩)
  · simp only [hEx, hEz, mulVec_add, checkMatrix_mulVec_hamLeader, checkMatrix_mulVec_ecSynP_x,
      checkMatrix_mulVec_ecSynP_z, add_add_add_cancel_left]
    exact hlight
  · rw [checkMatrix_mulVec_ecSynP_x] at h0x
    rw [hEx, h0x, zero_add, mulVec_add, checkMatrix_mulVec_hamLeader, ← add_assoc]
    exact hdual false
  · rw [checkMatrix_mulVec_ecSynP_z] at h0z
    rw [hEz, h0z, zero_add, mulVec_add, checkMatrix_mulVec_hamLeader, ← add_assoc]
    exact hdual true

/-- **Without faults the EC gadget on a padded block satisfies the ECRP and the ECCP**
(Definitions 10.17 and 10.18 with no fault): the data part of `E` is the leader of the syndrome
of the outcome bits. -/
theorem ecLoc_isECb_zero (h : IsDataEmb κ) {z : Bool} {a₀ aP : ℕ} (ha₀ : a₀ < 3)
    (haP : aP < 3) (L : List (RLoc (Fin 7 ⊕ X) × Bool))
    (hL : L.map Prod.fst = (ecLoc z a₀ aP).map (RLoc.map κ))
    (E : Pauli (Fin 7 ⊕ X)) (c : ℂ)
    (hE : ∀ zs : Bool, sideOf zs ((dataPart X E).x, (dataPart X E).z) =
      hamLeader (synM zs fun k => (measBits L).getD k false)) :
    (sCodeF.padded X).IsECb 1 (c • Pauli.toMatrix E * pathK L) 0 := by
  have hEx := hE false
  have hEz := hE true
  simp only [sideOf, Bool.cond_false, Bool.cond_true] at hEx hEz
  refine (isSyndromeOp_ecLoc h ha₀ haP L hL).isECb_one E c (fun _ => ⟨?_, ?_, fun _ => ⟨?_, ?_⟩⟩)
    (fun h => absurd h zero_ne_one)
  · rw [mulVec_add, hEx, checkMatrix_mulVec_hamLeader, checkMatrix_mulVec_ecSynP_x,
      F2.vec_add_self]
  · rw [mulVec_add, hEz, checkMatrix_mulVec_hamLeader, checkMatrix_mulVec_ecSynP_z,
      F2.vec_add_self]
  · rw [hEx, checkMatrix_mulVec_ecSynP_x, F2.vec_add_self]
    exact zero_mem _
  · rw [hEz, checkMatrix_mulVec_ecSynP_z, F2.vec_add_self]
    exact zero_mem _

end MemTower

end HilbertMB
