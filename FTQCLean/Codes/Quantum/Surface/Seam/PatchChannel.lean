/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Surface.Seam.PatchRecovery

/-!
# Parity-resolved output with a spectator reference

Sum the unnormalized outputs over every physical seam/bridge word, every
inherited word and every subsequent seam word. The retained classical bit
is the parity computed from the raw seam and the inferred early X frame.
-/

open Matrix Finset
open scoped Kronecker
open LatticeSurgery.Seam.Noise

namespace LatticeSurgery.Seam.Early

variable {m : ℕ} {R : Type} [Fintype R] [DecidableEq R]

private theorem local_apply (A : Matrix (Word m) (Word m) ℂ) {J : Type}
    (Y : Matrix (Word m × R) J ℂ) (x : Word m) (r : R) (j : J) :
    ((A ⊗ₖ (1 : Matrix R R ℂ)) * Y) (x,r) j = (A *ᵥ fun y => Y (y,r) j) x := by
  simp [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kroneckerMap_apply,Matrix.one_apply,
    Matrix.mulVec,dotProduct,mul_ite,ite_mul]

/-- Two-patch code support on the input side of a joint Hermitian matrix.
The spectator may be entangled with either logical qubit. -/
def Encoded {J : Type} (Y : Matrix (Word m × R) J ℂ) : Prop :=
  ∀ r j, (fun y => Y (y,r) j) ∈ (incoming m).codeSpace

/-- Unnormalized joint output of a physical branch with its two measured frames. -/
noncomputable def outputDensity (e : Word m) (s : Rows m) (rs : List (Rows m))
    (w : OldWord m) (t : Fin m → F2) (ρ : Matrix (Word m × R) (Word m × R) ℂ) :=
  let K := recovered e s rs w t ⊗ₖ (1 : Matrix R R ℂ)
  K * ρ * Kᴴ

theorem outputDensity_eq (e : Word m) (s : Rows m) (rs : List (Rows m))
    (w : OldWord m) (t : Fin m → F2) (ρ : Matrix (Word m × R) (Word m × R) ℂ)
    (herm : ρ.IsHermitian) (enc : Encoded ρ) (radius : 2 * hammingNorm e < m + 1) :
    let P := Split.parityProj m (parity s (correction w)) ⊗ₖ (1 : Matrix R R ℂ)
    outputDensity e s rs w t ρ = if (∀ v ∈ rs, v = s) ∧ w = oldWord e then
      (((2 : ℂ)⁻¹ ^ m) * ((2 : ℂ)⁻¹ ^ m)) • (P * ρ * Pᴴ) else 0 := by
  dsimp only
  let K := recovered e s rs w t ⊗ₖ (1 : Matrix R R ℂ)
  let P := Split.parityProj m (parity s (correction w)) ⊗ₖ (1 : Matrix R R ℂ)
  let α := Split.scalar s t
  have left : K * ρ = if (∀ v ∈ rs, v = s) ∧ w = oldWord e then α • (P * ρ) else 0 := by
    ext ⟨x,r⟩ j
    have h := congrFun (recovered_apply e s rs w t radius (enc r j)) x
    rw [show (K * ρ) (x,r) j = _ from local_apply _ _ _ _ _]
    split
    · rename_i good
      rw [ite_eq_left good] at h
      change _ = α * ((Split.parityProj m _ ⊗ₖ (1 : Matrix R R ℂ)) * ρ) (x,r) j
      rw [local_apply]
      exact h
    · rename_i bad
      rw [ite_eq_right bad] at h
      exact h
  change K * ρ * Kᴴ = _
  split
  · rename_i good
    rw [ite_eq_left good] at left
    have right : ρ * Kᴴ = star α • (ρ * Pᴴ) := by
      simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_smul,herm.eq] using
        congrArg Matrix.conjTranspose left
    rw [left,Matrix.smul_mul,Matrix.mul_assoc,right,Matrix.mul_smul,smul_smul,
      ← Matrix.mul_assoc,Split.scalar_norm]
  · rename_i bad
    rw [ite_eq_right bad] at left
    rw [left,Matrix.zero_mul]

/-- Full Lüders branch at the decoded incoming parity. The sum runs over
all old words, all native first-seam/bridge records and every list of T
later raw seam reports. No postselection or trajectory normalization. -/
theorem parity_channel (e : Word m) (T : ℕ) (b : F2)
    (ρ : Matrix (Word m × R) (Word m × R) ℂ)
    (herm : ρ.IsHermitian) (enc : Encoded ρ) (radius : 2 * hammingNorm e < m + 1) :
    (∑ w : OldWord m, ∑ j : (Split.protocol m).Index
      with parity (Split.seamBits j) (correction w) = b, ∑ v : Fin T → Rows m,
        outputDensity e (Split.seamBits j) (List.ofFn v) w (Split.bridgeBits j) ρ) =
      let P := Split.parityProj m b ⊗ₖ (1 : Matrix R R ℂ)
      P * ρ * Pᴴ := by
  classical
  let P := Split.parityProj m b ⊗ₖ (1 : Matrix R R ℂ)
  let D := P * ρ * Pᴴ
  let c := ((2 : ℂ)⁻¹ ^ m) * ((2 : ℂ)⁻¹ ^ m)
  rw [sum_eq_single (oldWord e)]
  · have term (j : (Split.protocol m).Index)
        (fit : parity (Split.seamBits j) (correction (oldWord e)) = b) :
        (∑ v : Fin T → Rows m, outputDensity e (Split.seamBits j) (List.ofFn v)
          (oldWord e) (Split.bridgeBits j) ρ) = c • D := by
      rw [sum_eq_single (fun _ => Split.seamBits j)]
      · rw [outputDensity_eq _ _ _ _ _ _ herm enc radius]
        simp [fit,c,D,P]
      · intro v _ ne
        have bad : ¬∀ z ∈ List.ofFn v, z = Split.seamBits j := by
          intro good
          exact ne (funext fun i => good (v i) (List.mem_ofFn.mpr ⟨i,rfl⟩))
        rw [outputDensity_eq _ _ _ _ _ _ herm enc radius,ite_eq_right (fun h => bad h.1)]
      · simp
    let k := mask m ⬝ᵥ correction (oldWord e)
    have tags : univ.filter (fun j : (Split.protocol m).Index =>
        parity (Split.seamBits j) (correction (oldWord e)) = b) =
        univ.filter (fun j : (Split.protocol m).Index => (∑ i, Split.seamBits j i) = b + k) := by
      apply filter_congr
      intro j _
      change (∑ i, Split.seamBits j i) + k = b ↔ (∑ i, Split.seamBits j i) = b + k
      constructor <;> intro h
      · rw [← h,add_assoc,F2.add_self,add_zero]
      · rw [h,add_assoc,F2.add_self,add_zero]
    calc
      _ = ∑ _j ∈ univ.filter (fun j : (Split.protocol m).Index =>
          parity (Split.seamBits j) (correction (oldWord e)) = b), c • D :=
        sum_congr rfl fun j h => term j (mem_filter.mp h).2
      _ = _ := by
        rw [sum_const,tags,Split.count_records,← Nat.cast_smul_eq_nsmul ℂ,smul_smul]
        simp [c,D,P,← mul_assoc]
  · intro w _ ne
    apply sum_eq_zero
    intro j _
    apply sum_eq_zero
    intro v _
    rw [outputDensity_eq _ _ _ _ _ _ herm enc radius,ite_eq_right (fun h => ne h.2)]
  · simp

end LatticeSurgery.Seam.Early
