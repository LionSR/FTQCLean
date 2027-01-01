/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Transversal.CSSGates
import FTQCLean.Machine.AtomArray
import FTQCLean.Quantum.Code.Overlap.SpreadOverlap

/-!
# Rydberg pulse depth and code overlap

Count global matching CZ pulses, allowing a different valid configuration
at each pulse and arbitrary single-qubit unitaries for free. Site labels
follow the atoms. No bound on the time or distance of rearrangement is used.

A preparation on the code register from a product input has exponentially
small squared overlap with a commuting-projector code once the number of
logical qubits is large compared with the squared conflict neighborhood.
The result allows non-Clifford rotations. It concerns unitary preparations
on this register, without measurement or fresh ancillas.
-/

open Finset Matrix Module

namespace AtomArray

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Any product of local rotations preserves operator weight in both directions. -/
theorem spread_transversal1 {W : ι → Matrix F2 F2 ℂ}
    (hW : ∀ i, W i ∈ unitaryGroup F2 ℂ) : QCode.Spread (FT.transversal1 W) 1 1 where
  unitary := FT.transversal1_mem_unitaryGroup hW
  forward E := by rw [FT.opWeight_conj_transversal1 hW, one_mul]
  backward E := by
    have hW' : ∀ i, (W i)ᴴ ∈ unitaryGroup F2 ℂ := fun i => Unitary.star_mem (hW i)
    have he := FT.opWeight_conj_transversal1 hW' E
    rw [show FT.transversal1 (fun i => (W i)ᴴ) = (FT.transversal1 W)ᴴ by
      rw [FT.transversal1, FT.transversal1, piKron_conjTranspose],
      conjTranspose_conjTranspose] at he
    rw [he, one_mul]

/-- Both the forward and backward cones double at most once per matching pulse. -/
theorem RydbergConfig.spread (cfg : RydbergConfig ι) : QCode.Spread cfg.toMatrix 2 2 where
  unitary := cfg.toMatrix_mem_unitaryGroup
  forward := cfg.opWeight_conj_le_two_mul
  backward E := by simpa only [cfg.toMatrix_conjTranspose] using cfg.opWeight_conj_le_two_mul E

/-- Unitaries realizable with exactly `h` matching pulses and any number of
product layers. A product layer before the first pulse allows arbitrary
product-state inputs. -/
inductive Preparation : ℕ → Matrix (ι → F2) (ι → F2) ℂ → Prop
  | init : Preparation 0 1
  | localLayer {h U} (p : Preparation h U) {W : ι → Matrix F2 F2 ℂ}
      (hW : ∀ i, W i ∈ unitaryGroup F2 ℂ) : Preparation h (FT.transversal1 W * U)
  | pulse {h U} (p : Preparation h U) (cfg : RydbergConfig ι) :
      Preparation (h + 1) (cfg.toMatrix * U)

variable {U : Matrix (ι → F2) (ι → F2) ℂ} {h : ℕ}

/-- Operator spread is at most `2^h`, even for unrestricted rearrangements. -/
theorem Preparation.spread (p : Preparation h U) : QCode.Spread U (2 ^ h) (2 ^ h) := by
  induction p with
  | init => simpa using (QCode.Spread.one (ι := ι) (X := F2))
  | localLayer _ hW ih => simpa using (spread_transversal1 hW).mul ih
  | pulse _ cfg ih =>
    simpa only [pow_succ, Nat.mul_comm 2] using cfg.spread.mul ih

/-- **Strong converse for unitary Rydberg preparation.** For pulse depth `h`,
check weight `w`, degree `δ` and distance greater than `2^h`, the squared
overlap with the entire code is at most `(dim Q)^(-1/(4 D²))`, where
`D = 1 + 2^h δ (2^h w - 1)`. -/
theorem Preparation.finrank_mul_prepared_pow_le (p : Preparation h U)
    {κ : Type*} [Fintype κ] {C : κ → Matrix (ι → F2) (ι → F2) ℂ}
    {Q : QCode (ι → F2)} (hQ : Q.CheckedBy C) (A : κ → Finset ι)
    (hs : ∀ a, (C a).IsSupportedOn (A a)) {w δ : ℕ} (hw : ∀ a, (A a).card ≤ w)
    (hδ : ∀ i, #{a | i ∈ A a} ≤ δ)
    (hd : QCode.DistGE (X := fun _ => F2) Q (2 ^ h + 1)) (x : ι → F2) :
    let D := 1 + 2 ^ h * δ * (2 ^ h * w - 1)
    (finrank ℂ Q : ℝ) * (‖toEuclideanLin Q.projMatrix (QCode.prepared U x)‖ ^ 2) ^
      (4 * D * D) ≤ 1 := by
  simpa only [Nat.mul_one] using hQ.finrank_mul_prepared_pow_le A hs hw hδ p.spread hd
    (b := 1) Nat.one_pos (by exact le_rfl) x

end AtomArray
