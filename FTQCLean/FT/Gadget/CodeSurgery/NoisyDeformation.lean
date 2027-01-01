/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.LatticeSurgery.PatchRotation.AllL

/-!
# Code deformation with Pauli faults, and the noisy patch rotation for every patch size

`FTQCLean.FT.Gadget.CodeSurgery.CodeDeformation` models a code deformation (lattice surgery, patch
rotation) as rounds of ideal projective measurements, and
`FTQCLean.FT.Surface.LatticeSurgery.PatchRotation.AllL` certifies the patch rotation of Fig. 17.24
for every `L ≥ 2` (`rotation_allL`), noiselessly. This file adds Pauli faults between the rounds.

## Main results

* `CodeDeformation.op_true_mul_op_false`, `op_mul_proj_shift`, `pauliErr_mul_branch`: a Pauli
  error moves through a round of measurements by shifting each outcome by its syndrome.
* `CodeDeformation.noisyBranch`: a protocol with the error `X^{x i} Z^{z i}` before round `i`;
  **`noisyBranch_push`**: it is a unit-modulus scalar times the accumulated error after the
  ideal protocol with the outcomes shifted by the syndromes of the accumulated errors
  (`shiftOuts`).
* **`CodeDeformation.noisy_law`**: for a certified protocol, if the total residual (errors plus
  a final Pauli correction) is a product of generators of the final stage, the noisy run acts on
  every state of the initial stage as a scalar times the ideal protocol with shifted outcomes.
* **`PatchRotation.noisy_rotation_allL`**: hence the patch rotation with Pauli faults, for every
  `L ≥ 2`: if the residual is a stabilizer of the final stage, every branch maps the data patch
  into the rotated code and carries its logical operators to those of the rotated patch, up to
  the frame signs of the shifted outcomes. `noisy_rotation_allL_trivial_residual`: the
  hypothesis holds without faults.

## Restrictions

The decoders are not composed with this law: that the spacetime decoders of the sixteen
transition problems (`PatchRotation.RegionCode.rotation_transitions_distGE`,
`FTQCLean.FT.Gadget.CodeSurgery.RotationTransitions`) produce, unless they fail, a correction with
stabilizer residual and the frame of the shifted outcomes is not proved, so the rotation is not yet
a witnessed `SurfaceComputation.Step`. Measurement flips enter only through the outcome words
(the Kraus operators are indexed by the true outcomes).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.3.3–§17.3.4, Fig. 17.24.
-/

open Finset Matrix

namespace CodeDeformation

variable {n : ℕ}

/-! ### Pauli errors through projective measurements -/

theorem op_true_mul_op_false (u v : Fin n → F2) :
    op true u * op false v = F2.sign ℂ (u ⬝ᵥ v) • (op false v * op true u) := by
  ext x y
  simp only [op, pauli, Matrix.mul_apply, toMatrix_ofX_apply, toMatrix_ofZ_apply,
    Matrix.smul_apply, smul_eq_mul, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_eq_single y, Finset.sum_eq_single x]
  · by_cases h : x = y + u
    · subst h
      simp only [↓reduceIte]
      rw [dotProduct_add, F2.sign_add, dotProduct_comm u v]
      have hs := F2.sign_mul_self (R := ℂ) (v ⬝ᵥ u)
      linear_combination (-(F2.sign ℂ (v ⬝ᵥ y))) * hs
    · simp [h]
  · intro w _ hw
    simp [Ne.symm hw]
  · simp
  · intro w _ hw
    simp [hw]
  · simp

/-- The outcome shift of a measurement of `op t v` caused by the operator `op s u`. -/
def opFlip (s : Bool) (u : Fin n → F2) (t : Bool) (v : Fin n → F2) : F2 :=
  if s = t then 0 else u ⬝ᵥ v

/-- **A Pauli operator moves through a projector by shifting its outcome.** -/
theorem op_mul_proj_shift (s : Bool) (u : Fin n → F2) (t : Bool) (v : Fin n → F2) (c : F2) :
    op s u * proj t v c = proj t v (c + opFlip s u t v) * op s u := by
  have hc : op s u * op t v = F2.sign ℂ (opFlip s u t v) • (op t v * op s u) := by
    unfold opFlip
    split_ifs with h
    · subst h
      rw [F2.sign_zero, one_smul, ← op_add, ← op_add, add_comm]
    · cases s <;> cases t
      · exact absurd rfl h
      · rw [op_true_mul_op_false v u, smul_smul, dotProduct_comm v u, F2.sign_mul_self, one_smul]
      · exact op_true_mul_op_false u v
      · exact absurd rfl h
  simp only [proj, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_one, Matrix.one_mul, hc, smul_smul, F2.sign_add]

/-- A Pauli error `X^a Z^b`. -/
noncomputable def pauliErr (a b : Fin n → F2) : Matrix (Fin n → F2) (Fin n → F2) ℂ :=
  op true a * op false b

theorem pauliErr_zero : pauliErr (0 : Fin n → F2) 0 = 1 := by simp [pauliErr]

/-- The outcome shift of the `j`-th operator of a round of type `t` caused by `X^a Z^b`. -/
def roundSyn (t : Bool) (M : List (Fin n → F2)) (a b : Fin n → F2) (j : ℕ) : F2 :=
  (if t then b else a) ⬝ᵥ M.getD j 0

theorem pauliErr_mul_proj (a b : Fin n → F2) (t : Bool) (v : Fin n → F2) (c : F2) :
    pauliErr a b * proj t v c = proj t v (c + (if t then b else a) ⬝ᵥ v) * pauliErr a b := by
  rw [pauliErr, Matrix.mul_assoc, op_mul_proj_shift, ← Matrix.mul_assoc, op_mul_proj_shift,
    Matrix.mul_assoc, add_assoc]
  congr 3
  cases t <;> simp [opFlip]

/-- **A Pauli error moves through a round by shifting its outcomes by its syndrome.** -/
theorem pauliErr_mul_branch (a b : Fin n → F2) (t : Bool) :
    ∀ (M : List (Fin n → F2)) (o : ℕ → F2),
      pauliErr a b * branch t M o = branch t M (fun j => o j + roundSyn t M a b j) * pauliErr a b
  | [], o => by simp [branch]
  | v :: vs, o => by
    simp only [branch]
    rw [← Matrix.mul_assoc, pauliErr_mul_branch a b t vs, Matrix.mul_assoc, pauliErr_mul_proj,
      ← Matrix.mul_assoc]
    congr 2

theorem branch_mul_pauliErr (a b : Fin n → F2) (t : Bool) (M : List (Fin n → F2))
    (o : ℕ → F2) :
    branch t M o * pauliErr a b =
      pauliErr a b * branch t M (fun j => o j + roundSyn t M a b j) := by
  rw [pauliErr_mul_branch]
  congr 2
  funext j
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

theorem pauliErr_mul_pauliErr (a b a' b' : Fin n → F2) :
    pauliErr a b * pauliErr a' b' = F2.sign ℂ (a' ⬝ᵥ b) • pauliErr (a + a') (b + b') := by
  rw [pauliErr, pauliErr, pauliErr, Matrix.mul_assoc, ← Matrix.mul_assoc (op false b),
    show op false b * op true a' = F2.sign ℂ (a' ⬝ᵥ b) • (op true a' * op false b) by
      rw [op_true_mul_op_false, smul_smul, F2.sign_mul_self, one_smul],
    op_add, op_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]

/-! ### Protocols with Pauli errors before every round -/

/-- **A noisy branch of a protocol**: before round `i` the Pauli error `X^{x i} Z^{z i}`, then
the round with true outcomes `o i`. -/
noncomputable def noisyBranch : Protocol n → (ℕ → ℕ → F2) → (ℕ → Fin n → F2) →
    (ℕ → Fin n → F2) → Matrix (Fin n → F2) (Fin n → F2) ℂ
  | [], _, _, _ => 1
  | (r, _, _) :: rest, o, x, z =>
    noisyBranch rest (fun i => o (i + 1)) (fun i => x (i + 1)) (fun i => z (i + 1)) *
      (r.branch (o 0) * pauliErr (x 0) (z 0))

/-- The outcomes of the ideal protocol equivalent to a noisy branch: the true outcomes of each
round shifted by the syndrome of the error accumulated before it (starting from `a0`, `b0`). -/
def shiftOuts : Protocol n → (ℕ → ℕ → F2) → (ℕ → Fin n → F2) → (ℕ → Fin n → F2) →
    (Fin n → F2) → (Fin n → F2) → ℕ → ℕ → F2
  | [], o, _, _, _, _ => o
  | (r, _, _) :: rest, o, x, z, a0, b0 => fun i =>
    if i = 0 then fun j => o 0 j + roundSyn r.typ r.meas (a0 + x 0) (b0 + z 0) j
    else shiftOuts rest (fun i => o (i + 1)) (fun i => x (i + 1)) (fun i => z (i + 1))
      (a0 + x 0) (b0 + z 0) (i - 1)

/-- The accumulated error after a protocol, starting from `a0`. -/
def accErr : Protocol n → (ℕ → Fin n → F2) → (Fin n → F2) → Fin n → F2
  | [], _, a0 => a0
  | _ :: rest, x, a0 => accErr rest (fun i => x (i + 1)) (a0 + x 0)

/-- **All errors commute to the end.** A noisy branch, applied after an initial error
`X^{a0} Z^{b0}`, is a (nonzero, unit-modulus) scalar times the accumulated error after the
ideal protocol with shifted outcomes. -/
theorem noisyBranch_push : ∀ (P : Protocol n) (o : ℕ → ℕ → F2) (x z : ℕ → Fin n → F2)
    (a0 b0 : Fin n → F2), ∃ κ : ℂ, κ * star κ = 1 ∧
      noisyBranch P o x z * pauliErr a0 b0 =
        κ • (pauliErr (accErr P x a0) (accErr P z b0) * protoBranch P (shiftOuts P o x z a0 b0))
  | [], o, x, z, a0, b0 => ⟨1, by simp, by simp [noisyBranch, accErr, protoBranch]⟩
  | (r, s', k) :: rest, o, x, z, a0, b0 => by
    obtain ⟨κ, hκ, h⟩ := noisyBranch_push rest (fun i => o (i + 1)) (fun i => x (i + 1))
      (fun i => z (i + 1)) (a0 + x 0) (b0 + z 0)
    refine ⟨F2.sign ℂ (a0 ⬝ᵥ z 0) * κ, ?_, ?_⟩
    · rw [star_mul, F2.star_sign]
      have hs := F2.sign_mul_self (R := ℂ) (a0 ⬝ᵥ z 0)
      linear_combination (κ * star κ) * hs + hκ
    · have hshift : (fun i => shiftOuts ((r, s', k) :: rest) o x z a0 b0 (i + 1)) =
          shiftOuts rest (fun i => o (i + 1)) (fun i => x (i + 1)) (fun i => z (i + 1))
            (a0 + x 0) (b0 + z 0) := by
        funext i
        simp [shiftOuts]
      have h0 : shiftOuts ((r, s', k) :: rest) o x z a0 b0 0 =
          fun j => o 0 j + roundSyn r.typ r.meas (a0 + x 0) (b0 + z 0) j := by
        simp [shiftOuts]
      have hB : protoBranch ((r, s', k) :: rest) (shiftOuts ((r, s', k) :: rest) o x z a0 b0) =
          protoBranch rest (shiftOuts rest (fun i => o (i + 1)) (fun i => x (i + 1))
            (fun i => z (i + 1)) (a0 + x 0) (b0 + z 0)) *
            r.branch (fun j => o 0 j + roundSyn r.typ r.meas (a0 + x 0) (b0 + z 0) j) := by
        rw [protoBranch, hshift, h0]
      have e1 : pauliErr (x 0) (z 0) * pauliErr a0 b0 =
          F2.sign ℂ (a0 ⬝ᵥ z 0) • pauliErr (a0 + x 0) (b0 + z 0) := by
        rw [pauliErr_mul_pauliErr, add_comm (x 0), add_comm (z 0)]
      rw [hB, noisyBranch, Matrix.mul_assoc, Matrix.mul_assoc, e1, Matrix.mul_smul,
        show r.branch (o 0) = branch r.typ r.meas (o 0) from rfl, branch_mul_pauliErr,
        Matrix.mul_smul, ← Matrix.mul_assoc, h]
      simp only [accErr, Matrix.smul_mul, smul_smul, Matrix.mul_assoc, Round.branch]

/-- **The law of a noisy certified protocol.** Let `X^{x i} Z^{z i}` be the error before round
`i` and `X^{xf} Z^{zf}` a final Pauli operator (an error after the last round, or a correction
computed from the record). If the total `X` and `Z` residuals are products of generators of the
final stage, then on the states of the initial stage with signs `σ` the noisy run is a scalar
times the **ideal** protocol with the shifted outcomes `shiftOuts P o x z 0 0`. -/
theorem noisy_law {s : Stage n} {P : Protocol n} (hP : ProtocolOK s P) (σ : Bool → ℕ → F2)
    (o : ℕ → ℕ → F2) (x z : ℕ → Fin n → F2) (xf zf : Fin n → F2) {cx cz : ℕ}
    (hx : xf + accErr P x 0 = selVec ((finalStage s P).gens true) cx)
    (hz : zf + accErr P z 0 = selVec ((finalStage s P).gens false) cz) :
    ∃ κ : ℂ, ∀ ψ : (Fin n → F2) → ℂ, InStage s σ ψ →
      (pauliErr xf zf * noisyBranch P o x z) *ᵥ ψ =
        κ • (protoBranch P (shiftOuts P o x z 0 0) *ᵥ ψ) := by
  obtain ⟨σ', ε, hsound⟩ := protocol_sound s P hP σ (shiftOuts P o x z 0 0)
  obtain ⟨κ, -, hpush⟩ := noisyBranch_push P o x z 0 0
  refine ⟨κ * F2.sign ℂ (accErr P x 0 ⬝ᵥ zf) *
      F2.sign ℂ (selOut ((finalStage s P).gens true).length (σ' true) cx) *
      F2.sign ℂ (selOut ((finalStage s P).gens false).length (σ' false) cz), fun ψ hψ => ?_⟩
  have hN : noisyBranch P o x z = noisyBranch P o x z * pauliErr 0 0 := by
    rw [pauliErr_zero, mul_one]
  have hfin := (hsound ψ hψ).1
  rw [hN, hpush, Matrix.mul_smul, ← Matrix.mul_assoc, pauliErr_mul_pauliErr, hx, hz,
    Matrix.smul_mul, smul_smul, Matrix.smul_mulVec, pauliErr, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, (hfin false).selVec, Matrix.mulVec_smul,
    (hfin true).selVec,
    smul_smul, smul_smul]
  congr 1
  rw [dotProduct_comm]
  ring

end CodeDeformation

/-! ### The noisy patch rotation -/

namespace PatchRotation

open CodeDeformation

variable {L : ℕ}

/-- **The patch rotation with Pauli faults, for every patch size `L ≥ 2`** (Fig. 17.24). Let
the rotation (thirteen rounds of `rotRounds L`) suffer the Pauli error `X^{x i} Z^{z i}` before
round `i`, with true outcomes `o i`, followed by a final Pauli operator `X^{xf} Z^{zf}` (a last
error or the decoders' correction). If the total residual is a stabilizer of the final stage
(a product of its generators), then on every state of the data patch (with any signs `σ` of
the initial stage) the noisy run is a scalar multiple of the ideal rotation for the shifted
outcomes `o'`: on every branch the output lies in the rotated code with signs `σ'`, and the
logical operators of the rotated patch act on it as those of the data patch on the input, up to
the frame signs `ε` of `o'` (`rotation_allL`). -/
theorem noisy_rotation_allL (hL : 2 ≤ L) (σ : Bool → ℕ → F2) (o : ℕ → ℕ → F2)
    (x z : ℕ → Fin (N L) → F2) (xf zf : Fin (N L) → F2) {cx cz : ℕ}
    (hx : xf + accErr (rotProto L) x 0 = selVec ((stageRot L).gens true) cx)
    (hz : zf + accErr (rotProto L) z 0 = selVec ((stageRot L).gens false) cz) :
    ∃ (κ : ℂ) (σ' : Bool → ℕ → F2) (ε : Bool → F2), ∀ ψ : (Fin (N L) → F2) → ℂ,
      InStage (stageD L) σ ψ →
        (pauliErr xf zf * noisyBranch (rotProto L) o x z) *ᵥ ψ =
            κ • (rotBranchL L (shiftOuts (rotProto L) o x z 0 0) *ᵥ ψ) ∧
          InStage (stageRot L) σ' (rotBranchL L (shiftOuts (rotProto L) o x z 0 0) *ᵥ ψ) ∧
          op true (vec L (listR (xBarRot L))) *ᵥ
              (rotBranchL L (shiftOuts (rotProto L) o x z 0 0) *ᵥ ψ) =
            F2.sign ℂ (ε true) • (rotBranchL L (shiftOuts (rotProto L) o x z 0 0) *ᵥ
              (op true (vec L (listR (xBarD L))) *ᵥ ψ)) ∧
          op false (vec L (listR (zBarRot L))) *ᵥ
              (rotBranchL L (shiftOuts (rotProto L) o x z 0 0) *ᵥ ψ) =
            F2.sign ℂ (ε false) • (rotBranchL L (shiftOuts (rotProto L) o x z 0 0) *ᵥ
              (op false (vec L (listR (zBarD L))) *ᵥ ψ)) := by
  have hP : ProtocolOK (stageD L) (rotProto L) :=
    protocolOK_spanProtocol _ _ (spanOK_rotRounds hL)
  have hfin : finalStage (stageD L) (rotProto L) = stageRot L := by
    rw [rotProto, finalStage_spanProtocol, lastStage_rotRounds]
  obtain ⟨κ, hκ⟩ := noisy_law hP σ o x z xf zf (cx := cx) (cz := cz) (by rw [hfin]; exact hx)
    (by rw [hfin]; exact hz)
  obtain ⟨σ', ε, hrot⟩ := rotation_allL hL σ (shiftOuts (rotProto L) o x z 0 0)
  exact ⟨κ, σ', ε, fun ψ hψ => ⟨hκ ψ hψ, hrot ψ hψ⟩⟩

/-- The hypotheses of `noisy_rotation_allL` are satisfiable: with no faults the residual is
`0`, the empty product of generators. -/
theorem noisy_rotation_allL_trivial_residual :
    (0 : Fin (N L) → F2) + accErr (rotProto L) (fun _ => 0) 0 =
      selVec ((stageRot L).gens true) 0 := by
  have h : ∀ (P : Protocol (N L)), accErr P (fun _ => 0) 0 = 0 := by
    intro P
    induction P with
    | nil => rfl
    | cons r rest ih => simpa [accErr] using ih
  rw [h, add_zero]
  generalize (stageRot L).gens true = G
  induction G with
  | nil => rfl
  | cons v vs ih => simpa [selVec] using ih

end PatchRotation
