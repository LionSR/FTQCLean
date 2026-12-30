/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.Quantum.Code.Subsystem.DecodeUnitary

/-!
# A single encoding unitary whose adjoint corrects the errors

Fix the gauge embedding used for initialization. For any finite family of errors
containing the identity and satisfying the subsystem Gram condition, we can choose
a unitary encoder whose inverse corrects the whole family. The physical dimension
must be a multiple of the logical dimension. The decoder uses no extra ancilla.
-/

open Matrix
open scoped Kronecker

namespace Reliability

variable {X A G H T : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
  [Nonempty A] [Finite G] [DecidableEq G] [Fintype H] [DecidableEq H]

/-- The images M(t) of an isometric code under the errors admit a common
factorization through a unitary U. The image with index z is the original code.
Any specified gauge embedding j can be used there. -/
theorem Decode.unitary [Finite T] (M : T → Matrix X (A × G) ℂ)
    (j : G ↪ H) (z : T) (hc : Fintype.card X = Fintype.card (A × H))
    (hz : (M z)ᴴ * M z = 1)
    (hg : ∀ t u, ∃ K : Matrix G G ℂ, (M t)ᴴ * M u = (1 : Matrix A A ℂ) ⊗ₖ K) :
    ∃ U : Matrix X (A × H) ℂ, U.IsUnitaryBetween ∧
      M z = U * ((1 : Matrix A A ℂ) ⊗ₖ basisInclusion j) ∧
      ∀ t, ∃ L : Matrix H G ℂ, Uᴴ * M t = (1 : Matrix A A ℂ) ⊗ₖ L := by
  classical
  choose K hK using hg
  let V : Matrix X (A × T × G) ℂ :=
    Matrix.of fun x i ↦ M i.2.1 x (i.1, i.2.2)
  let D : Matrix (T × G) (T × G) ℂ :=
    Matrix.of fun i l ↦ K i.1 l.1 i.2 l.2
  have hV : Vᴴ * V = (1 : Matrix A A ℂ) ⊗ₖ D := by
    ext ⟨a, t, g⟩ ⟨b, u, f⟩
    change ((M t)ᴴ * M u) (a, g) (b, f) = _
    rw [hK, kronecker_apply, kronecker_apply]
    rfl
  obtain ⟨B, hB⟩ := Decode.split_gram V D hc hV
  let B₀ := B.submatrix id (fun i ↦ (z, i))
  have hB₀ : B₀ᴴ * B₀ = 1 := by
    let a := Classical.arbitrary A
    ext i l
    have hv := congrArg (fun Q : Matrix (A × G) (A × G) ℂ ↦ Q (a, i) (a, l))
      ((hK z z).symm.trans hz)
    change (Bᴴ * B) (z, i) (z, l) = _
    rw [hB]
    simpa [D, Matrix.one_apply] using hv
  obtain ⟨S, hS, hS₀⟩ := Decode.transport (basisInclusion j) B₀ rfl
    ((show (basisInclusion j)ᴴ * basisInclusion j = 1 from
      basisInclusion_isIsometry j).trans hB₀.symm)
  let L := S * B
  have hL : Lᴴ * L = D := by
    have hs : Sᴴ * S = 1 := hS.1
    unfold L
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Sᴴ, hs, Matrix.one_mul, hB]
  let R := (1 : Matrix A A ℂ) ⊗ₖ L
  have hR : Rᴴ * R = Vᴴ * V := by
    unfold R
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, Matrix.conjTranspose_one,
      Matrix.one_mul, hL, hV]
  obtain ⟨U, hU, hUV⟩ := Decode.transport V R hc hR.symm
  have hU₀ : Uᴴ * U = 1 := hU.1
  have hUt (t : T) : Uᴴ * M t =
      (1 : Matrix A A ℂ) ⊗ₖ L.submatrix id (fun i ↦ (t, i)) := by
    ext ⟨a, g⟩ ⟨b, f⟩
    change (Uᴴ * V) (a, g) (b, t, f) = _
    rw [hUV, ← Matrix.mul_assoc, hU₀, Matrix.one_mul]
    rfl
  refine ⟨U, hU, ?_, fun t ↦ ⟨_, hUt t⟩⟩
  have hu : U * Uᴴ = 1 := hU.2
  have hL₀ : L.submatrix id (fun i ↦ (z, i)) = basisInclusion j := by
    rw [hS₀]
    rfl
  rw [← hL₀, ← hUt, ← Matrix.mul_assoc, hu, Matrix.one_mul]


variable {ι : Type} [Fintype ι] [DecidableEq ι] {d t : ℕ}

/-- The very same unitary that encodes on the subspace prescribed by j
can be run backwards to correct the span of all t-site errors. -/
theorem SubsystemDistance.inverse {W : Matrix (ι → F2) (A × G) ℂ}
    (h : SubsystemDistance W d) (ht : 2 * t < d) (j : G ↪ H)
    (hc : Fintype.card (ι → F2) = Fintype.card (A × H)) :
    ∃ U : Matrix (ι → F2) (A × H) ℂ, U.IsUnitaryBetween ∧
      W = U * ((1 : Matrix A A ℂ) ⊗ₖ basisInclusion j) ∧
      ∀ E ∈ siteErrors (fun _ : ι ↦ F2) t, ∃ L : Matrix H G ℂ,
        Uᴴ * E * W = (1 : Matrix A A ℂ) ⊗ₖ L := by
  classical
  let T := {P : Pauli ι // P.weight ≤ t}
  let z : T := ⟨1, by simp⟩
  let M : T → Matrix (ι → F2) (A × G) ℂ := fun P ↦ P.val.toMatrix * W
  have hz : M z = W := by simp [z, M]
  have hg (P Q : T) : ∃ K : Matrix G G ℂ,
      (M P)ᴴ * M Q = (1 : Matrix A A ℂ) ⊗ₖ K :=
    h.gram P.val Q.val ((Nat.add_le_add P.property Q.property).trans_lt (by omega))
  obtain ⟨U, hU, hW, hM⟩ := Decode.unitary M j z hc (by rw [hz]; exact h.1) hg
  rw [hz] at hW
  refine ⟨U, hU, hW, fun _ he ↦ rectangular_siteErrors U W ?_ he⟩
  intro P hp
  rw [Matrix.mul_assoc]
  exact hM ⟨P, hp⟩

end Reliability
