/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.Conditions
import FTQCLean.FT.ExRec.HilbertCorrect

/-!
# From branchwise error correction to the channel conditions (EC-A) and (EC-B)

Gottesman's conditions ECRP and ECCP for an error-correction gadget are stated *branchwise*: for
one Kraus operator `op` of the noisy gadget, `Gadget.IsFTECH F z t op s` says that `op` maps
every state into the space of states with at most `s` errors, and that after the ideal decoder
`op` acts on the inputs with at most `r` errors as the logical identity tensored with an
operator on the syndrome register (`Gadget.IdealDecodeCorrect`). Trivedi's conditions (EC-A) and
(EC-B) (`FT.IsFTEC`) are stated for the *channel* of the gadget: decoding the output of the
channel equals decoding the input.

The two are related by trace preservation. If every Kraus operator of a trace-preserving family
satisfies the branchwise ECCP, the syndrome operators `A_c` of the branches form a family with
`∑ A_c† A_c = P† P` on the filtered syndromes (`Gadget.exists_starKraus_of_starCorrect`), so the
cross terms of the decoded channel cancel after the trace over the syndrome register, and the
decoded channel output equals the decoded input.

## Main statements

* `FT.decodeOut_eq_partialTraceRight`: the decoded output of a Kraus family on `u v†` is the
  partial trace over the syndrome register of the \*-decoded output.
* `FT.isFTEC_of_isFTECH`: a gadget of error correction on one block of a stabilizer code whose
  Kraus families are trace preserving and whose Kraus operators satisfy the Hilbert ECRP and
  ECCP satisfies (EC-A) and (EC-B).

Source: R. Trivedi, NAT3045 (2026), Part 3, §1.2 and §2.2; D. Gottesman, *Surviving as a Quantum
Computer in a Classical World* (draft of 31 March 2026), Definitions 10.17–10.18.
-/

open Matrix Finset

namespace FT

variable {ι lam κ B : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  [Fintype κ] [DecidableEq κ] [Fintype B] {S : StabCode ι}

/-- Conjugating `u v†` by `A` gives `(A u) (A v)†`. -/
theorem mul_vecMulVec_mul_conjTranspose {X Y : Type*} [Fintype X] (A : Matrix Y X ℂ)
    (u v : X → ℂ) :
    A * vecMulVec u (star v) * Aᴴ = vecMulVec (A *ᵥ u) (star (A *ᵥ v)) := by
  ext a b
  simp only [Matrix.mul_apply, vecMulVec_apply, conjTranspose_apply, mulVec, dotProduct,
    Pi.star_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

/-- **The decoded output as a partial trace.** For a Kraus family `W` on one block of a
stabilizer code, the decoded output on `u v†` is the partial trace over the syndrome register of
the \*-decoded output `(F.embed z)† W_c ℓ ρ ℓ† W_c† (F.embed z)`, for any `ℓ` and `ρ` with
`ℓ ρ ℓ† = u v†`. -/
theorem decodeOut_eq_partialTraceRight (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState)
    {Z : Type*} [Fintype Z] (W : B → Matrix (ι → F2) (ι → F2) ℂ) (ℓ : Matrix (ι → F2) Z ℂ)
    (ρ : Matrix Z Z ℂ) (u v : (ι → F2) → ℂ) (h : ℓ * ρ * ℓᴴ = vecMulVec u (star v)) :
    decodeOut (F.decodeKraus z) W u v =
      partialTraceRight (∑ c, ((F.embed z)ᴴ * W c * ℓ) * ρ * ((F.embed z)ᴴ * W c * ℓ)ᴴ) := by
  have hc : ∀ c, ((F.embed z)ᴴ * W c * ℓ) * ρ * ((F.embed z)ᴴ * W c * ℓ)ᴴ =
      vecMulVec (((F.embed z)ᴴ * W c) *ᵥ u) (star (((F.embed z)ᴴ * W c) *ᵥ v)) := by
    intro c
    rw [← mul_vecMulVec_mul_conjTranspose, ← h]
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  simp only [hc]
  ext y y'
  simp only [decodeOut, partialTraceRight_apply, Matrix.sum_apply, vecMulVec_apply,
    Pi.star_apply]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun c _ => ?_
  have hrow : ∀ (w : (ι → F2) → ℂ) y, (((F.embed z)ᴴ * W c) *ᵥ w) (y, s) =
      (F.decodeKraus z s *ᵥ (W c *ᵥ w)) y := by
    intro w y
    rw [mulVec_mulVec, F.decodeKraus_eq_submatrix z]
    simp only [mulVec, dotProduct, Matrix.mul_apply, submatrix_apply, id_eq]
  rw [hrow, hrow]

/-- The projector onto the states with at most `r` errors, conjugating `u v†` with `u` and `v`
of at most `r` errors, gives `u v†` back. -/
theorem projMatrix_mul_vecMulVec (r : ℕ) {u v : (ι → F2) → ℂ} (hu : u ∈ S.errorSpace r)
    (hv : v ∈ S.errorSpace r) :
    (S.errorSpace r).projMatrix * vecMulVec u (star v) * ((S.errorSpace r).projMatrix)ᴴ =
      vecMulVec u (star v) := by
  rw [mul_vecMulVec_mul_conjTranspose, (S.errorSpace r).projMatrix_mulVec_of_mem hu,
    (S.errorSpace r).projMatrix_mulVec_of_mem hv]

/-- **Branchwise error correction gives (EC-A) and (EC-B)** (Trivedi, NAT3045 (2026), Part 3,
§1.2 and §2.2; Gottesman, Definitions 10.17–10.18). Let `E` be a gadget of error correction on
one block of a stabilizer code with frame `F`, whose Kraus families are trace preserving and
whose Kraus operators with `σ ()` faults satisfy the Hilbert ECRP and ECCP
(`Gadget.IsFTECH F z t`). Then `E` satisfies (EC-A) and (EC-B) for the register
`F.codeReg z`: the branchwise conditions, stated for each Kraus operator up to a transition of
the syndrome register, become the channel equality of the decoded output and the decoded
input. -/
theorem isFTEC_of_isFTECH (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState) {t : ℕ}
    {E : Gadget (Unit → ℕ) (ι → F2) (ι → F2) B}
    (hbr : ∀ σ, ∀ W ∈ E σ, ∀ c, Gadget.IsFTECH F z t (W c) (σ ()))
    (hTP : ∀ σ, ∀ W ∈ E σ, ∑ c, (W c)ᴴ * W c = 1) : IsFTEC t (F.codeReg z) E where
  prop σ hσ W hW c v := (hbr σ W hW c).ecrp (hσ ()) v
  correct σ r hrσ W hW u hu v hv := by
    have hu' : u ∈ S.errorSpace (r ()) := hu
    have hv' : v ∈ S.errorSpace (r ()) := hv
    set P := (S.errorSpace (r ())).projMatrix
    have hℓ := projMatrix_mul_vecMulVec (r ()) hu' hv'
    have hW1 : decodeOut (F.codeReg z).dec W u v = _ :=
      decodeOut_eq_partialTraceRight F z W P (vecMulVec u (star v)) u v hℓ
    have hid : decodeOut (F.codeReg z).dec (idK (ι → F2)) u v = _ :=
      decodeOut_eq_partialTraceRight F z (idK (ι → F2)) P (vecMulVec u (star v)) u v hℓ
    rw [hW1, hid]
    have key := HilbertExRec.partialTraceRight_eq_of_starCorrect
      (Gadget.starDecode_conjTranspose_mul F z) (Gadget.starDecode_mul_conjTranspose F z)
      (Gadget.starDecode_conjTranspose_mul F z) (G := 1) (by simp)
      (Pauli.isHermitian_syndromeFilter F.gen (r ())) W (hTP σ W hW) (fun c => ?_)
      (fun _ : Unit => P) (fun _ => Gadget.filter_mul_starDecode_of_forall_mem F z
        fun ψ => (S.errorSpace (r ())).projMatrix_mulVec_mem ψ) (vecMulVec u (star v))
    · simp only [Finset.univ_unique, Finset.sum_singleton, Matrix.one_mul,
        Matrix.mul_one, conjTranspose_one] at key
      simpa [idK] using key
    · have hc := (hbr σ W hW c).eccp (r ()) (by have := hrσ (); omega)
      rw [Gadget.idealDecodeCorrect_iff_starCorrect] at hc
      rwa [conjTranspose_conjTranspose]

end FT
