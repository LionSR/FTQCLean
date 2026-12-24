/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceUniversal.RealRegister

/-!
# The resets to `|0̄⟩` and `|+̄⟩` as gadgets

The reset of a patch of the library (`prepZeroStep`, `prepPlusStep` with minimum-weight
decoders: a destructive `Z` readout of the patch and the delivery of a noisily prepared patch)
is put on an explicit sample space: the faulty slots are the qubits of the readout and the
slots of the two histories of the preparation, and the records are enumerated by a
`PrepRecords`. The library does not normalize the delivered state, so the operators over the
records are complete only up to a constant factor (`PrepRecords.exists_isComplete`). On the
register of patches the step gives the gadgets of the resets `prep x zero` and `prep x plus`
of a lattice-surgery program, with a spare patch as spectator.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
Sections 17.3.2 and 17.3.5.
-/

open Finset Matrix

namespace SurfaceComputation

open LatticeSurgery LatticeSurgery.Seam LatticeSurgery.Seam.Time
  LatticeSurgery.Seam.Time.Detector _root_.PatchRegister SurfaceUniversal

/-- **An enumeration of the records of a reset at distance `d`**: the bits of the readout of
the old patch, and the records of the preparation of the new one (the syndromes of its rounds,
its final perfect syndromes and the word of its partner patch). -/
structure PrepRecords (d : ℕ) where
  /-- The records. -/
  Rec : Type
  /-- The records are finitely many. -/
  [fintypeRec : Fintype Rec]
  /-- Equality of records is decidable. -/
  [decEqRec : DecidableEq Rec]
  /-- The bits of the readout. -/
  y : Rec → SurfaceQubit (d - 1) → F2
  /-- The `Z` syndromes of the rounds of the preparation. -/
  o : Rec → Fin (d - 1 + 1) → Early.OldWord (d - 1)
  /-- The `X` syndromes of the rounds of the preparation. -/
  xo : Rec → Fin (d - 1 + 1) → SurfaceMergeXCheck (d - 1) → F2
  /-- The word of the final `Z` syndrome. -/
  w : Rec → Early.OldWord (d - 1)
  /-- The final `X` syndrome. -/
  wx : Rec → SurfaceMergeXCheck (d - 1) → F2
  /-- The word of the partner patch of the preparation. -/
  r : Rec → SurfaceQubit (d - 1) → F2

attribute [instance] PrepRecords.fintypeRec PrepRecords.decEqRec

/-- The fault slots of a reset at distance `d`: the qubits of the readout, the slots of the
`X` history and those of the `Z` history of the preparation. -/
abbrev PrepSlot (d : ℕ) : Type :=
  SurfaceQubit (d - 1) ⊕ MemSlot (d - 1) (d - 1) ⊕ MemZSlot (d - 1) (d - 1)

section Mass

open ZFrame
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (bitSign)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- An `X` shift preserves the squared norm. -/
theorem vecNormSq_shift_mulVec (u : ι → F2) (φ : (ι → F2) → ℂ) :
    vecNormSq (shift u *ᵥ φ) = vecNormSq φ := by
  simp only [vecNormSq, toMatrix_ofX_mulVec_apply]
  exact Fintype.sum_equiv (Equiv.addRight u) _ _ fun _ => rfl

/-- A `Z` phase preserves the squared norm. -/
theorem vecNormSq_zph_mulVec (z : ι → F2) (φ : (ι → F2) → ℂ) :
    vecNormSq (zph z *ᵥ φ) = vecNormSq φ := by
  simp only [vecNormSq, zph_eq, mulVec_diagonal, Complex.normSq_mul]
  refine sum_congr rfl fun x _ => ?_
  have h : Complex.normSq (bitSign (z ⬝ᵥ x)) = 1 := by simp [bitSign]
  rw [h, one_mul]

/-- A family of orthogonal projectors summing to the identity is a complete instrument. -/
theorem sum_vecNormSq_of_proj {V R : Type*} [Fintype V] [DecidableEq V] [Fintype R]
    (P : R → Matrix V V ℂ)
    (hH : ∀ r, (P r)ᴴ = P r) (hP : ∀ r, P r * P r = P r) (hs : ∑ r, P r = 1) (u : V → ℂ) :
    ∑ r, vecNormSq (P r *ᵥ u) = vecNormSq u := by
  apply Complex.ofReal_injective
  push_cast
  simp only [vecNormSq_eq_dotProduct, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hH, hP]
  rw [← dotProduct_sum, ← Matrix.sum_mulVec, hs, one_mulVec]

/-- An `X` shift is self-adjoint. -/
theorem conjTranspose_shift_self (u : ι → F2) : (shift u)ᴴ = shift u := by
  rw [Pauli.conjTranspose_toMatrix]
  simp [ZModModule.neg_eq_self]

/-- The product of two `X` shifts is the shift by the sum. -/
theorem shift_mul_shift' (a b : ι → F2) : shift a * shift b = shift (a + b) := by
  rw [← map_mul, ← GenPauli.ofX_add]

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The measurement of commuting `X` checks has self-adjoint branches. -/
private theorem conjTranspose_xMeas (H : Matrix κ ι F2) (r : κ → F2)
    : (xMeas H r)ᴴ = xMeas H r := by
  simp [xMeas, conjTranspose_sum, conjTranspose_shift_self, bitSign]

/-- A product of `X` checks acts on a branch of their measurement as the sign of the outcome. -/
theorem shift_row_mul_xMeas' (H : Matrix κ ι F2) (r g : κ → F2) :
    shift (Hᵀ *ᵥ g) * xMeas H r = bitSign (r ⬝ᵥ g) • xMeas H r := by
  have ht : ∑ h : κ → F2, bitSign (r ⬝ᵥ h) • shift (Hᵀ *ᵥ (g + h)) =
      bitSign (r ⬝ᵥ g) • ∑ h : κ → F2, bitSign (r ⬝ᵥ h) • shift (Hᵀ *ᵥ h) := by
    rw [Finset.smul_sum]
    exact Fintype.sum_equiv (Equiv.addLeft g) _ _ fun h => by
      simp only [Equiv.coe_addLeft, smul_smul, dotProduct_add, Toric.Extraction.sign_add]
      rw [← mul_assoc, sign_sq, one_mul]
  simp only [xMeas, Matrix.mul_smul, Finset.mul_sum, shift_mul_shift', ← Matrix.mulVec_add, ht,
    smul_comm (bitSign (r ⬝ᵥ g))]

/-- The branches of the measurement of commuting `X` checks are idempotent. -/
theorem xMeas_mul_self (H : Matrix κ ι F2) (r : κ → F2) : xMeas H r * xMeas H r = xMeas H r := by
  have e (M : Matrix (ι → F2) (ι → F2) ℂ) : xMeas H r * M = ((2 : ℂ)⁻¹ ^ Fintype.card κ) •
      ∑ g : κ → F2, bitSign (r ⬝ᵥ g) • (shift (Hᵀ *ᵥ g) * M) := by
    simp only [xMeas, Finset.sum_mul, smul_mul_assoc]
  rw [e]
  simp only [shift_row_mul_xMeas', smul_smul, sign_sq, one_smul, Finset.sum_const, card_univ,
    Fintype.card_fun, ZMod.card]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  push_cast
  rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, one_smul]

/-- **The measurement of commuting `X` checks is a complete instrument.** -/
theorem sum_vecNormSq_xMeas (H : Matrix κ ι F2) (u : (ι → F2) → ℂ) :
    ∑ r, vecNormSq (xMeas H r *ᵥ u) = vecNormSq u :=
  sum_vecNormSq_of_proj _ (conjTranspose_xMeas H) (xMeas_mul_self H) (sum_xMeas H) u

variable {m T : ℕ}

/-- **The perfect measurement of the inherited `Z` checks is a complete instrument**, for
outcomes shifted by any fixed word. -/
theorem sum_vecNormSq_synProj (c : Early.OldWord m) (u : Early.Word m → ℂ) :
    ∑ w, vecNormSq (synProj (w + c) *ᵥ u) = vecNormSq u := by
  rw [Fintype.sum_equiv (Equiv.addRight c) (fun w => vecNormSq (synProj (w + c) *ᵥ u))
    (fun w => vecNormSq (synProj w *ᵥ u)) fun _ => rfl]
  simp only [vecNormSq, synProj, mulVec_diagonal]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp [ite_mul, apply_ite Complex.normSq]

/-- **The perfect measurement of the `X` checks of two patches is a complete instrument**, for
outcomes shifted by any fixed word. -/
theorem sum_vecNormSq_xSynProj (c : SurfaceMergeXCheck m → F2) (u : Early.Word m → ℂ) :
    ∑ w, vecNormSq (xSynProj (w + c) *ᵥ u) = vecNormSq u := by
  rw [Fintype.sum_equiv (Equiv.addRight c) (fun w => vecNormSq (xSynProj (w + c) *ᵥ u))
    (fun w => vecNormSq (xSynProj w *ᵥ u)) fun _ => rfl]
  exact sum_vecNormSq_xMeas _ u

/-- The number of outcomes of one noisy round: inherited `Z` syndromes times `X` syndromes. -/
noncomputable abbrev roundCard (m : ℕ) : ℝ :=
  Fintype.card (Early.OldWord m) * Fintype.card (SurfaceMergeXCheck m → F2)

/-- **One measured round averages out.** If `W` does not depend on the records of round `k`,
summing the squared norms of `W` measured in round `k` over all records gives the sum of the
squared norms of `W`, `roundCard m` times. -/
theorem roundCard_mul_sum_vecNormSq (k : Fin (T + 1)) (c₁ : SurfaceMergeXCheck m → F2)
    (c₂ : Early.OldWord m)
    (W : (Fin (T + 1) → Early.OldWord m) → (Fin (T + 1) → SurfaceMergeXCheck m → F2) →
      Early.Word m → ℂ)
    (hW : ∀ o xo s s', W (o + Pi.single k s) (xo + Pi.single k s') = W o xo) :
    roundCard m * ∑ o, ∑ xo, vecNormSq (xSynProj (xo k + c₁) *ᵥ (synProj (o k + c₂) *ᵥ W o xo))
      = ∑ o, ∑ xo, vecNormSq (W o xo) := by
  set G := fun (o : Fin (T + 1) → Early.OldWord m) (xo : Fin (T + 1) → SurfaceMergeXCheck m → F2)
    => vecNormSq (xSynProj (xo k + c₁) *ᵥ (synProj (o k + c₂) *ᵥ W o xo))
  have h1 (s : Early.OldWord m) (s' : SurfaceMergeXCheck m → F2) : ∑ o, ∑ xo, G o xo =
      ∑ o, ∑ xo, vecNormSq (xSynProj (s' + (xo k + c₁)) *ᵥ (synProj (s + (o k + c₂)) *ᵥ
        W o xo)) := by
    rw [← Equiv.sum_comp (Equiv.addRight (Pi.single k s))]
    refine sum_congr rfl fun o _ => ?_
    rw [← Equiv.sum_comp (Equiv.addRight (Pi.single k s'))]
    refine sum_congr rfl fun xo _ => ?_
    simp only [G, Equiv.coe_addRight, hW, Pi.add_apply, Pi.single_eq_same]
    rw [add_comm (xo k) s', add_assoc, add_comm (o k) s, add_assoc]
  calc roundCard m * ∑ o, ∑ xo, G o xo
      = ∑ s : Early.OldWord m, ∑ s' : SurfaceMergeXCheck m → F2, ∑ o, ∑ xo, G o xo := by
        simp only [Finset.sum_const, card_univ, nsmul_eq_mul, roundCard]
        ring
    _ = ∑ s : Early.OldWord m, ∑ s' : SurfaceMergeXCheck m → F2, ∑ o, ∑ xo,
          vecNormSq (xSynProj (s' + (xo k + c₁)) *ᵥ (synProj (s + (o k + c₂)) *ᵥ W o xo)) :=
        sum_congr rfl fun s _ => sum_congr rfl fun s' _ => h1 s s'
    _ = ∑ s : Early.OldWord m, ∑ o, ∑ xo, ∑ s' : SurfaceMergeXCheck m → F2,
          vecNormSq (xSynProj (s' + (xo k + c₁)) *ᵥ (synProj (s + (o k + c₂)) *ᵥ W o xo)) := by
        refine sum_congr rfl fun s _ => ?_
        rw [Finset.sum_comm]
        exact sum_congr rfl fun o _ => Finset.sum_comm
    _ = ∑ o, ∑ xo, ∑ s : Early.OldWord m, ∑ s' : SurfaceMergeXCheck m → F2,
          vecNormSq (xSynProj (s' + (xo k + c₁)) *ᵥ (synProj (s + (o k + c₂)) *ᵥ W o xo)) := by
        rw [Finset.sum_comm]
        exact sum_congr rfl fun o _ => Finset.sum_comm
    _ = ∑ o, ∑ xo, vecNormSq (W o xo) := by
        refine sum_congr rfl fun o _ => sum_congr rfl fun xo _ => ?_
        simp only [sum_vecNormSq_xSynProj]
        exact sum_vecNormSq_synProj _ _

/-- The rounds of noisy memory up to round `j` depend only on the records of these rounds. -/
theorem memRoundsXZ_congr (f : MemSlot m T → F2) (z : MemZSlot m T → F2)
    {o o' : Fin (T + 1) → Early.OldWord m} {xo xo' : Fin (T + 1) → SurfaceMergeXCheck m → F2}
    (j : Fin (T + 1)) (h : ∀ l ≤ j, o l = o' l ∧ xo l = xo' l) :
    memRoundsXZ f z o xo j = memRoundsXZ f z o' xo' j := by
  induction j using Fin.induction with
  | zero =>
    simp only [memRoundsXZ, Fin.induction_zero]
    rw [(h 0 le_rfl).1, (h 0 le_rfl).2]
  | succ j ih =>
    have e (o : Fin (T + 1) → Early.OldWord m) (xo : Fin (T + 1) → SurfaceMergeXCheck m → F2) :
        memRoundsXZ f z o xo j.succ =
          xSynProj (xo j.succ + FrameDem.flip z j.succ) * (synProj (o j.succ + FrameDem.flip f
            j.succ) * (zph (FrameDem.data z j.succ.castSucc) *
              (shift (FrameDem.data f j.succ.castSucc) * memRoundsXZ f z o xo j.castSucc))) := by
      simp only [memRoundsXZ, Fin.induction_succ]
    rw [e, e, (h _ le_rfl).1, (h _ le_rfl).2,
      ih fun l hl => h l (hl.trans (Fin.castSucc_lt_succ (i := j)).le)]

/-- **The noisy rounds are complete up to the number of records.** Summed over the records of
all rounds, the squared norms of the rounds up to round `i` are `roundCard m ^ (T - i)` times
the squared norm of the input. -/
theorem pow_mul_sum_vecNormSq_memRoundsXZ (f : MemSlot m T → F2) (z : MemZSlot m T → F2)
    (v : Early.Word m → ℂ) (i : Fin (T + 1)) :
    roundCard m ^ ((i : ℕ) + 1) * ∑ o, ∑ xo, vecNormSq (memRoundsXZ f z o xo i *ᵥ v) =
      roundCard m ^ (T + 1) * vecNormSq v := by
  induction i using Fin.induction with
  | zero =>
    have h := roundCard_mul_sum_vecNormSq (m := m) (T := T) 0 (FrameDem.flip z 0)
      (FrameDem.flip f 0)
      (fun _ _ => zph (FrameDem.data z 0) *ᵥ (shift (FrameDem.data f 0) *ᵥ v))
      fun _ _ _ _ => rfl
    simp only [memRoundsXZ, Fin.induction_zero, ← mulVec_mulVec, Fin.val_zero, zero_add,
      pow_one]
    rw [h]
    simp only [vecNormSq_zph_mulVec, vecNormSq_shift_mulVec, Finset.sum_const, card_univ,
      Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, roundCard]
    push_cast
    ring
  | succ j ih =>
    have e (o : Fin (T + 1) → Early.OldWord m) (xo : Fin (T + 1) → SurfaceMergeXCheck m → F2) :
        memRoundsXZ f z o xo j.succ *ᵥ v =
          xSynProj (xo j.succ + FrameDem.flip z j.succ) *ᵥ (synProj (o j.succ + FrameDem.flip f
            j.succ) *ᵥ (zph (FrameDem.data z j.succ.castSucc) *ᵥ
              (shift (FrameDem.data f j.succ.castSucc) *ᵥ
                (memRoundsXZ f z o xo j.castSucc *ᵥ v)))) := by
      simp only [memRoundsXZ, Fin.induction_succ, ← mulVec_mulVec]
    have hW (o : Fin (T + 1) → Early.OldWord m) (xo : Fin (T + 1) → SurfaceMergeXCheck m → F2)
        (s s') : memRoundsXZ f z (o + Pi.single j.succ s) (xo + Pi.single j.succ s')
          j.castSucc = memRoundsXZ f z o xo j.castSucc := by
      refine memRoundsXZ_congr f z _ fun l hl => ?_
      have hne : l ≠ j.succ := (hl.trans_lt Fin.castSucc_lt_succ).ne
      simp [Pi.single_eq_of_ne hne]
    have h := roundCard_mul_sum_vecNormSq (m := m) j.succ (FrameDem.flip z j.succ)
      (FrameDem.flip f j.succ) (fun o xo => zph (FrameDem.data z j.succ.castSucc) *ᵥ
        (shift (FrameDem.data f j.succ.castSucc) *ᵥ (memRoundsXZ f z o xo j.castSucc *ᵥ v)))
      fun o xo s s' => by simp only [hW]
    simp only [e, Fin.val_succ]
    rw [pow_succ, mul_assoc, h, ← ih]
    simp only [vecNormSq_zph_mulVec, vecNormSq_shift_mulVec, Fin.val_castSucc]

/-- An `X` shift commutes with the measurement of commuting `X` checks. -/
theorem xMeas_mul_shift' {κ : Type} [Fintype κ] [DecidableEq κ] (H : Matrix κ ι F2)
    (r : κ → F2) (u : ι → F2) : xMeas H r * shift u = shift u * xMeas H r := by
  simp only [xMeas, Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum,
    shift_mul_shift', add_comm u]

/-- **A memory step is a complete instrument.** Summed over the reports and final readouts, the
squared norms of the operators of a memory step with fixed faults are the squared norm of the
input. -/
theorem sum_vecNormSq_memoryOp (dec : Decoder (memProblem m T))
    (decZ : Decoder (memZProblem m T)) (f : MemSlot m T → F2) (z : MemZSlot m T → F2)
    (a b : Early.Word m) (v : Early.Word m → ℂ) :
    ∑ o, ∑ xo, ∑ w, ∑ wx, vecNormSq ((zMemKraus decZ xo wx * (memKraus dec o w *
      (shift a * (zph b * memRoundsXZ f z o xo (Fin.last T))))) *ᵥ v) = vecNormSq v := by
  have e (o xo w wx) : vecNormSq ((zMemKraus decZ xo wx * (memKraus dec o w *
      (shift a * (zph b * memRoundsXZ f z o xo (Fin.last T))))) *ᵥ v) =
      vecNormSq (xSynProj (wx + 0) *ᵥ (synProj (w + 0) *ᵥ
        (shift a *ᵥ (zph b *ᵥ (memRoundsXZ f z o xo (Fin.last T) *ᵥ v))))) := by
    simp only [zMemKraus, memKraus, ← mulVec_mulVec, vecNormSq_zph_mulVec, add_zero]
    rw [mulVec_mulVec (M := xSynProj wx), xSynProj, xMeas_mul_shift', ← mulVec_mulVec,
      vecNormSq_shift_mulVec]
  simp only [e, sum_vecNormSq_xSynProj, sum_vecNormSq_synProj, vecNormSq_shift_mulVec,
    vecNormSq_zph_mulVec]
  have h := pow_mul_sum_vecNormSq_memRoundsXZ f z v (Fin.last T)
  rw [Fin.val_last] at h
  have hpos : 0 < roundCard m ^ (T + 1) := pow_pos (by positivity) _
  exact mul_left_cancel₀ hpos.ne' h

/-- A sum over the words of two patches is a double sum over the words of each patch. -/
theorem sum_word_pair {α : Type} [Fintype α] [DecidableEq α] (F : (α ⊕ α → F2) → ℝ) :
    ∑ u, F u = ∑ a, ∑ b, F (Sum.elim a b) :=
  (Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow α α F2) F (fun p => F (Sum.elim p.1 p.2))
    fun u => congrArg F (Sum.elim_comp_inl_inr u).symm).trans (Fintype.sum_prod_type _)

/-- The squared norms of the left slices of a two-patch vector add up to its squared norm. -/
theorem sum_vecNormSq_lslice {α : Type} [Fintype α] [DecidableEq α] (ψ : (α ⊕ α → F2) → ℂ) :
    ∑ r, vecNormSq (lslice ψ r) = vecNormSq ψ := by
  unfold vecNormSq lslice
  rw [Finset.sum_comm, sum_word_pair (fun u => Complex.normSq (ψ u))]

/-- **A destructive readout with delivery is complete up to the norm of the delivered state.**
Summed over the readout bits, the operators `|χ⟩⟨y| X^e` on the left patch have total mass
`‖χ‖²`. -/
theorem sum_vecNormSq_onL_readout {α : Type} [Fintype α] [DecidableEq α] (χ : (α → F2) → ℂ)
    (e : α → F2) (ψ : (α ⊕ α → F2) → ℂ) :
    ∑ y, vecNormSq (onL (vecMulVec χ (Pi.single y 1) * Pauli.toMatrix (Pauli.ofX e)) *ᵥ ψ) =
      vecNormSq χ * vecNormSq ψ := by
  have h (y : α → F2) : vecNormSq (onL (vecMulVec χ (Pi.single y 1) *
      Pauli.toMatrix (Pauli.ofX e)) *ᵥ ψ) =
      vecNormSq χ * ∑ b, Complex.normSq (ψ (Sum.elim (y + e) b)) := by
    simp only [vecNormSq]
    rw [sum_word_pair, Finset.sum_mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [onL_mulVec, ← mulVec_mulVec, vecMulVec_single_mulVec, toMatrix_ofX_mulVec_apply]
    simp [lslice, Complex.normSq_mul, mul_comm]
  simp only [h, ← Finset.mul_sum]
  congr 1
  rw [Fintype.sum_equiv (Equiv.addRight e) (fun y => ∑ b, Complex.normSq (ψ (Sum.elim (y + e) b)))
    (fun y => ∑ b, Complex.normSq (ψ (Sum.elim y b))) fun _ => rfl]
  simp only [vecNormSq]
  exact (sum_word_pair (fun u => Complex.normSq (ψ u))).symm

/-- The transversal Hadamard with transposition preserves the squared norm. -/
theorem vecNormSq_hadT_mulVec (φ : (SurfaceQubit m → F2) → ℂ) :
    vecNormSq (hadT m *ᵥ φ) = vecNormSq φ := by
  have hu : (HierarchyTeleportation.hadamardAll :
      Matrix (SurfaceQubit m → F2) (SurfaceQubit m → F2) ℂ) ∈ Matrix.unitaryGroup _ ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose,
      CodeDeformation.conjTranspose_hadamardAll, CodeDeformation.hadamardAll_mul_self]
  rw [hadT, SurfaceDual.hperm, ← mulVec_mulVec, vecNormSq_mulVec_of_mem_unitaryGroup hu,
    SurfaceDual.wordPerm_mulVec]
  have hinv : Function.Involutive fun y : SurfaceQubit m → F2 => y ∘ SurfaceDual.trq := fun y => by
    simp only [Function.comp_assoc, SurfaceDual.trq_involutive.comp_self, Function.comp_id]
  exact Fintype.sum_equiv (hinv.toPerm _) _ _ fun _ => rfl

/-- **A reset by noisy preparation is a complete instrument.** Summed over the reports and
readouts of the preparation, the outcome of the readout of the partner patch and the readout
bits of the old patch, the operators `|Φ χ⟩⟨y| X^e` on the left patch, with `χ` the prepared
patch and `Φ` a map preserving the squared norm, have total mass one. -/
theorem sum_vecNormSq_prep (dec : Decoder (memProblem m T)) (decZ : Decoder (memZProblem m T))
    (f : MemSlot m T → F2) (z : MemZSlot m T → F2) (a b : Early.Word m)
    (Φ : ((SurfaceQubit m → F2) → ℂ) → (SurfaceQubit m → F2) → ℂ)
    (hΦ : ∀ v, vecNormSq (Φ v) = vecNormSq v) (e : SurfaceQubit m → F2)
    (ψ : Early.Word m → ℂ) :
    ∑ o, ∑ xo, ∑ w, ∑ wx, ∑ r, ∑ y, vecNormSq (onL (vecMulVec (Φ (lslice
      ((zMemKraus decZ xo wx * (memKraus dec o w * (shift a * (zph b *
        memRoundsXZ f z o xo (Fin.last T))))) *ᵥ Pi.single 0 1) r)) (Pi.single y 1) *
          Pauli.toMatrix (Pauli.ofX e)) *ᵥ ψ) = vecNormSq ψ := by
  simp only [sum_vecNormSq_onL_readout, hΦ, ← Finset.sum_mul, sum_vecNormSq_lslice,
    sum_vecNormSq_memoryOp]
  simp [vecNormSq, Pi.single_apply, apply_ite Complex.normSq]

end Mass

namespace PrepRecords

variable {d : ℕ} (R : PrepRecords d)

/-- The faulty qubits of the readout in a fault set. -/
noncomputable def rloc (θ : Finset (PrepSlot d) × R.Rec) : Finset (SurfaceQubit (d - 1)) :=
  θ.1.preimage Sum.inl Sum.inl_injective.injOn

/-- The faulty slots of the `X` history of the preparation in a fault set. -/
noncomputable def loc (θ : Finset (PrepSlot d) × R.Rec) : Finset (MemSlot (d - 1) (d - 1)) :=
  θ.1.preimage (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective).injOn

/-- The faulty slots of the `Z` history of the preparation in a fault set. -/
noncomputable def zloc (θ : Finset (PrepSlot d) × R.Rec) : Finset (MemZSlot (d - 1) (d - 1)) :=
  θ.1.preimage (Sum.inr ∘ Sum.inr) (Sum.inr_injective.comp Sum.inr_injective).injOn

open scoped Classical in
/-- **The reset of the library on the explicit sample space** of fault sets and records: to
`|+̄⟩` (`plus = true`) or to `|0̄⟩` (`plus = false`), with minimum-weight decoders. -/
noncomputable def step (plus : Bool) :
    Step (Finset (PrepSlot d) × R.Rec) (Early.Word (d - 1)) (incoming (d - 1)).codeSpace :=
  if plus then
    prepPlusStep (readProblem _).minWeightDecoder (readProblem_minWeight_consistent _)
      (memProblem _ _).minWeightDecoder (decZ := (memZProblem _ _).minWeightDecoder)
      (DistProblem.isMinWeight_minWeightDecoder _).1 R.rloc (fun θ => R.y θ.2) R.loc R.zloc
      (fun θ => R.o θ.2) (fun θ => R.xo θ.2) (fun θ => R.w θ.2) (fun θ => R.wx θ.2)
      (fun θ => R.r θ.2)
  else
    prepZeroStep (readProblem _).minWeightDecoder (readProblem_minWeight_consistent _)
      (memProblem _ _).minWeightDecoder (decZ := (memZProblem _ _).minWeightDecoder)
      (DistProblem.isMinWeight_minWeightDecoder _).1 R.rloc (fun θ => R.y θ.2) R.loc R.zloc
      (fun θ => R.o θ.2) (fun θ => R.xo θ.2) (fun θ => R.w θ.2) (fun θ => R.wx θ.2)
      (fun θ => R.r θ.2)

open scoped Classical in
/-- The recorded bit of a reset: the decoded outcome of the readout of the old patch. -/
noncomputable def bit (r : R.Rec) : F2 := readOutcome (readProblem _).minWeightDecoder (R.y r)

/-- The enumeration is complete with mass `mass`: for every set of faulty slots the operators
of the reset over the records, to `|0̄⟩` or to `|+̄⟩`, have total mass `mass`. -/
def IsComplete (mass : ℝ) : Prop :=
  ∀ (plus : Bool) (F : Finset (PrepSlot d)) (ψ : Early.Word (d - 1) → ℂ),
    ∑ r, vecNormSq ((R.step plus).op (F, r) *ᵥ ψ) = mass * vecNormSq ψ

open scoped Classical in
/-- **The reset is a complete instrument up to a constant**: its records can be enumerated so
that, for every set of faulty slots, its operators have the same positive total mass. -/
theorem exists_isComplete (d : ℕ) :
    ∃ (R : PrepRecords d) (mass : ℝ), 0 < mass ∧ R.IsComplete mass := by
  refine ⟨@PrepRecords.mk d ((Fin (d - 1 + 1) → Early.OldWord (d - 1)) ×
      (Fin (d - 1 + 1) → SurfaceMergeXCheck (d - 1) → F2) × Early.OldWord (d - 1) ×
      (SurfaceMergeXCheck (d - 1) → F2) × (SurfaceQubit (d - 1) → F2) ×
      (SurfaceQubit (d - 1) → F2)) (instFintypeProd _ _) (Classical.decEq _)
      (fun q => q.2.2.2.2.2) (fun q => q.1) (fun q => q.2.1) (fun q => q.2.2.1)
      (fun q => q.2.2.2.1) (fun q => q.2.2.2.2.1),
    1, one_pos, ?_⟩
  intro plus F ψ
  rw [one_mul]
  set f := F2.indicator (F.preimage (Sum.inr ∘ Sum.inl)
    (Sum.inr_injective.comp Sum.inl_injective).injOn)
  set z := F2.indicator (F.preimage (Sum.inr ∘ Sum.inr)
    (Sum.inr_injective.comp Sum.inr_injective).injOn)
  have h := fun Φ hΦ => sum_vecNormSq_prep (memProblem (d - 1) (d - 1)).minWeightDecoder
    (memZProblem (d - 1) (d - 1)).minWeightDecoder f z (FrameDem.data f (Fin.last (d - 1 + 1)))
    (FrameDem.data z (Fin.last (d - 1 + 1))) Φ hΦ
    (F2.indicator (F.preimage Sum.inl Sum.inl_injective.injOn)) ψ
  cases plus
  · simp only [step, Bool.false_eq_true, ite_false, prepZeroStep, Step.discharge_op, readStep,
      Fintype.sum_prod_type, PrepRecords.rloc, PrepRecords.loc, PrepRecords.zloc, prepZero,
      prepZeroPair, memoryStepXZ]
    exact h id fun _ => rfl
  · simp only [step, ite_true, prepPlusStep, Step.discharge_op, readStep,
      Fintype.sum_prod_type, PrepRecords.rloc, PrepRecords.loc, PrepRecords.zloc, prepPlus,
      prepZero, prepZeroPair, memoryStepXZ]
    exact h (hadT (d - 1) *ᵥ ·) vecNormSq_hadT_mulVec

/-- The reset has no requirement. -/
theorem needs_step (plus : Bool) (θ : Finset (PrepSlot d) × R.Rec) :
    (R.step plus).needs θ := by
  cases plus <;> trivial

/-- **The failure of the reset is witnessed** by sets of its faulty slots, with the uniform
bound at distance `d`. -/
theorem witnessed_step (hd : 1 ≤ d) {Δ : ℕ} (hΔ : 10 ≤ Δ) {c p : ℝ} (hc : 36 ≤ c)
    (hp : 0 ≤ p) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) (plus : Bool) :
    Witnessed (fun θ : Finset (PrepSlot d) × R.Rec => θ.1) (fun _ => p) Finset.univ
      (R.step plus).fails (uniformBound c Δ p d) := by
  classical
  have hΔR : (10 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hr10 : 2 * Real.exp 1 * 10 * Real.sqrt p < 1 :=
    lt_of_le_of_lt (by gcongr) hr
  have hbound : clusterBound (Fintype.card (SurfaceQubit (d - 1))) 6 (d - 1 + 1) p +
      clusterBound (Fintype.card (MemSlot (d - 1) (d - 1))) 10 (d - 1 + 1) p ≤
      uniformBound c Δ p d := by
    have hS : (Fintype.card (SurfaceQubit (d - 1)) : ℝ) ≤ 2 * (d : ℝ) ^ 3 := by
      obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
      rw [card_qubits_surfaceCode]
      push_cast
      nlinarith [sq_nonneg (k : ℝ), mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
        (sq_nonneg (k : ℝ))]
    calc _ ≤ clusterBound (Fintype.card (SurfaceQubit (d - 1))) Δ d p +
          clusterBound (Fintype.card (MemSlot (d - 1) (d - 1))) Δ d p :=
          add_le_add (clusterBound_mono (Nat.cast_nonneg _) le_rfl (by norm_num) (by omega) hd
              (by omega) hr)
            (clusterBound_mono (Nat.cast_nonneg _) le_rfl (by norm_num) hΔ hd (by omega) hr)
      _ ≤ uniformBound c Δ p d := by
        rw [clusterBound_add, uniformBound]
        exact clusterBound_mono (by positivity)
          (by linarith [card_memSlot_le d hd,
            mul_le_mul_of_nonneg_right hc (pow_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) 3)])
          (by omega) le_rfl hd le_rfl hr
  have hR := (DistProblem.isMinWeight_minWeightDecoder (readProblem (d - 1))).isClusterHalving
  have hM := (DistProblem.isMinWeight_minWeightDecoder
    (memProblem (d - 1) (d - 1))).isClusterHalving
  have hZ := (DistProblem.isMinWeight_minWeightDecoder (memZProblem (d - 1) (d - 1))).1
  have h1 : ∀ θ : Finset (PrepSlot d) × R.Rec,
      (R.rloc θ).map ⟨Sum.inl, Sum.inl_injective⟩ ⊆ θ.1 := fun θ q hq => by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hq
    exact Finset.mem_preimage.mp ha
  have h2 : ∀ θ : Finset (PrepSlot d) × R.Rec,
      (R.loc θ).map ⟨Sum.inr ∘ Sum.inl, Sum.inr_injective.comp Sum.inl_injective⟩ ⊆ θ.1 :=
    fun θ q hq => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hq
      exact Finset.mem_preimage.mp ha
  cases plus
  · exact (witnessed_prepZeroStep (path := fun θ : Finset (PrepSlot d) × R.Rec => θ.1) _ hR _ hM
      hZ _ _ hp hr10 R.rloc h1 (fun θ => R.y θ.2) R.loc h2 R.zloc (fun θ => R.o θ.2)
      (fun θ => R.xo θ.2) (fun θ => R.w θ.2) (fun θ => R.wx θ.2) fun θ => R.r θ.2).mono
      (subset_univ _) (fun _ h => h) hbound
  · exact (witnessed_prepPlusStep (path := fun θ : Finset (PrepSlot d) × R.Rec => θ.1) _ hR _ hM
      hZ _ _ hp hr10 R.rloc h1 (fun θ => R.y θ.2) R.loc h2 R.zloc (fun θ => R.o θ.2)
      (fun θ => R.xo θ.2) (fun θ => R.w θ.2) (fun θ => R.wx θ.2) fun θ => R.r θ.2).mono
      (subset_univ _) (fun _ h => h) hbound

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- A sum over the words that agree with `u` outside `x` is a sum over the value at `x`. -/
theorem sum_ite_agree (x : κ) (u : κ → F2) (f : (κ → F2) → ℂ) :
    ∑ u', (if ∀ k, k ≠ x → u' k = u k then f u' else 0) =
      ∑ a, f (Function.update u x a) := by
  have e : univ.filter (fun u' : κ → F2 => ∀ k, k ≠ x → u' k = u k) =
      univ.image (Function.update u x) := by
    ext u'
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro h
      refine ⟨u' x, funext fun k => ?_⟩
      by_cases hk : k = x
      · subst hk
        simp
      · simp [hk, h k hk]
    · rintro ⟨a, rfl⟩ k hk
      simp [hk]
  rw [← Finset.sum_filter, e,
    Finset.sum_image fun a _ b _ h => Function.update_injective u x h]

/-- The state of a patch other than that of `x` does not depend on the bit of `x`. -/
theorem patchKet_update (m : ℕ) (x : κ) (u : κ → F2) (a : F2) {l : Fin (nPatch κ)}
    (hl : l ≠ dataPatch x) : patchKet m (Function.update u x a) l = patchKet m u l := by
  induction l using Fin.addCases with
  | left q =>
    have hq : (Fintype.equivFin κ).symm q ≠ x := by
      rintro rfl
      exact hl (by simp [dataPatch])
    simp [patchKet, hq]
  | right s => simp [patchKet]

omit [DecidableEq κ] in
/-- The state of the patch of `x` is the encoded basis state of the bit of `x`. -/
theorem patchKet_dataPatch (m : ℕ) (x : κ) (u : κ → F2) :
    patchKet m u (dataPatch x) = (surfaceLogicalBlock m).ket (u x) := by
  simp [patchKet, dataPatch]

/-- **The encoded reset.** On the matrix of the encoding, the operator `|χ̄⟩⟨b X̄|` on the patch
of `x`, with `χ̄ = ∑ₐ χ(a) |ā⟩`, is `1 / nX` times the reset of `x` to `χ` after the outcome
`b`. -/
theorem onPatch_mul_regMat (m : ℕ) (x : κ) (χ : F2 → ℂ) (b : F2) :
    onPatch (dataPatch x) (vecMulVec (∑ a, χ a • (surfaceLogicalBlock m).ket a)
        (Pi.single (b • surfaceXLog m) 1)) * Matrix.of (fun X u => regBasis m u X) =
      (nX m)⁻¹ • (Matrix.of (fun X u => regBasis m u X) * resetOp x χ b) := by
  ext X u
  set k := dataPatch x
  set A := onPatch k (vecMulVec (∑ a, χ a • (surfaceLogicalBlock m).ket a)
      (Pi.single (b • surfaceXLog m) 1))
  set M : Matrix (SurfReg (nPatch κ) m) (κ → F2) ℂ := Matrix.of (fun X u => regBasis m u X)
  set P : (κ → F2) → ℂ := fun u => ∏ l ∈ univ.erase k, patchKet m u l (getP l X)
  have hsplit (u : κ → F2) (Y : SurfReg (nPatch κ) m) : regBasis m u Y =
      patchKet m u k (getP k Y) * ∏ l ∈ univ.erase k, patchKet m u l (getP l Y) :=
    (Finset.mul_prod_erase univ _ (mem_univ k)).symm
  have hrest (u : κ → F2) (w) : ∏ l ∈ univ.erase k, patchKet m u l (getP l (setP k X w)) = P u :=
    prod_congr rfl fun l hl => by rw [getP_setP_ne (ne_of_mem_erase hl)]
  have hP (u : κ → F2) (a : F2) :
      ∏ l ∈ univ.erase k, patchKet m (Function.update u x a) l (getP l X) = P u :=
    prod_congr rfl fun l hl => by rw [patchKet_update m x u a (ne_of_mem_erase hl)]
  have hL : (A * M) X u =
      (∑ a, χ a * (surfaceLogicalBlock m).ket a (getP k X)) *
        ((surfaceLogicalBlock m).ket (u x) (b • surfaceXLog m) * P u) := by
    rw [show (A * M) X u = (A *ᵥ fun Y => M Y u) X from rfl, onPatch_mulVec]
    rw [Finset.sum_eq_single (b • surfaceXLog m)]
    · simp only [vecMulVec_apply, Pi.single_eq_same, mul_one, M, Matrix.of_apply]
      rw [hsplit, getP_setP, hrest, patchKet_dataPatch]
      simp [Finset.sum_apply]
    · intro w _ hw
      simp [vecMulVec_apply, hw]
    · simp
  rw [hL, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  simp only [M, Matrix.of_apply, resetOp, mul_ite, mul_one, mul_zero, ite_and]
  by_cases hb : u x = b
  · simp only [hb, ite_true]
    rw [sum_ite_agree, ket_apply_smul, ite_eq_left rfl, Finset.mul_sum]
    simp only [Finset.sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [hsplit, hP, patchKet_dataPatch, Function.update_self]
    ring
  · simp [hb, ket_apply_smul]


/-- The reset of the patch of a logical qubit to `|0̄⟩`, with the spare `|0̄⟩` as spectator,
acts on encoded states as a multiple of the reset of the logical qubit to `|0⟩` for the decoded
outcome. -/
theorem act_zero (x : κ) (θ : Finset (PrepSlot d) × R.Rec) :
    ∃ c : ℂ, ∀ φ : (κ → F2) → ℂ,
      (⟨dataPatch x, spareZero, dataPatch_ne_spareZero x, R.step false⟩ :
          PairStep _ (nPatch κ) (d - 1)).lift.ideal θ *ᵥ regEnc (d - 1) φ =
        c • regEnc (d - 1) ((LInstr.prep x PrepState.zero).kraus (R.bit θ.2) *ᵥ φ) := by
  refine ⟨(nX (d - 1))⁻¹, fun φ => ?_⟩
  have hχ : ∑ a, GateTeleportation.ketZero a • (surfaceLogicalBlock (d - 1)).ket a =
      (surfaceLogicalBlock (d - 1)).ket 0 := by
    simp [GateTeleportation.ketZero]
  have hI : (⟨dataPatch x, spareZero, dataPatch_ne_spareZero x, R.step false⟩ :
      PairStep _ (nPatch κ) (d - 1)).lift.ideal θ = onPatch (dataPatch x)
        (vecMulVec (∑ a, GateTeleportation.ketZero a • (surfaceLogicalBlock (d - 1)).ket a)
          (Pi.single (R.bit θ.2 • surfaceXLog (d - 1)) 1)) := by
    rw [hχ, onPatch_left (dataPatch_ne_spareZero x)]
    rfl
  simp only [hI, regEnc, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, onPatch_mul_regMat,
    Matrix.smul_mulVec, LInstr.kraus, PrepState.vec]

/-- The reset of the patch of a logical qubit to `|+̄⟩`, with the spare `|0̄⟩` as spectator,
acts on encoded states as a multiple of the reset of the logical qubit to `|+⟩` for the decoded
outcome. -/
theorem act_plus (x : κ) (θ : Finset (PrepSlot d) × R.Rec) :
    ∃ c : ℂ, ∀ φ : (κ → F2) → ℂ,
      (⟨dataPatch x, spareZero, dataPatch_ne_spareZero x, R.step true⟩ :
          PairStep _ (nPatch κ) (d - 1)).lift.ideal θ *ᵥ regEnc (d - 1) φ =
        c • regEnc (d - 1) ((LInstr.prep x PrepState.plus).kraus (R.bit θ.2) *ᵥ φ) := by
  refine ⟨(nX (d - 1))⁻¹, fun φ => ?_⟩
  have hχ : ∑ a, GateTeleportation.ketPlus a • (surfaceLogicalBlock (d - 1)).ket a =
      (surfaceLogicalBlock (d - 1)).ketPlus := by
    rw [(surfaceLogicalBlock (d - 1)).ketPlus_eq, F2.sum_univ, smul_add]
    rfl
  have hI : (⟨dataPatch x, spareZero, dataPatch_ne_spareZero x, R.step true⟩ :
      PairStep _ (nPatch κ) (d - 1)).lift.ideal θ = onPatch (dataPatch x)
        (vecMulVec (∑ a, GateTeleportation.ketPlus a • (surfaceLogicalBlock (d - 1)).ket a)
          (Pi.single (R.bit θ.2 • surfaceXLog (d - 1)) 1)) := by
    rw [hχ, onPatch_left (dataPatch_ne_spareZero x)]
    rfl
  simp only [hI, regEnc, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, onPatch_mul_regMat,
    Matrix.smul_mulVec, LInstr.kraus, PrepState.vec]

variable {R} {mass : ℝ} (hmass : 0 < mass) (hR : R.IsComplete mass) (hd : 1 ≤ d) {Δ : ℕ}
  (hΔ : 10 ≤ Δ) {c p : ℝ} (hc : 36 ≤ c) (hp : 0 ≤ p)
  (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1)

/-- **The reset of the patch `i` of a register as a patch gadget** (`j ≠ i` is a spectator),
for a complete enumeration of its records. -/
noncomputable def patchGadget (plus : Bool) {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    PatchGadget n (d - 1) p (uniformBound c Δ p d) where
  Slot := PrepSlot d
  Rec := R.Rec
  decEqSlot := Classical.decEq _
  bit := R.bit
  pair := ⟨i, j, hij, R.step plus⟩
  mass := mass
  mass_pos := hmass
  complete := hR plus
  bad := (R.step plus).fails
  sound θ h := ⟨h, R.needs_step plus θ⟩
  witnessed := R.witnessed_step hd hΔ hc hp hr plus

/-- **The gadget of the reset of the logical qubit `x` to `|0⟩`.** -/
noncomputable def prepZeroGadget (x : κ) :
    Gadget (regEnc (d - 1)) (LInstr.prep x PrepState.zero).kraus p (uniformBound c Δ p d) :=
  (patchGadget hmass hR hd hΔ hc hp hr false (dataPatch x) spareZero
    (dataPatch_ne_spareZero x)).toGadget (regEnc (d - 1)) _ (regEnc_mem _)
    fun θ _ => R.act_zero x θ

/-- **The gadget of the reset of the logical qubit `x` to `|+⟩`.** -/
noncomputable def prepPlusGadget (x : κ) :
    Gadget (regEnc (d - 1)) (LInstr.prep x PrepState.plus).kraus p (uniformBound c Δ p d) :=
  (patchGadget hmass hR hd hΔ hc hp hr true (dataPatch x) spareZero
    (dataPatch_ne_spareZero x)).toGadget (regEnc (d - 1)) _ (regEnc_mem _)
    fun θ _ => R.act_plus x θ

end PrepRecords

end SurfaceComputation
