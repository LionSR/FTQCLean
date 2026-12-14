/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.SurfaceSeamThreshold
import FTQCLean.FT.CodeDeformation

/-!
# The fault-tolerant merge: outgoing state, rough (`X̄X̄`) merge, and split pairing

§17.3.3 claims that a lattice merge followed by fault-tolerant error correction is a
fault-tolerant merge. The `LatticeSurgery.Seam` modules model the noisy `Z̄Z̄` merge of two
`surfaceCode m` patches with `T + 1` noisy rounds (`LatticeSurgery.Seam.Time.History`: data `X`
errors on any merged site at every slice, flips of every reported bit, and an `X` error after
the final frame) and prove that the decoded parity is right below the radius
`2 · cost < min (m + 1) (T + 1)`. This file adds the outgoing state, the rough merge and the
pairing rule of the split.

## Model

After the merge, the noisy readout, the physical split (bridges read in `X`) and its recorded
`Z` frame, an **ideal decoder** measures the inherited `Z` checks of the two outgoing patches
(`LatticeSurgery.Seam.Time.synProj`) and applies the minimum-weight `X` correction found from
the syndrome alone (`LatticeSurgery.Seam.Time.decodeKraus`). The rough merge is the Hadamard
dual of the circuit: `|0⟩` bridges, vertex seam checks, `Z` readout of the bridges, an `X`
frame and `Z` data faults (`LatticeSurgery.Seam.Time.roughFinished`).

## Main results

* `LatticeSurgery.Seam.Time.ideal_decoded`: **the outgoing state of the noisy `Z̄Z̄` merge**:
  for every history below the radius, every transcript, bridge word and final syndrome, the
  decoded output on any encoded input is the ideal post-measurement state `P_b ψ` for the
  decoded parity `b`, times the branch amplitude (no stationarity assumption, faults after
  the frame allowed). `ideal_decoded_reference`: the same with an entangled reference.
* `LatticeSurgery.Seam.Time.noisy_parity_channel`: summed over all transcripts with decoded
  parity `b`, bridge words and syndromes, the noisy channel is exactly `P_b ρ P_b` on joint
  density matrices with a reference.
* `LatticeSurgery.Seam.Time.rough_ideal_decoded`: the same for the **noisy rough merge**, with
  the `X̄_L X̄_R` projector (`LatticeSurgery.Seam.Time.had_parityProj`).
* `LatticeSurgery.Seam.Time.rough_bad_iff_branch`: a history gives a wrong decoded `X̄X̄` parity
  on some branch exactly when it is bad for the `Z̄Z̄` merge, so the threshold
  `Detector.failureMass_tendsto_zero` holds for the rough merge too.
* `LatticeSurgery.Seam.Time.rough_split_branch`: the Hilbert-space instrument of the rough split
  (bridges read in `Z`, recorded `X` frame) is the branch amplitude times the `X̄X̄` projector.
* `LatticeSurgery.Seam.Time.pairing_equivalent`, `pairing_mem_C_Z` (Fig. 17.22): pairing the
  defects of a split identically within each patch (the same prefix of outcomes on both
  facing columns) is equivalent, up to a product of merged checks, to pairing each defect with
  its mirror across the cut. `inconsistent_pairing`: pairing the right patch towards the other
  end changes the correction by `(∑ t) Z̄_R`, a logical error when the number of `-1` outcomes
  is odd.

## Left out

A stochastic bound for the outgoing frame under noise of constant rate (the decoder here
corrects residuals of weight below half the distance; the cluster analysis of the threshold
modules is only for the parity), and a gate-level circuit for the rough merge (it is
obtained by conjugating every gate of the smooth one by `H`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.3.3 ("Lattice Merging": the paragraph on faults; "Lattice Splitting", Fig. 17.22).
-/

open Matrix Finset
open LatticeSurgery.Seam.Noise
open LatticeSurgery.Seam.Persistent (shift)
open scoped Kronecker

namespace LatticeSurgery.Seam.Time

variable {m T : ℕ}

/-! ### The ideal decoder on the two outgoing patches -/

/-- `X^p` translates amplitudes: `(X^p φ)(x) = φ(x + p)`. -/
theorem shift_apply {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → F2) (φ : (ι → F2) → ℂ)
    (x : ι → F2) : (shift p *ᵥ φ) x = φ (x + p) := by
  simp only [Matrix.mulVec, dotProduct, Pauli.toMatrix_apply]
  rw [Finset.sum_eq_single (x + p)]
  · simp [add_assoc, F2.vec_add_self]
  · intro y _ hy
    have hne : ¬ x = y + p := fun h => hy (by rw [h, add_assoc, F2.vec_add_self, add_zero])
    simp [hne]
  · simp

/-- Code states of the two incoming patches are supported on bit strings that satisfy every
inherited `Z` check. -/
theorem codeSpace_support {φ : Early.Word m → ℂ} (hφ : φ ∈ (incoming m).codeSpace)
    {x : Early.Word m} (hx : φ x ≠ 0) : Early.oldWord x = 0 := by
  funext r
  have hz := congrFun (StabCode.mem_codeSpace.mp hφ _ (restrict_z r)) x
  have hent : (Pauli.toMatrix (Pauli.ofZ ((surfaceMergeHZ m).row (.inl r) ∘ Sum.inl)) *ᵥ φ) x =
      (-1 : ℂ) ^ (((surfaceMergeHZ m).row (.inl r) ∘ Sum.inl) ⬝ᵥ x).val * φ x := by
    simp only [Matrix.mulVec, dotProduct, Pauli.toMatrix_apply]
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy
      simp [Ne.symm hy]
    · simp
  rw [hent] at hz
  have hdot : ((surfaceMergeHZ m).row (.inl r) ∘ Sum.inl) ⬝ᵥ x = 0 := by
    rcases F2.eq_zero_or_eq_one (((surfaceMergeHZ m).row (.inl r) ∘ Sum.inl) ⬝ᵥ x) with h | h
    · exact h
    · rw [h] at hz
      exfalso
      apply hx
      have : (-1 : ℂ) * φ x = φ x := by
        simpa [show (1 : F2).val = 1 from rfl] using hz
      linear_combination -this / 2
  simpa [Early.oldWord, Early.checks, Matrix.mulVec, dotProduct] using hdot

/-- The projector onto the inherited syndrome `w` of the two outgoing patches. -/
noncomputable def synProj (w : Early.OldWord m) : Matrix (Early.Word m) (Early.Word m) ℂ :=
  diagonal fun x => if Early.oldWord x = w then 1 else 0

theorem synProj_shift {φ : Early.Word m → ℂ} (hφ : φ ∈ (incoming m).codeSpace)
    (p : Early.Word m) (w : Early.OldWord m) :
    synProj w *ᵥ (shift p *ᵥ φ) = if Early.oldWord p = w then shift p *ᵥ φ else 0 := by
  funext x
  rw [synProj, mulVec_diagonal, shift_apply]
  by_cases h0 : φ (x + p) = 0
  · split_ifs <;> simp [h0, shift_apply]
  · have hx : Early.oldWord x = Early.oldWord p := by
      have h := codeSpace_support hφ h0
      rw [Early.oldWord, Matrix.mulVec_add] at h
      change Early.oldWord x + Early.oldWord p = 0 at h
      funext j
      exact CharTwo.add_eq_zero.mp (congrFun h j)
    simp only [hx]
    split_ifs <;> simp [shift_apply]

/-- The Kraus operator of the ideal decoder for the inherited syndrome `w`: project onto `w`,
then apply the minimum-weight `X` correction computed from `w` alone. -/
noncomputable def decodeKraus (w : Early.OldWord m) : Matrix (Early.Word m) (Early.Word m) ℂ :=
  shift (Early.correction w) * synProj w

/-- The residual outgoing `X` error has weight at most the number of faults. -/
theorem norm_outgoing (h : History m T) : hammingNorm (outgoing h) ≤ h.cost := by
  have h1 := hammingNorm_add_le h.terminal (patch (lastData h))
  have h2 := norm_patch (lastData h)
  have h3 : hammingNorm (lastData h) ≤ ∑ j, hammingNorm (h.data j) :=
    norm_accumulated h (Fin.last T)
  unfold outgoing History.cost
  omega

/-- **The outgoing state of the fault-tolerant `Z̄Z̄` merge.** For every fault history with
`2 · (number of faults) < min (m + 1) (T + 1)`, every classical transcript `o`, every bridge
word `t` and every syndrome `w` found by the final ideal syndrome measurement of the two
outgoing patches, the merge, the noisy repeated seam and inherited readout, the physical split
with its recorded frame and the ideal decoder return, on any encoded input `ψ`, the ideal
post-measurement state `P_b ψ` for the **decoded** parity `b = decode o`, times the branch
amplitude. Only the branch whose `w` is the actual syndrome of the residual survives. No
condition on when the data faults occur is needed (compare `Time.repaired_apply`, which needs a
stationary suffix), and faults after the frame are allowed. -/
theorem ideal_decoded (h : History m T) (o : Tape m T) (t : Fin m → F2) (w : Early.OldWord m)
    (radius : 2 * h.cost < distance m T) {ψ : Early.Word m → ℂ}
    (enc : ψ ∈ (incoming m).codeSpace) :
    decodeKraus w *ᵥ (finished h o t *ᵥ ψ) =
      if o = tape h (seed h o) ∧ w = Early.oldWord (outgoing h) then
        Split.scalar (seed h o + syndrome (lastData h)) t • (Split.parityProj m (decode o) *ᵥ ψ)
      else 0 := by
  rw [finished_apply h o t enc]
  by_cases fit : o = tape h (seed h o)
  · rw [ite_eq_left fit]
    set φ := Split.parityProj m (bit (seed h o)) *ᵥ ψ with hφdef
    have hφ : φ ∈ (incoming m).codeSpace := Split.projected_mem _ enc
    have tag : decode o = bit (seed h o) := (congrArg decode fit).trans (decode_tape _ _ radius)
    rw [decodeKraus, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul, Matrix.mulVec_smul,
      synProj_shift hφ]
    by_cases hw : w = Early.oldWord (outgoing h)
    · rw [ite_eq_left hw.symm, ite_eq_left ⟨fit, hw⟩, tag, ← hφdef]
      refine congrArg _ ?_
      have small : 2 * hammingNorm (outgoing h) < m + 1 := by
        have := norm_outgoing h
        have := (lt_min_iff.mp radius).1
        omega
      set p := outgoing h
      have stab := (Early.bounded_residual p _ (Early.correction_spec p).1
        (Early.correction_spec p).2 small).1
      rw [hw, Matrix.mulVec_mulVec, ← map_mul, ← GenPauli.ofX_add]
      exact StabCode.mem_codeSpace.mp hφ _ stab
    · rw [ite_eq_right (fun e => hw e.symm), ite_eq_right (fun e => hw e.2)]
      simp
  · rw [ite_eq_right fit, ite_eq_right (fun e => fit e.1)]
    simp

/-- The same with any reference system entangled with the two patches. -/
theorem ideal_decoded_reference {R : Type} (Ψ : Matrix (Early.Word m) R ℂ)
    (enc : ∀ j, Ψ.col j ∈ (incoming m).codeSpace) (h : History m T) (o : Tape m T)
    (t : Fin m → F2) (w : Early.OldWord m) (radius : 2 * h.cost < distance m T) :
    decodeKraus w * (finished h o t * Ψ) =
      if o = tape h (seed h o) ∧ w = Early.oldWord (outgoing h) then
        Split.scalar (seed h o + syndrome (lastData h)) t • (Split.parityProj m (decode o) * Ψ)
      else 0 := by
  ext x j
  have hcol := congrFun (ideal_decoded h o t w radius (enc j)) x
  rw [Matrix.mulVec_mulVec] at hcol
  rw [← Matrix.mul_assoc]
  split
  · rename_i ok
    rw [ite_eq_left ok] at hcol
    exact hcol
  · rename_i bad
    rw [ite_eq_right bad] at hcol
    exact hcol

/-- Exactly `2^m` seam words have a given parity. -/
theorem card_bit (b : F2) : (univ.filter fun s : Rows m => bit s = b).card = 2 ^ m := by
  rw [← Fintype.card_subtype]
  unfold bit
  rw [← Fintype.card_congr (gaugeEquiv m b)]
  simp [F2]

/-- **The noisy merge-and-split channel at the decoded parity is the ideal Lüders branch.**
Fix any fault history below the decoding radius. Summing the unnormalized outputs over all
transcripts with decoded parity `b`, all bridge words and all final syndromes gives exactly
`P_b ρ P_b`, for every joint density matrix `ρ` of the two encoded patches and a reference
system. In particular the channel resolved by the decoded label is trace preserving and does
not depend on the faults. -/
theorem noisy_parity_channel {R : Type} [Fintype R] [DecidableEq R] (h : History m T)
    (radius : 2 * h.cost < distance m T) (b : F2)
    (ρ : Matrix (Early.Word m × R) (Early.Word m × R) ℂ) (herm : ρ.IsHermitian)
    (enc : Early.Encoded ρ) :
    (∑ o : Tape m T with decode o = b, ∑ t : Fin m → F2, ∑ w : Early.OldWord m,
      ((decodeKraus w * finished h o t) ⊗ₖ (1 : Matrix R R ℂ)) * ρ *
        ((decodeKraus w * finished h o t) ⊗ₖ (1 : Matrix R R ℂ))ᴴ) =
      (Split.parityProj m b ⊗ₖ (1 : Matrix R R ℂ)) * ρ *
        (Split.parityProj m b ⊗ₖ (1 : Matrix R R ℂ))ᴴ := by
  classical
  set A := Split.parityProj m b ⊗ₖ (1 : Matrix R R ℂ)
  set c : ℂ := ((2 : ℂ)⁻¹ ^ m) * ((2 : ℂ)⁻¹ ^ m)
  have local_apply (B : Matrix (Early.Word m) (Early.Word m) ℂ) (x : Early.Word m) (r : R)
      (j : Early.Word m × R) :
      ((B ⊗ₖ (1 : Matrix R R ℂ)) * ρ) (x, r) j = (B *ᵥ fun y => ρ (y, r) j) x := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.mulVec, dotProduct, mul_ite, ite_mul]
  have term (o : Tape m T) (hb : decode o = b) (t : Fin m → F2) (w : Early.OldWord m) :
      ((decodeKraus w * finished h o t) ⊗ₖ (1 : Matrix R R ℂ)) * ρ *
          ((decodeKraus w * finished h o t) ⊗ₖ (1 : Matrix R R ℂ))ᴴ =
        if o = tape h (seed h o) ∧ w = Early.oldWord (outgoing h) then c • (A * ρ * Aᴴ)
        else 0 := by
    set K := (decodeKraus w * finished h o t) ⊗ₖ (1 : Matrix R R ℂ)
    set α := Split.scalar (seed h o + syndrome (lastData h)) t
    have left : K * ρ = if o = tape h (seed h o) ∧ w = Early.oldWord (outgoing h) then
        α • (A * ρ) else 0 := by
      ext ⟨x, r⟩ j
      have hcol := congrFun (ideal_decoded h o t w radius (enc r j)) x
      rw [Matrix.mulVec_mulVec] at hcol
      rw [local_apply]
      split
      · rename_i good
        rw [ite_eq_left good, hb] at hcol
        rw [hcol, Matrix.smul_apply, local_apply]
        rfl
      · rename_i bad
        rw [ite_eq_right bad] at hcol
        rw [hcol]
        rfl
    split
    · rename_i good
      rw [ite_eq_left good] at left
      have right : ρ * Kᴴ = star α • (ρ * Aᴴ) := by
        simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, herm.eq] using
          congrArg Matrix.conjTranspose left
      calc K * ρ * Kᴴ = K * (ρ * Kᴴ) := Matrix.mul_assoc ..
        _ = star α • ((K * ρ) * Aᴴ) := by rw [right, Matrix.mul_smul, Matrix.mul_assoc]
        _ = c • (A * ρ * Aᴴ) := by
          rw [left, Matrix.smul_mul, smul_smul, mul_comm, Split.scalar_norm]
    · rename_i bad
      rw [ite_eq_right bad] at left
      rw [left, Matrix.zero_mul]
  have inner (o : Tape m T) (hb : decode o = b) :
      (∑ t : Fin m → F2, ∑ w : Early.OldWord m,
        ((decodeKraus w * finished h o t) ⊗ₖ (1 : Matrix R R ℂ)) * ρ *
          ((decodeKraus w * finished h o t) ⊗ₖ (1 : Matrix R R ℂ))ᴴ) =
        if o = tape h (seed h o) then (2 ^ m : ℕ) • c • (A * ρ * Aᴴ) else 0 := by
    simp only [term o hb]
    split
    · rename_i fit
      have hw (w : Early.OldWord m) :
          (if o = tape h (seed h o) ∧ w = Early.oldWord (outgoing h) then c • (A * ρ * Aᴴ)
            else 0) = if w = Early.oldWord (outgoing h) then c • (A * ρ * Aᴴ) else 0 := by
        by_cases e : w = Early.oldWord (outgoing h)
        · rw [ite_eq_left ⟨fit, e⟩, ite_eq_left e]
        · rw [ite_eq_right (fun x => e x.2), ite_eq_right e]
      simp only [hw, Finset.sum_ite_eq', Finset.mem_univ, ite_eq_left, Finset.sum_const,
        Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      simp [F2]
    · rename_i bad
      exact Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun w _ =>
        ite_eq_right (fun e => bad e.1)
  rw [Finset.sum_congr rfl fun o ho => inner o (Finset.mem_filter.1 ho).2, ← Finset.sum_filter,
    Finset.sum_const]
  have hcard : (univ.filter fun o : Tape m T => decode o = b ∧ o = tape h (seed h o)).card =
      2 ^ m := by
    rw [← card_bit (m := m) b]
    refine Finset.card_bij (fun o _ => seed h o) ?_ ?_ ?_
    · intro o ho
      obtain ⟨hb, fit⟩ := (Finset.mem_filter.1 ho).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rw [← decode_tape h (seed h o) radius, ← fit, hb]
    · intro o₁ h₁ o₂ h₂ he
      rw [(Finset.mem_filter.1 h₁).2.2, (Finset.mem_filter.1 h₂).2.2, he]
    · intro s hs
      refine ⟨tape h s, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩, seed_tape h s⟩
      · rw [decode_tape h s radius]; exact (Finset.mem_filter.1 hs).2
      · rw [seed_tape]
  rw [Finset.filter_filter, hcard, smul_smul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have hone : ((2 ^ m * 2 ^ m : ℕ) : ℂ) * c = 1 := by
    have e : (2 : ℂ) ^ m * (2 : ℂ)⁻¹ ^ m = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
    simp only [c, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [mul_mul_mul_comm, e, one_mul]
  rw [hone, one_smul]

/-! ### The rough (`X̄X̄`) merge as the Hadamard dual of the smooth one -/

section Rough

open HierarchyTeleportation CodeDeformation

/-- The transversal Hadamard on the two patches. -/
noncomputable abbrev hadP (m : ℕ) : Matrix (Early.Word m) (Early.Word m) ℂ := hadamardAll

/-- **A branch of the noisy rough merge and split.** Conjugating every operation of the smooth
`Z̄Z̄` merge circuit by `H` gives the rough merge of §17.3.3: the bridges are prepared in `|0⟩`
instead of `|+⟩`, the seam measures vertex (`X`) checks, the split reads the bridges in `Z`,
and the frame and every data fault become `Z`-type. On the patch registers its branch is the
Hadamard conjugate of the smooth one. -/
noncomputable def roughFinished (h : History m T) (o : Tape m T) (t : Fin m → F2) :
    Matrix (Early.Word m) (Early.Word m) ℂ :=
  hadP m * finished h o t * hadP m

/-- The ideal decoder of the rough merge: measure the inherited `X` checks, apply the
minimum-weight `Z` correction. -/
noncomputable def roughDecodeKraus (w : Early.OldWord m) : Matrix (Early.Word m) (Early.Word m) ℂ :=
  hadP m * decodeKraus w * hadP m

/-- The projector onto the eigenvalue `(-1)^b` of `X̄_L X̄_R` of the two dual patches. -/
noncomputable def xxProj (m : ℕ) (b : F2) : Matrix (Early.Word m) (Early.Word m) ℂ :=
  Pauli.measProj (Pauli.ofX (mask m)) b

theorem roughDecodeKraus_eq (w : Early.OldWord m) :
    roughDecodeKraus w =
      Pauli.toMatrix (Pauli.ofZ (Early.correction w)) * (hadP m * synProj w * hadP m) := by
  rw [roughDecodeKraus, decodeKraus, ← Matrix.mul_assoc, hadamardAll_mul_ofX, Matrix.mul_assoc,
    Matrix.mul_assoc, Matrix.mul_assoc]

theorem toMatrix_signed {ι : Type} [Fintype ι] [DecidableEq ι] (b : F2) (P : Pauli ι) :
    Pauli.toMatrix (Pauli.signed b P) = sgn b • Pauli.toMatrix P := by
  rcases F2.eq_zero_or_eq_one b with rfl | rfl
  · simp
  · simp [Pauli.toMatrix_neg]

theorem had_parityProj (b : F2) : hadP m * Split.parityProj m b * hadP m = xxProj m b := by
  have hZZ := logical_ZZ m
  simp only [Split.parityProj, hZZ, xxProj, Pauli.measProj, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hadamardAll_mul_self]
  rw [toMatrix_signed, toMatrix_signed, Matrix.mul_smul, Matrix.smul_mul, hadamardAll_mul_ofZ,
    Matrix.mul_assoc, hadamardAll_mul_self, Matrix.mul_one]

/-- **The outgoing state of the fault-tolerant `X̄X̄` (rough) merge.** The statement of
`ideal_decoded` for the Hadamard-dual circuit: below the decoding radius, the rough merge, its
noisy readout, the `Z` readout of the bridges with its `X` frame and the ideal `Z` correction
return the ideal post-measurement state `P^{XX}_b ψ` for the decoded eigenvalue `b` of
`X̄_L X̄_R`, on every input of the dual patches. -/
theorem rough_ideal_decoded (h : History m T) (o : Tape m T) (t : Fin m → F2)
    (w : Early.OldWord m) (radius : 2 * h.cost < distance m T) {ψ : Early.Word m → ℂ}
    (enc : hadP m *ᵥ ψ ∈ (incoming m).codeSpace) :
    roughDecodeKraus w *ᵥ (roughFinished h o t *ᵥ ψ) =
      if o = tape h (seed h o) ∧ w = Early.oldWord (outgoing h) then
        Split.scalar (seed h o + syndrome (lastData h)) t • (xxProj m (decode o) *ᵥ ψ)
      else 0 := by
  have key : roughDecodeKraus w * roughFinished h o t =
      hadP m * (decodeKraus w * finished h o t) * hadP m := by
    simp only [roughDecodeKraus, roughFinished, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (hadP m) (hadP m), hadamardAll_mul_self, Matrix.one_mul]
  rw [Matrix.mulVec_mulVec, key, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, ideal_decoded h o t w radius enc]
  split
  · rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← had_parityProj]
  · simp

/-- **The rough merge has the same parity threshold.** A history admits a nonzero rough branch
on a logical `X̄`-basis input of the dual patches whose decoded `X̄X̄` label is wrong exactly when
it is bad for the smooth merge; hence `Detector.failureMass_tendsto_zero` bounds the failure
probability of the decoded `X̄_L X̄_R` eigenvalue of the noisy rough merge as well. -/
theorem rough_bad_iff_branch (alg : Detector.Selection) (h : History m T) :
    Detector.Bad alg h ↔ ∃ (o : Tape m T) (t : Fin m → F2) (a b : F2),
      roughFinished h o t *ᵥ (hadP m *ᵥ basis m a b) ≠ 0 ∧ alg.label o ≠ a + b := by
  have hne (u : Early.Word m → ℂ) : hadP m *ᵥ u ≠ 0 ↔ u ≠ 0 := by
    constructor
    · intro hu h0; exact hu (by rw [h0, Matrix.mulVec_zero])
    · intro hu h0
      apply hu
      rw [← Matrix.one_mulVec u, ← hadamardAll_mul_self, ← Matrix.mulVec_mulVec]
      change hadP m *ᵥ (hadP m *ᵥ u) = 0
      rw [h0, Matrix.mulVec_zero]
  have hrough (o : Tape m T) (t : Fin m → F2) (a b : F2) :
      roughFinished h o t *ᵥ (hadP m *ᵥ basis m a b) =
        hadP m *ᵥ (finished h o t *ᵥ basis m a b) := by
    rw [roughFinished, Matrix.mulVec_mulVec, Matrix.mul_assoc, hadamardAll_mul_self,
      Matrix.mul_one, Matrix.mulVec_mulVec]
  simp only [hrough, hne]
  exact Detector.bad_iff_branch alg h

/-- **The ideal rough split instrument.** The Hadamard conjugate of the physical smooth
merge-and-split branch (bridges read in `Z`, the recorded `X` frame applied to both facing
rows) is the branch amplitude times the projector onto the measured `X̄_L X̄_R` eigenvalue. -/
theorem rough_split_branch (j : (Split.protocol m).Index) :
    hadP m * Split.protocolBranch j * hadP m =
      Split.scalar (Split.seamBits j) (Split.bridgeBits j) •
        xxProj m (∑ r, Split.seamBits j r) := by
  rw [Split.protocol_branch, Matrix.mul_smul, Matrix.smul_mul, had_parityProj]

end Rough

/-! ### Pairing the defects of a split consistently (Fig. 17.22) -/

section Pairing

/-- **Equivalent pairings (Fig. 17.22).** The correction that pairs the defects of the split
within each patch — the same prefix of outcomes on both facing columns
(`Split.frame_geometry`), every defect matched towards the first open end in both patches — and
the correction that pairs each defect with its mirror image across the cut (the outcome word
`t` on the cut qubits) together form a product of checks of the merged patch: they are
logically equivalent. -/
theorem pairing_equivalent (t : Fin m → F2) :
    Sum.elim (0 : OldZ m → F2) (Split.prefixParity t) ᵥ* surfaceMergeHZ m =
      Sum.elim (Split.frameMask t) t := by
  funext q
  simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Pi.zero_apply,
    zero_mul, Finset.sum_const_zero, zero_add, Sum.elim_inr]
  cases q with
  | inl q =>
    simp only [Split.frameMask, Sum.elim_inl]
    rfl
  | inr i =>
    simp only [Sum.elim_inr]
    calc ∑ r, Split.prefixParity t r * surfaceMergeHZ m (.inr r) (.inr i)
        = (openRepCheck m *ᵥ Split.prefixParity t) i :=
          Finset.sum_congr rfl fun _ _ => mul_comm ..
      _ = t i := congrFun (Split.gradient t) i

/-- The two pairings differ by a stabilizer of the merged patch. -/
theorem pairing_mem_C_Z (t : Fin m → F2) :
    Sum.elim (Split.frameMask t) t ∈ (surfaceMergeCode m).C_Z := by
  rw [surfaceMergeCode, CSSCode.ofCheck_C_Z, ← pairing_equivalent]
  exact LinearCode.mem_ofGenerator.2 ⟨_, rfl⟩

/-- **Inconsistent pairings are wrong.** Matching the defects of the right patch towards the
opposite end of the cut (the suffix of the outcomes instead of the prefix) while the left patch
keeps the prefix changes the correction by `(∑ t) Z̄_R`, the logical `Z` of the right patch
along its facing column, which anticommutes with `X̄_R` when the number of `-1` outcomes is
odd: "if we decide to match a defect on the left to the top boundary, we need to also match
the corresponding defect on the right to the top boundary". -/
theorem inconsistent_pairing (t : Fin m → F2) (r : Row m) :
    (Split.frameMask t + Sum.elim (0 : SurfaceQubit m → F2) ((∑ i, t i) • surfaceZLogLeft m))
        (.inr (.inl (r, 0))) = ∑ i with r.val ≤ i.val, t i ∧
      Sum.elim (0 : SurfaceQubit m → F2) ((∑ i, t i) • surfaceZLogLeft m) ⬝ᵥ
        Sum.elim (0 : SurfaceQubit m → F2) (surfaceXLog m) = ∑ i, t i := by
  constructor
  · rw [Pi.add_apply, Split.frame_geometry]
    simp only [Sum.elim_inr, Sum.elim_inl, ite_true, Pi.smul_apply, surfaceZLogLeft, smul_eq_mul,
      mul_one, Split.prefixParity]
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun i : Fin m => i.val < r.val) t]
    rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    exact Finset.sum_congr (by ext i; simp) fun _ _ => rfl
  · rw [sumElim_dotProduct_sumElim, zero_dotProduct, zero_add, smul_dotProduct,
      dotProduct_comm, surfaceXLog_dotProduct_surfaceZLogLeft, smul_eq_mul, mul_one]

end Pairing

end LatticeSurgery.Seam.Time
