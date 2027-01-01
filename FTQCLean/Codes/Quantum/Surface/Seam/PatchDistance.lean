/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Decoding
import FTQCLean.Codes.Quantum.Surface.Seam.BulkSignal

/-!
# Decoding initial patch X errors from the inherited Z checks

Use the original patch check matrices on the two sides of the open ZZ merge.
Their joint minimum-weight correction has total Hamming cost on both patches.
The relevant distance is the X distance of each incoming patch.
-/

open Matrix Finset

namespace LatticeSurgery.Seam.Early

variable {m : ℕ}

abbrev Word (m : ℕ) := Patches m → F2
abbrev OldWord (m : ℕ) := OldZ m → F2

/-- The actual inherited rows, restricted to the two input data registers. -/
def checks (m : ℕ) : Matrix (OldZ m) (Patches m) F2 :=
  (surfaceMergeHZ m).submatrix Sum.inl Sum.inl

abbrev oldWord (e : Word m) := checks m *ᵥ e

/-- Finite minimum-weight reference decoder. Its only input is the observed
inherited word. On an inaccessible syndrome the library decoder returns zero. -/
noncomputable def correction (w : OldWord m) : Word m :=
  LinearCode.minWeightDecoder (checks m) w

theorem correction_spec (e : Word m) :
    oldWord (correction (oldWord e)) = oldWord e ∧
    hammingNorm (correction (oldWord e)) ≤ hammingNorm e :=
  ⟨LinearCode.mulVec_minWeightDecoder ⟨e,rfl⟩, LinearCode.hammingNorm_minWeightDecoder_le rfl⟩

/-- Left and right blocks are the existing open HGP checks, including both endpoints. -/
theorem oldWord_blocks (e : Word m) :
    oldWord e = Sum.elim
      (hgpHZ (openRepCheck m) (openRepCheck m) *ᵥ (e ∘ Sum.inl))
      (hgpHZ (openRepCheck m) (openRepCheck m) *ᵥ (e ∘ Sum.inr)) := by
  funext j
  rcases j with ⟨r,c⟩|⟨r,c⟩ <;>
    simp [oldWord,checks,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,surfaceMergeHZ]

private theorem weight_blocks (v : Word m) :
    hammingNorm v = hammingNorm (v ∘ Sum.inl) + hammingNorm (v ∘ Sum.inr) := by
  simp [hammingNorm,Finset.card_filter,Fintype.sum_sum_type]

private theorem patch_small (x : SurfaceQubit m → F2)
    (ker : hgpHZ (openRepCheck m) (openRepCheck m) *ᵥ x = 0) (small : hammingNorm x < m + 1) :
    x ∈ (surfaceCode m).C_X := by
  have d : (surfaceCode m).XDistGE (m + 1) :=
    CSSCode.le_xDistance_iff.mp (by rw [xDistance_surfaceCode])
  apply d x _ small
  rwa [surfaceCode,CSSCode.hgp,CSSCode.ofCheck_C_Z,LinearCode.dual_ofGenerator,
    LinearCode.mem_ofCheck]

/-- Different equally valid explanations can differ by physical stabilizers.
Both component residuals are in their original X stabilizer spaces. -/
theorem residual_blocks (e c : Word m) (same : oldWord c = oldWord e)
    (small : hammingNorm (c + e) < m + 1) :
    ((c + e) ∘ Sum.inl) ∈ (surfaceCode m).C_X ∧
    ((c + e) ∘ Sum.inr) ∈ (surfaceCode m).C_X := by
  have ker : oldWord (c + e) = 0 := by
    change checks m *ᵥ (c + e) = 0
    rw [Matrix.mulVec_add]
    change oldWord c + oldWord e = 0
    rw [same,F2.vec_add_self]
  rw [oldWord_blocks] at ker
  rw [weight_blocks] at small
  exact ⟨patch_small _ (funext fun i => congrFun ker (.inl i)) (by omega),
    patch_small _ (funext fun i => congrFun ker (.inr i)) (by omega)⟩

/-- A subdistance same-syndrome difference has positive stabilizer phase
and zero joint logical parity shift. -/
theorem residual_trivial (e c : Word m) (same : oldWord c = oldWord e)
    (small : hammingNorm (c + e) < m + 1) :
    Pauli.ofX (c + e) ∈ incoming m ∧ mask m ⬝ᵥ c = mask m ⬝ᵥ e := by
  obtain ⟨hl,hr⟩ := residual_blocks e c same small
  constructor
  · refine StabCode.mem_sumBlock.mpr ⟨_,CSSCode.ofX_mem_toStabCode hl,_,
      CSSCode.ofX_mem_toStabCode hr,?_⟩
    ext1
    · funext q; cases q <;> rfl
    · funext q; cases q <;> rfl
    · rfl
  · have left := LinearCode.mem_dual.mp (surfaceZLogRight_mem_dual_C_X m) _ hl
    have right := LinearCode.mem_dual.mp (surfaceZLogLeft_mem_dual_C_X m) _ hr
    have zero : mask m ⬝ᵥ (c + e) = 0 := by
      rw [dotProduct_comm]
      simpa [mask,dotProduct,Fintype.sum_sum_type] using congrArg₂ (·+·) left right
    rw [dotProduct_add] at zero
    exact CharTwo.add_eq_zero.mp zero

/-- Any consistent estimate no heavier than the true error works in the
strict radius, regardless of ties in the minimum-weight problem. -/
theorem bounded_residual (e c : Word m) (same : oldWord c = oldWord e)
    (cost : hammingNorm c ≤ hammingNorm e) (radius : 2 * hammingNorm e < m + 1) :
    Pauli.ofX (c + e) ∈ incoming m ∧ mask m ⬝ᵥ c = mask m ⬝ᵥ e :=
  residual_trivial e c same ((hammingNorm_add_le c e).trans_lt (by omega))

/-- An undetected early X that changes joint parity costs at least one patch
distance. A shortest horizontal logical on the left patch attains the bound. -/
theorem undetected_distance (m : ℕ) :
    (∀ e : Word m, oldWord e = 0 → mask m ⬝ᵥ e = 1 → m + 1 ≤ hammingNorm e) ∧
    ∃ e : Word m, oldWord e = 0 ∧ mask m ⬝ᵥ e = 1 ∧ hammingNorm e = m + 1 := by
  constructor
  · intro e ker flip
    by_contra! small
    have h := (residual_trivial e 0 (by simpa [oldWord] using ker.symm)
      (by simpa using small)).2
    simp [flip] at h
  · refine ⟨Sum.elim (surfaceXLog m) 0,?_,?_,?_⟩
    · have ker := surfaceXLog_mem_dual_C_Z m
      rw [surfaceCode,CSSCode.hgp,CSSCode.ofCheck_C_Z,LinearCode.dual_ofGenerator,
        LinearCode.mem_ofCheck] at ker
      rw [oldWord_blocks]
      funext j
      cases j with
      | inl i => exact congrFun ker i
      | inr i => simp [Matrix.mulVec,dotProduct,Function.comp_def]
    · have h := surfaceXLog_dotProduct_surfaceZLogRight m
      rw [dotProduct_comm]
      simpa [mask,dotProduct,Fintype.sum_sum_type] using h
    · unfold hammingNorm
      rw [Finset.card_filter]
      simp only [surfaceXLog,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
        Fintype.sum_prod_type,Pi.zero_apply]
      simp [Finset.sum_ite_irrel]

/-- The estimate reproduces the total shift of the measured seam parity
even when it differs from the physical error on individual seam rows. -/
theorem parity_shift_recovered (e : Word m) (radius : 2 * hammingNorm e < m + 1) :
    mask m ⬝ᵥ correction (oldWord e) = ∑ r, syndrome (Sum.elim e (0 : Fin m → F2)) r := by
  rw [record_parity]
  exact (bounded_residual _ _ (correction_spec e).1 (correction_spec e).2 radius).2

end LatticeSurgery.Seam.Early
