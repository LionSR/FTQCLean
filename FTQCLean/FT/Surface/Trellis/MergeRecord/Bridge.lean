/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.MergeRecord.Crossing

/-!
# Moving the logical crossing to any row of the seam

Every odd seam profile occurs uniquely with a fixed incoming
logical X and a choice of translation on the freshly attached
plus bridges. In particular, each independent readout stream
can mask the same logical change. None of these Pauli translations
is charged as an additional physical error.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Merged.Deadline

open Memory.Extraction
open Noise (DataBits basis)

variable {m T : ℕ}

open Toric.Extraction (pauli_mul mul_pauli)

theorem parity_one (m : ℕ) : LatticeSurgery.Seam.mask m ⬝ᵥ line m = 1 := by
  have e : LatticeSurgery.Seam.syndrome (crossing m) = Pi.single 0 1 := by
    funext r
    have h := congrFun (crosses (m := m)) (.inr r)
    change LatticeSurgery.Seam.syndrome (crossing m) r = hit m (.inr r) at h
    simp [h, hit, target, Pi.single_apply]
  have h := record_parity (crossing m)
  rw [e] at h
  change _ = LatticeSurgery.Seam.mask m ⬝ᵥ line m at h
  rw [← h]
  simp [Pi.single_apply]

variable (a : Fin (m + 1))

def atRow : Check m := .inr a

def unitRow : Word m := Pi.single (atRow a) 1

theorem exists_bridge :
    ∃ g : Fin m → F2, LatticeSurgery.Seam.syndrome (Sum.elim (line m) g) = Pi.single a 1 :=
  (unique_bridge (line m) (Pi.single a 1) (by rw [parity_one]; simp [Pi.single_apply])).exists

noncomputable def raised : DataBits m := Sum.elim (line m) (exists_bridge a).choose

theorem hits : (checks m).sz.check *ᵥ raised a = unitRow a := by
  change surfaceMergeHZ m *ᵥ raised a = _
  funext j
  cases j with
  | inl c =>
    have e := congrFun (old (m := m)) c
    rw [show unitRow a (.inl c) = 0 by simp [unitRow, atRow]]
    have hz (i : Fin m) : surfaceMergeHZ m (.inl c) (.inr i) = 0 := by
      rcases c with ⟨_, _⟩|⟨_, _⟩ <;> rfl
    simpa only [Early.oldWord, Early.checks, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.submatrix_apply, raised, Sum.elim_inl, Sum.elim_inr, hz, zero_mul,
      Finset.sum_const_zero, add_zero, Pi.zero_apply] using e
  | inr c =>
    change LatticeSurgery.Seam.syndrome (raised a) c = _
    unfold raised
    rw [(exists_bridge a).choose_spec]
    simp [unitRow, atRow, Pi.single_apply]

theorem lift_line : attach m * shift (line m) = shift (raised a) * attach m := by
  ext y x
  rw [pauli_mul, mul_pauli]
  simp only [GenPauli.ofX_x, GenPauli.ofX_z, GenPauli.ofX_phase, zero_dotProduct, F2.sign,
    ZMod.val_zero, pow_zero, one_mul, mul_one, attach]
  change (if y ∘ Sum.inl = x + line m then _ else _) =
    (if y ∘ Sum.inl + line m = x then _ else _)
  exact if_ctx_congr (F2.vec_add_eq_iff ..).symm (fun _ => rfl) (fun _ => rfl)

end LatticeSurgery.Seam.Parallel.Merged.Deadline
