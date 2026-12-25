/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.SurfaceSeamTimeHistory

/-!
# Actual branches through the repeated seam and inherited Z measurements

Each X layer precedes a whole ideal commuting scan. Its report is then
classically relabelled. The first slice starts with the actual bridge
attachment, with no prior seam projection or known seam gauge. The last
slice has the same noisy readout rule as every earlier one.
-/

open Finset Matrix
open Toric.Extraction (pauli_mul mul_pauli bitSign)
open LatticeSurgery.Seam.Noise
open LatticeSurgery.Seam.Persistent (shift projector_shift)

namespace LatticeSurgery.Seam.Time

variable {m T : ℕ}

theorem xor_iff {Q : Type} (a b c : Q → F2) : a + b = c ↔ a = c + b := by
  constructor <;> intro h
  · rw [← h,add_assoc,F2.vec_add_self,add_zero]
  · rw [h,add_assoc,F2.vec_add_self,add_zero]

private theorem syn_add (x y : DataBits m) : syndrome (x + y) = syndrome x + syndrome y :=
  funext fun _ => dotProduct_add ..

private theorem attach_shift (v : DataBits m) :
    shift v * attach m = attach m * shift (patch v) := by
  ext y x
  rw [pauli_mul,mul_pauli]
  simp only [GenPauli.ofX_x,GenPauli.ofX_z,GenPauli.ofX_phase,zero_dotProduct,bitSign,
    ZMod.val_zero,pow_zero,one_mul,mul_one,attach]
  change (if patch y + patch v = x then _ else _) = _
  exact if_ctx_congr (xor_iff ..) (fun _ => rfl) (fun _ => rfl)

/-- Pull any patch/bridge bit flip through a seam branch. Bridge plus
preparation absorbs its input translation. No phases have been discarded. -/
theorem shift_ideal (v : DataBits m) (s : Rows m) :
    shift v * ideal s = ideal (s + syndrome v) * shift (patch v) := by
  ext y x
  rw [pauli_mul,mul_pauli]
  simp only [ideal,branch_apply,ideal_record,GenPauli.ofX_x,GenPauli.ofX_z,GenPauli.ofX_phase,
    zero_dotProduct,bitSign,ZMod.val_zero,pow_zero,one_mul,mul_one,syn_add]
  change (if syndrome y + syndrome v = s ∧ patch y + patch v = x then _ else _) = _
  exact if_ctx_congr (and_congr (xor_iff ..) (xor_iff ..)) (fun _ => rfl) (fun _ => rfl)

theorem reread_attach (s : Rows m) : reread s * attach m = ideal s := by
  ext y x
  rw [reread_eq,diagonal_mul]
  simp only [attach,ideal,branch_apply,ideal_record]
  split_ifs <;> simp_all

/-- A physical scan with true ancilla outcomes z (before report flips). -/
noncomputable def observe (z : Rec m) := Early.scanRows univ.toList (z ∘ Sum.inl) *
  reread (z ∘ Sum.inr)

/-- Cumulative X transported to the input of the shifted seam branch. -/
noncomputable def state (s : Rows m) (v : DataBits m) :=
  ideal (s + syndrome v) * shift (patch v)

private theorem bulk_apply (w : Early.OldWord m) (b : Rows m) (p : Early.Word m)
    {ψ : Early.Word m → ℂ} (enc : ψ ∈ (incoming m).codeSpace) :
    Early.scanRows univ.toList w *ᵥ (ideal b *ᵥ (shift p *ᵥ ψ)) =
      if w = Early.oldWord p then ideal b *ᵥ (shift p *ᵥ ψ) else 0 := by
  rw [Early.scanRows_error _ _ _ _ enc]
  simp only [Finset.mem_toList,mem_univ,forall_const,← funext_iff]

private theorem eq_expected (z : Rec m) (s : Rows m) (v : DataBits m) :
    z = expected s v ↔ z ∘ Sum.inl = Early.oldWord (patch v) ∧ z ∘ Sum.inr = s + syndrome v := by
  constructor
  · rintro rfl; exact ⟨rfl,rfl⟩
  · rintro ⟨l,r⟩
    funext j
    cases j with
    | inl i => exact congrFun l i
    | inr i => exact congrFun r i

theorem observe_state (z : Rec m) (s : Rows m) (v : DataBits m)
    {ψ : Early.Word m → ℂ} (enc : ψ ∈ (incoming m).codeSpace) :
    observe z *ᵥ (state s v *ᵥ ψ) = if z = expected s v then state s v *ᵥ ψ else 0 := by
  rw [observe,state,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec _ (reread _),reread_ideal]
  by_cases seam : z ∘ Sum.inr = s + syndrome v
  · rw [ite_eq_left seam,bulk_apply _ _ _ enc]
    exact if_ctx_congr (by simp only [eq_expected,seam,and_true]) (fun _ => rfl) (fun _ => rfl)
  · rw [ite_eq_right seam,ite_eq_right (fun h => seam ((eq_expected ..).mp h).2)]
    simp

theorem advance (u v : DataBits m) (s : Rows m) :
    shift u * state s v = state s (u + v) := by
  rw [state,← Matrix.mul_assoc,shift_ideal,Matrix.mul_assoc,state,syn_add,
    ← map_mul,← GenPauli.ofX_add]
  simp only [add_assoc,add_comm (syndrome u) (syndrome v)]
  rfl

/-- The actual unnormalized merged-data operator through slice i. -/
noncomputable def through (h : History m T) (o : Tape m T) (i : Fin (T + 1)) :=
  Fin.induction (motive := fun _ => Matrix (DataBits m) (Early.Word m) ℂ)
    (observe (o 0 + h.flip 0) * (shift (h.data 0) * attach m))
    (fun j A => observe (o j.succ + h.flip j.succ) * (shift (h.data j.succ) * A)) i

/-- Invert the first noisy report given a fault history; this latent word
is a proof variable and is never provided to the decoder. -/
def seed (h : History m T) (o : Tape m T) : Rows m :=
  (o 0 + h.flip 0) ∘ Sum.inr + syndrome (h.data 0)

private theorem seed_first (h : History m T) (o : Tape m T) :
    seed h o + syndrome (h.data 0) = (o 0 + h.flip 0) ∘ Sum.inr := by
  rw [seed,add_assoc,F2.vec_add_self,add_zero]

theorem seed_tape (h : History m T) (s : Rows m) : seed h (tape h s) = s := by
  simp only [seed,tape,accumulated_zero,add_assoc,F2.vec_add_self,add_zero]
  change (s + syndrome (h.data 0)) + syndrome (h.data 0) = s
  rw [add_assoc,F2.vec_add_self,add_zero]

theorem through_apply (h : History m T) (o : Tape m T) (i : Fin (T + 1))
    {ψ : Early.Word m → ℂ} (enc : ψ ∈ (incoming m).codeSpace) :
    through h o i *ᵥ ψ = if ∀ j ≤ i, o j = tape h (seed h o) j then
      state (seed h o) (accumulated h i) *ᵥ ψ else 0 := by
  induction i using Fin.induction with
  | zero =>
    let z := o 0 + h.flip 0
    change (observe z * (shift (h.data 0) * attach m)) *ᵥ ψ = _
    have first : observe z * (shift (h.data 0) * attach m) =
        Early.scanRows univ.toList (z ∘ Sum.inl) *
          (ideal (z ∘ Sum.inr) * shift (patch (h.data 0))) := by
      rw [attach_shift,observe,← reread_attach]
      simp only [Matrix.mul_assoc]
    rw [first,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
      bulk_apply _ _ _ enc,accumulated_zero,state,seed_first,← Matrix.mulVec_mulVec]
    have cond : (z ∘ Sum.inl = Early.oldWord (patch (h.data 0))) ↔ o 0 = tape h (seed h o) 0 := by
      rw [tape,accumulated_zero,← xor_iff,eq_expected,seed_first]
      simp [z]
    apply if_ctx_congr _ (fun _ => rfl) (fun _ => rfl)
    simpa only [nonpos_iff_eq_zero,forall_eq] using cond
  | succ j ih =>
    change (observe _ * (shift (h.data j.succ) * through h o j.castSucc)) *ᵥ ψ = _
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,ih,accumulated_succ]
    split
    · rename_i prev
      rw [Matrix.mulVec_mulVec _ (shift _),advance,observe_state _ _ _ enc]
      apply if_ctx_congr _ (fun _ => rfl) (fun _ => rfl)
      rw [xor_iff,← accumulated_succ h j]
      change o j.succ = tape h (seed h o) j.succ ↔ _
      constructor
      · intro last k le
        by_cases eq : k = j.succ
        · simpa [eq] using last
        · exact prev k (Fin.le_castSucc_iff.mpr (lt_of_le_of_ne le eq))
      · exact fun ok => ok _ le_rfl
    · rename_i bad
      have step : j.castSucc ≤ j.succ := (Fin.le_castSucc_iff.mp le_rfl).le
      rw [ite_eq_right (fun ok => bad (fun k le => ok k (le.trans step)))]
      simp

end LatticeSurgery.Seam.Time
