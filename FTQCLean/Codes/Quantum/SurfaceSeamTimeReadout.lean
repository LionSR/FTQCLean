/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.SurfaceSeamTimeBranch
import FTQCLean.Codes.Quantum.SurfaceSeamTimeDistance

/-!
# Incoming parity and outgoing state after the physical split

The final ancilla reports are noisy; the bridge X read and its recorded Z
frame are ideal. A charged final patch X can follow that frame. It cannot
change the observations, but it can change the returned logical state.
-/

open Matrix Finset
open Toric.Extraction (bitSign)
open LatticeSurgery.Seam.Noise
open LatticeSurgery.Seam.Persistent (shift projector_shift)

namespace LatticeSurgery.Seam.Time

variable {m T : ℕ}

abbrev lastData (h : History m T) := accumulated h (Fin.last T)
def outgoing (h : History m T) := h.terminal + patch (lastData h)

noncomputable def finished (h : History m T) (o : Tape m T) (t : Fin m → F2) :=
  shift h.terminal * (Pauli.toMatrix (Split.frame t) * (bridgeRead t * through h o (Fin.last T)))

private theorem split_state (v : DataBits m) (s : Rows m) (t : Fin m → F2) (u : Early.Word m) :
    shift u * (Pauli.toMatrix (Split.frame t) * (bridgeRead t * state s v)) =
      Split.scalar (s + syndrome v) t • (shift (u + patch v) * Split.parityProj m (bit s)) := by
  have slide : Split.parityProj m (bit (s + syndrome v)) * shift (patch v) =
      shift (patch v) * Split.parityProj m (bit s) := by
    rw [Split.parityProj,Split.parityProj,logical_ZZ,projector_shift,seam_bit,add_assoc,
      F2.add_self,add_zero]
  have split := Early.split_once (s + syndrome v) t
  unfold bit at slide
  rw [state,← Matrix.mul_assoc (bridgeRead t),
    ← Matrix.mul_assoc (Pauli.toMatrix (Split.frame t)),split,
    Matrix.smul_mul,Matrix.mul_smul,slide,← Matrix.mul_assoc,← map_mul,← GenPauli.ofX_add]
  rfl

/-- All classical transcripts and all encoded input amplitudes. A compatible
branch retains a residual outgoing X in addition to the logical projection. -/
theorem finished_apply (h : History m T) (o : Tape m T) (t : Fin m → F2)
    {ψ : Early.Word m → ℂ} (enc : ψ ∈ (incoming m).codeSpace) :
    finished h o t *ᵥ ψ = if o = tape h (seed h o) then
      Split.scalar (seed h o + syndrome (lastData h)) t •
        (shift (outgoing h) *ᵥ (Split.parityProj m (bit (seed h o)) *ᵥ ψ)) else 0 := by
  have iff : (∀ j ≤ Fin.last T, o j = tape h (seed h o) j) ↔ o = tape h (seed h o) := by
    simpa only [Fin.le_last,forall_const] using (funext_iff (f := o) (g := tape h (seed h o))).symm
  rw [finished,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    through_apply _ _ _ enc]
  by_cases fit : o = tape h (seed h o)
  · rw [ite_eq_left (iff.mpr fit),ite_eq_left fit]
    simp only [Matrix.mulVec_mulVec]
    rw [split_state,Matrix.smul_mulVec]
    rfl
  · rw [ite_eq_right (mt iff.mp fit),ite_eq_right fit]
    simp

theorem finished_tape (h : History m T) (s : Rows m) (t : Fin m → F2)
    {ψ : Early.Word m → ℂ} (enc : ψ ∈ (incoming m).codeSpace) :
    finished h (tape h s) t *ᵥ ψ = Split.scalar (s + syndrome (lastData h)) t •
      (shift (outgoing h) *ᵥ (Split.parityProj m (bit s) *ᵥ ψ)) := by
  rw [finished_apply _ _ _ enc,seed_tape,ite_eq_left rfl]

private theorem shift_ne_zero (p : Early.Word m) {ψ : Early.Word m → ℂ} (nz : ψ ≠ 0) :
    shift p *ᵥ ψ ≠ 0 := by
  intro z
  apply nz
  funext x
  have eq := congrFun z (x + p)
  simpa only [translate,add_sub_cancel_right,Pi.zero_apply] using eq

theorem basis_support (h : History m T) (o : Tape m T) (t : Fin m → F2) (a b : F2) :
    finished h o t *ᵥ basis m a b ≠ 0 ↔ o = tape h (seed h o) ∧ bit (seed h o) = a + b := by
  rw [finished_apply _ _ _ (Persistent.basis_encoded m a b)]
  by_cases fit : o = tape h (seed h o)
  · rw [ite_eq_left fit,and_iff_right fit]
    simp only [Split.parityProj,basis,zzMerge_action_on_basis]
    split
    · rename_i ok
      simp only [← ok,ne_eq,iff_true]
      apply smul_ne_zero
      · simp [Split.scalar,Split.globalSign,bitSign]
      · apply shift_ne_zero
        intro z
        have hz := Persistent.basis_mass m a b
        change basis m a b = 0 at z
        simp [z] at hz
    · rename_i bad
      simp [Ne.symm bad]
  · simp [fit]

/-- Exact incoming parity on every nonzero physical basis branch. A noisy
inherited or seam read in the final round is charged like any other. -/
theorem decode_branch (h : History m T) (o : Tape m T) (t : Fin m → F2) (a b : F2)
    (radius : 2 * h.cost < distance m T) (nz : finished h o t *ᵥ basis m a b ≠ 0) :
    decode o = a + b := by
  obtain ⟨fit,p⟩ := (basis_support ..).mp nz
  exact (congrArg decode fit).trans ((decode_tape h _ radius).trans p)

/-- Below the decoding radius, the classical label is the ideal projection
on every column of an arbitrary encoded patch/reference input. The same
unobserved outgoing X still acts on those columns. -/
theorem decoded_reference {R : Type} (Ψ : Matrix (Early.Word m) R ℂ)
    (enc : ∀ j, Ψ.col j ∈ (incoming m).codeSpace) (h : History m T) (o : Tape m T)
    (t : Fin m → F2) (radius : 2 * h.cost < distance m T) :
    finished h o t * Ψ = if o = tape h (seed h o) then
      Split.scalar (seed h o + syndrome (lastData h)) t •
        (shift (outgoing h) * (Split.parityProj m (decode o) * Ψ)) else 0 := by
  ext x j
  have eq := congrFun (finished_apply h o t (enc j)) x
  split
  · rename_i fit
    have tag := (congrArg decode fit).trans (decode_tape _ _ radius)
    rw [ite_eq_left fit] at eq
    rw [tag,← Matrix.mul_assoc]
    rw [Matrix.mulVec_mulVec] at eq
    exact eq
  · rename_i bad
    rw [ite_eq_right bad] at eq
    exact eq

/-- Opposite incoming logical labels on a common positive-mass transcript
cost at least the stated distance across both histories. -/
theorem physical_lower (h k : History m T) (o : Tape m T) (t : Fin m → F2) (a b c d : F2)
    (l : finished h o t *ᵥ basis m a b ≠ 0) (r : finished k o t *ᵥ basis m c d ≠ 0)
    (ne : a + b ≠ c + d) : distance m T ≤ h.cost + k.cost := by
  obtain ⟨hx,hp⟩ := (basis_support ..).mp l
  obtain ⟨kx,kp⟩ := (basis_support ..).mp r
  by_contra! small
  exact ne (hp.symm.trans ((pair_bound _ _ _ _ (hx.symm.trans kx) small).trans kp))

/-- Every bridge X word is possible in both experiments attaining the
bound. One of the histories is fault-free. -/
theorem physical_upper (m T : ℕ) : ∃ (h : History m T) (o : Tape m T) (a b : F2),
    h.cost = distance m T ∧ a ≠ b ∧ ∀ t : Fin m → F2,
      finished h o t *ᵥ basis m a 0 ≠ 0 ∧ finished (quiet m T) o t *ᵥ basis m b 0 ≠ 0 := by
  obtain ⟨h,s,u,eq,ne,cost⟩ := sharp m T
  refine ⟨h,tape h s,bit s,bit u,cost,ne,fun t => ⟨?_,?_⟩⟩
  · rw [basis_support,seed_tape]; simp
  · rw [eq,basis_support,seed_tape]; simp

end LatticeSurgery.Seam.Time
