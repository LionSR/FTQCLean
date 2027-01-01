/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.MergeRecord.Covariance
import FTQCLean.FT.Surface.Trellis.MergeRecord.Bridge

/-!
# Paired records under opposite deterministic logical inputs

Toggle the physical readout on the crossing in the first w
rounds. For all later rounds, change the private record instead.
The measured prefix is identical and the final branch masses
agree exactly. No assumption about the other faults enters.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Merged.Deadline

open Memory.Extraction
open Noise (DataBits basis)

variable {m T : ℕ}

variable (j₀ : Fin (m + 1))

def early (w : ℕ) (i : Fin (T + 1)) : Word m :=
  if i.val < w then unitRow j₀ else 0

def late (w : ℕ) (i : Fin (T + 1)) : Word m :=
  if i.val < w then 0 else unitRow j₀

def relabel (w : ℕ) (o : Reports m T) : Reports m T :=
  fun i => ((o i).1 + late j₀ w i, (o i).2)

theorem involutive (w : ℕ) : Function.Involutive (relabel (T := T) j₀ w) := by
  intro o
  funext i
  simp [relabel, add_assoc, F2.vec_add_self]

def twin (T w : ℕ) : Reports m T ≃ Reports m T := (involutive j₀ w).toPerm

def Commits (w : ℕ) (D : Reports m T → F2) : Prop :=
  ∀ o r, (∀ i : Fin (T + 1), i.val < w → o i = r i) → D o = D r

theorem fixed {w : ℕ} {D : Reports m T → F2} (h : Commits w D) (o : Reports m T) :
    D (twin j₀ T w o) = D o := by
  apply h
  intro i hi
  change relabel j₀ w o i = _
  simp [relabel, late, hi]

noncomputable def channel (f : Ledger m T) (o : Reports m T) :=
  runPrefix (attach m) (native f) o (Fin.last T)

scoped instance readings : Fintype (Reading m) := instFintypeProd _ _

noncomputable scoped instance sheets : Fintype (Reports m T) := by
  change Fintype (Fin (T + 1) → Reading m)
  infer_instance

theorem complete (f : Ledger m T) : Kraus.IsTP (channel f) :=
  tp_runPrefix _ (LatticeSurgery.Seam.attach_isometry m) _ (round_tp f)

variable {w : ℕ} {f g : Ledger m T}

def Paired (w : ℕ) (f g : Ledger m T) :=
  ∀ i, Response (checks m) (atRound f i) (atRound g i) (early j₀ w i)

theorem move (h : Paired j₀ w f g) (o : Reports m T) (i : Fin (T + 1)) :
    ∃ b, shift (raised j₀) * runPrefix (attach m) (native f) o i =
      F2.sign ℂ b • (runPrefix (attach m) (native g) (relabel j₀ w o) i * shift (line m)) := by
  have step (j) : ∃ b, shift (raised j₀) * native f j (o j) =
      F2.sign ℂ b • (native g j (relabel j₀ w o j) * shift (raised j₀)) := by
    apply translate _ (h j)
    rw [hits]
    unfold early late
    split <;> simp
  induction i using Fin.induction with
  | zero =>
    obtain ⟨b, hb⟩ := step 0
    refine ⟨b, ?_⟩
    simp only [runPrefix, Fin.induction_zero]
    rw [← Matrix.mul_assoc, hb, Matrix.smul_mul, Matrix.mul_assoc,
      ← lift_line, Matrix.mul_assoc]
  | succ j ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := step j.succ
    refine ⟨b + a, ?_⟩
    change _ * (native _ _ _ * runPrefix _ _ _ j.castSucc) =
      _ • ((native _ _ _ * runPrefix _ _ _ j.castSucc) * _)
    rw [← Matrix.mul_assoc, hb, Matrix.smul_mul, Matrix.mul_assoc, ha,
      Matrix.mul_smul, smul_smul, sign_add, Matrix.mul_assoc]

noncomputable def born (f : Ledger m T) (b : F2) (o : Reports m T) :=
  mass (channel f o *ᵥ basis m b 0)

theorem same (h : Paired j₀ w f g) (o : Reports m T) :
    born g 1 (twin j₀ T w o) = born f 0 o := by
  obtain ⟨a, e⟩ := move j₀ h o (Fin.last T)
  have iso : (shift (raised j₀))ᴴ * shift (raised j₀) = 1 := by
    simpa only [Bell.pa, CodeGrowth.W, zph_zero, Matrix.mul_one] using
      Bell.pa_iso (raised j₀, 0)
  have t : (F2.sign ℂ a).normSq = 1 := by simp [F2.sign]
  unfold born channel
  conv_rhs =>
    rw [← Register.mass_isometry iso, Matrix.mulVec_mulVec, e, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec, input, mass_smul, t, one_mul]
  rfl

end LatticeSurgery.Seam.Parallel.Merged.Deadline
