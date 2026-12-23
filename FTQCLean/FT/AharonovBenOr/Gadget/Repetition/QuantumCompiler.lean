/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Repetition.XNoise

/-!
# Noise-resilient translation through every recursive call

The fanouts copy the same logical translation into each private column.
The syndrome gates erase only relative information. No sparsity is used
for this covariance identity. Sparsity will be used to identify the
decoded output support independently.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.Repetition.Quantum

open SupportedChannel

noncomputable section

variable {I O : Type} {m r : ℕ}

abbrev Field (m r : ℕ) := Address (width m) r → Model

def install (d : Field m r) : Devices m r := fun j => active (d j)

def child (d : Field m (r + 1)) (s : Slot m) : Field m r :=
  fun a => d (index m s, a)

def rowShift (a : I → Bool) (x : Rows I m r) : Rows I m r :=
  fun ij => slide (fun _ => a ij.1) (x ij)

def voteShift (a : I → Bool) (x : Votes I m r) : Votes I m r :=
  fun ij => slide (fun _ => a ij.1) (x ij)

theorem compile_cov [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    (e : I ↪ Fin m) (g : Gate I O) (f : Labels (width m) r) (d : Field m r)
    {a : I → Bool} {b : O → Bool} (h : Compatible g a b) :
    Cov (compile m r e g f (install d)).channel (slide a) (slide b) := by
  induction r generalizing I O with
  | zero => exact active_cov (d ()) g h f
  | succ r ih =>
    let A (ij : I × Fin m) :=
      compile m r (singletonAt ij.2) (fan m) (f (index m (.inl (e ij.1, ij.2))))
        (install (child d (.inl (e ij.1, ij.2))))
    let B (ij : I × Fin m) :=
      compile m r (Function.Embedding.refl _) (correct ij.2)
        (f (index m (.inr (.inl (e ij.1, ij.2)))))
        (install (child d (.inr (.inl (e ij.1, ij.2)))))
    let C (j : Fin m) := compile m r e g (f (index m (.inr (.inr j))))
      (install (child d (.inr (.inr j))))
    have ha : Cov (parallel A).channel (voteShift a) (rowShift a) :=
      Cov.parallel (K := fun i => (A i).channel)
        (fun ij => slide (fun _ => a ij.1)) (fun ij => slide (fun _ => a ij.1))
        (fun ij => ih _ _ _ _ (fan_compatible ij.2 (a ij.1)))
    have hb : Cov (parallel B).channel (rowShift a) (voteShift a) :=
      Cov.parallel (K := fun i => (B i).channel)
        (fun ij => slide (fun _ => a ij.1)) (fun ij => slide (fun _ => a ij.1))
        (fun ij => ih _ _ _ _ (correct_compatible ij.2 (a ij.1)))
    have hc : Cov (parallel C).channel (fun x j => slide a (x j)) (fun y j => slide b (y j)) :=
      Cov.parallel (K := fun i => (C i).channel) _ _ (fun j => ih _ _ _ _ h)
    have hu := ha.reindex (splitRows I m r) (Equiv.refl _) (f := slide a)
      (g := rowShift a) (fun _ => rfl) (fun _ => rfl)
    have hv := hb.reindex (transposeBank I m r) (Equiv.refl _) (f := rowShift a)
      (g := voteShift a) (fun _ => rfl) (fun _ => rfl)
    have hw := hc.reindex (feed I m r) (columns O m r) (f := voteShift a)
      (g := slide b) (fun _ => rfl) (fun _ => rfl)
    have hr : Function.Involutive (rowShift (m := m) (r := r) a) :=
      fun x => funext (fun ij => slide_involutive _ (x ij))
    have ht : Function.Involutive (voteShift (m := m) (r := r) a) :=
      fun x => funext (fun ij => slide_involutive _ (x ij))
    exact hu.comp (hv.comp hw ht) hr

end

end FTQCLean.AharonovBenOr.Repetition.Quantum
