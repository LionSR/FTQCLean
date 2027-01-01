/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Toric.SpacetimeDecoding

/-!
# Repeated toric star and plaquette records for physical Pauli histories

Each noisy interval applies its data Pauli before measuring all commuting stars and
plaquettes. Readout bits can flip independently in the two families. The reference is
a known codespace state; no data or readout fault occurs in the closing measurement.
-/

namespace Toric.Spacetime

variable {L T : ℕ}

/-- Relabel a complete plaquette-sector history as a vertex-sector history on the dual torus. -/
def dualHistory (f : History L T) : History L T :=
  ⟨fun t => dualChain (f.data t), fun t => f.readout t ∘ Prod.swap⟩

@[simp] theorem dualHistory_involutive (f : History L T) : dualHistory (dualHistory f) = f := by
  cases f
  simp [dualHistory, Function.comp_def]

@[simp] theorem cost_dualHistory (h v : ℕ) (f : History L T) :
    cost h v (dualHistory f) = cost h v f := by
  have same (t : Fin T) : hammingNorm (f.readout t ∘ Prod.swap) = hammingNorm (f.readout t) :=
    hammingNorm_comp_equiv (Equiv.prodComm _ _) _
  simp only [cost, dualHistory, hammingNorm_dualChain, same]

theorem project_dualHistory (f : History L T) :
    project (dualHistory f) = dualChain (project f) := by
  funext q
  simp [project, dualHistory, dualChain, Finset.sum_apply]

/-- Physical increments retain their scalar phases. The two readout blocks share a time index. -/
structure PauliRun (L T : ℕ) where
  data : Fin T → Pauli (Edge L)
  readout : Fin T → Site L ⊕ Site L → F2

namespace PauliRun

def starHistory (f : PauliRun L T) : History L T :=
  ⟨fun t => (f.data t).z, fun t v => f.readout t (.inl v)⟩

/-- X increments and plaquette flips, in their original physical coordinates. -/
def faceHistory (f : PauliRun L T) : History L T :=
  ⟨fun t => (f.data t).x, fun t v => f.readout t (.inr v)⟩

/-- Ordered accumulated Pauli, with later faults multiplying earlier ones on the left. -/
def errorAt (f : PauliRun L T) (t : Fin (T + 2)) : Pauli (Edge L) :=
  (Fin.partialProd (fun i => MulOpposite.op (Fin.snoc f.data 1 i)) t).unop

@[simp] theorem errorAt_initial (f : PauliRun L T) : f.errorAt 0 = 1 := by simp [errorAt]

theorem errorAt_succ (f : PauliRun L T) (t : Fin (T + 1)) :
    f.errorAt t.succ =
      Fin.snoc (α := fun _ => Pauli (Edge L)) f.data 1 t * f.errorAt t.castSucc := by
  simp [errorAt, Fin.partialProd_succ]

private theorem component_errorAt (f : PauliRun L T) (g : Pauli (Edge L) → Edge L → F2)
    (one : g 1 = 0) (mul : ∀ P Q, g (P * Q) = g P + g Q) (k : Fin (T + 2)) :
    g (f.errorAt k) = Fin.partialSum (Fin.snoc (fun t => g (f.data t)) 0) k := by
  induction k using Fin.inductionOn with
  | zero => simp [one]
  | succ t ih =>
    rw [errorAt_succ, mul, ih, Fin.partialSum_succ, add_comm]
    congr 1
    cases t using Fin.lastCases <;> simp [one]

theorem x_errorAt (f : PauliRun L T) (k : Fin (T + 2)) :
    (f.errorAt k).x = accumulated f.faceHistory k :=
  component_errorAt f _ rfl GenPauli.mul_x k

theorem z_errorAt (f : PauliRun L T) (k : Fin (T + 2)) :
    (f.errorAt k).z = accumulated f.starHistory k :=
  component_errorAt f _ rfl GenPauli.mul_z k

private theorem dual_x_errorAt (f : PauliRun L T) (k : Fin (T + 2)) :
    dualChain (f.errorAt k).x = accumulated (dualHistory f.faceHistory) k :=
  component_errorAt f (fun P => dualChain P.x) rfl (fun _ _ => rfl) k

/-- The Pauli remaining on physical qubits at the perfect terminal round. -/
def finalError (f : PauliRun L T) := f.errorAt (Fin.last (T + 1))

private theorem accumulated_final (f : History L T) :
    accumulated f (Fin.last (T + 1)) = project f := by
  unfold accumulated Fin.partialSum
  rw [List.take_of_length_le (by simp), Fin.sum_ofFn, Fin.sum_univ_castSucc]
  simp [project]

@[simp] theorem finalError_x (f : PauliRun L T) : f.finalError.x = project f.faceHistory :=
  (x_errorAt f _).trans (accumulated_final _)

@[simp] theorem finalError_z (f : PauliRun L T) : f.finalError.z = project f.starHistory :=
  (z_errorAt f _).trans (accumulated_final _)

/-- Physical raw record indexed by check family and physical site. -/
def raw (hL : 2 ≤ L) (f : PauliRun L T) (k : Fin (T + 2)) : Site L ⊕ Site L → F2 :=
  Pauli.syndrome (checks hL) (f.errorAt k) +
    Fin.cons (α := fun _ => Site L ⊕ Site L → F2) 0 (Fin.snoc f.readout 0) k

@[simp] theorem raw_final (hL : 2 ≤ L) (f : PauliRun L T) :
    raw hL f (Fin.last (T + 1)) = Pauli.syndrome (checks hL) f.finalError := by
  simp only [raw, Fin.cons_snoc_eq_snoc_cons, Fin.snoc_last, add_zero, finalError]

private theorem readout_apply {α β : Type*} (r : Fin T → β → F2) (a : α → β)
    (k : Fin (T + 2)) (v : α) :
    Fin.cons (α := fun _ => β → F2) 0 (Fin.snoc r 0) k (a v) =
      Fin.cons (α := fun _ => α → F2) 0 (Fin.snoc (fun t => r t ∘ a) 0) k v := by
  cases k using Fin.cases with
  | zero => rfl
  | succ k => cases k using Fin.lastCases <;> simp [Function.comp_def]

theorem raw_star (hL : 2 ≤ L) (f : PauliRun L T) (k : Fin (T + 2)) (v : Site L) :
    raw hL f k (.inl v) = record f.starHistory k v := by
  simp only [raw, syndrome_checks, Pi.add_apply, Sum.elim_inl, z_errorAt, record]
  exact congrArg (_ + ·) (readout_apply f.readout Sum.inl k v)

/-- Plaquette commutation bits of the chronological physical Pauli product, with noisy
readout, are the star records of the dual history at the transposed site. -/
theorem raw_face (hL : 2 ≤ L) (f : PauliRun L T) (k : Fin (T + 2)) (p : Site L) :
    raw hL f k (.inr p) = record (dualHistory f.faceHistory) k p.swap := by
  simp only [raw, syndrome_checks, Pi.add_apply, Sum.elim_inr, record, plaquetteBoundary,
    dual_x_errorAt]
  exact congrArg (_ + ·) (readout_apply f.readout (Sum.inr ∘ Prod.swap) k p.swap)

/-- Detector bits in physical star and plaquette coordinates. -/
def detectors (f : PauliRun L T) (t : Fin (T + 1)) : Site L ⊕ Site L → F2 :=
  Sum.elim (chainBoundary f.starHistory t)
    (fun p => chainBoundary (dualHistory f.faceHistory) t p.swap)

/-- Consecutive differences of the joint physical record equal the two spacetime boundaries. -/
theorem raw_diff (hL : 2 ≤ L) (f : PauliRun L T) (t : Fin (T + 1)) :
    raw hL f t.succ + raw hL f t.castSucc = f.detectors t := by
  funext p
  cases p with
  | inl v =>
    simpa only [Pi.add_apply, raw_star, detectors, Sum.elim_inl] using
      congrFun (record_diff f.starHistory t) v
  | inr v =>
    simpa only [Pi.add_apply, raw_face, detectors, Sum.elim_inr] using
      congrFun (record_diff (dualHistory f.faceHistory) t) v.swap

/-- The parity sum of all detector layers is the syndrome of the final physical Pauli. -/
theorem sum_detectors (hL : 2 ≤ L) (f : PauliRun L T) :
    ∑ t, f.detectors t = Pauli.syndrome (checks hL) f.finalError := by
  funext p
  rw [syndrome_checks]
  cases p with
  | inl v => simpa [detectors, Finset.sum_apply] using congrFun (sum_chainBoundary f.starHistory) v
  | inr v =>
    simpa [detectors, Finset.sum_apply, plaquetteBoundary, project_dualHistory] using
      congrFun (sum_chainBoundary (dualHistory f.faceHistory)) v.swap

/-- For histories with identical detectors, the two star windings and two face windings
give the exact criterion for recovery modulo phase by a physical stabilizer. -/
theorem corrects_iff (hL : 2 ≤ L) (starCut faceCut : Site L) {c f : PauliRun L T}
    (h : c.detectors = f.detectors) :
    (∃ a : ZMod 4, GenPauli.scalar a * (c.finalError * f.finalError) ∈
      (toricCode L hL).toStabCode) ↔
    winding starCut c.finalError.z = winding starCut f.finalError.z ∧
      dualWinding faceCut c.finalError.x = dualWinding faceCut f.finalError.x := by
  rw [pauliCorrection_iff hL starCut faceCut, ← sum_detectors hL c, h, sum_detectors hL]
  simp

end PauliRun
end Toric.Spacetime
