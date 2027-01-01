/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Scan.Merge

/-!
# Incoming parity from the first sign and a one-bit signal

Retain the XOR of the first seam signs. The only additional signal in
the table is the one-bit observable of the seam detector matrix. At
the final noisy report this gives the incoming parity. The terminal
patch slots have no endpoint or observable here. They still occur
in the inherited frame problem at the terminal sheet.
-/

open Finset Matrix

namespace SurfaceComputation.Frontier

open LatticeSurgery LatticeSurgery.Seam LatticeSurgery.Seam.Noise
open LatticeSurgery.Seam.Time LatticeSurgery.Seam.Time.Detector

variable {m T : ℕ}

private theorem same {p : Point m T} {v : Slot m T} (h : Time.Detector.fresh p v ≠ 0) :
    clock T v = p.1.val := by
  rcases v with (⟨i, q⟩|⟨i, r⟩)|q
  · by_cases e : i = p.1
    · exact congrArg Fin.val e
    simp [Time.Detector.fresh, e] at h
  · by_cases e : (i, r) = p
    · exact congrArg (fun u : Point m T => u.1.val) e
    simp [Time.Detector.fresh, e] at h
  simp [Time.Detector.fresh] at h

private theorem prev {p : Point m T} {v : Slot m T} (h : report p v ≠ 0) :
    clock T v = p.1.val := by
  rcases v with (⟨i, q⟩|⟨i, r⟩)|q
  · simp [report] at h
  · by_cases e : (i, r) = p
    · exact congrArg (fun u : Point m T => u.1.val) e
    simp [report, e] at h
  simp [report] at h

theorem parity_span (j : Point m T) (v : Slot m T) (h : H m T j v ≠ 0) :
    clock T v ≤ j.1.val ∧ j.1.val ≤ clock T v + 1 := by
  rcases j with ⟨i, c⟩
  cases i using Fin.cases with
  | zero =>
    cases c with
    | inl r =>
      change Time.Detector.fresh (0, .inl r) v ≠ 0 at h
      rw [same h]
      exact ⟨le_rfl, Nat.le_succ _⟩
    | inr r => exact (h rfl).elim
  | succ i =>
    change Time.Detector.fresh (i.succ, c) v + report (i.castSucc, c) v ≠ 0 at h
    by_cases e : Time.Detector.fresh (i.succ, c) v = 0
    · rw [e, zero_add] at h
      rw [prev h]
      exact ⟨Nat.le_succ _, le_rfl⟩
    rw [same e]
    exact ⟨le_rfl, Nat.le_succ _⟩

def seam (m T : ℕ) : Port (problem m T) Unit where
  time := clock T
  limit := by
    rintro ((⟨i, q⟩|⟨i, r⟩)|p)
    · exact i.isLt
    · exact i.isLt
    exact Nat.lt_succ_self _
  span := parity_span
  signal := {
    toFun := fun f => L m T *ᵥ f
    map_zero' := Matrix.mulVec_zero _
    map_add' := Matrix.mulVec_add _ }

noncomputable def label (o : Tape m T) : F2 :=
  bit (o 0 ∘ Sum.inr) + (seam m T).read (differences o) ()

def Wrong (h : History m T) : Prop :=
  (problem m T).L *ᵥ (pack h + (seam m T).decoder.decode ((problem m T).H *ᵥ pack h)) ≠ 0

theorem correct {h : History m T} (ok : ¬ Wrong h) (s : Rows m) :
    label (tape h s) = bit s := by
  have e := not_not.mp ok
  rw [Matrix.mulVec_add] at e
  rw [label, first_parity, differences_tape, ← Port.projection, add_assoc]
  exact (congrArg (bit s + ·) (congrFun e ())).trans (add_zero _)

end SurfaceComputation.Frontier
