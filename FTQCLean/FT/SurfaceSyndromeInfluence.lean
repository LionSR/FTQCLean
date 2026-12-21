/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceSyndromeRound

/-!
# Support of the effective data faults and report flips

An effective data error needs a mark at that data address or an incident
target. A report error needs a mark at a target or near one of its incident
data wires. The statements allow arbitrary marks elsewhere and make no
assumptions about correlations, the input, or the resulting readout bits.
-/

open Finset Matrix ManyBody QuantumCircuit
open ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (bitSign sign_add)

namespace LatticeSurgery.Seam.Parallel.Memory.Extraction

variable {P C : Type} [Fintype P] [Fintype C]

omit [Fintype C] in
theorem sparse_zero (A : Matrix C P F2) (x : P → F2) (c : C)
    (h : ∀ q, A c q ≠ 0 → x q = 0) : (A *ᵥ x) c = 0 := by
  rw [Matrix.mulVec, dotProduct]
  apply sum_eq_zero
  intro q _
  by_cases e : A c q = 0
  · rw [e, zero_mul]
  · rw [h q e, mul_zero]

namespace Scan

variable (S : Scan P C) (f : Draw P C)

def Clear (q : P) : Prop :=
  (∀ t, f (.inr q) t = 0) ∧ ∀ c, S.check c q ≠ 0 → ∀ t, f (.inl c) t = 0

private theorem marked (q : P) (h : S.Clear f q) (a : Pulse) :
    (S.hit f a).dx q = 0 ∧ (S.hit f a).dz q = 0 := by
  have z : S.mark f a (.inr q) = 0 := by
    cases e : S.partner a q with
    | none => simp [mark, slot, e, h.1]
    | some c => simp [mark, slot, e, h.2 c (S.partner_edge e)]
  simp [hit, z]

private theorem target (c : C) (h : ∀ t, f (.inl c) t = 0) (a : Pulse) :
    (S.hit f a).ax c = 0 ∧ (S.hit f a).az c = 0 := by
  simp [hit, mark, slot, h]

private theorem invariant (p : Frame P C → Prop) (init : p 0)
    (step : ∀ A : Matrix C P F2, (∀ c q, S.check c q = 0 → A c q = 0) →
      ∀ a F, p F → p (Frame.update F A (S.hit f a))) : p (S.frame f) := by
  have recd (ts : List Color) : p (S.track f ts) := by
    induction ts with
    | nil => rw [track]; exact step 0 (fun _ _ _ => rfl) first _ init
    | cons t ts ih =>
      rw [track]
      exact step _ (fun _ _ h => S.partial_zero _ h) (link t) _ ih
  exact step S.check (fun _ _ h => h) last _ (recd order)

theorem data_clear (q : P) (h : S.Clear f q) :
    (S.frame f).x q = 0 ∧ (S.frame f).z q = 0 := by
  apply S.invariant f (fun F => F.x q = 0 ∧ F.z q = 0) ⟨rfl, rfl⟩
  intro A sub a F prev
  obtain ⟨hx, hz⟩ := S.marked f q h a
  have v : (Aᵀ *ᵥ (S.hit f a).az) q = 0 := by
    apply sparse_zero
    intro c k
    exact (S.target f c (h.2 c (fun e => k (sub c q e))) a).2
  simp only [Frame.update, Pi.add_apply, prev.1, prev.2, hx, hz, v, add_zero, and_self]

theorem flip_clear (c : C) (hc : ∀ t, f (.inl c) t = 0)
    (h : ∀ q, S.check c q ≠ 0 → S.Clear f q) : (S.frame f).flip c = 0 := by
  apply S.invariant f (fun F => F.flip c = 0) rfl
  intro A sub a F prev
  have v : (A *ᵥ (S.hit f a).dx) c = 0 := by
    apply sparse_zero
    intro q k
    exact (S.marked f q (h q (fun e => k (sub c q e))) a).1
  simp only [Frame.update, Pi.add_apply, prev, (S.target f c hc a).1, v, add_zero]

end Scan

end LatticeSurgery.Seam.Parallel.Memory.Extraction
