/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Preparation.Step

/-!
# The committed frame minimizes the prefix cost at every cut

The unbounded costs occur in the proof only. The physical controller
subtracts the minimum after every update and names the chosen frame
zero. This makes its next input exactly the corrected detector.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

namespace Trellis

variable {P Q : Type} [Fintype P] [Fintype Q] {T : ℕ}

def Represents (s : Table P Q) (a : Word P) (c : Word P → ℕ) :=
  (∃ m, ∀ x, c (a + x) = m + values s x) ∧ values s 0 = 0

theorem Represents.le {s : Table P Q} {a : Word P} {c : Word P → ℕ}
    (h : Represents s a c) (z : Word P) : c a ≤ c z := by
  obtain ⟨⟨m, hm⟩, zero⟩ := h
  have u := hm (a + z)
  have v := hm 0
  rw [add_zero, zero] at v
  rw [← add_assoc, F2.vec_add_self, zero_add] at u
  omega

theorem Represents.move {s : Table P Q} {a : Word P} {c : Word P → ℕ}
    (h : Represents s a c) (H : Matrix Q P F2) (y : Word Q) :
    let d := extend H (values s) (y + H *ᵥ a)
    Represents (center Q d) (a + pick d) (extend H c y) := by
  intro d
  obtain ⟨⟨m, hm⟩, _⟩ := h
  refine ⟨⟨m + d (pick d), ?_⟩, zero_score _⟩
  intro x
  rw [add_assoc, translate H hm]
  change m + d (pick d + x) = _
  have hd : Bounded Q d := extend_bound _ _ _
  rw [centered hd x, add_assoc]

variable (A : Checks P Q) (known : Bool) (r : Fin (T + 1) → Word Q)

noncomputable def run (i : Fin (T + 1)) : Cut P Q :=
  Fin.induction (motive := fun _ => Cut P Q) (boot A known (r 0))
    (fun t s => step A.H s (r t.succ)) i

theorem run_zero : run A known r 0 = boot A known (r 0) := by
  simp only [run, Fin.induction_zero]

theorem run_succ (i : Fin T) :
    run A known r i.succ = step A.H (run A known r i.castSucc) (r i.succ) := by
  rw [run, Fin.induction_succ]
  rfl

theorem fits (i : Fin (T + 1)) :
    let s := run A known r i
    s.prior = r i ∧ A.H *ᵥ s.frame + s.carry = s.prior := by
  induction i using Fin.induction with
  | zero =>
    rw [run_zero]
    exact ⟨rfl, initial A known _⟩
  | succ i ih =>
    rw [run_succ]
    exact ⟨rfl, preserve A.H ih.2 _⟩

def raw (i : Fin (T + 1)) := r i + offset known (r 0)

noncomputable def reference (i : Fin (T + 1)) : Word P → ℕ :=
  Fin.induction (motive := fun _ => Word P → ℕ) (openCost A.H known (r 0))
    (fun t c => extend A.H c (raw known r t.succ)) i

noncomputable def point (i : Fin (T + 1)) :=
  A.gauge known (r 0) + (run A known r i).frame

theorem balance (i : Fin (T + 1)) :
    Represents (run A known r i).scores (point A known r i) (reference A known r i) := by
  induction i using Fin.induction with
  | zero =>
    simp only [point, run_zero, boot, reference, Fin.induction_zero, ← add_assoc,
      F2.vec_add_self, zero_add]
    exact ⟨⟨_, centered (start_bound _ _ _)⟩, zero_score _⟩
  | succ i ih =>
    let s := run A known r i.castSucc
    let a := point A known r i.castSucc
    have e : raw known r i.succ + A.H *ᵥ a = corrected s (r i.succ) := by
      dsimp only [a, point, raw, corrected, s]
      rw [Matrix.mulVec_add, gauge_eq, ← add_assoc, add_assoc (r i.succ),
        F2.vec_add_self, add_zero, ← (fits A known r i.castSucc).2, add_assoc,
        add_assoc, F2.vec_add_self, add_zero]
    have h := ih.move A.H (raw known r i.succ)
    rw [e] at h
    simp only [point, run_succ, step, reference, Fin.induction_succ, ← add_assoc]
    exact h

theorem minimizes (i : Fin (T + 1)) (z : Word P) :
    reference A known r i (point A known r i) ≤ reference A known r i z :=
  (balance A known r i).le z

end Trellis

end LatticeSurgery.Seam.Parallel.Initialization
