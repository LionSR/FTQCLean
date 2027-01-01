/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Decoder.Frame
import FTQCLean.FT.Surface.Initialization.Residual

/-!
# Sliding fits with the two open-boundary conventions

Product-state preparation has no terminal detector. Unknown
initial check offsets are removed by masking the first row.
The accumulator retains the data correction and the first
fitted report needed to correct those offsets.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open SurfaceComputation.Window

open FrameDem

namespace Detector

variable {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq Q] {T : ℕ}
  (H : Matrix Q P F2) (known : Bool)

def band (T : ℕ) : Band (dem H known T) where
  time := Window.time
  row j := j.1.val
  span := by
    intro j v e
    by_cases k : use known j.1
    · exact Window.span H j v (by simpa only [dem, ite_eq_left k] using e)
    simp [dem, k] at e

theorem cuts (a : Fault P Q T → F2) (i : Fin (T + 2)) (c : Q) :
    (band H known T).carry i.val a ⟨(i, c), rfl⟩ =
      if use known i then flipP a i c else 0 := by
  rw [Band.carry, row, detect_record]
  split
  · exact frame_carry H (0 : Matrix Unit P F2) a i c
  rfl

theorem observed (b i : ℕ) {r s : Fin (T + 1) → Q → F2}
    (h : ∀ j : Fin (T + 1), j.val < i + b → r j = s j)
    {M : Type} [AddCommMonoid M] (α : (Fault P Q T → F2) →+ M) :
    (band H known T).sweep α b (changes known r) i =
      (band H known T).sweep α b (changes known s) i := by
  apply Band.causal
  intro j hj
  change j.1.val < i + b at hj
  have seen (k : Fin (T + 2)) (hk : k.val < i + b) : pad r k = pad s k := by
    rw [pad, pad]
    split
    · exact h _ hk
    rfl
  simp only [changes, detect, seen j.1 hj]
  rw [show (if h : j.1.val = 0 then 0 else pad r ⟨j.1.val - 1, by omega⟩ j.2) =
    (if h : j.1.val = 0 then 0 else pad s ⟨j.1.val - 1, by omega⟩ j.2) from by
      split
      · rfl
      rw [seen _ (by simp; omega)]]

end Detector

open FrameDem

namespace Checks

variable {P Q : Type} [Fintype P] [Fintype Q] (A : Checks P Q) (known : Bool)

def summary : (Site P Q → F2) →+ ((P → F2) × (Q → F2)) where
  toFun g := (final g, A.report g)
  map_zero' := by
    have h : A.report 0 = 0 := by
      rw [report_eq]
      change A.H *ᵥ 0 + 0 = 0
      simp
    simp [h, final, data, funext_iff]
  map_add' f g := by simp only [Prod.mk_add_mk, final_add, report_add]

end Checks

end LatticeSurgery.Seam.Parallel.Initialization
