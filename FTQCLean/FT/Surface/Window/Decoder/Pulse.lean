/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Decoder.Frame

/-!
# A readout edge crossing the cut

Use six noisy rounds so both the original and following optimization
can omit future observations. Only one check is flipped, in the second
round. Its two endpoints force a unique responsible column at weight
one for every check matrix, including one with single-site checks.
-/

open Finset Matrix

namespace SurfaceComputation.Window

open FrameDem

namespace Control

variable {P Q O : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] [Fintype O]

def pulse (P : Type) [DecidableEq P] (c : Q) : Fault P Q 5 → F2 :=
  Pi.single (.inr (1, c)) 1

theorem support_pulse (c : Q) :
    F2.support (pulse P c) = {Sum.inr (1, c)} := by
  ext x
  simp [pulse, Pi.single_apply]

variable (A : Matrix Q P F2) (L : Matrix O P F2) (c : Q)

def raw := FrameDem.record A (pulse P c)

omit [Fintype Q] in
theorem reports (i : Fin 7) :
    raw A c i c = if i = 1 then 1 else 0 := by
  have z : ∀ j, data (pulse P c) j = 0 := by
    intro j
    funext x
    simp [data, pulse]
  have h : acc (pulse P c) i = 0 := by simp [acc, z]
  rw [raw, FrameDem.record, h, Matrix.mulVec_zero, zero_add, flipE]
  split
  · simp [FrameDem.flip, pulse, Pi.single_apply, Fin.ext_iff]
  rename_i hi
  rw [ite_eq_right (show i ≠ 1 by intro e; subst i; contradiction)]
  rfl

def y := detect 5 (raw A c)

omit [Fintype Q] in
theorem endpoints : y A c (1, c) = 1 ∧ y A c (2, c) = 1 := by
  change raw A c 1 c + raw A c 0 c = 1 ∧ raw A c 2 c + raw A c 1 c = 1
  simp [reports]

private theorem hit {g : Fault P Q 5 → F2}
    (h : detMat A 5 *ᵥ g = y A c) {i : Fin 7} (e : y A c (i, c) = 1) :
    ∃ v ∈ F2.support g, detMat A 5 (i, c) v ≠ 0 := by
  by_contra! zero
  have hz : (detMat A 5 *ᵥ g) (i, c) = 0 := by
    refine sum_eq_zero fun v _ => ?_
    change detMat A 5 (i, c) v * g v = 0
    by_cases b : g v = 0
    · rw [b, mul_zero]
    rw [zero v (F2.mem_support.mpr b), zero_mul]
  exact one_ne_zero (e.symm.trans ((congrFun h.symm _).trans hz))

theorem commits_read :
    (frame A L 5).decode 4 (y A c) (.inr (1, c)) = 1 := by
  have w : (F2.support (pulse P c)).card = 1 := by rw [support_pulse, card_singleton]
  have sparse : ¬ Dense (problem A L 5) 4 (pulse P c) := by
    rintro ⟨C, size, -, third⟩
    have : (C ∩ F2.support (pulse P c)).card ≤ 1 :=
      (card_le_card inter_subset_right).trans_eq w
    omega
  have opt := (frame A L 5).optimal sparse
  have eq : (problem A L 5).H *ᵥ pulse P c = y A c := (detect_record _).symm
  rw [eq] at opt
  have le : (F2.support ((frame A L 5).decode 4 (y A c))).card ≤ 1 :=
    (opt.2 _ eq).trans (le_of_eq w)
  obtain ⟨v, hv, e₁⟩ := hit A c opt.1 (endpoints A c).1
  obtain ⟨u, hu, e₂⟩ := hit A c opt.1 (endpoints A c).2
  have ev : u = v := card_le_one.mp le u hu v hv
  subst u
  have id : v = .inr (1, c) := by
    have t : time v = 1 := by
      have a : time v ≤ 1 := (span A _ v e₁).1
      have b : 2 ≤ time v + 1 := (span A _ v e₂).2
      omega
    rcases v with ⟨i, p⟩|⟨i, q⟩
    · have hi : i = 1 := Fin.ext t
      simp [detMat, hi] at e₂
    have hi : i = 1 := Fin.ext t
    have hq : q = c := by by_contra h; simp [detMat, h] at e₁
    rw [hi, hq]
  rw [← id]
  exact F2.mem_support_iff_eq_one.mp hv

end Control

end SurfaceComputation.Window
