/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Repetition.QuantumChannel

/-!
# A single physical phase is a logical phase

This is a negative control for the restricted affine result. Even
on a fault-free codeword, a local Z immediately before decoding
changes the sign of a logical off-diagonal matrix unit at any depth.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.Repetition.Quantum

noncomputable section

variable {n m r : ℕ}

def sign (x : Bool) : ℂ := if x then -1 else 1

def logicalZ (i : Port n m) : Matrix (Data n m) (Data n m) ℂ :=
  diagonal (fun x => sign (x i))

def physicalZ (i : Port n m) (a : Address m r) : KrausFamily (State n m r) (State n m r) :=
  KrausFamily.single (diagonal (fun x => sign (Address.get (x i) a)))

theorem physicalZ_tp (i : Port n m) (a : Address m r) : (physicalZ i a).IsTP := by
  rw [physicalZ, KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single,
    Matrix.diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext x
  cases h : Address.get (x i) a <;> simp [sign, h]

theorem get_encoded (a : Address m r) (b : Bool) :
    Address.get (Labels.constant b r) a = b := by
  induction r with
  | zero => rfl
  | succ r ih => exact ih a.2

def blank (n m r : ℕ) : State n m r := encode r fun _ => false

theorem slide_blank (x : Data n m) : slide x (blank n m r) = encode r x := by
  have he : delta (fun _ => false) x = x := by funext i; simp [delta, flip]
  simpa only [blank, he] using (slide_encode (r := r) (fun _ => false) x)

set_option maxHeartbeats 480000 in
-- Unfold the decoder and both dependent singleton Kraus indices at this physical leaf.
theorem phase_op (hm : 0 < m) (i : Port n m) (a : Address m r) (z : State n m r) :
    (transmit hm (physicalZ i a)).op (z, (), ()) =
      if z = blank n m r then logicalZ i else 0 := by
  ext y x
  refine (transmit_entry hm (physicalZ i a) z () () y x).trans ?_
  have hd : decode (encode r x) = x :=
    Labels.majority_array (k := 0) (by omega) _ _ (encode_near x)
  change (if y = decode (slide y z) then
    (diagonal (fun v : State n m r => sign (Address.get (v i) a))) (slide y z) (encode r x)
    else 0) = _
  by_cases hz : z = blank n m r
  · subst z
    have hy : decode (encode r y) = y :=
      Labels.majority_array (k := 0) (by omega) _ _ (encode_near y)
    rw [slide_blank, hy, ite_eq_left rfl, ite_eq_left rfl, logicalZ]
    by_cases h : y = x
    · subst y
      simp only [diagonal_apply_eq, encode, get_encoded]
    · rw [diagonal_apply_ne _ ((encode_injective hm).ne h), diagonal_apply_ne _ h]
  · rw [ite_eq_right hz, Matrix.zero_apply]
    split
    · rename_i h
      apply diagonal_apply_ne
      intro he
      rw [he, hd] at h
      subst y
      exact hz ((slide_involutive x).injective (he.trans (slide_blank x).symm))
    · rfl

private theorem collapse {X W : Type} [Fintype W] [DecidableEq W] [Fintype X]
    (T : W × Unit × Unit → Matrix X X ℂ) (z : W) (P : Matrix X X ℂ)
    (h : ∀ w, T (w, (), ()) = if w = z then P else 0) (ρ : Matrix X X ℂ) :
    (∑ j, T j * ρ * (T j)ᴴ) = P * ρ * Pᴴ := by
  simp only [Fintype.sum_prod_type, Fintype.sum_unique, h]
  rw [sum_eq_single_of_mem z (mem_univ _)]
  · simp
  · intro j _ hj
    simp [hj]

theorem phase_logical (hm : 0 < m) (i : Port n m) (a : Address m r)
    (ρ : Matrix (Data n m) (Data n m) ℂ) :
    (transmit hm (physicalZ i a)).map ρ = logicalZ i * ρ * (logicalZ i)ᴴ :=
  collapse (W := State n m r) (transmit hm (physicalZ i a)).op (blank n m r) (logicalZ i)
    (phase_op hm i a) ρ

theorem phase_changes_output (hm : 0 < m) (i : Port n m) (a : Address m r) :
    ¬∀ ρ, (transmit hm (physicalZ i a)).map ρ = ρ := by
  intro h
  let x : Data n m := fun _ => false
  let y : Data n m := fun _ => true
  have he := h (single x y 1)
  rw [phase_logical] at he
  have hh := congrArg (fun M => M x y) he
  simp [logicalZ, diagonal_conjTranspose, mul_diagonal, x, y, sign] at hh
  norm_num at hh

end

end FTQCLean.AharonovBenOr.Repetition.Quantum
