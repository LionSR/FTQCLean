/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertMemoryECBase
import FTQCLean.FT.ExRec.HilbertSteaneVerifiedPrep

/-!
# The faults of the counterexample to Theorem 14.6 in the Steane code

The counterexample of `Usual146Order` to Theorem 14.6 as printed, for the usual gadgets of the
Steane kit, rests on the following facts of the Steane code, its encoder `encOp` and the
verification of its `|0̄⟩` ancillas (`gfun`). `X` and `Z` errors on a block are words of
`F₂ ^ 7`; the stabilizers of each type are the words of the simplex code (`IsSx`), the logical
operators the words of the Hamming code outside it.

## Main statements

* `Usual146.encProp_r₁`: the errors `X₁` and `X₁X₃` just after the `CNOT` from qubit `3` to
  qubit `1` of the encoder leave it as `X₁` and `X₁X₂X₃` (a `CNOT` carries `X` errors by its
  basis map, `cxMap_add`).
* `Usual146.gfun_add_e1_eq_zero`: one flipped bit in the record of the first copy suppresses the
  correction of the kept block; `Usual146.isSx_add_gfun`: with both records right, any `X` error
  of the kept block is corrected up to a stabilizer.
* `Usual146.residual_b`: the `Z` error of the data of `b` after its error correction,
  `Z₁`, resp. `Z₁Z₂Z₃Z₆` when the environment qubit is `1`, has the syndrome of `Z₁` and differs
  from `Z₁` by a logical operator exactly when the environment qubit is `1`.
* `Usual146.decoder_add_e1_six`: one flipped bit `6` of the `X` record of the first ancilla in
  the error correction of `a` makes its correction `Z₆`.
* `Usual146.residual_a`: after the transversal `CNOT` from `a` to `b`, the error `Z₁Z₆` of `a` is
  decoded to `Z₀`, and `Z₀Z₁Z₆` is a logical operator.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 13.1, Theorem 14.6.
-/

open Matrix

namespace Usual146

open HilbertMB HilbertMB.MemEC HilbertMB.SteaneCh Hamming743

/-- The `CNOT` carries a sum of basis words to the sum of their images: an `X` error `e` before
it becomes the error `cxMap q q' e` after it. -/
theorem cxMap_add {Q : Type} [DecidableEq Q] (q q' : Q) (σ e : Q → F2) :
    cxMap q q' (σ + e) = cxMap q q' σ + cxMap q q' e := by
  funext v
  by_cases h : v = q'
  · subst h
    simp only [cxMap, Function.update_self, Pi.add_apply]
    ring
  · simp only [cxMap, Function.update_of_ne h, Pi.add_apply]

/-- The basis map of the location `i` of the Steane encoder of `|0̄⟩`: that of its `CNOT`, the
identity for its other locations. -/
def encMap (i : ℕ) : (Fin 7 → F2) → Fin 7 → F2 :=
  match (encOp i : QOp (Fin 7) Unit) with
  | .cx q q' => cxMap q q'
  | _ => id

/-- **The `X` error at the end of the encoder** of an `X` error `e` just after its location
`i`: the images of `e` by the basis maps of the locations `i + 1, …, 18`. -/
def encProp (i : ℕ) (e : Fin 7 → F2) : Fin 7 → F2 :=
  ((List.range (18 - i)).map (· + (i + 1))).foldl (fun σ j => encMap j σ) e

/-- **The fault `r₁`**: the errors `X₁` and `X₁X₃` just after the location `11` of the encoder
(the `CNOT` from qubit `3` to qubit `1`) leave it as `X₁` and `X₁X₂X₃`. -/
theorem encProp_r₁ :
    encProp 11 (e1 1) = e1 1 ∧ encProp 11 (e1 1 + e1 3) = e1 1 + e1 2 + e1 3 := by
  unfold encProp encMap e1
  decide

/-- **One flipped record bit suppresses the correction**: when the first record is a simplex
word plus the error `e` plus one flipped bit and the second record is a simplex word plus `e`,
the records disagree modulo the simplex code and the correction is `0`. -/
theorem gfun_add_e1_eq_zero {x y : Fin 7 → F2} (hx : IsSx x) (hy : IsSx y) (e : Fin 7 → F2)
    (j : Fin 7) : gfun (x + e + e1 j) (y + e) = 0 := by
  have h : x + e + e1 j + (y + e) = x + y + e1 j := by
    rw [show x + e + e1 j + (y + e) = x + y + e1 j + (e + e) by abel, F2.vec_add_self, add_zero]
  rw [gfun, ite_eq_right]
  rw [h]
  exact not_isSx_add_e1 (isSx_add hx hy) j

/-- **With both records right the kept block is corrected up to a stabilizer**: the error `e`
plus the correction read from the records `x + e`, `y + e` is a simplex word. -/
theorem isSx_add_gfun {x y : Fin 7 → F2} (hx : IsSx x) (hy : IsSx y) (e : Fin 7 → F2) :
    IsSx (e + gfun (x + e) (y + e)) := by
  have h : x + e + (y + e) = x + y := by
    rw [show x + e + (y + e) = x + y + (e + e) by abel, F2.vec_add_self, add_zero]
  rw [gfun, ite_eq_left (by rw [h]; exact isSx_add hx hy)]
  have h2 := isSx_add_sxDec (x + e)
  rw [add_assoc] at h2
  exact isSx_of_add hx h2

/-- The `Z` error of the data of `b` after its error correction: `Z₁` (the fault `r₁` through
the encoder and the Hadamard gates, not corrected by `r₂`), times `Z₂Z₃` (from `r₁`) and `Z₆`
(the fault `l₃`) when the environment qubit `q` is `1`. -/
def zb (q : F2) : Fin 7 → F2 := e1 1 + if q = 1 then e1 2 + e1 3 + e1 6 else 0

/-- **The residual error of `b` leaks its logical value**: for both values of the environment
qubit the error of the data of `b` has the syndrome of `Z₁`, and differs from `Z₁` by a
stabilizer for `q = 0` and by a logical operator for `q = 1`. -/
theorem residual_b (q : F2) :
    decoder (checkMatrix *ᵥ zb q) = e1 1 ∧ checkMatrix *ᵥ (zb q + e1 1) = 0 ∧
      (IsSx (zb q + e1 1) ↔ q = 0) := by
  revert q
  unfold zb e1 decoder
  decide

/-- **The fault `m`**: one flipped bit `6` in a record of the Hamming code makes the `Z`
correction `Z₆`. -/
theorem decoder_add_e1_six {x : Fin 7 → F2} (hx : checkMatrix *ᵥ x = 0) :
    decoder (checkMatrix *ᵥ (x + e1 6)) = e1 6 := by
  rw [mulVec_add, hx, zero_add]
  unfold e1 decoder
  decide

/-- **The damage at `v`**: the error `Z₁` of the target `b` moves to the control `a`, whose
error `Z₆` (the fault `m`) makes `Z₁Z₆`; it is decoded to `Z₀`, and `Z₀Z₁Z₆` is a logical
operator, so the next error correction of `a` leaves a logical phase flip. -/
theorem residual_a :
    decoder (checkMatrix *ᵥ (e1 1 + e1 6)) = e1 0 ∧
      checkMatrix *ᵥ (e1 0 + e1 1 + e1 6) = 0 ∧ ¬IsSx (e1 0 + e1 1 + e1 6) := by
  unfold e1 decoder
  decide

end Usual146
