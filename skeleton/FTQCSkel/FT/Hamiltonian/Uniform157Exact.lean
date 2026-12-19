/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Uniform157Pauli

/-!
# Lemma 15.7: the exact push of a Pauli operator through the ideal locations

The binary frame of `FTQCLean.FT.Hamiltonian.Uniform157Pauli` forgets the phase of the Pauli
operator and the constant of every cell. Here both are kept: the operator is a Pauli operator
with its phase in `ZMod 4`, every cell carries its flip, its sign bit and its constant, and a
preparation or a measurement may absorb its own stabilizer (the *source bit* of the location).

* a preparation of `q` clears the operator at `q` and, with the source bit, leaves the
  prepared stabilizer at `q`; its cell is flipped by the bit that anticommutes with the
  prepared stabilizer and its value gives the sign of the other bit;
* a measurement of `q` flips its cell by the anticommutation bit and, with the source bit,
  multiplies the operator by the measured operator, with the sign of the value of the cell;
* a gate conjugates the operator, phase included.

Every frame obtained from an operator of type `Z` on the initial state is a spacetime
stabilizer of the ideal run (`QHam.runC_xfr`), with an explicit amplitude identity.

## Main definitions

* `QHam.xStep`: the exact step. `QHam.XFr`, `QHam.XFr.toP`: exact frames and their Pauli frame.
* `QHam.xRun`, `QHam.xfr`: the exact frame along a program, of a circuit.

## Main statements

* `QHam.skraus_xpush`: the exact push through one ideal location.
* `QHam.stab_xfr`, `QHam.runC_xfr`: the exact frames are stabilizers of the ideal run.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (L15755) and Section 14.4.2.
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower

variable {Out : Type}

section Step

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **The exact step** through an ideal location with the flags `β`, `h`, `p`, `d` and the
source bit `g`: the operator after, the flip of the cell, its sign bit and its constant. -/
def xStep (β h p d g : Bool) : Op Q → Pauli Q → Pauli Q × Bool × Bool × Bool
  | .prep q, π => (if g then offQ π q * sq (!β) q else offQ π q,
      boolOf (if β then π.z q else π.x q), boolOf (if β then π.x q else π.z q),
      if β then false else boolOf (π.x q))
  | .meas q, π => (if g then π * sq (!β) q else π, boolOf (abit (!β) π q), g,
      boolOf (abit (!β) π q))
  | .cnot c t _, π => (if β then Pauli.cnotFun t c π else Pauli.cnotFun c t π,
      false, false, false)
  | .wait q, π => (if p then (if d then Pauli.phaseInvFun q π else Pauli.phaseFun q π)
      else if h then Pauli.hadamardFun q π else π, false, false, false)

end Step

/-- **An exact frame**: the flips, the sign bits and the constants of the cells, and a Pauli
operator with its phase. -/
structure XFr (L Q : Type) where
  /-- The flipped cells. -/
  c : L → Bool
  /-- The cells whose value gives a sign. -/
  a : L → Bool
  /-- The constants: the cell `l` gives the sign `(-1)^(a_l (b + k_l))` at the value `b`. -/
  k : L → Bool
  /-- The Pauli operator. -/
  π : Pauli Q

namespace XFr

variable {L Q : Type}

/-- The Pauli frame of an exact frame. -/
noncomputable def toP (W : XFr L Q) : PFrame L Q :=
  ⟨W.c, fun l b => sg (bf (W.a l && (b + W.k l))), W.π⟩

/-- The binary frame of an exact frame. -/
def toB (W : XFr L Q) : BFr L Q := ⟨W.c, W.a, W.π.x, W.π.z⟩

end XFr

section Run

variable {L Q : Type} [DecidableEq L] [Fintype Q] [DecidableEq Q]

/-- **The exact frame along a program** with the source bits `g`, from a given frame. -/
def xRun (β h p d g : L → Bool) : List (L × Op Q) → XFr L Q → XFr L Q
  | [], W => W
  | y :: P, W =>
    xRun β h p d g P
      ⟨Function.update W.c y.1 (xStep (β y.1) (h y.1) (p y.1) (d y.1) (g y.1) y.2 W.π).2.1,
        Function.update W.a y.1 (xStep (β y.1) (h y.1) (p y.1) (d y.1) (g y.1) y.2 W.π).2.2.1,
        Function.update W.k y.1 (xStep (β y.1) (h y.1) (p y.1) (d y.1) (g y.1) y.2 W.π).2.2.2,
        (xStep (β y.1) (h y.1) (p y.1) (d y.1) (g y.1) y.2 W.π).1⟩

theorem xRun_append (β h p d g : L → Bool) (P₁ P₂ : List (L × Op Q)) (W : XFr L Q) :
    xRun β h p d g (P₁ ++ P₂) W = xRun β h p d g P₂ (xRun β h p d g P₁ W) := by
  induction P₁ generalizing W with
  | nil => rfl
  | cons y P ih => exact ih _

end Run

/-- **The exact frame of a circuit** with the source bits `g`, from the operator of type `Z`
with the bits `z₀` on the initial state. -/
def xfr (D : STower.Circuit Out) (g : D.L → Bool) (z₀ : D.Q → F2) : XFr D.L D.Q :=
  xRun D.basis D.had D.ph D.dg g D.prog ⟨0, 0, 0, ⟨0, z₀, 0⟩⟩

/-! ### A decidable instance: one qubit, a preparation of `|+⟩` and a measurement of `Z` -/

section Instance

/-- With the source bit of the preparation, the frame is `X` after the preparation: it flips
the cell of the measurement, with no sign and no phase. -/
example : (xRun instBasis (fun _ => false) (fun _ => false) (fun _ => false) ![true, false]
    instProg ⟨0, 0, 0, 1⟩).c = ![false, true] ∧
    (xRun instBasis (fun _ => false) (fun _ => false) (fun _ => false) ![true, false]
      instProg ⟨0, 0, 0, 1⟩).a = ![false, false] ∧
    (xRun instBasis (fun _ => false) (fun _ => false) (fun _ => false) ![true, false]
      instProg ⟨0, 0, 0, 1⟩).π = ⟨fun _ => 1, 0, 0⟩ := by
  decide

/-- With both source bits the frame after is `X Z = -i Y`: the phase is kept. -/
example : (xRun instBasis (fun _ => false) (fun _ => false) (fun _ => false) ![true, true]
    instProg ⟨0, 0, 0, 1⟩).π = ⟨fun _ => 1, fun _ => 1, 0⟩ ∧
    (xRun instBasis (fun _ => false) (fun _ => false) (fun _ => false) ![true, true]
      instProg ⟨0, 0, 0, 1⟩).a = ![false, true] ∧
    (xRun instBasis (fun _ => false) (fun _ => false) (fun _ => false) ![true, true]
      instProg ⟨0, 0, 0, 1⟩).k = ![false, true] := by
  decide

/-- A phase gate turns `X` into `Y = i X Z`: the phase `1` of `ZMod 4`. -/
example : (xStep false false true false false (.wait (0 : Fin 1)) ⟨fun _ => 1, 0, 0⟩).1 =
    ⟨fun _ => 1, fun _ => 1, 1⟩ := by
  decide

end Instance

section Push

variable {Q : Type} [Fintype Q] [DecidableEq Q]

-- SKEL unit=g15.ls_exact size=S route=source identity: sq G times F^b (1 + (-1)^b G)/2; pkr_mul_mpow_meas at b with the power true, or prj algebra (mul_prj_self)
/-- The prepared stabilizer fixes the preparation. -/
theorem sq_mul_pkrS (t : Bool) (q : Q) (b : Bool) :
    Pauli.toMatrix (sq t q) * pkrS t q b = pkrS t q b := by
  sorry

-- SKEL unit=g15.ls_exact size=M route=cases on op as in skraus_push: prep with toMatrix_offQ, pkr_mul_mpow_flip/meas and sq_mul_pkrS; meas with prj_push_sg; gates with cnot_mul_toMatrix, hadamard_mul_toMatrix, sgate_mul_toMatrix and unit_push
/-- **The exact push of a Pauli operator through an ideal location** (Section 14.4.2). -/
theorem skraus_xpush (β h p d g : Bool) (op : Op Q) (π : Pauli Q) (b : Bool) :
    skraus β h p d op 0 b * Pauli.toMatrix π =
      sg (bf ((xStep β h p d g op π).2.2.1 && (b + (xStep β h p d g op π).2.2.2))) •
        (Pauli.toMatrix (xStep β h p d g op π).1 *
          skraus β h p d op 0 (b + (xStep β h p d g op π).2.1)) := by
  sorry

end Push

section Chain

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]

-- SKEL unit=g15.ls_exact size=M route=induction on P as foldl_gSand_act, with slotC_act_pair and skraus_xpush; the frame is explicit, no existential
/-- **The ideal run along a program moves an exact frame to its run**, from any frame clean at
the cells of the program. -/
theorem foldl_slotC_xRun (β h p d g : L → Bool)
    (M : L → Bool → Matrix (Q → F2) (Q → F2) ℂ) (P : List (L × Op Q))
    (hnd : (P.map Prod.fst).Nodup)
    (hM : ∀ x ∈ P, M x.1 = fun b => skraus (β x.1) (h x.1) (p x.1) (d x.1) x.2 0 b)
    (W : XFr L Q) (ξ : Cfg L Q → ℂ)
    (hW : ∀ l ∈ P.map Prod.fst, W.c l = false ∧ W.a l = false) :
    P.foldl (fun ξ x => slotC x.1 (M x.1) ξ) (W.toP.act ξ) =
      (xRun β h p d g P W).toP.act (P.foldl (fun ξ x => slotC x.1 (M x.1) ξ) ξ) := by
  sorry

end Chain

-- SKEL unit=g15.ls_exact size=M route=the chain of FStep given by skraus_xpush along D.prog (cleanliness from D.nodup), from the frame of Z^z₀ which fixes cfg0
/-- **The exact frames are spacetime stabilizers** of the ideal circuit. -/
theorem stab_xfr (D : STower.Circuit Out) (g : D.L → Bool) (z₀ : D.Q → F2) :
    Stab D ∅ (xfr D g z₀).toP := by
  sorry

-- SKEL unit=g15.ls_exact size=S route=foldl_slotC_xRun at cfg0 with idealM_eq, then act_eq_mono; or Stab.act_runC of stab_xfr
/-- **The ideal run is fixed by its exact frames**, as an identity of amplitudes. -/
theorem runC_xfr (D : STower.Circuit Out) (g : D.L → Bool) (z₀ : D.Q → F2)
    (p : Cfg D.L D.Q) :
    runC D.prog (idealM D) p =
      (xfr D g z₀).toP.mono p * runC D.prog (idealM D) ((xfr D g z₀).toP.shiftE p) := by
  sorry

-- SKEL unit=g15.ls_exact size=S route=induction on the program: the flip, the sign bit and the bits of the operator of xStep depend on the bits of the operator only (cases on op)
/-- The binary frame of an exact frame does not depend on the phase and on the constants. -/
theorem xRun_toB_congr {L Q : Type} [DecidableEq L] [Fintype Q] [DecidableEq Q] (β h p d g : L → Bool)
    (P : List (L × Op Q)) (W W' : XFr L Q) (hc : W.c = W'.c) (ha : W.a = W'.a)
    (hx : W.π.x = W'.π.x) (hz : W.π.z = W'.π.z) :
    (xRun β h p d g P W).toB = (xRun β h p d g P W').toB := by
  sorry

end QHam
