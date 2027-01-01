/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.UniformDecoder.Pauli

/-!
# Lemma 15.7: the exact push of a Pauli operator through the ideal locations

The binary frame of `FTQCLean.FT.Hamiltonian.UniformDecoder.Pauli` forgets the phase of the Pauli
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
* `QHam.foldl_slotC_xRun`: the ideal run along a program moves an exact frame to its run.
* `QHam.stab_xfr`, `QHam.runC_xfr`: the exact frames are stabilizers of the ideal run.
* `QHam.xRun_toB_congr`: the binary frame of the run depends on the binary frame only.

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
      F2.toBool (if β then π.z q else π.x q), F2.toBool (if β then π.x q else π.z q),
      if β then false else F2.toBool (π.x q))
  | .meas q, π => (if g then π * sq (!β) q else π, F2.toBool (abit (!β) π q), g,
      F2.toBool (abit (!β) π q))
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
  ⟨W.c, fun l b => F2.sign ℂ (F2.ofBool (W.a l && (b + W.k l))), W.π⟩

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

/-- The exact frame along a concatenation of programs is the run along the second program from
the frame after the first. -/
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

/-- The prepared stabilizer fixes the preparation. -/
theorem sq_mul_pkrS (t : Bool) (q : Q) (b : Bool) :
    Pauli.toMatrix (sq t q) * pkrS t q b = pkrS t q b :=
  meas_mul_pkr (sq_mul_self t q) (sq_anti t q) b

/-- **The push of a Pauli operator through a preparation**: the operator without its bits on
the prepared qubit, the flip by the bit anticommuting with the prepared stabilizer, and the sign
of the other bit with the constant `π.x q` in the basis `Z`. -/
theorem pkrS_push (β : Bool) (q : Q) (π : Pauli Q) (b : Bool) :
    pkrS (!β) q b * Pauli.toMatrix π =
      F2.sign ℂ (F2.ofBool (F2.toBool (if β then π.x q else π.z q) &&
        (b + if β then false else F2.toBool (π.x q)))) •
        (Pauli.toMatrix (offQ π q) *
          pkrS (!β) q (b + F2.toBool (if β then π.z q else π.x q))) := by
  have hloc := pkrS_local (!β) q
  rw [show Pauli.toMatrix π = _ from toMatrix_offQ π q]
  cases β
  · have e' : pkrS (!false) q = pkr (xq q) (zq q) := rfl
    rw [← Matrix.mul_assoc, isLocalMat_mul_toMatrix (hloc b) (ptriv_offQ π q),
      Matrix.mul_assoc, e', ← Matrix.mul_assoc (pkr _ _ b),
      pkr_mul_mpow_flip (pmatX_mul_self q) (xq_mul_zq q),
      pkr_mul_mpow_meas (pmatZ_mul_self q), Matrix.mul_smul]
    rfl
  · have e' : pkrS (!true) q = pkr (zq q) (xq q) := rfl
    rw [← Matrix.mul_assoc, isLocalMat_mul_toMatrix (hloc b) (ptriv_offQ π q),
      Matrix.mul_assoc, e', ← Matrix.mul_assoc (pkr _ _ b),
      pkr_mul_mpow_meas (pmatX_mul_self q), Matrix.smul_mul,
      pkr_mul_mpow_flip (pmatZ_mul_self q) (zq_mul_xq q), Matrix.mul_smul]
    simp only [↓reduceIte, Bool.add_false]

/-- **The exact push of a Pauli operator through an ideal location** (Section 14.4.2). -/
theorem skraus_xpush (β h p d g : Bool) (op : Op Q) (π : Pauli Q) (b : Bool) :
    skraus β h p d op 0 b * Pauli.toMatrix π =
      F2.sign ℂ (F2.ofBool ((xStep β h p d g op π).2.2.1 && (b + (xStep β h p d g op π).2.2.2))) •
        (Pauli.toMatrix (xStep β h p d g op π).1 *
          skraus β h p d op 0 (b + (xStep β h p d g op π).2.1)) := by
  cases op with
  | prep q =>
    have e : ∀ b, skraus β h p d (.prep q) 0 b = pkrS (!β) q b := fun b =>
      congrFun (skraus_prep β h p d q) b
    simp only [e, xStep]
    rw [pkrS_push]
    cases g
    · rfl
    · simp only [↓reduceIte, map_mul, Matrix.mul_assoc, sq_mul_pkrS]
  | meas q =>
    have e : ∀ b, skraus β h p d (.meas q) 0 b = prj (Pauli.toMatrix (sq (!β) q)) (F2.ofBool b) :=
      fun b => congrFun (skraus_meas β h p d q) b
    simp only [e, xStep]
    exact prj_push_sg (!β) q π g b
  | cnot c t hct =>
    have e : ∀ b, skraus β h p d (.cnot c t hct) 0 b =
        if b then 0 else if β then Clifford.cnot t c else Clifford.cnot c t := fun b =>
      congrFun (skraus_cnot β h p d hct) b
    have hc : (if β then Clifford.cnot t c else Clifford.cnot c t) * Pauli.toMatrix π =
        Pauli.toMatrix (if β then Pauli.cnotFun t c π else Pauli.cnotFun c t π) *
          (if β then Clifford.cnot t c else Clifford.cnot c t) := by
      cases β
      · exact Clifford.cnot_mul_toMatrix c t hct π
      · exact Clifford.cnot_mul_toMatrix t c (Ne.symm hct) π
    simp only [e, xStep, Bool.false_and, F2.ofBool_false, F2.sign_zero]
    exact unit_push hc b
  | wait q =>
    have e : ∀ b, skraus β h p d (.wait q) 0 b = if b then 0 else
        if p then sgate d q else if h then Clifford.hadamard q else 1 := fun b =>
      congrFun (skraus_wait β h p d q) b
    have hc : (if p then sgate d q else if h then Clifford.hadamard q else 1) *
        Pauli.toMatrix π = Pauli.toMatrix (if p then (if d then Pauli.phaseInvFun q π
          else Pauli.phaseFun q π) else if h then Pauli.hadamardFun q π else π) *
          (if p then sgate d q else if h then Clifford.hadamard q else 1) := by
      cases p
      · cases h
        · simp
        · exact Clifford.hadamard_mul_toMatrix q π
      · exact sgate_mul_toMatrix d q π
    simp only [e, xStep, Bool.false_and, F2.ofBool_false, F2.sign_zero]
    exact unit_push hc b

end Push

section Chain

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]

omit [Fintype L] [Fintype Q] [DecidableEq Q] in
/-- The Pauli frame after a location writing the cell `l` with the flip `a`, the sign bit `s`
and the constant `k` is the Pauli frame of the exact frame updated at `l`. -/
theorem XFr.toP_next (W : XFr L Q) (l : L) (a s k : Bool) (π' : Pauli Q) :
    W.toP.next l a (fun b => F2.sign ℂ (F2.ofBool (s && (b + k)))) π' =
      (⟨Function.update W.c l a, Function.update W.a l s, Function.update W.k l k, π'⟩ :
        XFr L Q).toP := by
  simp only [PFrame.next, XFr.toP, PFrame.mk.injEq, true_and, and_true]
  funext l' b
  by_cases hl : l' = l
  · subst hl
    simp
  · simp [Function.update_of_ne hl]

omit [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q] in
/-- An exact frame that neither flips nor reads the cell `l` is clean at `l`. -/
theorem XFr.clean_toP {W : XFr L Q} {l : L} (h : W.c l = false ∧ W.a l = false) :
    W.toP.Clean l :=
  ⟨h.1, funext fun b => by simp [XFr.toP, h.2]⟩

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
  induction P generalizing W ξ with
  | nil => rfl
  | cons x P ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.foldl_cons]
    rw [slotC_act (XFr.clean_toP (hW x.1 List.mem_cons_self)) (M x.1) _ _ _ (fun b => by
      rw [hM x List.mem_cons_self]
      exact skraus_xpush (β x.1) (h x.1) (p x.1) (d x.1) (g x.1) x.2 W.π b), XFr.toP_next]
    refine ih hnd.2 (fun y hy => hM y (List.mem_cons_of_mem _ hy)) _ _ fun l hl => ?_
    have hlx : l ≠ x.1 := fun e => hnd.1 (e ▸ hl)
    simp only [Function.update_of_ne hlx]
    exact hW l (List.mem_cons_of_mem _ hl)

end Chain

/-- **The exact frame along a program is a chain of the ideal circuit**, from any frame clean
at the cells of the program. -/
theorem achain_xRun (D : STower.Circuit Out) (g : D.L → Bool) :
    ∀ (P : List (D.L × Op D.Q)) (W : XFr D.L D.Q), (P.map Prod.fst).Nodup →
      (∀ l ∈ P.map Prod.fst, W.c l = false ∧ W.a l = false) →
      AChain D ∅ P W.toP (xRun D.basis D.had D.ph D.dg g P W).toP
  | [], _, _, _ => rfl
  | x :: P, W, hnd, hW => by
    rw [List.map_cons, List.nodup_cons] at hnd
    refine ⟨_, ⟨fun h => absurd h (notMem_empty _), fun _ =>
      ⟨_, _, _, XFr.clean_toP (hW x.1 List.mem_cons_self), fun _ => star_mul_self_sg _,
        fun b => skraus_xpush _ _ _ _ (g x.1) x.2 W.π b, (XFr.toP_next _ _ _ _ _ _).symm⟩⟩,
      achain_xRun D g P _ hnd.2 fun l hl => ?_⟩
    have hlx : l ≠ x.1 := fun e => hnd.1 (e ▸ hl)
    simp only [Function.update_of_ne hlx]
    exact hW l (List.mem_cons_of_mem _ hl)

/-- The frame of the operator of type `Z` with the bits `z₀` fixes the initial state. -/
theorem act_cfg0_z {L Q : Type} [Fintype L] [Fintype Q] [DecidableEq Q] (z₀ : Q → F2) :
    (⟨0, 0, 0, ⟨0, z₀, 0⟩⟩ : XFr L Q).toP.act cfg0 = cfg0 := by
  rw [PFrame.act_eq_mono]
  funext p
  have hsh : (⟨0, 0, 0, ⟨0, z₀, 0⟩⟩ : XFr L Q).toP.shiftE p = p := by
    simp [PFrame.shiftE, XFr.toP]
  rw [hsh]
  by_cases hp : p = ((0 : L → Bool), (0 : Q → F2))
  · subst hp
    simp [PFrame.mono, PFrame.ph, XFr.toP, cfg0]
  · simp only [cfg0, hp, ↓reduceIte, mul_zero]

/-- **The exact frames are spacetime stabilizers** of the ideal circuit. -/
theorem stab_xfr (D : STower.Circuit Out) (g : D.L → Bool) (z₀ : D.Q → F2) :
    Stab D ∅ (xfr D g z₀).toP :=
  ⟨_, act_cfg0_z z₀, fun _ _ => star_mul_self_sg _,
    achain_xRun D g D.prog _ D.nodup fun _ _ => ⟨rfl, rfl⟩⟩

/-- **The ideal run is fixed by its exact frames**, as an identity of amplitudes. -/
theorem runC_xfr (D : STower.Circuit Out) (g : D.L → Bool) (z₀ : D.Q → F2)
    (p : Cfg D.L D.Q) :
    runC D.prog (idealM D) p =
      (xfr D g z₀).toP.mono p * runC D.prog (idealM D) ((xfr D g z₀).toP.shiftE p) := by
  have e := (stab_xfr D g z₀).act_runC (Finset.empty_subset ∅) (idealM_mem_frames D ∅)
  rw [PFrame.act_eq_mono] at e
  exact (congrFun e p).symm

/-- The bits of the operator after the exact step, the flip and the sign bit of the cell depend
on the bits of the operator before only. -/
theorem xStep_congr {Q : Type} [Fintype Q] [DecidableEq Q] (β h p d g : Bool) (op : Op Q)
    {π π' : Pauli Q} (hx : π.x = π'.x) (hz : π.z = π'.z) :
    (xStep β h p d g op π).1.x = (xStep β h p d g op π').1.x ∧
      (xStep β h p d g op π).1.z = (xStep β h p d g op π').1.z ∧
      (xStep β h p d g op π).2.1 = (xStep β h p d g op π').2.1 ∧
      (xStep β h p d g op π).2.2.1 = (xStep β h p d g op π').2.2.1 := by
  cases op with
  | prep q =>
    cases g <;> simp [xStep, ← update_eq_offQ_x, ← update_eq_offQ_z, hx, hz]
  | meas q =>
    cases g <;> simp [xStep, abit, hx, hz]
  | cnot c t _ =>
    cases β <;> simp [xStep, Pauli.cnotFun, hx, hz]
  | wait q =>
    cases p <;> cases d <;> cases h <;>
      simp [xStep, Pauli.phaseFun, Pauli.phaseInvFun, Pauli.hadamardFun, hx, hz]

/-- The binary frame of an exact frame does not depend on the phase and on the constants. -/
theorem xRun_toB_congr {L Q : Type} [DecidableEq L] [Fintype Q] [DecidableEq Q]
    (β h p d g : L → Bool)
    (P : List (L × Op Q)) (W W' : XFr L Q) (hc : W.c = W'.c) (ha : W.a = W'.a)
    (hx : W.π.x = W'.π.x) (hz : W.π.z = W'.π.z) :
    (xRun β h p d g P W).toB = (xRun β h p d g P W').toB := by
  induction P generalizing W W' with
  | nil => simp only [xRun, XFr.toB, hc, ha, hx, hz]
  | cons y P ih =>
    obtain ⟨e1, e2, e3, e4⟩ :=
      xStep_congr (β y.1) (h y.1) (p y.1) (d y.1) (g y.1) y.2 hx hz
    exact ih _ _ (by simp only [hc, e3]) (by simp only [ha, e4]) e1 e2

end QHam
