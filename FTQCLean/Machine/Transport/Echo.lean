/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Retrace
import FTQCLean.Machine.Transport.CNOT
import FTQCLean.Machine.Transport.Records
import FTQCLean.Quantum.Code.Equivalence

/-!
# Refocusing an entire round trip

Each atom may acquire a different phase on each leg. Reversing that
leg with the same duration must give the same phase. Include spectators
in the pulse. No smallness, spatial smoothness or uniformity of the
phases is assumed. With a diagonal operation at the turnaround, two
global Raman pulses suffice for a spin echo.
-/

open Finset Matrix

namespace AtomArray.Transport.Echo

noncomputable section

variable {A : Type} [Fintype A] [DecidableEq A] {params : Params}
  {u : ℕ} {F : ℕ → ℕ} {W : Finset Point}
  {p q r : A → Point} {m : FlatCircuit A}

/-- Integrated detuning along a leg, in radians, in the convention
where the two computational states acquire opposite angles. -/
structure Field (A : Type) where
  shift : A → Point → Point → ℕ → ℝ
  reversible : ∀ i a b t, shift i a b t = shift i b a t

namespace Field

variable (f : Field A)

def legAngle (c : Conf A) : Op A → A → ℝ
  | .move z t => fun i => f.shift i (c.pos i) (z i) t
  | _ => 0

/-- All elapsed move durations, including on stationary atoms. The
pulse itself has its own error model. -/
def angle (params : Params) (c : Conf A) : List (Op A) → A → ℝ
  | [] => 0
  | o :: os => f.legAngle c o + angle params ((Machine params A).next c o) os

theorem angle_append {c : Conf A} {σ : List (Op A)} {tr : Trace (Machine params A)}
    (h : Schedule.run (Machine params A) c σ = some tr) (ρ : List (Op A)) :
    f.angle params c (σ ++ ρ) = f.angle params c σ + f.angle params tr.finalConf ρ := by
  induction σ generalizing c tr with
  | nil =>
    simp only [Schedule.run, Option.some.injEq] at h
    subst tr
    simp [angle]
  | cons o os ih =>
    obtain ⟨_,r,hr,rfl⟩ := Schedule.run_cons_eq_some h
    rw [List.cons_append, angle, angle, ih hr, add_assoc]

def phase (x : Implementation params u F W p q m) := f.angle params (layout params p) x.ops

theorem phase_append {n : FlatCircuit A} (x : Implementation params u F W p q m)
    (y : Implementation params u F W q r n) :
    f.phase (x.append y) = f.phase x + f.phase y := by
  unfold phase
  rw [Implementation.append, angle_append _ x.run, x.final]

theorem paired {x : Implementation params u F W p q []}
    {y : Implementation params u F W q p []} (h : Retrace params u F W x y) :
    f.phase x = f.phase y := by
  induction h with
  | nil => rfl
  | @leg p q a =>
    funext i
    change f.shift i (p i) (q i) a.ns + 0 = f.shift i (q i) (p i) a.ns + 0
    rw [f.reversible]
  | append _ _ hx hy => rw [phase_append, phase_append, hx, hy, add_comm]
  | symm _ h => exact h.symm

end Field

/-- Global bit flip as a list of simultaneous, disjoint Raman gates. -/
def flips (xs : List A) : FlatCircuit A :=
  (xs.map fun i => CliffordGate.pauli (Pauli.X i)).map CircuitInstr.gate

def pulse (A : Type) [Fintype A] [DecidableEq A] : Op A :=
  .raman (univ.toList.map fun i => CliffordGate.pauli (Pauli.X i))

theorem valid : (Machine params A).valid (layout params p) (pulse A) = true := by
  change (_ && isDisjointB _) = true
  rw [Bool.and_eq_true, isDisjointB_iff]
  constructor
  · simp [isSingleQubitRaman, GenPauli.weight_X]
  · simp only [Moment.IsDisjoint, List.pairwise_map, CircuitInstr.support_gate,
      CliffordGate.support, GenPauli.support_X, disjoint_singleton]
    exact nodup_toList _

def invert (hp : ∀ i, p i ∈ W) :
    Implementation params u F W p p (flips univ.toList) :=
  Implementation.single (op := pulse A) hp hp valid rfl trivial trivial

theorem zeroOp_flips (xs : List A) :
    zeroOp (flips xs) =
      Pauli.toMatrix (Pauli.ofX (xs.map fun i => Pi.single i (1 : F2)).sum) := by
  induction xs with
  | nil => simp [flips, zeroOp_nil]
  | cons i xs ih =>
    change zeroOp (.gate (.pauli (Pauli.X i)) :: flips xs) = _
    rw [zeroOp_gate, ih, List.map_cons, List.sum_cons, add_comm, GenPauli.ofX_add,
      map_mul]
    rfl

theorem global :
    zeroOp (flips (univ : Finset A).toList) = Pauli.toMatrix (Pauli.ofX 1) := by
  rw [zeroOp_flips]
  have h : ((univ : Finset A).toList.map fun i => Pi.single i (1 : F2)).sum = 1 := by
    rw [Finset.sum_map_toList]
    funext i
    simp [Pi.single_apply]
  rw [h]

theorem twice :
    zeroOp (flips (univ : Finset A).toList) * zeroOp (flips univ.toList) = 1 := by
  rw [global, ← map_mul, ← GenPauli.ofX_add, F2.vec_add_self]
  simp

section Rotations

/-- One-qubit phase from a signed detuning. -/
def turn (t : ℝ) : Matrix F2 F2 ℂ :=
  diagonal fun b => Complex.exp (((if b = 0 then t else -t : ℝ) : ℂ) * Complex.I)

theorem turn_zero : turn 0 = 1 := by
  ext i j
  by_cases h : i = j <;> simp [turn, Matrix.one_apply, h]

theorem turn_add (a b : ℝ) : turn (a + b) = turn a * turn b := by
  rw [turn, turn, turn, diagonal_mul_diagonal]
  congr 1
  funext x
  split <;> simp [← Complex.exp_add, add_mul, add_comm]

theorem turn_star (t : ℝ) : (turn t)ᴴ = turn (-t) := by
  ext x y
  by_cases h : x = y
  · subst x
    rw [conjTranspose_apply, turn, turn, diagonal_apply_eq, diagonal_apply_eq,
      ← starRingEnd_apply, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    split <;> simp
  · rw [conjTranspose_apply, turn, turn, diagonal_apply_ne _ h, diagonal_apply_ne _ (Ne.symm h),
      star_zero]

theorem bit_star : Universality.pauliXᴴ = Universality.pauliX := by
  ext x y
  have h : y = x + 1 ↔ x = y + 1 := by
    constructor <;> intro h <;> simp [h, add_assoc, F2.add_self]
  simp [Universality.pauliX,h]

theorem bit_sq : Universality.pauliX * Universality.pauliX = 1 := by
  ext x y
  simp [Matrix.mul_apply, Universality.pauliX, mul_ite, Matrix.one_apply, add_assoc, F2.add_self]

theorem turn_flip (t : ℝ) : Universality.pauliX * turn t * Universality.pauliX = turn (-t) := by
  ext x y
  simp only [Matrix.mul_apply, turn, Universality.pauliX, mul_ite, Matrix.of_apply, mul_one,
    mul_zero,
    sum_ite_eq', mem_univ, ite_true, diagonal_apply, add_assoc, F2.add_self, add_zero]
  rcases F2.eq_zero_or_eq_one x with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one y with rfl | rfl <;> simp [F2.add_self]

/-- The full rotation on the register. -/
def rotation (θ : A → ℝ) := piKron fun i => turn (θ i)

omit [DecidableEq A] in
theorem rotation_zero : rotation (0 : A → ℝ) = 1 := by
  simp [rotation, turn_zero]

omit [DecidableEq A] in
theorem rotation_star (θ : A → ℝ) : (rotation θ)ᴴ = rotation (-θ) := by
  simp only [rotation, piKron_conjTranspose, turn_star, Pi.neg_apply]

theorem rotation_add (θ φ : A → ℝ) : rotation (θ + φ) = rotation θ * rotation φ := by
  simp only [rotation, Pi.add_apply, turn_add, piKron_mul]

theorem rotation_unitary (θ : A → ℝ) : (rotation θ)ᴴ * rotation θ = 1 := by
  rw [rotation_star, ← rotation_add, neg_add_cancel, rotation_zero]

omit [DecidableEq A] in
theorem rotation_diagonal (θ : A → ℝ) :
    rotation θ = diagonal fun x => ∏ i, turn (θ i) (x i) (x i) := by
  ext x y
  rw [rotation, piKron_apply, diagonal_apply]
  split
  next h => rw [h]
  next h =>
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (diagonal_apply_ne _ hi)

/-- The mathematical product pulse is precisely the action of the
checked Raman instruction. -/
theorem pi_flip : zeroOp (flips (univ : Finset A).toList) = piKron fun _ : A =>
    Universality.pauliX := by
  ext x y
  rw [global, Pauli.toMatrix_apply, piKron_apply]
  simp [Universality.pauliX, prod_ite_zero, funext_iff]

theorem reverse_phase (θ : A → ℝ) :
    zeroOp (flips univ.toList) * rotation θ * zeroOp (flips univ.toList) = rotation (-θ) := by
  rw [pi_flip, rotation, piKron_mul, piKron_mul]
  simp only [turn_flip, rotation, Pi.neg_apply]

end Rotations

section RoundTrip

variable (v : Visit params u F W p m)

/-- The pulse at the turnaround site, simultaneous bit flip there,
retrace the journey, and flip the entire register once more. -/
def circuit (m : FlatCircuit A) : FlatCircuit A := m ++ flips univ.toList ++ flips univ.toList

private theorem start (x : Implementation params u F W p q m) : ∀ i, p i ∈ W := by
  have h := x.confined 0
  generalize x.ops = os at h
  cases os <;> exact h

def implement : Implementation params u F W p p (circuit m) :=
  ((v.trip.out.append v.gate).append (invert (start v.gate))).append
    (v.trip.back.append (invert (start v.trip.out)))

theorem gate_zero (f : Field A) : f.phase v.gate = 0 := by
  have he := v.emits
  have hz (c : Conf A) (o : Op A)
      (h : ((Machine params A).emit (layout params v.site) o).isEmpty ≠ true) :
      f.legAngle c o = 0 := by
    cases o <;> first | rfl | exact (h rfl).elim
  unfold Field.phase
  suffices ∀ os : List (Op A),
      (∀ o ∈ os, ((Machine params A).emit (layout params v.site) o).isEmpty ≠ true) →
      ∀ c, f.angle params c os = 0 from this _ he _
  intro os ho c
  induction os generalizing c with
  | nil => rfl
  | cons o os ih =>
    rw [Field.angle, hz c o (ho o List.mem_cons_self), zero_add]
    exact ih (fun r hr => ho r (List.mem_cons_of_mem _ hr)) _

theorem invert_zero (f : Field A) (hp : ∀ i, p i ∈ W) :
    f.phase (invert (params := params) (u := u) (F := F) hp) = 0 := by
  exact add_zero (0 : A → ℝ)

/-- Account for every move, including stationary spectators, in the
checked list of operations. Both trips have the same integrated phase. -/
theorem movement (f : Field A) :
    f.phase (implement v) = f.phase v.trip.out + f.phase v.trip.back := by
  let a := (v.trip.out.append v.gate).append (invert (start v.gate))
  let b := v.trip.back.append (invert (start v.trip.out))
  exact (f.phase_append a b).trans (by
    simp only [a, b, Field.phase_append, gate_zero, invert_zero, add_zero])

theorem steps : (implement v).ops.length = v.steps + 2 := by
  change ((v.trip.out.ops ++ v.gate.ops ++ [pulse A]) ++
    (v.trip.back.ops ++ [pulse A])).length = 2 * v.trip.out.ops.length + v.gate.ops.length + 2
  rw [List.length_append, List.length_append, List.length_append, List.length_append,
    v.trip.paired.cost.1]
  simp only [List.length_singleton]
  omega

theorem time :
    (implement v).trace.totalDur = v.time + 2 * params.tRaman := by
  change v.trip.out.trace.totalDur + v.gate.trace.totalDur + params.tRaman +
    (v.trip.back.trace.totalDur + params.tRaman) =
    2 * v.trip.out.trace.totalDur + v.gate.trace.totalDur + 2 * params.tRaman
  rw [v.trip.paired.cost.2]
  omega

theorem zeroOp_circuit (m : FlatCircuit A) : zeroOp (circuit m) = zeroOp m := by
  rw [circuit, zeroOp_append, zeroOp_append, ← Matrix.mul_assoc, twice, Matrix.one_mul]

omit [Fintype A] in
theorem no_measure (xs : List A) : (flips xs).numMeas = 0 := by
  induction xs with
  | nil => rfl
  | cons i xs ih => exact ih

theorem count_meas (m : FlatCircuit A) : (circuit m).numMeas = m.numMeas := by
  simp [circuit, FlatCircuit.numMeas_append, no_measure]

/-- The actual matrix with transport phases in both directions. The
central operation can be a selective measurement branch. -/
def run (f : Field A) (G : Matrix (A → F2) (A → F2) ℂ) :=
  zeroOp (flips univ.toList) * rotation (f.phase v.trip.back) *
    zeroOp (flips univ.toList) * G * rotation (f.phase v.trip.out)

theorem run_eq (f : Field A) (G : Matrix (A → F2) (A → F2) ℂ)
    (h : Commute G (rotation (f.phase v.trip.out))) :
    run v f G = G := by
  rw [run, ← f.paired v.trip.paired, reverse_phase, Matrix.mul_assoc, h.eq,
    ← Matrix.mul_assoc, ← rotation_add, neg_add_cancel, rotation_zero, Matrix.one_mul]

/-- No measurement results are lost or added by either echo pulse. -/
def extend (m n : FlatCircuit A) (hn : n.numMeas = 0) :
    (Fin m.numMeas → F2) ≃ (Fin (m ++ n).numMeas → F2) where
  toFun y := (FlatCircuit.splitRecord m n).symm (y,0)
  invFun y := (FlatCircuit.splitRecord m n y).1
  left_inv y := by simp
  right_inv y := by
    apply (FlatCircuit.splitRecord m n).injective
    rw [Equiv.apply_symm_apply]
    refine Prod.ext rfl ?_
    funext i
    exact (Nat.not_lt_zero _ (i.isLt.trans_eq hn)).elim

def outcomes (m : FlatCircuit A) :
    (Fin m.numMeas → F2) ≃ (Fin (circuit m).numMeas → F2) :=
  (extend m _ (no_measure univ.toList)).trans
    (extend _ _ (no_measure univ.toList))

theorem branch (m : FlatCircuit A) (y : Fin m.numMeas → F2) :
    (circuit m).branchOp (outcomes m y) = m.branchOp y := by
  let x : FlatCircuit A := flips univ.toList
  change (m ++ x ++ x).branchOp ((FlatCircuit.splitRecord (m ++ x) x).symm
    ((FlatCircuit.splitRecord m x).symm (y, 0), 0)) = _
  rw [FlatCircuit.branchOp_splitRecord_symm, FlatCircuit.branchOp_splitRecord_symm]
  change zeroOp x * (zeroOp x * m.branchOp y) = _
  rw [← Matrix.mul_assoc, twice, Matrix.one_mul]

theorem rydberg (ps : List (A × A)) (θ : A → ℝ) :
    Commute (zeroOp (emitRydberg ps)) (rotation θ) := by
  induction ps with
  | nil => exact Commute.one_left _
  | cons x ps ih =>
    rcases x with ⟨a,b⟩
    by_cases h : a = b
    · simpa [emitRydberg,h] using ih
    · have he : emitRydberg ((a,b) :: ps) = .gate (.CZ a b h) :: emitRydberg ps := by
        simp [emitRydberg,h]
      rw [he,zeroOp_gate]
      apply ih.mul_left
      rw [rotation_diagonal]
      change Commute (Clifford.cz a b) _
      rw [Commute, SemiconjBy, Clifford.cz, diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 1
      funext i
      exact mul_comm _ _

theorem readout (qs : List A) (b : A → F2) (θ : A → ℝ) :
    Commute ((readoutLayer qs).branchOp (bits qs b)) (rotation θ) := by
  rw [Commute, SemiconjBy, rotation_diagonal]
  apply Matrix.mulVecLin_injective
  refine LinearMap.ext fun ψ => ?_
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, ← mulVec_mulVec, ← mulVec_mulVec]
  funext x
  rw [readoutLayer_mulVec, mulVec_diagonal, mulVec_diagonal, readoutLayer_mulVec]
  split <;> simp

end RoundTrip

end

end AtomArray.Transport.Echo
