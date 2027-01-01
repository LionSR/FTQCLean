/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Bell.Frames

/-!
# The physical register instruments

We track the outgoing Pauli for each orientation, gate and readout.
The register instruments are complete on the full Hilbert space.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Bell

/-!
## Smooth and rough merges at the register boundary

The rough orientation transforms both the incoming and the outgoing
masks. The visible parity uses the same native Z reports in the
oriented basis.
-/

section Oriented

open SurfaceDual PatchRegister

variable {m n T : ℕ}

theorem orient_act (g : Pair n) {K V : QubitOp (Patches m)} (a b : Sheet m)
    (e : Scales (K * pa (rotateBoth g.rough a)) (pa b * V)) :
    Scales (g.oriented K * pa a) (pa (rotateBoth g.rough b) * g.oriented V) := by
  by_cases h : g.rough
  · simp only [Pair.oriented, rotateBoth, h, ↓reduceIte] at e ⊢
    have p (c : Sheet m) : Scales (dual m * pa c) (pa (turn (trP m) c) * dual m) :=
      turn_pa (trP_involutive m) c
    rw [Matrix.mul_assoc]
    refine ((p a).left _).trans ?_
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (dual _) K]
    refine ((e.left _).right _).trans ?_
    rw [← Matrix.mul_assoc (dual m) (pa b)]
    simp only [← Matrix.mul_assoc]
    exact ((p b).right V).right _
  · simpa [Pair.oriented, rotateBoth, h] using e

noncomputable def surgery (g : Pair n) (f : Faults m T) (d : EndDraw m) (r : MergeTape m T) :=
  lift g.i g.j (g.oriented (merge f d r))

theorem surgery_tp (g : Pair n) (f : Faults m T) (d : EndDraw m) : Kraus.IsTP (surgery g f d) := by
  apply lift_tp g.ne
  by_cases h : g.rough
  · simp only [Pair.oriented, h, ↓reduceIte]
    exact tp_after (tp_correct (merge_tp f d) (A := fun _ => dual m)
      (fun _ => dual_isometry m)) (dual_isometry m)
  · simpa [Pair.oriented, h] using merge_tp f d

def enter (g : Pair n) (a : Frame n m) := rotateBoth g.rough (a.pair g.i g.j)

def leave (g : Pair n) (a : Frame n m) (d : EndDraw m) :=
  a.place g.i g.j (rotateBoth g.rough d.release)

theorem surgery_scale (g : Pair n) (f : Faults m T) (d : EndDraw m)
    (a : Frame n m) (r : MergeTape m T) :
    Scales (surgery g f d r * a.op)
      ((leave g a d).op * g.actual (augmented f (enter g a) d.arrive) (mergeView r)) :=
  a.lift_act g.ne _ (orient_act g _ _ (merge_scale f d _ r))

end Oriented

/-!
## Protected gates with incoming and outgoing frames

The first patch receives the transversal operation, then the pair
undergoes the noisy repeated scans and the destructive terminal.
The idle case uses the same physical memory.
-/

section Gate

open Memory (Gate)
open Memory.Extraction (MemoryDraw)
open SurfaceDual SurfaceUniversal PatchRegister

variable {n m T : ℕ}

def had : Gate → Bool
  | .had => true
  | _ => false

theorem matrix_pass (g : Gate) (a : Single m) :
    Scales (g.matrix m * pa a) (pa (rotate (had g) a) * g.matrix m) := by
  cases g with
  | idle => simp only [Gate.matrix, Matrix.one_mul, Matrix.mul_one]; exact .refl _
  | had => exact turn_pa trq_involutive a
  | x =>
    have e : Gate.x.matrix m = pa (surfaceXLog m, 0) := by
      rw [pa, CodeGrowth.W, zph_zero, Matrix.mul_one]
      rfl
    rw [e]
    exact pa_comm _ _
  | z =>
    have e : Gate.z.matrix m = pa (0, surfaceZLogRight m) := by
      rw [pa, CodeGrowth.W, shift_zero', Matrix.one_mul]
      rfl
    rw [e]
    exact pa_comm _ _

def afterGate (g : Gate) (i : Fin n) (a : Frame n m) := a.set i (rotate (had g) (a i))

theorem gate_pass (g : Gate) (i : Fin n) (a : Frame n m) :
    Scales (g.ideal i m * a.op) ((afterGate g i a).op * g.ideal i m) :=
  a.single_act _ _ (matrix_pass g _)

noncomputable def recover (i j : Fin n) (f : MemoryDraw m T) (d : EndDraw m) (r : MemTape m T) :=
  lift i j (memory f d r)

theorem recover_tp {i j : Fin n} (h : i ≠ j) (f : MemoryDraw m T) (d : EndDraw m) :
    Kraus.IsTP (recover i j f d) := lift_tp h (memory_tp f d)

theorem recover_scale {i j : Fin n} (h : i ≠ j) (f : MemoryDraw m T) (d : EndDraw m)
    (a : Frame n m) (r : MemTape m T) :
    Scales (recover i j f d r * a.op)
      ((a.place i j d.release).op *
        (account f (a.pair i j) d.arrive).recover i j (memView r)) :=
  a.lift_act h _ (memory_scale f d _ r)

noncomputable def gate (g : Gate) (i j : Fin n) (f : MemoryDraw m T) (d : EndDraw m)
    (r : MemTape m T) := recover i j f d r * g.ideal i m

theorem gate_tp (g : Gate) {i j : Fin n} (h : i ≠ j) (f : MemoryDraw m T) (d : EndDraw m) :
    Kraus.IsTP (gate g i j f d) := tp_after (recover_tp h f d) (g.isometry i m)

end Gate

/-!
## Destructive logical readout of a live patch

The input X component shifts the reported word and hence enters the
readout error test. The Z component contributes a unit sign depending
on that word. The frame is cleared only on the replaced patch. This
calculation allows an arbitrary normalized replacement, including a
delivered T state.
-/

section Readout

open PatchRegister

variable {n m : ℕ}

def observed (e : PatchWord m) (a : Single m) := e + a.1

noncomputable def readPhase (e y : PatchWord m) (a : Single m) :=
  F2.sign ℂ (a.2 ⬝ᵥ (y + observed e a))

theorem phase_unit (e y : PatchWord m) (a : Single m) :
    Complex.normSq (readPhase e y a) = 1 := by
  simp [readPhase, F2.sign]

theorem read_entry (out : PatchWord m → ℂ) (e y : PatchWord m) (a : Single m) :
    (Readout.replace out y * shift e) * pa a =
      readPhase e y a • (pa (0 : Single m) * (Readout.replace out y * shift (observed e a))) := by
  rw [pa_zero, Matrix.one_mul, pa, CodeGrowth.W, ← Matrix.mul_assoc,
    Matrix.mul_assoc (Readout.replace out y) (shift e) (shift a.1),
    LatticeSurgery.Seam.Time.shift_mul_shift, ← show observed e a = e + a.1 from rfl]
  ext w x
  rw [zph_eq, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  have h (z : PatchWord m) :
      (Readout.replace out y * shift z) w x = if x = y + z then out w else 0 := by
    simp [Matrix.mul_apply, Readout.replace, LatticeSurgery.Seam.Persistent.shift_apply,
      vecMulVec_apply, Pi.single_apply, mul_ite,
      show x + z = y ↔ x = y + z from eq_comm.trans (Memory.Extraction.move_flip y x z)]
  rw [h]
  split
  · next hx => rw [hx, mul_comm]; rfl
  · simp

theorem read_pass (i : Fin n) (out : PatchWord m → ℂ) (e y : PatchWord m) (a : Frame n m) :
    Readout.actual i out e y * a.op = readPhase e y (a i) •
      ((a.set i 0).op * Readout.actual i out (observed e (a i)) y) :=
  a.single_eq i 0 (read_entry out e y (a i))

end Readout

/-!
## Probability laws for live frames

Alignment is a comparison in the proof, never an operation in the
circuit. It strips off the output frame by its adjoint. Completeness
of the actual instrument and orthogonality of the ideal records fix
the probabilities despite arbitrary branch scalars.
-/

section Alignment

variable {n m : ℕ} {I J B : Type} [Fintype I] [Fintype J] [Fintype B] [DecidableEq B]

noncomputable def align (a b : Frame n m) (K : I → RegOp n m) (r : I) :=
  b.opᴴ * (K r * a.op)

theorem align_tp (a b : Frame n m) {K : I → RegOp n m} (tp : Kraus.IsTP K) :
    Kraus.IsTP (align a b K) :=
  tp_correct (tp_after tp a.op_iso) (A := fun _ => b.opᴴ)
    (fun _ => by rw [Matrix.conjTranspose_conjTranspose, b.op_coiso])

omit [Fintype I] in
theorem reframe (a b : Frame n m) (K : I → RegOp n m) (r : I) (ψ : SurfReg n m → ℂ) :
    K r *ᵥ (a.op *ᵥ ψ) = b.op *ᵥ (align a b K r *ᵥ ψ) := by
  rw [align, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, b.op_coiso,
    Matrix.one_mul]

theorem align_resolves (a b : Frame n m) {K : I → RegOp n m} {V : J → RegOp n m}
    {P : B → RegOp n m} {label : J → B} (tp : Kraus.IsTP K)
    (good : Resolves (surfRegCode n m) V P label)
    (view : I → J) (h : ∀ r, Scales (K r * a.op) (b.op * V (view r))) :
    Resolves (surfRegCode n m) (align a b K) P (label ∘ view) where
  actual := align_tp a b tp
  ideal := good.ideal
  maps := good.maps
  cut := good.cut
  branch r := by
    obtain ⟨c, hc⟩ := h r
    obtain ⟨d, hd⟩ := good.branch (view r)
    refine ⟨c * d, fun ψ enc => ?_⟩
    rw [align, hc, Matrix.mul_smul, ← Matrix.mul_assoc, b.op_iso, Matrix.one_mul,
      Matrix.smul_mulVec, hd ψ enc, smul_smul]
    rfl

theorem stays {K : I → RegOp n m} {P : B → RegOp n m} {label : I → B}
    (h : Resolves (surfRegCode n m) K P label)
    {ψ : SurfReg n m → ℂ} (enc : ψ ∈ surfRegCode n m) (r : I) :
    K r *ᵥ ψ ∈ surfRegCode n m := by
  obtain ⟨c, hc⟩ := h.branch r
  rw [hc _ enc]
  exact Submodule.smul_mem _ _ (h.maps _ _ enc)

end Alignment

/-!
## Comparison with the original memory and parity instruments

A good adjusted fault label suffices uniformly on the register code.
For a gate the comparison factors out the ideal unitary on the input
side, so that the projective comparison is with the identity.
-/

section Comparison

open Memory (Gate)
open Memory.Extraction (MemoryDraw)

variable {n m T : ℕ}

theorem surgery_resolves (g : Pair n) (f : Faults m T) (d : EndDraw m)
    (a : Frame n m) (h : ¬ (augmented f (enter g a) d.arrive).Fails) :
    Resolves (surfRegCode n m) (align a (leave g a d) (surgery g f d))
      (g.ideal m) parity :=
  align_resolves a (leave g a d) (surgery_tp g f d) (g.resolves _ h)
    mergeView (surgery_scale g f d a)

def afterPair (g : Gate) (i j : Fin n) (a : Frame n m) := (afterGate g i a).pair i j

theorem gate_scale (g : Gate) {i j : Fin n} (h : i ≠ j) (f : MemoryDraw m T)
    (d : EndDraw m) (a : Frame n m) (r : MemTape m T) :
    Scales (gate g i j f d r * a.op)
      ((a.place i j d.release).op *
        ((account f (afterPair g i j a) d.arrive).recover i j (memView r) * g.ideal i m)) := by
  have eq : (afterGate g i a).place i j d.release = a.place i j d.release := by
    funext k
    by_cases hi : k = i <;> simp [Frame.place, hi, afterGate, Frame.set]
  rw [gate, Matrix.mul_assoc]
  refine ((gate_pass g i a).left _).trans ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc (Frame.op _), ← eq]
  exact (recover_scale h f d (afterGate g i a) r).right _

noncomputable def compareGate (g : Gate) (i j : Fin n) (f : MemoryDraw m T)
    (d : EndDraw m) (a : Frame n m) (r : MemTape m T) :=
  align a (a.place i j d.release) (gate g i j f d) r * (g.ideal i m)ᴴ

theorem gate_resolves (g : Gate) {i j : Fin n} (h : i ≠ j) (f : MemoryDraw m T)
    (d : EndDraw m) (a : Frame n m)
    (ok : ¬ (account f (afterPair g i j a) d.arrive).Fails) :
    Resolves (surfRegCode n m) (compareGate g i j f d a) (fun _ : Unit => 1) (fun _ => ()) := by
  let V := (account f (afterPair g i j a) d.arrive)
  have truth := V.resolves h ok
  refine { actual := tp_after (align_tp a (a.place i j d.release) (gate_tp g h f d)) ?_
           ideal := truth.ideal
           maps := truth.maps
           cut := truth.cut
           branch := ?_ }
  · rw [Matrix.conjTranspose_conjTranspose, mul_eq_one_comm.mpr (g.isometry i m)]
  · intro r
    obtain ⟨c, hc⟩ := gate_scale g h f d a r
    obtain ⟨v, hv⟩ := truth.branch (memView r)
    refine ⟨c * v, fun ψ enc => ?_⟩
    rw [compareGate, align, hc, Matrix.mul_smul, ← Matrix.mul_assoc,
      Frame.op_iso, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc,
      mul_eq_one_comm.mpr (g.isometry i m), Matrix.mul_one, Matrix.smul_mulVec]
    exact (congrArg (c • ·) (hv ψ enc)).trans (smul_smul ..)

end Comparison

/-!
## Agreement after a destructive logical read and replacement

The controller receives the decoded bit, and may use it immediately.
The physical output needs to match the requested ket up to scalar on
good, positive-mass draws. Its normalization is needed independently.
For a T request this is where the actual delivery theorem is used.
-/

section Replacement

variable {m n : ℕ}

abbrev Follow (n m : ℕ) := F2 → (SurfReg n m → ℂ) → ℝ

def Homogeneous (C : Follow n m) : Prop :=
  ∀ b (c : ℂ) ψ, C b (c • ψ) = Complex.normSq c * C b ψ

def Agrees (a : Frame n m) (C D : Follow n m) : Prop :=
  ∀ b ψ, ψ ∈ surfRegCode n m → C b (a.op *ᵥ ψ) = D b ψ

theorem reset_mem (i : Fin n) {out φ : PatchWord m → ℂ}
    (enc : φ ∈ (surfaceCode m).toStabCode.codeSpace) (ok : ∃ c : ℂ, out = c • φ)
    (e y : PatchWord m) {ψ : SurfReg n m → ℂ} (hψ : ψ ∈ surfRegCode n m) :
    Readout.actual i out e y *ᵥ ψ ∈ surfRegCode n m := by
  obtain ⟨c, rfl⟩ := ok
  rw [show y = y + e + e by rw [add_assoc, F2.vec_add_self, add_zero], Readout.actual_eq]
  exact Readout.maps i (Submodule.smul_mem _ _ enc) _ hψ

theorem read_agrees (a : Frame n m) (i : Fin n) (dst : Target) {out : PatchWord m → ℂ}
    (unit : mass out = 1) (ok : ∃ c : ℂ, out = c • Target.ket m dst) (e : PatchWord m)
    (good : ¬ Readout.Fails (observed e (a i))) {C D : Follow n m}
    (hc : Homogeneous C) (hd : Homogeneous D) (next : Agrees (a.set i 0) C D)
    {ψ : SurfReg n m → ℂ} (enc : ψ ∈ surfRegCode n m) :
    ∑ y, C (Readout.decoded y) (Readout.actual i out e y *ᵥ (a.op *ᵥ ψ)) =
      ∑ z, D (Readout.rawBit z) (Readout.ideal i (Target.ket m dst) z *ᵥ ψ) := by
  refine Eq.trans ?_ (Readout.continuation i unit (Target.norm m dst) ok good D hd enc)
  refine sum_congr rfl fun y _ => ?_
  rw [Matrix.mulVec_mulVec, read_pass, Matrix.smul_mulVec, hc, phase_unit, one_mul,
    ← Matrix.mulVec_mulVec]
  exact next _ _ (reset_mem _ (Target.mem m dst) ok _ _ enc)

end Replacement

end LatticeSurgery.Seam.Parallel.Bell
