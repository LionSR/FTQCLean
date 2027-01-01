/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Bell.Merge

/-!
# Pauli frames on a patch register

The frame is a product over the patches. A two-patch operation
commutes with the spectator factors, even on an entangled input.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Bell

/-!
## A Pauli frame on an arbitrary register

The frame is a proof variable, never an input to the decoder. The
product over spectator patches is kept explicitly, allowing the
register to be entangled across all patches.
-/

section Frames

open PatchRegister

abbrev Single (m : ℕ) := Mask (SurfaceQubit m)
abbrev Frame (n m : ℕ) := Fin n → Single m
abbrev RegOp (n m : ℕ) := Matrix (SurfReg n m) (SurfReg n m) ℂ

namespace Frame

variable {n m : ℕ} (a : Frame n m)

noncomputable def part (s : Finset (Fin n)) : RegOp n m :=
  s.noncommProd (fun i => onPatch i (pa (a i))) (fun _ _ _ _ h => onPatch_comm h _ _)

noncomputable def op : RegOp n m := a.part univ

theorem op_iso : a.opᴴ * a.op = 1 := by
  unfold op part
  apply Finset.noncommProd_induction _ _ _ (fun A => Aᴴ * A = 1)
  · exact fun _ _ => Matrix.isometry_mul
  · simp
  · intro i _
    rw [onPatch_adjoint, onPatch_mul, pa_iso, onPatch_one]

theorem op_coiso : a.op * a.opᴴ = 1 := mul_eq_one_comm.mp a.op_iso

@[simp] theorem op_zero : (0 : Frame n m).op = 1 := by
  unfold op part
  apply Finset.noncommProd_induction _ _ _ (fun A => A = 1)
  · rintro _ _ rfl rfl
    exact one_mul _
  · rfl
  · intro i _
    rw [Pi.zero_apply, pa_zero, onPatch_one]

theorem mass_op (ψ : SurfReg n m → ℂ) : mass (a.op *ᵥ ψ) = mass ψ := by
  apply Complex.ofReal_injective
  rw [mass_complex, mass_complex, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, op_iso, Matrix.one_mulVec]

theorem part_single {i : Fin n} {s : Finset (Fin n)} (h : i ∈ s) :
    a.part s = onPatch i (pa (a i)) * a.part (s.erase i) :=
  (s.mul_noncommProd_erase h (fun i => onPatch i (pa (a i)))
    (fun _ _ _ _ hi => onPatch_comm hi _ _)).symm

theorem part_same {b : Frame n m} {s : Finset (Fin n)} (h : ∀ i ∈ s, a i = b i) :
    a.part s = b.part s := by
  unfold part
  exact Finset.noncommProd_congr rfl (fun i hi => congrArg (fun p => onPatch i (pa p)) (h i hi)) _

theorem part_move (s : Finset (Fin n)) (K : RegOp n m)
    (h : ∀ i ∈ s, K * onPatch i (pa (a i)) = onPatch i (pa (a i)) * K) :
    K * a.part s = a.part s * K := by
  unfold part
  exact (Finset.noncommProd_commute _ _ _ K h).eq

end Frame

end Frames

/-!
## Splitting out the active pair from a live register

A lifted two-patch instrument sees precisely the two local masks.
Placement preserves the frame on every spectator.
-/

section PairFrame

open PatchRegister

variable {m n : ℕ} {i j : Fin n}

def packMask (a b : Single m) : Sheet m := (Sum.elim a.1 b.1, Sum.elim a.2 b.2)

def side (r : Sheet m) (right : Bool) : Single m :=
  if right then (r.1 ∘ Sum.inr, r.2 ∘ Sum.inr) else (r.1 ∘ Sum.inl, r.2 ∘ Sum.inl)

theorem pack_side (r : Sheet m) : packMask (side r false) (side r true) = r := by
  apply Prod.ext <;> funext q <;> cases q <;> rfl

def raw {I : Type} (a : Mask I) : Pauli I := ⟨a.1, a.2, 0⟩

theorem pa_raw {I : Type} [Fintype I] [DecidableEq I] (a : Mask I) :
    pa a = Pauli.toMatrix (raw a) := by
  ext y x
  simp [pa_apply, raw, Pauli.toMatrix_apply, F2.sign]

theorem pair_op (h : i ≠ j) (a b : Single m) :
    onPatch i (pa a) * onPatch j (pa b) = lift i j (pa (packMask a b)) := by
  have t : raw (packMask a b) = GenPauli.tensor (raw a, raw b) := by
    ext1 <;> simp [raw, packMask]
  rw [onPatch_left h, onPatch_right h, lift_mul h, pa_raw, pa_raw, pa_raw, t, toMatrix_tensor]

namespace Frame

def pair (a : Frame n m) (i j : Fin n) := packMask (a i) (a j)

def place (a : Frame n m) (i j : Fin n) (r : Sheet m) : Frame n m :=
  fun k => if k = i then side r false else if k = j then side r true else a k

theorem pair_place (h : i ≠ j) (a : Frame n m) (r : Sheet m) :
    (a.place i j r).pair i j = r := by
  simp [pair, place, Ne.symm h, pack_side]

theorem part_pair (h : i ≠ j) (a : Frame n m) :
    a.op = lift i j (pa (a.pair i j)) * a.part ((univ.erase i).erase j) := by
  rw [op, part_single a (mem_univ i), part_single a (show j ∈ univ.erase i by simp [Ne.symm h]),
    ← Matrix.mul_assoc, pair_op h]
  rfl

theorem place_op (h : i ≠ j) (a : Frame n m) (r : Sheet m) :
    (a.place i j r).op = lift i j (pa r) * a.part ((univ.erase i).erase j) := by
  rw [part_pair h, pair_place h, part_same (a.place i j r) (b := a)]
  intro k hk
  simp only [mem_erase] at hk
  simp [place, hk.1, hk.2.1]

end Frame

end PairFrame

/-!
## Lifting a local frame identity with spectators

Each statement is a matrix relation for the whole register, with
no separability or product-state hypothesis.
-/

section Spectators

open PatchRegister

variable {n m : ℕ} {i j : Fin n}

namespace Frame

theorem pair_move (h : i ≠ j) (a : Frame n m) (K : QubitOp (Patches m)) :
    lift i j K * a.part ((univ.erase i).erase j) =
      a.part ((univ.erase i).erase j) * lift i j K := by
  apply Frame.part_move
  intro k hk
  simp only [mem_erase] at hk
  rw [Matrix.ext_iff_mulVec]
  intro ψ
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, onPatch_lift_comm h hk.2.1 hk.1]

theorem lift_act (h : i ≠ j) (a : Frame n m) (b : Sheet m)
    {K V : QubitOp (Patches m)} (e : Scales (K * pa (a.pair i j)) (pa b * V)) :
    Scales (lift i j K * a.op) ((a.place i j b).op * lift i j V) := by
  rw [Frame.part_pair h a, place_op h, Matrix.mul_assoc, ← pair_move h,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc (lift i j (pa _)), lift_mul h, lift_mul h]
  apply Scales.right
  obtain ⟨c, eq⟩ := e
  refine ⟨c, ?_⟩
  ext x y
  simp only [eq, lift, Matrix.smul_apply, smul_eq_mul, mul_assoc]

def set (a : Frame n m) (i : Fin n) (b : Single m) : Frame n m := Function.update a i b

theorem single_drop (a : Frame n m) (i : Fin n) (b : Single m) :
    (a.set i b).op = onPatch i (pa b) * a.part (univ.erase i) := by
  unfold set
  rw [op, part_single _ (mem_univ i), Function.update_self, part_same _ (b := a)]
  intro k hk
  exact Function.update_of_ne (mem_erase.mp hk).1 _ _

theorem single_move (a : Frame n m) (i : Fin n) (K : QubitOp (SurfaceQubit m)) :
    onPatch i K * a.part (univ.erase i) = a.part (univ.erase i) * onPatch i K :=
  a.part_move _ _ (fun _ hk => onPatch_comm (Ne.symm (mem_erase.mp hk).1) _ _)

theorem single_eq (a : Frame n m) (i : Fin n) (b : Single m)
    {K V : QubitOp (SurfaceQubit m)} {c : ℂ} (e : K * pa (a i) = c • (pa b * V)) :
    onPatch i K * a.op = c • ((a.set i b).op * onPatch i V) := by
  rw [single_drop, op, part_single a (mem_univ i), Matrix.mul_assoc, ← single_move,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc (onPatch i (pa _)), onPatch_mul, onPatch_mul]
  rw [e, onPatch_smul, Matrix.smul_mul]

theorem single_act (a : Frame n m) (i : Fin n) (b : Single m)
    {K V : QubitOp (SurfaceQubit m)} (e : Scales (K * pa (a i)) (pa b * V)) :
    Scales (onPatch i K * a.op) ((a.set i b).op * onPatch i V) := by
  obtain ⟨c, eq⟩ := e
  exact ⟨c, a.single_eq i b eq⟩

end Frame

end Spectators

/-!
## Transposing a frame under Hadamard

This is the actual register relabelling and transversal Hadamard. No
commutation condition on the X and Z components is required. A Pauli
with both components on one qubit is allowed.
-/

section Rotation

open SurfaceDual SurfaceUniversal

variable {I : Type} [Fintype I] [DecidableEq I] {σ : I → I}

def turn (σ : I → I) (a : Mask I) : Mask I := (a.2 ∘ σ, a.1 ∘ σ)

omit [Fintype I] [DecidableEq I] in
theorem turn_twice (h : Function.Involutive σ) (a : Mask I) : turn σ (turn σ a) = a := by
  simp [turn, Function.comp_assoc, h.comp_self]

theorem turn_x (h : Function.Involutive σ) (v : I → F2) :
    hperm σ * shift v = zph (v ∘ σ) * hperm σ := by
  have k : hperm σ * zph (v ∘ σ) * hperm σ = shift v := by
    have w := hperm_conj_ofZ h (v ∘ σ)
    rw [Function.comp_assoc, h.comp_self, Function.comp_id] at w
    exact w
  rw [← k, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hperm_mul_self h, Matrix.one_mul]

theorem turn_z (h : Function.Involutive σ) (v : I → F2) :
    hperm σ * zph v = shift (v ∘ σ) * hperm σ := by
  have k : hperm σ * zph v * hperm σ = shift (v ∘ σ) := hperm_conj_ofZ h v
  rw [← k, Matrix.mul_assoc _ (hperm _) (hperm _), hperm_mul_self h, Matrix.mul_one]

theorem turn_pa (h : Function.Involutive σ) (a : Mask I) :
    Scales (hperm σ * pa a) (pa (turn σ a) * hperm σ) := by
  rw [pa, CodeGrowth.W, ← Matrix.mul_assoc, turn_x h, Matrix.mul_assoc, turn_z h,
    ← Matrix.mul_assoc]
  exact (kick_pa (turn σ a)).right _

variable {m : ℕ}

def rotate (b : Bool) (a : Single m) : Single m :=
  if b then turn trq a else a

def rotateBoth (b : Bool) (a : Sheet m) : Sheet m :=
  if b then turn (trP m) a else a

theorem rotate_packed (b : Bool) (a c : Single m) :
    rotateBoth b (packMask a c) = packMask (rotate b a) (rotate b c) := by
  cases b with
  | false => rfl
  | true => apply Prod.ext <;> funext i <;> cases i <;> rfl

theorem rotate_side (b right : Bool) (a : Sheet m) :
    side (rotateBoth b a) right = rotate b (side a right) := by
  cases b <;> cases right <;> rfl

end Rotation

end LatticeSurgery.Seam.Parallel.Bell
