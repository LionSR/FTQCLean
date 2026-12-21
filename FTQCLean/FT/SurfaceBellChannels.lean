/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceBellInstruments

/-!
# Reference-preserving live output channels

The live ket comparison also holds at channel level. These theorems
make the two frames explicit with an arbitrary finite reference.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (bitSign sign_add)

namespace LatticeSurgery.Seam.Parallel.Bell

/-!
## The live channel with an untouched reference

Write the channel on an arbitrary Hermitian input supported on
the code in its data columns. Input and output frames are actual
Paulis in this comparison. They need not be known to the runner.
-/

section Reference

open scoped Kronecker
open Memory (Gate)
open Memory.Extraction (MemoryDraw)

variable {n m T : ℕ} {R : Type} [Fintype R] [DecidableEq R]

abbrev Joint (n m : ℕ) (R : Type) := Matrix (SurfReg n m × R) (SurfReg n m × R) ℂ

noncomputable def evolve (M : RegOp n m) (ρ : Joint n m R) :=
  (M ⊗ₖ (1 : Matrix R R ℂ)) * ρ * (M ⊗ₖ (1 : Matrix R R ℂ))ᴴ

theorem evolve_mul (A B : RegOp n m) (ρ : Joint n m R) :
    evolve A (evolve B ρ) = evolve (A * B) ρ := by
  unfold evolve
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_assoc, ← Matrix.conjTranspose_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul]

theorem evolve_one (ρ : Joint n m R) : evolve 1 ρ = ρ := by
  simp [evolve]

variable {I B : Type} [Fintype I] [Fintype B] [DecidableEq B]
    {K V : I → RegOp n m} {P : B → RegOp n m} {label : I → B}

theorem sector (h : Resolves (surfRegCode n m) V P label) (M N : RegOp n m)
    (eq : ∀ i, K i * M = N * V i) (b : B) (ρ : Joint n m R) (herm : ρ.IsHermitian)
    (enc : ∀ r j, (fun x => ρ (x, r) j) ∈ surfRegCode n m) :
    (∑ i with label i = b, evolve (K i) (evolve M ρ)) = evolve N (evolve (P b) ρ) := by
  have pass (i : I) : evolve (K i) (evolve M ρ) = evolve N (evolve (V i) ρ) := by
    rw [evolve_mul, eq, evolve_mul]
  have sum : (∑ i with label i = b, evolve (V i) ρ) = evolve (P b) ρ :=
    h.channel b ρ herm enc
  simp_rw [pass]
  rw [← sum]
  simp only [evolve, Finset.mul_sum, Finset.sum_mul]

end Reference

/-!
## Gate and merge channels in the surviving frame

No recovery is appended to the live output of either circuit. For
the merge the equality is separate for each actual parity bit.
-/

section Channels

open scoped Kronecker
open Memory (Gate)
open Memory.Extraction (MemoryDraw)

variable {n m T : ℕ} {R : Type} [Fintype R] [DecidableEq R]

variable (ρ : Joint n m R) (herm : ρ.IsHermitian)
    (enc : ∀ r j, (fun x => ρ (x, r) j) ∈ surfRegCode n m)

include herm enc in
theorem merge_channel (a : Frame n m) (g : Pair n) (f : Faults m T) (d : EndDraw m)
    (good : ¬ (augmented f (enter g a) d.arrive).Fails) (b : F2) :
    (∑ t with parity t = b, evolve (surgery g f d t) (evolve a.op ρ)) =
      evolve (leave g a d).op (evolve (g.ideal m b) ρ) := by
  refine sector (surgery_resolves g f d a good) _ _ ?_ b ρ herm enc
  intro t
  rw [align, ← Matrix.mul_assoc, Frame.op_coiso, Matrix.one_mul]

include herm enc in
theorem gate_channel (a : Frame n m) (g : Gate) {i j : Fin n} (ne : i ≠ j)
    (f : MemoryDraw m T) (d : EndDraw m)
    (good : ¬ (account f (afterPair g i j a) d.arrive).Fails) :
    (∑ t, evolve (gate g i j f d t) (evolve a.op ρ)) =
      evolve (a.place i j d.release).op (evolve (g.ideal i m) ρ) := by
  let B := a.place i j d.release
  let K := gate g i j f d
  let U := g.ideal i m
  let V := fun t => Uᴴ * align a B K t
  have h := gate_resolves g ne f d a good
  have iso : U * Uᴴ = 1 := mul_eq_one_comm.mp (g.isometry i m)
  have step : Resolves (surfRegCode n m) V (fun _ : Unit => 1) (fun _ => ()) := by
    refine { actual := tp_correct (align_tp a B (gate_tp g ne f d)) (A := fun _ => Uᴴ)
               (fun _ => by rw [Matrix.conjTranspose_conjTranspose, iso])
             ideal := h.ideal
             maps := h.maps
             cut := h.cut
             branch := ?_ }
    intro t
    obtain ⟨c, branch⟩ := h.branch t
    refine ⟨c, fun ψ hψ => ?_⟩
    have eq := branch _ (g.maps i hψ)
    rw [compareGate, Matrix.mulVec_mulVec ψ _ (g.ideal i _), Matrix.mul_assoc,
      g.isometry, Matrix.mul_one, Matrix.one_mulVec] at eq
    rw [show V t = Uᴴ * align a B K t from rfl, ← Matrix.mulVec_mulVec]
    change Uᴴ *ᵥ (align a B K t *ᵥ ψ) = _
    rw [eq, Matrix.mulVec_smul, Matrix.mulVec_mulVec, g.isometry, Matrix.one_mulVec]
  have pass (t) : K t * a.op = (B.op * U) * V t := by
    dsimp only [V, align]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc U, iso, Matrix.one_mul,
      ← Matrix.mul_assoc B.op, B.op_coiso, Matrix.one_mul]
  have law := sector step _ _ pass () ρ herm enc
  simpa only [filter_true, evolve_one, ← evolve_mul] using law

end Channels

end LatticeSurgery.Seam.Parallel.Bell
