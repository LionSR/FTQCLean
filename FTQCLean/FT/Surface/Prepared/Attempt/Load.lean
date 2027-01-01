/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Initialization.Square

/-!
# Loading a noisy pair into the Bell circuit

An input Pauli on the plus and zero blocks can be included in
the first layer of marks. The possible extra scalar has norm one,
even with simultaneous X and Z faults at the same location.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

open Bell (Marks Triple faults loadPair pairing signed)
open Toric.Extraction (sign_add)
open Scanned (Phase)

namespace Input

variable {P : Type} [Fintype P] [DecidableEq P]

def incoming (a b : Bell.Mask P) : Marks P := ((0, a.1, b.1), 0, a.2, b.2)

theorem combined (e f : Marks P) :
    Scanned.Phase (faults e * faults f) (faults (e + f)) := by
  obtain ⟨c, hc⟩ := Bell.faults_add e f
  have iso := Matrix.isometry_mul (Bell.faults_iso e) (Bell.faults_iso f)
  rw [hc, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    Bell.faults_iso, smul_smul] at iso
  have h := congrArg (fun M => M 0 0) iso
  have eq : star c * c = 1 := by simpa using h
  exact Initialization.reverse ⟨c, Complex.ofReal_injective (by
    rw [Complex.ofReal_one, Complex.normSq_eq_conj_mul_self]; exact eq), hc⟩

theorem one (a : Bell.Mask P) (u : (P → F2) → ℂ) (y : P → F2) :
    (pa a *ᵥ u) y = F2.sign ℂ (a.2 ⬝ᵥ (y + a.1)) * u (y + a.1) := by
  simp [Matrix.mulVec, dotProduct, Bell.pa_apply, Memory.Extraction.move_flip y, ite_mul]

theorem stage (a b : Bell.Mask P) (u v : (P → F2) → ℂ) :
    faults (incoming a b) * loadPair u v = loadPair (pa a *ᵥ u) (pa b *ᵥ v) := by
  ext y x
  have flip (z : Triple P) : y = z + (incoming a b).1 ↔ z = y + (incoming a b).1 := by
    constructor <;> rintro rfl <;> rw [add_assoc]
    all_goals
      have e : (incoming a b).1 + (incoming a b).1 = 0 :=
        Prod.ext (F2.vec_add_self _) (Prod.ext (F2.vec_add_self _) (F2.vec_add_self _))
      rw [e, add_zero]
  simp only [Matrix.mul_apply, faults, signed, Matrix.of_apply, flip, ite_mul, zero_mul,
    sum_ite_eq', mem_univ, ↓reduceIte, loadPair]
  simp only [incoming, pairing, Prod.fst_add, Prod.snd_add, zero_dotProduct, zero_add,
    add_zero, sign_add, one]
  split <;> ring

variable {u v u' v' : (P → F2) → ℂ}

omit [DecidableEq P] in
theorem pair (p : Scanned.Phase u u') (q : Scanned.Phase v v') :
    Scanned.Phase (loadPair u v) (loadPair u' v') := by
  obtain ⟨c, h, rfl⟩ := p
  obtain ⟨d, k, rfl⟩ := q
  refine ⟨c * d, by simp [h, k], ?_⟩
  ext y x
  simp only [loadPair, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  split <;> ring

def carry (d : Bell.Draw P) (a b : Bell.Mask P) : Bell.Draw P :=
  { d with prep := d.prep + incoming a b }

theorem prepare (d : Bell.Draw P) (a b : Bell.Mask P)
    (p : Scanned.Phase u (pa a *ᵥ u')) (q : Scanned.Phase v (pa b *ᵥ v')) :
    Scanned.Phase (d.prepare u v) ((carry d a b).prepare u' v') := by
  have h := pair p q
  rw [← stage] at h
  let U := faults d.readout * (faults d.next * (Bell.perm Bell.consume *
    (faults d.first * Bell.perm Bell.create)))
  have eq (f : Marks P) : faults d.readout * (faults d.next * (Bell.perm Bell.consume *
      (faults d.first * (Bell.perm Bell.create * faults f)))) = U * faults f := by
    simp only [U, Matrix.mul_assoc]
  unfold Bell.Draw.prepare carry
  simp only [eq]
  refine chain ((Scanned.Phase.refl _).mul h) ?_
  rw [← Matrix.mul_assoc, Matrix.mul_assoc U]
  exact ((Scanned.Phase.refl U).mul (combined _ _)).mul (Scanned.Phase.refl _)

end Input

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
