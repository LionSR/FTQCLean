/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Relay.Packet

/-!
# Tracking positive branches of private instruments

A comparison tape witnesses a logical output on every nonzero
physical branch. It need not have the same weight. In particular
we use this relation only for *support* properties of children.
The operational draws always use the physical Kraus weights.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Relay

open Logical Bell

variable {m n : ℕ} {R A B : Type} {D : R → EndDraw m}

/-- A relational specification for a live implementation of a factory
process. The classical value must agree, including when used by a
later conditional. Both private tapes may be refined independently. -/
def Follows (D : R → EndDraw m) (K V : Run n m A) : Prop :=
  ∀ a : Frame n m, Live D a → ∀ {ψ : SurfReg n m → ℂ}, ψ ∈ surfRegCode n m →
    ∀ r, K.run (a.op *ᵥ ψ) r ≠ 0 →
      ∃ t, K.value r = V.value t ∧ V.run ψ t ∈ surfRegCode n m ∧
        ∃ b : Frame n m, Live D b ∧
          ∃ c : ℂ, K.run (a.op *ᵥ ψ) r = c • b.op *ᵥ V.run ψ t

namespace Follows

theorem same (x : A) : Follows (n := n) D (Process.ret _ x) (Process.ret _ x) := by
  intro a ha ψ enc r _
  exact ⟨(), rfl, by simpa [Process.run, Process.ret] using enc,
    a, ha, 1, by simp [Process.run, Process.ret]⟩

variable {K V : Run n m A} {L W : A → Run n m B}

theorem bind (first : Follows D K V) (next : ∀ x, Follows D (L x) (W x)) :
    Follows D (K.bind L) (V.bind W) := by
  intro a ha ψ hψ r live
  rw [Process.run_bind] at live ⊢
  have nz : K.run (a.op *ᵥ ψ) r.1 ≠ 0 := by
    intro hz
    exact live (by rw [hz, Process.run, Matrix.mulVec_zero])
  obtain ⟨t, ht, enc, b, hb, c, he⟩ := first a ha hψ _ nz
  rw [he, Process.run_smul] at live ⊢
  have nz' : (L (K.value r.1)).run (b.op *ᵥ V.run ψ t) r.2 ≠ 0 :=
    fun e => live (by rw [e, smul_zero])
  obtain ⟨u, hu, eg, d, hd, f, hf⟩ := next _ b hb enc _ nz'
  have changeValue : ∃ w : (W (V.value t)).Tape,
      (L (K.value r.1)).value r.2 = (W (V.value t)).value w ∧
      (W (V.value t)).run (V.run ψ t) w = (W (K.value r.1)).run (V.run ψ t) u := by
    rw [← ht]
    exact ⟨u, hu, rfl⟩
  obtain ⟨w, hw, eq⟩ := changeValue
  let v : (V.bind W).Tape := ⟨t, w⟩
  have out : (V.bind W).run ψ v = (W (K.value r.1)).run (V.run ψ t) u :=
    (Process.run_bind V W ψ v).trans eq
  refine ⟨v, hw, out.symm ▸ eg, d, hd, c * f, ?_⟩
  rw [out, hf, mul_smul]

theorem seq {L W : Run n m B} (first : Follows D K V) (next : Follows D L W) :
    Follows D (K.thenDo L) (V.thenDo W) :=
  first.bind (L := fun _ => L) (W := fun _ => W) fun _ => next

end Follows

section Refinement

variable {I : Type} [Fintype I] [Fintype B] [DecidableEq B]

/-- Every live ideal sector has a comparison tape with nonzero
coefficient. The proof uses completeness on the whole input code. -/
theorem lift_sector {K : I → RegOp n m} {P : B → RegOp n m} {label : I → B}
    (ok : Resolves (surfRegCode n m) K P label)
    {ψ : SurfReg n m → ℂ} (enc : ψ ∈ surfRegCode n m)
    (b : B) (nz : P b *ᵥ ψ ≠ 0) :
    ∃ t, label t = b ∧ K t *ᵥ ψ ∈ surfRegCode n m ∧
      ∃ c : ℂ, P b *ᵥ ψ = c • K t *ᵥ ψ := by
  choose u hu using ok.branch
  have h := (ok.weights hu b).resolve_right (fun e => nz (e ψ enc))
  have live : ∃ t, label t = b ∧ u t ≠ 0 := by
    by_contra! no
    have e : (∑ i with label i = b, Complex.normSq (u i)) = 0 :=
      sum_eq_zero fun i hi => by rw [no i (mem_filter.mp hi).2, map_zero]
    exact zero_ne_one (e.symm.trans h)
  obtain ⟨t, ht, ne⟩ := live
  refine ⟨t, ht, stays ok enc t, (u t)⁻¹, ?_⟩
  rw [hu t ψ enc, ht, inv_smul_smul₀ ne]

end Refinement

theorem live_set {a : Frame n m} (ha : Live D a) (i : Fin n) {b : Single m}
    (hb : Allowed D b) : Live D (a.set i b) := by
  intro j
  by_cases e : j = i
  · simpa [Frame.set, e] using hb
  · simpa [Frame.set, e] using ha j

/-- The input frame affects the measured word only. The replacement
has its own physical frame, independent of the measured bit. -/
theorem read_with (i : Fin n) (out : PatchWord m → ℂ) (e y : PatchWord m)
    (a : Frame n m) (b : Single m) :
    Readout.actual i (pa b *ᵥ out) e y * a.op = readPhase e y (a i) •
      ((a.set i b).op * Readout.actual i out (observed e (a i)) y) := by
  apply Frame.single_eq
  have h := read_entry out e y (a i)
  rw [pa_zero, Matrix.one_mul] at h
  have t : Readout.replace (pa b *ᵥ out) y = pa b * Readout.replace out y := by
    rw [Readout.replace, Readout.replace, Matrix.mul_vecMulVec]
  unfold Persistent.shift at h
  rw [t, Matrix.mul_assoc (pa b) (Readout.replace out y), Matrix.mul_assoc (pa b), h,
    Matrix.mul_smul]

end LatticeSurgery.Seam.Parallel.Register.Factory.Relay
