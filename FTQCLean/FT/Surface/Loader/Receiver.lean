/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Loader.Release
import FTQCLean.FT.Surface.Loader.Words
import FTQCLean.FT.Surface.Initialization.Parallel

/-!
# A joint receiver for all released blocks

The response depends on the quantum state of the register.
It is invariant under a separate global phase on each input
block. It has no additional copy of the input or access to
the discarded preparation tapes. Internal coins and extra
independent systems can be included in the output law.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader

open SurfaceComputation.Window FrameDem

open Register.Factory

variable {k : ℕ} {p : ℝ} {m : Fin k → ℕ}

abbrev Blocks (m : Fin k → ℕ) := (i : Fin k) → Square (m i)

structure Receiver (m : Fin k → ℕ) where
  answer : Blocks m → Bits k → ℝ
  valid : ∀ u, IsProbDist (answer u)
  phase : ∀ u v, (∀ i, Scanned.Phase (u i).ket (v i).ket) → answer u = answer v

noncomputable def inputs (m b : Fin k → ℕ) (x : Bits k) (S : Field m) : Draw (Blocks m) :=
  together (fun i => draw (b i) (pulse (b i) (S i)) (x i))

namespace Receiver

variable (D : Receiver m) (b : Fin k → ℕ)

noncomputable def response (x : Bits k) (S : Field m) (y : Bits k) :=
  (inputs m b x S).expect fun u => D.answer u y

theorem normalized (x : Bits k) (S : Field m) :
    IsProbDist (D.response b x S) := by
  constructor
  · exact fun y => sum_nonneg fun r _ =>
      mul_nonneg ((inputs m b x S).nonneg _) ((D.valid _).nonneg _)
  unfold response Draw.expect
  rw [sum_comm]
  simp only [← mul_sum, fun u => (D.valid u).sum_eq_one, mul_one, Draw.total]

theorem determined_by (x : Bits k) (S : Field m) (v : Blocks m)
    (h : (inputs m b x S).Ensures (fun u => ∀ i, Scanned.Phase (u i).ket (v i).ket)) :
    D.response b x S = D.answer v := by
  let M := inputs m b x S
  funext y
  refine Eq.trans ?_ (Draw.expect_const M (D.answer v y))
  unfold response Draw.expect
  refine sum_congr rfl fun r _ => ?_
  rcases (M.nonneg r).eq_or_lt with z|l
  · change M.weight r * _ = M.weight r * _
    rw [← z,zero_mul,zero_mul]
  exact congrArg (M.weight r * ·) (congrFun (D.phase _ _ (h r l)) y)

theorem on_all (x : Bits k) (S : Field m) (v : Blocks m)
    (h : ∀ i, (draw (b i) (pulse (b i) (S i)) (x i)).Ensures
      (fun u => Scanned.Phase u.ket (v i).ket)) :
    (inputs m b x S).Ensures (fun u => ∀ i, Scanned.Phase (u i).ket (v i).ket) :=
  protected_tapes (I := Fin k) (P := fun i => Square (m i))
    (D := fun i => draw (b i) (pulse (b i) (S i)) (x i))
    (Q := fun i z => Scanned.Phase z.ket (v i).ket) h

theorem equivalent (x : Bits k) (S : Field m) :
    D.response b x S = D.response b (shifted m b x S) (reduced m b S) := by
  choose u good rest using fun i => common (b i) (S i) (x i)
  refine (D.determined_by b x S u ?_).trans (D.determined_by b _ _ u ?_).symm
  · exact on_all b x S u good
  exact on_all b (shifted m b x S) (reduced m b S) u rest

end Receiver

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader
