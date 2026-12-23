/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Channel.Pulls

/-!
# Pulling a terminal event through the recursive comparison

The tested observable refers to the classical outcomes of an
actual basis measurement, with one local decoder per block.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
open SupportedChannel

variable [DecidableEq O]

theorem pull_test {X Y : Type} [Finite X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {R : X → Y → Prop} (K : SupportedChannel R) (f : X → O) (g : Y → O)
    (h : ∀ x y, R x y → g y = f x) (o : O) :
    K.channel.adjoint.map (test g o) = test f o := by
  let : Fintype X := Fintype.ofFinite X
  change ∑ i, (K.channel.op i)ᴴ * test g o * ((K.channel.op i)ᴴ)ᴴ = _
  have he := KrausFamily.isTP_iff_effect_eq_one.mp K.tp
  calc
    _ = K.channel.effect * test f o := by
      rw [KrausFamily.effect, Matrix.sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, K.intertwines f g h,
        Matrix.mul_assoc]
    _ = _ := by rw [he, Matrix.one_mul]

theorem Coding.outcome_test (c : Coding Q S) (r : ℕ) (A : Ports)
    (f : Wire A Q → O) (o : O) :
    (c.unpack r A).adjoint.map (test f o) = test (f ∘ c.outcome r A) o :=
  pull_test (c.measurement r A) _ _ (fun _ _ h => congrArg f h.symm) o

theorem trace_dual (K : Device Q A B) (f : Wire B Q → O) (o : O) :
    mass f (K.map 1) o = (K.adjoint.map (test f o)).trace := by
  rw [← trace_test, Matrix.trace_mul_comm, K.trace_map_mul, Matrix.one_mul]

theorem closed_trace (c : Coding Q S) (r : ℕ)
    (M : Act Q (region S r start) (region S r start)) :
    ((c.load r start).adjoint.map M).trace = M.trace := by
  have he := (c.load r start).trace_map_mul 1 M
  rwa [closed_input, Matrix.one_mul, Matrix.one_mul, eq_comm] at he

end

end FTQCLean.AharonovBenOr.LevelReduction
