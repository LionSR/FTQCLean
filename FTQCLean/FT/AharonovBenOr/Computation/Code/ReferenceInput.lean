/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.Reference

/-!
# Untouched reference wires expose every Choi block of the output
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C D E F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

theorem probe_congr {D K : Device Q X A} (h : D.map = K.map) : probe D = probe K := by
  rw [probe, probe, h]

theorem probe_forward (K : Device Q A B) (D : Device Q X A) :
    withReference K (probe D) = probe (K.comp D) := by
  rw [withReference, ← forward_product, probe_sum, map_smul, probe_sum]
  simp only [map_sum, pullPair_apply, KrausFamily.map_single, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one, KrausFamily.map_comp]

def source (Q X : Ports) := probe (KrausFamily.single (1 : Act Q X X))

theorem source_pos (Q X : Ports) : (source Q X).PosSemidef := probe_positive _

theorem source_trace (Q X : Ports) [Nonempty Q] : (source Q X).trace = 1 :=
  probe_trace (Coding.identity_tp _ _)

theorem source_probe (K : Device Q X A) : withReference K (source Q X) = probe K := by
  rw [source, probe_forward]
  apply probe_congr
  apply LinearMap.ext
  intro M
  rw [KrausFamily.map_comp, KrausFamily.map_single, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one]

def siteSplit (Q : Ports) (s : Finset A) :
    Wire A Q ≃ BadPart Q s × GoodPart Q s := apart Q s

theorem outside_probe (s : Finset A) (D : Device Q X A)
    (a b : GoodPart Q s) (i j : Wire X Q) :
    outside s (probe D) (a, i) (b, j) = (Fintype.card (Wire X Q) : ℂ)⁻¹ *
      marginal (siteSplit Q s) D i j a b := by
  simp only [outside, marginal, mul_sum]
  exact sum_congr rfl fun d _ =>
    probe_entry D ((siteSplit Q s).symm (d, a)) ((siteSplit Q s).symm (d, b)) i j

theorem probe_test [Nonempty Q] (s : Finset A) (D K : Device Q X A) :
    outside s (probe D) = outside s (probe K) ↔ SameOutside (siteSplit Q s) D K := by
  constructor
  · intro h i j a b
    have e := congrFun (congrFun h (a, i)) (b, j)
    rw [outside_probe, outside_probe] at e
    exact mul_left_cancel₀ (by positivity) e
  intro h
  funext x y
  obtain ⟨a, i⟩ := x
  obtain ⟨b, j⟩ := y
  rw [outside_probe, outside_probe, h i j a b]

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
