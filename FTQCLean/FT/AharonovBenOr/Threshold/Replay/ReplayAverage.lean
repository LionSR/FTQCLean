/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.Replay.ReplayClock
import FTQCLean.FT.AharonovBenOr.Threshold.Replay.CoinExpansion
import FTQCLean.FT.AharonovBenOr.Network.Basis.Law

/-!
# The physical observable is the average over virtual replacements

For a fixed fault path the installed clean channels admit an exact
convex decomposition. Linearity at their distinct occurrence numbers
allows a new independent draw in the comparison only.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

open SupportedChannel

theorem born_average [DecidableEq O] [Fintype J] (f : Wire B Q → O)
    (p : J → ℝ) (M : J → Pull Q B A) (X : Act Q A A) (o : O) :
    born f ((∑ j, (↑(p j) : ℂ) • M j) X) o = ∑ j, p j * born f (M j X) o := by
  simp only [born, mass, LinearMap.sum_apply, LinearMap.smul_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  rw [sum_comm]
  simp only [← mul_sum, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

namespace Implementation

structure Calibration (L : Implementation G H s) (δ : ℝ) where
  residual : ∀ g, Device Q (G.input g) (G.output g)
  complete : ∀ g, (residual g).IsTP
  identity : ∀ g, (L.body g).ideal.map =
    (↑(1 - δ : ℝ) : ℂ) • (G.gate g).map + (↑δ : ℂ) • (residual g).map

variable {L : Implementation G H s}

def Calibration.alternate (c : L.Calibration δ) (J : Type) : Hardware G J where
  replace _ := c.residual
  complete _ := c.complete

variable [Fintype J] [DecidableEq J] {u : Net G J A B} {M : Device Q A B} {h : J → Bool}

def Calibration.virtual (c : L.Calibration δ) (F : Finset J) : Hardware G J :=
  (G.intact J).choose (c.alternate J) F

theorem Calibration.average [DecidableEq O] (c : L.Calibration δ) (hu : u.Numbered)
    (r : u.Replay (L.blocks J) h M true) (f : Wire B Q → O) (X : Act Q A A) (o : O) :
    born f (M.map X) o = ∑ F : Finset J,
      faultWeight (fun _ => δ) F * born f ((r.run (c.virtual F)).map X) o := by
  have he := r.linear.expand (d := L.blocks J) (e := G.intact J) (k := c.alternate J)
    (δ := δ) hu.covered (fun _ => c.identity)
  rw [← r.original, he]
  exact born_average f (fun F : Finset J => faultWeight (fun _ => δ) F)
    (fun F => (r.run (c.virtual F)).map) X o

end Implementation

end

end FTQCLean.AharonovBenOr.LevelReduction
