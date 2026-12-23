/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Seam.Fit

/-!
# Serial composition at the exact intermediate radii
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

variable {c : Code Q S} {a : A → ℕ} {b : B → ℕ} {d : C → ℕ} {f : F → ℕ}

variable {U : Space Q B A} {V : Space Q C B}
    {P : Space (words S Q) B A} {T : Space (words S Q) C B}

theorem Fit.join (v : Fit c b d V T) (u : Fit c a b U P)
    {M : Act (words S Q) C B} {N : Act (words S Q) B A} (hm : M ∈ T) (hn : N ∈ P) :
    M * N ∈ across c a d u.input v.output (serial V U) := by
  let W := across c a d u.input v.output (serial V U)
  refine Submodule.span_induction₂ (p := fun m n _ _ => m * n ∈ W)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ (v.inside hm) (u.inside hn)
  · rintro _ _ ⟨D, E, G, hd, he, hg, rfl⟩ ⟨L, R, H, hl, hr, hh, rfl⟩
    obtain ⟨m, n, hm', hn', hw⟩ := splice hd hr
    have hc := factor hl he (serial_mem (v.before hg hm') (u.after hh hn'))
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (bank D) (bank R), hw]
    simpa only [Matrix.mul_assoc] using hc
  · simp
  · simp
  · intro a d e _ _ _ ha hd
    rw [Matrix.add_mul]
    exact W.add_mem ha hd
  · intro a d e _ _ _ hd he
    rw [Matrix.mul_add]
    exact W.add_mem hd he
  · intro c M N _ _ h
    rw [Matrix.smul_mul]
    exact W.smul_mem c h
  · intro c M N _ _ h
    rw [Matrix.mul_smul]
    exact W.smul_mem c h

def Fit.compose (v : Fit c b d V T) (u : Fit c a b U P) :
    Fit c a d (serial V U) (serial T P) where
  input := u.input
  output := v.output
  before := right_serial u.before
  after := left_serial v.after
  inside := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨M, hm, N, hn, rfl⟩
    exact v.join u hm hn

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
