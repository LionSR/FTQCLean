/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Seam.Fit

/-!
# Transporting radius maps along wire equivalences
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

variable {U : Space Q B A} {P : Space (words S Q) B A}

theorem Fit.route_mem (u : Fit c a b U P) (e : F ≃ B) (d : C ≃ A)
    {M : Act (words S Q) B A} (hm : M ∈ P) :
    rename e d M ∈ across c (a ∘ d) (b ∘ e) (u.input ∘ d) (u.output ∘ e) (route e d U) := by
  let W := across c (a ∘ d) (b ∘ e) (u.input ∘ d) (u.output ∘ e) (route e d U)
  refine Submodule.span_induction (p := fun T _ => rename e d T ∈ W) ?_ ?_ ?_ ?_ (u.inside hm)
  · rintro _ ⟨L, R, G, hl, hr, hg, rfl⟩
    rw [← rename_mul e d d, ← rename_mul e e d, rename_bank, rename_bank]
    exact factor (a := a ∘ d) (b := b ∘ e)
      (fun i => hl (d i)) (fun j => hr (e j)) (LevelReduction.route_mem e d hg)
  · exact W.zero_mem
  · intro M N _ _ hm hn
    exact W.add_mem hm hn
  · intro c M _ hm
    exact W.smul_mem c hm

def Fit.reroute (u : Fit c a b U P) (e : F ≃ B) (d : C ≃ A) :
    Fit c (a ∘ d) (b ∘ e) (route e d U) (route e d P) where
  input := u.input ∘ d
  output := u.output ∘ e
  before := right_route e d u.before
  after := left_route e d u.after
  inside := by
    rintro _ ⟨M, hm, rfl⟩
    exact u.route_mem e d hm

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
