/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.LargerSpread

/-!
# The output sector for one printed rectangle at every spread
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

variable {c : Code Q S} {u : Script G S S}

theorem Corrects.remove_output (hc : Corrects c q u) (hk : k ≤ q)
    {Y : Space Q B A} {M : Act Q (grid B S) A}
    (hm : groupOutputs M ∈ (cut c k).sent Y)
    (i : (compareBlocks c u B).Index) :
    (compareBlocks c u B).op i * M ∈ Y := by
  let L := fun a : B => (useBlock c u).op (i a)
  have he : (compareBlocks c u B).op i * M = bank L * groupOutputs M := by
    let p := collect B S Q
    change (bank L).submatrix (Equiv.refl _) p * M = _
    conv_lhs => rw [← flat_group M]
    rw [flattenOutputs, Matrix.submatrix_mul_equiv]
    rfl
  rw [he]
  refine Submodule.span_induction (p := fun T _ => bank L * T ∈ Y) ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨R, H, hr, hh, rfl⟩
    have h : Allows Scalar (Clean B) (fun a => L a * R a) :=
      .clean (fun a => (cut c k).pair (hc.use_reads hk (i a)) (hr a))
    obtain ⟨x, hx⟩ := scalar_bank h
    rw [← Matrix.mul_assoc, bank_mul, hx, Matrix.smul_mul, Matrix.one_mul]
    exact Y.smul_mem x hh
  · simp
  · intro x y _ _ hx hy
    rw [Matrix.mul_add]
    exact Y.add_mem hx hy
  intro a x _ hx
  rw [Matrix.mul_smul]
  exact Y.smul_mem a hx

variable {W : Target.SetUp Q}

namespace Definition20

variable (h : Definition20 G W S q 1)

theorem single_gate (g : W.letters) {Y : Space Q W.arity W.arity} (hg : g.val.val ∈ Y)
    (hk : k + n ≤ q) {M : Act Q (grid W.arity S) (grid W.arity S)}
    (hm : M ∈ histories (h.step g) n)
    {T : Act Q (grid W.arity S) W.arity} (ht : groupOutputs T ∈ correlated h.code k W.arity) :
    groupOutputs (M * T) ∈ (cut h.code n).sent Y := by
  let V := (cut h.code n).sent Y
  refine Submodule.span_induction (p := fun H _ => groupOutputs (H * T) ∈ V)
    (fun _ hx => h.first_pass g hg hk hx ht) ?_ ?_ ?_ hm
  · rw [Matrix.zero_mul]
    exact V.zero_mem
  · intro x y _ _ hx hy
    rw [Matrix.add_mul]
    exact V.add_mem hx hy
  intro a x _ hx
  rw [Matrix.smul_mul]
  exact V.smul_mem a hx

end Definition20

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
