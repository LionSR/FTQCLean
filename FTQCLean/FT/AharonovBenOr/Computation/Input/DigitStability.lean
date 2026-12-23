/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Run.TestUnion

/-!
# Commutation of logical readout effects after changing the local dimension
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

variable {β γ : B → Bool} {U : Space Q B A} {V : Space T B A} {D : Act Q B B}
    {a : Adapter Q T}

theorem changed_columns {L : B → Mat T T} {R : B → Mat T Q}
    (hl : Allows Scalar γ L) (hr : Allows a.cut.write β R)
    {M : Act Q B A} (hm : M ∈ U)
    (hd : CommutesOn U (unionMask β γ) D) :
    (a.unpack B).adjoint.map D * (bank L * (bank R * M)) = bank L * (bank R * (D * M)) := by
  apply pull_intertwining (X := T) (a.unpack_tp B)
  intro j
  let E : B → Mat Q T := fun i => a.decoder.op (j i)
  change D * (bank E * (bank L * (bank R * M))) = bank E * (bank L * (bank R * (D * M)))
  rw [← Matrix.mul_assoc (bank E), ← Matrix.mul_assoc (bank E),
    ← Matrix.mul_assoc (bank E * bank L), ← Matrix.mul_assoc (bank E * bank L),
    bank_mul, bank_mul]
  refine hd hm fun i hi => ?_
  obtain ⟨hβ, hγ⟩ : β i = false ∧ γ i = false := by simpa [unionMask] using hi
  obtain ⟨z, hz⟩ := hl i hγ
  obtain ⟨w, hw⟩ := a.cut.pair (L := E i) ⟨j i, rfl⟩ (hr i hβ)
  exact ⟨z * w, by rw [hz, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hw, mul_smul]⟩

theorem stable_digit (a : Adapter Q T) {u : Net G J A B} {h : J → Bool}
    (hd : StableTest (u.path h) D) :
    StableTest ((u.guard a).path h) ((a.unpack B).adjoint.map D) := by
  intro γ hg M hm L hl
  let e := a.fit u h
  have hc : CommutesOn (u.path h) (unionMask e.output γ) D :=
    hd _ (closed_union e.after (a.left hg))
  let E := (a.unpack B).adjoint.map D
  refine Submodule.span_induction (p := fun (N : Act T B A) _ =>
    E * (bank L * N) = bank L * (E * N)) ?_ ?_ ?_ ?_ (e.inside hm)
  · rintro _ ⟨I, R, F, _, hr, hf, rfl⟩
    have he := changed_columns hl hr hf hc
    rw [← digit_pull a hr hf (hd _ e.after)] at he
    simpa only [Matrix.mul_assoc] using
      congrArg (fun Z : Matrix (Wire B T) (Wire A Q) ℂ => Z * bank I) he
  · simp
  · intro x y _ _ hx hy
    simp only [Matrix.mul_add, hx, hy]
  intro z x _ hx
  simp only [Matrix.mul_smul, hx]

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
