/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.RangeOps
import FTQCLean.FT.AharonovBenOr.Computation.Procedure.NoisyBlank
import FTQCLean.FT.AharonovBenOr.Network.Induction.Gram
import FTQCLean.FT.AharonovBenOr.Network.Circuit.Pairs

/-!
# Exact physical two-site control and its basis slices
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Target

variable {W : SetUp Q} {c : Code Q S}

def controlled (U : Q → Matrix.unitaryGroup Q ℂ) : Act Q two two :=
  Matrix.of fun x y =>
    if x none = y none then (U (y none)).val (x (some ())) (y (some ())) else 0

structure Control (G : Alphabet Q) where
  shift : Q → Matrix.unitaryGroup Q ℂ
  circuit : Script G two two
  timed : circuit.Timed
  channel : Performs circuit (1 : Act Q two two) (controlled shift)

namespace Control

def letter (g : W.letters) (e : two ≃ W.arity) (U : Q → Matrix.unitaryGroup Q ℂ)
    (he : rename e e g.val.val = controlled U) : Control (alphabet W).clocked where
  shift := U
  circuit := (Net.gate (G := (alphabet W).clocked) () (some (.apply g))).wires e e
  timed := trivial
  channel := by
    intro M
    change (KrausFamily.single (rename e e g.val.val)).map
      (1 * M * (1 : Act Q two two)ᴴ) = _
    rw [KrausFamily.map_single, he, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

variable (D : Control G)

def Acts (c : Code Q S) (o : Q) :=
  ∀ a : Q, ∃ z : ℂ, bank (fun _ : S => (D.shift a).val) *
    (c.embed * loadWord (A := one) (fun _ => o)) = z • (c.embed * loadWord (A := one) (fun _ => a))

def slice (T : Act Q two two) (z a : Q) : Mat Q Q :=
  Matrix.of fun i j => T (doublet z i) (doublet a j)

theorem clean_slice {T : Act Q two two} (ht : Branch D.circuit 0 T) (z a : Q) :
    ∃ u : ℂ, slice T z a = u • (D.shift a).val := by
  obtain ⟨j, rfl⟩ := clean_branch ht
  let V := Submodule.span ℂ ({controlled D.shift} : Set (Act Q two two))
  have h := channel_span D.channel.channel (U := V)
    (fun _ => Submodule.subset_span (Set.mem_singleton _)) (j, ())
  change D.circuit.ideal.op j * (1 : Act Q two two) ∈ V at h
  rw [Matrix.mul_one] at h
  obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.mp h
  refine ⟨if z = a then u else 0, ?_⟩
  rw [← hu]
  ext i l
  by_cases hz : z = a <;> simp [slice, controlled, doublet, hz]

end Control

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
