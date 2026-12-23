/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.MaskedCoupling

/-!
# Coherent branch support of the reconciled binary verifier

On a fixed data parity sector, the common support set survives coherent
sums with arbitrary complex amplitudes. An endpoint Weyl term on the
target changes the raw readout or its scalar, and a data Weyl term is
paid at its physical site. The common set is chosen before the branch,
packet values, reference, parity, readout and superposition.
-/

open Matrix QuantumCircuit
open scoped Kronecker

namespace FTQCLean.AharonovBenOr.CatLocalCheckCopies.Paper

open SplitX

variable {n m : ℕ}

noncomputable section

variable {R : Type} [Fintype R] [DecidableEq R]
variable {D : Finset (Index n)} {s : ZMod 2} {B : JointOp n R}

theorem SectorLocal.post (h : SectorLocal R D s B) (A : DataOp n)
    (hA : Matrix.IsSupportedOn (X := fun _ => ZMod 2) A D) :
    SectorLocal R D s (((1 : Matrix R R ℂ) ⊗ₖ A) * B) := by
  obtain ⟨E, hE, h⟩ := h
  refine ⟨A * E, hA.mul hE, ?_⟩
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

def sectorSpace (R : Type) [Fintype R] [DecidableEq R] (D : Finset (Index n)) (s : ZMod 2) :
    Submodule ℂ (JointOp n R) where
  carrier := {A | SectorLocal R D s A}
  zero_mem' := by
    refine ⟨0, Matrix.IsSupportedOn.zero D, ?_⟩
    rw [Matrix.kronecker_zero]
  add_mem' := by
    rintro A B ⟨E, hE, hA⟩ ⟨G, hG, hB⟩
    refine ⟨E + G, hE.add hG, ?_⟩
    rw [Matrix.kronecker_add, Matrix.add_mul, Matrix.add_mul, hA, hB]
  smul_mem' := by
    rintro c A ⟨E, hE, hA⟩
    refine ⟨c • E, hE.smul c, ?_⟩
    rw [Matrix.kronecker_smul, Matrix.smul_mul, Matrix.smul_mul, hA]

/-- At the final three-port gate retain the data X and Z exponents
and the target X exponent. The private control is consumed. -/
def dataFault (d : Device n m) : QuditPauli 2 (Index n) :=
  ⟨bits (fun i => (endGate d i).left), bits (fun i => (endGate d i).right), 0⟩

def targetShift (d : Device n m) := bits (fun i => (endGate d i).tape)

def term (R : Type) [Fintype R] [DecidableEq R] (d : Device n m) (b : Bool) (q : Pick m)
    (r : Bits n) : JointOp n R :=
  ((1 : Matrix R R ℂ) ⊗ₖ QuditPauli.toMatrix (dataFault d)) *
    masked R (bits (vote d b q)) (bits (cat d b)) (r - targetShift d)

theorem term_support (d : Device n m) (b : Bool) (q : Pick m) (r : Bits n)
    (z : Bool) (h : ∀ i ∉ D, effective d b q ((finSuccEquiv n).symm i) = z ∧
      endGate d ((finSuccEquiv n).symm i) = zero) :
    SectorLocal R D s (term R d b q r) := by
  refine SectorLocal.post (masked_local R D _ _ _ s (digit z) ?_) _ ?_
  · intro i hi
    rw [← (h i hi).1]
    simp only [bits, effective]
    cases cat d b ((finSuccEquiv n).symm i) <;>
      cases vote d b q ((finSuccEquiv n).symm i) <;> simp [digit]
  · have hs : (dataFault d).support ⊆ D := by
      intro i hi
      by_contra hn
      simp [GenPauli.mem_support, dataFault, bits, (h i hn).2, zero, digit] at hi
    exact (GenPauli.isSupportedOn_toMatrix (QuditPauli.phaseChar 2) (dataFault d)).mono hs

/-- Linear extension permits interference of the two cat terms, phase
faults in the reversible prefix, and branch selection by work labels.
No positivity, product law, or conditional normalization is used here. -/
theorem coherent_support (F : Finset (Gate n m)) (q : Pick m) (hF : F.card ≤ 1) :
    ∃ D : Finset (Index n), D.card ≤ 2 * F.card ∧
      ∀ (R K : Type) [Fintype R] [DecidableEq R] [Fintype K]
        (s : ZMod 2) (p : K → Device n m) (b : K → Bool) (r : K → Bits n) (c : K → ℂ),
        SectorLocal R D s (∑ k, c k • term R (packet F (p k)) (b k) q (r k)) := by
  obtain ⟨T, ht, h⟩ := private_support F q hF
  let D := T.map (finSuccEquiv n).toEmbedding
  refine ⟨D, by simpa [D] using ht, ?_⟩
  intro R K _ _ _ s p b r c
  change _ ∈ sectorSpace R D s
  refine Submodule.sum_mem _ (fun k _ => Submodule.smul_mem _ _ ?_)
  obtain ⟨z, hz⟩ := h (p k) (b k)
  apply term_support _ _ _ _ z
  intro i hi
  refine hz _ (fun hm => hi ?_)
  exact Finset.mem_map.mpr ⟨_, hm, (finSuccEquiv n).apply_symm_apply i⟩

end

end FTQCLean.AharonovBenOr.CatLocalCheckCopies.Paper
