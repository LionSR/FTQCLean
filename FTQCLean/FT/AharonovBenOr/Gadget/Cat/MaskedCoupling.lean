/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.PrivateVote
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.DataCoupling
import FTQCLean.Stabilizer.Hilbert.PauliBridge

/-!
# Physical per-site controls, including partial enables

Evaluate the Fourier, private controlled SUM and target trace on a
single computational basis term. A common effective value contributes
only a scalar on each parity sector. The other coordinates give an
operator with literal matrix support on the data. A reference register
is retained without measuring the data.
-/

open Matrix QuantumCircuit
open scoped Kronecker

namespace FTQCLean.AharonovBenOr.CatLocalCheckCopies.Paper

open SplitX

variable {n m : ℕ}

open Cat Cat.Coupling

noncomputable section

abbrev Bits (n : ℕ) := Cat.Word (Fin n) 2
abbrev Joint (n : ℕ) (R : Type) := R × Bits n
abbrev Index (n : ℕ) := Option (Fin n)
abbrev DataOp (n : ℕ) := Matrix (Bits n) (Bits n) ℂ
abbrev JointOp (n : ℕ) (R : Type) := Matrix (Joint n R) (Joint n R) ℂ

def digit (b : Bool) : ZMod 2 := if b then 1 else 0
def bits (x : Paper.Site n → Bool) : Bits n := fun i => digit (x ((finSuccEquiv n).symm i))

variable (R : Type) [Fintype R] [DecidableEq R]

/-- At site i, coefficient 0 means no coupling and 1 means CNOT.
Each coefficient depends on a separate local control. -/
def masked (w v r : Bits n) : JointOp n R :=
  (KrausFamily.traceRight (Joint n R) (Bits n)).op r *
    weightedSyndromeSumWithReference 2 w R *
    (KrausFamily.attach (Joint n R)
      (fun _ : Unit => (parityFourier 2).op *ᵥ (Pi.single v 1 : Bits n → ℂ))).op ()

def sector (n : ℕ) (s : ZMod 2) : JointOp n R :=
  Matrix.diagonal fun a => if parity 2 a.2 = s then 1 else 0

def SectorLocal (D : Finset (Index n)) (s : ZMod 2) (B : JointOp n R) : Prop :=
  ∃ E : DataOp n, Matrix.IsSupportedOn (X := fun _ => ZMod 2) E D ∧
    B * sector R n s = ((1 : Matrix R R ℂ) ⊗ₖ E) * sector R n s

theorem masked_apply (w v r : Bits n) (a b : Joint n R) :
    masked R w v r a b =
      if a = b then amplitude 2 ^ (Fintype.card (Fin n) + 1) *
        QuditPauli.phaseChar 2 (pairing 2 (r - weightedSyndromeWord 2 w a.2) v)
      else 0 := by
  rw [masked, weightedSyndromeSumWithReference_eq]
  change branch 2 (weightedSyndromeWord 2 w ∘ Prod.snd : Joint n R → Bits n)
    (Pi.single v 1) r a b = _
  rw [branch_apply, Matrix.mulVec_single_one]
  simp only [Function.comp_apply, Matrix.col_apply, parityFourier_entry, pairing]

def factor (w v r : Bits n) (s t : ZMod 2) (x : Bits n) : ℂ :=
  amplitude 2 ^ (Fintype.card (Fin n) + 1) *
    QuditPauli.phaseChar 2 (pairing 2 r v - s * t - pairing 2 x (fun i => w i * v i - t))

theorem factor_eq (w v r x : Bits n) (t : ZMod 2) :
    factor w v r (parity 2 x) t x =
      amplitude 2 ^ (Fintype.card (Fin n) + 1) *
        QuditPauli.phaseChar 2 (pairing 2 (r - weightedSyndromeWord 2 w x) v) := by
  unfold factor
  congr 2
  simp only [parity, AddMonoidHom.coe_mk, ZeroHom.coe_mk, pairing, Pi.sub_apply,
    weightedSyndromeWord, sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [sub_sub_sub_cancel_right]
  congr 1
  have move (a b c : ZMod 2) : a * (b * c) = b * a * c := by
    rw [← mul_assoc, mul_comm a b]
  exact Finset.sum_congr rfl fun i _ => move (x i) (w i) (v i)

theorem supported_diagonal (D : Finset (Index n)) (f : Bits n → ℂ)
    (hf : ∀ x y, (∀ i ∈ D, x i = y i) → f x = f y) :
    Matrix.IsSupportedOn (X := fun _ => ZMod 2) (Matrix.diagonal f) D := by
  constructor
  · rintro x y ⟨i, _, hi⟩
    exact Matrix.diagonal_apply_ne _ (fun h => hi (congrFun h i))
  · intro x y u v hx hy hxy huv
    have hiff : x = y ↔ u = v := by
      constructor
      · intro he
        funext i
        by_cases hi : i ∈ D
        · rw [← hx i hi, ← hy i hi, he]
        · exact huv i hi
      · intro he
        funext i
        by_cases hi : i ∈ D
        · rw [hx i hi, hy i hi, he]
        · exact hxy i hi
    simp only [Matrix.diagonal_apply, hiff, hf x u hx]

theorem masked_local (D : Finset (Index n)) (w v r : Bits n) (s t : ZMod 2)
    (ht : ∀ i ∉ D, w i * v i = t) : SectorLocal R D s (masked R w v r) := by
  refine ⟨Matrix.diagonal (factor w v r s t), supported_diagonal D _ ?_, ?_⟩
  · intro x y h
    unfold factor
    suffices pairing 2 x (fun i => w i * v i - t) =
        pairing 2 y (fun i => w i * v i - t) by rw [this]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hi : i ∈ D
    · rw [h i hi]
    · simp [ht i hi]
  · ext a b
    rw [sector, Matrix.mul_diagonal, Matrix.mul_diagonal, masked_apply,
      ← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal,
      Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst b
      by_cases hs : parity 2 a.2 = s
      · subst s
        simp [factor_eq]
      · simp [hs]
    · simp [hab]

end

end FTQCLean.AharonovBenOr.CatLocalCheckCopies.Paper
