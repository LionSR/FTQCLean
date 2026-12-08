/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.ParityAncilla

/-!
# A single coherent probe for the cat phase

The fresh probe is at site `none`; the candidate occupies the sites
`some i`. Fourier on the probe, the existing native SUM fanout with
the probe as control, and inverse Fourier on the probe extract the
eigenphase of a common shift of the candidate.
-/

open Matrix ManyBody QuantumCircuit

namespace FTQCLean.AharonovBenOr.Cat.Probe

variable {I : Type} [Fintype I] [DecidableEq I]
variable (p : ℕ) [Fact p.Prime]

abbrev Data (I : Type) (p : ℕ) := I → ZMod p

def pack (x : Data I p) (a : ZMod p) : Word I p := fun
  | none => a
  | some i => x i

def split : Data I p × ZMod p ≃ Word I p where
  toFun q := pack p q.1 q.2
  invFun x := (fun i => x (some i), x none)
  left_inv _ := rfl
  right_inv x := by funext i; cases i <;> rfl

/-- The input word that a partial fanout sends to a specified output. -/
def before (A : Finset I) (x : Word I p) : Word I p :=
  pack p (fun i => x (some i) - if i ∈ A then x none else 0) (x none)

private theorem copy_mulVec (i : I) (ψ : Word I p → ℂ) :
    (copy p i).op *ᵥ ψ = fun x => ψ ((copyEquiv p i).symm x) := by
  rw [copy_op]
  have h : Qudit.permMatrix (copyEquiv p i) =
      FTQCLean.ReversibleArithmetic.forwardMatrix (copyEquiv p i) := by
    ext y x
    simp [Qudit.permMatrix_apply, FTQCLean.ReversibleArithmetic.forwardMatrix,
      Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.symm_apply_eq]
  rw [h, FTQCLean.ReversibleArithmetic.forwardMatrix_mulVec]

omit [Fintype I] in
private theorem before_insert (A : Finset I) (i : I) (hi : i ∉ A) (x : Word I p) :
    (copyEquiv p i).symm (before p A x) = before p (insert i A) x := by
  funext s
  cases s with
  | none => simp [copyEquiv, QuditClifford.sumEquiv, before, pack]
  | some j =>
    by_cases h : j = i
    · subst j
      simp [copyEquiv, QuditClifford.sumEquiv, before, pack, hi]
    · simp [copyEquiv, QuditClifford.sumEquiv, before, pack, h, Function.update_of_ne]

/-- Physical fanout on an arbitrary input, including an arbitrary probe
value and previously occupied candidate wires. -/
theorem fanout_mulVec (js : List I) (hn : js.Nodup) (ψ : Word I p → ℂ) :
    (fanout p js).op *ᵥ ψ = fun x => ψ (before p js.toFinset x) := by
  induction js generalizing ψ with
  | nil =>
    rw [fanout, UnitaryCircuit.op_id, Matrix.one_mulVec]
    funext x
    congr 1
    funext i
    cases i <;> simp [before, pack]
  | cons i js ih =>
    rw [fanout, UnitaryCircuit.op_comp, ← Matrix.mulVec_mulVec,
      ih (List.nodup_cons.mp hn).2, copy_mulVec]
    funext x
    rw [List.toFinset_cons]
    change ψ ((copyEquiv p i).symm (before p js.toFinset x)) =
      ψ (before p (insert i js.toFinset) x)
    rw [before_insert p js.toFinset i (by simpa using (List.nodup_cons.mp hn).1) x]

/-- One Fourier gate, the original physical SUM sequence, and inverse
Fourier on the probe. The candidate sites are never measured here. -/
noncomputable def core (js : List I) : UnitaryCircuit (geometry I) (System I p) :=
  ((seed p).comp (fanout p js)).comp (seed p).adjoint

private theorem seed_entry (y x : Data I p) (r a : ZMod p) :
    (seed p).op (pack p y r) (pack p x a) =
      if y = x then weightedFourier p 1 r a else 0 := by
  rw [seed, UnitaryCircuit.op_onsite, piKronecker_apply, Fintype.prod_option]
  simp only [ite_true, Option.some_ne_none, ite_false, pack, Matrix.one_apply,
    Fintype.prod_boole, ← funext_iff]
  by_cases he : y = x <;> simp [he]

private theorem unseed_entry (y x : Data I p) (r a : ZMod p) :
    (seed p).adjoint.op (pack p y r) (pack p x a) =
      if y = x then (weightedFourier p 1)ᴴ r a else 0 := by
  rw [UnitaryCircuit.op_adjoint, conjTranspose_apply, seed_entry]
  by_cases he : y = x
  · subst x
    rw [ite_eq_left rfl, ite_eq_left rfl, conjTranspose_apply]
  · rw [ite_eq_right (fun h => he h.symm), ite_eq_right he, star_zero]

private theorem onProbe_mulVec (U : Matrix (Word I p) (Word I p) ℂ)
    (F : Matrix (ZMod p) (ZMod p) ℂ)
    (h : ∀ y x r a, U (pack p y r) (pack p x a) = if y = x then F r a else 0)
    (ψ : Word I p → ℂ) (y : Data I p) (r : ZMod p) :
    (U *ᵥ ψ) (pack p y r) = ∑ a, F r a * ψ (pack p y a) := by
  rw [mulVec, dotProduct, ← (split p).sum_comp, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  change (∑ x : Data I p, U (pack p y r) (pack p x a) * ψ (pack p x a)) = _
  simp only [h, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- A given candidate ket with the additional physical probe in zero. -/
noncomputable def zeroProbe (φ : Data I p → ℂ) (x : Word I p) : ℂ :=
  if x none = 0 then φ (fun i => x (some i)) else 0

/-- The candidate input index for the forward common shift by `a`. -/
def backShift (a : ZMod p) (y : Data I p) : Data I p :=
  fun i => y i - a

private theorem seed_zeroProbe (φ : Data I p → ℂ) (y : Data I p) (a : ZMod p) :
    ((seed p).op *ᵥ zeroProbe p φ) (pack p y a) = amplitude p * φ y := by
  rw [onProbe_mulVec p _ _ (seed_entry p)]
  change (∑ b : ZMod p, weightedFourier p 1 a b * (if b = 0 then φ y else 0)) = _
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    weightedFourier_apply, AddChar.map_zero_eq_one, mul_one, amplitude]

omit [Fact p.Prime] in
private theorem amplitude_sq :
    amplitude p * amplitude p = (p : ℂ)⁻¹ := by
  rw [amplitude, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (Nat.cast_nonneg p), Complex.ofReal_natCast]

/-- Exact branch amplitude of the core, evaluated at a specified probe
readout. The same formula applies to every candidate input ket. -/
theorem core_mulVec (js : List I) (hn : js.Nodup) (hall : ∀ i, i ∈ js)
    (φ : Data I p → ℂ) (y : Data I p) (r : ZMod p) :
    ((core p js).op *ᵥ zeroProbe p φ) (pack p y r) =
      (p : ℂ)⁻¹ * ∑ a, QuditPauli.phaseChar p (-(r * a)) * φ (backShift p a y) := by
  rw [core, UnitaryCircuit.op_comp, ← Matrix.mulVec_mulVec,
    onProbe_mulVec p _ _ (unseed_entry p), UnitaryCircuit.op_comp,
    ← Matrix.mulVec_mulVec, fanout_mulVec p js hn, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hp : before p js.toFinset (pack p y a) = pack p (backShift p a y) a := by
    funext s
    cases s with
    | none => rfl
    | some i => simp [before, pack, hall i, backShift]
  change (weightedFourier p 1)ᴴ r a *
    ((seed p).op *ᵥ zeroProbe p φ) (before p js.toFinset (pack p y a)) = _
  rw [hp, seed_zeroProbe, weightedFourier_adjoint_apply]
  simp only [Units.val_one, one_mul]
  have h : ((Real.sqrt p : ℝ) : ℂ)⁻¹ = amplitude p := rfl
  rw [h, ← amplitude_sq]
  ring

end FTQCLean.AharonovBenOr.Cat.Probe
