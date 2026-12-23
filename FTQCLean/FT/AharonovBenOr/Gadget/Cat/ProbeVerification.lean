/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.ProbeInstrument
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.ParityAncillaReadout

/-!
# Reference-stable cat phase verification

The probe reads a common-shift eigenphase and keeps the candidate. The
fixed-branch map is unnormalized, so the equality on one sector includes
the original weight. A phase at one cat site is visible, while a single
dit shift can change the cat without changing this record.
-/

open Matrix ManyBody QuantumCircuit
open scoped Kronecker

namespace FTQCLean.AharonovBenOr.Cat.Probe

variable {I : Type} [Fintype I] [DecidableEq I]
variable (p : ℕ) [Fact p.Prime]

/-- An arbitrary input in one character sector of common dit shifts. -/
def ShiftSector (z : ZMod p) (φ : Data I p → ℂ) : Prop :=
  ∀ a y, φ (backShift p a y) = QuditPauli.phaseChar p (-(z * a)) * φ y

theorem branch_on_sector (r z : ZMod p) (φ : Data I p → ℂ) (h : ShiftSector p z φ)
    (y : Data I p) : (branch p r *ᵥ φ) y = if r = -z then φ y else 0 := by
  rw [branch_mulVec]
  have hc (a : ZMod p) :
      QuditPauli.phaseChar p (-(r * a)) * φ (backShift p a y) =
        QuditPauli.phaseChar p (a * (-(r + z))) * φ y := by
    rw [h a y, ← mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  simp only [hc, ← Finset.sum_mul]
  rw [AddChar.sum_mulShift _ (QuditPauli.isPrimitive_phaseChar p), ZMod.card]
  simp only [neg_eq_zero, add_eq_zero_iff_eq_neg]
  split_ifs
  · rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero),
      one_mul]
  · rw [Nat.cast_zero, zero_mul, mul_zero]

section Reference

variable {R : Type} [Fintype R] [DecidableEq R]

/-- The fixed branch on candidate and untouched reference. -/
noncomputable def refBranch (r : ZMod p) :
    Matrix (Data I p × R) (Data I p × R) ℂ :=
  branch p r ⊗ₖ (1 : Matrix R R ℂ)

theorem refBranch_mulVec (r : ZMod p) (ψ : Data I p × R → ℂ) (y : Data I p) (t : R) :
    (refBranch p r *ᵥ ψ) (y, t) = (branch p r *ᵥ fun x => ψ (x, t)) y := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  change (∑ x : Data I p, ∑ u : R, refBranch p r (y,t) (x,u) * ψ (x,u)) =
    ∑ x : Data I p, branch p r y x * ψ (x,t)
  simp only [refBranch, Matrix.kronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The actual physical branch leaves an arbitrary live reference in
place, even when it is entangled with the candidate. -/
theorem physicalReference_ket (js : List I) (hn : js.Nodup) (hall : ∀ i, i ∈ js)
    (q : (schedule p js).Index) (ψ : Data I p × R → ℂ) (y : Data I p) (t : R) :
    ((physicalBranch p js q ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ ψ) (y, t) =
      (p : ℂ)⁻¹ * ∑ a, QuditPauli.phaseChar p (-(outcome p js q * a)) *
        ψ (backShift p a y, t) := by
  rw [physicalBranch_eq p js hn hall]
  exact (refBranch_mulVec p (outcome p js q) ψ y t).trans
    (branch_mulVec p (outcome p js q) _ y)

/-- Exact unnormalized mixed-state map, with the trace of the output
giving the probability weight of the branch. -/
theorem physicalReference_map (js : List I) (hn : js.Nodup) (hall : ∀ i, i ∈ js)
    (q : (schedule p js).Index) (ρ : Matrix (Data I p × R) (Data I p × R) ℂ) :
    ((KrausFamily.single (physicalBranch p js q)).tensorRight R).map ρ =
      refBranch p (outcome p js q) * ρ * (refBranch p (outcome p js q))ᴴ := by
  rw [physicalBranch_eq p js hn hall]
  change (∑ _ : Unit × Unit,
    refBranch p (outcome p js q) * ρ * (refBranch p (outcome p js q))ᴴ) = _
  simp

theorem refBranch_on_sector (r z : ZMod p) (ψ : Data I p × R → ℂ)
    (h : ∀ t, ShiftSector p z (fun x => ψ (x, t))) :
    refBranch p r *ᵥ ψ = if r = -z then ψ else 0 := by
  funext ⟨y,t⟩
  rw [refBranch_mulVec, branch_on_sector p r z _ (h t)]
  split_ifs <;> rfl

/-- On a fixed sector the accepted mixed state is exactly the incoming
joint state. This preserves its weight without conditioning. -/
theorem refBranch_map_sector (r z : ZMod p)
    (ρ : Matrix (Data I p × R) (Data I p × R) ℂ) (hρ : ρ.IsHermitian)
    (h : ∀ t b, ShiftSector p z (fun x => ρ (x, t) b)) :
    refBranch p r * ρ * (refBranch p r)ᴴ = if r = -z then ρ else 0 := by
  by_cases hr : r = -z
  · have hleft : refBranch p r * ρ = ρ := by
      ext ⟨y,t⟩ b
      have he := congrFun (refBranch_on_sector p r z (fun x => ρ x b) (fun s => h s b)) (y,t)
      rw [ite_eq_left hr] at he
      exact he
    have hright : ρ * (refBranch p r)ᴴ = ρ := by
      have he := congrArg Matrix.conjTranspose hleft
      rwa [conjTranspose_mul, hρ.eq] at he
    rw [hleft, hright, ite_eq_left hr]
  · have hleft : refBranch p r * ρ = 0 := by
      ext ⟨y,t⟩ b
      have he := congrFun (refBranch_on_sector p r z (fun x => ρ x b) (fun s => h s b)) (y,t)
      rw [ite_eq_right hr] at he
      exact he
    rw [hleft, zero_mul, ite_eq_right hr]

/-- The physical report accepts sector zero unnormalized, preserving
every reference correlation and the original trace of this input. -/
theorem physicalReference_accept (js : List I) (hn : js.Nodup) (hall : ∀ i, i ∈ js)
    (q : (schedule p js).Index) (hr : outcome p js q = 0)
    (ρ : Matrix (Data I p × R) (Data I p × R) ℂ) (hρ : ρ.IsHermitian)
    (h : ∀ t b, ShiftSector p 0 (fun x => ρ (x, t) b)) :
    ((KrausFamily.single (physicalBranch p js q)).tensorRight R).map ρ = ρ := by
  rw [physicalReference_map p js hn hall, hr, refBranch_map_sector p 0 0 ρ hρ h,
    neg_zero, ite_eq_left rfl]

end Reference

section CatFaults

variable {J : Type} [Fintype J] [DecidableEq J]

private theorem cat_support_shift (a : ZMod p) (y : Word J p) :
    onSupport p Finset.univ (backShift p a y) ↔ onSupport p Finset.univ y := by
  simp only [onSupport, Finset.mem_univ, ite_true, backShift, sub_left_inj]

/-- The phase at any one of the original cat output sites selects a
single character sector. The fresh probe is separate from these sites. -/
theorem phase_cat_sector (i : Site J) (z : ZMod p) :
    ShiftSector p z (shiftedCat p i z) := by
  intro a y
  have hchar : QuditPauli.phaseChar p (z * (y i - a)) =
      QuditPauli.phaseChar p (-(z * a)) * QuditPauli.phaseChar p (z * y i) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp only [shiftedCat, catKet, partialCat, cat_support_shift, backShift, hchar, mul_assoc]

theorem clean_cat_sector :
    ShiftSector p 0 (catKet (I := J) p) := by
  rw [← shiftedCat_zero p (none : Site J)]
  exact phase_cat_sector p _ _

/-- Insert a single physical dit shift on one candidate wire, represented
by the pullback of that wire's basis permutation. -/
def ditFault (i : I) (e : ZMod p) (φ : Data I p → ℂ) (x : Data I p) : ℂ :=
  φ (Function.update x i (x i - e))

omit [Fintype I] in
theorem ditFault_sector (i : I) (e z : ZMod p) (φ : Data I p → ℂ)
    (h : ShiftSector p z φ) : ShiftSector p z (ditFault p i e φ) := by
  intro a y
  have he : Function.update (backShift p a y) i (backShift p a y i - e) =
      backShift p a (Function.update y i (y i - e)) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp only [Function.update_self, backShift]
      ring
    · simp [backShift, Function.update_of_ne hj]
  change φ (Function.update (backShift p a y) i (backShift p a y i - e)) = _
  rw [he]
  exact h a _

/-- A nonzero shift on one leaf changes the cat. It still lies in the
accepted sector of this probe, so the corruption is undetected. -/
theorem leaf_ditFault_ne_cat (i : J) {e : ZMod p} (he : e ≠ 0) :
    ditFault p (some i) e (catKet p) ≠ catKet p := by
  intro h
  have hzero := congrFun h (0 : Word J p)
  have noSupport :
      ¬ onSupport p Finset.univ (Function.update (0 : Word J p) (some i) (-e)) := by
    intro h
    have hi := h i
    have hn : (none : Site J) ≠ some i := by simp
    simp only [Finset.mem_univ, ite_true, Function.update_self,
      Function.update_of_ne hn, Pi.zero_apply, neg_eq_zero] at hi
    exact he hi
  have yesSupport : onSupport p Finset.univ (0 : Word J p) := by simp [onSupport]
  have hamp : amplitude p ≠ 0 := by
    exact inv_ne_zero (by exact_mod_cast (Real.sqrt_pos.2 (by
      exact_mod_cast (Fact.out : p.Prime).pos)).ne')
  simp only [ditFault, Pi.zero_apply, zero_sub, catKet, partialCat,
    ite_eq_right noSupport, ite_eq_left yesSupport] at hzero
  exact hamp hzero.symm

/-- Any nonzero single-wire phase after preparation is rejected by the
otherwise ideal physical probe. No amplitude survives a zero report. -/
theorem phase_fault_rejected (js : List (Site J)) (hn : js.Nodup) (hall : ∀ i, i ∈ js)
    (i : Site J) {z : ZMod p} (hz : z ≠ 0)
    (q : (schedule p js).Index) (hr : outcome p js q = 0) :
    physicalBranch p js q *ᵥ shiftedCat p i z = 0 := by
  funext y
  rw [physicalBranch_eq p js hn hall, hr, branch_on_sector p 0 z _ (phase_cat_sector p i z)]
  exact ite_eq_right (by simpa [eq_comm] using hz)

/-- Connect the rejected branch to the actual one-site phase insertion
in the native cat preparation, across its candidate output basis. -/
theorem native_phase_fault_rejected (catOrder : List J) (hc : catOrder.Nodup)
    (hcat : ∀ i, i ∈ catOrder) (probeOrder : List (Site J)) (hp : probeOrder.Nodup)
    (hprobe : ∀ i, i ∈ probeOrder) (i : Site J) {z : ZMod p} (hz : z ≠ 0)
    (q : (schedule p probeOrder).Index) (hr : outcome p probeOrder q = 0)
    (b : (withPhase p catOrder i z).Index) (u : Config (EmptySystem J)) :
    physicalBranch p probeOrder q *ᵥ (fun x => (withPhase p catOrder i z).kraus KrausGate.ev b x u)
      = 0 := by
  have hk : (fun x => (withPhase p catOrder i z).kraus KrausGate.ev b x u) = shiftedCat p i z :=
    funext fun x => withPhase_kraus p catOrder hc hcat i z b x u
  rw [hk]
  exact phase_fault_rejected p probeOrder hp hprobe i hz q hr

/-- A concrete undetected corruption at the same input cut. The
accepted branch retains the changed candidate. -/
theorem leaf_ditFault_accepted (js : List (Site J)) (hn : js.Nodup) (hall : ∀ i, i ∈ js)
    (i : J) {e : ZMod p} (he : e ≠ 0) :
    let faulty := ditFault p (some i) e (catKet p)
    physicalBranch p js (selected p js 0) *ᵥ faulty = faulty ∧ faulty ≠ catKet p := by
  refine ⟨?_, leaf_ditFault_ne_cat p i he⟩
  funext y
  rw [selectedBranch_eq p js hn hall,
    branch_on_sector p 0 0 _ (ditFault_sector p (some i) e 0 _ (clean_cat_sector p)),
    neg_zero, ite_eq_left rfl]

end CatFaults

end FTQCLean.AharonovBenOr.Cat.Probe
