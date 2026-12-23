/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.Preparation

/-!
# The coherent probe of the cat phase

A probe that verifies the phase of a cat with a reference system, and the effect of one Weyl fault
in its gates.
-/

open Matrix ManyBody QuantumCircuit

namespace FTQCLean.AharonovBenOr.Cat.Probe

variable {I : Type} [Fintype I] [DecidableEq I]

variable (p : ℕ) [Fact p.Prime]

/-!
## A single coherent probe for the cat phase

The fresh probe is at site `none`; the candidate occupies the sites
`some i`. Fourier on the probe, the existing native SUM fanout with
the probe as control, and inverse Fourier on the probe extract the
eigenphase of a common shift of the candidate.
-/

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

theorem unseed_entry (y x : Data I p) (r a : ZMod p) :
    (seed p).adjoint.op (pack p y r) (pack p x a) =
      if y = x then (weightedFourier p 1)ᴴ r a else 0 := by
  rw [UnitaryCircuit.op_adjoint, conjTranspose_apply, seed_entry]
  by_cases he : y = x
  · subst x
    rw [ite_eq_left rfl, ite_eq_left rfl, conjTranspose_apply]
  · rw [ite_eq_right (fun h => he h.symm), ite_eq_right he, star_zero]

theorem onProbe_mulVec (U : Matrix (Word I p) (Word I p) ℂ)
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

theorem seed_zeroProbe (φ : Data I p → ℂ) (y : Data I p) (a : ZMod p) :
    ((seed p).op *ᵥ zeroProbe p φ) (pack p y a) = amplitude p * φ y := by
  rw [onProbe_mulVec p _ _ (seed_entry p)]
  change (∑ b : ZMod p, weightedFourier p 1 a b * (if b = 0 then φ y else 0)) = _
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    weightedFourier_apply, AddChar.map_zero_eq_one, mul_one, amplitude]

omit [Fact p.Prime] in
theorem amplitude_sq :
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

/-!
## Native probe preparation and readout

The root is prepared in zero and discarded in the computational basis.
Every candidate wire has the identity at both boundaries. In particular
there is only one raw dit record and no candidate readout.
-/

abbrev Ports (I : Type) (p : ℕ) : Site I → Type
  | none => PUnit
  | some _ => ZMod p

instance (s : Site I) : Fintype (Ports I p s) := by
  cases s
  · exact inferInstanceAs (Fintype PUnit)
  · exact inferInstanceAs (Fintype (ZMod p))

instance (s : Site I) : DecidableEq (Ports I p s) := by
  cases s
  · exact inferInstanceAs (DecidableEq PUnit)
  · exact inferInstanceAs (DecidableEq (ZMod p))

def port (x : Data I p) : Config (Ports I p) := fun
  | none => PUnit.unit
  | some i => x i

private abbrev freshAt (s : Site I) : KrausFamily (Ports I p s) (System I p s) :=
  match s with
  | none => KrausFamily.prepare (0 : ZMod p)
  | some _ => KrausFamily.single (1 : Matrix (ZMod p) (ZMod p) ℂ)

private abbrev readAt (s : Site I) : KrausFamily (System I p s) (Ports I p s) :=
  match s with
  | none => KrausFamily.discard (ZMod p)
  | some _ => KrausFamily.single (1 : Matrix (ZMod p) (ZMod p) ℂ)

/-- Only the probe has a preparation at the input. -/
abbrev freshLayer : Layer (geometry I) KrausGate (Ports I p) (System I p) :=
  Layer.ofOnsite (freshAt p)

/-- Only the probe has a basis readout at the output. -/
abbrev readLayer : Layer (geometry I) KrausGate (System I p) (Ports I p) :=
  Layer.ofOnsite (readAt p)

def readValue (q : (readLayer (I := I) p).Index) : ZMod p :=
  q.2 ⟨none, by simp [Layer.ofOnsite]⟩

omit [Fintype I] [DecidableEq I] [Fact p.Prime] in
private theorem pack_inj (y x : Data I p) (a b : ZMod p) :
    pack p y a = pack p x b ↔ y = x ∧ a = b := by
  change (split p) (y,a) = (split p) (x,b) ↔ _
  rw [(split p).injective.eq_iff, Prod.mk.injEq]

theorem freshLayer_kraus (q : (freshLayer (I := I) p).Index)
    (z : Word I p) (x : Data I p) :
    (freshLayer p).kraus KrausGate.ev q z (port p x) =
      if z = pack p x 0 then 1 else 0 := by
  obtain ⟨⟨y, a⟩, rfl⟩ := (split p).surjective z
  rw [Layer.kraus_ofOnsite, piKronecker_apply, Fintype.prod_option]
  change (Matrix.single (0 : ZMod p) PUnit.unit (1 : ℂ)) a PUnit.unit *
    (∏ i, (1 : Matrix (ZMod p) (ZMod p) ℂ) (y i) (x i)) =
      if pack p y a = pack p x 0 then 1 else 0
  simp only [Matrix.single_apply, and_true, Matrix.one_apply, Fintype.prod_boole,
    ← funext_iff, pack_inj]
  by_cases h : y = x <;> by_cases ha : a = 0 <;> simp [h, ha, eq_comm]

theorem readLayer_kraus (q : (readLayer (I := I) p).Index)
    (y : Data I p) (z : Word I p) :
    (readLayer p).kraus KrausGate.ev q (port p y) z =
      if z = pack p y (readValue p q) then 1 else 0 := by
  obtain ⟨⟨x, a⟩, rfl⟩ := (split p).surjective z
  rw [Layer.kraus_ofOnsite, piKronecker_apply, Fintype.prod_option]
  change (Matrix.single PUnit.unit (readValue p q) (1 : ℂ)) PUnit.unit a *
    (∏ i, (1 : Matrix (ZMod p) (ZMod p) ℂ) (y i) (x i)) =
      if pack p x a = pack p y (readValue p q) then 1 else 0
  simp only [Matrix.single_apply, true_and, Matrix.one_apply, Fintype.prod_boole,
    ← funext_iff, pack_inj]
  by_cases h : y = x <;> by_cases ha : a = readValue p q <;> simp [h, ha, eq_comm]

noncomputable abbrev openProbe (js : List I) :
    Circuit (geometry I) KrausGate (Ports I p) (System I p) :=
  (Circuit.ofLayer (freshLayer p)).comp (core p js).toCircuit

/-- The entire physical circuit, including the fresh probe and its
single-site readout. -/
noncomputable abbrev schedule (js : List I) :
    Circuit (geometry I) KrausGate (Ports I p) (Ports I p) :=
  (openProbe p js).comp (Circuit.ofLayer (readLayer p))

noncomputable def outcome (js : List I) (q : (schedule p js).Index) : ZMod p :=
  readValue p (((openProbe p js).compIndexEquiv (Circuit.ofLayer (readLayer p)) q).2.1)

/-- Choose the physical branch with the prescribed probe report. -/
noncomputable def selected (js : List I) (r : ZMod p) : (schedule p js).Index := by
  let b : (freshLayer (I := I) p).Index :=
    ⟨fun k => (Finset.notMem_empty _ k.property).elim, fun ⟨s, _⟩ => by cases s <;> exact ()⟩
  let o : (readLayer (I := I) p).Index :=
    ⟨fun k => (Finset.notMem_empty _ k.property).elim, fun ⟨s, _⟩ => by
      cases s with
      | none => exact r
      | some _ => exact ()⟩
  let first := ((Circuit.ofLayer (freshLayer p)).compIndexEquiv (core p js).toCircuit).symm
    ⟨⟨b, ()⟩, default⟩
  exact ((openProbe p js).compIndexEquiv (Circuit.ofLayer (readLayer p))).symm
    ⟨first, ⟨o, ()⟩⟩

omit [Fintype I] in
private theorem freshIndex_eq (q q' : (freshLayer (I := I) p).Index) :
    q = q' := by
  apply Prod.ext
  · funext c
    exact (Finset.notMem_empty _ c.property).elim
  · funext ⟨s, hs⟩
    cases s <;> exact Subsingleton.elim (α := Unit) _ _

omit [Fintype I] in
private theorem readValue_inj (q q' : (readLayer (I := I) p).Index)
    (h : readValue p q = readValue p q') : q = q' := by
  apply Prod.ext
  · funext c
    exact (Finset.notMem_empty _ c.property).elim
  · funext ⟨s, hs⟩
    cases s with
    | none => exact h
    | some i => exact Subsingleton.elim (α := Unit) _ _

/-- The raw probe dit identifies exactly one branch of the physical
schedule, including all of its deterministic layer indices. -/
noncomputable def outcomeEquiv (js : List I) : (schedule p js).Index ≃ ZMod p where
  toFun := outcome p js
  invFun := selected p js
  right_inv r := by
    simp only [outcome, selected, Equiv.apply_symm_apply]
    rfl
  left_inv q := by
    have hr : outcome p js (selected p js (outcome p js q)) = outcome p js q := by
      simp only [outcome, selected, Equiv.apply_symm_apply]
      rfl
    have hopen (a b : (openProbe p js).Index) : a = b := by
      apply ((Circuit.ofLayer (freshLayer p)).compIndexEquiv (core p js).toCircuit).injective
      apply Prod.ext
      · have h (a b : (Circuit.ofLayer (freshLayer (I := I) p)).Index) : a = b := by
          rcases a with ⟨a, u⟩
          rcases b with ⟨b, v⟩
          cases u
          cases v
          rw [freshIndex_eq p a b]
        exact h _ _
      · exact Subsingleton.elim _ _
    have hread (a b : (Circuit.ofLayer (readLayer (I := I) p)).Index)
        (h : readValue p a.1 = readValue p b.1) : a = b := by
      rcases a with ⟨a, u⟩
      rcases b with ⟨b, v⟩
      cases u
      cases v
      rw [readValue_inj p a b h]
    apply ((openProbe p js).compIndexEquiv (Circuit.ofLayer (readLayer p))).injective
    exact Prod.ext (hopen _ _) (hread _ _ hr)

private theorem core_kraus (js : List I) (q : (core p js).toCircuit.Index) :
    (core p js).toCircuit.kraus KrausGate.ev q = (core p js).op := by
  have hfan (xs : List I) : (fanout p xs).phase = 1 := by
    induction xs with
    | nil => rfl
    | cons i xs ih => simp [fanout, UnitaryCircuit.comp, copy, UnitaryCircuit.gate,
        UnitaryCircuit.ofLayer, ih]
  have h : (core p js).phase = 1 := by
    simp [core, UnitaryCircuit.comp, UnitaryCircuit.adjoint, seed, UnitaryCircuit.onsite,
      UnitaryCircuit.ofLayer, hfan]
  rw [UnitaryCircuit.kraus_eq_smul_op, h, star_one, one_smul]

private theorem openProbe_kraus (js : List I) (q : (openProbe p js).Index)
    (y : Word I p) (x : Data I p) :
    (openProbe p js).kraus KrausGate.ev q y (port p x) = (core p js).op y (pack p x 0) := by
  rw [Circuit.kraus_comp, core_kraus, Matrix.mul_apply]
  simp only [Circuit.kraus_ofLayer, freshLayer_kraus, mul_ite, mul_zero, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The branch on the candidate basis obtained from the actual schedule. -/
noncomputable def physicalBranch (js : List I) (q : (schedule p js).Index) :
    Matrix (Data I p) (Data I p) ℂ :=
  fun y x => (schedule p js).kraus KrausGate.ev q (port p y) (port p x)

theorem physicalBranch_on_record (js : List I) (q : (schedule p js).Index)
    (y x : Data I p) :
    physicalBranch p js q y x = (core p js).op (pack p y (outcome p js q)) (pack p x 0) := by
  unfold physicalBranch
  rw [Circuit.kraus_comp, Matrix.mul_apply]
  simp only [Circuit.kraus_ofLayer, readLayer_kraus, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, openProbe_kraus, outcome]

/-- Kraus operator of the unnormalized branch with probe report `r`. -/
noncomputable def branch (r : ZMod p) : Matrix (Data I p) (Data I p) ℂ :=
  fun y x => (p : ℂ)⁻¹ * ∑ a, if backShift p a y = x then QuditPauli.phaseChar p (-(r * a)) else 0

theorem branch_mulVec (r : ZMod p) (φ : Data I p → ℂ) (y : Data I p) :
    (branch p r *ᵥ φ) y =
      (p : ℂ)⁻¹ * ∑ a, QuditPauli.phaseChar p (-(r * a)) * φ (backShift p a y) := by
  rw [Matrix.mulVec, dotProduct]
  simp only [branch, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Every physical Kraus branch has the indicated matrix, including
branches with zero amplitude on the given input. -/
theorem physicalBranch_eq (js : List I) (hn : js.Nodup) (hall : ∀ i, i ∈ js)
    (q : (schedule p js).Index) :
    physicalBranch p js q = branch p (outcome p js q) := by
  ext y x
  rw [physicalBranch_on_record]
  have hz : zeroProbe p (Pi.single x 1) = Pi.single (pack p x 0) 1 := by
    funext z
    obtain ⟨⟨w,a⟩, rfl⟩ := (split p).surjective z
    change (if a = 0 then (Pi.single x (1 : ℂ) : Data I p → ℂ) w else 0) =
      (Pi.single (pack p x 0) (1 : ℂ) : Word I p → ℂ) (pack p w a)
    simp only [Pi.single_apply, pack_inj]
    by_cases hx : w = x <;> by_cases ha : a = 0 <;> simp [hx, ha]
  have h := core_mulVec p js hn hall (Pi.single x 1) y (outcome p js q)
  rw [hz, mulVec_single_one] at h
  change (core p js).op (pack p y (outcome p js q)) (pack p x 0) = _ at h
  rw [h]
  simp only [branch, Pi.single_apply, mul_ite, mul_one, mul_zero]

theorem selectedBranch_eq (js : List I) (hn : js.Nodup) (hall : ∀ i, i ∈ js) (r : ZMod p) :
    physicalBranch p js (selected p js r) = branch p r := by
  rw [physicalBranch_eq p js hn hall]
  exact congrArg (branch p) ((outcomeEquiv p js).apply_symm_apply r)

end FTQCLean.AharonovBenOr.Cat.Probe

/-!
## Reference-stable cat phase verification

The probe reads a common-shift eigenphase and keeps the candidate. The
fixed-branch map is unnormalized, so the equality on one sector includes
the original weight. A phase at one cat site is visible, while a single
dit shift can change the cat without changing this record.
-/

section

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

end

/-!
## A probe-output Weyl insertion at a physical SUM cut

The prefix ends with the faulty interaction. A probe Weyl first phases
the current basis value by the positive character and then shifts it.
The subsequent native SUMs see the shifted control, while the probe's
terminal inverse Fourier reads the modified character.
-/

namespace FTQCLean.AharonovBenOr.Cat.Probe.Fault

variable {I : Type} [Fintype I] [DecidableEq I]

variable (p : ℕ) [Fact p.Prime]

/-- The physical probe Weyl in `X^e Z^z` order. -/
noncomputable def weyl (e z : ZMod p) : Matrix (ZMod p) (ZMod p) ℂ :=
  Qudit.permMatrix (Equiv.addRight e) *
    Matrix.diagonal fun a => QuditPauli.phaseChar p (z * a)

private theorem phase_unitary (z : ZMod p) :
    (Matrix.diagonal fun a : ZMod p => QuditPauli.phaseChar p (z * a)) ∈
      Matrix.unitaryGroup (ZMod p) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext a
  rw [Pi.star_apply, GenPauli.star_addChar, ← AddChar.map_add_eq_mul,
    neg_add_cancel, AddChar.map_zero_eq_one]

private theorem weyl_unitary (e z : ZMod p) : weyl p e z ∈ Matrix.unitaryGroup (ZMod p) ℂ :=
  mul_mem (Qudit.permMatrix_mem_unitaryGroup _) (phase_unitary p z)

/-- One onsite fault on the probe, with identity at every candidate site. -/
noncomputable def faultGate (e z : ZMod p) : UnitaryCircuit (geometry I) (System I p) :=
  UnitaryCircuit.onsite (fun s => if s = none then weyl p e z else 1) fun s => by
    split
    · exact weyl_unitary p e z
    · exact one_mem _

private theorem weyl_entry (e z r a : ZMod p) :
    weyl p e z r a = if r - e = a then QuditPauli.phaseChar p (z * a) else 0 := by
  rw [weyl, Matrix.mul_diagonal, Qudit.permMatrix_apply]
  change (if r = a + e then 1 else 0) * QuditPauli.phaseChar p (z * a) = _
  simp only [sub_eq_iff_eq_add, ite_mul, one_mul, zero_mul]

private theorem faultGate_entry (e z : ZMod p) (y x : Data I p) (r a : ZMod p) :
    (faultGate p e z).op (pack p y r) (pack p x a) = if y = x then weyl p e z r a else 0 := by
  rw [faultGate, UnitaryCircuit.op_onsite, piKronecker_apply, Fintype.prod_option]
  simp only [ite_true, Option.some_ne_none, ite_false, pack, Matrix.one_apply,
    Fintype.prod_boole, ← funext_iff]
  by_cases h : y = x <;> simp [h]

theorem faultGate_mulVec (e z : ZMod p) (ψ : Word I p → ℂ) (y : Data I p) (b : ZMod p) :
    ((faultGate p e z).op *ᵥ ψ) (pack p y b) =
      QuditPauli.phaseChar p (z * (b - e)) * ψ (pack p y (b - e)) := by
  rw [onProbe_mulVec p _ _ (faultGate_entry p e z)]
  simp only [weyl_entry, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The actual shared-probe schedule split immediately after the last
SUM of the prefix, with one fault inserted at the split. -/
noncomputable def faultCore (pre post : List I) (e z : ZMod p) :
    UnitaryCircuit (geometry I) (System I p) :=
  ((((seed p).comp (fanout p pre)).comp (faultGate p e z)).comp
    (fanout p post)).comp (seed p).adjoint

/-- Backwards permutation of the candidate output under a dit shift
propagated to the wires in `S`. -/
def unshift (S : Finset I) (e : ZMod p) (y : Data I p) : Data I p :=
  fun i => y i - if i ∈ S then e else 0

omit [Fintype I] in
private theorem prefix_suffix (pre post : List I) (hn : (pre ++ post).Nodup)
    (ha : ∀ i, i ∈ pre ++ post) (e a : ZMod p) (y : Data I p) :
    before p pre.toFinset
      (pack p (fun i => y i - if i ∈ post.toFinset then a + e else 0) a) =
      pack p (backShift p a (unshift p post.toFinset e y)) a := by
  funext s
  cases s with
  | none => rfl
  | some i =>
    by_cases hq : i ∈ post
    · have hp : i ∉ pre := fun hp => (List.nodup_append.mp hn).2.2 i hp i hq rfl
      simp [before, pack, backShift, unshift, hq, hp]
      ring
    · have hp : i ∈ pre := (List.mem_append.mp (ha i)).resolve_right hq
      simp [before, pack, backShift, unshift, hq, hp]

/-- Exact faulty core amplitude at arbitrary report and input. The
probe phase translates the report; the probe shift translates the
candidate on precisely the suffix wires. -/
theorem faultCore_mulVec (pre post : List I) (hn : (pre ++ post).Nodup)
    (ha : ∀ i, i ∈ pre ++ post) (e z : ZMod p)
    (φ : Data I p → ℂ) (y : Data I p) (r : ZMod p) :
    ((faultCore p pre post e z).op *ᵥ zeroProbe p φ) (pack p y r) =
      QuditPauli.phaseChar p (-(r * e)) *
        ((core p (pre ++ post)).op *ᵥ zeroProbe p φ)
          (pack p (unshift p post.toFinset e y) (r - z)) := by
  rw [faultCore, UnitaryCircuit.op_comp, ← Matrix.mulVec_mulVec,
    onProbe_mulVec p _ _ (unseed_entry p), UnitaryCircuit.op_comp,
    ← Matrix.mulVec_mulVec, fanout_mulVec p post (List.nodup_append.mp hn).2.1,
    core_mulVec p (pre ++ post) hn ha]
  rw [← Equiv.sum_comp (Equiv.addRight e), ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  change (weightedFourier p 1)ᴴ r (a + e) *
    ((((seed p).comp (fanout p pre)).comp (faultGate p e z)).op *ᵥ zeroProbe p φ)
      (pack p (fun i => y i - if i ∈ post.toFinset then a + e else 0) (a + e)) = _
  rw [UnitaryCircuit.op_comp, ← Matrix.mulVec_mulVec, faultGate_mulVec,
    add_sub_cancel_right, UnitaryCircuit.op_comp, ← Matrix.mulVec_mulVec,
    fanout_mulVec p pre (List.nodup_append.mp hn).1]
  change (weightedFourier p 1)ᴴ r (a + e) * (QuditPauli.phaseChar p (z * a) *
    ((seed p).op *ᵥ zeroProbe p φ)
      (before p pre.toFinset (pack p (fun i => y i -
        if i ∈ post.toFinset then a + e else 0) a))) = _
  rw [prefix_suffix p pre post hn ha, seed_zeroProbe, weightedFourier_adjoint_apply]
  simp only [Units.val_one, one_mul]
  change (amplitude p * QuditPauli.phaseChar p (-(r * (a + e)))) *
      (QuditPauli.phaseChar p (z * a) * (amplitude p * _)) = _
  have hchar : QuditPauli.phaseChar p (-(r * (a + e))) * QuditPauli.phaseChar p (z * a) =
      QuditPauli.phaseChar p (-(r * e)) * QuditPauli.phaseChar p (-((r - z) * a)) := by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  rw [← amplitude_sq]
  calc
    _ = (amplitude p * amplitude p) *
        (QuditPauli.phaseChar p (-(r * (a + e))) * QuditPauli.phaseChar p (z * a)) *
          φ (backShift p a (unshift p post.toFinset e y)) := by ring
    _ = _ := by rw [hchar]; ring

end FTQCLean.AharonovBenOr.Cat.Probe.Fault

/-!
## Physical faulty phase branches

The fault schedule keeps the same fresh probe and terminal basis readout
as the ideal phase verifier. A fixed faulty branch shifts the report and
translates the candidate on the suffix. Its Kraus map includes the identity
on arbitrary reference registers and does not normalize the report weight.
-/

section

open scoped Kronecker

namespace FTQCLean.AharonovBenOr.Cat.Probe.Fault

variable {I : Type} [Fintype I] [DecidableEq I]

variable (p : ℕ) [Fact p.Prime]

noncomputable abbrev openProbe (pre post : List I) (e z : ZMod p) :
    Circuit (geometry I) KrausGate (Ports I p) (System I p) :=
  (Circuit.ofLayer (freshLayer p)).comp (faultCore p pre post e z).toCircuit

noncomputable abbrev schedule (pre post : List I) (e z : ZMod p) :
    Circuit (geometry I) KrausGate (Ports I p) (Ports I p) :=
  (openProbe p pre post e z).comp (Circuit.ofLayer (readLayer p))

noncomputable def outcome (pre post : List I) (e z : ZMod p)
    (q : (schedule p pre post e z).Index) : ZMod p :=
  readValue p
    (((openProbe p pre post e z).compIndexEquiv (Circuit.ofLayer (readLayer p)) q).2.1)

/-- Actual output branch for the chosen probe report. -/
noncomputable def selected (pre post : List I) (e z r : ZMod p) :
    (schedule p pre post e z).Index := by
  let b : (freshLayer (I := I) p).Index :=
    ⟨fun c => (Finset.notMem_empty _ c.property).elim, fun ⟨s, _⟩ => by cases s <;> exact ()⟩
  let o : (readLayer (I := I) p).Index :=
    ⟨fun c => (Finset.notMem_empty _ c.property).elim, fun ⟨s, _⟩ => by
      cases s with
      | none => exact r
      | some _ => exact ()⟩
  let first := ((Circuit.ofLayer (freshLayer p)).compIndexEquiv
    (faultCore p pre post e z).toCircuit).symm ⟨⟨b, ()⟩, default⟩
  exact ((openProbe p pre post e z).compIndexEquiv (Circuit.ofLayer (readLayer p))).symm
    ⟨first, ⟨o, ()⟩⟩

private theorem core_kraus (pre post : List I) (e z : ZMod p)
    (q : (faultCore p pre post e z).toCircuit.Index) :
    (faultCore p pre post e z).toCircuit.kraus KrausGate.ev q =
      (faultCore p pre post e z).op := by
  have hfan (xs : List I) : (fanout p xs).phase = 1 := by
    induction xs with
    | nil => rfl
    | cons i xs ih => simp [fanout, UnitaryCircuit.comp, copy, UnitaryCircuit.gate,
        UnitaryCircuit.ofLayer, ih]
  have h : (faultCore p pre post e z).phase = 1 := by
    simp [faultCore, UnitaryCircuit.comp, UnitaryCircuit.adjoint, faultGate, seed,
      UnitaryCircuit.onsite, UnitaryCircuit.ofLayer, hfan]
  rw [UnitaryCircuit.kraus_eq_smul_op, h, star_one, one_smul]

private theorem openProbe_kraus (pre post : List I) (e z : ZMod p)
    (q : (openProbe p pre post e z).Index) (y : Word I p) (x : Data I p) :
    (openProbe p pre post e z).kraus KrausGate.ev q y (port p x) =
      (faultCore p pre post e z).op y (pack p x 0) := by
  rw [Circuit.kraus_comp, core_kraus, Matrix.mul_apply]
  simp only [Circuit.kraus_ofLayer, freshLayer_kraus, mul_ite, mul_zero, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

noncomputable def physicalBranch (pre post : List I) (e z : ZMod p)
    (q : (schedule p pre post e z).Index) : Matrix (Data I p) (Data I p) ℂ :=
  fun y x => (schedule p pre post e z).kraus KrausGate.ev q (port p y) (port p x)

private theorem physicalBranch_on_record (pre post : List I) (e z : ZMod p)
    (q : (schedule p pre post e z).Index) (y x : Data I p) :
    physicalBranch p pre post e z q y x =
      (faultCore p pre post e z).op (pack p y (outcome p pre post e z q)) (pack p x 0) := by
  unfold physicalBranch
  rw [Circuit.kraus_comp, Matrix.mul_apply]
  simp only [Circuit.kraus_ofLayer, readLayer_kraus, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, openProbe_kraus, outcome]

/-- The model of the actual faulty candidate branch. The ideal probe
branch appears at the shifted report, with the indicated row permutation. -/
noncomputable def branch (S : Finset I) (e z r : ZMod p) : Matrix (Data I p) (Data I p) ℂ :=
  fun y x => QuditPauli.phaseChar p (-(r * e)) *
    Probe.branch p (r - z) (unshift p S e y) x

theorem branch_mulVec (S : Finset I) (e z r : ZMod p) (φ : Data I p → ℂ) (y : Data I p) :
    (branch p S e z r *ᵥ φ) y =
      QuditPauli.phaseChar p (-(r * e)) * (Probe.branch p (r - z) *ᵥ φ) (unshift p S e y) := by
  rw [Matrix.mulVec, dotProduct]
  change (∑ x, (QuditPauli.phaseChar p (-(r * e)) *
    Probe.branch p (r - z) (unshift p S e y) x) * φ x) =
      QuditPauli.phaseChar p (-(r * e)) * ∑ x, Probe.branch p (r - z) (unshift p S e y) x * φ x
  simp only [mul_assoc, ← Finset.mul_sum]

omit [DecidableEq I] in
private theorem zeroProbe_single (x : Data I p) :
    zeroProbe p (Pi.single x 1) = Pi.single (pack p x 0) 1 := by
  funext z
  obtain ⟨⟨w,a⟩, rfl⟩ := (split p).surjective z
  have hp : pack p w a = pack p x 0 ↔ w = x ∧ a = 0 := by
    change (split p) (w,a) = (split p) (x,0) ↔ _
    rw [(split p).injective.eq_iff, Prod.mk.injEq]
  change (if a = 0 then (Pi.single x (1 : ℂ) : Data I p → ℂ) w else 0) =
    (Pi.single (pack p x 0) (1 : ℂ) : Word I p → ℂ) (pack p w a)
  simp only [Pi.single_apply, hp]
  by_cases hw : w = x <;> by_cases ha : a = 0 <;> simp [hw, ha]

/-- Every branch of the physical circuit, without selecting or
normalizing the report. -/
theorem physicalBranch_eq (pre post : List I) (hn : (pre ++ post).Nodup)
    (ha : ∀ i, i ∈ pre ++ post) (e z : ZMod p) (q : (schedule p pre post e z).Index) :
    physicalBranch p pre post e z q = branch p post.toFinset e z (outcome p pre post e z q) := by
  ext y x
  rw [physicalBranch_on_record]
  have h := faultCore_mulVec p pre post hn ha e z (Pi.single x 1) y (outcome p pre post e z q)
  rw [core_mulVec p (pre ++ post) hn ha, zeroProbe_single p, mulVec_single_one] at h
  change (faultCore p pre post e z).op (pack p y (outcome p pre post e z q)) (pack p x 0) = _ at h
  rw [h]
  simp only [branch, Probe.branch, Pi.single_apply, mul_ite, mul_one, mul_zero]

theorem selectedBranch_eq (pre post : List I) (hn : (pre ++ post).Nodup)
    (ha : ∀ i, i ∈ pre ++ post) (e z r : ZMod p) :
    physicalBranch p pre post e z (selected p pre post e z r) = branch p post.toFinset e z r := by
  have hr : outcome p pre post e z (selected p pre post e z r) = r := by
    simp only [outcome, selected, Equiv.apply_symm_apply]
    rfl
  rw [physicalBranch_eq p pre post hn ha, hr]

end FTQCLean.AharonovBenOr.Cat.Probe.Fault

end
