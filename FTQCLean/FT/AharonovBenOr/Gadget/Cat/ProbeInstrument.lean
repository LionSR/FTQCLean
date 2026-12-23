/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.ProbeSchedule

/-!
# Native probe preparation and readout

The root is prepared in zero and discarded in the computational basis.
Every candidate wire has the identity at both boundaries. In particular
there is only one raw dit record and no candidate readout.
-/

open Matrix ManyBody QuantumCircuit

namespace FTQCLean.AharonovBenOr.Cat.Probe

variable {I : Type} [Fintype I] [DecidableEq I]
variable (p : ℕ) [Fact p.Prime]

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
