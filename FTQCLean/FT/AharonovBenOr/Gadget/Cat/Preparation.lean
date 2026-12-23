/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.LayerLocations
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.FourierSyndrome

/-!
# Native preparation of the qudit repetition ancilla

The root of the fanout is `none`, and `some i` is the physical target
for leaf `i`. A Fourier seed followed by one ordered SUM per leaf
prepares the cat state used as the input to the parity ancilla.
-/

open Matrix ManyBody QuantumCircuit

namespace FTQCLean.AharonovBenOr.Cat

variable {I : Type} [Fintype I] [DecidableEq I]
variable (p : ℕ) [Fact p.Prime]

abbrev Site (I : Type) := Option I
abbrev System (I : Type) (p : ℕ) : Site I → Type := fun _ => ZMod p
abbrev Word (I : Type) (p : ℕ) := Config (System I p)

/-- The two sites of a fanout gate. The same root participates at every step. -/
abbrev wirePair (i : I) : Finset (Site I) := {none, some i}

abbrev geometry (I : Type) [DecidableEq I] : Geometry (Site I) where
  Cell := I
  cell := wirePair
  cost _ := 1

private def root (i : I) : ↥(wirePair i) := ⟨none, by simp⟩
private def leaf (i : I) : ↥(wirePair i) := ⟨some i, by simp⟩

omit [Fintype I] in
private theorem root_ne_leaf (i : I) : root i ≠ leaf i := by
  intro h
  have h' := congrArg (fun s : ↥(wirePair i) => s.val) h
  change (none : Site I) = some i at h'
  cases h'

noncomputable def copy (i : I) : UnitaryCircuit (geometry I) (System I p) :=
  UnitaryCircuit.gate i (QuditClifford.sumGateMatrix (root i) (leaf i) (root_ne_leaf i))
    (QuditClifford.sumGateMatrix_mem_unitaryGroup _ _ _)

omit [Fintype I] in
def copyEquiv (i : I) : Equiv.Perm (Word I p) :=
  QuditClifford.sumEquiv none (some i) (by intro h; cases h)

omit [Fintype I] in
private theorem copyEquiv_local (i : I) (x y : Word I p) :
    ((∀ j ∉ wirePair i, y j = x j) ∧
      (fun j : ↥(wirePair i) => y j.val) =
        QuditClifford.sumEquiv (root i) (leaf i) (root_ne_leaf i) (fun j => x j.val)) ↔
      y = copyEquiv p i x := by
  constructor
  · rintro ⟨hout, hin⟩
    funext j
    cases j with
    | none =>
      have h := congrFun hin (root i)
      simpa [copyEquiv, QuditClifford.sumEquiv, root, leaf] using h
    | some k =>
      by_cases h : k = i
      · subst k
        have h := congrFun hin (leaf i)
        simpa [copyEquiv, QuditClifford.sumEquiv, root, leaf] using h
      · simpa [copyEquiv, QuditClifford.sumEquiv, h, Function.update_of_ne] using
          hout (some k) (by simp [h])
  · rintro rfl
    constructor
    · intro j hj
      have h : j ≠ some i := fun hj' => hj (by simp [hj'])
      exact Function.update_of_ne h _ _
    · funext ⟨j, hj⟩
      simp only [wirePair, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> simp [copyEquiv, QuditClifford.sumEquiv, root, leaf]

theorem copy_op (i : I) :
    (copy p i).op = Qudit.permMatrix (copyEquiv p i) := by
  rw [copy, UnitaryCircuit.op_gate]
  ext y x
  rw [place_apply, QuditClifford.sumGateMatrix, Qudit.permMatrix_apply, Qudit.permMatrix_apply]
  change (if (∀ j ∉ wirePair i, y j = x j) then
    (if (fun j : ↥(wirePair i) => y j.val) =
      QuditClifford.sumEquiv (root i) (leaf i) (root_ne_leaf i) (fun j => x j.val)
      then 1 else 0) else 0) = (if y = copyEquiv p i x then 1 else 0)
  by_cases h : ∀ j ∉ wirePair i, y j = x j
  · rw [ite_eq_left h]
    apply ite_congr _ (fun _ => rfl) (fun _ => rfl)
    exact propext (⟨fun h' => (copyEquiv_local p i x y).mp ⟨h, h'⟩,
      fun h' => ((copyEquiv_local p i x y).mpr h').2⟩)
  · exact (ite_eq_right h).trans
      (ite_eq_right (fun he => h ((copyEquiv_local p i x y).mpr he).1)).symm

omit [Fintype I] in
/-- The actual location shared by the two outputs of one SUM.
The other sites are the independent free sites of the layer. -/
theorem copy_owns_both (i : I) :
    let L := Layer.single (Γ := geometry I) (G := KrausGate) (X := System I p) i (KrausFamily.single
      (QuditClifford.sumGateMatrix (p := p) (root i) (leaf i) (root_ne_leaf i)))
    L.locationAt none = L.locationAt (some i) := by
  intro L
  let loc : L.Location := .inl ⟨i, Finset.mem_singleton_self i⟩
  have hr : none ∈ loc.sites L := by change none ∈ wirePair i; simp
  have hl : some i ∈ loc.sites L := by change some i ∈ wirePair i; simp
  exact (L.locationAt_eq loc _ hr).trans (L.locationAt_eq loc _ hl).symm

noncomputable def amplitude : ℂ := ((Real.sqrt p : ℝ) : ℂ)⁻¹

/-- Support after copying from the root to exactly the sites in `A`. -/
def onSupport (A : Finset I) (x : Word I p) : Prop :=
  ∀ i, x (some i) = if i ∈ A then x none else 0

instance (A : Finset I) (x : Word I p) : Decidable (onSupport p A x) := by
  unfold onSupport
  infer_instance

noncomputable def partialCat (A : Finset I) (x : Word I p) : ℂ :=
  if onSupport p A x then amplitude p else 0

omit [Fintype I] in
private theorem support_copy (A : Finset I) (i : I) (hi : i ∉ A) (x : Word I p) :
    onSupport p A ((copyEquiv p i).symm x) ↔ onSupport p (insert i A) x := by
  rw [onSupport, onSupport]
  have hroot : (copyEquiv p i).symm x none = x none := by
    simp [copyEquiv, QuditClifford.sumEquiv]
  simp only [hroot]
  apply forall_congr'
  intro j
  by_cases hj : j = i
  · subst j
    simp [copyEquiv, QuditClifford.sumEquiv, hi, sub_eq_zero]
  · simp [copyEquiv, QuditClifford.sumEquiv, hj, Function.update_of_ne]

theorem copy_partialCat (A : Finset I) (i : I) (hi : i ∉ A) :
    (copy p i).op *ᵥ partialCat p A = partialCat p (insert i A) := by
  rw [copy_op]
  have he : Qudit.permMatrix (copyEquiv p i) =
      FTQCLean.ReversibleArithmetic.forwardMatrix (copyEquiv p i) := by
    ext y x
    simp [Qudit.permMatrix_apply, FTQCLean.ReversibleArithmetic.forwardMatrix,
      Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.symm_apply_eq]
  rw [he]
  rw [FTQCLean.ReversibleArithmetic.forwardMatrix_mulVec]
  funext x
  exact ite_congr (propext (support_copy p A i hi x)) (fun _ => rfl) (fun _ => rfl)

/-- The fanout order is supplied as a list of physical leaf sites. -/
noncomputable def fanout : List I → UnitaryCircuit (geometry I) (System I p)
  | [] => UnitaryCircuit.id _ _
  | i :: js => (copy p i).comp (fanout js)

theorem fanout_gateCount (js : List I) : (fanout p js).gateCount = js.length := by
  induction js with
  | nil => rfl
  | cons i js ih =>
    rw [fanout, UnitaryCircuit.gateCount_comp, ih, copy, UnitaryCircuit.gateCount_gate]
    simp [Nat.add_comm]

theorem fanout_partialCat (js : List I) (A : Finset I)
    (hn : js.Nodup) (hA : ∀ j ∈ js, j ∉ A) :
    (fanout p js).op *ᵥ partialCat p A = partialCat p (A ∪ js.toFinset) := by
  induction js generalizing A with
  | nil => simp [fanout]
  | cons i js ih =>
    rw [fanout, UnitaryCircuit.op_comp, ← Matrix.mulVec_mulVec,
      copy_partialCat p A i (hA i (by simp))]
    have good : ∀ j ∈ js, j ∉ insert i A := by
      intro j hj hj'
      rcases Finset.mem_insert.mp hj' with rfl | h
      · exact (List.nodup_cons.mp hn).1 hj
      · exact hA j (List.mem_cons_of_mem _ hj) h
    rw [ih (insert i A) (List.nodup_cons.mp hn).2 good]
    congr 1
    ext j
    simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
    tauto

/-- The first Fourier gate acts only on the root; the leaves are idle. -/
noncomputable def seed : UnitaryCircuit (geometry I) (System I p) :=
  UnitaryCircuit.onsite (fun s => if s = none then weightedFourier p 1 else 1)
    fun s => by
      split
      · exact weightedFourier_unitary p 1
      · exact one_mem _

def zeroKet (x : Word I p) : ℂ := if x = 0 then 1 else 0

theorem seed_zero : (seed (I := I) p).op *ᵥ zeroKet p = partialCat p ∅ := by
  ext x
  rw [mulVec, dotProduct]
  simp only [zeroKet, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [seed, UnitaryCircuit.op_onsite, Matrix.piKronecker_apply, Fintype.prod_option]
  simp only [ite_true, weightedFourier_apply, Pi.zero_apply, mul_zero,
    AddChar.map_zero_eq_one, mul_one, Option.some_ne_none, ite_false, Matrix.one_apply]
  rw [Fintype.prod_boole]
  simp only [partialCat, onSupport, Finset.notMem_empty, ite_false, mul_ite, mul_one, mul_zero]
  rfl

/-- The normalized cat ket obtained by copying to every leaf once. -/
noncomputable def catKet : Word I p → ℂ := partialCat p Finset.univ

theorem seed_fanout_zero (js : List I) (hn : js.Nodup) (hall : ∀ i, i ∈ js) :
    ((seed p).comp (fanout p js)).op *ᵥ zeroKet p = catKet p := by
  rw [UnitaryCircuit.op_comp, ← Matrix.mulVec_mulVec, seed_zero,
    fanout_partialCat p js ∅ hn (fun _ _ => Finset.notMem_empty _), Finset.empty_union]
  have h : js.toFinset = Finset.univ := by ext i; simp [hall i]
  rw [h, catKet]

abbrev EmptySystem (I : Type) : Site I → Type := fun _ => PUnit

/-- One native basis preparation at each physical site. -/
abbrev blankLayer : Layer (geometry I) KrausGate (EmptySystem I) (System I p) :=
  Layer.ofOnsite fun _ => KrausFamily.prepare 0

theorem blankLayer_kraus (q : (blankLayer (I := I) p).Index)
    (x : Word I p) (u : Config (EmptySystem I)) :
    (blankLayer p).kraus KrausGate.ev q x u = zeroKet p x := by
  change (Layer.ofOnsite (Γ := geometry I) (G := KrausGate)
    (X := EmptySystem I) (Y := System I p) (fun _ => KrausFamily.prepare 0)).kraus
      KrausGate.ev q x u = _
  rw [Layer.kraus_ofOnsite, piKronecker_apply]
  have h (s : Site I) : (KrausFamily.prepare (0 : ZMod p)).op
      (q.2 ⟨s, by simp [blankLayer, Layer.ofOnsite]⟩) (x s) (u s) =
        if x s = 0 then 1 else 0 := by
    have hu : u s = PUnit.unit := Subsingleton.elim _ _
    change (Matrix.single (0 : ZMod p) (PUnit.unit : PUnit) (1 : ℂ)) (x s) (u s) = _
    simp [Matrix.single_apply, hu, eq_comm]
  rw [Finset.prod_congr rfl (fun s _ => h s), Fintype.prod_boole]
  exact ite_congr (propext funext_iff.symm) (fun _ => rfl) (fun _ => rfl)

/-- Full physical preparation, including the onsite blank layer. -/
noncomputable abbrev preparation (js : List I) :
    Circuit (geometry I) KrausGate (EmptySystem I) (System I p) :=
  (Circuit.ofLayer (blankLayer p)).comp ((seed p).comp (fanout p js)).toCircuit

theorem preparation_kraus (js : List I) (hn : js.Nodup) (hall : ∀ i, i ∈ js)
    (q : (preparation p js).Index) (x : Word I p) (u : Config (EmptySystem I)) :
    (preparation p js).kraus KrausGate.ev q x u = catKet p x := by
  have hf (ls : List I) : (fanout p ls).phase = 1 := by
    induction ls with
    | nil => rfl
    | cons i ls ih => simp [fanout, UnitaryCircuit.comp, copy, UnitaryCircuit.gate,
        UnitaryCircuit.ofLayer, ih]
  have hphase : ((seed p).comp (fanout p js)).phase = 1 := by
    simp [UnitaryCircuit.comp, seed, UnitaryCircuit.onsite, UnitaryCircuit.ofLayer, hf]
  change ((Circuit.ofLayer (blankLayer p)).comp ((seed p).comp (fanout p js)).toCircuit).kraus
    KrausGate.ev q x u = _
  rw [Circuit.kraus_comp, UnitaryCircuit.kraus_eq_smul_op, hphase, star_one,
    one_smul, Matrix.mul_apply]
  simp only [Circuit.kraus_ofLayer, blankLayer_kraus]
  exact congrFun (seed_fanout_zero p js hn hall) x

end FTQCLean.AharonovBenOr.Cat
