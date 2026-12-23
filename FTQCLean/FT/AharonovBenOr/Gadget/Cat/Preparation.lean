/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.LayerLocations
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.FourierSyndrome
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.Comparators
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.DeriveFintype
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Preparation of cat and parity ancillas

The repetition ancilla for qudits, repeated extraction from one cat, and the parity ancilla for
syndromes of the polynomial code.
-/

section

open Matrix ManyBody QuantumCircuit

namespace FTQCLean.AharonovBenOr.Cat

variable {I : Type} [Fintype I] [DecidableEq I]

variable (p : ℕ) [Fact p.Prime]

/-!
## Native preparation of the qudit repetition ancilla

The root of the fanout is `none`, and `some i` is the physical target
for leaf `i`. A Fourier seed followed by one ordered SUM per leaf
prepares the cat state used as the input to the parity ancilla.
-/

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

/-!
## The parity ancilla for polynomial-code syndrome extraction

The coordinate Fourier layer sends the normalized repetition cat to the
normalized uniform ket of the zero-sum code. A phase fault at a specified
cat output wire shifts the entire Fourier output onto one nonzero-sum
fiber. A complete computational read of this output is a destructive
diagnostic of that fault model.
-/

/-- Total coordinate sum, used as a classical parity readout. -/
def parity : Word I p →+ ZMod p where
  toFun x := ∑ s, x s
  map_zero' := Finset.sum_const_zero
  map_add' _ _ := Finset.sum_add_distrib

def parityCode : AddSubgroup (Word I p) := (parity p).ker

omit [DecidableEq I] in
@[simp] theorem mem_parityCode (x : Word I p) :
    x ∈ parityCode p ↔ parity p x = 0 := Iff.rfl

omit [DecidableEq I] in
private def parityFree : parityCode (I := I) p ≃ (I → ZMod p) where
  toFun x i := x.val (some i)
  invFun w := ⟨fun s => s.elim (-∑ i, w i) w, by simp [parity, Fintype.sum_option]⟩
  left_inv x := by
    apply Subtype.ext
    funext s
    cases s with
    | none =>
      have h : parity p x.val = 0 := x.prop
      let total := Finset.sum (M := ZMod p) Finset.univ (fun i : I => x.val (some i))
      have he : x.val none + total = 0 := by
        simpa only [parity, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
          Fintype.sum_option (M := ZMod p), total] using h
      change -total = x.val none
      exact (eq_neg_of_add_eq_zero_left he).symm
    | some i => rfl
  right_inv _ := rfl

omit [DecidableEq I] in
theorem parityCode_card :
    Nat.card (parityCode (I := I) p) = p ^ Fintype.card I := by
  classical
  rw [Nat.card_congr (parityFree (I := I) p), Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]

/-- The second physical Fourier layer, applied at every cat output wire. -/
noncomputable def parityFourier : UnitaryCircuit (geometry I) (System I p) :=
  UnitaryCircuit.onsite (fun _ => weightedFourier p 1) fun _ => weightedFourier_unitary p 1

theorem parityFourier_entry (x y : Word I p) :
    (parityFourier p).op y x =
      amplitude p ^ (Fintype.card I + 1) *
        QuditPauli.phaseChar p (∑ s, y s * x s) := by
  rw [parityFourier, UnitaryCircuit.op_onsite, piKronecker_apply]
  simp only [weightedFourier_apply, Units.val_one, one_mul, amplitude, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_option, AddChar.map_sum_eq_prod]

private def constant (a : ZMod p) : Word I p := fun _ => a

private theorem catSupport (x : Word I p) :
    onSupport p Finset.univ x ↔ x = constant p (x none) := by
  simp only [onSupport, Finset.mem_univ, ite_true]
  constructor
  · intro h
    funext s
    cases s with
    | none => rfl
    | some i => exact h i
  · intro h i
    exact congrFun h (some i)

/-- A phase at any cat output wire acts on a constant word by the same
character of its root value. The location remains explicit. -/
noncomputable def shiftedCat (s : Site I) (z : ZMod p) (x : Word I p) : ℂ :=
  QuditPauli.phaseChar p (z * x s) * catKet p x

private theorem shiftedCat_sum (s : Site I) (z : ZMod p) (x : Word I p) :
    shiftedCat p s z x =
      ∑ a : ZMod p, if x = constant p a then
        QuditPauli.phaseChar p (z * a) * amplitude p else 0 := by
  have cond (a : ZMod p) : x = constant p a ↔ x = constant p (x none) ∧ a = x none := by
    constructor
    · intro h
      have hx : x none = a := congrFun h none
      exact ⟨by rw [hx]; exact h, hx.symm⟩
    · rintro ⟨h, rfl⟩
      exact h
  by_cases hx : x = constant p (x none)
  · have hs : x s = x none := congrFun hx s
    have entry (a : ZMod p) : (x = constant p a) ↔ a = x none :=
      (cond a).trans (and_iff_right hx)
    simp only [shiftedCat, catKet, partialCat, catSupport, hs, entry,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · have he (a : ZMod p) : ¬ x = constant p a := fun h => hx ((cond a).mp h).1
    simp only [shiftedCat, catKet, partialCat, catSupport, ite_eq_right hx, mul_zero,
      ite_eq_right (he _), Finset.sum_const_zero]

private theorem amplitude_sq_mul :
    amplitude p ^ 2 * (p : ℂ) = 1 := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h : amplitude p ^ 2 = (p : ℂ)⁻¹ := by
    rw [amplitude, pow_two, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg p), Complex.ofReal_natCast]
  rw [h, inv_mul_cancel₀ hp]

/-- Exact amplitudes before any record selection. A phase of exponent
`z` at one physical cat output site makes the parity equal to `-z`. -/
theorem fourier_shiftedCat (s : Site I) (z : ZMod p) (y : Word I p) :
    ((parityFourier p).op *ᵥ shiftedCat p s z) y =
      if parity p y = -z then amplitude p ^ Fintype.card I else 0 := by
  classical
  rw [mulVec, dotProduct]
  simp only [shiftedCat_sum, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have entry (a : ZMod p) :
      (parityFourier p).op y (constant p a) *
        (QuditPauli.phaseChar p (z * a) * amplitude p) =
      (amplitude p ^ (Fintype.card I + 1) * amplitude p) *
        QuditPauli.phaseChar p (a * (parity p y + z)) := by
    rw [parityFourier_entry]
    have hsum : (Finset.sum (M := ZMod p) Finset.univ (fun s : Site I =>
        y s * constant p a s)) = parity p y * a := by
      exact (Finset.sum_mul (R := ZMod p) _ y a).symm
    rw [hsum]
    have hchar : QuditPauli.phaseChar p (parity p y * a) *
        QuditPauli.phaseChar p (z * a) = QuditPauli.phaseChar p (a * (parity p y + z)) := by
      rw [← AddChar.map_add_eq_mul, ← add_mul, mul_comm]
    rw [← hchar]
    ring
  simp only [entry, ← Finset.mul_sum]
  rw [AddChar.sum_mulShift _ (QuditPauli.isPrimitive_phaseChar p), ZMod.card]
  simp only [add_eq_zero_iff_eq_neg]
  split_ifs
  · rw [pow_succ, mul_assoc (amplitude p ^ Fintype.card I), ← pow_two,
      mul_assoc, amplitude_sq_mul, mul_one]
  · rw [Nat.cast_zero, mul_zero]

theorem shiftedCat_zero (s : Site I) : shiftedCat p s 0 = catKet p := by
  funext x
  simp [shiftedCat]

omit [DecidableEq I] in
private theorem parityAmplitude :
    syndromeAmplitude (parityCode (I := I) p) = amplitude p ^ Fintype.card I := by
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hs (n : ℕ) : Real.sqrt ((p : ℝ) ^ n) = (Real.sqrt p) ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hp _), ih, pow_succ]
  rw [syndromeAmplitude, parityCode_card, Nat.cast_pow, hs, amplitude,
    Complex.ofReal_inv, Complex.ofReal_pow, inv_pow]

/-- The exact target used by the existing coherent syndrome instrument. -/
theorem fourier_catKet :
    (parityFourier (I := I) p).op *ᵥ catKet p = syndromeTarget (parityCode p) := by
  funext y
  rw [← shiftedCat_zero p (none : Site I), fourier_shiftedCat, neg_zero]
  simp only [syndromeTarget, mem_parityCode, parityAmplitude]

/-- The physical zero-sum ancilla preparation before the ancilla is used. -/
noncomputable abbrev parityPreparation (js : List I) :
    Circuit (geometry I) KrausGate (EmptySystem I) (System I p) :=
  (preparation p js).comp (parityFourier p).toCircuit

theorem parityFourier_kraus (q : (parityFourier (I := I) p).toCircuit.Index) :
    (parityFourier p).toCircuit.kraus KrausGate.ev q = (parityFourier p).op := by
  rw [UnitaryCircuit.kraus_eq_smul_op]
  change star (1 : ℂ) • _ = _
  rw [star_one, one_smul]

theorem parityPreparation_kraus (js : List I) (hn : js.Nodup) (hall : ∀ i, i ∈ js)
    (q : (parityPreparation p js).Index) (x : Word I p) (u : Config (EmptySystem I)) :
    (parityPreparation p js).kraus KrausGate.ev q x u = syndromeTarget (parityCode p) x := by
  rw [Circuit.kraus_comp, parityFourier_kraus, Matrix.mul_apply]
  simp only [preparation_kraus p js hn hall]
  exact congrFun (fourier_catKet (I := I) p) x

end FTQCLean.AharonovBenOr.Cat

end

/-!
## A physical parity ancilla diagnostic and its polynomial row

A complete read of the Fourier output detects a phase on a specified
cat output site. This diagnostic consumes the tested ancilla. The
unread ancilla is available for an ideal polynomial parity row; that
row is interpreted using the existing zero-evaluation polynomial fiber.
-/

section

open Matrix ManyBody QuantumCircuit Polynomial

namespace FTQCLean.AharonovBenOr.Cat

variable {I : Type} [Fintype I] [DecidableEq I]

variable (p : ℕ) [Fact p.Prime]

private noncomputable def localPhase (s : Site I) (z : ZMod p) (j : Site I) (a : ZMod p) : ℂ :=
  QuditPauli.phaseChar p ((if j = s then z else 0) * a)

/-- An inserted phase at the specified cut, with identity on other wires. -/
noncomputable abbrev phaseLayer (s : Site I) (z : ZMod p) :
    Layer (geometry I) KrausGate (System I p) (System I p) :=
  Layer.ofOnsite fun j => KrausFamily.single (Matrix.diagonal (localPhase p s z j))

theorem phaseLayer_kraus (s : Site I) (z : ZMod p) (q : (phaseLayer p s z).Index) :
    (phaseLayer p s z).kraus KrausGate.ev q =
      Matrix.diagonal fun x : Word I p => QuditPauli.phaseChar p (z * x s) := by
  rw [Layer.kraus_ofOnsite]
  change (piKronecker fun j => Matrix.diagonal (localPhase p s z j)) = _
  rw [Matrix.piKronecker_diagonal]
  apply congrArg Matrix.diagonal
  funext x
  rw [Finset.prod_eq_single s]
  · simp [localPhase]
  · intro j _ hj
    simp [localPhase, hj]
  · exact fun h => (h (Finset.mem_univ _)).elim

noncomputable abbrev withPhase (js : List I) (s : Site I) (z : ZMod p) :
    Circuit (geometry I) KrausGate (EmptySystem I) (System I p) :=
  (preparation p js).comp (Circuit.ofLayer (phaseLayer p s z))

theorem withPhase_kraus (js : List I) (hn : js.Nodup) (hall : ∀ i, i ∈ js)
    (s : Site I) (z : ZMod p) (q : (withPhase p js s z).Index) (x : Word I p)
    (u : Config (EmptySystem I)) :
    (withPhase p js s z).kraus KrausGate.ev q x u = shiftedCat p s z x := by
  rw [Circuit.kraus_comp, Circuit.kraus_ofLayer, phaseLayer_kraus, Matrix.diagonal_mul,
    preparation_kraus p js hn hall, shiftedCat]

/-- Native basis readout on every site. Its output is the raw branch record. -/
abbrev probeLayer : Layer (geometry I) KrausGate (System I p) (EmptySystem I) :=
  Layer.ofOnsite fun _ => KrausFamily.discard (ZMod p)

def rawWord (q : (probeLayer (I := I) p).Index) : Word I p :=
  fun s => q.2 ⟨s, by simp [Layer.ofOnsite]⟩

theorem probeLayer_kraus (q : (probeLayer (I := I) p).Index)
    (u : Config (EmptySystem I)) (x : Word I p) :
    (probeLayer p).kraus KrausGate.ev q u x = if x = rawWord p q then 1 else 0 := by
  rw [Layer.kraus_ofOnsite, Matrix.piKronecker_apply]
  have entry (s : Site I) : (KrausFamily.discard (ZMod p)).op
      (q.2 ⟨s, by simp [Layer.ofOnsite]⟩) (u s) (x s) =
        if x s = rawWord p q s then 1 else 0 := by
    have hu : u s = PUnit.unit := Subsingleton.elim _ _
    change (Matrix.single (PUnit.unit : PUnit) (rawWord p q s) (1 : ℂ)) (u s) (x s) = _
    rw [hu, Matrix.single_apply]
    simp only [true_and]
    exact ite_congr (propext eq_comm) (fun _ => rfl) (fun _ => rfl)
  rw [Finset.prod_congr rfl (fun s _ => entry s), Fintype.prod_boole]
  exact ite_congr (propext funext_iff.symm) (fun _ => rfl) (fun _ => rfl)

noncomputable abbrev fourierWithPhase (js : List I) (s : Site I) (z : ZMod p) :
    Circuit (geometry I) KrausGate (EmptySystem I) (System I p) :=
  (withPhase p js s z).comp (parityFourier p).toCircuit

theorem fourierWithPhase_kraus (js : List I) (hn : js.Nodup) (hall : ∀ i, i ∈ js)
    (s : Site I) (z : ZMod p) (q : (fourierWithPhase p js s z).Index)
    (x : Word I p) (u : Config (EmptySystem I)) :
    (fourierWithPhase p js s z).kraus KrausGate.ev q x u =
      ((parityFourier p).op *ᵥ shiftedCat p s z) x := by
  rw [Circuit.kraus_comp, parityFourier_kraus, Matrix.mul_apply]
  simp only [withPhase_kraus p js hn hall]
  rfl

/-- The destructive diagnostic with an explicit single location for the
inserted phase. Exponent zero is the identity at that cut. -/
noncomputable abbrev diagnostic (js : List I) (s : Site I) (z : ZMod p) :
    Circuit (geometry I) KrausGate (EmptySystem I) (EmptySystem I) :=
  (fourierWithPhase p js s z).comp (Circuit.ofLayer (probeLayer p))

noncomputable def record (js : List I) (s : Site I) (z : ZMod p)
    (q : (diagnostic p js s z).Index) : Word I p :=
  rawWord p (((fourierWithPhase p js s z).compIndexEquiv (Circuit.ofLayer (probeLayer p)) q).2.1)

private def onsiteBranch {X Y : Site I → Type} [∀ i, Fintype (Y i)]
    (g : ∀ i, KrausFamily (X i) (Y i)) (outcome : ∀ i, (g i).Index) :
    (Layer.ofOnsite (Γ := geometry I) (G := KrausGate) g).Index :=
  ⟨fun c => (Finset.notMem_empty _ c.property).elim, fun j => outcome j.val⟩

/-- Choose the unique preparation indices and a specified physical raw word. -/
noncomputable def diagnosticIndex (js : List I) (s : Site I) (z : ZMod p) (r : Word I p) :
    (diagnostic p js s z).Index :=
  let blank := Circuit.ofLayer (blankLayer (I := I) p)
  let fan := ((seed p).comp (fanout p js)).toCircuit
  let first := (blank.compIndexEquiv fan).symm
    ⟨⟨onsiteBranch (fun _ => KrausFamily.prepare (0 : ZMod p)) (fun _ => ()), ()⟩, default⟩
  let insertPhase := Circuit.ofLayer (phaseLayer p s z)
  let second := ((preparation p js).compIndexEquiv insertPhase).symm
    ⟨first, ⟨onsiteBranch (fun j => KrausFamily.single (Matrix.diagonal (localPhase p s z j)))
      (fun _ => ()), ()⟩⟩
  let third := ((withPhase p js s z).compIndexEquiv (parityFourier p).toCircuit).symm
    ⟨second, default⟩
  ((fourierWithPhase p js s z).compIndexEquiv (Circuit.ofLayer (probeLayer p))).symm
    ⟨third, ⟨onsiteBranch (fun _ => KrausFamily.discard (ZMod p)) r, ()⟩⟩

/-- Each actual raw branch has its unnormalized physical amplitude. -/
theorem diagnostic_kraus (js : List I) (hn : js.Nodup) (hall : ∀ i, i ∈ js)
    (s : Site I) (z : ZMod p) (q : (diagnostic p js s z).Index)
    (u v : Config (EmptySystem I)) :
    (diagnostic p js s z).kraus KrausGate.ev q u v =
      if parity p (record p js s z q) = -z then amplitude p ^ Fintype.card I else 0 := by
  rw [Circuit.kraus_comp, Matrix.mul_apply]
  simp only [Circuit.kraus_ofLayer, probeLayer_kraus, ite_mul, zero_mul, one_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, fourierWithPhase_kraus p js hn hall]
  exact fourier_shiftedCat p s z (record p js s z q)

/-- Every prescribed raw word has a branch with the stated exact amplitude,
including zero-amplitude branches. -/
theorem diagnosticIndex_kraus (js : List I) (hn : js.Nodup) (hall : ∀ i, i ∈ js)
    (s : Site I) (z : ZMod p) (r : Word I p) (u v : Config (EmptySystem I)) :
    (diagnostic p js s z).kraus KrausGate.ev (diagnosticIndex p js s z r) u v =
      if parity p r = -z then amplitude p ^ Fintype.card I else 0 := by
  rw [diagnostic_kraus p js hn hall]
  have hr : record p js s z (diagnosticIndex p js s z r) = r := by
    simp only [record, diagnosticIndex, Equiv.apply_symm_apply]
    rfl
  rw [hr]

theorem reject_nonzero_phase (js : List I) (hn : js.Nodup) (hall : ∀ i, i ∈ js)
    (s : Site I) {z : ZMod p} (hz : z ≠ 0) (q : (diagnostic p js s z).Index)
    (h : parity p (record p js s z q) = 0) :
    (diagnostic p js s z).kraus KrausGate.ev q = 0 := by
  ext u v
  simp [diagnostic_kraus p js hn hall, h, hz, eq_comm]

/-- Weights for the row that reads the polynomial's evaluation at zero. -/
noncomputable def weightedWord (α : Site I → ZMod p) (w : Word I p) : Word I p :=
  fun s => zeroWeight α s * w s

/-- A word in the zero-label polynomial fiber has zero weighted parity.
The degree restriction states when the interpolation row is valid. -/
theorem parity_weighted_zeroLabel (α : Site I → ZMod p) (hα : Function.Injective α)
    (h₀ : ∀ s, α s ≠ 0) {d : ℕ} (hd : d < Fintype.card (Site I))
    (w : Word I p) (hw : w ∈ zeroLabelCode α h₀ d) :
    weightedWord p α w ∈ parityCode p := by
  obtain ⟨f, hf, hz, he⟩ := (mem_zeroLabelCode α h₀).mp hw
  have hf' : f.degree < Fintype.card (Site I) :=
    lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast hf.trans_lt hd)
  rw [mem_parityCode]
  change ∑ s, zeroWeight α s * w s = 0
  simp_rw [← he]
  rw [sum_zeroWeight_eval α hα f hf', hz]

/-- The record of the existing SUM instrument using this prepared parity
target reports the zero-label row without learning the word in its fiber. -/
theorem zeroLabel_record_amplitude (α : Site I → ZMod p) (hα : Function.Injective α)
    (h₀ : ∀ s, α s ≠ 0) {d : ℕ} (hd : d < Fintype.card (Site I))
    (u w r : Word I p) (hw : w ∈ zeroLabelCode α h₀ d) :
    syndromeBranch (weightedWord p α) (parityCode p) r u w =
      if u = w then syndromeTarget (parityCode p) r else 0 := by
  rw [syndromeBranch_apply]
  by_cases h : u = w
  · subst u
    have hp := parity_weighted_zeroLabel p α hα h₀ hd w hw
    simp only [ite_true, syndromeTarget, mem_parityCode, map_sub,
      (mem_parityCode p _).mp hp, sub_zero]
  · simp only [ite_eq_right h]

end FTQCLean.AharonovBenOr.Cat

end

namespace FTQCLean.AharonovBenOr.CatLocalCheckCopies.Paper

open SplitX

variable {n m : ℕ}

/-!
## One cat, all repeated targets, and separate check outputs

This is the binary construction in quant-ph/9906129 §4.6. Zero-based
even edges come first. At each edge the same controls visit all m targets.
A primitive event may carry several flips on its own ports. Basis
histories describe X propagation and retain the full comparison tape.
-/

abbrev Site (n : ℕ) := Fin (n + 1)

abbrev Cell (n m : ℕ) := Fin m × Fin n

def edges (n : ℕ) : List (Fin n) :=
  ((List.finRange n).filter fun e => e.val % 2 == 0) ++
  ((List.finRange n).filter fun e => !(e.val % 2 == 0))

theorem edges_perm (n : ℕ) : (edges n).Perm (List.finRange n) :=
  List.filter_append_perm _ _

theorem mem_edges (e : Fin n) : e ∈ edges n :=
  (edges_perm n).mem_iff.mpr (List.mem_finRange e)

def order (n m : ℕ) : List (Cell n m) :=
  (edges n).flatMap fun e => (List.finRange m).map (·, e)

theorem mem_order (c : Cell n m) : c ∈ order n m :=
  List.mem_flatMap.mpr ⟨c.2, mem_edges _, List.mem_map.mpr ⟨c.1, List.mem_finRange _, rfl⟩⟩

theorem nodup_order (n m : ℕ) : (order n m).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun _ _ => ?_, ?_⟩
  · exact (List.nodup_finRange _).map (fun _ _ h => congrArg Prod.fst h)
  · apply ((edges_perm n).nodup_iff.mpr (List.nodup_finRange n)).imp
    intro a b hab z ha hb
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, _, he⟩ := List.mem_map.mp hb
    exact hab (congrArg Prod.snd he).symm

/-- Two individual pre-comparison waits, a scratch birth, the six
native gates, and a fresh output and Toffoli for the private conjunction. -/
inductive Pin
  | leftWait | rightWait | scratch
  | first | leftBefore | rightBefore | second | leftAfter | rightAfter
  | blank | conjunct
  deriving DecidableEq, Fintype

abbrev Test (n m : ℕ) := Fin m ⊕ Cell n m × Pin

def zero : Wires := ⟨false, false, false⟩

/-- Only marked gates can receive a nonzero packet. Fields outside a
gate's physical footprint are ignored. -/
def packet {A : Type} [DecidableEq A] (F : Finset A) (p : A → Wires) (a : A) :=
  if a ∈ F then p a else zero

structure Bank (n m : ℕ) where
  cat : Site n → Bool
  tape : Cell n m → Bool

abbrev Hardware (n m : ℕ) := Test n m → Wires

def gates (d : Hardware n m) (c : Cell n m) : NativeX :=
  ⟨d (.inr (c, .first)), (d (.inr (c, .leftBefore))).left,
    (d (.inr (c, .rightBefore))).right, d (.inr (c, .second)),
    (d (.inr (c, .leftAfter))).left, (d (.inr (c, .rightAfter))).right⟩

def sample (d : Hardware n m) (s : Bank n m) (c : Cell n m) : Bank n m :=
  let v := (gates d c).eval
    ⟨s.cat c.2.castSucc ^^ (d (.inr (c, .leftWait))).left,
      s.cat c.2.succ ^^ (d (.inr (c, .rightWait))).right,
      (d (.inr (c, .scratch))).tape⟩
  ⟨fun i => if i = c.2.castSucc then v.left else if i = c.2.succ then v.right else s.cat i,
    fun a => if a = c then v.tape else s.tape a⟩

def scan (d : Hardware n m) (x : Site n → Bool) : Bank n m :=
  (order n m).foldl (sample d) ⟨x, fun _ => false⟩

/-- Retain the target of each new Toffoli as the next running conjunction.
Neither control is used again, so their post-gate shifts cannot affect it. -/
def checkStep (d : Hardware n m) (s : Bank n m) (j : Fin m) (b : Bool) (e : Fin n) :=
  toffoliTarget b (s.tape (j, e)) (d (.inr ((j, e), .blank))).tape ^^
    (d (.inr ((j, e), .conjunct))).tape

def flag (d : Hardware n m) (x : Site n → Bool) (j : Fin m) : Bool :=
  (edges n).foldl (checkStep d (scan d x) j) (!(d (.inl j)).tape)

theorem quiet_sample {d : Hardware n m} (s : Bank n m) (c : Cell n m)
    (h : ∀ a, d (.inr (c, a)) = zero) :
    sample d s c =
      ⟨s.cat, fun a => if a = c then
        compareTarget (s.cat c.2.castSucc) (s.cat c.2.succ) false else s.tape a⟩ := by
  have he (l r : Bool) :
      NativeX.eval ⟨zero, false, false, zero, false, false⟩ ⟨l, r, false⟩ =
        ⟨l, r, compareTarget l r false⟩ := by
    cases l <;> cases r <;> rfl
  simp only [sample, gates, h, zero, Bool.xor_false]
  unfold zero at he
  rw [he]
  congr 1
  funext i
  split
  · rename_i h
    rw [h]
  · split
    · rename_i h
      rw [h]
    · rfl

theorem quiet_block {d : Hardware n m} (s : Bank n m) (l : List (Cell n m))
    (h : ∀ c ∈ l, ∀ a, d (.inr (c, a)) = zero) :
    (l.foldl (sample d) s).cat = s.cat ∧ ∀ c : Cell n m,
      (l.foldl (sample d) s).tape c =
        if c ∈ l then compareTarget (s.cat c.2.castSucc) (s.cat c.2.succ) false
        else s.tape c := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, quiet_sample s a (h a (List.mem_cons_self ..))]
    have ih' := fun t => ih t (fun c hc => h c (List.mem_cons_of_mem _ hc))
    refine ⟨(ih' _).1, fun c => ?_⟩
    rw [(ih' _).2]
    simp only [List.mem_cons]
    by_cases hc : c = a
    · subst c
      simp
    · simp [hc]

theorem quiet_scan {d : Hardware n m} (x : Site n → Bool) (h : ∀ a, d a = zero) :
    (scan d x).cat = x ∧ ∀ c : Cell n m, (scan d x).tape c =
      compareTarget (x c.2.castSucc) (x c.2.succ) false := by
  let r := quiet_block (d := d) ⟨x, fun _ => false⟩ (order n m) (fun _ _ _ => h _)
  exact ⟨r.1, fun c => (r.2 c).trans (ite_eq_left (mem_order c))⟩

theorem all_equal (x : Site n → Bool) :
    (edges n).all (fun e => compareTarget (x e.castSucc) (x e.succ) false) = true ↔
      ∀ i, x i = x 0 := by
  rw [List.all_eq_true]
  constructor
  · intro h i
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have he : x i.castSucc = x i.succ := by
        simpa [compareTarget_eq] using h i (mem_edges i)
      exact he.symm.trans ih
  · intro h i _
    simp [compareTarget_eq, h i.castSucc, h i.succ]

theorem quiet_conjunction {d : Hardware n m} (x : Site n → Bool) (j : Fin m)
    (hj : d (.inl j) = zero) (hb : ∀ e, d (.inr ((j, e), .blank)) = zero)
    (hc : ∀ e, d (.inr ((j, e), .conjunct)) = zero) :
    flag d x j = true ↔ ∀ e, (scan d x).tape (j, e) = true := by
  have aux (l : List (Fin n)) (b : Bool) :
      l.foldl (checkStep d (scan d x) j) b =
        (b && l.all fun e => (scan d x).tape (j, e)) := by
    induction l generalizing b with
    | nil => simp
    | cons e l ih =>
      simp only [List.foldl_cons, ih, checkStep, hb, hc, zero, toffoliTarget,
        List.all_cons, Bool.false_xor, Bool.xor_false, Bool.and_assoc]
  unfold flag
  rw [aux, hj]
  simp [zero, List.all_eq_true, mem_edges]

theorem quiet_flag {d : Hardware n m} (x : Site n → Bool) (j : Fin m)
    (h : ∀ a, d a = zero) :
    flag d x j = true ↔ ∀ i, x i = x 0 := by
  rw [quiet_conjunction _ _ (h _) (fun _ => h _) (fun _ => h _), ← all_equal x]
  simp [List.all_eq_true, mem_edges, (quiet_scan x h).2]

/-- Only a comparator using this very cat site can change its bit. -/
theorem scan_outside {d : Hardware n m} (x : Site n → Bool) (i : Site n)
    (h : ∀ c : Cell n m, i = c.2.castSucc ∨ i = c.2.succ →
      ∀ a, d (.inr (c, a)) = zero) : (scan d x).cat i = x i := by
  have aux (s : Bank n m) (l : List (Cell n m)) : (l.foldl (sample d) s).cat i = s.cat i := by
    induction l generalizing s with
    | nil => rfl
    | cons a l ih =>
      rw [List.foldl_cons, ih]
      by_cases ha : i = a.2.castSucc ∨ i = a.2.succ
      · rw [quiet_sample s a (h a ha)]
      · simp [sample, not_or.mp ha |>.1, not_or.mp ha |>.2]
  exact aux _ _

/-!
## The prepared input invariant and private enable bits

A seed and a serial CNOT fanout precede all the comparisons on the same
register. The two branches of the Hadamard carry separate basis labels.
At most one fault in the entire apparatus suffices for the support
implication below, including a faulty fanout control which persists.
-/

section

open Finset

abbrev Fan (n : ℕ) := Fin n × Bool

/-- At each target, allocate a blank, apply CNOT with the current
control, then apply the packet on the two ports. -/
def fanStep (d : Fan n → Wires) (s : Bool × (Fin n → Bool)) (i : Fin n) :=
  (s.1 ^^ (d (i, true)).left, fun j =>
    if j = i then ((d (i, false)).right ^^ s.1 ^^ (d (i, true)).right) else s.2 j)

def fan (d : Fan n → Wires) (b : Bool) : Bool × (Fin n → Bool) :=
  (List.finRange n).foldl (fanStep d) (b, fun _ => false)

theorem fan_quiet {d : Fan n → Wires} (b : Bool) (h : ∀ a, d a = zero) :
    fan d b = (b, fun _ => b) := by
  have aux (l : List (Fin n)) (x : Fin n → Bool) :
      l.foldl (fanStep d) (b, x) = (b, fun j => if j ∈ l then b else x j) := by
    induction l generalizing x with
    | nil => simp
    | cons i l ih =>
      simp only [List.foldl_cons, fanStep, h, zero, Bool.xor_false, Bool.false_xor, ih]
      congr 1
      funext j
      by_cases hj : j = i <;> simp [hj]
  simp [fan, aux]

abbrev Prep (n : ℕ) := Unit ⊕ Fan n

abbrev Copies (n : ℕ) := Fin 3 × Fan (n + 1)

abbrev Ballot (n : ℕ) := Site n × Fin 4

abbrev Voting (n : ℕ) := Copies n ⊕ Ballot n

/-- One physical fault alphabet. The last two stages are optional
extra error containment before the data couplings. -/
abbrev Gate (n m : ℕ) := Prep n ⊕ Test n m ⊕ Voting n ⊕ Site n

set_option synthInstance.maxSize 512 in
instance gateDecEq : DecidableEq (Gate n m) := inferInstance

set_option synthInstance.maxSize 512 in
instance gateFintype : Fintype (Gate n m) := inferInstance

abbrev Device (n m : ℕ) := Gate n m → Wires

/-- The basis label b follows the seed Hadamard. An X fault on that
output changes the label seen by the first CNOT. -/
def prepare (d : Device n m) (b : Bool) : Site n → Bool :=
  let v := fan (fun a => d (.inl (.inr a))) (b ^^ (d (.inl (.inl ()))).left)
  Fin.cases v.1 v.2

theorem prepare_quiet {d : Device n m} (b : Bool) (h : ∀ a, d (.inl a) = zero) :
    prepare d b = fun _ => b := by
  unfold prepare
  rw [fan_quiet _ (fun a => h (.inr a)), h]
  funext i
  refine Fin.cases ?_ (fun _ => ?_) i <;> simp [zero]

def tests (d : Device n m) : Hardware n m :=
  fun a => d (.inr (.inl a))

def cat (d : Device n m) (b : Bool) := (scan (tests d) (prepare d b)).cat

def raw (d : Device n m) (b : Bool) := flag (tests d) (prepare d b)

theorem raw_quiet {d : Device n m} (b : Bool) (j : Fin m)
    (hp : ∀ a, d (.inl a) = zero) (ht : ∀ a, tests d a = zero) :
    raw d b j = true :=
  (quiet_flag _ _ ht).mpr (by rw [prepare_quiet b hp]; intro; rfl)

theorem cat_quiet {d : Device n m} (b : Bool)
    (hp : ∀ a, d (.inl a) = zero) (ht : ∀ a, tests d a = zero) :
    cat d b = fun _ => b :=
  (quiet_scan _ ht).1.trans (prepare_quiet b hp)

/-- Influence on the surviving cat controls after preparation. One
faulty Toffoli can affect both endpoints at once. -/
def incident : Gate n m → Finset (Site n)
  | .inr (.inl (.inr (c, _))) => {c.2.castSucc, c.2.succ}
  | _ => ∅

def touched (F : Finset (Gate n m)) : Finset (Site n) := F.biUnion incident

theorem touched_card (F : Finset (Gate n m)) : (touched F).card ≤ F.card * 2 := by
  calc
    _ ≤ ∑ a ∈ F, (incident a).card := card_biUnion_le
    _ ≤ ∑ _ ∈ F, 2 := by
      refine sum_le_sum (fun a _ => ?_)
      rcases a with a | ((j | ⟨c, pin⟩) | a)
      · simp [incident]
      · simp [incident]
      · exact le_trans (card_insert_le _ _) (by simp)
      · simp [incident]
    _ = _ := by simp

theorem cat_untouched (F : Finset (Gate n m)) (p : Device n m) (b : Bool)
    (i : Site n) (hi : i ∉ touched F) :
    cat (packet F p) b i = prepare (packet F p) b i := by
  refine scan_outside _ _ (fun c h a => ?_)
  have ha : (Sum.inr (.inl (.inr (c, a))) : Gate n m) ∉ F := by
    intro hm
    exact hi (mem_biUnion.mpr ⟨_, hm, by simpa [incident] using h⟩)
  simp [tests, packet, ha]

/-- Every enabled lane sees a common value away from the charged sites.
There is no premise that the controls are already constant, and no
conclusion that all private flags agree. -/
theorem enabled_support (F : Finset (Gate n m)) (p : Device n m) (b : Bool)
    (hF : F.card ≤ 1) :
    ∃ z, ∀ j, raw (packet F p) b j = true →
      ∀ i ∉ touched F, cat (packet F p) b i = z := by
  by_cases hp : ∀ a : Prep n, Sum.inl a ∉ F
  · have hq : ∀ a, packet F p (.inl a) = zero := fun a => by simp [packet, hp a]
    refine ⟨b, fun _ _ i hi => ?_⟩
    rw [cat_untouched _ _ _ i hi, prepare_quiet _ hq]
  · obtain ⟨a, ha⟩ := not_forall.mp hp
    have hm := Classical.not_not.mp ha
    have ht (x : Test n m) : tests (packet F p) x = zero := by
      have hx : Sum.inr (.inl x) ∉ F := by
        intro h
        cases card_le_one_iff.mp hF hm h
      simp [tests, packet, hx]
    refine ⟨prepare (packet F p) b 0, fun j hj i hi => ?_⟩
    rw [cat_untouched _ _ _ i hi]
    exact (quiet_flag _ j ht).mp hj i

end

end FTQCLean.AharonovBenOr.CatLocalCheckCopies.Paper
