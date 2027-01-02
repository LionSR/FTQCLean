/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AlgorithmicFT.Decoder.StabRecord

/-!
# Labelled stabilizer circuits: Pauli-frame propagation and deterministic parities

A non-adaptive stabilizer circuit with Pauli faults (`AFT.FOp`) records its measurement outcomes as
a vector indexed by `Fin (nMeas C)`. To compare such a record with a structured record model
(Zhou et al., arXiv:2406.17653v2, SI §"Logical Qubit Initialization and Frame Variables") we attach
a label to every measurement (`AFT.LOp`) and read the record through the labels.

## Main results

* `AFT.LOp.push_flipVec_add_faultFlip`: **forward Pauli-frame propagation.** The record flips of
  a Pauli operator `E` inserted before the circuit together with the flips of the faults `e`,
  read through the labels, are computed by propagating the symplectic vector of `E` forward
  through the circuit (`AFT.LOp.lflip`): a measurement of `P` is flipped by the symplectic form of
  the current frame with `P`.
* `AFT.LOp.lpar_dotProduct_eq_of_fwd`: **deterministic parities** (the stabilizer-formalism
  detectors of Gottesman, Section 6.2.3, in the form used by Gidney's Stim). If a Pauli operator
  `R` with `(-1)^a R` in the input stabilizer is carried forward through the circuit, multiplied by
  the measured operators of the labels in the parity `c`, commutes with every measured operator it
  meets and ends at the identity, then the parity `c` of every record of positive probability of the
  fault-free circuit is `a`.
* `AFT.LOp.probR_zero_add_flipVec_of_mem`, `AFT.FOp.StabLaw.exists_frame_eq_flipVec`: an element of
  the input stabilizer is a frame operator: its record flips are a frame flip of the affine record
  model.
* `AFT.LOp.zeroStab`, `AFT.LOp.isStabState_zeroStab`: the computational-basis state `|0…0⟩`.
-/

open Matrix Pauli

namespace AFT

/-- An operation of a labelled non-adaptive stabilizer circuit: a Clifford gate, the measurement
of a Pauli operator carrying a label, or a fault location. -/
inductive LOp (ι Mech Lbl : Type*) where
  /-- An elementary Clifford gate. -/
  | gate (g : CliffordGate ι)
  /-- The measurement of the Pauli operator `P`, labelled `ℓ`. -/
  | meas (ℓ : Lbl) (P : Pauli ι)
  /-- The Pauli operator `E`, applied when the mechanism `μ` fires. -/
  | fault (μ : Mech) (E : Pauli ι)

namespace LOp

variable {ι Mech Lbl : Type*}

/-- Forgetting the label. -/
def erase : LOp ι Mech Lbl → FOp ι Mech
  | gate g => .gate g
  | meas _ P => .meas P
  | fault μ E => .fault μ E

/-- The unlabelled circuit. -/
abbrev circ (ops : List (LOp ι Mech Lbl)) : List (FOp ι Mech) :=
  ops.map erase

/-- The labels of the measurements of a labelled circuit. -/
def lbls : List (LOp ι Mech Lbl) → List Lbl
  | [] => []
  | gate _ :: ops => lbls ops
  | meas ℓ _ :: ops => ℓ :: lbls ops
  | fault _ _ :: ops => lbls ops

theorem lbls_append (A B : List (LOp ι Mech Lbl)) : lbls (A ++ B) = lbls A ++ lbls B := by
  induction A with
  | nil => rfl
  | cons op A ih => cases op <;> simp [lbls, ih]

/-- The parity of the record selected by a parity `c` of the labels. -/
def lpar (c : Lbl → F2) : (ops : List (LOp ι Mech Lbl)) → Fin (FOp.nMeas (circ ops)) → F2
  | [] => 0
  | gate _ :: ops => lpar c ops
  | meas ℓ _ :: ops => Fin.cons (c ℓ) (lpar c ops)
  | fault _ _ :: ops => lpar c ops

variable [DecidableEq Lbl]

/-- The record read through the labels: the sum of the outcomes carrying each label. -/
def push : (ops : List (LOp ι Mech Lbl)) → (Fin (FOp.nMeas (circ ops)) → F2) → Lbl → F2
  | [], _ => 0
  | gate _ :: ops, u => push ops u
  | meas ℓ _ :: ops, u =>
    let u' : Fin (FOp.nMeas (circ ops) + 1) → F2 := u
    Pi.single ℓ (u' 0) + push ops (Fin.tail u')
  | fault _ _ :: ops, u => push ops u

theorem push_add (ops : List (LOp ι Mech Lbl)) (u u' : Fin (FOp.nMeas (circ ops)) → F2) :
    push ops (u + u') = push ops u + push ops u' := by
  induction ops with
  | nil => simp [push]
  | cons op ops ih =>
    cases op with
    | gate g => exact ih u u'
    | fault μ E => exact ih u u'
    | meas ℓ P =>
      let v : Fin (FOp.nMeas (circ ops) + 1) → F2 := u
      let v' : Fin (FOp.nMeas (circ ops) + 1) → F2 := u'
      change Pi.single ℓ ((v + v') 0) + push ops (Fin.tail (v + v')) =
        (Pi.single ℓ (v 0) + push ops (Fin.tail v)) +
          (Pi.single ℓ (v' 0) + push ops (Fin.tail v'))
      rw [show Fin.tail (v + v') = Fin.tail v + Fin.tail v' from rfl, ih, Pi.add_apply,
        Pi.single_add]
      abel

theorem push_smul (ops : List (LOp ι Mech Lbl)) (a : F2) (u : Fin (FOp.nMeas (circ ops)) → F2) :
    push ops (a • u) = a • push ops u := by
  induction ops with
  | nil => simp [push]
  | cons op ops ih =>
    cases op with
    | gate g => exact ih u
    | fault μ E => exact ih u
    | meas ℓ P =>
      let v : Fin (FOp.nMeas (circ ops) + 1) → F2 := u
      change Pi.single ℓ ((a • v) 0) + push ops (Fin.tail (a • v)) =
        a • (Pi.single ℓ (v 0) + push ops (Fin.tail v))
      rw [show Fin.tail (a • v) = a • Fin.tail v from rfl, ih, Pi.smul_apply, smul_add,
        Pi.single_smul']

variable [Fintype Lbl]

/-- Reading a parity of the labels on the record. -/
theorem lpar_dotProduct (c : Lbl → F2) (ops : List (LOp ι Mech Lbl))
    (u : Fin (FOp.nMeas (circ ops)) → F2) : lpar c ops ⬝ᵥ u = c ⬝ᵥ push ops u := by
  induction ops with
  | nil =>
    change ∑ i : Fin 0, _ = c ⬝ᵥ 0
    simp
  | cons op ops ih =>
    cases op with
    | gate g => exact ih u
    | fault μ E => exact ih u
    | meas ℓ P =>
      let v : Fin (FOp.nMeas (circ ops) + 1) → F2 := u
      change (Fin.cons (c ℓ) (lpar c ops) : Fin (FOp.nMeas (circ ops) + 1) → F2) ⬝ᵥ v =
        c ⬝ᵥ (Pi.single ℓ (v 0) + push ops (Fin.tail v))
      rw [dotProduct, Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
      rw [dotProduct_add, dotProduct_single, ← ih]
      rfl

/-- The matrix whose rows are the parities `D d` of the labels, read on the record. -/
def lmat {Det : Type*} (ops : List (LOp ι Mech Lbl)) (D : Det → Lbl → F2) :
    Matrix Det (Fin (FOp.nMeas (circ ops))) F2 :=
  Matrix.of fun d => lpar (D d) ops

theorem lmat_mulVec {Det : Type*} (ops : List (LOp ι Mech Lbl)) (D : Det → Lbl → F2)
    (u : Fin (FOp.nMeas (circ ops)) → F2) (d : Det) :
    (lmat ops D *ᵥ u) d = D d ⬝ᵥ push ops u :=
  lpar_dotProduct (D d) ops u

/-! ### Forward Pauli-frame propagation -/

variable [Fintype ι] [DecidableEq ι]

/-- The symplectic vector of the frame after the circuit: the gates act by their symplectic
matrices and the fired faults add their vectors. -/
def fwdS (e : Mech → F2) : List (LOp ι Mech Lbl) → Symp ι F2 → Symp ι F2
  | [], s => s
  | gate g :: ops, s => fwdS e ops (g.toPauliAut.sympImage s)
  | meas _ _ :: ops, s => fwdS e ops s
  | fault μ E :: ops, s => fwdS e ops (s + e μ • E.toSymp)

/-- **The labelled record flips of a frame** `s` propagated forward together with the faults
`e`: a measurement of `P` labelled `ℓ` is flipped by the symplectic form of the current frame with
`P`. -/
def lflip (e : Mech → F2) : List (LOp ι Mech Lbl) → Symp ι F2 → Lbl → F2
  | [], _ => 0
  | gate g :: ops, s => lflip e ops (g.toPauliAut.sympImage s)
  | meas ℓ P :: ops, s => Pi.single ℓ (Symp.form s P.toSymp) + lflip e ops s
  | fault μ E :: ops, s => lflip e ops (s + e μ • E.toSymp)

omit [DecidableEq Lbl] [Fintype Lbl] in
theorem fwdS_append (e : Mech → F2) (A B : List (LOp ι Mech Lbl)) (s : Symp ι F2) :
    fwdS e (A ++ B) s = fwdS e B (fwdS e A s) := by
  induction A generalizing s with
  | nil => rfl
  | cons op A ih => cases op <;> exact ih _

omit [Fintype Lbl] in
theorem lflip_append (e : Mech → F2) (A B : List (LOp ι Mech Lbl)) (s : Symp ι F2) :
    lflip e (A ++ B) s = lflip e A s + lflip e B (fwdS e A s) := by
  induction A generalizing s with
  | nil => simp [lflip, fwdS]
  | cons op A ih =>
    cases op with
    | gate g => exact ih _
    | fault μ E => exact ih _
    | meas ℓ P =>
      change Pi.single ℓ _ + lflip e (A ++ B) s = (Pi.single ℓ _ + lflip e A s) + _
      rw [ih, add_assoc]
      rfl

omit [Fintype Lbl] in
theorem lflip_apply_of_notMem (e : Mech → F2) (ops : List (LOp ι Mech Lbl)) (s : Symp ι F2)
    {ℓ : Lbl} (hℓ : ℓ ∉ lbls ops) : lflip e ops s ℓ = 0 := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    cases op with
    | gate g => exact ih _ hℓ
    | fault μ E => exact ih _ hℓ
    | meas ℓ' P =>
      simp only [lbls, List.mem_cons, not_or] at hℓ
      simp only [lflip, Pi.add_apply, Pi.single_apply, hℓ.1, ite_false, ih _ hℓ.2, add_zero]

omit [DecidableEq ι] in
theorem sympImage_toSymp (φ : PauliAut ι) (E : Pauli ι) :
    (φ E).toSymp = φ.sympImage E.toSymp := by
  classical
  rw [PauliAut.toSymp_apply, PauliAut.symplecticMatrix_mulVec, PauliAut.sympImage_apply]

omit [Fintype Lbl] in
theorem lflip_add (e : Mech → F2) (ops : List (LOp ι Mech Lbl)) (s t : Symp ι F2) :
    lflip e ops (s + t) = lflip e ops s + lflip 0 ops t := by
  induction ops generalizing s t with
  | nil => simp [lflip]
  | cons op ops ih =>
    cases op with
    | gate g =>
      change lflip e ops (g.toPauliAut.sympImage (s + t)) =
        lflip e ops (g.toPauliAut.sympImage s) + lflip 0 ops (g.toPauliAut.sympImage t)
      rw [map_add, ih]
    | fault μ E =>
      change lflip e ops (s + t + e μ • E.toSymp) =
        lflip e ops (s + e μ • E.toSymp) + lflip 0 ops (t + (0 : Mech → F2) μ • E.toSymp)
      rw [Pi.zero_apply, zero_smul, add_zero, add_right_comm, ih]
    | meas ℓ P =>
      change Pi.single ℓ (Symp.form (s + t) P.toSymp) + lflip e ops (s + t) =
        (Pi.single ℓ (Symp.form s P.toSymp) + lflip e ops s) +
          (Pi.single ℓ (Symp.form t P.toSymp) + lflip 0 ops t)
      rw [map_add, LinearMap.add_apply, Pi.single_add, ih]
      abel

omit [Fintype Lbl] in
theorem lflip_zero_smul (ops : List (LOp ι Mech Lbl)) (a : F2) (t : Symp ι F2) :
    lflip 0 ops (a • t) = a • lflip 0 ops t := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl
  · rw [zero_smul, zero_smul]
    have h := lflip_add (0 : Mech → F2) ops 0 0
    rw [add_zero] at h
    have h2 : lflip 0 ops (0 : Symp ι F2) + lflip 0 ops 0 = 0 := by
      funext ℓ
      exact CharTwo.add_self_eq_zero _
    rw [← h] at h2
    exact h2
  · rw [one_smul, one_smul]

omit [Fintype Lbl] in
/-- The record flips of a Pauli operator inserted before the circuit, read through the labels. -/
theorem push_flipVec (ops : List (LOp ι Mech Lbl)) (E : Pauli ι) :
    push ops (FOp.flipVec (circ ops) E) = lflip 0 ops E.toSymp := by
  induction ops generalizing E with
  | nil => rfl
  | cons op ops ih =>
    cases op with
    | gate g =>
      change push ops (FOp.flipVec (circ ops) (g.toPauliAut E)) =
        lflip 0 ops (g.toPauliAut.sympImage E.toSymp)
      rw [ih, sympImage_toSymp]
    | fault μ F =>
      change push ops (FOp.flipVec (circ ops) E) =
        lflip 0 ops (E.toSymp + (0 : Mech → F2) μ • F.toSymp)
      rw [Pi.zero_apply, zero_smul, add_zero, ih]
    | meas ℓ P =>
      change Pi.single ℓ (StabRecord.anti E P) +
          push ops (FOp.flipVec (circ ops) E) =
        Pi.single ℓ (Symp.form E.toSymp P.toSymp) + lflip 0 ops E.toSymp
      rw [ih]
      rfl

omit [Fintype Lbl] in
/-- The record flips of the faults, read through the labels. -/
theorem push_faultFlip (e : Mech → F2) (ops : List (LOp ι Mech Lbl)) :
    push ops (FOp.faultFlip e (circ ops)) = lflip e ops 0 := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    cases op with
    | gate g =>
      change push ops (FOp.faultFlip e (circ ops)) = lflip e ops (g.toPauliAut.sympImage 0)
      rw [map_zero, ih]
    | fault μ F =>
      change push ops (e μ • FOp.flipVec (circ ops) F + FOp.faultFlip e (circ ops)) =
        lflip e ops (0 + e μ • F.toSymp)
      rw [push_add, push_smul, push_flipVec, ih, lflip_add, lflip_zero_smul, add_comm]
    | meas ℓ P =>
      change Pi.single ℓ ((Fin.cons 0 (FOp.faultFlip e (circ ops)) :
            Fin (FOp.nMeas (circ ops) + 1) → F2) 0) +
          push ops (Fin.tail (Fin.cons 0 (FOp.faultFlip e (circ ops)) :
            Fin (FOp.nMeas (circ ops) + 1) → F2)) =
        Pi.single ℓ (Symp.form 0 P.toSymp) + lflip e ops 0
      rw [Fin.cons_zero, Fin.tail_cons, ih, map_zero, LinearMap.zero_apply]

omit [Fintype Lbl] in
/-- **Forward Pauli-frame propagation** (Zhou et al., arXiv:2406.17653v2, SI §"Logical Qubit
Initialization and Frame Variables", after Gidney's frame simulation). The record flips of a
Pauli operator `E` inserted before the circuit and of the faults `e`, read through the labels, are
those of the frame `E` propagated forward with the faults. -/
theorem push_flipVec_add_faultFlip (e : Mech → F2) (ops : List (LOp ι Mech Lbl)) (E : Pauli ι) :
    push ops (FOp.flipVec (circ ops) E + FOp.faultFlip e (circ ops)) = lflip e ops E.toSymp := by
  rw [push_add, push_flipVec, push_faultFlip, add_comm, ← lflip_add, zero_add]

/-! ### Deterministic parities -/

/-- The operator `R` carried forward through the circuit and multiplied by the measured operators
of the labels selected by `c`. -/
def fwdR (c : Lbl → F2) : List (LOp ι Mech Lbl) → Pauli ι → Pauli ι
  | [], R => R
  | gate g :: ops, R => fwdR c ops (g.toPauliAut R)
  | meas ℓ P :: ops, R => fwdR c ops (if c ℓ = 1 then R * P else R)
  | fault _ _ :: ops, R => fwdR c ops R

/-- The carried operator commutes with every measured operator it meets. -/
def FwdOK (c : Lbl → F2) : List (LOp ι Mech Lbl) → Pauli ι → Prop
  | [], _ => True
  | gate g :: ops, R => FwdOK c ops (g.toPauliAut R)
  | meas ℓ P :: ops, R => Commute R P ∧ FwdOK c ops (if c ℓ = 1 then R * P else R)
  | fault _ _ :: ops, R => FwdOK c ops R

omit [DecidableEq Lbl] [Fintype Lbl] in
theorem fwdR_append (c : Lbl → F2) (A B : List (LOp ι Mech Lbl)) (R : Pauli ι) :
    fwdR c (A ++ B) R = fwdR c B (fwdR c A R) := by
  induction A generalizing R with
  | nil => rfl
  | cons op A ih => cases op <;> exact ih _

omit [DecidableEq Lbl] [Fintype Lbl] in
theorem fwdOK_append (c : Lbl → F2) (A B : List (LOp ι Mech Lbl)) (R : Pauli ι) :
    FwdOK c (A ++ B) R ↔ FwdOK c A R ∧ FwdOK c B (fwdR c A R) := by
  induction A generalizing R with
  | nil => simp [FwdOK, fwdR]
  | cons op A ih =>
    cases op with
    | gate g => exact ih _
    | fault μ E => exact ih _
    | meas ℓ P =>
      change (Commute R P ∧ FwdOK c (A ++ B) _) ↔ (Commute R P ∧ FwdOK c A _) ∧ _
      rw [ih, and_assoc]
      rfl

omit [DecidableEq ι] in
theorem signed_mul_signed (a b : F2) (R P : Pauli ι) :
    signed a R * signed b P = signed (a + b) (R * P) := by
  ext1
  · rfl
  · rfl
  · simp only [signed, GenPauli.mul_phase, map_add]
    abel

omit [DecidableEq ι] in
theorem neg_one_notMem_mapAut {S : Subgroup (Pauli ι)} (hS : (-1 : Pauli ι) ∉ S)
    (φ : PauliAut ι) : (-1 : Pauli ι) ∉ StabRecord.mapAut φ S := by
  intro h
  rw [StabRecord.mem_mapAut, PauliAut.apply_neg, map_one] at h
  exact hS h

omit [DecidableEq ι] in
theorem signed_mem_mapAut {S : Subgroup (Pauli ι)} {φ : PauliAut ι} {a : F2} {R : Pauli ι}
    (h : signed a R ∈ S) : signed a (φ R) ∈ StabRecord.mapAut φ S := by
  rw [StabRecord.mem_mapAut, signed_eq_scalar_mul, map_mul, PauliAut.apply_scalar,
    PauliAut.inv_apply_apply, ← signed_eq_scalar_mul]
  exact h

omit [DecidableEq Lbl] [Fintype Lbl] in
/-- **Deterministic parities** (Gottesman, Section 6.2.3; the detectors of Gidney's Stim). Let
`(-1)^a R` lie in the input stabilizer `S` (without `-1`). If `R`, carried forward through the
circuit and multiplied by the measured operators of the labels selected by `c`, commutes with
every measured operator it meets and ends at the identity, then every record of positive
probability of the fault-free circuit has parity `a` on the labels of `c`. -/
theorem lpar_dotProduct_eq_of_fwd (c : Lbl → F2) (ops : List (LOp ι Mech Lbl))
    (hC : FOp.MeasHerm (circ ops)) :
    ∀ (S : Subgroup (Pauli ι)) (R : Pauli ι) (a : F2) (v : Fin (FOp.nMeas (circ ops)) → F2),
      (-1 : Pauli ι) ∉ S → signed a R ∈ S → FwdOK c ops R → fwdR c ops R = 1 →
        FOp.probR 0 (circ ops) S v ≠ 0 → lpar c ops ⬝ᵥ v = a := by
  induction ops with
  | nil =>
    intro S R a v hS hR _ h1 _
    change R = 1 at h1
    subst h1
    rcases F2.eq_zero_or_eq_one a with rfl | rfl
    · simp [lpar, dotProduct]
    · exact absurd hR (by rw [signed_one]; exact hS)
  | cons op ops ih =>
    cases op with
    | gate g =>
      intro S R a v hS hR hok h1 hv
      exact ih hC _ (g.toPauliAut R) a v (neg_one_notMem_mapAut hS _) (signed_mem_mapAut hR)
        hok h1 hv
    | fault μ E =>
      intro S R a v hS hR hok h1 hv
      refine ih hC S R a v hS hR hok h1 ?_
      have h : FOp.probR 0 (circ (fault μ E :: ops)) S v = FOp.probR 0 (circ ops) S v := by
        unfold FOp.probR
        exact congrArg (fun x => ((Option.getD x 0 : ℚ) : ℝ))
          (FOp.simP_fault_of_ne_one (e := 0) (μ := μ) (by simp) E (circ ops) S v)
      rwa [h] at hv
    | meas ℓ P =>
      obtain ⟨hP, hC⟩ := hC
      intro S R a (v : Fin (FOp.nMeas (circ ops) + 1) → F2) hS hR hok h1 hv
      obtain ⟨hRP, hok⟩ := hok
      set R' := if c ℓ = 1 then R * P else R with hR'
      have key : ∀ G : Subgroup (Pauli ι), signed a R ∈ G → signed (v 0) P ∈ G →
          signed (a + c ℓ * v 0) R' ∈ G := by
        intro G hRG hPG
        rcases F2.eq_zero_or_eq_one (c ℓ) with h0 | h0
        · simp only [hR', h0, zero_ne_one, ite_false, zero_mul, add_zero]
          exact hRG
        · simp only [hR', h0, ite_true, one_mul]
          rw [← signed_mul_signed]
          exact G.mul_mem hRG hPG
      have hdot : lpar c (meas ℓ P :: ops) ⬝ᵥ v = c ℓ * v 0 + lpar c ops ⬝ᵥ Fin.tail v := by
        change (Fin.cons (c ℓ) (lpar c ops) : Fin (FOp.nMeas (circ ops) + 1) → F2) ⬝ᵥ v = _
        rw [dotProduct, Fin.sum_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ]
        rfl
      have hfin : ∀ G : Subgroup (Pauli ι), (-1 : Pauli ι) ∉ G → signed a R ∈ G →
          signed (v 0) P ∈ G → FOp.probR 0 (circ ops) G (Fin.tail v) ≠ 0 →
          lpar c (meas ℓ P :: ops) ⬝ᵥ v = a := by
        intro G hG hRG hPG hvG
        rw [hdot, ih hC G R' (a + c ℓ * v 0) (Fin.tail v) hG (key G hRG hPG) hok h1 hvG]
        rw [add_left_comm, CharTwo.add_self_eq_zero, add_zero]
      have hv' : ((FOp.simP 0 (FOp.meas P :: circ ops) S v).getD 0 : ℝ) ≠ 0 := hv
      rw [FOp.simP_meas] at hv'
      clear hv
      split_ifs at hv' with h1' h2 h3
      · exact hfin S hS hR h1' hv'
      · exact absurd (by simp) hv'
      · obtain ⟨M, hMS, hMP⟩ := h3
        refine hfin (measureSubgroup S P (v 0))
          (Pauli.neg_one_notMem_measureSubgroup hS hP ⟨M, hMS, hMP⟩ (v 0))
          (Subgroup.subset_closure (Set.mem_insert_of_mem _ ⟨hR, ?_⟩))
          (Subgroup.subset_closure (Set.mem_insert _ _)) ?_
        · exact (GenPauli.commute_congr (toSymp_signed a R) rfl).2 hRP
        · intro h0
          apply hv'
          unfold FOp.probR at h0
          cases hs : FOp.simP 0 (circ ops) (measureSubgroup S P (v 0)) (Fin.tail v) with
          | none => simp
          | some q =>
            rw [hs] at h0
            simp only [Option.getD_some, Rat.cast_eq_zero] at h0
            simp [h0]
      · exact absurd (by simp) hv'

/-! ### Frame operators from the input stabilizer -/

/-- An element of the input stabilizer acts trivially: the fault-free outcome law is invariant
under its record flips. -/
theorem _root_.AFT.FOp.probR_zero_add_flipVec_of_mem {Mech : Type*} (C : List (FOp ι Mech))
    {S : Subgroup (Pauli ι)} (hS : (-1 : Pauli ι) ∉ S) {E : Pauli ι} (hE : E ∈ S)
    (v : Fin (FOp.nMeas C) → F2) :
    FOp.probR 0 C S (v + FOp.flipVec C E) = FOp.probR 0 C S v := by
  unfold FOp.probR
  rw [← FOp.simP_mapAut_inner, StabRecord.mapAut_inner_of_mem hS hE]

/-- **An element of the input stabilizer is a frame operator** (Zhou et al., arXiv:2406.17653v2,
SI §"Logical Qubit Initialization and Frame Variables": the frame operators act trivially on the
input state). Its record flips are a frame flip of the affine law. -/
theorem _root_.AFT.FOp.StabLaw.exists_frame_eq_flipVec {Mech : Type*} [Fintype Mech]
    [DecidableEq Mech] {C : List (FOp ι Mech)} {S : Subgroup (Pauli ι)} (L : FOp.StabLaw C S)
    (hS : (-1 : Pauli ι) ∉ S) {E : Pauli ι} (hE : E ∈ S) :
    ∃ g, L.frame *ᵥ g = FOp.flipVec C E := by
  have hpos := L.probR_zero_ne_zero 0
  rw [mulVec_zero, add_zero, ← FOp.probR_zero_add_flipVec_of_mem C hS hE, L.law, mulVec_zero]
    at hpos
  unfold frameLaw at hpos
  obtain ⟨g, -, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul hpos)
  refine ⟨g, ?_⟩
  have hg' : L.ref + L.frame *ᵥ g + 0 = L.ref + FOp.flipVec C E := by
    by_contra h
    exact hg (ite_eq_right_of_eq_false _ _ (eq_false h))
  rw [add_zero] at hg'
  exact add_left_cancel hg'

/-! ### The computational-basis state -/

/-- The stabilizer of `|0…0⟩`: the operators `Z^z` with trivial phase. -/
def zeroStab (ι : Type*) [Fintype ι] : Subgroup (Pauli ι) :=
  MonoidHom.range
    { toFun := fun z : Multiplicative (ι → F2) => (GenPauli.ofZ (Multiplicative.toAdd z) : Pauli ι)
      map_one' := rfl
      map_mul' := fun _ _ => GenPauli.ofZ_add _ _ }

omit [DecidableEq ι] in
theorem ofZ_mem_zeroStab (z : ι → F2) : (GenPauli.ofZ z : Pauli ι) ∈ zeroStab ι :=
  ⟨Multiplicative.ofAdd z, rfl⟩

omit [DecidableEq ι] in
theorem isStabState_zeroStab : FOp.IsStabState (zeroStab ι) := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨z, hz⟩
    have := congrArg GenPauli.phase hz
    change (0 : ZMod 4) = (-1 : Pauli ι).phase at this
    rw [GenPauli.neg_phase, GenPauli.one_phase] at this
    exact absurd this (by decide)
  · have hinj : Function.Injective (fun z : Multiplicative (ι → F2) =>
        (GenPauli.ofZ (Multiplicative.toAdd z) : Pauli ι)) := fun a b h => by
      have := congrArg GenPauli.z h
      simpa using this
    rw [zeroStab, ← Nat.card_congr (MonoidHom.ofInjective (f := _) hinj).toEquiv,
      Nat.card_eq_fintype_card, Fintype.card_multiplicative, Fintype.card_fun, ZMod.card]

end LOp

end AFT
