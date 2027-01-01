/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Magic.Cultivation.TransversalCheck
import FTQCLean.Stabilizer.ErrorStructure.Erasure.LogicalRegion

/-!
# A check with a cat state, as a circuit

This file fixes the circuit model for `FTQCLean.FT.Gadget.Cat.VerifiedCat`: the qubits, the
locations, their operators, and the runs with faults.

A check measures a product `M = ∏_{q ∈ supp} U_q X_q U_q†` on data qubits `ι`, where the `U_q` are
single-qubit unitaries (`T` or `T†` gates for the checks of magic state cultivation). It uses one
cat qubit for each data qubit and one ancilla for each verified parity `e : E`. Its three parts are

* `prep`: a cat state is grown on the cat qubits from a root in `|+⟩` by CNOT gates;
* `main`: each parity `Z_u Z_v` of the pair `(u, v) = ends e` is copied by two CNOT gates onto the
  ancilla `e`, which is measured once and must give `0`; each data qubit undergoes
  `U_q†`, a CNOT from its cat qubit, and `U_q`; the order of these operations is free;
* `readout`: each cat qubit is measured in the `X` basis.

Every operation is a *location*, and waiting qubits have locations as well (`Loc.idle`); the
preparation of an ancilla in `|0⟩` is followed by such a location. A *fault* replaces the operator
of a location by an arbitrary operator on the qubits of the location. This contains Pauli errors
before and after a gate, wrong measurement outcomes and coherent errors.

## Main definitions

* `VerifiedCat.Site`, `VerifiedCat.Loc`, `VerifiedCat.Loc.support`: the qubits and the locations.
* `VerifiedCat.Check`, `VerifiedCat.Check.op`: a check and the operators of its locations.
* `VerifiedCat.Check.Run`: the operators of a circuit with a given number of faulty locations.
* `VerifiedCat.input`, `VerifiedCat.slice`: the data next to ancillas in `|0⟩`, and the data vector
  for given values of the other qubits.
-/

open Matrix

namespace VerifiedCat

variable {ι E : Type*}

/-- The qubits of a check: a data qubit and a cat qubit for each `q : ι`, and an ancilla for each
parity `e : E`. -/
abbrev Site (ι E : Type*) := ι ⊕ (ι ⊕ E)

/-- The data qubit `q`. -/
abbrev data (q : ι) : Site ι E := Sum.inl q
/-- The cat qubit next to the data qubit `q`. -/
abbrev cat (q : ι) : Site ι E := Sum.inr (Sum.inl q)
/-- The ancilla of the parity `e`. -/
abbrev anc (e : E) : Site ι E := Sum.inr (Sum.inr e)

/-- The locations of a check. -/
inductive Loc (ι E : Type*)
  /-- A waiting qubit, or a qubit just after its preparation in `|0⟩`. -/
  | idle (r : Site ι E)
  /-- A Hadamard gate on a cat qubit: the root of the cat. -/
  | root (q : ι)
  /-- A CNOT gate from the cat qubit `p` to the cat qubit `q`. -/
  | grow (p q : ι)
  /-- A CNOT gate from the first (`false`) or second (`true`) qubit of `ends e` to the ancilla. -/
  | copy (e : E) (b : Bool)
  /-- The measurement of the ancilla `e` in the `Z` basis, with outcome `0`. -/
  | verify (e : E)
  /-- The gate `U_q†` on the data qubit `q`. -/
  | opening (q : ι)
  /-- A CNOT gate from the cat qubit `q` to the data qubit `q`. -/
  | couple (q : ι)
  /-- The gate `U_q` on the data qubit `q`. -/
  | closing (q : ι)
  /-- The measurement of the cat qubit `q` in the `X` basis. -/
  | read (q : ι)

section Ops

variable {R : Type*} [Fintype R] [DecidableEq R]

/-- A single-qubit operator `u` on the qubit `r`. -/
noncomputable def single (r : R) (u : Matrix F2 F2 ℂ) : Matrix (R → F2) (R → F2) ℂ :=
  piKron fun r' => if r' ∈ ({r} : Finset R) then u else 1

/-- The CNOT gate from `a` to `b`. -/
def cnot (a b : R) : Matrix (R → F2) (R → F2) ℂ :=
  Matrix.of fun σ τ => if τ = Function.update σ b (σ b + σ a) then 1 else 0

/-- `X ^ b` on one qubit. -/
def xpow (b : F2) : Matrix F2 F2 ℂ := Matrix.of fun i j => if j = i + b then 1 else 0

/-- The product of `X` over a set. -/
noncomputable def xProd (A : Finset R) : Matrix (R → F2) (R → F2) ℂ :=
  piKron fun q => if q ∈ A then xpow 1 else 1

/-- The projector onto `|0⟩`. -/
def projZero : Matrix F2 F2 ℂ := Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0

/-- The Hadamard gate. -/
noncomputable def hadamard : Matrix F2 F2 ℂ :=
  Matrix.of fun i j => if i = 1 ∧ j = 1 then -(√2 : ℂ)⁻¹ else (√2 : ℂ)⁻¹

/-- The projector onto `|+⟩` (`s = 0`) or `|-⟩` (`s = 1`). -/
noncomputable def projX (s : F2) : Matrix F2 F2 ℂ :=
  Matrix.of fun i j => if i = j ∨ s = 0 then 2⁻¹ else -2⁻¹

theorem single_mulVec (r : R) (u : Matrix F2 F2 ℂ) (Φ : (R → F2) → ℂ) (σ : R → F2) :
    (single r u *ᵥ Φ) σ = ∑ b, u (σ r) b * Φ (Function.update σ r b) := by
  have hinj : Function.Injective fun b : F2 => Function.update σ r b :=
    Function.update_injective σ r
  rw [Matrix.mulVec, dotProduct]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun b => Function.update σ r b)),
    Finset.sum_image fun _ _ _ _ h => hinj h]
  · refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    rw [single, piKron_apply, Finset.prod_eq_single r]
    · simp
    · intro r' _ hr'
      rw [ite_eq_right (by simpa using hr'), Function.update_of_ne hr', Matrix.one_apply_eq]
    · simp
  · intro τ _ hτ
    obtain ⟨r', hr', hne⟩ : ∃ r', r' ≠ r ∧ σ r' ≠ τ r' := by
      by_contra h
      push Not at h
      refine hτ (Finset.mem_image.2 ⟨τ r, Finset.mem_univ _, funext fun r' => ?_⟩)
      by_cases hr' : r' = r
      · subst hr'; simp
      · simp [hr', h r' hr']
    rw [single, piKron_apply, Finset.prod_eq_zero (Finset.mem_univ r'), zero_mul]
    simp [hr', hne]

theorem isSupportedOn_single (r : R) (u : Matrix F2 F2 ℂ) :
    (single r u).IsSupportedOn (X := fun _ : R => F2) {r} :=
  Matrix.isSupportedOn_piKron_ite (X := fun _ : R => F2) {r} fun _ => u

theorem cnot_mulVec (a b : R) (Φ : (R → F2) → ℂ) (σ : R → F2) :
    (cnot a b *ᵥ Φ) σ = Φ (Function.update σ b (σ b + σ a)) := by
  simp [cnot, Matrix.mulVec, dotProduct]

theorem isSupportedOn_cnot (a b : R) :
    (cnot a b).IsSupportedOn (X := fun _ : R => F2) {a, b} := by
  refine ⟨fun σ τ ⟨v, hv, hne⟩ => ?_, fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    refine ite_eq_right fun h => hne ?_
    rw [h, Function.update_of_ne hv.2]
  · have ha := h1 a (by simp)
    have hb := h1 b (by simp)
    have key : τ = Function.update σ b (σ b + σ a) ↔
        τ' = Function.update σ' b (σ' b + σ' a) := by
      simp only [funext_iff]
      refine forall_congr' fun v => ?_
      by_cases hvb : v = b
      · subst hvb
        simp [ha, hb, h2 v (by simp)]
      · rw [Function.update_of_ne hvb, Function.update_of_ne hvb]
        by_cases hva : v = a
        · subst hva
          rw [ha, h2 v (by simp)]
        · have hv : v ∉ ({a, b} : Finset R) := by simp [hva, hvb]
          rw [h3 v hv, h4 v hv]
          simp
    simp only [cnot, Matrix.of_apply, key]

omit [Fintype R] [DecidableEq R] in
theorem xpow_zero : xpow 0 = 1 := by
  ext i j
  simp [xpow, Matrix.one_apply, eq_comm]

theorem xpow_conjTranspose (b : F2) : (xpow b)ᴴ = xpow b := by
  ext i j
  have : (i = j + b) ↔ (j = i + b) := by
    constructor <;> rintro rfl <;> rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  simp [xpow, this]

theorem xpow_mul_self (b : F2) : xpow b * xpow b = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (i + b)]
  · have : (j = i + b + b) ↔ (i = j) := by
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, eq_comm]
    simp [xpow, Matrix.one_apply, this]
  · intro k _ hk
    simp [xpow, hk]
  · simp

end Ops

variable [DecidableEq ι] [DecidableEq E]

/-- The CNOT gates onto the ancilla `e` and its measurement. -/
def Loc.onAnc (e : E) : Loc ι E → Bool
  | .copy e' _ => e' = e
  | .verify e' => e' = e
  | _ => false

/-- The gates of the check on the data qubit `q`. -/
def Loc.onData (q : ι) : Loc ι E → Bool
  | .opening q' => q' = q
  | .couple q' => q' = q
  | .closing q' => q' = q
  | _ => false

/-- A check of `M = ∏_{q ∈ supp} U_q X_q U_q†` with a cat state in which each parity `ends e` is
verified once. The order of the operations in `main` is free, apart from the order on each data
qubit and on each ancilla. -/
structure Check (ι E : Type*) [DecidableEq ι] [DecidableEq E] where
  /-- The gate `U_q` on the data qubit `q`. -/
  U : ι → Matrix F2 F2 ℂ
  unitary : ∀ q, U q * (U q)ᴴ = 1
  /-- The data qubits on which the measured operator acts. -/
  supp : Finset ι
  /-- The pair of cat qubits whose parity is verified on the ancilla `e`. -/
  ends : E → ι × ι
  /-- The signs of the outcomes of the readout of the cat qubits. -/
  sign : ι → F2
  /-- The growth of the cat. -/
  prep : List (Loc ι E)
  /-- The verification and the coupling to the data. -/
  main : List (Loc ι E)
  /-- The readout of the cat. -/
  readout : List (Loc ι E)
  prep_mem : ∀ ℓ ∈ prep, (∃ r, ℓ = .idle r) ∨ (∃ q, ℓ = .root q) ∨ ∃ p q, ℓ = .grow p q
  main_mem : ∀ ℓ ∈ main, (∃ r, ℓ = .idle r) ∨ (∃ e b, ℓ = .copy e b) ∨ (∃ e, ℓ = .verify e) ∨
    (∃ q, ℓ = .opening q) ∨ (∃ q, ℓ = .couple q) ∨ ∃ q, ℓ = .closing q
  readout_mem : ∀ ℓ ∈ readout, (∃ r, ℓ = .idle r) ∨ ∃ q, ℓ = .read q
  /-- Each ancilla receives the values of the two qubits of its pair and is then measured. -/
  anc_order : ∀ e, main.filter (Loc.onAnc e) = [.copy e false, .copy e true, .verify e]
  /-- Each data qubit of `supp` undergoes `U_q†`, the CNOT from its cat qubit, and `U_q`. -/
  data_order : ∀ q, main.filter (Loc.onData q) =
    if q ∈ supp then [.opening q, .couple q, .closing q] else []

namespace Check

/-- The first or second cat qubit of the pair of a parity. -/
def endpt (c : Check ι E) (e : E) (b : Bool) : ι := if b then (c.ends e).2 else (c.ends e).1

/-- The locations of the check, in time order. -/
def circuit (c : Check ι E) : List (Loc ι E) := c.prep ++ c.main ++ c.readout

/-- The qubits of a location. -/
def support (c : Check ι E) : Loc ι E → Finset (Site ι E)
  | .idle r => {r}
  | .root q => {cat q}
  | .grow p q => {cat p, cat q}
  | .copy e b => {cat (c.endpt e b), anc e}
  | .verify e => {anc e}
  | .opening q => {data q}
  | .couple q => {cat q, data q}
  | .closing q => {data q}
  | .read q => {cat q}

/-- The single-qubit factor `U_q X U_q†` of the measured operator. -/
noncomputable def factor (c : Check ι E) (q : ι) : Matrix F2 F2 ℂ :=
  if q ∈ c.supp then c.U q * xpow 1 * (c.U q)ᴴ else 1

variable [Fintype ι] [Fintype E]

/-- The measured operator `M = ∏_{q ∈ supp} U_q X_q U_q†`. -/
noncomputable def measured (c : Check ι E) : Matrix (ι → F2) (ι → F2) ℂ := piKron c.factor

/-- The operator of a location without a fault. -/
noncomputable def op (c : Check ι E) : Loc ι E → Matrix (Site ι E → F2) (Site ι E → F2) ℂ
  | .idle _ => 1
  | .root q => single (cat q) hadamard
  | .grow p q => cnot (cat p) (cat q)
  | .copy e b => cnot (cat (c.endpt e b)) (anc e)
  | .verify e => single (anc e) projZero
  | .opening q => single (data q) (c.U q)ᴴ
  | .couple q => cnot (cat q) (data q)
  | .closing q => single (data q) (c.U q)
  | .read q => single (cat q) (projX (c.sign q))

/-- The operator of a location acts on the qubits of the location. -/
theorem isSupportedOn_op (c : Check ι E) (ℓ : Loc ι E) :
    (c.op ℓ).IsSupportedOn (X := fun _ : Site ι E => F2) (c.support ℓ) := by
  cases ℓ with
  | idle r => exact Matrix.isSupportedOn_one _
  | root q => exact isSupportedOn_single _ _
  | grow p q => exact isSupportedOn_cnot _ _
  | copy e b => exact isSupportedOn_cnot _ _
  | verify e => exact isSupportedOn_single _ _
  | opening q => exact isSupportedOn_single _ _
  | couple q => exact isSupportedOn_cnot _ _
  | closing q => exact isSupportedOn_single _ _
  | read q => exact isSupportedOn_single _ _

/-- `c.Run l s K`: `K` is the operator of the locations `l`, the first one acting first, when `s` of
them are faulty. A faulty location applies an arbitrary operator on its qubits. -/
inductive Run (c : Check ι E) :
    List (Loc ι E) → ℕ → Matrix (Site ι E → F2) (Site ι E → F2) ℂ → Prop
  | nil : Run c [] 0 1
  | ok {l s K} (ℓ : Loc ι E) : Run c l s K → Run c (ℓ :: l) s (K * c.op ℓ)
  | fault {l s K} (ℓ : Loc ι E) (A : Matrix (Site ι E → F2) (Site ι E → F2) ℂ) :
      A.IsSupportedOn (X := fun _ : Site ι E => F2) (c.support ℓ) → Run c l s K →
        Run c (ℓ :: l) (s + 1) (K * A)

end Check

/-! ### Data vectors for fixed values of the other qubits -/

/-- The data vector of a state for the values `m` of the cat qubits and ancillas. -/
def slice (Φ : (Site ι E → F2) → ℂ) (m : ι ⊕ E → F2) : (ι → F2) → ℂ := fun d => Φ (Sum.elim d m)

/-- The data in the state `v` and all other qubits in `|0⟩`. -/
noncomputable def input (v : (ι → F2) → ℂ) : (Site ι E → F2) → ℂ := fun σ =>
  open Classical in if σ ∘ Sum.inr = 0 then v (σ ∘ Sum.inl) else 0

end VerifiedCat
