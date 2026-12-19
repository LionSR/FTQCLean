/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertSteaneFTECProj

/-!
# The measurement-free Steane EC gadget as channel locations (Section 15.3.1, Figure 15.5)

The Steane EC gadget with verified ancillas of `FTQCLean.FT.ExRec.HilbertSteaneFTEC` has `118`
locations, `42` of which are measurements writing seven private copies of a record. Here every
measurement is replaced by a circuit without measurement on the same qubits: a Hadamard gate if
the measurement is in the `X` basis, the reset of each of the seven copies of the record to `|0⟩`,
and a `CNOT` from the measured qubit onto each copy. The seven copies are the repetition code of
the classical bit, and the correction of the data qubit `i` (already a gate controlled by its
private copies on main) reads the copy `i`: the bitwise control of Section 15.3.1. The result is a
gadget of `671` locations, each a preparation, a `CNOT`, a Hadamard gate, the reset of one bit, a
copy onto one bit, or a Pauli gate on one qubit controlled by bits (`MFPrim`).

## Main definitions

* `hadS`, `resetR`, `copyOp`: the Hadamard gate on a qubit, the reset of a record bit, the `CNOT`
  from a qubit onto a record bit.
* `measSub`: the circuit replacing a measurement; `listProds`: the products of one Kraus operator
  per location of a list of locations, in time order.
* `mfSub`, `mfList`, `mfN`, `mfGate`, `mfSupp`, `mfGrp`: the locations of the measurement-free
  gadget, their qubits, and the location of the gadget with measurements each of them refines.
* `mfLocSet`: the environment slices allowed at a location for a fault path.

## Main statements

* `listProds_measSub`: the circuit replacing a measurement is the sum over the outcomes of the
  Kraus operators of the measurement.
* `listProds_mfSub`, `mfSub_supp_subset`: every group of locations refines its location.
* `isProj_mfGate`, `mfGate_local`, `mfGate_prim`: the locations are projective instruments
  acting on their qubits, and none is a measurement.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–290, Figures 15.4, 15.5), Section 12.3.1, Theorem 12.5.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

namespace MFSteane

open PauliFrame.ECCircuit PauliFrame.TInjection Steane713 Hamming743 HilbertStrip EnvSlice SteaneCh

/-! ### The locations replacing a measurement -/

/-- **The Hadamard gate on the qubit `s`** of the three blocks. -/
noncomputable def hadS (s : Fin 3 × Fin 7) : Matrix Reg Reg ℂ := kr (onQ s hadM) 1

/-- The Kraus operator `|0⟩⟨r₀|` of the reset of the record bit `q`. -/
noncomputable def resetOp (q : RIdx) (r0 : F2) : Matrix Reg Reg ℂ :=
  kr 1 (piKron fun q' => if q' = q then wrF 0 r0 else 1)

/-- **The reset of the record bit `q` to `|0⟩`.** -/
noncomputable def resetR (q : RIdx) : KFam Reg := ⟨F2, resetOp q⟩

/-- The basis-state map of the `CNOT` from the qubit `s` onto the record bit `q`. -/
def copyMap (s : Fin 3 × Fin 7) (q : RIdx) (σ : Reg) : Reg :=
  fun x => σ x + if x = Sum.inr q then σ (Sum.inl s) else 0

/-- **The `CNOT` from the qubit `s` onto the record bit `q`.** -/
def copyOp (s : Fin 3 × Fin 7) (q : RIdx) : Matrix Reg Reg ℂ := DepthOne.permM (copyMap s q)

/-- The copy `i` of the record of the measurement `t`. -/
def regOf (t : ℕ) (i : Fin 7) : RIdx := (if t < 7 then 0 else 1, fin7 t, i)

theorem idxR_regOf {t : ℕ} (ht : t < 14) (i : Fin 7) : idxR (regOf t i) = t := by
  simp only [idxR, regOf, fin7]
  split_ifs with h
  · simp [Nat.mod_eq_of_lt h]
  · simp only [Fin.val_one]
    omega

/-- **The circuit replacing the measurement `t`** of the qubit `sV t` (in the `X` basis if `xb`):
a Hadamard gate if `xb`, the resets of the seven copies of the record, and the `CNOT`s from the
qubit onto the copies. Each location comes with its qubits. -/
noncomputable def measSub (xb : Bool) (t : ℕ) : List (KFam Reg × Finset ECQ) :=
  (if xb then [(KFam.unitFam (hadS (sV t)), ({sV t} : Finset (Fin 3 × Fin 7)).disjSum ∅)]
    else []) ++
  ((List.finRange 7).map fun i =>
    (resetR (regOf t i), (∅ : Finset (Fin 3 × Fin 7)).disjSum {regOf t i})) ++
  (List.finRange 7).map fun i =>
    (KFam.unitFam (copyOp (sV t) (regOf t i)),
      ({sV t} : Finset (Fin 3 × Fin 7)).disjSum {regOf t i})

theorem length_measSub (xb : Bool) (t : ℕ) :
    (measSub xb t).length = if xb then 15 else 14 := by
  cases xb <;> simp [measSub]

/-- **The products of one Kraus operator per location of a list of locations**, the head of the
list acting first. -/
def listProds {X Q : Type} [Fintype X] [DecidableEq X] :
    List (KFam X × Finset Q) → Set (Matrix X X ℂ)
  | [] => {1}
  | g :: gs => {M | ∃ k, ∃ M' ∈ listProds gs, M = M' * g.1.op k}

-- SKEL unit=g15.mu_gadget size=M route=entrywise: resets then copies send |a>|r> to |a>|a..a>
/-- **The circuit replacing a measurement is the sum over the outcomes of the Kraus operators of
the measurement**: every product of one Kraus operator per location of `measSub xb t` is
`∑ m, |m⟩⟨m| H^xb ⊗ |m…m⟩⟨r|` for the values `r` found on the copies of the record. -/
theorem listProds_measSub (xb : Bool) {t : ℕ} (ht : t < 14) :
    listProds (measSub xb t) ⊆ Set.range fun r : Fin 7 → F2 =>
      ∑ m : F2, kr (piKron (Function.update (fun _ => 1) (sV t) (if xb then hX m else hZ m)))
        (piKron fun q => if idxR q = t then wrF m (r q.2.2) else 1) := by
  sorry

/-! ### The gadget -/

/-- A list of locations placed on the qubits `ι α`. -/
noncomputable def liftSub (ι : ECQ ↪ ECQ2) (L : List (KFam Reg × Finset ECQ)) :
    List (KFam Reg2 × Finset ECQ2) :=
  L.map fun g => (liftK ι g.1, g.2.map ι)

/-- **The locations replacing the location `l` of the Steane EC gadget with verified ancillas**:
the circuit `measSub` for the measurements of the two verifications (`17 … 30`, `55 … 68`) and of
the gadget (`97 … 110`, the first seven in the `X` basis), the location itself otherwise. -/
noncomputable def mfSub (l : ℕ) : List (KFam Reg2 × Finset ECQ2) :=
  if 17 ≤ l ∧ l < 31 then liftSub ⟨ιV 0, ιV_injective 0⟩ (measSub false (l - 17))
  else if 55 ≤ l ∧ l < 69 then liftSub ⟨ιV 1, ιV_injective 1⟩ (measSub false (l - 55))
  else if 97 ≤ l ∧ l < 111 then
    liftSub ⟨Sum.inl, Sum.inl_injective⟩ (measSub (decide (l - 97 < 7)) (l - 97))
  else [(ftGate l, ftSupp l)]

/-- The number of locations replacing the location `l`. -/
def mlen (l : ℕ) : ℕ :=
  if 17 ≤ l ∧ l < 31 then 14 else if 55 ≤ l ∧ l < 69 then 14
  else if 97 ≤ l ∧ l < 111 then (if l - 97 < 7 then 15 else 14) else 1

theorem length_mfSub (l : ℕ) : (mfSub l).length = mlen l := by
  unfold mfSub mlen
  split_ifs <;> simp_all [liftSub, length_measSub]

/-- **The locations of the measurement-free Steane EC gadget**, in time order, with their
qubits. -/
noncomputable def mfList : List (KFam Reg2 × Finset ECQ2) := (List.range 118).flatMap mfSub

/-- **The number of locations of the measurement-free gadget**: `671`. Kept opaque to
unfolding (use `mfN_eq`, `length_mfList`), so that chains of `mfN` maps are not unfolded. -/
def mfN : ℕ := 671

theorem length_mfList : mfList.length = mfN := by
  rw [mfList, List.length_flatMap]
  simp only [length_mfSub]
  decide

theorem mfN_eq : mfN = 671 := rfl

attribute [irreducible] mfN

/-- **The ideal channel of the location `p` of the measurement-free gadget.** -/
noncomputable def mfGate (p : ℕ) : KFam Reg2 := (mfList.getD p (KFam.one, ∅)).1

/-- **The qubits of the location `p` of the measurement-free gadget.** -/
noncomputable def mfSupp (p : ℕ) : Finset ECQ2 := (mfList.getD p (KFam.one, ∅)).2

/-- **The location of the gadget with measurements refined by the location `p`.** -/
def mfGrp (p : ℕ) : ℕ :=
  ((List.range 118).flatMap fun l => List.replicate (mlen l) l).getD p 0

/-- The first location of the group of the location `l`. -/
def mfStart (l : ℕ) : ℕ := ((List.range l).map mlen).sum

/-- The environment slices of the maps at the location `p` of the measurement-free gadget for
the fault path `F`. -/
noncomputable def mfLocSet (F : Finset ℕ) (p : ℕ) : Set (Matrix Reg2 Reg2 ℂ) :=
  if p ∈ F then faultSet2 (mfSupp p) else Set.range (mfGate p).op

/-- The total length of the first `l` lists of a sequence is at most that of the first `n`, for
`l ≤ n`. -/
theorem sum_map_range_mono (g : ℕ → ℕ) {l n : ℕ} (h : l ≤ n) :
    ((List.range l).map g).sum ≤ ((List.range n).map g).sum := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => rw [List.sum_range_succ]; omega

/-- The entry `start l + i` of the concatenation of the lists `f 0, …, f (n - 1)` is the entry
`i` of `f l`, where `start l` is the total length of `f 0, …, f (l - 1)`. -/
theorem getD_flatMap_range {α : Type*} (f : ℕ → List α) (d : α) {n l i : ℕ} (hl : l < n)
    (hi : i < (f l).length) :
    ((List.range n).flatMap f).getD (((List.range l).map fun j => (f j).length).sum + i) d =
      (f l).getD i d := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl
    · have h1 := sum_map_range_mono (fun j => (f j).length) (Nat.succ_le_of_lt hl)
      rw [List.sum_range_succ] at h1
      rw [List.getD_append _ _ _ _ (by rw [List.length_flatMap]; omega), ih hl]
    · rw [List.getD_append_right _ _ _ _ (by rw [List.length_flatMap]; omega),
        List.length_flatMap]
      simp

/-- Every position before the end of the concatenation of lists of lengths `g 0, …, g (n - 1)`
lies in one of the lists. -/
theorem exists_lt_sum_map_range (g : ℕ → ℕ) {n p : ℕ} (hp : p < ((List.range n).map g).sum) :
    ∃ l i, l < n ∧ i < g l ∧ p = ((List.range l).map g).sum + i := by
  induction n with
  | zero => simp at hp
  | succ n ih =>
    rw [List.sum_range_succ] at hp
    by_cases h : p < ((List.range n).map g).sum
    · obtain ⟨l, i, hl, hi, rfl⟩ := ih h
      exact ⟨l, i, by omega, hi, rfl⟩
    · exact ⟨n, p - ((List.range n).map g).sum, by omega, by omega, by omega⟩

/-- The locations of the group `l` are the locations `mfStart l + i`, `i < mlen l`. -/
theorem getD_mfList {l i : ℕ} (hl : l < 118) (hi : i < mlen l) :
    mfList.getD (mfStart l + i) (KFam.one, ∅) = (mfSub l).getD i (KFam.one, ∅) ∧
      mfGrp (mfStart l + i) = l := by
  constructor
  · have h := getD_flatMap_range mfSub (KFam.one, ∅) hl (i := i) (by rwa [length_mfSub])
    simp only [length_mfSub] at h
    exact h
  · have h := getD_flatMap_range (fun l => List.replicate (mlen l) l) 0 hl (i := i)
      (by rwa [List.length_replicate])
    simp only [List.length_replicate, List.getD_replicate _ hi] at h
    exact h

/-- The groups of the `118` locations fill the `mfN` locations of the gadget. -/
theorem mfStart_118 : mfStart 118 = mfN := by
  rw [mfN_eq]
  decide

/-- Every location of the measurement-free gadget lies in a group. -/
theorem exists_mfStart_add {p : ℕ} (hp : p < mfN) :
    ∃ l i, l < 118 ∧ i < mlen l ∧ p = mfStart l + i := by
  rw [← mfStart_118] at hp
  exact exists_lt_sum_map_range mlen hp

-- SKEL unit=g15.mu_gadget size=S route=cases of mfSub; ftSupp_ver0, ftSupp_ver1, ftSupp_ec
/-- **The locations replacing a location act on qubits of that location.** -/
theorem mfSub_supp_subset {l : ℕ} (hl : l < 118) {g : KFam Reg2 × Finset ECQ2}
    (hg : g ∈ mfSub l) : g.2 ⊆ ftSupp l := by
  sorry

-- SKEL unit=g15.mu_gadget size=M route=cases of mfSub; listProds_measSub through liftI_mul
/-- **The locations replacing a location compose to combinations of its Kraus operators**: for a
measurement, the sum over the outcomes. -/
theorem listProds_mfSub {l : ℕ} (hl : l < 118) :
    listProds (mfSub l) ⊆ Submodule.span ℂ (Set.range (ftGate l).op) := by
  sorry

-- SKEL unit=g15.mu_gadget size=M route=by groups: ftGate_local, isSupportedOn_liftI
/-- **The ideal channels of the measurement-free gadget act on the qubits of their locations.** -/
theorem mfGate_local {p : ℕ} (hp : p < mfN) (k : (mfGate p).idx) :
    ((mfGate p).op k).IsSupportedOn (mfSupp p) := by
  sorry

-- SKEL unit=g15.mu_gadget size=M route=by groups: isProj_ftGate, isProj_unitFam, isProj_liftK
/-- **Every location of the measurement-free gadget is a projective instrument.** -/
theorem isProj_mfGate {p : ℕ} (hp : p < mfN) : (mfGate p).IsProj := by
  sorry

/-- **The kinds of locations of the measurement-free gadget**, on the qubits of the Steane EC
gadget: the preparation of a block in an encoded state, a `CNOT` between qubits, a Hadamard gate,
the reset of a record bit, a `CNOT` from a qubit onto a record bit, and the Pauli corrections of
one qubit controlled by record bits. None is a measurement. -/
inductive MFPrim : KFam Reg → Prop
  | prep (c : Fin 3) (ζ : (Fin 7 → F2) → ℂ) : MFPrim ⟨Fin 7 → F2, prepOp c ζ⟩
  | cx (c g : Fin 3) (k : Fin 7) : MFPrim (KFam.unitFam (cxOp c g k))
  | had (s : Fin 3 × Fin 7) : MFPrim (KFam.unitFam (hadS s))
  | reset (q : RIdx) : MFPrim (resetR q)
  | copy (s : Fin 3 × Fin 7) (q : RIdx) : MFPrim (KFam.unitFam (copyOp s q))
  | corr (k : Fin 7) : MFPrim (KFam.unitFam (corrOp k))
  | vcorr (i : Fin 7) : MFPrim (KFam.unitFam (vcorrOp i))

-- SKEL unit=g15.mu_gadget size=M route=by groups: ftGate_ver0, ftGate_ver1, ftGate_had, ftGate_ec
/-- **The measurement-free gadget has no measurement**: every location is a preparation, a
`CNOT`, a Hadamard gate, a reset of a bit, a copy onto a bit or a Pauli gate controlled by bits,
placed on qubits of the block. -/
theorem mfGate_prim {p : ℕ} (hp : p < mfN) :
    ∃ (ι : ECQ → ECQ2) (G₀ : KFam Reg), Function.Injective ι ∧ MFPrim G₀ ∧
      mfGate p = liftK ι G₀ := by
  sorry

end MFSteane

end HilbertMB
