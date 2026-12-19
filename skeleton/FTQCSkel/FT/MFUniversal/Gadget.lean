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

/-- The products along a concatenation of two lists are the products along the second list
times the products along the first. -/
theorem listProds_append {X Q : Type} [Fintype X] [DecidableEq X]
    (L₁ L₂ : List (KFam X × Finset Q)) {M : Matrix X X ℂ} (hM : M ∈ listProds (L₁ ++ L₂)) :
    ∃ M₁ ∈ listProds L₁, ∃ M₂ ∈ listProds L₂, M = M₂ * M₁ := by
  induction L₁ generalizing M with
  | nil => exact ⟨1, rfl, M, hM, (Matrix.mul_one M).symm⟩
  | cons g L₁ ih =>
    obtain ⟨k, M', hM', rfl⟩ := hM
    obtain ⟨M₁, h₁, M₂, h₂, rfl⟩ := ih hM'
    exact ⟨M₁ * g.1.op k, ⟨k, M₁, h₁, rfl⟩, M₂, h₂, Matrix.mul_assoc _ _ _⟩

/-- The basis-state map of the `CNOT`s from the qubit `s` onto the record bits `q` with `P q`. -/
def cpP (s : Fin 3 × Fin 7) (P : RIdx → Prop) [DecidablePred P] (σ : Reg) : Reg :=
  Sum.elim (σ ∘ Sum.inl) fun q => σ (Sum.inr q) + if P q then σ (Sum.inl s) else 0

/-- The `CNOT`s from a qubit onto record bits are an involution. -/
theorem cpP_cpP (s : Fin 3 × Fin 7) (P : RIdx → Prop) [DecidablePred P] (σ : Reg) :
    cpP s P (cpP s P σ) = σ := by
  funext x
  rcases x with a | q
  · rfl
  · simp only [cpP, Sum.elim_inr, Function.comp_apply, Sum.elim_inl, add_assoc]
    split_ifs
    · rw [f2_add_self', add_zero]
    · rw [add_zero, add_zero]

/-- **The `CNOT`s from a qubit onto a list of distinct record bits** compose to one basis-state
map. -/
theorem eq_of_mem_listProds_copy (s : Fin 3 × Fin 7) (S : RIdx → Finset ECQ) {l : List RIdx}
    (hl : l.Nodup) {M : Matrix Reg Reg ℂ}
    (hM : M ∈ listProds (l.map fun q => (KFam.unitFam (copyOp s q), S q))) :
    M = DepthOne.permM (cpP s (· ∈ l)) := by
  induction l generalizing M with
  | nil =>
    rw [show M = 1 from hM, ← DepthOne.permM_id]
    congr 1
    funext σ x
    rcases x with a | q <;> simp [cpP]
  | cons q l ih =>
    obtain ⟨k, M', hM', rfl⟩ := hM
    have hq : q ∉ l := (List.nodup_cons.1 hl).1
    change M' * copyOp s q = _
    rw [ih (List.nodup_cons.1 hl).2 hM', copyOp, permM_mul]
    congr 1
    funext σ x
    rcases x with a | q'
    · simp [cpP, copyMap]
    · by_cases h : q' = q
      · subst h
        simp [cpP, copyMap, hq]
      · simp [cpP, copyMap, h]

/-- **The resets of a list of distinct record bits** compose to the product of the resets, for
the values found on the bits. -/
theorem exists_eq_of_mem_listProds_reset (S : RIdx → Finset ECQ) {l : List RIdx} (hl : l.Nodup)
    {M : Matrix Reg Reg ℂ} (hM : M ∈ listProds (l.map fun q => (resetR q, S q))) :
    ∃ ρ : RIdx → F2, M = kr 1 (piKron fun q => if q ∈ l then wrF 0 (ρ q) else 1) := by
  induction l generalizing M with
  | nil =>
    refine ⟨0, ?_⟩
    rw [show M = 1 from hM]
    simp [kr_one]
  | cons q l ih =>
    obtain ⟨r0, M', hM', rfl⟩ := hM
    change F2 at r0
    have hq : q ∉ l := (List.nodup_cons.1 hl).1
    obtain ⟨ρ, rfl⟩ := ih (List.nodup_cons.1 hl).2 hM'
    refine ⟨Function.update ρ q r0, ?_⟩
    change _ * resetOp q r0 = _
    unfold resetOp
    rw [kr_mul, Matrix.mul_one, piKron_mul]
    congr 2
    funext q'
    by_cases h : q' = q
    · subst h
      simp [hq]
    · simp [h]

/-- The entries of the projection `|m⟩⟨m|` on one qubit. -/
theorem onQ_hZ_apply (s : Fin 3 × Fin 7) (m : F2) (v v' : V) :
    onQ s (hZ m) v v' = (if v s = m then 1 else 0) * (1 : Matrix V V ℂ) v v' := by
  rw [onQ, piKron_update_apply, Matrix.one_apply]
  by_cases h : v = v'
  · subst h
    simp [hZ]
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 h
    rw [ite_eq_right h, mul_zero]
    by_cases hjs : j = s
    · subst hjs
      simp [hZ, hj]
    · rw [Finset.prod_eq_zero (i := j) (by simpa using hjs) (by simp [hj]),
        mul_zero]

/-- Two bits add to `0` exactly when they are equal. -/
theorem f2_add_eq_zero_iff (a c : F2) : a + c = 0 ↔ a = c := by
  revert a c
  decide

/-- **The copies after the resets write the value of the qubit into the record bits**: the
`CNOT`s from the qubit `s` onto the reset bits `P` are `∑ m, |m⟩⟨m| ⊗ X^m` on the bits. -/
theorem permM_cpP_mul_kr (s : Fin 3 × Fin 7) (P : RIdx → Prop) [DecidablePred P]
    (ρ : RIdx → F2) :
    DepthOne.permM (cpP s P) * kr 1 (piKron fun q => if P q then wrF 0 (ρ q) else 1) =
      ∑ m : F2, kr (onQ s (hZ m)) (piKron fun q => if P q then wrF m (ρ q) else 1) := by
  ext σ τ
  rw [permM_mul_apply_of_invol (cpP_cpP s P), Matrix.sum_apply]
  simp only [kr_apply, onQ_hZ_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  have h1 : cpP s P σ ∘ Sum.inl = σ ∘ Sum.inl := rfl
  rw [h1]
  refine congrArg (_ * ·) ?_
  simp only [piKron_apply]
  refine Finset.prod_congr rfl fun q _ => ?_
  simp only [cpP, Function.comp_apply, Sum.elim_inr]
  by_cases hq : P q
  · simp only [hq, ite_true, wrF, Matrix.of_apply, f2_add_eq_zero_iff]
  · rw [ite_eq_right hq, ite_eq_right hq, ite_eq_right hq, add_zero]

/-- The seven copies of a record are distinct record bits. -/
theorem regOf_injective (t : ℕ) : Function.Injective (regOf t) := fun _ _ h =>
  congrArg (fun q : RIdx => q.2.2) h

/-- A record bit of the measurement `t` is the copy of its index. -/
theorem regOf_eq {t : ℕ} {q : RIdx} (h : idxR q = t) : regOf t q.2.2 = q := by
  obtain ⟨a, b, i⟩ := q
  have ha := a.isLt
  have hb := b.isLt
  simp only [idxR] at h
  simp only [regOf, fin7, Prod.mk.injEq, and_true]
  split_ifs with h7 <;> exact ⟨Fin.ext (by simp; omega), Fin.ext (by simp; omega)⟩

/-- The copies of the record of the measurement `t` are the record bits `q` with
`idxR q = t`. -/
theorem mem_map_regOf {t : ℕ} (ht : t < 14) (q : RIdx) :
    q ∈ (List.finRange 7).map (regOf t) ↔ idxR q = t := by
  constructor
  · intro h
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
    exact idxR_regOf ht i
  · intro h
    exact List.mem_map.2 ⟨q.2.2, List.mem_finRange _, regOf_eq h⟩

/-- **The circuit replacing a measurement is the sum over the outcomes of the Kraus operators of
the measurement**: every product of one Kraus operator per location of `measSub xb t` is
`∑ m, |m⟩⟨m| H^xb ⊗ |m…m⟩⟨r|` for the values `r` found on the copies of the record. -/
theorem listProds_measSub (xb : Bool) {t : ℕ} (ht : t < 14) :
    listProds (measSub xb t) ⊆ Set.range fun r : Fin 7 → F2 =>
      ∑ m : F2, kr (piKron (Function.update (fun _ => 1) (sV t) (if xb then hX m else hZ m)))
        (piKron fun q => if idxR q = t then wrF m (r q.2.2) else 1) := by
  intro M hM
  obtain ⟨M₁, h₁, MC, hC, rfl⟩ := listProds_append _ _ hM
  obtain ⟨MH, hH, MR, hR, rfl⟩ := listProds_append _ _ h₁
  have hnd : ((List.finRange 7).map (regOf t)).Nodup :=
    (List.nodup_finRange 7).map (regOf_injective t)
  rw [show (List.finRange 7).map (fun i => (KFam.unitFam (copyOp (sV t) (regOf t i)),
      ({sV t} : Finset (Fin 3 × Fin 7)).disjSum {regOf t i})) =
      ((List.finRange 7).map (regOf t)).map (fun q => (KFam.unitFam (copyOp (sV t) q),
        ({sV t} : Finset (Fin 3 × Fin 7)).disjSum {q})) by rw [List.map_map]; rfl] at hC
  rw [show (List.finRange 7).map (fun i => (resetR (regOf t i),
      (∅ : Finset (Fin 3 × Fin 7)).disjSum {regOf t i})) =
      ((List.finRange 7).map (regOf t)).map (fun q => (resetR q,
        (∅ : Finset (Fin 3 × Fin 7)).disjSum {q})) by rw [List.map_map]; rfl] at hR
  rw [eq_of_mem_listProds_copy _ _ hnd hC]
  obtain ⟨ρ, rfl⟩ := exists_eq_of_mem_listProds_reset _ hnd hR
  refine ⟨fun i => ρ (regOf t i), ?_⟩
  rw [← Matrix.mul_assoc, permM_cpP_mul_kr, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hB : (piKron fun q => if q ∈ (List.finRange 7).map (regOf t) then wrF m (ρ q) else 1) =
      piKron fun q => if idxR q = t then wrF m (ρ (regOf t q.2.2)) else 1 := by
    congr 1
    funext q
    by_cases h : idxR q = t
    · rw [ite_eq_left ((mem_map_regOf ht q).2 h), ite_eq_left h, regOf_eq h]
    · rw [ite_eq_right (fun h' => h ((mem_map_regOf ht q).1 h')), ite_eq_right h]
  rw [hB]
  cases xb
  · change MH ∈ listProds [] at hH
    rw [show MH = 1 from hH, Matrix.mul_one]
    rfl
  · have hMH : MH = hadS (sV t) := by
      obtain ⟨k, M', hM', rfl⟩ := hH
      rw [show M' = 1 from hM', Matrix.one_mul]
      rfl
    rw [hMH, hadS, kr_mul, Matrix.mul_one, onQ_mul_onQ, ← hX_eq]
    rfl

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
