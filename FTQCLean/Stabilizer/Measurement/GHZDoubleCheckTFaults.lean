/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Measurement.GHZDoubleCheckTri7
import FTQCLean.Semantics.CircuitBridge

/-!
# Single faults in the double check with `T` gates

The double check of Gidney–Shutty–Jones (arXiv:2409.17595, §3, figure `cat-check-d3`) applies
`T†` to the data, runs a Clifford core (partners prepared in `|+⟩`, the folding controlled-NOT
gates, the root measured in `X`, the same gates in reverse order, the partners measured in `X`)
and applies `T` again. As an operator on the thirteen qubits, a branch of the check is
`T_D K T_D†`, where `T_D` is `T = diag(1, ω)` on every data qubit and `K` is a branch of the
Clifford core.

**Kraus form of a core fault.** Let a Pauli fault `E` occur at any step of the core. The
library's Hilbert-space semantics of flat Clifford circuits (`FlatCircuit.toFaultedQICCircuit`)
writes the faulted branch of the core as `P K_{r + s}`, where `P` is `E` propagated through the
rest of the core and `s` the flips of the record. Conjugating by `T_D`
(`conj_toFaultedQICCircuit_kraus`), the faulted branch of the `T` check is
`(T_D P T_D†) · T_D K_{r+s} T_D†`: the fault reaches the output as the `T`-conjugate of its
Clifford propagation, followed by the fault-free `T` check at the shifted record. The
`T`-conjugate of a Pauli operator `P` (`tLayer_conj_toMatrix_of_x_zero`,
`tLayer_conj_toMatrix_of_x_one`) is
* `P` itself when the `X` part of `P` vanishes on the data;
* `(P X_D) · H̄_XY` when the `X` part of `P` is `1` on every data qubit, with
  `H̄_XY = H_XY^{⊗D}` (`hbarXY`, entries `hbarXY_apply`), so that `P X_D` has no `X` part on
  the data;
* a superposition of `2^{|A|}` Pauli operators otherwise, `A` the data part of the `X` support
  (`GHZDoubleCheckT.hxyM_eq` on each qubit of `A`).
`Z`-type operators commute with `T_D`, so a `P` anticommuting with a face check `Z(f)` gives a
`T_D P T_D†` anticommuting with `Z(f)` (`tLayer_conj_anticomm_ofZ`).

**The enumeration** (`classify_all`, by `decide +kernel` on bit masks, with the propagation
`MaskFlip.propMask` justified by `MaskFlip.toSymp_cliffordBetween_length`): every single fault of
the core, any single-qubit Pauli before any of its `37` steps or after the last, and any
two-qubit Pauli after any of its `24` controlled-NOT gates, either
1. flips a detector of the core (the root outcome against the preparations of four partners,
   or a partner flag against its preparation), or
2. propagates to a `P` anticommuting with a face check `Z(f)`, or
3. propagates to a `P` whose data `X` part is `0` or all of the data, and whose data `Z` part
   either anticommutes with a face check `X(f)` or lies in the span of the faces.
The trichotomy is `tCheck_single_fault`. In case 3 the `T`-conjugate is `Z(b)` or
`Z(b) H̄_XY` on the data, up to a Pauli operator on the partners: a face check `X(f)` with
`b · f = 1` flips on the code space, and for `b` in the face span `Z(b)` is a stabilizer; that
`H̄_XY` then acts on the checked state by its eigenvalue is the noiseless analysis excluded
below.

**Scope restriction (faults of the core):** the faults are the Pauli faults strictly between the
`T†` and `T` layers; a Pauli fault before `T†` or after `T` on a data qubit is the non-Pauli
`T† P T` or `T P T†` inside the core. The noiseless analysis of the `T` check, that the branch
`T_D K_r T_D†` applied to a code state with the partners in `|+⟩` gives the eigenprojection of
`H̄_XY`, and the postselection statistics, are not formalized here
(`docs/paper-gaps/gsj24_transversal_hxy.tex`).

Source: C. Gidney, N. Shutty, C. Jones, *Magic state cultivation: growing T states as cheap as
CNOT gates*, arXiv:2409.17595, §3 and the figure `cat-check-d3` ("Replace `S` gates with `T`
gates (and `S†` with `T†`) to double-check `T|+⟩`").
-/

open Matrix FTQCLean.Cert MaskFlip FTQCLean.Semantics ComplexConjugate

namespace MaskFlip

variable {n : ℕ}

/-- The masks of a Pauli error injected before step `t`, propagated through the gates of the rest
of the circuit to its end (Gottesman, Table 6.1, applied gate by gate). -/
def propMask : List (MInstr n) → ℕ → ℕ × ℕ → ℕ × ℕ
  | [], _, s => s
  | .gate g :: l, 0, s => propMask l 0 (gateStep g s)
  | .gate _ :: l, t + 1, s => propMask l t s
  | .mpp _ _ :: l, 0, s => propMask l 0 s
  | .mpp _ _ :: l, t + 1, s => propMask l t s

/-- **Propagation on masks**: the Clifford operators of the circuit from step `t` to its end
send a Pauli error with masks `s` to the error with masks `propMask l t s`. -/
theorem toSymp_cliffordBetween_length (l : List (MInstr n)) (t : ℕ) (ht : t ≤ l.length)
    (E : Pauli (Fin n)) (s : ℕ × ℕ) (hE : E.toSymp = sympOf n s) :
    ((toFlat l).cliffordBetween t (toFlat l).length E).toSymp = sympOf n (propMask l t s) := by
  induction l generalizing t E s with
  | nil =>
    have h0 : t = 0 := Nat.le_zero.1 ht
    subst h0
    rw [propMask, show (toFlat ([] : List (MInstr n))).length = 0 from rfl,
      FlatCircuit.cliffordBetween_self]
    exact hE
  | cons i l ih =>
    cases i with
    | gate g =>
      cases t with
      | zero =>
        have h := ih 0 (Nat.zero_le _) (g.toPauliAut E) (gateStep g s)
          (by rw [CliffordGate.toPauliAut_apply]; exact toSymp_apply_gate g hE)
        rw [propMask, ← h]
        change ((FlatCircuit.cliffordBetween (.gate g :: toFlat l) 0
          ((toFlat l).length + 1)) E).toSymp = _
        rw [FlatCircuit.cliffordBetween_cons_zero]
        rfl
      | succ t =>
        rw [propMask, ← ih t (by simpa using ht) E s hE]
        change ((FlatCircuit.cliffordBetween (.gate g :: toFlat l) (t + 1)
          ((toFlat l).length + 1)) E).toSymp = _
        rw [FlatCircuit.cliffordBetween_cons_succ]
    | mpp mx mz =>
      cases t with
      | zero =>
        rw [propMask, ← ih 0 (Nat.zero_le _) E s hE]
        change ((FlatCircuit.cliffordBetween (.mpp (maskPauli n mx mz) :: toFlat l) 0
          ((toFlat l).length + 1)) E).toSymp = _
        rw [FlatCircuit.cliffordBetween_cons_zero]
        simp only [CircuitInstr.toPauliAut_mpp, mul_one]
      | succ t =>
        rw [propMask, ← ih t (by simpa using ht) E s hE]
        change ((FlatCircuit.cliffordBetween (.mpp (maskPauli n mx mz) :: toFlat l) (t + 1)
          ((toFlat l).length + 1)) E).toSymp = _
        rw [FlatCircuit.cliffordBetween_cons_succ]

end MaskFlip

namespace FlatCircuit

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The fault assignment with the single Pauli fault `E` before step `t`. -/
def singleFault (c : FlatCircuit ι) (t : Fin (c.length + 1)) (E : Pauli ι) :
    Fin (c.length + 1) → Pauli ι :=
  Function.update 1 t E

/-- A single fault `E` before step `t` propagates to the end of the circuit as
`cliffordBetween t c.length E`. -/
theorem toSymp_cumErr_singleFault (c : FlatCircuit ι) (t : Fin (c.length + 1)) (E : Pauli ι) :
    (c.cumErr (singleFault c t E) (Fin.last c.length)).toSymp =
      (c.cliffordBetween t c.length E).toSymp := by
  rw [toSymp_cumErr, Finset.sum_eq_single t]
  · simp [singleFault]
  · intro t' _ ht'
    simp [singleFault, Function.update_of_ne ht']
  · intro h
    exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using Nat.lt_succ_iff.1 t.isLt⟩)
      h

/-- The record flips of a single fault are its flip vector. -/
theorem recordShift_singleFault (c : FlatCircuit ι) (t : Fin (c.length + 1)) (E : Pauli ι) :
    c.recordShift (singleFault c t E) 0 = c.pauliFlipVec t E := by
  rw [recordShift_eq_sum_pauliFlipVec, add_zero, Finset.sum_eq_single t]
  · simp [singleFault]
  · intro t' _ ht'
    simp [singleFault, Function.update_of_ne ht']
  · simp

/-- **Conjugated Kraus form**: for a unitary `W`, the branch `W K^{faults}_p W†` of a flat
Clifford circuit conjugated by `W` is the `W`-conjugate of the propagated fault times the
fault-free branch, conjugated by `W`, at the shifted record. -/
theorem conj_toFaultedQICCircuit_kraus (c : FlatCircuit ι) (faults : Fin (c.length + 1) → Pauli ι)
    (W : Matrix (ι → F2) (ι → F2) ℂ) (hW : Wᴴ * W = 1)
    (p : (toFaultedQICCircuit c faults).Index) :
    W * (toFaultedQICCircuit c faults).kraus StabGate.ev p * Wᴴ =
      (W * Pauli.toMatrix (cumErr c faults (Fin.last c.length)) * Wᴴ) *
        (W * branchOp c (rawFaultedReadout c faults p + recordShift c faults 0) * Wᴴ) := by
  rw [toFaultedQICCircuit_kraus_eq]
  calc W * (Pauli.toMatrix (cumErr c faults (Fin.last c.length)) *
          branchOp c (rawFaultedReadout c faults p + recordShift c faults 0)) * Wᴴ
      = W * Pauli.toMatrix (cumErr c faults (Fin.last c.length)) * (Wᴴ * W) *
          branchOp c (rawFaultedReadout c faults p + recordShift c faults 0) * Wᴴ := by
        rw [hW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

end FlatCircuit

namespace GHZDoubleCheckT

section TLayer

variable {Q : Type*} [Fintype Q] [DecidableEq Q] (D : Finset Q) {ω : ℂ}

/-- The layer of `T = diag(1, ω)` gates on the qubits of `D`. -/
noncomputable def tLayer (ω : ℂ) : Matrix (Q → F2) (Q → F2) ℂ :=
  diagonal fun x => ∏ q ∈ D, if x q = 1 then ω else 1

/-- The phase `∏_{q ∈ D} (ω if s_q = 0, ω̄ if s_q = 1)`. -/
noncomputable def hxyPhase (ω : ℂ) (s : Q → F2) : ℂ :=
  ∏ q ∈ D, if s q = 0 then ω else conj ω

/-- `X` on every qubit of `D`. -/
def xOn : Pauli Q := GenPauli.ofX fun q => if q ∈ D then 1 else 0

/-- `H̄_XY = H_XY^{⊗D}` with `H_XY = T X T† = [[0, ω̄], [ω, 0]]` (Gidney–Shutty–Jones,
arXiv:2409.17595, §3): `X` on `D` followed by the phase `hxyPhase`. -/
noncomputable def hbarXY (ω : ℂ) : Matrix (Q → F2) (Q → F2) ℂ :=
  Pauli.toMatrix (xOn D) * diagonal (hxyPhase D ω)

/-- The entries of `H̄_XY`: `|s⟩ ↦ (∏_{q ∈ D} (ω if s_q = 0, ω̄ if s_q = 1)) |s + 1_D⟩`, the
tensor power of `H_XY |0⟩ = ω |1⟩`, `H_XY |1⟩ = ω̄ |0⟩` on `D`. -/
theorem hbarXY_apply (t s : Q → F2) :
    hbarXY D ω t s = if t = s + (fun q => if q ∈ D then 1 else 0) then hxyPhase D ω s else 0 := by
  rw [hbarXY, mul_diagonal, Pauli.toMatrix_apply]
  simp [xOn]

theorem tLayer_conj_apply (M : Matrix (Q → F2) (Q → F2) ℂ) (t s : Q → F2) :
    (tLayer D ω * M * (tLayer D ω)ᴴ) t s =
      (∏ q ∈ D, if t q = 1 then ω else 1) * M t s *
        conj (∏ q ∈ D, if s q = 1 then ω else 1) := by
  rw [tLayer, diagonal_conjTranspose, mul_diagonal, diagonal_mul]
  rfl

omit [Fintype Q] [DecidableEq Q] in
theorem prod_mul_conj_prod (hu : conj ω * ω = 1) (s : Q → F2) :
    (∏ q ∈ D, if s q = 1 then ω else 1) * conj (∏ q ∈ D, if s q = 1 then ω else 1) = 1 := by
  rw [map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun q _ => ?_
  split_ifs
  · rw [mul_comm]; exact hu
  · simp

/-- `T_D` is unitary when `|ω| = 1`. -/
theorem tLayer_conjTranspose_mul (hu : conj ω * ω = 1) : (tLayer D ω)ᴴ * tLayer D ω = 1 := by
  rw [tLayer, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext s
  rw [mul_comm]
  exact prod_mul_conj_prod D hu s

/-- The `T`-conjugate of a Pauli operator without `X` part on `D` is the operator itself. -/
theorem tLayer_conj_toMatrix_of_x_zero (hu : conj ω * ω = 1) (P : Pauli Q)
    (hP : ∀ q ∈ D, P.x q = 0) :
    tLayer D ω * Pauli.toMatrix P * (tLayer D ω)ᴴ = Pauli.toMatrix P := by
  ext t s
  rw [tLayer_conj_apply, Pauli.toMatrix_apply]
  split_ifs with h
  · have ht : (∏ q ∈ D, if t q = 1 then ω else 1) = ∏ q ∈ D, if s q = 1 then ω else 1 :=
      Finset.prod_congr rfl fun q hq => by rw [h, Pi.add_apply, hP q hq, add_zero]
    rw [ht, mul_comm, ← mul_assoc, mul_comm _ (∏ q ∈ D, _), prod_mul_conj_prod D hu, one_mul]
  · simp

/-- **The `T`-conjugate of a Pauli operator whose `X` part is `1` on `D`** is the operator
followed by the phase of `H̄_XY`: `T_D P T_D† = P · diag(hxyPhase)`. -/
theorem tLayer_conj_toMatrix_of_x_one_eq_mul_diagonal (P : Pauli Q)
    (hP : ∀ q ∈ D, P.x q = 1) :
    tLayer D ω * Pauli.toMatrix P * (tLayer D ω)ᴴ =
      Pauli.toMatrix P * diagonal (hxyPhase D ω) := by
  ext t s
  rw [tLayer_conj_apply, mul_diagonal, Pauli.toMatrix_apply]
  split_ifs with h
  · have hph : (∏ q ∈ D, if t q = 1 then ω else 1) * conj (∏ q ∈ D, if s q = 1 then ω else 1) =
        hxyPhase D ω s := by
      rw [map_prod, ← Finset.prod_mul_distrib, hxyPhase]
      refine Finset.prod_congr rfl fun q hq => ?_
      rw [h, Pi.add_apply, hP q hq]
      generalize s q = b
      rcases (show ∀ b : F2, b = 0 ∨ b = 1 by decide) b with hb | hb
      · simp [hb]
      · simp [hb, show (1 : F2) + 1 = 0 from rfl]
    rw [← hph]
    ring
  · simp

theorem xOn_mul_xOn : xOn D * xOn D = 1 := by
  ext q <;> simp [xOn, GenPauli.ofX]
  split_ifs <;> rfl

/-- **The `T`-conjugate of a Pauli operator whose `X` part is `1` on `D`**:
`T_D P T_D† = (P X_D) · H̄_XY`, where `P X_D` has no `X` part on `D`. -/
theorem tLayer_conj_toMatrix_of_x_one (P : Pauli Q)
    (hP : ∀ q ∈ D, P.x q = 1) :
    tLayer D ω * Pauli.toMatrix P * (tLayer D ω)ᴴ =
      Pauli.toMatrix (P * xOn D) * hbarXY D ω := by
  rw [tLayer_conj_toMatrix_of_x_one_eq_mul_diagonal D P hP, hbarXY, ← Matrix.mul_assoc,
    ← map_mul, mul_assoc, xOn_mul_xOn, mul_one]

theorem x_mul_xOn_eq_zero (P : Pauli Q) (hP : ∀ q ∈ D, P.x q = 1) :
    ∀ q ∈ D, (P * xOn D).x q = 0 := by
  intro q hq
  simp [xOn, GenPauli.ofX, hP q hq, hq]
  rfl

/-- `Z`-type operators commute with `T_D`, so a Pauli operator anticommuting with `Z(c)` has a
`T`-conjugate anticommuting with `Z(c)`. -/
theorem tLayer_conj_anticomm_ofZ (hu : conj ω * ω = 1) (P : Pauli Q) (c : Q → F2)
    (h : Symp.form P.toSymp (GenPauli.ofZ c : Pauli Q).toSymp = 1) :
    (tLayer D ω * Pauli.toMatrix P * (tLayer D ω)ᴴ) * Pauli.toMatrix (GenPauli.ofZ c) =
      -(Pauli.toMatrix (GenPauli.ofZ c) * (tLayer D ω * Pauli.toMatrix P * (tLayer D ω)ᴴ)) := by
  have hZ := tLayer_conj_toMatrix_of_x_zero D hu (GenPauli.ofZ c) fun q _ => rfl
  have hW := tLayer_conjTranspose_mul D hu
  have hanti := Pauli.toMatrix_mul_eq_neg_iff.2 h
  set W := tLayer D ω
  calc W * Pauli.toMatrix P * Wᴴ * Pauli.toMatrix (GenPauli.ofZ c)
      = W * Pauli.toMatrix P * Wᴴ * (W * Pauli.toMatrix (GenPauli.ofZ c) * Wᴴ) := by rw [hZ]
    _ = W * (Pauli.toMatrix P * Pauli.toMatrix (GenPauli.ofZ c)) * Wᴴ := by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Wᴴ W, hW, Matrix.one_mul]
    _ = -(W * (Pauli.toMatrix (GenPauli.ofZ c) * Pauli.toMatrix P) * Wᴴ) := by
        rw [hanti, Matrix.mul_neg, Matrix.neg_mul]
    _ = -(W * Pauli.toMatrix (GenPauli.ofZ c) * Wᴴ * (W * Pauli.toMatrix P * Wᴴ)) := by
        apply congrArg (fun M => -M)
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Wᴴ W, hW, Matrix.one_mul]
    _ = _ := by rw [hZ]

end TLayer

open GHZDoubleCheck

/-! ### The Clifford core of the check and its single faults -/

/-- **The Clifford core of the double check** (Gidney–Shutty–Jones, arXiv:2409.17595, §3,
figure `cat-check-d3`): the partners prepared in `|+⟩` (measurements of `X`), the folding gates,
the root measured in `X`, the folding gates in reverse order, the partners measured in `X`. The
check with `T` gates is `T_D` times this core times `T_D†`. -/
def core : List (MInstr 13) :=
  partnerPrep ++ foldGates ++ [.mpp (2 ^ 5) 0] ++ foldGates.reverse ++ partnerPrep

/-- The flat circuit of the core. -/
abbrev cc : FlatCircuit (Fin 13) := toFlat core

theorem length_cc : cc.length = 37 := by decide

theorem numMeas_cc : cc.numMeas = 13 := by decide

/-- The data qubits of the grid, as a finite set. -/
def dataSet : Finset (Fin 13) := dataList.toFinset

/-- The position in `core` of the `k`-th controlled-NOT gate. -/
def corePos (k : Fin 24) : ℕ := if k.val < 12 then 6 + k.val else 7 + k.val

/-- `corePos` and `cxPair` locate the controlled-NOT gates of the core. -/
theorem cnotPair_corePos (k : Fin 24) : (core[corePos k]?).bind cnotPair? = some (cxPair k) := by
  revert k; decide +kernel

/-- **The single faults of the core**: a single-qubit Pauli `τ` on qubit `q` before step `t`
(`t = 37`: after the last step), and a two-qubit Pauli on the control and target of the `k`-th
controlled-NOT gate right after it. -/
inductive CoreMech where
  /-- A single-qubit Pauli `τ` on qubit `q` before step `t`. -/
  | one (t : Fin 38) (q : Fin 13) (τ : SinglePauliType) : CoreMech
  /-- The two-qubit Pauli `a ⊗ b` after the `k`-th controlled-NOT gate. -/
  | two (k : Fin 24) (a b : Option SinglePauliType) : CoreMech
  deriving DecidableEq, Fintype

/-- The step of a fault. -/
def CoreMech.stepN : CoreMech → ℕ
  | .one t _ _ => t.val
  | .two k _ _ => corePos k + 1

theorem CoreMech.stepN_le (μ : CoreMech) : μ.stepN ≤ core.length := by
  have hl : core.length = 37 := by decide
  rw [hl]
  cases μ with
  | one t _ _ => exact Nat.lt_succ_iff.1 t.isLt
  | two k _ _ => simp only [stepN, corePos]; split_ifs <;> omega

/-- The step of a fault, in `Fin (cc.length + 1)`. -/
def CoreMech.step (μ : CoreMech) : Fin (cc.length + 1) :=
  ⟨μ.stepN, Nat.lt_succ_of_le (by simpa [cc, toFlat] using μ.stepN_le)⟩

/-- The Pauli operator of a fault. -/
def CoreMech.pauli : CoreMech → Pauli (Fin 13)
  | .one _ q τ => τ.toPauli q
  | .two k a b => optPauli (cxPair k).1 a * optPauli (cxPair k).2 b

/-- The masks of the Pauli operator of a fault. -/
def CoreMech.masks : CoreMech → ℕ × ℕ
  | .one _ q τ => spMask q τ
  | .two k a b => Nat.xorPair (optMask (cxPair k).1 a) (optMask (cxPair k).2 b)

theorem CoreMech.toSymp_pauli (μ : CoreMech) : μ.pauli.toSymp = sympOf 13 μ.masks := by
  cases μ with
  | one t q τ => exact toSymp_toPauli q τ
  | two k a b =>
    simp only [pauli, masks, GenPauli.toSymp_mul, toSymp_optPauli, Nat.xorPair, sympOf_xor]

/-- The detectors of the core: the root outcome against the preparations of the partners
`12, 9, 6, 1` (its value is the eigenvalue of the checked state, a constant), and each partner
flag against its preparation (Gidney–Shutty–Jones, arXiv:2409.17595, figure `cat-check-d3`). -/
def coreDetMask : Option (Fin 6) → ℕ
  | none => bits [0, 1, 4, 5, 6]
  | some k => bits [k.val, 7 + k.val]

/-- The masks of the eight elements of the span of the faces. -/
def faceSpanMasks : List ℕ :=
  [0, faceMask 0, faceMask 1, faceMask 2, faceMask 0 ^^^ faceMask 1, faceMask 0 ^^^ faceMask 2,
    faceMask 1 ^^^ faceMask 2, faceMask 0 ^^^ faceMask 1 ^^^ faceMask 2]

/-- Some detector of the core flips. -/
def recDet (fl : ℕ) : Bool :=
  dotNat 13 (coreDetMask none) fl || (List.finRange 6).any fun k => dotNat 13 (coreDetMask k) fl

/-- The mask has odd overlap with some face. -/
def faceOdd (x : ℕ) : Bool := (List.finRange 3).any fun f => dotNat 13 x (faceMask f)

/-- The mask vanishes on the data. -/
def dataZero (x : ℕ) : Bool := dataList.all fun q => !x.testBit q

/-- The mask is `1` on every data qubit. -/
def dataAll (x : ℕ) : Bool := dataList.all fun q => x.testBit q

/-- On the data, the mask agrees with an element of the span of the faces. -/
def inFaceSpan (z : ℕ) : Bool :=
  faceSpanMasks.any fun m => dataList.all fun q => z.testBit q == m.testBit q

/-- The classification of a fault on masks: a detector flips, or the propagated error
anticommutes with a face check `Z(f)`, or its data `X` part is `0` or `1` and its data `Z` part
anticommutes with a face check `X(f)` or lies in the face span. -/
def classify (μ : CoreMech) : Bool :=
  let s := propMask core μ.stepN μ.masks
  recDet (flips core μ.stepN μ.masks) || faceOdd s.1 ||
    ((dataZero s.1 || dataAll s.1) && (faceOdd s.2 || inFaceSpan s.2))

/-- **The enumeration** (Gidney–Shutty–Jones, arXiv:2409.17595, §3, `T` form of figure
`cat-check-d3`): every single fault of the core is classified. -/
theorem classify_all : ∀ μ : CoreMech, classify μ = true := by
  decide +kernel

/-- The `T` check with the single fault `μ`: `T_D` times the faulted core times `T_D†`. -/
noncomputable def tCheck (ω : ℂ) (μ : CoreMech)
    (p : (FlatCircuit.toFaultedQICCircuit cc (cc.singleFault μ.step μ.pauli)).Index) :
    Matrix (Fin 13 → F2) (Fin 13 → F2) ℂ :=
  tLayer dataSet ω *
    (FlatCircuit.toFaultedQICCircuit cc (cc.singleFault μ.step μ.pauli)).kraus StabGate.ev p *
    (tLayer dataSet ω)ᴴ

/-- The fault-free `T` check on the record `r`. -/
noncomputable def tBranch (ω : ℂ) (r : Fin cc.numMeas → F2) :
    Matrix (Fin 13 → F2) (Fin 13 → F2) ℂ :=
  tLayer dataSet ω * FlatCircuit.branchOp cc r * (tLayer dataSet ω)ᴴ

/-- The face check `Z(f)` or `X(f)` as a vector. -/
def faceVec (f : Fin 3) : Fin 13 → F2 := vecOfMask 13 (faceMask f)

theorem mem_dataSet {q : Fin 13} : q ∈ dataSet ↔ q ∈ dataList := List.mem_toFinset

theorem faceOdd_spec {x : ℕ} (h : faceOdd x = true) : ∃ f, vecOfMask 13 x ⬝ᵥ faceVec f = 1 := by
  obtain ⟨f, -, hf⟩ := List.any_eq_true.1 h
  refine ⟨f, ?_⟩
  have := dotNat_eq_dotProduct 13 x (faceMask f)
  simp only [hf, ↓reduceIte] at this
  exact this.symm

theorem dataZero_spec {x : ℕ} (h : dataZero x = true) : ∀ q ∈ dataSet, vecOfMask 13 x q = 0 := by
  intro q hq
  have := List.all_eq_true.1 h q (mem_dataSet.1 hq)
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at this
  simp [vecOfMask_apply, this]

theorem dataAll_spec {x : ℕ} (h : dataAll x = true) : ∀ q ∈ dataSet, vecOfMask 13 x q = 1 := by
  intro q hq
  have := List.all_eq_true.1 h q (mem_dataSet.1 hq)
  simp [vecOfMask_apply, this]

theorem inFaceSpan_spec {z : ℕ} (h : inFaceSpan z = true) :
    ∃ m ∈ faceSpanMasks, ∀ q ∈ dataSet, vecOfMask 13 z q = vecOfMask 13 m q := by
  obtain ⟨m, hm, hz⟩ := List.any_eq_true.1 h
  refine ⟨m, hm, fun q hq => ?_⟩
  have := List.all_eq_true.1 hz q (mem_dataSet.1 hq)
  simp only [beq_iff_eq] at this
  simp [vecOfMask_apply, this]

/-- The propagated error of a single core fault has the masks `propMask core μ.stepN μ.masks`. -/
theorem toSymp_cumErr (μ : CoreMech) :
    (cc.cumErr (cc.singleFault μ.step μ.pauli) (Fin.last cc.length)).toSymp =
      sympOf 13 (propMask core μ.stepN μ.masks) := by
  rw [FlatCircuit.toSymp_cumErr_singleFault, show (μ.step : ℕ) = μ.stepN from rfl]
  have h := toSymp_cliffordBetween_length core μ.stepN μ.stepN_le μ.pauli μ.masks
    μ.toSymp_pauli
  convert h using 3

/-- **Single faults of the double check with `T` gates** (Gidney–Shutty–Jones,
arXiv:2409.17595, §3, figure `cat-check-d3` with `S` replaced by `T`). Let `μ` be a single Pauli
fault of the Clifford core, `P` its propagation to the end of the core and `s` its record flips.
Then on every branch the faulted `T` check is `(T_D P T_D†) · tBranch (r + s)`, and
1. a detector of the core flips, or
2. `P` anticommutes with a face check `Z(f)` (and so does `T_D P T_D†`,
   `tLayer_conj_anticomm_ofZ`), or
3. the `X` part of `P` is `0` or `1` on every data qubit, so that `T_D P T_D†` is `P` or
   `(P X_D) H̄_XY` (`tLayer_conj_toMatrix_of_x_zero`, `tLayer_conj_toMatrix_of_x_one`), and the
   `Z` part of `P` either has odd overlap with a face or agrees on the data with an element of
   the span of the faces.

**Scope restriction (faults of the core):** faults between the `T†` and `T` layers; the
noiseless action of `tBranch` on code states is not formalized
(`docs/paper-gaps/gsj24_transversal_hxy.tex`). -/
theorem tCheck_single_fault (ω : ℂ) (hu : conj ω * ω = 1) (μ : CoreMech) :
    let P := cc.cumErr (cc.singleFault μ.step μ.pauli) (Fin.last cc.length)
    let s := cc.recordShift (cc.singleFault μ.step μ.pauli) 0
    (∀ p, tCheck ω μ p = (tLayer dataSet ω * Pauli.toMatrix P * (tLayer dataSet ω)ᴴ) *
        tBranch ω (FlatCircuit.rawFaultedReadout cc (cc.singleFault μ.step μ.pauli) p + s)) ∧
      (maskMatrix cc.numMeas coreDetMask *ᵥ s ≠ 0 ∨
        (∃ f, P.x ⬝ᵥ faceVec f = 1) ∨
        (((∀ q ∈ dataSet, P.x q = 0) ∨ (∀ q ∈ dataSet, P.x q = 1)) ∧
          ((∃ f, P.z ⬝ᵥ faceVec f = 1) ∨
            ∃ m ∈ faceSpanMasks, ∀ q ∈ dataSet, P.z q = vecOfMask 13 m q))) := by
  intro P s
  refine ⟨fun p => FlatCircuit.conj_toFaultedQICCircuit_kraus cc _ _
    (tLayer_conjTranspose_mul dataSet hu) p, ?_⟩
  have hP := toSymp_cumErr μ
  have hx : P.x = vecOfMask 13 (propMask core μ.stepN μ.masks).1 := congrArg Symp.x hP
  have hz : P.z = vecOfMask 13 (propMask core μ.stepN μ.masks).2 := congrArg Symp.z hP
  have hs : s = fun m => F2.ofNatBit (flips core μ.stepN μ.masks) m.val := by
    funext m
    change cc.recordShift (cc.singleFault μ.step μ.pauli) 0 m = _
    rw [FlatCircuit.recordShift_singleFault]
    exact pauliFlipVec_eq_bitAt core μ.step μ.pauli μ.masks μ.toSymp_pauli m
  have hc := classify_all μ
  simp only [classify, Bool.or_eq_true, Bool.and_eq_true] at hc
  rcases hc with (hdet | hface) | ⟨hxd, hzd⟩
  · left
    rw [hs, ne_eq, maskMatrix_mulVec_eq_zero_iff]
    intro hall
    rw [numMeas_cc] at hall
    simp only [recDet, Bool.or_eq_true, List.any_eq_true] at hdet
    rcases hdet with h | ⟨k, -, hk⟩
    · rw [hall none] at h; exact Bool.false_ne_true h
    · rw [hall (some k)] at hk; exact Bool.false_ne_true hk
  · exact Or.inr (Or.inl (by rw [hx]; exact faceOdd_spec hface))
  · refine Or.inr (Or.inr ⟨?_, ?_⟩)
    · rw [hx]
      rcases hxd with h | h
      · exact Or.inl (dataZero_spec h)
      · exact Or.inr (dataAll_spec h)
    · rw [hz]
      rcases hzd with h | h
      · exact Or.inl (faceOdd_spec h)
      · exact Or.inr (inFaceSpan_spec h)

end GHZDoubleCheckT
