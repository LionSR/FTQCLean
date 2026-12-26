/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.GHZDoubleCheckTFaults
import FTQCLean.Machine.Schedule

/-!
# The noiseless double check with `T` gates

The double check of Gidney–Shutty–Jones (arXiv:2409.17595, §3, figure `cat-check-d3`, with `S`
replaced by `T`) is `T_D K_r T_D†`, with `K_r` the branch of the Clifford core
(`GHZDoubleCheckT.core`) at the record `r` and `T_D` the transversal `T = diag(1, ω)` on the data.

**The Clifford core.** `FlatCircuit.branchOp_append` (from `FTQCLean.Machine.Schedule`) splits
the branch operator of the core into the partner measurements, the folding gates
(`GHZDoubleCheckT.foldCirc`), the root measurement of `X_5`, the folding gates in reverse order
and the partner measurements again (`GHZDoubleCheckT.cc_eq`). The folding gates carry `X_5`
back to `X` on the data and on the partners `1, 6, 9, 12` (`foldCirc_apply_signed`,
`measProj_root_mul`), and the reversed gates undo them
(`CliffordCircuit.toMatrix_reverse_mul`). Hence `branchOp_cc_mulVec`: on a state with the
partners in `|+⟩`, the branch is zero unless every outcome but the root's is `0`, and then it is
`(v + (-1)^{r_6} X_D v)/2`.

**The `T` check.** Conjugating by `T_D` (`tBranch_mulVec`): on a state `v` with the partners in
`|+⟩`, the branch of the `T` check is zero unless every outcome but the root's is `0`, and then it
is `(v + (-1)^{r_6} H̄_XY v)/2`, the projection onto the eigenspace of the transversal
`H̄_XY = T_D X_D T_D†` (`tLayer_conj_xOn`) with eigenvalue `(-1)^{r_6}`, the partners left in
`|+⟩`. Its output is an eigenvector of `H̄_XY` (`hbarXY_mulVec_tBranch`, using
`hbarXY_mul_self`).

**Faults of the core.** In the third case of `GHZDoubleCheckT.tCheck_single_fault` (data `X`
part of the propagated fault `0` or all of the data), `tCheck_mulVec_of_x_const`: on every branch
the faulted check applied to `v` is `σ Q` applied to the output of the noiseless check at the
shifted record, with `σ = ±1` and `Q` a Pauli operator without `X` part on the data whose data
`Z` part is that of the propagated fault. By `tCheck_single_fault` that `Z` part either has odd
overlap with a face, so that the output anticommutes with a face check `X(f)` on the code space,
or lies in the span of the faces, a stabilizer.

**Data faults before `T†` or after `T`.** A fault without `X` part on the data commutes with
`T_D` and is a Pauli fault before the first or after the last step of the core
(`tLayer_conj_mul_of_x_zero`). A fault `X_q` on a data qubit before `T_D†` is
`T_D† X_q T_D = ((ω + ω̄)/2) X_q + ((ω̄ - ω)/2) X_q Z_q` before the core (`tLayer_conj_X`,
`tLayer_conj_mul_X`): the faulted branch is a combination of two branches with Pauli faults
`X_q` and `X_q Z_q` before the first step of the core.

**Scope restriction (noiseless code input):** the input is any state with the partners in
`|+⟩`; that a code state of the color code is mapped into the code space, and the postselection
statistics, are not formalized; a fault `X_q` before `T_D†` is reduced to two Pauli faults of the
core but the combination of their records is not analysed
(`docs/paper-gaps/gsj24_transversal_hxy.tex`).

Source: C. Gidney, N. Shutty, C. Jones, *Magic state cultivation: growing T states as cheap as
CNOT gates*, arXiv:2409.17595, §3 and the figure `cat-check-d3`.
-/

open Matrix FTQCLean.Cert MaskFlip FTQCLean.Semantics ComplexConjugate

namespace FlatCircuit

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The branch operator of a circuit of gates is the matrix of the gates. -/
theorem branchOp_map_gate (gs : CliffordCircuit ι)
    (r : Fin (numMeas (gs.map CircuitInstr.gate)) → F2) :
    branchOp (gs.map CircuitInstr.gate) r = CliffordCircuit.toMatrix gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    exact congrArg (· * g.toMatrix) (ih r)

/-- **Measurements of stabilizers of the state**: if `P v = v` for every measured `P`, the
branch operator at the record `r` sends `v` to `v` when `r = 0` and to `0` otherwise. -/
theorem branchOp_map_mpp_mulVec (Ps : List (Pauli ι)) (v : (ι → F2) → ℂ)
    (hv : ∀ P ∈ Ps, Pauli.toMatrix P *ᵥ v = v)
    (r : Fin (numMeas (Ps.map CircuitInstr.mpp)) → F2) :
    branchOp (Ps.map CircuitInstr.mpp) r *ᵥ v = if ∀ m, r m = 0 then v else 0 := by
  induction Ps with
  | nil =>
    rw [ite_eq_left fun m => m.elim0]
    exact Matrix.one_mulVec v
  | cons P Ps ih =>
    let n := numMeas (Ps.map CircuitInstr.mpp)
    let r' : Fin (n + 1) → F2 := r
    change (branchOp (Ps.map CircuitInstr.mpp) (fun m => r' m.succ) *
      Pauli.measProj P (r' 0)) *ᵥ v = if ∀ m, r' m = 0 then v else 0
    have hP : Pauli.measProj P (r' 0) *ᵥ v = if r' 0 = 0 then v else 0 := by
      rw [Pauli.measProj, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
        Pauli.toMatrix_signed, Matrix.smul_mulVec, hv P (List.mem_cons_self ..)]
      rcases (show ∀ b : F2, b = 0 ∨ b = 1 by decide) (r' 0) with hb | hb
      · rw [hb, ite_eq_left rfl]
        simp only [ZMod.val_zero, pow_zero, one_smul]
        rw [← two_smul ℂ v, smul_smul]
        norm_num
      · rw [hb, ite_eq_right (by decide)]
        simp [show (1 : F2).val = 1 from rfl]
    rw [← Matrix.mulVec_mulVec, hP]
    by_cases h0 : r' 0 = 0
    · rw [ite_eq_left h0, ih (fun P hP => hv P (List.mem_cons_of_mem _ hP))]
      congr 1
      apply propext
      constructor
      · intro h m
        refine Fin.cases h0 (fun m => h m) m
      · intro h m
        exact h m.succ
    · rw [ite_eq_right h0, Matrix.mulVec_zero, ite_eq_right (fun h => h0 (h 0))]

/-- The matrix of a circuit of involutions followed by the same gates in reverse order is the
identity. -/
theorem _root_.CliffordCircuit.toMatrix_reverse_mul (C : CliffordCircuit ι)
    (hC : ∀ g ∈ C, g.toMatrix * g.toMatrix = 1) :
    CliffordCircuit.toMatrix C.reverse * CliffordCircuit.toMatrix C = 1 := by
  have happ : ∀ C₁ C₂ : CliffordCircuit ι, CliffordCircuit.toMatrix (C₁ ++ C₂) =
      CliffordCircuit.toMatrix C₂ * CliffordCircuit.toMatrix C₁ := by
    intro C₁ C₂
    induction C₁ with
    | nil => exact (Matrix.mul_one _).symm
    | cons g C₁ ih =>
      change CliffordCircuit.toMatrix (C₁ ++ C₂) * g.toMatrix = _
      rw [ih, Matrix.mul_assoc]
      rfl
  induction C with
  | nil => exact Matrix.mul_one _
  | cons g C ih =>
    rw [List.reverse_cons, happ]
    change CliffordCircuit.toMatrix [g] * CliffordCircuit.toMatrix C.reverse *
      (CliffordCircuit.toMatrix C * g.toMatrix) = 1
    have hg : CliffordCircuit.toMatrix [g] = g.toMatrix := Matrix.one_mul _
    rw [hg, Matrix.mul_assoc, ← Matrix.mul_assoc (CliffordCircuit.toMatrix C.reverse),
      ih (fun h hh => hC h (List.mem_cons_of_mem _ hh)), Matrix.one_mul,
      hC g (List.mem_cons_self ..)]

end FlatCircuit

theorem Clifford.cnot_mul_self' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s t : ι} (hst : s ≠ t) : Clifford.cnot s t * Clifford.cnot s t = 1 := by
  have hC := Clifford.cnot_mem_unitaryGroup hst
  have hCH : (Clifford.cnot s t)ᴴ = Clifford.cnot s t := by
    ext x y
    rw [Matrix.conjTranspose_apply, Clifford.cnot, Matrix.of_apply, Matrix.of_apply]
    have hiff : y = Function.update x t (x t + x s) ↔
        x = Function.update y t (y t + y s) := by
      constructor <;> intro h <;> funext i <;> by_cases hi : i = t
      · subst hi; simp [h, Function.update_of_ne hst, add_assoc, F2.add_self]
      · simp [h, hi]
      · subst hi; simp [h, Function.update_of_ne hst, add_assoc, F2.add_self]
      · simp [h, hi]
    simp only [hiff]; split_ifs <;> simp
  have := Unitary.star_mul_self_of_mem hC
  rwa [Matrix.star_eq_conjTranspose, hCH] at this

namespace GHZDoubleCheckT

open GHZDoubleCheck

/-- The controlled-NOT gate of a pair, as in `cx`. -/
def cxGate (c t : Fin 13) : CliffordGate (Fin 13) :=
  if h : c = t then .pauli 1 else .CNOT c t h

theorem toInstr_cx (c t : Fin 13) : (cx c t).toInstr = .gate (cxGate c t) := by
  unfold cx cxGate
  split <;> rfl

theorem cxGate_toMatrix_mul_self (c t : Fin 13) :
    (cxGate c t).toMatrix * (cxGate c t).toMatrix = 1 := by
  unfold cxGate
  split
  · change Pauli.toMatrix 1 * Pauli.toMatrix 1 = 1
    rw [map_one, Matrix.one_mul]
  · exact Clifford.cnot_mul_self' ‹_›

/-- The folding gates as a circuit of Clifford gates. -/
def foldCirc : CliffordCircuit (Fin 13) := foldPairs.map fun p => cxGate p.1 p.2

theorem toFlat_foldGates : toFlat foldGates = foldCirc.map CircuitInstr.gate := by
  simp only [toFlat, foldGates, foldCirc, List.map_map]
  congr 1
  funext p
  exact toInstr_cx p.1 p.2

theorem toFlat_foldGates_reverse :
    toFlat foldGates.reverse = foldCirc.reverse.map CircuitInstr.gate := by
  rw [toFlat, List.map_reverse, ← toFlat, toFlat_foldGates, List.map_reverse]

/-- The partners measured in `X`. -/
def prepPaulis : List (Pauli (Fin 13)) := partners.map Pauli.X

theorem toFlat_partnerPrep : toFlat partnerPrep = prepPaulis.map CircuitInstr.mpp := by
  simp only [toFlat, partnerPrep, prepPaulis, List.map_map]
  congr 1
  funext q
  change CircuitInstr.mpp (maskPauli 13 (2 ^ q.val) 0) = CircuitInstr.mpp (Pauli.X q)
  congr 1
  revert q
  decide +kernel

/-- The root measurement `X_5`. -/
theorem toFlat_root :
    toFlat [MInstr.mpp (2 ^ 5) 0] = [CircuitInstr.mpp (Pauli.X (5 : Fin 13))] := by
  change [CircuitInstr.mpp (maskPauli 13 (2 ^ 5) 0)] = _
  congr 3
  decide +kernel

/-- `X` on the data and on the partners `1, 6, 9, 12`: the root `X_5` measured after the folding
gates, pulled back to their input. -/
def rootBack : Pauli (Fin 13) :=
  xOn dataSet * (Pauli.X (1 : Fin 13) * Pauli.X 6 * Pauli.X 9 * Pauli.X 12)

theorem foldCirc_apply_signed (b : F2) :
    foldCirc.apply (Pauli.signed b rootBack) = Pauli.signed b (Pauli.X (5 : Fin 13)) := by
  revert b
  decide +kernel

theorem measProj_root_mul (b : F2) :
    Pauli.measProj (Pauli.X (5 : Fin 13)) b * CliffordCircuit.toMatrix foldCirc =
      CliffordCircuit.toMatrix foldCirc * Pauli.measProj rootBack b := by
  simp only [Pauli.measProj, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one, CliffordCircuit.toMatrix_mul_toMatrix, foldCirc_apply_signed]

/-- The core as a concatenation: the partners measured in `X`, the folding gates, the root
measured in `X`, the folding gates in reverse order, the partners measured in `X`. -/
theorem cc_eq : cc = prepPaulis.map CircuitInstr.mpp ++ foldCirc.map CircuitInstr.gate ++
    [CircuitInstr.mpp (Pauli.X (5 : Fin 13))] ++ foldCirc.reverse.map CircuitInstr.gate ++
    prepPaulis.map CircuitInstr.mpp := by
  have happ : ∀ a b : List (MInstr 13), toFlat (a ++ b) = toFlat a ++ toFlat b :=
    fun a b => List.map_append ..
  change toFlat core = _
  unfold core
  rw [happ, happ, happ, happ, toFlat_partnerPrep, toFlat_foldGates, toFlat_root,
    toFlat_foldGates_reverse]

theorem xOn_commute_prep : ∀ P ∈ prepPaulis, P * xOn dataSet = xOn dataSet * P := by
  intro P hP
  simp only [prepPaulis, List.mem_map] at hP
  obtain ⟨q, -, rfl⟩ := hP
  ext <;> simp [Pauli.X, xOn, add_comm]

theorem rootBack_eq : rootBack = xOn dataSet * (Pauli.X (1 : Fin 13) * Pauli.X 6 * Pauli.X 9 *
    Pauli.X 12) := rfl

/-- The partners `1, 6, 9, 12` are among the partners. -/
theorem mem_prepPaulis : Pauli.X (1 : Fin 13) ∈ prepPaulis ∧ Pauli.X (6 : Fin 13) ∈ prepPaulis ∧
    Pauli.X (9 : Fin 13) ∈ prepPaulis ∧ Pauli.X (12 : Fin 13) ∈ prepPaulis := by
  decide +kernel

/-- **The noiseless Clifford core** (Gidney–Shutty–Jones, arXiv:2409.17595, figure
`cat-check-d3`). On a state `v` with the partners in `|+⟩` (`X_p v = v`), the branch of the core
at the record `r` is zero unless every outcome but the root's is `0`, and then it is the
projection `(v + (-1)^{r_6} X_D v)/2` onto an eigenspace of `X` on the data, the partners left in
`|+⟩`. -/
theorem branchOp_cc_mulVec {c : FlatCircuit (Fin 13)} (hc : c = cc)
    (h6 : 6 < c.numMeas) (v : (Fin 13 → F2) → ℂ)
    (hv : ∀ P ∈ prepPaulis, Pauli.toMatrix P *ᵥ v = v) (r : Fin c.numMeas → F2) :
    FlatCircuit.branchOp c r *ᵥ v =
      if ∀ i : Fin c.numMeas, i.val ≠ 6 → r i = 0 then
        (2 : ℂ)⁻¹ • (v + (-1 : ℂ) ^ (r ⟨6, h6⟩).val • (Pauli.toMatrix (xOn dataSet) *ᵥ v))
      else 0 := by
  rw [cc_eq] at hc
  subst hc
  rw [FlatCircuit.branchOp_append, FlatCircuit.branchOp_append, FlatCircuit.branchOp_append,
    FlatCircuit.branchOp_append, FlatCircuit.branchOp_map_gate, FlatCircuit.branchOp_map_gate]
  have key : ∀ a b : Fin _, a.val = b.val → r a = r b := fun a b h => congrArg r (Fin.ext h)
  have hsing : ∀ (P : Pauli (Fin 13)) (q : Fin (FlatCircuit.numMeas [CircuitInstr.mpp P]) → F2),
      FlatCircuit.branchOp [CircuitInstr.mpp P] q = Pauli.measProj P (q ⟨0, Nat.zero_lt_one⟩) :=
    fun P q => Matrix.one_mul _
  have hXD : ∀ P ∈ prepPaulis, Pauli.toMatrix P *ᵥ (Pauli.toMatrix (xOn dataSet) *ᵥ v) =
      Pauli.toMatrix (xOn dataSet) *ᵥ v := by
    intro P hP
    rw [Matrix.mulVec_mulVec, ← map_mul, xOn_commute_prep P hP, map_mul, ← Matrix.mulVec_mulVec,
      hv P hP]
  have hproj : ∀ b : F2, Pauli.measProj rootBack b *ᵥ v =
      (2 : ℂ)⁻¹ • (v + (-1 : ℂ) ^ b.val • (Pauli.toMatrix (xOn dataSet) *ᵥ v)) := by
    intro b
    obtain ⟨h1, h6', h9, h12⟩ := mem_prepPaulis
    rw [Pauli.measProj, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
      Pauli.toMatrix_signed, Matrix.smul_mulVec, rootBack, map_mul, ← Matrix.mulVec_mulVec,
      map_mul, ← Matrix.mulVec_mulVec, map_mul, ← Matrix.mulVec_mulVec, map_mul,
      ← Matrix.mulVec_mulVec, hv _ h12, hv _ h9, hv _ h6', hv _ h1]
    norm_num
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, FlatCircuit.branchOp_map_mpp_mulVec _ v hv, hsing]
  split_ifs with h1 hall hall
  · rw [Matrix.mulVec_mulVec v, measProj_root_mul,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec (Pauli.measProj rootBack _ *ᵥ v),
      CliffordCircuit.toMatrix_reverse_mul _ fun g hg => ?_, Matrix.one_mulVec, hproj,
      FlatCircuit.branchOp_map_mpp_mulVec]
    · rw [ite_eq_left fun m => hall _ ?_]
      · conv_lhs => rw [key _ ⟨6, h6⟩ (by rfl)]
      · change 7 + m.val ≠ 6
        omega
    · intro P hP
      rw [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, hv P hP, hXD P hP]
    · simp only [foldCirc, List.mem_map] at hg
      obtain ⟨p, -, rfl⟩ := hg
      exact cxGate_toMatrix_mul_self _ _
  · rw [Matrix.mulVec_mulVec v, measProj_root_mul,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec (Pauli.measProj rootBack _ *ᵥ v),
      CliffordCircuit.toMatrix_reverse_mul _ fun g hg => ?_, Matrix.one_mulVec, hproj,
      FlatCircuit.branchOp_map_mpp_mulVec]
    · rw [ite_eq_right]
      intro hR5
      apply hall
      intro i hi
      by_cases hlt : i.val < 6
      · exact (key _ _ rfl).trans (h1 ⟨i.val, hlt⟩)
      · have hi13 : i.val < 13 := i.isLt
        exact (key _ _ (by change i.val = 7 + (i.val - 7); omega)).trans
          (hR5 ⟨i.val - 7, by change i.val - 7 < 6; omega⟩)
    · intro P hP
      rw [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, hv P hP, hXD P hP]
    · simp only [foldCirc, List.mem_map] at hg
      obtain ⟨p, -, rfl⟩ := hg
      exact cxGate_toMatrix_mul_self _ _
  · exfalso
    apply h1
    intro m
    have hm : m.val < 6 := m.isLt
    exact hall _ (by change m.val ≠ 6; omega)
  · simp

theorem prep_x_data : ∀ P ∈ prepPaulis, ∀ q ∈ dataSet, P.x q = 0 := by
  have hdisj : ∀ p ∈ partners, p ∉ dataList := by decide
  intro P hP q hq
  simp only [prepPaulis, List.mem_map] at hP
  obtain ⟨p, hp, rfl⟩ := hP
  have hpq : q ≠ p := fun h => hdisj p hp (h ▸ mem_dataSet.1 hq)
  simp [Pauli.X, hpq]

theorem xOn_x_data : ∀ q ∈ dataSet, (xOn dataSet).x q = 1 := by
  intro q hq
  simp [xOn, hq]

/-- `H̄_XY = T_D X_D T_D†`. -/
theorem tLayer_conj_xOn {ω : ℂ} :
    tLayer dataSet ω * Pauli.toMatrix (xOn dataSet) * (tLayer dataSet ω)ᴴ =
      hbarXY dataSet ω := by
  rw [tLayer_conj_toMatrix_of_x_one dataSet _ xOn_x_data, xOn_mul_xOn, map_one, Matrix.one_mul]

theorem tLayer_mul_conjTranspose {ω : ℂ} (hu : conj ω * ω = 1) :
    tLayer dataSet ω * (tLayer dataSet ω)ᴴ = 1 := by
  rw [tLayer, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  apply congrArg Matrix.diagonal
  funext s
  exact prod_mul_conj_prod dataSet hu s

/-- **The noiseless double check with `T` gates** (Gidney–Shutty–Jones, arXiv:2409.17595, §3,
figure `cat-check-d3` with `S` replaced by `T`). On a state `v` with the partners in `|+⟩`, the
branch of the `T` check at the record `r` is zero unless every outcome but the root's is `0`, and
then it is `(v + (-1)^{r_6} H̄_XY v)/2`: the projection onto the eigenspace of the transversal
`H̄_XY = H_XY^{⊗7}` with eigenvalue `(-1)^{r_6}`, the partners left in `|+⟩`. -/
theorem tBranch_mulVec {ω : ℂ} (hu : conj ω * ω = 1) (v : (Fin 13 → F2) → ℂ)
    (hv : ∀ P ∈ prepPaulis, Pauli.toMatrix P *ᵥ v = v) (r : Fin cc.numMeas → F2) :
    tBranch ω r *ᵥ v =
      if ∀ i : Fin cc.numMeas, i.val ≠ 6 → r i = 0 then
        (2 : ℂ)⁻¹ • (v + (-1 : ℂ) ^ (r ⟨6, by rw [numMeas_cc]; norm_num⟩).val •
          (hbarXY dataSet ω *ᵥ v))
      else 0 := by
  have hT := tLayer_conjTranspose_mul dataSet hu
  have hT' := tLayer_mul_conjTranspose hu
  have hv' : ∀ P ∈ prepPaulis, Pauli.toMatrix P *ᵥ ((tLayer dataSet ω)ᴴ *ᵥ v) =
      (tLayer dataSet ω)ᴴ *ᵥ v := by
    intro P hP
    have hc := tLayer_conj_toMatrix_of_x_zero dataSet hu P (prep_x_data P hP)
    have hc' : Pauli.toMatrix P * (tLayer dataSet ω)ᴴ =
        (tLayer dataSet ω)ᴴ * Pauli.toMatrix P := by
      calc Pauli.toMatrix P * (tLayer dataSet ω)ᴴ
          = (tLayer dataSet ω)ᴴ * (tLayer dataSet ω * Pauli.toMatrix P *
              (tLayer dataSet ω)ᴴ) := by
            rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hT, Matrix.one_mul]
        _ = _ := by rw [hc]
    rw [Matrix.mulVec_mulVec, hc', ← Matrix.mulVec_mulVec, hv P hP]
  have hX := tLayer_conj_xOn (ω := ω)
  rw [tBranch, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    branchOp_cc_mulVec rfl (by rw [numMeas_cc]; norm_num) _ hv' r]
  split_ifs
  · rw [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, hT', Matrix.one_mulVec, Matrix.mulVec_mulVec, hX]
  · exact Matrix.mulVec_zero _

/-- `H̄_XY² = 1` when `|ω| = 1`. -/
theorem hbarXY_mul_self {ω : ℂ} (hu : conj ω * ω = 1) :
    hbarXY dataSet ω * hbarXY dataSet ω = 1 := by
  rw [← tLayer_conj_xOn]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (tLayer dataSet ω)ᴴ, tLayer_conjTranspose_mul dataSet hu, Matrix.one_mul,
    ← Matrix.mul_assoc (Pauli.toMatrix _), ← map_mul, xOn_mul_xOn, map_one, Matrix.one_mul,
    tLayer_mul_conjTranspose hu]

/-- The output of the noiseless `T` check is an eigenvector of `H̄_XY` with eigenvalue
`(-1)^{r_6}`. -/
theorem hbarXY_mulVec_tBranch {ω : ℂ} (hu : conj ω * ω = 1) (v : (Fin 13 → F2) → ℂ)
    (hv : ∀ P ∈ prepPaulis, Pauli.toMatrix P *ᵥ v = v) (r : Fin cc.numMeas → F2) :
    hbarXY dataSet ω *ᵥ (tBranch ω r *ᵥ v) =
      (-1 : ℂ) ^ (r ⟨6, by rw [numMeas_cc]; norm_num⟩).val • (tBranch ω r *ᵥ v) := by
  rw [tBranch_mulVec hu v hv r]
  split_ifs
  · have hs : ((-1 : ℂ) ^ (r ⟨6, by rw [numMeas_cc]; norm_num⟩).val) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      hbarXY_mul_self hu, Matrix.one_mulVec, smul_comm _ (2⁻¹ : ℂ)]
    apply congrArg ((2 : ℂ)⁻¹ • ·)
    rw [smul_add, smul_smul, ← sq, hs, one_smul, add_comm]
  · rw [Matrix.mulVec_zero, smul_zero]

/-- **The third case of `tCheck_single_fault` on the noiseless output.** Let `μ` be a single
fault of the core whose propagation `P` has `X` part `0` or `1` on every data qubit, and let the
partners of the input `v` be in `|+⟩`. On every branch `p`, the faulted `T` check applied to `v`
is, up to a sign `σ`, a Pauli operator `Q` without `X` part on the data and with the `Z` part of
`P` on the data, applied to the output of the noiseless `T` check at the shifted record. -/
theorem tCheck_mulVec_of_x_const {ω : ℂ} (hu : conj ω * ω = 1) (μ : CoreMech)
    (hx : (∀ q ∈ dataSet,
        (cc.cumErr (cc.singleFault μ.step μ.pauli) (Fin.last cc.length)).x q = 0) ∨
      ∀ q ∈ dataSet, (cc.cumErr (cc.singleFault μ.step μ.pauli) (Fin.last cc.length)).x q = 1)
    (v : (Fin 13 → F2) → ℂ) (hv : ∀ P ∈ prepPaulis, Pauli.toMatrix P *ᵥ v = v)
    (p : (FlatCircuit.toFaultedQICCircuit cc (cc.singleFault μ.step μ.pauli)).Index) :
    ∃ Q : Pauli (Fin 13), (∀ q ∈ dataSet, Q.x q = 0) ∧
      (∀ q ∈ dataSet,
        Q.z q = (cc.cumErr (cc.singleFault μ.step μ.pauli) (Fin.last cc.length)).z q) ∧
      ∃ σ : ℂ, σ ^ 2 = 1 ∧ tCheck ω μ p *ᵥ v = σ • (Pauli.toMatrix Q *ᵥ
        (tBranch ω (FlatCircuit.rawFaultedReadout cc (cc.singleFault μ.step μ.pauli) p +
          cc.recordShift (cc.singleFault μ.step μ.pauli) 0) *ᵥ v)) := by
  rw [(tCheck_single_fault ω hu μ).1 p, ← Matrix.mulVec_mulVec]
  set P := cc.cumErr (cc.singleFault μ.step μ.pauli) (Fin.last cc.length)
  rcases hx with h0 | h1
  · refine ⟨P, h0, fun q _ => rfl, 1, one_pow 2, ?_⟩
    rw [tLayer_conj_toMatrix_of_x_zero dataSet hu P h0, one_smul]
  · refine ⟨P * xOn dataSet, x_mul_xOn_eq_zero dataSet P h1, fun q _ => by simp [xOn],
      (-1 : ℂ) ^ ((FlatCircuit.rawFaultedReadout cc (cc.singleFault μ.step μ.pauli) p +
        cc.recordShift (cc.singleFault μ.step μ.pauli) 0) ⟨6, by rw [numMeas_cc]; norm_num⟩).val,
      ?_, ?_⟩
    · rw [← pow_mul, mul_comm, pow_mul]; norm_num
    · rw [tLayer_conj_toMatrix_of_x_one dataSet P h1, ← Matrix.mulVec_mulVec,
        hbarXY_mulVec_tBranch hu v hv, Matrix.mulVec_smul]

section DataFaults

variable {Q : Type*} [Fintype Q] [DecidableEq Q] (D : Finset Q)

omit [DecidableEq Q] in
/-- `T_D† = T_D` with `ω̄` in place of `ω`. -/
theorem tLayer_conjTranspose_eq (ω : ℂ) : (tLayer D ω)ᴴ = tLayer D (conj ω) := by
  rw [tLayer, tLayer, diagonal_conjTranspose]
  congr 1
  funext x
  change conj (∏ q ∈ D, if x q = 1 then ω else 1) = _
  rw [map_prod]
  refine Finset.prod_congr rfl fun q _ => ?_
  split_ifs <;> simp

theorem toMatrix_X_mul_Z_apply (q : Q) (t s : Q → F2) :
    Pauli.toMatrix (Pauli.X q * Pauli.Z q) t s =
      if t = s + Pi.single q 1 then (-1 : ℂ) ^ (s q).val else 0 := by
  rw [map_mul, Matrix.mul_apply, Finset.sum_eq_single s]
  · rw [Pauli.toMatrix_X_apply, Pauli.toMatrix_Z_apply, ite_eq_left rfl]
    split_ifs <;> simp
  · intro u _ hu
    rw [Pauli.toMatrix_Z_apply, ite_eq_right hu, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ s) h

/-- **The `T`-conjugate of `X` on a qubit `q` of `D`**:
`T_D X_q T_D† = ((ω + ω̄)/2) X_q + ((ω - ω̄)/2) X_q Z_q`, a combination of two Pauli operators. -/
theorem tLayer_conj_X {ω : ℂ} (hu : conj ω * ω = 1) {q : Q} (hq : q ∈ D) :
    tLayer D ω * Pauli.toMatrix (Pauli.X q) * (tLayer D ω)ᴴ =
      ((ω + conj ω) / 2) • Pauli.toMatrix (Pauli.X q) +
        ((ω - conj ω) / 2) • Pauli.toMatrix (Pauli.X q * Pauli.Z q) := by
  ext t s
  rw [tLayer_conj_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    Pauli.toMatrix_X_apply, toMatrix_X_mul_Z_apply]
  split_ifs with h
  · have hrest : ∀ p ∈ D.erase q, t p = s p := by
      intro p hp
      rw [h, Pi.add_apply, Pi.single_apply, ite_eq_right (Finset.ne_of_mem_erase hp), add_zero]
    rw [← Finset.mul_prod_erase D _ hq, ← Finset.mul_prod_erase D _ hq,
      Finset.prod_congr rfl fun p hp => by rw [hrest p hp], map_mul]
    have hc := prod_mul_conj_prod (D.erase q) hu s
    have htq : t q = s q + 1 := by rw [h, Pi.add_apply, Pi.single_eq_same]
    rw [htq]
    rcases (show ∀ b : F2, b = 0 ∨ b = 1 by decide) (s q) with hb | hb
    · rw [hb, ite_eq_left (by decide : (0 : F2) + 1 = 1), ite_eq_right (by decide : (0 : F2) ≠ 1),
        map_one, ZMod.val_zero, pow_zero]
      linear_combination ω * hc
    · rw [hb, ite_eq_right (by decide : (1 : F2) + 1 ≠ 1), ite_eq_left (rfl : (1 : F2) = 1),
        show (1 : F2).val = 1 from rfl]
      linear_combination conj ω * hc
  · simp

/-- **A data fault before `T†`.** Inserting `X_q` (`q` a data qubit) before the layer `T_D†`
is inserting `T_D† X_q T_D = ((ω + ω̄)/2) X_q + ((ω̄ - ω)/2) X_q Z_q` before the core: the branch
`T_D K T_D† X_q` is a combination of the branches `T_D (K X_q) T_D†` and
`T_D (K X_q Z_q) T_D†`, two Pauli faults before the first step of the core. -/
theorem tLayer_conj_mul_X {ω : ℂ} (hu : conj ω * ω = 1) (K : Matrix (Q → F2) (Q → F2) ℂ)
    {q : Q} (hq : q ∈ D) :
    tLayer D ω * K * (tLayer D ω)ᴴ * Pauli.toMatrix (Pauli.X q) =
      ((ω + conj ω) / 2) • (tLayer D ω * (K * Pauli.toMatrix (Pauli.X q)) * (tLayer D ω)ᴴ) +
        ((conj ω - ω) / 2) •
          (tLayer D ω * (K * Pauli.toMatrix (Pauli.X q * Pauli.Z q)) * (tLayer D ω)ᴴ) := by
  have hu' : conj (conj ω) * conj ω = 1 := by rw [Complex.conj_conj, mul_comm]; exact hu
  have hT : (tLayer D ω)ᴴ * tLayer D ω = 1 := tLayer_conjTranspose_mul D hu
  have hconj := tLayer_conj_X D hu' hq
  rw [← tLayer_conjTranspose_eq, Matrix.conjTranspose_conjTranspose, Complex.conj_conj] at hconj
  have hX : Pauli.toMatrix (Pauli.X q) = tLayer D ω * ((tLayer D ω)ᴴ * Pauli.toMatrix (Pauli.X q) *
      tLayer D ω) * (tLayer D ω)ᴴ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (tLayer D ω)ᴴ,
      mul_eq_one_comm.1 hT, Matrix.one_mul, Matrix.mul_one]
  rw [add_comm (conj ω) ω] at hconj
  calc tLayer D ω * K * (tLayer D ω)ᴴ * Pauli.toMatrix (Pauli.X q)
      = tLayer D ω * (K * (((ω + conj ω) / 2) • Pauli.toMatrix (Pauli.X q) +
          ((conj ω - ω) / 2) • Pauli.toMatrix (Pauli.X q * Pauli.Z q))) * (tLayer D ω)ᴴ := by
        conv_lhs => rw [hX, hconj]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc ((tLayer D ω)ᴴ) (tLayer D ω), hT, Matrix.one_mul]
    _ = _ := by
        rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_add, Matrix.add_mul,
          Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]

/-- **A data fault without `X` part before `T†` or after `T`**: it commutes with `T_D` and is a
Pauli fault before the first or after the last step of the core. -/
theorem tLayer_conj_mul_of_x_zero {ω : ℂ} (hu : conj ω * ω = 1)
    (K : Matrix (Q → F2) (Q → F2) ℂ) (P : Pauli Q) (hP : ∀ q ∈ D, P.x q = 0) :
    tLayer D ω * K * (tLayer D ω)ᴴ * Pauli.toMatrix P =
        tLayer D ω * (K * Pauli.toMatrix P) * (tLayer D ω)ᴴ ∧
      Pauli.toMatrix P * (tLayer D ω * K * (tLayer D ω)ᴴ) =
        tLayer D ω * (Pauli.toMatrix P * K) * (tLayer D ω)ᴴ := by
  have hT : (tLayer D ω)ᴴ * tLayer D ω = 1 := tLayer_conjTranspose_mul D hu
  have hc := (tLayer_conj_toMatrix_of_x_zero D hu P hP).symm
  constructor
  · conv_lhs => rw [hc]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((tLayer D ω)ᴴ) (tLayer D ω), hT, Matrix.one_mul]
  · conv_lhs => rw [hc]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((tLayer D ω)ᴴ) (tLayer D ω), hT, Matrix.one_mul]

end DataFaults

end GHZDoubleCheckT
