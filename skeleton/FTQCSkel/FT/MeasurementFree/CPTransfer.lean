/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.MeasurementFree.CPModel

/-!
# Circuits without intermediate measurements under CP faults: deferred measurement

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 15.3.1 ("any
measurements can be safely delayed until the end of the computation").

A realization of the measurement-free form of a circuit `A : QSpec Q n Out`, with block-local
CP faults confined to the fault path `F`, has the outcome distribution of a realization of the
circuit with measurements and noiseless classical memory, with block-local CP faults seeing
the selected gate confined to the same fault path `F` (`QSpec.MFReal.exists_joint`). The fault of
a coherent measurement, an arbitrary CP map on the measured qubit, its environment and the
fresh cell, becomes a faulty instrument: its Kraus operators with the cell found in `b` report
the outcome `b`.

## Main definitions

* `QSpec.MFReal.vOp`, `vOutc`, `toView`: the realization with measurements.
* `QSpec.MFReal.cellBlock`: the block of a state at a configuration of the cells.

## Main statements

* `QSpec.MFReal.stateFrom_toView`: the classical-quantum state of the circuit with measurements
  at the memory `m` is the sum of the diagonal cell blocks of the measurement-free state over
  the cell configurations encoding `m`.
* `QSpec.MFReal.exists_joint`: the transfer of realizations.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type}

namespace QK

omit [Fintype Q] in
/-- For a measurement the outcome determines the bit of the cell. -/
theorem outOf_bijective_of_isMeas : ∀ (a : QK Q), a.isMeas = true → ∀ i : a.MI,
    Function.Bijective (a.outOf i)
  | measZ _, _, _ => Function.bijective_id
  | measX _, _, _ => Function.bijective_id

omit [Fintype Q] [DecidableEq Q] in
/-- A measurement has a single Kraus index. -/
theorem exists_forall_eq_of_isMeas : ∀ (a : QK Q), a.isMeas = true → ∃ i₀ : a.MI, ∀ i, i = i₀
  | measZ _, _ => ⟨(), fun _ => rfl⟩
  | measX _, _ => ⟨(), fun _ => rfl⟩

omit [Fintype Q] in
/-- Away from measurements the outcome, read with the cell in `|0⟩`, determines the Kraus
index. -/
theorem outOf_zero_bijective : ∀ (a : QK Q), a.isMeas = false →
    Function.Bijective fun i : a.MI => a.outOf i 0
  | prep _, _ => Function.bijective_id
  | had _, _ => ⟨fun _ _ _ => rfl, fun _ => ⟨(), rfl⟩⟩
  | cx _ _, _ => ⟨fun _ _ _ => rfl, fun _ => ⟨(), rfl⟩⟩
  | pauli _ _, _ => ⟨fun _ _ _ => rfl, fun _ => ⟨(), rfl⟩⟩
  | phase _ _, _ => ⟨fun _ _ _ => rfl, fun _ => ⟨(), rfl⟩⟩
  | inj _, _ => Function.bijective_id

omit [Fintype Q] in
/-- **The entries of the measurement-free form of a location from a cell in `|0⟩`**: for a
measurement the cell found in `b` selects the outcome `b`; otherwise the cell stays in `|0⟩`. -/
theorem mfOp_apply_zero (a : QK Q) (g : a.op.O → Matrix (Q → F2) (Q → F2) ℂ) (i : a.MI)
    (y x : Q → F2) (b : F2) :
    a.mfOp g i (y, b) (x, 0) = if a.isMeas = true ∨ b = 0 then g (a.outOf i b) y x else 0 := by
  unfold mfOp
  cases h : a.isMeas
  · by_cases hb : b = 0
    · subst hb
      simp [kroneckerMap_apply]
    · simp [kroneckerMap_apply, hb]
  · simp [Matrix.sum_apply, kroneckerMap_apply, pauliM]

end QK

namespace QSpec

namespace MFReal

variable {A : QSpec Q n Out} {F : Finset (Fin (n + 2))}

/-- **The Kraus operators of the location with measurement**: the Kraus operator `k` of the
measurement-free location with the cell, initially in `|0⟩`, found in `b`. -/
def vOp (r : A.MFReal F) (j : Fin (n + 2))
    (g : (A.kind j).op.O → Matrix (Q → F2) (Q → F2) ℂ) (kb : r.I j × F2) :
    Matrix ((Q → F2) × (Q → r.Eb)) ((Q → F2) × (Q → r.Eb)) ℂ :=
  (r.op j g kb.1).submatrix (fun p => ((p.1, kb.2), p.2)) (fun p => ((p.1, 0), p.2))

/-- **The outcome reported by a Kraus operator of the location with measurement**: the bit
found in the cell for a measurement. -/
def vOutc (r : A.MFReal F) (j : Fin (n + 2))
    (g : (A.kind j).op.O → Matrix (Q → F2) (Q → F2) ℂ) (kb : r.I j × F2) :
    (A.kind j).op.O :=
  (A.kind j).outOf (r.lab j g kb.1) kb.2

/-- The locations with measurement are trace preserving. -/
theorem vOp_tp (r : A.MFReal F) (j : Fin (n + 2)) (m : Q → F2) :
    ∑ kb, (r.vOp j (A.circuit.gate j m) kb)ᴴ * r.vOp j (A.circuit.gate j m) kb = 1 := by
  ext ⟨x, e⟩ ⟨x', e'⟩
  have h := congrFun (congrFun (r.tp j m) ((x, 0), e)) ((x', 0), e')
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type,
    Matrix.one_apply, Prod.mk.injEq, and_true] at h
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type,
    Matrix.one_apply, Prod.mk.injEq, vOp, submatrix_apply]
  rw [← h]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_comm

/-- **A location with measurement is ideal when its measurement-free form is**, for any
instrument `g`. -/
theorem idealCM_vOp (r : A.MFReal F) (j : Fin (n + 2))
    (g : (A.kind j).op.O → Matrix (Q → F2) (Q → F2) ℂ)
    (hid : IdealCM (mfFam (A.kind j) g) ⟨r.I j, r.op j g⟩ (r.lab j g)) :
    IdealCM ⟨(A.kind j).op.O, g⟩ ⟨r.I j × F2, r.vOp j g⟩ (r.vOutc j g) := by
  obtain ⟨A₀, hA, hs⟩ := hid
  have hA' : ∀ k, r.op j g k = (A.kind j).mfOp g (r.lab j g k) ⊗ₖ A₀ k := hA
  have hs' : ∀ i : (A.kind j).MI,
      ∑ k, (if r.lab j g k = i then (A₀ k)ᴴ * A₀ k else 0) = 1 := fun i => by
    rw [← hs i, Finset.sum_filter]
    exact Finset.sum_congr rfl fun k _ => by congr 1
  refine ⟨fun kb => if (A.kind j).isMeas = true ∨ kb.2 = 0 then A₀ kb.1 else 0,
    fun kb => ?_, fun o => ?_⟩
  · ext ⟨y, f⟩ ⟨x, e⟩
    change r.op j g kb.1 ((y, kb.2), f) ((x, 0), e) = g (r.vOutc j g kb) y x * _
    rw [hA' kb.1, kroneckerMap_apply, QK.mfOp_apply_zero]
    split_ifs with h1 <;> simp [vOutc, h1]
  · rw [Finset.sum_filter, Fintype.sum_prod_type]
    cases h : (A.kind j).isMeas
    · obtain ⟨i₀, hi₀⟩ := (QK.outOf_zero_bijective _ h).2 o
      rw [← hs' i₀]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single (0 : F2) (fun b _ hb => by simp [hb]) (by simp)]
      simp only [vOutc, Bool.false_eq_true, false_or, ite_true]
      by_cases hk : r.lab j g k = i₀
      · rw [ite_eq_left hk, ite_eq_left (by rw [hk]; exact hi₀)]
      · rw [ite_eq_right hk, ite_eq_right fun e =>
          hk ((QK.outOf_zero_bijective _ h).1 (e.trans hi₀.symm))]
    · obtain ⟨i₀, hi₀⟩ := QK.exists_forall_eq_of_isMeas _ h
      rw [← hs' i₀]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ite_eq_left (hi₀ _)]
      obtain ⟨b₀, hb₀⟩ := (QK.outOf_bijective_of_isMeas _ h (r.lab j g k)).2 o
      rw [Finset.sum_eq_single b₀ (fun b _ hb => ?_) (by simp)]
      · simp only [true_or, ite_true]
        exact ite_eq_left hb₀
      · exact ite_eq_right fun e =>
          hb ((QK.outOf_bijective_of_isMeas _ h _).1 (e.trans hb₀.symm))

/-- Outside the fault path the locations with measurement are ideal. -/
theorem vOp_ideal (r : A.MFReal F) (j : Fin (n + 2)) (hj : j ∉ F) (m : Q → F2) :
    IdealCM (A.circuit.gateK j m) ⟨r.I j × F2, r.vOp j (A.circuit.gate j m)⟩
      (r.vOutc j (A.circuit.gate j m)) :=
  r.idealCM_vOp j _ (r.ideal j hj m)

/-- The locations with measurement act on their qubits and the environments of these only. -/
theorem vOp_local (r : A.MFReal F) (j : Fin (n + 2)) (m : Q → F2) (kb : r.I j × F2) :
    IsBlockLocal (r.vOp j (A.circuit.gate j m) kb) (A.layout.blk j) :=
  r.loc_local j m kb.1 kb.2 0

/-- **The realization with measurements of a measurement-free realization**: block-local CP
faults seeing the selected gate, confined to the same fault path. The initial state of the
environment recorded in it is not used. -/
noncomputable def toView (r : A.MFReal F) :
    A.circuit.ViewLocalRealization A.layout.blk r.Eb F where
  env := vecMulVec (Pi.single (Classical.choice r.nonempty_env) 1)
    (star (Pi.single (Classical.choice r.nonempty_env) 1))
  env_psd := posSemidef_vecMulVec_self_star _
  env_trace := by simp [trace, vecMulVec_apply, Pi.single_apply]
  I j := r.I j × F2
  op := r.vOp
  outc := r.vOutc
  tp := r.vOp_tp
  ideal := r.vOp_ideal
  loc_local := r.vOp_local

/-- **The block of a state at the cell configuration `c`**: the unnormalized state of the qubits
and the environments when all cells are found in `c`. -/
def cellBlock (r : A.MFReal F) (ρ : Matrix r.Sp r.Sp ℂ) (c : Fin (n + 2) → F2) :
    Matrix ((Q → F2) × (Q → r.Eb)) ((Q → F2) × (Q → r.Eb)) ℂ :=
  ρ.submatrix (fun p => (p, c)) (fun p => (p, c))

/-- The Kraus operators of the location `j` do not change the cells other than the cell `j`. -/
theorem kraus_apply_eq_zero (r : A.MFReal F) {i j : Fin (n + 2)} (k : r.I j) {p p' : r.Sp}
    (hij : i ≠ j) (h : p.2 i ≠ p'.2 i) : r.kraus j k p p' = 0 := by
  simp only [kraus, of_apply]
  exact ite_eq_right fun h' => h (h' i hij)

/-- **The cells of the locations not yet reached are in `|0⟩`.** -/
theorem state_eq_zero (r : A.MFReal F) (t : ℕ) (p p' : r.Sp) (i : Fin (n + 2))
    (hi : t ≤ i.val) (h : p.2 i ≠ 0 ∨ p'.2 i ≠ 0) : r.state t p p' = 0 := by
  induction t generalizing p p' with
  | zero =>
    simp only [state, of_apply]
    refine ite_eq_right fun h' => ?_
    rcases h with h | h
    · exact h (by rw [h'.1]; rfl)
    · exact h (by rw [h'.2]; rfl)
  | succ t ih =>
    have ht : t < n + 2 := by omega
    have hne : i ≠ ⟨t, ht⟩ := fun e => by
      rw [e] at hi
      exact absurd hi (by simp)
    rw [state, dite_eq_left ht, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun s' _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hs : p.2 i = s.2 i
    · by_cases hs' : p'.2 i = s'.2 i
      · rw [ih s s' (by omega) (by rwa [← hs, ← hs']), mul_zero, zero_mul]
      · rw [conjTranspose_apply, kraus_apply_eq_zero r k hne hs', star_zero, mul_zero]
    · rw [kraus_apply_eq_zero r k hne hs, zero_mul, zero_mul]

/-- A sum over pairs whose terms vanish away from the second coordinate `d₀`. -/
theorem sum_prod_eq_of_ne {α β M : Type*} [Fintype α] [Fintype β] [AddCommMonoid M]
    (f : α × β → M) (d₀ : β) (h : ∀ a b, b ≠ d₀ → f (a, b) = 0) :
    ∑ s, f s = ∑ a, f (a, d₀) := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => Fintype.sum_eq_single d₀ fun b hb => h a b hb

/-- **A Kraus operator of the location `t` onto the cells `c` from the cells `c` with the cell
`t` in `|0⟩`**: the phase times the Kraus operator of the location with measurement finding the
cell in `c t`. -/
theorem kraus_apply_update_zero (r : A.MFReal F) {t : ℕ} (ht : t < n + 2) (k : r.I ⟨t, ht⟩)
    (c : Fin (n + 2) → F2) (p q : (Q → F2) × (Q → r.Eb)) :
    r.kraus ⟨t, ht⟩ k (p, c) (q, Function.update c ⟨t, ht⟩ 0) =
      r.ph ⟨t, ht⟩ k (Function.update c ⟨t, ht⟩ 0) *
        r.vOp ⟨t, ht⟩ (A.circuit.gate ⟨t, ht⟩ (A.cellMem t c)) (k, c ⟨t, ht⟩) p q := by
  simp only [kraus, of_apply]
  rw [ite_eq_left fun i hi => (Function.update_of_ne hi _ _).symm, Function.update_idem,
    Function.update_self]
  change _ * r.op _ (A.circuit.gate _ (A.cellMem t _)) _ _ _ = _
  rw [cellMem_update_of_le A t ⟨t, ht⟩ le_rfl]
  rfl

/-- Only the cells that agree with `c` away from the cell `t` and have the cell `t` in `|0⟩`
are sent to `c` by a Kraus operator of the location `t` from the state before it. -/
theorem kraus_mul_state_eq_zero (r : A.MFReal F) {t : ℕ} (ht : t < n + 2) (k : r.I ⟨t, ht⟩)
    (p : (Q → F2) × (Q → r.Eb)) (c : Fin (n + 2) → F2) (s s' : r.Sp)
    (hs : s.2 ≠ Function.update c ⟨t, ht⟩ 0) :
    r.kraus ⟨t, ht⟩ k (p, c) s * r.state t s s' = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hs
  by_cases hit : i = ⟨t, ht⟩
  · subst hit
    rw [Function.update_self] at hi
    rw [r.state_eq_zero t s s' _ le_rfl (Or.inl hi), mul_zero]
  · rw [Function.update_of_ne hit] at hi
    rw [r.kraus_apply_eq_zero k hit (Ne.symm hi), zero_mul]

/-- The adjoint form of `kraus_mul_state_eq_zero`. -/
theorem state_mul_star_kraus_eq_zero (r : A.MFReal F) {t : ℕ} (ht : t < n + 2)
    (k : r.I ⟨t, ht⟩) (p : (Q → F2) × (Q → r.Eb)) (c : Fin (n + 2) → F2) (s s' : r.Sp)
    (hs : s'.2 ≠ Function.update c ⟨t, ht⟩ 0) :
    r.state t s s' * star (r.kraus ⟨t, ht⟩ k (p, c) s') = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hs
  by_cases hit : i = ⟨t, ht⟩
  · subst hit
    rw [Function.update_self] at hi
    rw [r.state_eq_zero t s s' _ le_rfl (Or.inr hi), zero_mul]
  · rw [Function.update_of_ne hit] at hi
    rw [r.kraus_apply_eq_zero k hit (Ne.symm hi), star_zero, mul_zero]

/-- **One location on the diagonal cell blocks**: the block at `c` after the location `t` is the
block at `c` with the cell `t` in `|0⟩`, acted on by the Kraus operators of the location with
measurement that find the cell in `c t`, for the instrument selected by the memory `c` encodes;
the phases cancel. -/
theorem cellBlock_state_succ (r : A.MFReal F) {t : ℕ} (ht : t < n + 2) (c : Fin (n + 2) → F2) :
    r.cellBlock (r.state (t + 1)) c =
      ∑ k, r.vOp ⟨t, ht⟩ (A.circuit.gate ⟨t, ht⟩ (A.cellMem t c)) (k, c ⟨t, ht⟩) *
        r.cellBlock (r.state t) (Function.update c ⟨t, ht⟩ 0) *
        (r.vOp ⟨t, ht⟩ (A.circuit.gate ⟨t, ht⟩ (A.cellMem t c)) (k, c ⟨t, ht⟩))ᴴ := by
  ext p p'
  simp only [cellBlock, submatrix_apply]
  rw [state, dite_eq_left ht]
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul,
    submatrix_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sum_prod_eq_of_ne _ (Function.update c ⟨t, ht⟩ 0) fun q' d hd =>
    Finset.sum_eq_zero fun s _ => by
      rw [mul_assoc, r.state_mul_star_kraus_eq_zero ht k p' c s (q', d) hd, mul_zero]]
  refine Finset.sum_congr rfl fun q' _ => ?_
  rw [sum_prod_eq_of_ne _ (Function.update c ⟨t, ht⟩ 0) fun q d hd => by
    rw [r.kraus_mul_state_eq_zero ht k p c (q, d) _ hd, zero_mul]]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hph : r.ph ⟨t, ht⟩ k (Function.update c ⟨t, ht⟩ 0) *
      star (r.ph ⟨t, ht⟩ k (Function.update c ⟨t, ht⟩ 0)) = 1 := by
    rw [RCLike.star_def, RCLike.mul_conj, r.ph_norm]
    simp
  rw [kraus_apply_update_zero, kraus_apply_update_zero, star_mul']
  linear_combination
    (r.vOp ⟨t, ht⟩ (A.circuit.gate ⟨t, ht⟩ (A.cellMem t c)) (k, c ⟨t, ht⟩) p q *
      r.state t (q, Function.update c ⟨t, ht⟩ 0) (q', Function.update c ⟨t, ht⟩ 0) *
      star (r.vOp ⟨t, ht⟩ (A.circuit.gate ⟨t, ht⟩ (A.cellMem t c)) (k, c ⟨t, ht⟩) p' q')) * hph

/-- The memory the cells encode after the location `t`. -/
theorem cellMem_succ_of_lt (A : QSpec Q n Out) {t : ℕ} (ht : t < n + 2) (c : Fin (n + 2) → F2) :
    A.cellMem (t + 1) c =
      (A.kind ⟨t, ht⟩).op.upd (A.cellMem t c) ((A.kind ⟨t, ht⟩).bitOut (c ⟨t, ht⟩)) := by
  rw [cellMem, dite_eq_left ht]

/-- The cell blocks with the cell of a location not yet reached outside `|0⟩` vanish. -/
theorem cellBlock_state_eq_zero (r : A.MFReal F) {t : ℕ} (ht : t < n + 2)
    (c : Fin (n + 2) → F2) (h : c ⟨t, ht⟩ ≠ 0) : r.cellBlock (r.state t) c = 0 := by
  ext p p'
  exact r.state_eq_zero t _ _ ⟨t, ht⟩ le_rfl (Or.inl h)

/-- **Splitting the cell `j` off the configurations of the cells**: a configuration is a
configuration with the cell `j` in `0`, the cell `j` then set to `b`. -/
theorem sum_cells_eq {M : Type*} [AddCommMonoid M] (j : Fin (n + 2))
    (G : (Fin (n + 2) → F2) → M) :
    ∑ c, G c = ∑ c₀ with c₀ j = 0, ∑ b, G (Function.update c₀ j b) := by
  rw [← Finset.sum_fiberwise Finset.univ (fun c => c j) G, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_nbij' (fun c => Function.update c j 0) (fun c₀ => Function.update c₀ j b)
    (fun c _ => by simp) (fun c₀ _ => by simp) (fun c hc => ?_) (fun c₀ hc₀ => ?_)
    (fun c hc => ?_)
  · rw [Function.update_idem, Function.update_eq_self_iff.2 (Finset.mem_filter.1 hc).2.symm]
  · rw [Function.update_idem, Function.update_eq_self_iff.2 (Finset.mem_filter.1 hc₀).2.symm]
  · rw [Function.update_idem, Function.update_eq_self_iff.2 (Finset.mem_filter.1 hc).2.symm]

/-- **Deferred measurement on states**: the classical-quantum state of the circuit with
measurements at the memory `m` is the sum of the diagonal cell blocks of the measurement-free
state over the cell configurations encoding `m`. -/
theorem stateFrom_toView (r : A.MFReal F) (t : ℕ) (m : Q → F2) :
    r.toView.toViewRealization.stateFrom r.init t m =
      ∑ c with A.cellMem t c = m, r.cellBlock (r.state t) c := by
  induction t generalizing m with
  | zero =>
    rw [CMCircuit.ViewRealization.stateFrom_zero]
    have h0 : ∀ c, r.cellBlock (r.state 0) c = if c = 0 then r.init else 0 := fun c => by
      ext p p'
      simp only [cellBlock, state, submatrix_apply, of_apply, and_self]
      split_ifs <;> rfl
    have hm0 : A.circuit.m0 = 0 := rfl
    have hc0 : ∀ c, A.cellMem 0 c = 0 := fun _ => rfl
    simp only [hm0, hc0, h0]
    by_cases hm : m = 0
    · subst hm
      simp
    · rw [Pi.single_eq_of_ne hm, Finset.filter_false_of_mem fun c _ => Ne.symm hm,
        Finset.sum_empty]
  | succ t ih =>
    by_cases ht : t < n + 2
    · have hstep : r.toView.toViewRealization.stateFrom r.init (t + 1) m =
          ∑ m₀, ∑ kb : r.I ⟨t, ht⟩ × F2,
            if (A.kind ⟨t, ht⟩).op.upd m₀ ((A.kind ⟨t, ht⟩).bitOut kb.2) = m then
              r.vOp ⟨t, ht⟩ (A.circuit.gate ⟨t, ht⟩ m₀) kb *
                r.toView.toViewRealization.stateFrom r.init t m₀ *
                (r.vOp ⟨t, ht⟩ (A.circuit.gate ⟨t, ht⟩ m₀) kb)ᴴ else 0 := by
        rw [CMCircuit.ViewRealization.stateFrom_succ_of_lt _ _ ht]
        refine Finset.sum_congr rfl fun m₀ _ => Finset.sum_congr rfl fun kb _ => ?_
        exact if_congr (Iff.of_eq (congrArg (· = m) (QK.upd_outOf _ _ _ _))) rfl rfl
      rw [hstep]
      simp only [ih]
      calc _ = ∑ c₀, ∑ kb : r.I ⟨t, ht⟩ × F2,
            if (A.kind ⟨t, ht⟩).op.upd (A.cellMem t c₀) ((A.kind ⟨t, ht⟩).bitOut kb.2) = m
            then r.vOp ⟨t, ht⟩ (A.circuit.gate ⟨t, ht⟩ (A.cellMem t c₀)) kb *
                r.cellBlock (r.state t) c₀ *
                (r.vOp ⟨t, ht⟩ (A.circuit.gate ⟨t, ht⟩ (A.cellMem t c₀)) kb)ᴴ else 0 := by
            conv_rhs => rw [← Finset.sum_fiberwise Finset.univ (A.cellMem t)]
            refine Finset.sum_congr rfl fun m₀ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun kb _ => ?_
            split_ifs with hP
            · rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun c₀ hc₀ => ?_
              rw [(Finset.mem_filter.1 hc₀).2, ite_eq_left hP]
            · exact (Finset.sum_eq_zero fun c₀ hc₀ => by
                rw [(Finset.mem_filter.1 hc₀).2, ite_eq_right hP]).symm
        _ = ∑ c₀ with c₀ ⟨t, ht⟩ = 0, ∑ b : F2,
            if (A.kind ⟨t, ht⟩).op.upd (A.cellMem t c₀) ((A.kind ⟨t, ht⟩).bitOut b) = m
            then ∑ k, r.vOp ⟨t, ht⟩ (A.circuit.gate ⟨t, ht⟩ (A.cellMem t c₀)) (k, b) *
                r.cellBlock (r.state t) c₀ *
                (r.vOp ⟨t, ht⟩ (A.circuit.gate ⟨t, ht⟩ (A.cellMem t c₀)) (k, b))ᴴ else 0 := by
            conv_rhs => rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun c₀ _ => ?_
            by_cases h0 : c₀ ⟨t, ht⟩ = 0
            · rw [ite_eq_left h0, Fintype.sum_prod_type, Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ => ?_
              split_ifs <;> simp
            · rw [ite_eq_right h0]
              exact Finset.sum_eq_zero fun kb _ => by simp [r.cellBlock_state_eq_zero ht c₀ h0]
        _ = _ := by
            conv_rhs => rw [Finset.sum_filter, sum_cells_eq ⟨t, ht⟩]
            refine Finset.sum_congr rfl fun c₀ hc₀ => Finset.sum_congr rfl fun b _ => ?_
            have hc₀' : Function.update c₀ ⟨t, ht⟩ 0 = c₀ :=
              Function.update_eq_self_iff.2 (Finset.mem_filter.1 hc₀).2.symm
            rw [r.cellBlock_state_succ ht, cellMem_succ_of_lt A ht, Function.update_self,
              Function.update_idem, hc₀', cellMem_update_of_le A t ⟨t, ht⟩ le_rfl]
    · have hc : ∀ c, A.cellMem (t + 1) c = A.cellMem t c := fun c => by
        rw [cellMem, dite_eq_right ht]
      have hs : r.state (t + 1) = r.state t := by rw [state, dite_eq_right ht]
      rw [CMCircuit.ViewRealization.stateFrom_succ_of_le _ _ (Nat.not_lt.1 ht), ih]
      simp only [hc, hs]

/-- **Deferred measurement on outcome distributions.** -/
theorem outFrom_toView [DecidableEq Out] (r : A.MFReal F) :
    r.toView.toViewRealization.outFrom r.init = r.out := by
  funext o
  have hread : A.circuit.read = A.read := rfl
  simp only [CMCircuit.ViewRealization.outFrom, stateFrom_toView, Matrix.sum_apply, cellBlock,
    submatrix_apply, Complex.re_sum, hread]
  calc _ = ∑ m, ∑ c with A.cellMem (n + 2) c = m,
        ∑ x with A.read (A.cellMem (n + 2) c) x = o, ∑ e,
          (r.state (n + 2) ((x, e), c) ((x, e), c)).re := by
        refine Finset.sum_congr rfl fun m _ => ?_
        simp_rw [Finset.sum_comm (s := Finset.univ (α := Q → r.Eb))]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c hc => ?_
        rw [(Finset.mem_filter.1 hc).2]
    _ = ∑ c, ∑ x with A.read (A.cellMem (n + 2) c) x = o, ∑ e,
          (r.state (n + 2) ((x, e), c) ((x, e), c)).re := Finset.sum_fiberwise _ _ _
    _ = _ := by
        simp only [out, Finset.sum_filter, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> simp

/-- **Measurements can be delayed until the end under CP faults** (Section 15.3.1): a
realization of the measurement-free form of a circuit, with block-local CP faults confined to
`F`, has the outcome distribution of a realization of the circuit with measurements and
noiseless classical memory, with block-local CP faults seeing the selected gate confined to
`F`. -/
theorem exists_joint [DecidableEq Out] (r : A.MFReal F) :
    ∃ r' : A.circuit.JointRealization A.layout.blk F, r'.out = r.out := by
  refine ⟨⟨r.Eb, Unit, r.toView, r.init ⊗ₖ (1 : Matrix Unit Unit ℂ), ?_, ?_⟩, ?_⟩
  · exact r.init_psd.kronecker PosSemidef.one
  · rw [trace_kronecker, r.init_trace]
    simp
  · change r.toView.toViewRealization.outRef Unit _ = _
    rw [CMCircuit.ViewRealization.outRef_eq_outFrom, partialTraceRight_kronecker]
    simp only [trace_one, Fintype.card_unit, Nat.cast_one, one_smul]
    exact r.outFrom_toView

end MFReal

end QSpec

end MemTower

end HilbertMB
