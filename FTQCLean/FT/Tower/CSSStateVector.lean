/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSSInputPauli
import FTQCLean.FT.Tower.CSSGateState
import FTQCLean.FT.Tower.UnencodePrepares
import FTQCLean.FT.Tower.Noiseless.EncNorm

/-!
# The state prepared by the encoding circuit of a CSS state

The level-0 circuit `cssState V` of a binary code `V ≤ F₂^R` prepares `|+⟩` on the pivots of a
pivot basis of `V`, `|0⟩` on the other qubits, and then applies the controlled-NOT gates from
every pivot `p` to the non-pivots `j` with `(g_p)_j = 1`. This file computes its output state:
it is the uniform superposition of the codewords of `V`, so its density matrix is the CSS state
`CSSInput.cssRho V` (Gottesman, `arXiv:1310.2984v3`, Section 6, lines 449–502: the ideal
preparation circuit of the encoded state, whose output is the state that the input of the
threshold argument assumes).

The computation follows the state vector through the gates. After the preparations the vector
is constant on the configurations supported on the pivots (`hadamard_mulVec_flatVec`). A list of
controlled-NOT gates from controls in a set to targets outside it maps a vector `w` to
`u ↦ w (u + ∑ u_c e_t)` (`foldl_cnot_mulVec`); for the encoding network this shift is the
encoding map `PivotBasis.encX`, which lands on the pivots exactly on the codewords
(`encX_notMem_eq_zero_iff`). The normalization comes from unitarity of the gates.

## Main statements

* `FTQCLean.Tower.CSSStateVec.locOp_ofOps_mulVec`: the branch vector of the circuit is
  constant on `V` and zero outside it.
* `FTQCLean.Tower.cssState_prepares`: the circuit, with no correction, prepares `cssRho V`.
-/

open Matrix Finset FTQCLean.Semantics

namespace FTQCLean.Tower

namespace CSSStateVec

open Noiseless

/-! ### Products of instructions acting on vectors -/

theorem reverse_prod_mulVec {n : Type} [Fintype n] [DecidableEq n]
    (L : List (Matrix n n ℂ)) (v : n → ℂ) :
    L.reverse.prod *ᵥ v = L.foldl (fun w M => M *ᵥ w) v := by
  induction L generalizing v with
  | nil => simp
  | cons a L ih =>
    rw [List.reverse_cons, List.prod_append, List.prod_singleton, ← mulVec_mulVec, ih]
    rfl

variable {R : Type} [Fintype R] [DecidableEq R]

omit [Fintype R] in
theorem exists_gate_of_not_isMeas (o : Op R) (h : ¬ o.kind.IsMeas) :
    ∃ g, o.instr = .gate g := by
  rcases o with ⟨k, q⟩
  cases k <;> simp_all [Op.instr, Kind.IsMeas]

theorem instrMat_instr_zero_mem (o : Op R) (h : ¬ o.kind.IsMeas) :
    instrMat o.instr 0 ∈ Matrix.unitaryGroup (R → F2) ℂ := by
  obtain ⟨g, hg⟩ := exists_gate_of_not_isMeas o h
  rw [hg]
  simpa [instrMat] using g.toMatrix_mem_unitaryGroup

/-- The branch operator of the zero record of a fragment without measurements is unitary. -/
theorem locOp_zero_mem (P : Frag R) (h : ∀ l, ¬ (P.op l).kind.IsMeas) :
    P.locOp 0 ∈ Matrix.unitaryGroup (R → F2) ℂ := by
  refine Submonoid.list_prod_mem _ fun M hM => ?_
  obtain ⟨l, _, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hM)
  exact instrMat_instr_zero_mem _ (h l)

/-- A fragment without measurements records only the zero record. -/
theorem locOp_eq_zero_of_ne (P : Frag R) (h : ∀ l, ¬ (P.op l).kind.IsMeas) {s : P.Loc → F2}
    (hs : s ≠ 0) : P.locOp s = 0 := by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hs
  refine List.prod_eq_zero (List.mem_reverse.2 (List.mem_map.2 ⟨l, P.mem_order l, ?_⟩))
  obtain ⟨g, hg⟩ := exists_gate_of_not_isMeas _ (h l)
  rw [Pi.zero_apply] at hl
  rw [hg, instrMat, ite_eq_right_iff.2 fun h' => absurd h' hl]

/-! ### The preparations -/

/-- The vector equal to `κ` on the configurations supported on `S` and `0` elsewhere. -/
noncomputable def flatVec (S : Finset R) (κ : ℂ) : (R → F2) → ℂ :=
  fun t => if ∀ q ∉ S, t q = 0 then κ else 0

theorem hadamard_mulVec_flatVec {S : Finset R} {a : R} (ha : a ∉ S) (κ : ℂ) :
    Clifford.hadamard a *ᵥ flatVec S κ =
      flatVec (insert a S) (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * κ) := by
  funext t
  simp only [mulVec, dotProduct, Clifford.hadamard, Qubit.onSite_apply]
  rw [sum_eq_single (Function.update t a 0)]
  · have h1 : ∀ i ≠ a, t i = Function.update t a 0 i := fun i hi =>
      (Function.update_of_ne hi _ _).symm
    rw [ite_eq_left h1]
    have h2 : (∀ q ∉ S, Function.update t a 0 q = 0) ↔ ∀ q ∉ insert a S, t q = 0 := by
      constructor
      · intro h q hq
        rw [mem_insert, not_or] at hq
        simpa [Function.update_of_ne hq.1] using h q hq.2
      · intro h q hq
        by_cases hqa : q = a
        · subst hqa
          simp
        · rw [Function.update_of_ne hqa]
          exact h q (by simp [hqa, hq])
    simp only [flatVec, h2, Function.update_self, Qubit.hadamard,
      Matrix.smul_apply, of_apply, ZMod.val_zero, mul_zero, pow_zero, smul_eq_mul, mul_one]
    split_ifs <;> ring
  · intro s _ hs
    by_cases h : ∀ i ≠ a, t i = s i
    · have hsa : s a ≠ 0 := fun h0 => hs (by
        funext i
        by_cases hi : i = a
        · subst hi; simp [h0]
        · rw [Function.update_of_ne hi]; exact (h i hi).symm)
      have : flatVec S κ s = 0 := by
        simp only [flatVec]
        exact ite_eq_right_iff.2 fun h' => absurd (h' a ha) hsa
      simp [this]
    · simp [h]
  · simp

theorem instrMat_prepAt (P : Finset R) (a : R) :
    instrMat (CSSBell.prepAt P a).instr 0 = if a ∈ P then Clifford.hadamard a else 1 := by
  unfold CSSBell.prepAt
  split_ifs
  · simp only [Op.instr, instrMat, ite_true, CliffordGate.toMatrix]
    rfl
  · simp [Op.instr, instrMat, CliffordGate.toMatrix]

theorem foldl_prepAt (P : Finset R) (l : List R) (hl : l.Nodup) (S : Finset R)
    (hS : ∀ a ∈ l, a ∉ S) (κ : ℂ) :
    ∃ κ', ((l.map (CSSBell.prepAt P)).map fun o => instrMat o.instr 0).foldl
        (fun w M => M *ᵥ w) (flatVec S κ) = flatVec (S ∪ l.toFinset.filter (· ∈ P)) κ' := by
  induction l generalizing S κ with
  | nil => exact ⟨κ, by simp⟩
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.foldl_cons, instrMat_prepAt]
    by_cases haP : a ∈ P
    · rw [ite_eq_left haP, hadamard_mulVec_flatVec (hS a List.mem_cons_self)]
      obtain ⟨κ', h⟩ := ih hl.2 (insert a S) (fun b hb => by
        rw [mem_insert, not_or]
        exact ⟨fun e => hl.1 (e ▸ hb), hS b (List.mem_cons_of_mem _ hb)⟩) _
      refine ⟨κ', h.trans ?_⟩
      congr 1
      ext q
      simp only [mem_union, mem_insert, mem_filter, List.mem_toFinset, List.mem_cons]
      constructor
      · rintro ((rfl | h) | h) <;> tauto
      · rintro (h | ⟨rfl | h, h'⟩) <;> tauto
    · rw [ite_eq_right haP, one_mulVec]
      obtain ⟨κ', h⟩ := ih hl.2 S (fun b hb => hS b (List.mem_cons_of_mem _ hb)) κ
      refine ⟨κ', h.trans ?_⟩
      congr 1
      ext q
      simp only [mem_union, mem_filter, List.mem_toFinset, List.mem_cons]
      constructor
      · rintro (h | h) <;> tauto
      · rintro (h | ⟨rfl | h, h'⟩)
        · exact Or.inl h
        · exact absurd h' haP
        · exact Or.inr ⟨h, h'⟩

/-! ### The controlled-NOT gates -/

/-- The configuration read by a vector after a list of controlled-NOT gates: the target of
every gate is shifted by its control. -/
def cnotShift (l : List (R × R)) (u : R → F2) : R → F2 :=
  fun i => u i + (l.map fun pr => if pr.2 = i then u pr.1 else 0).sum

/-- `(CNOT_{c→t} w)(u) = w(CNOT(u))` (Gottesman, `arXiv:1310.2984v3`, Section 6). -/
theorem cnot_mulVec_apply {c t : R} (h : c ≠ t) (w : (R → F2) → ℂ) (u : R → F2) :
    (Clifford.cnot c t *ᵥ w) u = w (Function.update u t (u t + u c)) := by
  have key : ∀ s : R → F2,
      u = Function.update s t (s t + s c) ↔ s = Function.update u t (u t + u c) := by
    intro s
    constructor <;> rintro rfl <;> funext i <;> by_cases hi : i = t
    · subst hi; simp [Function.update_of_ne h, add_assoc, CharTwo.add_self_eq_zero]
    · simp [Function.update_of_ne hi]
    · subst hi; simp [Function.update_of_ne h, add_assoc, CharTwo.add_self_eq_zero]
    · simp [Function.update_of_ne hi]
  simp only [mulVec, dotProduct, Clifford.cnot, of_apply, key, ite_mul, one_mul, zero_mul,
    sum_ite_eq', mem_univ, ite_true]

theorem instrMat_cnotOr {c t : R} (h : c ≠ t) :
    instrMat (CSSBell.cnotOr c t).instr 0 = Clifford.cnot c t := by
  simp only [CSSBell.cnotOr, h, ↓reduceDIte, Op.instr, instrMat, ite_true, CliffordGate.toMatrix]
  rfl

theorem foldl_cnot_mulVec (P : Finset R) (l : List (R × R))
    (hl : ∀ pr ∈ l, pr.1 ∈ P ∧ pr.2 ∉ P) (w : (R → F2) → ℂ) :
    ((l.map fun pr => CSSBell.cnotOr pr.1 pr.2).map fun o => instrMat o.instr 0).foldl
      (fun w M => M *ᵥ w) w = fun u => w (cnotShift l u) := by
  induction l generalizing w with
  | nil =>
    funext u
    simp only [List.map_nil, List.foldl_nil]
    congr 1
    funext i
    simp [cnotShift]
  | cons pr l ih =>
    have hpr := hl pr List.mem_cons_self
    have hne : pr.1 ≠ pr.2 := fun e => hpr.2 (e ▸ hpr.1)
    simp only [List.map_cons, List.foldl_cons, instrMat_cnotOr hne]
    rw [ih fun pr' hpr' => hl pr' (List.mem_cons_of_mem _ hpr')]
    funext u
    rw [cnot_mulVec_apply hne]
    congr 1
    have hc : cnotShift l u pr.1 = u pr.1 := by
      rw [cnotShift, List.sum_eq_zero, add_zero]
      intro x hx
      obtain ⟨pr', hpr', rfl⟩ := List.mem_map.1 hx
      refine ite_eq_right_iff.2 fun e => absurd (e ▸ hpr.1) ?_
      exact (hl pr' (List.mem_cons_of_mem _ hpr')).2
    funext i
    by_cases hi : i = pr.2
    · subst hi
      rw [Function.update_self, hc]
      simp only [cnotShift, List.map_cons, List.sum_cons, ite_true]
      ring
    · rw [Function.update_of_ne hi]
      simp only [cnotShift, List.map_cons, List.sum_cons, Ne.symm hi, ite_false, zero_add]

variable {V : LinearCode F2 R}

/-- The shift of the encoding network is its action `PivotBasis.encX` on `X` parts. -/
theorem cnotShift_blockPairs (D : PivotBasis V) (u : R → F2) :
    cnotShift (CSSBell.blockPairs D (Function.Embedding.refl R)).toList u = D.encX u := by
  funext i
  simp only [cnotShift, Finset.sum_map_toList]
  exact congrArg (u i + ·) (CSSBell.sum_blockPairs_snd D (Function.Embedding.refl R) u i)

/-- The encoding network on `X` parts is an involution. -/
theorem encX_encX (D : PivotBasis V) (u : R → F2) : D.encX (D.encX u) = u := by
  funext j
  by_cases hj : j ∈ D.piv
  · rw [CSSInput.encX_apply_of_mem D _ hj, CSSInput.encX_apply_of_mem D _ hj]
  · have e1 : D.encX (D.encX u) j = D.encX u j +
        ∑ p, if p ∈ D.piv ∧ j ∉ D.piv ∧ D.vec p j = 1 then D.encX u p else 0 := rfl
    have e2 : D.encX u j = u j +
        ∑ p, if p ∈ D.piv ∧ j ∉ D.piv ∧ D.vec p j = 1 then u p else 0 := rfl
    rw [e1, sum_congr rfl fun p _ => ?_, e2, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    split_ifs with h
    · exact CSSInput.encX_apply_of_mem D _ h.1
    · rfl

/-- The image of `u` under the encoding network vanishes off the pivots exactly when `u` is a
codeword. -/
theorem encX_notMem_eq_zero_iff (D : PivotBasis V) (u : R → F2) :
    (∀ q ∉ D.piv, D.encX u q = 0) ↔ u ∈ V := by
  constructor
  · intro h
    rw [← encX_encX D u]
    exact D.encX_mem h
  · intro hu q hq
    rw [D.encX_of_mem hu]
    simp [hq]

/-! ### The branch vector -/

theorem ops_not_isMeas (D : PivotBasis V) : ∀ o ∈ CSSGate.ops D, ¬ o.kind.IsMeas := by
  intro o ho
  rcases List.mem_append.1 ho with h | h
  · obtain ⟨a, _, rfl⟩ := List.mem_map.1 h
    exact CSSBell.not_isMeas_prepAt _ _
  · exact (CSSGate.mem_rest_ops _ h).2

/-- The CSS state preparation has no measurement. -/
theorem cssState_op_not_isMeas (V : LinearCode F2 R) :
    ∀ l, ¬ ((cssState V).circ.frag.op l).kind.IsMeas :=
  fun _ => ops_not_isMeas _ _ (List.getElem_mem _)

open scoped Classical in
/-- **The branch vector of the CSS state preparation**: applied to `|0…0⟩`, the operations
`CSSGate.ops D` give a vector constant on the code `V` and zero outside it. -/
theorem locOp_ofOps_mulVec (D : PivotBasis V) :
    ∃ κ : ℂ, (Frag.ofOps (CSSGate.ops D)).locOp 0 *ᵥ Pi.single 0 1 =
      fun u => if u ∈ V then κ else 0 := by
  have e1 : (Frag.ofOps (CSSGate.ops D)).locOp 0 =
      ((CSSGate.ops D).map fun o => instrMat o.instr 0).reverse.prod := by
    rw [Frag.locOp]
    congr 2
    conv_rhs => rw [← List.map_getElem_finRange (CSSGate.ops D)]
    rw [List.map_map]
    rfl
  have e0 : (Pi.single 0 1 : (R → F2) → ℂ) = flatVec ∅ 1 := by
    funext t
    simp [flatVec, Pi.single_apply, funext_iff]
  have hpairs : ∀ pr ∈ (CSSBell.blockPairs D (Function.Embedding.refl R)).toList,
      pr.1 ∈ D.piv ∧ pr.2 ∉ D.piv := by
    intro pr hpr
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 (Finset.mem_toList.1 hpr)
    have ha' := (Finset.mem_filter.1 ha).2
    exact ⟨ha'.1, ha'.2.1⟩
  obtain ⟨κ, hκ⟩ := foldl_prepAt D.piv _ (nodup_toList (univ : Finset R)) ∅ (by simp) 1
  rw [e1, reverse_prod_mulVec, CSSGate.ops, List.map_append, List.foldl_append,
    e0, hκ, CSSBell.net, foldl_cnot_mulVec D.piv _ hpairs]
  have hS : (∅ ∪ ((univ : Finset R).toList.toFinset.filter (· ∈ D.piv))) = D.piv := by
    ext q
    simp
  refine ⟨κ, funext fun u => ?_⟩
  simp only [hS, flatVec, cnotShift_blockPairs, encX_notMem_eq_zero_iff]

end CSSStateVec

open CSSStateVec Noiseless

/-- A unitary matrix preserves the squared norm of a vector. -/
theorem nsq_unitary_mulVec {n : Type} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (v : n → ℂ) : nsq (U *ᵥ v) = nsq v := by
  rw [nsq_mulVec, ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.1 hU, one_mulVec,
    nsq_eq_re]

variable {R : Type} [Fintype R] [DecidableEq R]

open scoped Classical in
/-- **The CSS state preparation prepares the CSS state** (Gottesman, `arXiv:1310.2984v3`,
Section 6, lines 449–502): without correction, the output of the level-0 circuit `cssState V`
at every record is the probability of the record times the CSS state `cssRho V`, the pure state
of the uniform superposition of the codewords of `V`. -/
theorem cssState_prepares (V : LinearCode F2 R) : (cssState V).Prepares 0 (CSSInput.cssRho V) := by
  rw [OutCirc.prepares_iff]
  intro s
  have hP : Pauli.toMatrix (GenPauli.ofSymp ((cssState V).extendOut
      ((0 : ((cssState V).circ.Loc → F2) → Symp R F2) s))) = 1 := by
    have h : (GenPauli.ofSymp ((cssState V).extendOut
        ((0 : ((cssState V).circ.Loc → F2) → Symp R F2) s)) : Pauli (cssState V).circ.Q) = 1 := by
      ext1 <;> simp [GenPauli.ofSymp, OutCirc.extendOut, LinearMap.map_zero]
    rw [h, map_one]
  have : IsEmpty (OutRest (cssState V).out) := ⟨fun r => r.property r.val rfl⟩
  have htr : ∀ M : Matrix ((cssState V).circ.Q → F2) ((cssState V).circ.Q → F2) ℂ,
      outTrace (cssState V).out M = M := by
    intro M
    ext a b
    have hj : ∀ (x : R → F2) (c : OutRest (cssState V).out → F2),
        outJoin (cssState V).out x c = x := fun x c => funext fun q => outJoin_out x c q
    simp only [outTrace, hj, Fintype.sum_unique]
  rw [hP, one_mulVec, Frag.recLaw_eq_nsq, htr]
  by_cases hs : s = 0
  · subst hs
    obtain ⟨κ, hκ⟩ := locOp_ofOps_mulVec (PivotBasis.nonempty V).some
    have hψ : ∀ u : R → F2,
        ((cssState V).circ.frag.locOp 0 *ᵥ Pi.single 0 1) u = if u ∈ V then κ else 0 :=
      fun u => congrFun hκ u
    have hn : nsq ((cssState V).circ.frag.locOp 0 *ᵥ Pi.single 0 1) = 1 := by
      rw [nsq_unitary_mulVec (locOp_zero_mem _ (cssState_op_not_isMeas V))]
      simp [nsq, Pi.single_apply]
    have hn' : ∑ u : R → F2, Complex.normSq (if u ∈ V then κ else 0) = 1 := by
      rw [← hn, nsq]
      exact sum_congr rfl fun u _ => by rw [hψ u]
    have hk : κ * star κ * (Nat.card V : ℂ) = 1 := by
      have h := congrArg (fun x : ℝ => (x : ℂ)) hn'
      simp only [Complex.ofReal_sum, Complex.ofReal_one] at h
      rw [CSSInput.natCard_code_eq_sum, mul_sum]
      refine (sum_congr rfl fun u _ => ?_).trans h
      split_ifs <;> simp [Complex.mul_conj]
    have hk' : κ * star κ = ((Nat.card V : ℂ))⁻¹ := eq_inv_of_mul_eq_one_left hk
    ext u v
    rw [hn, Complex.ofReal_one, one_smul, vecMulVec_apply, Pi.star_apply, hψ u, hψ v]
    refine Eq.trans ?_ (CSSInput.cssRho_apply V u v).symm
    split_ifs <;> simp_all
  · rw [locOp_eq_zero_of_ne _ (cssState_op_not_isMeas V) hs, zero_mulVec]
    ext u v
    simp only [vecMulVec_apply, Pi.zero_apply, star_zero, mul_zero, nsq, Complex.normSq_zero,
      sum_const_zero, Complex.ofReal_zero, zero_smul]
    rfl

end FTQCLean.Tower
