/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertMemoryRectPath
import FTQCLean.FT.SteaneFTProtocol
import FTQCLean.FT.Lemma135General

/-!
# The good transversal rectangles of the compiler are correct

This file proves `QSpec.RectsOK` (Gottesman, Theorem 14.1 in decoded coordinates) at every
Hadamard, `CNOT`, classically controlled Pauli, memory-controlled one-qubit gate (`ColGate`) and
memory-controlled `CNOT` location of a circuit of the family `QSpec`, for
every realization of its Steane compilation with block-local CP faults seeing the selected gate
(environments of any type, faults depending on the selected gate), in the decoded coordinates of
all the blocks with their workspaces and environments (`Wd`, the code `cB`).

## The argument

The gadget of such a location is seven column locations, each acting on the qubits `(c, dq i)`
of the blocks `c` of the location and their environments. Sliced between configurations of the
workspaces and environments (`dsl`, the data slices), a column location is a transversal operator
with one nontrivial column (`dsl_eq_column`), the column gate times a scalar if the location is
not faulty (`colKM_ideal`); so the data slices of the gadget lie in the span of the transversal
gadgets with arbitrary operators on the faulty columns (`QSpec.dsl_cols`, generic column gates
`partG`, `colG`), which satisfy the multi-block GPP and GCP by Proposition 11.1
(`Stab.transversal_isGaMB`, `isGaMB_of_mem_span_partG`). They transfer to the logical qubits as
`F2` (`isGaMB_sCodeF`) and to the code with the workspaces and environments
(`BlockCode.isGaMB_envExt`, `isGaMB_cB`), and `QSpec.rect_of_gad` composes the gadget with the
kept trailing EC gadgets.

## Main results

* `QSpec.colGad_isGaMB` (**the multi-block GPP and GCP of the transversal gadgets in situ**),
  `QSpec.rect_of_isGaMB`, `QSpec.rect_of_colGad`.
* `QSpec.rect_cx`, `QSpec.rect_had`, `QSpec.rect_pauli` (**Theorem 14.1 for the transversal
  `CNOT`, Hadamard and classically controlled Pauli**, the controls reading the decoded memory,
  unchanged along the column Paulis): every Kraus operator of the decoded rectangle of a good
  location acts on the inputs passing the leading-EC filters as the ideal gate times a syndrome
  operator.
* `QSpec.rect_u1`, `QSpec.rect_ccx`: the same for the memory-controlled one-qubit gates (the
  column gates `ū` implementing the logical `u`, `ColGate`) and the memory-controlled `CNOT`s.
* `QSpec.rectsOKAt_of_unitary`: `RectsOKAt` at every such location.
* The logical gates: `cxL_submatrix`, `hadamard_submatrix_eF`, `pauliL_submatrix_eF`, `hU_hadM`,
  `hU_pauliM` (the transversal `H`, `X^x Z^z` and `CNOT` of the Steane code on the encoder).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Proposition 11.1, Theorem 10.1, Definitions 10.10, 10.11 (eqs. (10.12),
(10.14)), Section 12.3.1, Theorem 14.1 (eqs. (14.9)–(14.14)).
-/

open Finset Matrix
open scoped Kronecker ComplexOrder Pointwise

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC BlockCode EnvSlice EnvCode PauliFrame.TInjection SteaneCh

/-! ### Data slices of operators of the compiled circuit -/

section Slices

set_option synthInstance.maxSize 256

variable {Q : Type} [Fintype Q] [DecidableEq Q] {Eb : Type}

variable (Q Eb) in
/-- **The data qubits of the blocks and the rest** (workspaces and environments), as the register
of the compiled circuit. -/
def datM : (Q → Fin 7 → F2) × (Q → EM Eb) ≃ (Q × MQ → F2) × (Q × MQ → Eb) :=
  (eP Q (Fin 7 → F2) (EM Eb)).symm.trans (blkM Q Eb)

/-- **The data slice of an operator of the compiled circuit** between configurations `u`, `u'`
of the workspaces and environments of the blocks. -/
def dsl (u u' : Q → EM Eb) (M : Matrix ((Q × MQ → F2) × (Q × MQ → Eb))
    ((Q × MQ → F2) × (Q × MQ → Eb)) ℂ) : Matrix (Q → Fin 7 → F2) (Q → Fin 7 → F2) ℂ :=
  Matrix.of fun y y' => M (datM Q Eb (y, u)) (datM Q Eb (y', u'))

omit [Fintype Q] [DecidableEq Q] in
theorem dsl_eq (u u' : Q → EM Eb) (M : Matrix ((Q × MQ → F2) × (Q × MQ → Eb))
    ((Q × MQ → F2) × (Q × MQ → Eb)) ℂ) :
    dsl u u' M = esl u u' ((M.submatrix (blkM Q Eb) (blkM Q Eb)).submatrix
      (eP Q (Fin 7 → F2) (EM Eb)).symm (eP Q (Fin 7 → F2) (EM Eb)).symm) :=
  rfl

omit [Fintype Q] [DecidableEq Q] in
theorem datM_fst_dq (y : Q → Fin 7 → F2) (u : Q → EM Eb) (q : Q) (i : Fin 7) :
    (datM Q Eb (y, u)).1 (q, dq i) = y q i :=
  rfl

omit [Fintype Q] [DecidableEq Q] in
theorem datM_snd (y : Q → Fin 7 → F2) (u : Q → EM Eb) (x : Q × MQ) :
    (datM Q Eb (y, u)).2 x = (u x.1).2 x.2 :=
  rfl

omit [Fintype Q] [DecidableEq Q] in
theorem datM_fst_nondata (y y' : Q → Fin 7 → F2) (u u' : Q → EM Eb) (c : Q) {x : MQ}
    (hx : ∀ i, x ≠ dq i) (hu : (u c).1 = (u' c).1) :
    (datM Q Eb (y, u)).1 (c, x) = (datM Q Eb (y', u')).1 (c, x) := by
  change glM (y c) (u c).1.1 (u c).1.2.1 (u c).1.2.2 x =
    glM (y' c) (u' c).1.1 (u' c).1.2.1 (u' c).1.2.2 x
  rw [hu]
  rcases x with ⟨k, i⟩ | p
  · have hk : k ≠ 0 := fun h => hx i (by rw [h]; rfl)
    simp [glM, SteaneCh.gl, hk]
  · rfl

variable [Fintype Eb] [DecidableEq Eb]

omit [DecidableEq Eb] in
theorem dsl_mul (u u' : Q → EM Eb) (M N : Matrix ((Q × MQ → F2) × (Q × MQ → Eb))
    ((Q × MQ → F2) × (Q × MQ → Eb)) ℂ) :
    dsl u u' (M * N) = ∑ u'', dsl u u'' M * dsl u'' u' N := by
  ext y y'
  simp only [dsl, of_apply, Matrix.mul_apply, Matrix.sum_apply]
  rw [← (datM Q Eb).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]

omit [Fintype Eb] [DecidableEq Q] in
theorem dsl_one (u u' : Q → EM Eb) :
    dsl u u' (1 : Matrix ((Q × MQ → F2) × (Q × MQ → Eb)) ((Q × MQ → F2) × (Q × MQ → Eb)) ℂ) =
      (if u = u' then (1 : ℂ) else 0) • 1 := by
  ext y y'
  simp only [dsl, of_apply, Matrix.one_apply, (datM Q Eb).injective.eq_iff, Prod.mk.injEq,
    Matrix.smul_apply, smul_eq_mul]
  by_cases h : u = u' <;> by_cases h' : y = y' <;> simp [h, h']

end Slices

/-! ### Locations on one column of the data qubits -/

section Column

variable {Q : Type} [Fintype Q] [DecidableEq Q] {Eb : Type}

/-- **The column operator of a data slice**: the entries between data configurations supported
on the column `i` of the blocks of `S`. -/
def colKM (u u' : Q → EM Eb) (M : Matrix ((Q × MQ → F2) × (Q × MQ → Eb))
    ((Q × MQ → F2) × (Q × MQ → Eb)) ℂ) (S : Finset Q) (i : Fin 7) :
    Matrix ({c // c ∈ S} → F2) ({c // c ∈ S} → F2) ℂ :=
  Matrix.of fun x x' => dsl u u' M (CompiledEC.extC S i x) (CompiledEC.extC S i x')

/-- The workspaces and environments `u`, `u'` agree off the column `i` of the blocks of `S`. -/
def AgreeOffM (S : Finset Q) (i : Fin 7) (u u' : Q → EM Eb) : Prop :=
  (∀ c, (u c).1 = (u' c).1) ∧ ∀ c x, ¬(c ∈ S ∧ x = dq i) → (u c).2 x = (u' c).2 x

omit [Fintype Q] [DecidableEq Q] in
theorem mem_colM_iff (S : Finset Q) (i : Fin 7) (x : Q × MQ) :
    x ∈ S ×ˢ {dq i} ↔ x.1 ∈ S ∧ x.2 = dq i := by
  simp only [mem_product, mem_singleton]

omit [Fintype Q] [DecidableEq Q] in
theorem datM_agree {S : Finset Q} {i : Fin 7} {u u' : Q → EM Eb} (hA : AgreeOffM S i u u')
    {z z' : Q → Fin 7 → F2} (hz : ∀ c k, ¬(c ∈ S ∧ k = i) → z c k = z' c k) (x : Q × MQ)
    (hx : x ∉ S ×ˢ {dq i}) :
    (datM Q Eb (z, u)).1 x = (datM Q Eb (z', u')).1 x ∧
      (datM Q Eb (z, u)).2 x = (datM Q Eb (z', u')).2 x := by
  obtain ⟨c, q⟩ := x
  have hx' : ¬(c ∈ S ∧ q = dq i) := fun h => hx ((mem_colM_iff S i _).2 h)
  refine ⟨?_, hA.2 c q hx'⟩
  by_cases hq : ∃ k, q = dq k
  · obtain ⟨k, rfl⟩ := hq
    exact hz c k fun h => hx' ⟨h.1, by rw [h.2]⟩
  · push Not at hq
    exact datM_fst_nondata z z' u u' c hq (hA.1 c)

omit [Fintype Q] [DecidableEq Q] in
theorem eq_zero_of_not_agreeOffM {M : Matrix ((Q × MQ → F2) × (Q × MQ → Eb))
    ((Q × MQ → F2) × (Q × MQ → Eb)) ℂ} {S : Finset Q} {i : Fin 7}
    (hM : IsBlockLocal M (S ×ˢ {dq i})) {u u' : Q → EM Eb} (hA : ¬AgreeOffM S i u u')
    (z z' : Q → Fin 7 → F2) : M (datM Q Eb (z, u)) (datM Q Eb (z', u')) = 0 := by
  change regroupOp M (fun x => ((datM Q Eb (z, u)).1 x, (datM Q Eb (z, u)).2 x))
    (fun x => ((datM Q Eb (z', u')).1 x, (datM Q Eb (z', u')).2 x)) = 0
  unfold AgreeOffM at hA
  rw [not_and_or] at hA
  rcases hA with hA | hA
  · push Not at hA
    obtain ⟨c, hc⟩ := hA
    have : ∃ q, (∀ k, q ≠ dq k) ∧ (datM Q Eb (z, u)).1 (c, q) ≠ (datM Q Eb (z', u')).1 (c, q) := by
      by_contra hcon
      push Not at hcon
      apply hc
      have h1 := (wsOfB_eq_iff c (datM Q Eb (z, u)).1 (datM Q Eb (z', u')).1).2
        fun q hq => hcon q hq
      exact h1
    obtain ⟨q, hq, hne⟩ := this
    refine hM.1 _ _ ⟨(c, q), fun h => hq i ((mem_colM_iff S i _).1 h).2, fun h => hne ?_⟩
    exact congrArg Prod.fst h
  · push Not at hA
    obtain ⟨c, q, hcq, hne⟩ := hA
    exact hM.1 _ _ ⟨(c, q), fun h => hcq ((mem_colM_iff S i _).1 h).1
      ((mem_colM_iff S i _).1 h).2, fun h => hne (congrArg Prod.snd h)⟩

omit [DecidableEq Q] in
/-- **The data slice of an operator acting on the column `i` of the blocks of `S`** is a
transversal operator with the single nontrivial column `i`. -/
theorem dsl_eq_column [DecidableEq Q] {M : Matrix ((Q × MQ → F2) × (Q × MQ → Eb))
    ((Q × MQ → F2) × (Q × MQ → Eb)) ℂ} {S : Finset Q} {i : Fin 7}
    (hM : IsBlockLocal M (S ×ˢ {dq i})) (u u' : Q → EM Eb) :
    dsl u u' M = ManyBody.place (X := fun _ => Fin 7 → F2) S
      (QCode.transversalOp (X := fun _ : Fin 7 => F2)
        (Function.update (fun _ => 1) i (colKM u u' M S i))) := by
  ext y y'
  rw [ManyBody.place_apply, DepthOne.transversalOp_update_apply]
  by_cases hA : AgreeOffM S i u u'
  · by_cases hy : ∀ c k, ¬(c ∈ S ∧ k = i) → y c k = y' c k
    · have h1 : ∀ v ∉ S, y v = y' v := fun v hv => funext fun k => hy v k fun h => hv h.1
      have h2 : ∀ k ≠ i, (fun a : {c // c ∈ S} => y a k) = fun a : {c // c ∈ S} => y' a k :=
        fun k hk => funext fun a => hy a k fun h => hk h.2
      rw [ite_eq_left h1, ite_eq_left h2]
      have hext : ∀ (z : Q → Fin 7 → F2) c k, ¬(c ∈ S ∧ k = i) →
          CompiledEC.extC S i (fun a : {c // c ∈ S} => z a i) c k = 0 := fun z c k h => by
        simp [CompiledEC.extC, h]
      change regroupOp M (fun x => ((datM Q Eb (y, u)).1 x, (datM Q Eb (y, u)).2 x))
          (fun x => ((datM Q Eb (y', u')).1 x, (datM Q Eb (y', u')).2 x)) =
        regroupOp M (fun x => ((datM Q Eb (CompiledEC.extC S i fun a => y a i, u)).1 x,
            (datM Q Eb (CompiledEC.extC S i fun a => y a i, u)).2 x))
          (fun x => ((datM Q Eb (CompiledEC.extC S i fun a => y' a i, u')).1 x,
            (datM Q Eb (CompiledEC.extC S i fun a => y' a i, u')).2 x))
      refine hM.2 _ _ _ _ (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
      · obtain ⟨c, q⟩ := x
        obtain ⟨hc, rfl⟩ := (mem_colM_iff S i _).1 hx
        simp [datM_fst_dq, CompiledEC.extC, hc, datM_snd]
      · obtain ⟨c, q⟩ := x
        obtain ⟨hc, rfl⟩ := (mem_colM_iff S i _).1 hx
        simp [datM_fst_dq, CompiledEC.extC, hc, datM_snd]
      · obtain ⟨h1, h2⟩ := datM_agree hA hy x hx
        rw [h1, h2]
      · obtain ⟨h1, h2⟩ := datM_agree (z := CompiledEC.extC S i fun a => y a i)
          (z' := CompiledEC.extC S i fun a => y' a i) hA
          (fun c k h => by rw [hext _ c k h, hext _ c k h]) x hx
        rw [h1, h2]
    · push Not at hy
      obtain ⟨c, k, hck, hne⟩ := hy
      have h0 : dsl u u' M y y' = 0 := by
        change regroupOp M (fun x => ((datM Q Eb (y, u)).1 x, (datM Q Eb (y, u)).2 x))
          (fun x => ((datM Q Eb (y', u')).1 x, (datM Q Eb (y', u')).2 x)) = 0
        refine hM.1 _ _ ⟨(c, dq k), fun h => ?_, fun h => hne (congrArg Prod.fst h)⟩
        obtain ⟨h1, h2⟩ := (mem_colM_iff S i _).1 h
        exact hck h1 (dq_injective h2)
      rw [h0]
      symm
      split_ifs with h1 h2
      · exfalso
        by_cases hc : c ∈ S
        · exact hne (congrFun (h2 k (hck hc)) ⟨c, hc⟩)
        · exact hne (congrFun (h1 c hc) k)
      · rfl
      · rfl
  · have h0 : ∀ z z', dsl u u' M z z' = 0 := fun z z' => eq_zero_of_not_agreeOffM hM hA z z'
    rw [h0]
    split_ifs <;> simp [colKM, h0]

/-- The qubits `(c, dq i)`, `c ∈ S`: the column `i` of the data qubits of the blocks of `S`. -/
def colιM (S : Finset Q) (i : Fin 7) : {c // c ∈ S} → Q × MQ := fun c => (c.val, dq i)

omit [Fintype Q] [DecidableEq Q] in
theorem colιM_injective (S : Finset Q) (i : Fin 7) : Function.Injective (colιM S i) :=
  fun _ _ h => Subtype.ext (congrArg Prod.fst h)

/-- The environments of a configuration of the workspaces and environments of the blocks. -/
def envOfM (u : Q → EM Eb) : Q × MQ → Eb := fun x => (u x.1).2 x.2

omit [DecidableEq Q] in
open scoped Classical in
/-- **The column operator of an ideal location of a column**: the column gate, times the
environment operator, between equal workspaces. -/
theorem colKM_ideal [DecidableEq Q] (u u' : Q → EM Eb) (S : Finset Q)
    (i : Fin 7) (G : Matrix ({c // c ∈ S} → F2) ({c // c ∈ S} → F2) ℂ)
    (A : Matrix (Q × MQ → Eb) (Q × MQ → Eb) ℂ) :
    colKM u u' (liftI (colιM S i) G ⊗ₖ A) S i =
      (if ∀ c, (u c).1 = (u' c).1 then A (envOfM u) (envOfM u') else 0) • G := by
  have hcomp : ∀ (z : {c // c ∈ S} → F2) (w : Q → EM Eb),
      (datM Q Eb (CompiledEC.extC S i z, w)).1 ∘ colιM S i = z := by
    intro z w
    funext a
    simp [colιM, datM_fst_dq, CompiledEC.extC, a.property]
  have hoff : ∀ x x' : {c // c ∈ S} → F2, OffImg (colιM S i)
      (datM Q Eb (CompiledEC.extC S i x, u)).1 (datM Q Eb (CompiledEC.extC S i x', u')).1 ↔
      ∀ c, (u c).1 = (u' c).1 := by
    intro x x'
    constructor
    · intro hO c
      exact (wsOfB_eq_iff c _ _).2 fun q hq =>
        hO (c, q) fun a ha => hq i (congrArg Prod.snd ha).symm
    · rintro hw ⟨c, q⟩ hnot
      by_cases hq : ∃ k, q = dq k
      · obtain ⟨k, rfl⟩ := hq
        have hck : ¬(c ∈ S ∧ k = i) := fun h => hnot ⟨c, h.1⟩ (by simp [colιM, h.2])
        change CompiledEC.extC S i x c k = CompiledEC.extC S i x' c k
        simp [CompiledEC.extC, hck]
      · push Not at hq
        exact datM_fst_nondata _ _ u u' c hq (hw c)
  ext x x'
  simp only [colKM, dsl, of_apply, kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, liftI]
  by_cases h : ∀ c, (u c).1 = (u' c).1
  · rw [ite_eq_left ((hoff x x').2 h), ite_eq_left h, hcomp, hcomp, mul_comm]
    rfl
  · rw [ite_eq_right fun h' => h ((hoff x x').1 h'), ite_eq_right h, zero_mul, zero_mul]

omit [DecidableEq Q] in
theorem placeOn_update_smulM [DecidableEq Q] (S : Finset Q) (i : Fin 7) (c : ℂ)
    (K : Matrix ({c // c ∈ S} → F2) ({c // c ∈ S} → F2) ℂ) :
    ManyBody.place (X := fun _ => Fin 7 → F2) S (QCode.transversalOp (X := fun _ : Fin 7 => F2)
      (Function.update (fun _ => 1) i (c • K))) =
    c • ManyBody.place (X := fun _ => Fin 7 → F2) S (QCode.transversalOp (X := fun _ : Fin 7 => F2)
      (Function.update (fun _ => 1) i K)) := by
  ext y y'
  simp only [ManyBody.place_apply, DepthOne.transversalOp_update_apply, Matrix.smul_apply,
      smul_eq_mul]
  split_ifs <;> simp

end Column

/-! ### Transversal gadgets with arbitrary column gates -/

section Gadgets

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The partial transversal gadgets after `m` columns: the column gate `V i` on the good columns
before `m`, anything on the faulty columns before `m`, the identity from `m` on. -/
def partG (S : Finset Q) (V : Fin 7 → Matrix ({c // c ∈ S} → F2) ({c // c ∈ S} → F2) ℂ)
    (Fs : Finset (Fin 7)) (m : ℕ) : Set (Matrix (Q → Fin 7 → F2) (Q → Fin 7 → F2) ℂ) :=
  {M | ∃ W : Fin 7 → Matrix ({c // c ∈ S} → F2) ({c // c ∈ S} → F2) ℂ,
    (∀ i : Fin 7, m ≤ i.val → W i = 1) ∧ (∀ i : Fin 7, i.val < m → i ∉ Fs → W i = V i) ∧
      M = ManyBody.place (X := fun _ => Fin 7 → F2) S
        (QCode.transversalOp (X := fun _ : Fin 7 => F2) W)}

/-- The operators of the column `i`: the column gate if `i` is good, anything if it is faulty. -/
def colG (S : Finset Q) (V : Fin 7 → Matrix ({c // c ∈ S} → F2) ({c // c ∈ S} → F2) ℂ)
    (Fs : Finset (Fin 7)) (i : Fin 7) : Set (Matrix (Q → Fin 7 → F2) (Q → Fin 7 → F2) ℂ) :=
  {M | ∃ K : Matrix ({c // c ∈ S} → F2) ({c // c ∈ S} → F2) ℂ, (i ∈ Fs ∨ K = V i) ∧
    M = ManyBody.place (X := fun _ => Fin 7 → F2) S
      (QCode.transversalOp (X := fun _ : Fin 7 => F2) (Function.update (fun _ => 1) i K))}

theorem one_mem_partG (S : Finset Q) (V : Fin 7 → Matrix ({c // c ∈ S} → F2) ({c // c ∈ S} → F2) ℂ)
    (Fs : Finset (Fin 7)) : 1 ∈ partG S V Fs 0 :=
  ⟨fun _ => 1, fun _ _ => rfl, fun i hi => absurd hi (Nat.not_lt_zero _), by
    rw [QCode.transversalOp_one, ManyBody.place_one]⟩

theorem colG_mul_partG (S : Finset Q)
    (V : Fin 7 → Matrix ({c // c ∈ S} → F2) ({c // c ∈ S} → F2) ℂ) (Fs : Finset (Fin 7))
    (i : Fin 7) : colG S V Fs i * partG S V Fs i.val ⊆ partG S V Fs (i.val + 1) := by
  rintro _ ⟨_, ⟨K, hK, rfl⟩, _, ⟨W, hW1, hW2, rfl⟩, rfl⟩
  refine ⟨Function.update W i K, fun l hl => ?_, fun l hl hlF => ?_, ?_⟩
  · have hli : l ≠ i := fun h => by subst h; omega
    rw [Function.update_of_ne hli]
    exact hW1 l (by omega)
  · by_cases hli : l = i
    · subst hli
      rw [Function.update_self]
      exact hK.resolve_left hlF
    · rw [Function.update_of_ne hli]
      exact hW2 l (by have : l.val ≠ i.val := fun h => hli (Fin.ext h); omega) hlF
  · change ManyBody.place _ _ * ManyBody.place _ _ = _
    rw [← ManyBody.place_mul, QCode.transversalOp_mul]
    congr 2
    funext l
    by_cases hli : l = i
    · subst hli
      rw [Function.update_self, Function.update_self, hW1 l le_rfl, Matrix.mul_one]
    · rw [Function.update_of_ne hli, Function.update_of_ne hli, Matrix.one_mul]

/-- **Data slices of the locations of a column**: anything if faulty, the column gate if ideal. -/
theorem dsl_mem_colG {Eb : Type} (S : Finset Q)
    (V : Fin 7 → Matrix ({c // c ∈ S} → F2) ({c // c ∈ S} → F2) ℂ) (Fs : Finset (Fin 7))
    (i : Fin 7) {M : Matrix ((Q × MQ → F2) × (Q × MQ → Eb)) ((Q × MQ → F2) × (Q × MQ → Eb)) ℂ}
    (hM : IsBlockLocal M (S ×ˢ {dq i}))
    (hid : i ∉ Fs → ∃ A, M = liftI (colιM S i) (V i) ⊗ₖ A) (u u' : Q → EM Eb) :
    dsl u u' M ∈ Submodule.span ℂ (colG S V Fs i) := by
  rw [dsl_eq_column hM]
  by_cases hi : i ∈ Fs
  · exact Submodule.subset_span ⟨_, Or.inl hi, rfl⟩
  · obtain ⟨A, rfl⟩ := hid hi
    classical
    rw [colKM_ideal, placeOn_update_smulM]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, Or.inr rfl, rfl⟩)

end Gadgets

/-! ### The multi-block GPP and GCP of complete transversal gadgets -/

section Span

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **Every operator in the span of the complete transversal gadgets with unitary column gates
implementing `U` satisfies the multi-block GPP and GCP** of the Steane code (`t = 1`,
Proposition 11.1 with Theorem 10.1, `Stab.transversal_isGaMB`). -/
theorem isGaMB_of_mem_span_partG (S : Finset Q)
    (V : Fin 7 → Matrix ({c // c ∈ S} → F2) ({c // c ∈ S} → F2) ℂ) (hV : ∀ i, (V i)ᴴ * V i = 1)
    {U : Matrix ({c // c ∈ S} → Fin 1 → F2) ({c // c ∈ S} → Fin 1 → F2) ℂ}
    (hU : QCode.transversalOp (X := fun _ : Fin 7 => F2) V *
      piKronecker (fun _ : {c // c ∈ S} => DepthOne.sFrame.encoderMatrix DepthOne.sZero) =
      piKronecker (fun _ : {c // c ∈ S} => DepthOne.sFrame.encoderMatrix DepthOne.sZero) * U)
    (Fs : Finset (Fin 7)) {M : Matrix (Q → Fin 7 → F2) (Q → Fin 7 → F2) ℂ}
    (hM : M ∈ Submodule.span ℂ (partG S V Fs 7)) :
    DepthOne.sCode.IsGaMB 1 S (ManyBody.place (X := fun _ => Fin 1 → F2) S U) M Fs.card := by
  induction hM using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨W, -, hW2, rfl⟩ := hx
    have hV' : ∀ i, V i * (V i)ᴴ = 1 := fun i => mul_eq_one_comm.1 (hV i)
    have hW : W = fun i => (W i * (V i)ᴴ) * V i := by
      funext i
      rw [Matrix.mul_assoc, hV i, Matrix.mul_one]
    rw [hW]
    exact IsGaMB.place (Stab.transversal_isGaMB DepthOne.sFrame_isMinWeight
      Steane713.distGE_code hV hU le_rfl fun i hi => by rw [hW2 i i.isLt hi, hV' i])
  | zero => exact DepthOne.sCode.isGaMB_zero _ _ _
  | add x y _ _ hx hy => exact hx.add hy
  | smul c x _ hx => exact hx.smul c

end Span

/-! ### From the Steane code to the code of the blocks of the compiled circuit -/

section Transport

set_option synthInstance.maxSize 256

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The logical register of the blocks, as `F2` or as `Fin 1 → F2`. -/
def eFQ (Q : Type) : (Q → F2) ≃ (Q → Fin 1 → F2) :=
  Equiv.piCongrRight fun _ => eF

theorem sCodeF_gDec_conj (op : Matrix (Q → Fin 7 → F2) (Q → Fin 7 → F2) ℂ) :
    sCodeF.gDec Q * op * (sCodeF.gDec Q)ᴴ =
      (DepthOne.sCode.gDec Q * op * (DepthOne.sCode.gDec Q)ᴴ).submatrix
        (Equiv.prodCongr (eFQ Q) (Equiv.refl _)) (Equiv.prodCongr (eFQ Q) (Equiv.refl _)) := by
  rw [sCodeF_gDec]
  ext a b
  exact mul_mul_conjTranspose_submatrix _ _ _ a b

theorem sCodeF_filt_conj (S : Finset Q) (r : Q → ℕ) :
    (1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ sCodeF.gFilt S r =
      ((1 : Matrix (Q → Fin 1 → F2) (Q → Fin 1 → F2) ℂ) ⊗ₖ DepthOne.sCode.gFilt S r).submatrix
        (Equiv.prodCongr (eFQ Q) (Equiv.refl _)) (Equiv.prodCongr (eFQ Q) (Equiv.refl _)) := by
  ext ⟨x, s⟩ ⟨x', s'⟩
  simp only [kroneckerMap_apply, submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl,
    Prod.map_apply, id_eq, Matrix.one_apply, (eFQ Q).injective.eq_iff]
  rfl

omit [Fintype Q] [DecidableEq Q] in
theorem kron_submatrix_eFQ {R : Type} (U : Matrix (Q → Fin 1 → F2) (Q → Fin 1 → F2) ℂ)
    (A0 : Matrix R R ℂ) :
    (U ⊗ₖ A0).submatrix (Equiv.prodCongr (eFQ Q) (Equiv.refl _))
      (Equiv.prodCongr (eFQ Q) (Equiv.refl _)) = U.submatrix (eFQ Q) (eFQ Q) ⊗ₖ A0 := by
  ext ⟨x, s⟩ ⟨x', s'⟩
  rfl

/-- **The multi-block properties transported to the logical qubits as `F2`.** -/
theorem isGaMB_sCodeF {t : ℕ} {S : Finset Q} {U : Matrix (Q → Fin 1 → F2) (Q → Fin 1 → F2) ℂ}
    {op : Matrix (Q → Fin 7 → F2) (Q → Fin 7 → F2) ℂ} {s : ℕ}
    (h : DepthOne.sCode.IsGaMB t S U op s) :
    sCodeF.IsGaMB t S (U.submatrix (eFQ Q) (eFQ Q)) op s := by
  refine ⟨h.supp, fun r hr => ?_, fun r hr => ?_⟩
  · rw [sCodeF_gDec_conj, sCodeF_filt_conj, sCodeF_filt_conj, submatrix_mul_equiv,
      submatrix_mul_equiv, submatrix_mul_equiv, h.gpp r hr]
  · obtain ⟨A0, hA0⟩ := h.gcp r hr
    refine ⟨A0, ?_⟩
    rw [sCodeF_gDec_conj, sCodeF_filt_conj, submatrix_mul_equiv, hA0, kron_submatrix_eFQ]

variable {Eb : Type} [Fintype Eb] [DecidableEq Eb]

/-- **The multi-block properties of an operator of the compiled circuit, in the code of its
blocks**, from those of its data slices. -/
theorem isGaMB_cB (e₀ : EM Eb) {t : ℕ} {S : Finset Q} {U : Matrix (Q → F2) (Q → F2) ℂ}
    {G : Matrix ((Q × MQ → F2) × (Q × MQ → Eb)) ((Q × MQ → F2) × (Q × MQ → Eb)) ℂ} {s : ℕ}
    (hG : IsBlockLocal G (univ.filter fun x : Q × MQ => x.1 ∈ S))
    (h : ∀ u u' : Q → EM Eb, sCodeF.IsGaMB t S U (dsl u u' G) s) :
    (cB Eb e₀).IsGaMB t S U (G.submatrix (blkM Q Eb) (blkM Q Eb)) s :=
  isGaMB_envExt sCodeF e₀ (isSupportedOn_blkM hG) h

omit [Fintype Eb] [DecidableEq Eb] in
theorem place1_filt_mul_gFilt [Fintype Eb] [DecidableEq Eb] (e₀ : EM Eb) {S : Finset Q}
    {b : Q} (hb : b ∈ S) (m : ℕ) :
    ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 b ((cB Eb e₀).filt m)) *
      ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt S fun _ => m) =
      (1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt S fun _ => m := by
  rw [← mul_kronecker_mul, Matrix.one_mul, ← Finset.insert_erase hb,
    gFilt_insert _ (Finset.notMem_erase b S), ← Matrix.mul_assoc, place1_mul,
    (cB Eb e₀).filt_mul_self]

/-- **The two hypotheses of `QSpec.rect_of_gad` from the multi-block GPP and GCP.** -/
theorem gad_of_isGaMB (e₀ : EM Eb) {S : Finset Q} {U : Matrix (Q → F2) (Q → F2) ℂ}
    {G : Matrix ((Q × MQ → F2) × (Q × MQ → Eb)) ((Q × MQ → F2) × (Q × MQ → Eb)) ℂ} {s : ℕ}
    (h : (cB Eb e₀).IsGaMB 1 S U (G.submatrix (blkM Q Eb) (blkM Q Eb)) s) (rr : Q → ℕ)
    (hr : ∑ b ∈ S, rr b + s ≤ 1) :
    (∃ A0 : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ, Wd Q e₀ * G * (Wd Q e₀)ᴴ *
      ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt S rr) = U ⊗ₖ A0) ∧
    ∀ b ∈ S, ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 b ((cB Eb e₀).filt
      (∑ c ∈ S, rr c + s))) * (Wd Q e₀ * G * (Wd Q e₀)ᴴ *
        ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt S rr)) =
      Wd Q e₀ * G * (Wd Q e₀)ᴴ * ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt S rr) := by
  rw [Wd_conj]
  refine ⟨h.gcp rr hr, fun b hb => ?_⟩
  rw [← h.gpp rr hr, ← Matrix.mul_assoc, ← Matrix.mul_assoc, place1_filt_mul_gFilt e₀ hb]

end Transport

/-! ### Single-block transversal gates -/

section Single

variable {Q : Type} [DecidableEq Q]

theorem place1_single {q : Q} (v : Matrix F2 F2 ℂ) :
    place1 (⟨q, Finset.mem_singleton_self q⟩ : {c // c ∈ ({q} : Finset Q)}) v =
      piKronecker fun _ : {c // c ∈ ({q} : Finset Q)} => v := by
  rw [place1]
  congr 1
  funext c
  have hc : c = ⟨q, Finset.mem_singleton_self q⟩ := Subtype.ext (Finset.mem_singleton.1 c.property)
  rw [hc, Function.update_self]

theorem place1_single' {q : Q} {Y : Type} [DecidableEq Y] (v : Matrix Y Y ℂ) :
    place1 (⟨q, Finset.mem_singleton_self q⟩ : {c // c ∈ ({q} : Finset Q)}) v =
      piKronecker fun _ : {c // c ∈ ({q} : Finset Q)} => v := by
  rw [place1]
  congr 1
  funext c
  have hc : c = ⟨q, Finset.mem_singleton_self q⟩ := Subtype.ext (Finset.mem_singleton.1 c.property)
  rw [hc, Function.update_self]

omit [DecidableEq Q] in
theorem transversalOp_const {B : Type} [Fintype B] (v : Matrix F2 F2 ℂ) :
    QCode.transversalOp (X := fun _ : Fin 7 => F2) (fun _ => piKronecker fun _ : B => v) =
      piKronecker fun _ : B => piKronecker fun _ : Fin 7 => v := by
  ext σ τ
  rw [QCode.transversalOp_apply, piKronecker_apply]
  simp only [piKronecker_apply]
  exact Finset.prod_comm

/-- **A transversal gate on one block implementing `u` on the encoder.** -/
theorem hU_single (q : Q) (v : Matrix F2 F2 ℂ) (u : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ)
    (h : piKronecker (fun _ : Fin 7 => v) * DepthOne.sFrame.encoderMatrix DepthOne.sZero =
      DepthOne.sFrame.encoderMatrix DepthOne.sZero * u) :
    QCode.transversalOp (X := fun _ : Fin 7 => F2)
        (fun _ => place1 (⟨q, Finset.mem_singleton_self q⟩ : {c // c ∈ ({q} : Finset Q)}) v) *
      piKronecker (fun _ : {c // c ∈ ({q} : Finset Q)} =>
        DepthOne.sFrame.encoderMatrix DepthOne.sZero) =
      piKronecker (fun _ : {c // c ∈ ({q} : Finset Q)} =>
        DepthOne.sFrame.encoderMatrix DepthOne.sZero) *
        place1 (⟨q, Finset.mem_singleton_self q⟩ : {c // c ∈ ({q} : Finset Q)}) u := by
  rw [place1_single, place1_single', transversalOp_const, piKronecker_mul, piKronecker_mul]
  refine congrArg piKronecker ?_
  funext _
  exact h

theorem placeOn_single [Fintype Q] (q : Q) (u : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ) :
    ManyBody.place (X := fun _ => Fin 1 → F2) ({q} : Finset Q)
        (place1 (⟨q, Finset.mem_singleton_self q⟩ : {c // c ∈ ({q} : Finset Q)}) u) =
      place1 q u := by
  ext σ τ
  rw [ManyBody.place_apply, place1_apply', place1_apply' q]
  have hu : ∀ c : {c // c ∈ ({q} : Finset Q)}, c = ⟨q, Finset.mem_singleton_self q⟩ :=
    fun c => Subtype.ext (Finset.mem_singleton.1 c.property)
  rw [ite_eq_left fun c hc => absurd (hu c) hc, mul_one]
  by_cases h : ∀ c, c ≠ q → σ c = τ c
  · rw [ite_eq_left fun v hv => h v fun e => hv (e ▸ Finset.mem_singleton_self q),
      ite_eq_left h, mul_one]
  · rw [ite_eq_right fun h' => h fun c hc => h' c (by simpa using hc), ite_eq_right h, mul_zero]

theorem place1_submatrix_eFQ [Fintype Q] (q : Q) (u : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ) :
    (place1 q u).submatrix (eFQ Q) (eFQ Q) = place1 q (u.submatrix eF eF) := by
  ext σ τ
  rw [submatrix_apply, place1_apply', place1_apply', submatrix_apply]
  congr 2
  apply propext
  refine forall_congr' fun c => imp_congr_right fun _ => ?_
  exact eF.injective.eq_iff

theorem unitary_place1 {B : Type} [Fintype B] [DecidableEq B] (b : B) {v : Matrix F2 F2 ℂ}
    (hv : vᴴ * v = 1) : (place1 b v)ᴴ * place1 b v = 1 := by
  rw [place1_conjTranspose, place1_mul, hv, place1_one]

omit [DecidableEq Q] in
/-- **The logical Hadamard of the Steane code, on the logical qubit as `F2`.** -/
theorem hadamard_submatrix_eF :
    (Clifford.hadamard (0 : Fin 1)).submatrix eF eF = hadM := by
  ext a b
  rw [submatrix_apply, Clifford.hadamard, Qubit.onSite_eq_piKronecker, piKronecker_apply,
      Fintype.prod_unique]
  simp only [Fin.default_eq_zero, Function.update_self]
  change Qubit.hadamard a b = hb a b
  rw [Qubit.hadamard, hb, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  congr 1
  rcases f2_cases a with rfl | rfl <;> rcases f2_cases b with rfl | rfl <;>
    simp [PauliFrame.ECCircuit.sgn_one, f2_val_one]

/-- The logical Pauli `X̄^x Z̄^z` of the Steane code. -/
noncomputable def pauliL (x z : F2) : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ :=
  (if x = 1 then SteaneMagicDet.xL else 1) * (if z = 1 then SteaneMagicT.zL else 1)

omit [DecidableEq Q] in
theorem xOne_eq : SteaneMagicDet.xOne = pauliM 1 0 := by
  ext t s
  simp only [SteaneMagicDet.xOne, pauliM, Matrix.of_apply, zero_mul]
  simp

omit [DecidableEq Q] in
theorem zOne_eq : SteaneMagicT.zOne = pauliM 0 1 := by
  ext t s
  simp only [SteaneMagicT.zOne, SteaneMagicT.phOne, pauliM, Matrix.of_apply, diagonal_apply,
    add_zero, one_mul]
  rcases f2_cases t with rfl | rfl <;> rcases f2_cases s with rfl | rfl <;> simp [f2_val_one]

omit [DecidableEq Q] in
theorem pauliM_eq (x z : F2) :
    pauliM x z = (if x = 1 then pauliM 1 0 else 1) * (if z = 1 then pauliM 0 1 else 1) := by
  ext t s
  rcases f2_cases x with rfl | rfl <;> rcases f2_cases z with rfl | rfl <;>
    rcases f2_cases t with rfl | rfl <;> rcases f2_cases s with rfl | rfl <;>
    simp [pauliM, Matrix.mul_apply, f2_val_one, f2_one_add_one, Matrix.one_apply]

theorem hU_pauliM (x z : F2) :
    piKronecker (fun _ : Fin 7 => pauliM x z) * DepthOne.sFrame.encoderMatrix DepthOne.sZero =
      DepthOne.sFrame.encoderMatrix DepthOne.sZero * pauliL x z := by
  have hx := SteaneMagicDet.hU_xOne (z := DepthOne.sZero) DepthOne.sFrame_zbar
    DepthOne.sFrame_xbar
  have hz := SteaneMagicT.hU_zOne (z := DepthOne.sZero) DepthOne.sFrame_zbar
    DepthOne.sFrame_xbar
  rw [xOne_eq] at hx
  rw [zOne_eq] at hz
  have hX : piKronecker (fun _ : Fin 7 => if x = 1 then pauliM 1 0 else 1) *
      DepthOne.sFrame.encoderMatrix DepthOne.sZero = DepthOne.sFrame.encoderMatrix DepthOne.sZero *
        (if x = 1 then SteaneMagicDet.xL else 1) := by
    split_ifs
    · exact hx
    · rw [piKronecker_one, Matrix.one_mul, Matrix.mul_one]
  have hZ : piKronecker (fun _ : Fin 7 => if z = 1 then pauliM 0 1 else 1) *
      DepthOne.sFrame.encoderMatrix DepthOne.sZero = DepthOne.sFrame.encoderMatrix DepthOne.sZero *
        (if z = 1 then SteaneMagicT.zL else 1) := by
    split_ifs
    · exact hz
    · rw [piKronecker_one, Matrix.one_mul, Matrix.mul_one]
  rw [pauliM_eq, ← piKronecker_mul, Matrix.mul_assoc, hZ, ← Matrix.mul_assoc, hX, pauliL,
    Matrix.mul_assoc]

omit [DecidableEq Q] in
theorem pauliL_submatrix_eF (x z : F2) : (pauliL x z).submatrix eF eF = pauliM x z := by
  have hxL : SteaneMagicDet.xL.submatrix eF eF = pauliM 1 0 := by
    ext a b
    have h := SteaneMagicDet.xL_mulVec_apply (Pi.single (eF b) 1) (eF a)
    rw [mulVec_single_one] at h
    rw [submatrix_apply, show SteaneMagicDet.xL (eF a) (eF b) =
      SteaneMagicDet.xL.col (eF b) (eF a) from rfl, h]
    simp only [pauliM, Matrix.of_apply, zero_mul, Pi.single_apply]
    rcases f2_cases a with rfl | rfl <;> rcases f2_cases b with rfl | rfl <;>
      simp [eF, funext_iff, f2_one_add_one]
  have hzL : SteaneMagicT.zL.submatrix eF eF = pauliM 0 1 := by
    ext a b
    simp only [submatrix_apply, SteaneMagicT.zL, SteaneMagicT.phL, diagonal_apply, pauliM,
      Matrix.of_apply, add_zero, one_mul]
    rcases f2_cases a with rfl | rfl <;> rcases f2_cases b with rfl | rfl <;>
      simp [eF, funext_iff, f2_val_one]
  rw [pauliL, ← submatrix_mul_equiv _ _ _ eF eF, pauliM_eq]
  congr 1
  · split_ifs
    · exact hxL
    · exact submatrix_one_equiv eF
  · split_ifs
    · exact hzL
    · exact submatrix_one_equiv eF

theorem hU_hadM : piKronecker (fun _ : Fin 7 => hadM) * DepthOne.sFrame.encoderMatrix DepthOne.sZero
    =
    DepthOne.sFrame.encoderMatrix DepthOne.sZero * Clifford.hadamard (0 : Fin 1) :=
  SteaneFTProtocol.hU_hadOne DepthOne.sFrame_zbar DepthOne.sFrame_xbar

end Single

/-! ### The column stretch of a segment -/

namespace QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} (A : QSpec Q n Out)
  {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F' : Finset (Fin (A.nc + 2))}
  (r : A.compile.circuit.ViewLocalRealization A.compile.blk Eb F')

/-- **An invariant of the memory along a path through consecutive locations.** -/
theorem pathNxt_finRng_inv (a K : ℕ) (P : (Q × MQ → F2) → Prop)
    (hP : ∀ (y : Fin (A.nc + 2)), a ≤ y.val → y.val < a + K → ∀ m k, P m →
      P (A.compile.vnxt r.toViewRealization y m k)) :
    ∀ N ≤ K, a + N ≤ A.nc + 2 → ∀ (l : List (Fin (A.nc + 2))), l = finRng (A.nc + 2) a N →
      ∀ (m : Q × MQ → F2) (p : A.compile.PathIdx r.toViewRealization l), P m →
        P (A.compile.pathNxt r.toViewRealization l m p)
  | 0, _, _, l, hl, m, p, hm => by
    subst hl
    exact hm
  | N + 1, hNK, haN, l, hl, m, p, hm => by
    have h : a + N < A.nc + 2 := by omega
    rw [finRng_succ_of_lt h] at hl
    subst hl
    obtain ⟨p1, p2, h12⟩ := A.compile.pathOp_append r.toViewRealization _ _ p
    rw [(h12 m).2]
    exact hP ⟨a + N, h⟩ (by simp) (by simp only; omega) _ p2.1
      (pathNxt_finRng_inv a K P hP N (by omega) (by omega) _ rfl m p1 hm)

set_option synthInstance.maxSize 256 in
/-- **The data slices of a path through `N ≤ 7` column locations** lie in the span of the partial
transversal gadgets: the `i`-th location acts on the column `i` of the blocks of `S`, as the
column gate `V i` if it is not on the fault path `Fs` (for the memories of an invariant `P`). -/
theorem dsl_cols (a : ℕ) (S : Finset Q)
    (V : Fin 7 → Matrix ({c // c ∈ S} → F2) ({c // c ∈ S} → F2) ℂ) (Fs : Finset (Fin 7))
    (P : (Q × MQ → F2) → Prop)
    (hP : ∀ (y : Fin (A.nc + 2)), a ≤ y.val → y.val < a + 7 → ∀ m k, P m →
      P (A.compile.vnxt r.toViewRealization y m k))
    (hcol : ∀ (i : Fin 7) (y : Fin (A.nc + 2)), y.val = a + i.val → ∀ (m : Q × MQ → F2), P m →
      ∀ (k : r.I y), IsBlockLocal (r.op y ((A.compile.kind y).op.gate m) k) (S ×ˢ {dq i}) ∧
        (i ∉ Fs → ∃ Aop : Matrix (Q × MQ → Eb) (Q × MQ → Eb) ℂ,
          r.op y ((A.compile.kind y).op.gate m) k = liftI (colιM S i) (V i) ⊗ₖ Aop)) :
    ∀ N ≤ 7, a + N ≤ A.nc + 2 → ∀ (l : List (Fin (A.nc + 2))), l = finRng (A.nc + 2) a N →
      ∀ (m : Q × MQ → F2) (p : A.compile.PathIdx r.toViewRealization l), P m →
        ∀ (u u' : Q → EM Eb), dsl u u' (A.compile.pathOp r.toViewRealization l m p) ∈
          Submodule.span ℂ (partG S V Fs N)
  | 0, _, _, l, hl, m, p, _, u, u' => by
    subst hl
    change dsl u u' 1 ∈ _
    rw [dsl_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (one_mem_partG S V Fs))
  | N + 1, hN, haN, l, hl, m, p, hm, u, u' => by
    have h : a + N < A.nc + 2 := by omega
    rw [finRng_succ_of_lt h] at hl
    subst hl
    obtain ⟨p1, p2, h12⟩ := A.compile.pathOp_append r.toViewRealization _ _ p
    rw [(h12 m).1]
    have e : A.compile.pathOp r.toViewRealization [⟨a + N, h⟩]
        (A.compile.pathNxt r.toViewRealization (finRng (A.nc + 2) a N) m p1) p2 =
        r.op ⟨a + N, h⟩ ((A.compile.kind ⟨a + N, h⟩).op.gate
          (A.compile.pathNxt r.toViewRealization (finRng (A.nc + 2) a N) m p1)) p2.1 := by
      change (1 : Matrix ((Q × MQ → F2) × (Q × MQ → Eb)) ((Q × MQ → F2) × (Q × MQ → Eb)) ℂ) *
        _ = _
      rw [Matrix.one_mul]
    rw [e, dsl_mul]
    refine Submodule.sum_mem _ fun u'' _ => ?_
    have hc := hcol ⟨N, by omega⟩ ⟨a + N, h⟩ rfl
      (A.compile.pathNxt r.toViewRealization (finRng (A.nc + 2) a N) m p1)
      (A.pathNxt_finRng_inv r a 7 P hP N (by omega) (by omega) _ rfl m p1 hm) p2.1
    have h1 := dsl_mem_colG S V Fs ⟨N, by omega⟩ hc.1 hc.2 u u''
    have h2 := dsl_cols a S V Fs P hP hcol N (by omega) (by omega) _ rfl m p1 hm u'' u'
    have h3 := Submodule.mul_mem_mul h1 h2
    rw [Submodule.span_mul_span] at h3
    exact Submodule.span_mono (colG_mul_partG S V Fs ⟨N, by omega⟩) h3

/-- The faulty columns of the gadget of `j`. -/
noncomputable def colF (F' : Finset (Fin (A.nc + 2))) (j : Fin (n + 2)) : Finset (Fin 7) :=
  univ.filter fun i : Fin 7 => A.segLoc j i.val ∈ F'

theorem card_colF (F' : Finset (Fin (A.nc + 2))) (j : Fin (n + 2)) :
    (A.colF F' j).card = (A.stretchFaults F' j 0 7).card := by
  rw [stretchFaults, filtF, colF, ← Finset.card_map Fin.valEmbedding]
  congr 1
  ext l
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
    Finset.mem_range, zero_add]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i.isLt, hi⟩
  · rintro ⟨hl, hF⟩
    exact ⟨⟨l, hl⟩, hF, rfl⟩

set_option synthInstance.maxSize 256 in
/-- **The multi-block GPP and GCP of a transversal gadget of the compiled circuit**: if the first
seven locations of the segment of `j` act, on the memories of an invariant `P`, on the columns of
the blocks `S` with the unitary column gates `V` implementing the logical gate `U`, every Kraus
operator of the path through them satisfies, in the code of the blocks with their workspaces and
environments, the multi-block GPP and GCP for `U` with as many faults as faulty columns. -/
theorem colGad_isGaMB (e₀ : EM Eb) {j : Fin (n + 2)} (S : Finset Q)
    (V : Fin 7 → Matrix ({c // c ∈ S} → F2) ({c // c ∈ S} → F2) ℂ) (hV : ∀ i, (V i)ᴴ * V i = 1)
    {US : Matrix ({c // c ∈ S} → Fin 1 → F2) ({c // c ∈ S} → Fin 1 → F2) ℂ}
    (hU : QCode.transversalOp (X := fun _ : Fin 7 => F2) V *
      piKronecker (fun _ : {c // c ∈ S} => DepthOne.sFrame.encoderMatrix DepthOne.sZero) =
      piKronecker (fun _ : {c // c ∈ S} => DepthOne.sFrame.encoderMatrix DepthOne.sZero) * US)
    (hlen : 7 ≤ (A.kind j).len) (P : (Q × MQ → F2) → Prop)
    (hP : ∀ (y : Fin (A.nc + 2)), A.off j ≤ y.val → y.val < A.off j + 7 → ∀ m k, P m →
      P (A.compile.vnxt r.toViewRealization y m k))
    (hcol : ∀ (i : Fin 7) (m : Q × MQ → F2), P m →
      (A.compile.kind (A.segLoc j i.val)).supp ⊆ S ×ˢ {dq i} ∧
      ∀ o, (A.compile.kind (A.segLoc j i.val)).op.gate m o = liftI (colιM S i) (V i))
    (m : Q × MQ → F2) (hm : P m)
    (p : A.compile.PathIdx r.toViewRealization (finRng (A.nc + 2) (A.off j) 7)) :
    (cB Eb e₀).IsGaMB 1 S ((ManyBody.place (X := fun _ => Fin 1 → F2) S US).submatrix
        (eFQ Q) (eFQ Q))
      ((A.compile.pathOp r.toViewRealization (finRng (A.nc + 2) (A.off j) 7) m p).submatrix
        (blkM Q Eb) (blkM Q Eb)) (A.stretchFaults F' j 0 7).card := by
  have hseg : ∀ (i : Fin 7) (y : Fin (A.nc + 2)), y.val = A.off j + i.val →
      y = A.segLoc j i.val := fun i y hy => Fin.ext (by rw [segLoc_val A (by omega), hy])
  have hle := A.off_add_len_le' j
  refine isGaMB_cB e₀ ?_ fun u u' => ?_
  · refine A.compile.isBlockLocal_pathOp r _ _ (fun y hy => ?_) m p
    rw [mem_finRng] at hy
    obtain ⟨i, hi⟩ : ∃ i : Fin 7, y.val = A.off j + i.val := ⟨⟨y.val - A.off j, by omega⟩, by
      simp only
      omega⟩
    intro x hx
    have h1 := (hcol i m hm).1
    rw [← hseg i y hi] at h1
    have h2 := h1 hx
    rw [mem_product] at h2
    exact mem_filter.2 ⟨mem_univ _, h2.1⟩
  · rw [← A.card_colF F' j]
    refine isGaMB_sCodeF (isGaMB_of_mem_span_partG S V hV hU (A.colF F' j)
      (A.dsl_cols r (A.off j) S V (A.colF F' j) P hP (fun i y hy m' hm' k => ?_) 7 le_rfl
        (by omega) _ rfl m p hm u u'))
    obtain ⟨hsupp, hgate⟩ := hcol i m' hm'
    rw [← hseg i y hy] at hsupp hgate
    refine ⟨ManyBody.IsSupportedOn.mono (r.loc_local y m' k) hsupp, fun hi => ?_⟩
    have hF : y ∉ F' := fun h => hi (by
      rw [colF, mem_filter]
      exact ⟨mem_univ _, by rw [← hseg i y hy]; exact h⟩)
    obtain ⟨Aop, hAop, -⟩ := r.ideal y hF m'
    exact ⟨Aop k, (hAop k).trans (congrArg (· ⊗ₖ Aop k) (hgate _))⟩

set_option synthInstance.maxSize 256 in
/-- **A good rectangle whose gadget satisfies the multi-block GPP and GCP is correct** (the
chain (14.9)–(14.14) with `QSpec.rect_of_gad` and the fault budget `QSpec.budget_gad`). -/
theorem rect_of_isGaMB (e₀ : EM Eb) {j : Fin (n + 2)} (hj : j ∉ A.badSet F')
    (U : (Q → F2) → Matrix (Q → F2) (Q → F2) ℂ)
    (h : ∀ (d : Q → F2)
      (p1 : A.compile.PathIdx r.toViewRealization
        (finRng (A.nc + 2) (A.off j) (gLen (A.kind j)))),
      (cB Eb e₀).IsGaMB 1 (A.blk j) (U d) ((A.compile.pathOp r.toViewRealization
        (finRng (A.nc + 2) (A.off j) (gLen (A.kind j))) (canon d) p1).submatrix
          (blkM Q Eb) (blkM Q Eb)) (A.stretchFaults F' j 0 (gLen (A.kind j))).card)
    (d : Q → F2) (p : (A.decRect e₀ r (A.procCut F')).P j) :
    ∃ A' : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ,
      (A.decRect e₀ r (A.procCut F')).op j d p *
        ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt (A.blk j) (A.sLead F' j)) =
        U d ⊗ₖ A' := by
  obtain ⟨p1, -, hcomp⟩ := A.rect_of_gad e₀ r hj d p
  obtain ⟨⟨A0, hA0⟩, hP⟩ := gad_of_isGaMB e₀ (h d p1) (A.sLead F' j) (A.budget_gad F' hj)
  exact hcomp (U d) A0 hA0 hP

omit [Fintype Q] in
theorem cxQ_eq_blkCX {S : Finset Q} (a b : {c // c ∈ S}) : cxQ a b = Stab.blkCX a b F2 := by
  ext x y
  simp only [cxQ, DepthOne.permM_apply, Stab.blkCX, Matrix.of_apply, MemEC.cxMap,
    Stab.blkCXBits]
  by_cases h : x = Function.update y b (y b + y a) <;> simp [h]

/-- **The logical `CNOT` of two Steane blocks, on the logical qubits as `F2`.** -/
theorem cxL_submatrix {q q' : Q} (hqq : q ≠ q') :
    (Stab.cxL q q').submatrix (eFQ Q) (eFQ Q) = cxQ q q' := by
  ext σ τ
  simp only [Stab.cxL, submatrix_apply, ManyBody.place_apply, cxQ, DepthOne.permM_apply, Stab.blkCX,
    Matrix.of_apply]
  have hef : ∀ a b : F2, eF a = eF b ↔ a = b := fun a b => eF.injective.eq_iff
  have hS : ∀ v, v ∈ Stab.pairBlocks q q' ↔ v = q ∨ v = q' := fun v => by
    simp [Stab.pairBlocks]
  by_cases h : σ = MemEC.cxMap q q' τ
  · subst h
    rw [ite_eq_left_iff.2 fun h => absurd rfl h]
    have h1 : ∀ v ∉ Stab.pairBlocks q q', eFQ Q (MemEC.cxMap q q' τ) v = eFQ Q τ v := by
      intro v hv
      rw [hS] at hv
      push Not at hv
      simp [eFQ, MemEC.cxMap, Function.update_of_ne hv.2]
    rw [ite_eq_left h1, ite_eq_left]
    funext c z
    obtain ⟨c, hc⟩ := c
    rcases (hS c).1 hc with h | h
    · subst h
      simp [eFQ, eF, MemEC.cxMap, Stab.blkCXBits, hqq]
    · subst h
      simp [eFQ, eF, MemEC.cxMap, Stab.blkCXBits]
  · rw [ite_eq_right_iff.2 fun h' => absurd h' h]
    split_ifs with h1 h2
    · exfalso
      apply h
      funext v
      by_cases hv : v ∈ Stab.pairBlocks q q'
      · have := congrFun (congrFun h2 ⟨v, hv⟩) 0
        rcases (hS v).1 hv with h3 | h3
        · subst h3
          simpa [eFQ, eF, MemEC.cxMap, Stab.blkCXBits, Function.update_apply, hqq] using this
        · subst h3
          simpa [eFQ, eF, MemEC.cxMap, Stab.blkCXBits, Function.update_apply] using this
      · have := congrFun (h1 v hv) 0
        rw [hS] at hv
        push Not at hv
        simpa [eFQ, eF, MemEC.cxMap, Function.update_of_ne hv.2] using this
    · rfl
    · rfl

set_option synthInstance.maxSize 256 in
/-- **A good rectangle with a transversal gadget is correct** (Gottesman, Theorem 14.1 for the
transversal gates of the compiler): if the gadget of `j` is a transversal gadget on the blocks
`S` of `j` with unitary column gates implementing the logical gate `U d` (on the memories of an
invariant holding from the decoded memory `d`), every Kraus operator of the decoded rectangle of
`j` acts on the inputs passing the leading-EC filters as `U d` times a syndrome operator. -/
theorem rect_of_colGad (e₀ : EM Eb) {j : Fin (n + 2)} (hj : j ∉ A.badSet F') (S : Finset Q)
    (hS : A.blk j = S) (hg : gLen (A.kind j) = 7)
    (V : (Q → F2) → Fin 7 → Matrix ({c // c ∈ S} → F2) ({c // c ∈ S} → F2) ℂ)
    (hV : ∀ d i, (V d i)ᴴ * V d i = 1)
    (US : (Q → F2) → Matrix ({c // c ∈ S} → Fin 1 → F2) ({c // c ∈ S} → Fin 1 → F2) ℂ)
    (hU : ∀ d, QCode.transversalOp (X := fun _ : Fin 7 => F2) (V d) *
      piKronecker (fun _ : {c // c ∈ S} => DepthOne.sFrame.encoderMatrix DepthOne.sZero) =
      piKronecker (fun _ : {c // c ∈ S} => DepthOne.sFrame.encoderMatrix DepthOne.sZero) * US d)
    (U : (Q → F2) → Matrix (Q → F2) (Q → F2) ℂ)
    (hUe : ∀ d, (ManyBody.place (X := fun _ => Fin 1 → F2) S (US d)).submatrix (eFQ Q) (eFQ Q) =
      U d)
    (P : (Q → F2) → (Q × MQ → F2) → Prop) (hP0 : ∀ d, P d (canon d))
    (hP : ∀ d (y : Fin (A.nc + 2)), A.off j ≤ y.val → y.val < A.off j + 7 → ∀ m k, P d m →
      P d (A.compile.vnxt r.toViewRealization y m k))
    (hcol : ∀ d (i : Fin 7) (m : Q × MQ → F2), P d m →
      (A.compile.kind (A.segLoc j i.val)).supp ⊆ S ×ˢ {dq i} ∧
      ∀ o, (A.compile.kind (A.segLoc j i.val)).op.gate m o = liftI (colιM S i) (V d i))
    (d : Q → F2) (p : (A.decRect e₀ r (A.procCut F')).P j) :
    ∃ A' : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ,
      (A.decRect e₀ r (A.procCut F')).op j d p *
        ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt (A.blk j) (A.sLead F' j)) =
        U d ⊗ₖ A' := by
  refine A.rect_of_isGaMB r e₀ hj U (fun d' p1 => ?_) d p
  have hlen : 7 ≤ (A.kind j).len := hg ▸ gLen_le (A.kind j)
  obtain ⟨p1', hp1'⟩ := A.compile.pathOp_transport r.toViewRealization
    (show finRng (A.nc + 2) (A.off j) (gLen (A.kind j)) = finRng (A.nc + 2) (A.off j) 7 by
      rw [hg]) p1
  rw [(hp1' (canon d')).1, hS, ← hUe d', hg]
  exact A.colGad_isGaMB r e₀ S (V d') (hV d') (hU d') hlen (P d') (hP d') (hcol d') _ (hP0 d')
    p1'

omit [Fintype Q] [DecidableEq Q] in
theorem gate_eq_of_kind {a : QK Q} {G : Matrix (Q → F2) (Q → F2) ℂ} [Fintype Q] [DecidableEq Q]
    (h : ∀ d (o : a.op.O), a.op.gate d o = G) (d : Q → F2) :
    ∀ (b : QK Q), b = a → ∀ o : b.op.O, b.op.gate d o = G := by
  rintro b rfl o
  exact h d o

omit [Fintype Q] [DecidableEq Q] in
theorem segOp_cx_col (q q' : Q) (i : Fin 7) :
    segOp (QK.cx q q') i.val = QK.cx (q, dq i) (q', dq i) := by
  have h : fin7 i.val = i := Fin.ext (fin7_val_of_lt i.isLt)
  rw [segOp_cx, segCx, ite_eq_left_iff.2 fun h' => absurd i.isLt h', h]

omit [Fintype Q] [DecidableEq Q] in
theorem colιM_apply (S : Finset Q) (i : Fin 7) (c : {c // c ∈ S}) : colιM S i c = (c.val, dq i) :=
  rfl

set_option synthInstance.maxSize 256 in
/-- **The good `CNOT` rectangles are correct**: every Kraus operator of the decoded rectangle of a
good `CNOT` location acts on the inputs passing the leading-EC filters as the logical `CNOT`
times a syndrome operator. -/
theorem rect_cx (e₀ : EM Eb) {j : Fin (n + 2)} (hj : j ∉ A.badSet F') {q q' : Q}
    (hk : A.kind j = .cx q q') (d : Q → F2) (p : (A.decRect e₀ r (A.procCut F')).P j) :
    ∃ A' : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ,
      (A.decRect e₀ r (A.procCut F')).op j d p *
        ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt (A.blk j) (A.sLead F' j)) =
        cxQ q q' ⊗ₖ A' := by
  have hqq : q ≠ q' := (hk ▸ A.valid j).ne
  set a : {c // c ∈ Stab.pairBlocks q q'} := ⟨q, Stab.mem_pairBlocks_left q q'⟩
  set b : {c // c ∈ Stab.pairBlocks q q'} := ⟨q', Stab.mem_pairBlocks_right q q'⟩
  have hab : a ≠ b := fun h => hqq (congrArg Subtype.val h)
  refine A.rect_of_colGad r e₀ hj (Stab.pairBlocks q q') (by rw [blk, hk]; rfl)
    (by rw [hk]; rfl) (fun _ _ => Stab.blkCX a b F2)
    (fun _ _ => Stab.blkCX_unitary PauliFrame.f2_add_self hab)
    (fun _ => Stab.blkCX a b (Fin 1 → F2))
    (fun _ => Stab.blkCX_mul_encoder DepthOne.sFrame DepthOne.sFrame_zbar DepthOne.sFrame_xbar
      DepthOne.sZero hab) (fun _ => cxQ q q') (fun _ => cxL_submatrix hqq) (fun _ _ => True)
    (fun _ => trivial) (fun _ _ _ _ _ _ _ => trivial) (fun d' i m _ => ?_) d p
  have hlen : i.val < (A.kind j).len := by rw [hk]; simp only [QK.len]; omega
  have hkind : A.compile.kind (A.segLoc j i.val) = QK.cx (q, dq i) (q', dq i) := by
    rw [kind_segLoc A hlen, hk, segOp_cx_col]
  refine ⟨?_, gate_eq_of_kind (a := QK.cx (q, dq i) (q', dq i)) (fun m' o => ?_) m _ hkind⟩
  · rw [hkind]
    intro x hx
    simp only [QK.supp, QK.op, QOp.supp, mem_insert, mem_singleton] at hx
    rw [mem_product, mem_singleton]
    rcases hx with rfl | rfl
    · exact ⟨Stab.mem_pairBlocks_left q q', rfl⟩
    · exact ⟨Stab.mem_pairBlocks_right q q', rfl⟩
  · change cxQ (q, dq i) (q', dq i) = _
    rw [← cxQ_eq_blkCX, liftI_cxQ (colιM_injective _ i)]
    rfl

omit [Fintype Q] [DecidableEq Q] in
theorem segOp_had_col (q : Q) (i : Fin 7) : segOp (QK.had q) i.val = QK.had (q, dq i) := by
  have h : fin7 i.val = i := Fin.ext (fin7_val_of_lt i.isLt)
  rw [segOp_had, seg1, ite_eq_left_iff.2 fun h' => absurd i.isLt h', h]

omit [Fintype Q] [DecidableEq Q] in
theorem segOp_pauli_col (q : Q) (f : (Q → F2) → F2 × F2) (i : Fin 7) :
    segOp (QK.pauli q f) i.val = QK.pauli (q, dq i) (f ∘ memDecQ) := by
  have h : fin7 i.val = i := Fin.ext (fin7_val_of_lt i.isLt)
  rw [segOp_pauli, seg1, ite_eq_left_iff.2 fun h' => absurd i.isLt h', h]

omit [Fintype Q] in
theorem supp_col_single (q : Q) (i : Fin 7) {b : QK (Q × MQ)} (hb : b.supp = {(q, dq i)}) :
    b.supp ⊆ ({q} : Finset Q) ×ˢ {dq i} := by
  rw [hb]
  intro x hx
  rw [mem_singleton] at hx
  subst hx
  simp

set_option synthInstance.maxSize 256 in
/-- **The good Hadamard rectangles are correct.** -/
theorem rect_had (e₀ : EM Eb) {j : Fin (n + 2)} (hj : j ∉ A.badSet F') {q : Q}
    (hk : A.kind j = .had q) (d : Q → F2) (p : (A.decRect e₀ r (A.procCut F')).P j) :
    ∃ A' : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ,
      (A.decRect e₀ r (A.procCut F')).op j d p *
        ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt (A.blk j) (A.sLead F' j)) =
        place1 q hadM ⊗ₖ A' := by
  set c0 : {c // c ∈ ({q} : Finset Q)} := ⟨q, Finset.mem_singleton_self q⟩
  refine A.rect_of_colGad r e₀ hj {q} (by rw [blk, hk]; rfl) (by rw [hk]; rfl)
    (fun _ _ => place1 c0 hadM) (fun _ _ => unitary_place1 c0 hadM_unitary)
    (fun _ => place1 c0 (Clifford.hadamard (0 : Fin 1)))
    (fun _ => hU_single q hadM _ hU_hadM) (fun _ => place1 q hadM)
    (fun _ => by rw [placeOn_single, place1_submatrix_eFQ, hadamard_submatrix_eF])
    (fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ _ _ => trivial) (fun d' i m _ => ?_) d p
  have hlen : i.val < (A.kind j).len := by rw [hk]; simp only [QK.len]; omega
  have hkind : A.compile.kind (A.segLoc j i.val) = QK.had (q, dq i) := by
    rw [kind_segLoc A hlen, hk, segOp_had_col]
  refine ⟨supp_col_single q i (by rw [hkind]; rfl),
    gate_eq_of_kind (a := QK.had (q, dq i)) (fun m' o => ?_) m _ hkind⟩
  change place1 (q, dq i) hadM = _
  rw [liftI_place1 (colιM_injective _ i)]
  rfl

omit [Fintype Q] [DecidableEq Q] in
theorem gate_eq_of_kind' [Fintype Q] [DecidableEq Q] {a : QK Q} {G : Matrix (Q → F2) (Q → F2) ℂ}
    (m : Q → F2) (h : ∀ o : a.op.O, a.op.gate m o = G) :
    ∀ (b : QK Q), b = a → ∀ o : b.op.O, b.op.gate m o = G := by
  rintro b rfl o
  exact h o

omit [Fintype Q] [DecidableEq Q] in
theorem upd_eq_of_pauli [DecidableEq Q] {x : Q} {g : (Q → F2) → F2 × F2}
    (m : Q → F2) : ∀ (b : QK Q), b = QK.pauli x g → ∀ o : b.op.O, b.op.upd m o = m := by
  rintro b rfl o
  rfl

set_option synthInstance.maxSize 256 in
/-- **The good rectangles of the classically controlled Paulis are correct**: the controls read
the decoded memory, unchanged along the seven column Paulis. -/
theorem rect_pauli (e₀ : EM Eb) {j : Fin (n + 2)} (hj : j ∉ A.badSet F') {q : Q}
    {f : (Q → F2) → F2 × F2} (hk : A.kind j = .pauli q f) (d : Q → F2)
    (p : (A.decRect e₀ r (A.procCut F')).P j) :
    ∃ A' : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ,
      (A.decRect e₀ r (A.procCut F')).op j d p *
        ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt (A.blk j) (A.sLead F' j)) =
        place1 q (pauliM (f d).1 (f d).2) ⊗ₖ A' := by
  set c0 : {c // c ∈ ({q} : Finset Q)} := ⟨q, Finset.mem_singleton_self q⟩
  have hkind : ∀ i : Fin 7, A.compile.kind (A.segLoc j i.val) =
      QK.pauli (q, dq i) (f ∘ memDecQ) := fun i => by
    have hlen : i.val < (A.kind j).len := by rw [hk]; simp only [QK.len]; omega
    rw [kind_segLoc A hlen, hk, segOp_pauli_col]
  refine A.rect_of_colGad r e₀ hj {q} (by rw [blk, hk]; rfl) (by rw [hk]; rfl)
    (fun d' _ => place1 c0 (pauliM (f d').1 (f d').2))
    (fun _ _ => unitary_place1 c0 (pauliM_unitary _ _))
    (fun d' => place1 c0 (pauliL (f d').1 (f d').2))
    (fun d' => hU_single q _ _ (hU_pauliM _ _)) (fun d' => place1 q (pauliM (f d').1 (f d').2))
    (fun _ => by rw [placeOn_single, place1_submatrix_eFQ, pauliL_submatrix_eF])
    (fun d' m => memDecQ m = d') (fun d' => memDecQ_canon d') (fun d' y hy1 hy2 m k hm => ?_)
    (fun d' i m hm => ?_) d p
  · have ht : y.val - A.off j < 7 := by omega
    have hy : y = A.segLoc j (y.val - A.off j) :=
      Fin.ext (by rw [segLoc_val A (by rw [hk]; simp only [QK.len]; omega)]; omega)
    have hk' := hkind ⟨y.val - A.off j, ht⟩
    rw [← hy] at hk'
    exact (congrArg memDecQ (upd_eq_of_pauli m _ hk' _)).trans hm
  · refine ⟨supp_col_single q i (by rw [hkind i]; rfl),
      gate_eq_of_kind' (a := QK.pauli (q, dq i) (f ∘ memDecQ)) m (fun o => ?_) _ (hkind i)⟩
    change place1 (q, dq i) (pauliM (f (memDecQ m)).1 (f (memDecQ m)).2) = _
    rw [hm, liftI_place1 (colιM_injective _ i)]
    rfl

omit [Fintype Q] [DecidableEq Q] in
theorem segOp_u1_col (q : Q) (u : (Q → F2) → Matrix F2 F2 ℂ) (i : Fin 7) :
    segOp (QK.u1 q u) i.val = QK.u1 (q, dq i) fun m => (u (memDecQ m)).map star := by
  have h : fin7 i.val = i := Fin.ext (fin7_val_of_lt i.isLt)
  rw [segOp_u1, seg1, ite_eq_left_iff.2 fun h' => absurd i.isLt h', h]

omit [Fintype Q] [DecidableEq Q] in
theorem segOp_ccx_col (q q' : Q) (c : (Q → F2) → Bool) (i : Fin 7) :
    segOp (QK.ccx q q' c) i.val = QK.ccx (q, dq i) (q', dq i) (c ∘ memDecQ) := by
  have h : fin7 i.val = i := Fin.ext (fin7_val_of_lt i.isLt)
  rw [segOp_ccx, segCcx, ite_eq_left_iff.2 fun h' => absurd i.isLt h', h]

omit [Fintype Q] [DecidableEq Q] in
/-- The memory update of a location writing no slot. -/
theorem upd_eq_of_wr [DecidableEq Q] {a : QK Q} (ha : a.wr = ∅) (m : Q → F2) :
    ∀ (b : QK Q), b = a → ∀ o : b.op.O, b.op.upd m o = m := by
  rintro b rfl o
  rw [QK.upd_eq, ha]
  simp

set_option synthInstance.maxSize 256 in
/-- **The good rectangles of the memory-controlled one-qubit gates are correct**: the column gates
`ū` of the decoded memory implement the logical `u` (`ColGate`), the controls reading the decoded
memory, unchanged along the seven column gates. -/
theorem rect_u1 (e₀ : EM Eb) {j : Fin (n + 2)} (hj : j ∉ A.badSet F') {q : Q}
    {u : (Q → F2) → Matrix F2 F2 ℂ} (hk : A.kind j = .u1 q u) (d : Q → F2)
    (p : (A.decRect e₀ r (A.procCut F')).P j) :
    ∃ A' : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ,
      (A.decRect e₀ r (A.procCut F')).op j d p *
        ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt (A.blk j) (A.sLead F' j)) =
        place1 q (u d) ⊗ₖ A' := by
  set c0 : {c // c ∈ ({q} : Finset Q)} := ⟨q, Finset.mem_singleton_self q⟩
  have hv : ∀ d', ColGate (u d') := fun d' => (hk ▸ A.valid j).colGate d'
  have hkind : ∀ i : Fin 7, A.compile.kind (A.segLoc j i.val) =
      QK.u1 (q, dq i) fun m => (u (memDecQ m)).map star := fun i => by
    have hlen : i.val < (A.kind j).len := by rw [hk]; simp only [QK.len]; omega
    rw [kind_segLoc A hlen, hk, segOp_u1_col]
  refine A.rect_of_colGad r e₀ hj {q} (by rw [blk, hk]; rfl) (by rw [hk]; rfl)
    (fun d' _ => place1 c0 ((u d').map star))
    (fun d' _ => unitary_place1 c0 (hv d').map_star.unitary)
    (fun d' => place1 c0 ((u d').submatrix (Equiv.funUnique (Fin 1) F2)
      (Equiv.funUnique (Fin 1) F2)))
    (fun d' => hU_single q _ _ (hv d').col) (fun d' => place1 q (u d'))
    (fun _ => by
      rw [placeOn_single, place1_submatrix_eFQ, submatrix_submatrix,
        show ⇑(Equiv.funUnique (Fin 1) F2) ∘ ⇑eF = id from
          (Equiv.funUnique (Fin 1) F2).self_comp_symm, submatrix_id_id])
    (fun d' m => memDecQ m = d') (fun d' => memDecQ_canon d') (fun d' y hy1 hy2 m k hm => ?_)
    (fun d' i m hm => ?_) d p
  · have ht : y.val - A.off j < 7 := by omega
    have hy : y = A.segLoc j (y.val - A.off j) :=
      Fin.ext (by rw [segLoc_val A (by rw [hk]; simp only [QK.len]; omega)]; omega)
    have hk' := hkind ⟨y.val - A.off j, ht⟩
    rw [← hy] at hk'
    exact (congrArg memDecQ (upd_eq_of_wr rfl m _ hk' _)).trans hm
  · refine ⟨supp_col_single q i (by rw [hkind i]; rfl),
      gate_eq_of_kind' (a := QK.u1 (q, dq i) fun m => (u (memDecQ m)).map star) m
        (fun o => ?_) _ (hkind i)⟩
    change place1 (q, dq i) ((u (memDecQ m)).map star) = _
    rw [hm, liftI_place1 (colιM_injective _ i)]
    rfl

set_option synthInstance.maxSize 256 in
/-- **The good rectangles of the memory-controlled `CNOT`s are correct**: the seven column
`CNOT`s, applied or not according to the control read from the decoded memory, unchanged along
them. -/
theorem rect_ccx (e₀ : EM Eb) {j : Fin (n + 2)} (hj : j ∉ A.badSet F') {q q' : Q}
    {c : (Q → F2) → Bool} (hk : A.kind j = .ccx q q' c) (d : Q → F2)
    (p : (A.decRect e₀ r (A.procCut F')).P j) :
    ∃ A' : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ,
      (A.decRect e₀ r (A.procCut F')).op j d p *
        ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt (A.blk j) (A.sLead F' j)) =
        (if c d then cxQ q q' else 1) ⊗ₖ A' := by
  have hqq : q ≠ q' := (hk ▸ A.valid j).ccx_ne
  set a : {c // c ∈ Stab.pairBlocks q q'} := ⟨q, Stab.mem_pairBlocks_left q q'⟩
  set b : {c // c ∈ Stab.pairBlocks q q'} := ⟨q', Stab.mem_pairBlocks_right q q'⟩
  have hab : a ≠ b := fun h => hqq (congrArg Subtype.val h)
  have hkind : ∀ i : Fin 7, A.compile.kind (A.segLoc j i.val) =
      QK.ccx (q, dq i) (q', dq i) (c ∘ memDecQ) := fun i => by
    have hlen : i.val < (A.kind j).len := by rw [hk]; simp only [QK.len]; omega
    rw [kind_segLoc A hlen, hk, segOp_ccx_col]
  refine A.rect_of_colGad r e₀ hj (Stab.pairBlocks q q') (by rw [blk, hk]; rfl)
    (by rw [hk]; rfl) (fun d' _ => if c d' then Stab.blkCX a b F2 else 1)
    (fun d' _ => by
      cases c d'
      · simp
      · exact Stab.blkCX_unitary PauliFrame.f2_add_self hab)
    (fun d' => if c d' then Stab.blkCX a b (Fin 1 → F2) else 1)
    (fun d' => by
      cases c d'
      · simp only [Bool.false_eq_true, ite_false]
        rw [QCode.transversalOp_one, Matrix.one_mul, Matrix.mul_one]
      · exact Stab.blkCX_mul_encoder DepthOne.sFrame DepthOne.sFrame_zbar DepthOne.sFrame_xbar
          DepthOne.sZero hab)
    (fun d' => if c d' then cxQ q q' else 1)
    (fun d' => by
      cases c d'
      · simp only [Bool.false_eq_true, ite_false]
        rw [ManyBody.place_one, submatrix_one_equiv]
      · exact cxL_submatrix hqq)
    (fun d' m => memDecQ m = d') (fun d' => memDecQ_canon d') (fun d' y hy1 hy2 m k hm => ?_)
    (fun d' i m hm => ?_) d p
  · have ht : y.val - A.off j < 7 := by omega
    have hy : y = A.segLoc j (y.val - A.off j) :=
      Fin.ext (by rw [segLoc_val A (by rw [hk]; simp only [QK.len]; omega)]; omega)
    have hk' := hkind ⟨y.val - A.off j, ht⟩
    rw [← hy] at hk'
    exact (congrArg memDecQ (upd_eq_of_wr rfl m _ hk' _)).trans hm
  · refine ⟨?_, gate_eq_of_kind' (a := QK.ccx (q, dq i) (q', dq i) (c ∘ memDecQ)) m
      (fun o => ?_) _ (hkind i)⟩
    · rw [hkind i]
      intro x hx
      simp only [QK.supp, QK.op, QOp.supp, mem_insert, mem_singleton] at hx
      rw [mem_product, mem_singleton]
      rcases hx with rfl | rfl
      · exact ⟨Stab.mem_pairBlocks_left q q', rfl⟩
      · exact ⟨Stab.mem_pairBlocks_right q q', rfl⟩
    · change (if c (memDecQ m) then cxQ (q, dq i) (q', dq i) else 1) = _
      rw [hm]
      cases c d'
      · simp only [Bool.false_eq_true, ite_false]
        exact (liftI_one _).symm
      · simp only [ite_true]
        rw [← cxQ_eq_blkCX, liftI_cxQ (colιM_injective _ i)]
        rfl

/-- **Theorem 14.1 for the transversal locations of the compiler**: the good rectangles of every
Hadamard, `CNOT`, classically controlled Pauli, memory-controlled one-qubit gate and
memory-controlled `CNOT` location are correct, for every realization of the compiled circuit
with block-local faults seeing the selected gate. -/
theorem rectsOKAt_of_unitary (j : Fin (n + 2))
    (hk : (∃ q, A.kind j = .had q) ∨ (∃ q q', A.kind j = .cx q q') ∨
      (∃ q f, A.kind j = .pauli q f) ∨ (∃ q u, A.kind j = .u1 q u) ∨
      (∃ q q' c, A.kind j = .ccx q q' c)) : A.RectsOKAt j := by
  refine A.rectsOKAt_of j fun Eb _ _ e₀ F' r hj => ⟨(A.decRect e₀ r (A.procCut F')).lab j,
    fun _ _ => rfl, fun d p => ?_⟩
  rcases hk with ⟨q, hq⟩ | ⟨q, q', hq⟩ | ⟨q, f, hq⟩ | ⟨q, u, hq⟩ | ⟨q, q', c, hq⟩
  · obtain ⟨A', hA'⟩ := A.rect_had r e₀ hj hq d p
    refine ⟨A', hA'.trans ?_⟩
    exact congrArg (· ⊗ₖ A') (gate_eq_of_kind (a := QK.had q) (G := place1 q hadM)
      (fun _ _ => rfl) d _ hq _).symm
  · obtain ⟨A', hA'⟩ := A.rect_cx r e₀ hj hq d p
    refine ⟨A', hA'.trans ?_⟩
    exact congrArg (· ⊗ₖ A') (gate_eq_of_kind (a := QK.cx q q') (G := cxQ q q')
      (fun _ _ => rfl) d _ hq _).symm
  · obtain ⟨A', hA'⟩ := A.rect_pauli r e₀ hj hq d p
    refine ⟨A', hA'.trans ?_⟩
    exact congrArg (· ⊗ₖ A') (gate_eq_of_kind' (a := QK.pauli q f)
      (G := place1 q (pauliM (f d).1 (f d).2)) d (fun _ => rfl) _ hq _).symm
  · obtain ⟨A', hA'⟩ := A.rect_u1 r e₀ hj hq d p
    refine ⟨A', hA'.trans ?_⟩
    exact congrArg (· ⊗ₖ A') (gate_eq_of_kind' (a := QK.u1 q u) (G := place1 q (u d)) d
      (fun _ => rfl) _ hq _).symm
  · obtain ⟨A', hA'⟩ := A.rect_ccx r e₀ hj hq d p
    refine ⟨A', hA'.trans ?_⟩
    exact congrArg (· ⊗ₖ A') (gate_eq_of_kind' (a := QK.ccx q q' c)
      (G := if c d then cxQ q q' else 1) d (fun _ => rfl) _ hq _).symm

end QSpec

end MemTower

end HilbertMB
