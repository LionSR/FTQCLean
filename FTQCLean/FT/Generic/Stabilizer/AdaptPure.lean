/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Stabilizer.AdaptCut

/-!
# The weights of a step of measurements of an adaptive word

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.1, Lemma 14.5 and
Section 15.8.3. The program of an adaptive word on registers is cut before the step `2 (2 i + 2)`,
before the measurements of the step `i` of the consumer. At the cut the measured qubits of the
consumer hold their outcomes in the basis `Z`: the projection `StabKit.adaptE` on the values `x`
of the qubits used by the consumer before `i`, next to the identity on all other places, selects
the branch `FProg.stepRec` of the outcomes up to the step `i`. On the good runs of the class `v`
of the records before `i` it has the weight of `StabKit.adaptN` in the vector of the consumer before
`i` on the branch `v` (`StabKit.pure_adaptStretch`), as Lemma 14.5 asks of a block of
measurements.

The record qubit of every location of the step `i` of the consumer is reset at the step `2 i + 1`
and is untouched until the cut: the runs at the cut vanish where it is not `0`
(`StabKit.prefV_adaptStretch_le_zero`).

## Main definitions

* `FProg.stepRec`: the branch of the consumer up to the step `i` shown by the measured qubits.
* `MemTower.projOn`: the projection on the configurations where a function takes a value.
* `StabKit.adaptN`, `StabKit.adaptE`, `StabKit.adaptW`: the projections at the cut and their
  weights.

## Main statements

* `FProg.zeroAt_wfill_prog`: the record qubits of the step `i` are `0` before the step `2 i + 2`.
* `StabKit.prefV_adaptStretch_le_of`: the runs at the cut lie, slice by slice, in every subspace
  that contains the runs of the program before the cut.
* `StabKit.pure_adaptStretch`: **the weights of the projections at the cut.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.1, Lemma 14.5, Sections 13.4 and 15.8.3.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

namespace MemTower

open MemEC DistillTower QDistill

/-- **The vectors that vanish where the qubit `u` is not `0`.** -/
def zeroSub {V : Type} (u : V) : Submodule ℂ ((V → F2) → ℂ) where
  carrier := {v | ZeroAt v u}
  add_mem' h h' := zeroAt_add h h'
  zero_mem' _ _ := rfl
  smul_mem' c _ h := zeroAt_smul h c

theorem mem_zeroSub {V : Type} {u : V} {v : (V → F2) → ℂ} : v ∈ zeroSub u ↔ ZeroAt v u :=
  Iff.rfl

/-! ### The projections on the values of a function -/

section Proj

variable {Y R' : Type} [Fintype Y] [DecidableEq Y] [DecidableEq R']

/-- **The projection on the basis states at which `f` takes the value `r'`.** -/
noncomputable def projOn (f : Y → R') (r' : R') : Matrix Y Y ℂ :=
  diagonal fun x => if r' = f x then 1 else 0

/-- The projections on the values of a function are orthogonal. -/
theorem projOn_conjTranspose_mul (f : Y → R') (r' r'' : R') :
    (projOn f r')ᴴ * projOn f r'' = if r' = r'' then projOn f r' else 0 := by
  unfold projOn
  rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_zero]
  split_ifs with h
  · subst h
    congr 1
    funext x
    by_cases hx : r' = f x <;> simp [hx]
  · congr 1
    funext x
    by_cases hx : r' = f x <;> by_cases hx' : r'' = f x <;> simp_all

/-- The projection on a value of a function is an orthogonal projection. -/
theorem projOn_proj (f : Y → R') (r' : R') : (projOn f r')ᴴ * projOn f r' = projOn f r' := by
  simp [projOn_conjTranspose_mul]

omit [Fintype Y] in
/-- **The projections on the values of a function sum to `1`.** -/
theorem sum_projOn [Fintype R'] (f : Y → R') : ∑ r', projOn f r' = 1 := by
  ext x x'
  rw [Matrix.sum_apply]
  unfold projOn
  by_cases h : x = x'
  · subst h
    simp only [diagonal_apply_eq, one_apply_eq]
    rw [sum_ite_eq' univ (f x) fun _ => (1 : ℂ)]
    simp
  · simp [diagonal_apply_ne _ h, one_apply_ne h]

end Proj

namespace FProg

open CSSTower HTower STower MTower MInj SteaneCh DistillCircuit

section Records

variable {Out : Type} (A : FCircuit Out)

/-- The record qubit of a location of the circuit is touched only by its own translation. -/
theorem eq_of_inr_mem_supp_trOp {x : A.C.L × Op A.C.Q} {a : QK (UQ A)} (ha : a ∈ trOp A x)
    {l : A.C.L} (h : (Sum.inr (some l) : UQ A) ∈ a.op.supp) : l = x.1 := by
  obtain ⟨l', op⟩ := x
  cases op with
  | prep q =>
    obtain rfl : a = .prep (.inl q) := by simpa [trOp] using ha
    simp [QK.op, QOp.supp] at h
  | cnot c d hcd =>
    obtain rfl : a = .cx (.inl c) (.inl d) := by simpa [trOp] using ha
    simp [QK.op, QOp.supp] at h
  | meas q =>
    have ha' : a = .cx (.inl q) (.inr (some l')) ∨ a = .measZ (.inr (some l')) := by
      simpa [trOp] using ha
    rcases ha' with rfl | rfl <;> simpa [QK.op, QOp.supp] using h
  | wait q =>
    simp only [trOp] at ha
    split_ifs at ha <;> obtain rfl := List.mem_singleton.1 ha <;> simp [QK.op, QOp.supp] at h

variable (J : Finset A.C.Q)

/-- **The record qubits of the step `i` are `0` before the step `2 i + 2`** of the filled program,
faults only at injections: they are reset at the step `2 i + 1`, and no earlier location of the
program touches them. -/
theorem zeroAt_wfill_prog (θ : A.C.L → ℕ) (i : ℕ)
    (Fw : Fin ((prog A J).wn (progTime A J θ) + 2) → Prop)
    (bw : Fin ((prog A J).wn (progTime A J θ) + 2) → F2)
    (hFw : ∀ y, Fw y → (((prog A J).wfill (progTime A J θ)).kind y).IsInj)
    (hbw : ∀ y, (∀ q, ((prog A J).wfill (progTime A J θ)).kind y ≠ .measZ q) → bw y = 0)
    {l : A.C.L} (hl : θ l = i)
    {N : Matrix (UQ A → F2) (UQ A → F2) ℂ}
    (hN : N ∈ runOps (((List.finRange ((prog A J).wn (progTime A J θ) + 2)).filter fun y =>
      decide ((prog A J).wtime (progTime A J θ) y < 2 * i + 2)).map fun y =>
        ((((prog A J).wfill (progTime A J θ)).kind y).op, Fw y, bw y)) 0)
    (y : (UQ A → F2) → ℂ) : ZeroAt (N *ᵥ y) (Sum.inr (some l)) := by
  classical
  set wp := (prog A J).wpos (progTime A J θ) with hwp
  have h1 := QSpec.runOps_wfill_le _ _ (2 * i + 2) Fw bw hFw 0 hN
  have hF' : ∀ j, Fw (wp j) → ((prog A J).kind j).IsInj := fun j h => by
    have := hFw _ h
    rwa [hwp, QSpec.wfill_kind_wpos] at this
  have hb' : ∀ j, (∀ q, (prog A J).kind j ≠ .measZ q) → bw (wp j) = 0 :=
    fun j h => hbw _ fun q => by rw [hwp, QSpec.wfill_kind_wpos]; exact h q
  obtain ⟨o, -, h2⟩ := runOps_prog_filter_le A J θ i (Fw ∘ wp) (bw ∘ wp) hF' hb' A.C.nodup
  have hFl : ∀ u, ((Fw ∘ wp) ∘ rpos A J) u → u ∈ J.map ⟨Sum.inl, Sum.inl_injective⟩ :=
    fun u hu => by
      have h := hF' _ hu
      rw [(progSt_rpos A J θ u).1, resetK] at h
      split_ifs at h with hm
      · exact hm
      · exact absurd h (by simp [QK.IsInj])
  have hS : ∀ s ∈ (A.C.prog.filter fun x => decide (θ x.1 < i)).flatMap (trSteps A o),
      s.1.supp ⊆ univ.erase (Sum.inr (some l)) := by
    intro s hs u hu
    obtain ⟨x, hx, hs⟩ := List.mem_flatMap.1 hs
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hs
    refine mem_erase.2 ⟨fun he => ?_, mem_univ _⟩
    subst he
    have e := eq_of_inr_mem_supp_trOp A ha hu
    have hxi := (List.mem_filter.1 hx).2
    rw [decide_eq_true_eq, ← e, hl] at hxi
    exact lt_irrefl _ hxi
  refine Submodule.mul_induction_on (h2 h1) (fun Nb hNb Nr hNr => ?_) (fun N N' h h' => ?_)
  · rw [← Matrix.mulVec_mulVec]
    refine zeroAt_mulVec (isSupportedOn_of_mem_runOps hS hNb) (notMem_erase _ _) ?_
    refine (runOps_resetSteps A J θ (2 * i + 2) _ hFl hNr y).1 _ ?_ (by simp)
    simp only [resetT, hl]
    omega
  · rw [Matrix.add_mulVec]
    exact zeroAt_add h h'

end Records

/-! ### The branch shown by the measured qubits -/

section Branch

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MagicIn A Rm)
  (F : Fac)

/-- The value at a qubit of the consumer of a configuration of the qubits `X`, `0` off `X`. -/
def xval {X : Finset A.C.Q} (x : {u // u ∈ compX A M F X} → F2) (q : A.C.Q) : F2 :=
  if h : (Sum.inl (Sum.inl q) : UQ (comp A M F)) ∈ compX A M F X then x ⟨_, h⟩ else 0

/-- The outcome that a measurement shows on the values `f` of the qubits: the value of the measured
qubit; `false` at the other locations. -/
def measBit (f : A.C.Q → F2) : Op A.C.Q → Bool
  | .meas q => decide (f q = 1)
  | _ => false

/-- **The branch of the consumer up to the step `i` shown by the values `x` of the qubits `X`**: at
the measurements of the step `i`, the value of the measured qubit; before `i`, the branch `v`;
`false` elsewhere. -/
def stepRec (θ : (comp A M F).C.L → ℕ) (i : ℕ) (X : Finset A.C.Q) (v : A.C.L → Bool)
    (x : {u // u ∈ compX A M F X} → F2) : A.C.L → Bool := fun l =>
  if θ (.inr l) = i then A.C.prog.any fun y => decide (y.1 = l) && measBit A (xval A M F x) y.2
  else v l && decide (θ (.inr l) < i)

end Branch

end FProg

end MemTower

open HilbertStrip CMCircuit KitMeas MemEC MemTower FProg Kit CRec CSSTower MTower MInj DistillTower
  CausalLaw

namespace StabKit

open SteaneKit

variable {N L : ℕ}

section Programs

variable {κ R : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] [Fintype R] [DecidableEq R] {k : ℕ}
  {g : Fin k → ALetter κ R} {Out : Type} [Fintype Out] [DecidableEq Out]
  (rd : (κ → F2) → (R → F2) → Out) {σ : Fin k → ℕ}

omit [Nonempty κ] [Fintype R] [Fintype Out] [DecidableEq Out] in
/-- **The runs of the program of an adaptive word on registers at a cut lie, slice by slice, in
every subspace that contains the runs of the filled program before the cut** (Gottesman, Definition
10.1 and Section 15.8.3): cut the program on registers before the step `2 (2 i + 2)`, with faults
at locations of the program, and let the runs with the records `o` of the filled program before the
step `2 i + 2` map every vector into `S`. Then the runs of the program on registers with the
records `o` map every vector to one whose slices at basis states of the unused places of the
registers lie in `S`. -/
theorem prefV_adaptStretch_le_of (hσ : AWSched g σ) (r L : ℕ) (j₀ : Lam N L) (i : ℕ)
    {Φ : Finset (Fin ((adaptStretch g rd σ r L j₀).n + 2))}
    (hΦ : ∀ x ∈ Φ, ∃ j, adaptEnum g rd σ r L j₀ x = .inr j)
    (o : (adaptStretch g rd σ r L j₀).circ.Rec) {S : Submodule ℂ ((AWQ g rd r → F2) → ℂ)}
    (hS : act (runOps (((List.finRange ((auProg g rd r).wn (awordTime g rd σ r) + 2)).filter
        fun y => Decidable.decide ((auProg g rd r).wtime (awordTime g rd σ r) y < 2 * i + 2)).map
          fun y => ((((auProg g rd r).wfill (awordTime g rd σ r)).kind y).op,
            (adaptEnum g rd σ r L j₀).symm (.inr y) ∈ Φ, adaptBits g rd σ r L j₀ o y)) 0) ⊤ ≤ S) :
    (adaptStretch g rd σ r L j₀).circ.prefV (adaptCut g rd σ r L j₀ (2 * (2 * i + 2))) Φ
        ((adaptStretch g rd σ r L j₀).circ.visR o) ≤
      sliceSub (splitRegs (AWQ g rd r) F2 j₀) S := by
  classical
  set te := adaptEnum g rd σ r L j₀ with hte
  have hvis : (adaptStretch g rd σ r L j₀).circ.visR o = fun i => Equiv.piCongrLeft
      (fun x => (towA N True (L + 1)).Ov
        (((towSpec (adaptMem g rd σ r) L j₀).stretchData (pauliWait j₀)).sh x)) te
          ((adaptStretch g rd σ r L j₀).circ.visR o) (te i) :=
    funext fun i => (Equiv.piCongrLeft_apply_apply (fun x => (towA N True (L + 1)).Ov
      (((towSpec (adaptMem g rd σ r) L j₀).stretchData (pauliWait j₀)).sh x)) te _ i).symm
  rw [hvis]
  refine (KSpec.prefV_stretch_le (s := towSpec (adaptMem g rd σ r) L j₀)
    (τ := (alinSched g rd σ r).time) (w := pauliWait j₀) (isSched_towSpec_adaptMem rd hσ r L j₀)
    (map_pauliWait j₀) (fun b o => locSp_pauliWait_le j₀ b o) hΦ (2 * i + 2) _).trans ?_
  refine (act_ops_toReg_le (adaptMem g rd σ r).circ.prog j₀ _ _ _ _).trans (sliceSub_mono _ ?_)
  refine (act_mono (LocData.ops_withRd (fun _ => ()) (adaptSpec g rd σ r).circ.prog.data _ _ _ _).le
    le_rfl).trans ?_
  exact (act_mono (ops_circOf (alinSched g rd σ r).spec (fun _ => injOK_true _) _ _ _ _).le
    le_rfl).trans hS

omit [Nonempty κ] [Fintype R] [Fintype Out] [DecidableEq Out] in
/-- **The record qubits of the step `i` at the cut** (Gottesman, Definition 10.1 and Section
15.8.3): the runs of the program on registers before the step `2 (2 i + 2)`, with faults at
injections of the program, vanish, slice by slice, where the record qubit of a location of the step
`i` of the composite is not `0`. -/
theorem prefV_adaptStretch_le_zero (hσ : AWSched g σ) (r L : ℕ) (j₀ : Lam N L) (i : ℕ)
    {Φ : Finset (Fin ((adaptStretch g rd σ r L j₀).n + 2))} (hΦ : Φ ∈ adaptGood g rd σ r L j₀)
    (o : (adaptStretch g rd σ r L j₀).circ.Rec) {l : (awCirc g rd r).C.L}
    (hl : awLabTime g rd σ r l = i) :
    (adaptStretch g rd σ r L j₀).circ.prefV (adaptCut g rd σ r L j₀ (2 * (2 * i + 2))) Φ
        ((adaptStretch g rd σ r L j₀).circ.visR o) ≤
      sliceSub (splitRegs (AWQ g rd r) F2 j₀)
        (zeroSub (Sum.inr (some l) : UQ (awCirc g rd r))) := by
  refine prefV_adaptStretch_le_of rd hσ r L j₀ i (fun x hx => ?_) o ?_
  · obtain ⟨y, hy, -⟩ := hΦ.1 x hx
    exact ⟨y, hy⟩
  rw [act_le]
  intro K hK y _
  refine zeroAt_wfill_prog (awCirc g rd r) _ (awLabTime g rd σ r) i _ _ (fun y hy => ?_)
    (fun y hy => ?_) hl hK y
  · obtain ⟨y', hy', hinj⟩ := hΦ.1 _ hy
    rw [Equiv.apply_symm_apply] at hy'
    cases Sum.inr_injective hy'
    exact hinj
  · exact ovb_shOf_eq_zero _ _ _ hy (wfill_prog_kind_ne_measX _ _ _ y)

/-! ### The projections at the cut -/

variable (g σ)

/-- The qubits used by the consumer before the step `i`, as qubits of the program. -/
noncomputable abbrev adaptX (r i : ℕ) : Finset (AWQ g rd r) :=
  compX (accirc g rd) (amag g rd) (Fac.depth r)
    (usedX (accirc g rd) (amag g rd) (Fac.depth r) (awLabTime g rd σ r) i)

/-- The splitting at the cut before the step `i` of the composite: the place `j₀` of every
register, and on it the qubits used by the consumer before `i`. -/
noncomputable abbrev adaptSplit (r L : ℕ) (j₀ : Lam N L) (i : ℕ) :=
  splitTrans (splitRegs (AWQ g rd r) F2 j₀) (splitX (adaptX g rd σ r i))

/-- **The projection on the qubits used by the consumer before the step `i` on the branch `r'` up
to `i`**, on the branch `v` before `i`. -/
noncomputable def adaptN (r i : ℕ) (v r' : (accirc g rd).C.L → Bool) :
    Matrix ({u // u ∈ adaptX g rd σ r i} → F2) ({u // u ∈ adaptX g rd σ r i} → F2) ℂ :=
  projOn (stepRec (accirc g rd) (amag g rd) (Fac.depth r) (awLabTime g rd σ r) i
    (usedX (accirc g rd) (amag g rd) (Fac.depth r) (awLabTime g rd σ r) i) v) r'

/-- **The projection at the cut before the step `i` on the branch `r'` up to `i`**, on the branch
`v` before `i`: the projection `StabKit.adaptN` on the qubits used by the consumer before `i`, next
to the identity on all other places. -/
noncomputable def adaptE (r L : ℕ) (j₀ : Lam N L) (i : ℕ) (v r' : (accirc g rd).C.L → Bool) :
    Matrix (AWQ g rd r → Lam N L → F2) (AWQ g rd r → Lam N L → F2) ℂ :=
  idleOp (adaptSplit g rd σ r L j₀ i) (adaptN g rd σ r i v r')

/-- **The vector of the consumer before the step `i` on the branch `v`**, on the qubits it uses
before `i`. -/
noncomputable def adaptVec (r i : ℕ) (v : (accirc g rd).C.L → Bool) :
    ({u // u ∈ adaptX g rd σ r i} → F2) → ℂ :=
  preVec (accirc g rd) (amag g rd) (Fac.depth r)
    (usedX (accirc g rd) (amag g rd) (Fac.depth r) (awLabTime g rd σ r) i) (awLabTime g rd σ r) i v

/-- **The weight of the branch `r'` up to the step `i` on the branch `v` before `i`**: the weight
of the projection `StabKit.adaptN` in the vector of the consumer before `i` on the branch `v`. -/
noncomputable def adaptW (r i : ℕ) (v r' : (accirc g rd).C.L → Bool) : ℝ :=
  gramW (adaptVec g rd σ r i v) (adaptN g rd σ r i v r')

variable {g σ}

omit [Nonempty κ] [Fintype R] [Fintype Out] [DecidableEq Out] in
/-- The projections at the cut sum to `1`. -/
theorem sum_adaptE (r L : ℕ) (j₀ : Lam N L) (i : ℕ) (v : (accirc g rd).C.L → Bool) :
    ∑ r', adaptE g rd σ r L j₀ i v r' = 1 :=
  sum_idleOp_eq_one _ (sum_projOn _)

omit [Nonempty κ] [Fintype R] [Fintype Out] [DecidableEq Out] in
/-- The projections at the cut are orthogonal. -/
theorem adaptE_conjTranspose_mul (r L : ℕ) (j₀ : Lam N L) (i : ℕ)
    (v r' r'' : (accirc g rd).C.L → Bool) :
    (adaptE g rd σ r L j₀ i v r')ᴴ * adaptE g rd σ r L j₀ i v r'' =
      if r' = r'' then adaptE g rd σ r L j₀ i v r' else 0 :=
  idleOp_conjTranspose_mul _ (projOn_conjTranspose_mul _) r' r''

omit [Nonempty κ] [Fintype R] [Fintype Out] [DecidableEq Out] in
theorem adaptW_nonneg (r i : ℕ) (v r' : (accirc g rd).C.L → Bool) : 0 ≤ adaptW g rd σ r i v r' :=
  gramW_nonneg (projOn_proj _ r') _

omit [Nonempty κ] [Fintype R] [Fintype Out] [DecidableEq Out] in
theorem sum_adaptW_le (r i : ℕ) (v : (accirc g rd).C.L → Bool) :
    ∑ r', adaptW g rd σ r i v r' ≤ 1 :=
  sum_gramW_le (sum_projOn _) _

omit [Nonempty κ] [Fintype R] [Fintype Out] [DecidableEq Out] in
/-- **The weights of the projections at the cut on the good runs** (Gottesman, Lemma 14.5 and
Section 15.8.3): cut the program of an adaptive word on registers before the step `2 (2 i + 2)`.
Let the factory of every magic qubit that the consumer uses before the step `i` have run before
`i`, and let the preparations of the consumer be on qubits that are not magic and that no earlier
location touches. Then on the good runs of the class `v` of the records before `i`, the projection
on the branch `r'` up to `i` has the weight `StabKit.adaptW` of the consumer before `i`. -/
theorem pure_adaptStretch (hσ : AWSched g σ) (r L : ℕ) (j₀ : Lam N L) (i : ℕ)
    (hP : Plain (awCirc g rd r))
    (hfin : ∀ r', (amag g rd).ι r' ∈ usedX (accirc g rd) (amag g rd) (Fac.depth r)
      (awLabTime g rd σ r) i → ∀ l, awLabTime g rd σ r (.inl (r', l)) < i)
    (hfresh : (accirc g rd).C.prog.Pairwise fun y x => ∀ q, x.2 = .prep q → q ∉ y.2.supp)
    (hprep : ∀ x ∈ (accirc g rd).C.prog, ∀ q, x.2 = .prep q → ∀ r', (amag g rd).ι r' ≠ q) :
    ∀ Ω ∈ adaptGood g rd σ r L j₀, ∀ Ω' ∈ adaptGood g rd σ r L j₀,
      ∀ ξ ∈ (adaptStretch g rd σ r L j₀).circ.prefSpan (adaptCut g rd σ r L j₀ (2 * (2 * i + 2))) Ω,
      ∀ ξ' ∈ (adaptStretch g rd σ r L j₀).circ.prefSpan
        (adaptCut g rd σ r L j₀ (2 * (2 * i + 2))) Ω', ∀ v r',
      star ξ ⬝ᵥ ((recD (indOf (adaptCls g rd σ r L j₀ i) v) *
        ((1 : Matrix (adaptStretch g rd σ r L j₀).circ.Rec
          (adaptStretch g rd σ r L j₀).circ.Rec ℂ) ⊗ₖ adaptE g rd σ r L j₀ i v r')) *ᵥ ξ') =
        (adaptW g rd σ r i v r' : ℂ) *
          (star ξ ⬝ᵥ (recD (indOf (adaptCls g rd σ r L j₀ i) v) *ᵥ ξ')) :=
  ACircuit.pure_of_sliceSub (adaptSplit g rd σ r L j₀ i) (adaptVec g rd σ r i)
    (fun _ hΩ o => prefV_adaptStretch_le rd hσ r L j₀ i hP hfin hfresh hprep hΩ o)
    (fun _ r' => projOn_proj _ r') (fun _ _ => rfl)

end Programs

end StabKit

end HilbertMB
