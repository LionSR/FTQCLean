/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.KitStabAdaptPure

/-!
# The records of a step of an adaptive word, after the cut

Gottesman, Definition 10.1, Section 15.8.3, with the proof of Theorem 15.5. The causal argument
compares, at the cut before the step `i` of the consumer, the law of the branch up to `i` with the
law of the branch before `i`. The projection at the cut on the branch `r'` up to `i` fixes the
qubits that the consumer measures at the step `i`. A run after the cut that shows a record of such a
measurement different from the bit of its qubit has no amplitude: the record qubit is `|0⟩` at the
cut, the `CNOT` copies the bit of the qubit onto it, and the `Z` measurement of the record qubit
projects on the bit it shows. Between the cut and the `CNOT`, and between the `CNOT` and the
measurement, only wait locations without faults act on these qubits.

## Main statements

* `MemTower.condSub`: the vectors that vanish where a condition on the basis states fails.
* `Kit.LocData.act_ops_le_of_forall`: a subspace kept by every location is kept by the runs.
* `Kit.ACircuit.cutV_eq`: the runs with an operator at the cut, as the runs after the cut of the
  operator applied to the runs before the cut.
* `StabKit.act_ops_adaptD_eq_bot`: the runs through a `CNOT` onto a record qubit and the
  measurement of the record qubit vanish when the measurement shows a bit other than the qubit's.
* `StabKit.cutV_adaptStretch_eq_bot`: **a run that shows a record at the step `i` different from
  the branch `r'` has no amplitude after the projection on `r'`.**
* `StabKit.eq_zero_of_mem_cutSpan_adaptE`: the same, as the support condition of
  `Kit.sum_abs_step_levSeq_sched`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.1, Section 15.8.3, Theorem 15.5.
-/

open Finset Matrix

namespace HilbertMB

namespace MemTower

open Kit SteaneCh

/-! ### The vectors that vanish off a set of basis states -/

section Cond

variable {V : Type}

/-- **The vectors that vanish at the basis states where `P` fails.** -/
def condSub (P : (V → F2) → Prop) : Submodule ℂ ((V → F2) → ℂ) where
  carrier := {w | ∀ τ, ¬ P τ → w τ = 0}
  add_mem' {w w'} h h' τ hτ := by
    change w τ + w' τ = 0
    rw [h τ hτ, h' τ hτ, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' c w h τ hτ := by
    change c * w τ = 0
    rw [h τ hτ, mul_zero]

theorem mem_condSub {P : (V → F2) → Prop} {w : (V → F2) → ℂ} :
    w ∈ condSub P ↔ ∀ τ, ¬ P τ → w τ = 0 :=
  Iff.rfl

theorem condSub_mono {P P' : (V → F2) → Prop} (h : ∀ τ, P τ → P' τ) :
    condSub P ≤ condSub P' := fun _ hw τ hτ => hw τ fun h' => hτ (h τ h')

theorem condSub_eq_bot {P : (V → F2) → Prop} (h : ∀ τ, ¬ P τ) : condSub P = ⊥ :=
  eq_bot_iff.2 fun _ hw => (Submodule.mem_bot ℂ).2 (funext fun τ => hw τ (h τ))

theorem zeroSub_eq_condSub (u : V) : zeroSub u = condSub fun τ => τ u = 0 :=
  Submodule.ext fun _ => Iff.rfl

variable [Fintype V] [DecidableEq V]

/-- **Operators on the qubits `S` keep the vectors that vanish where `P` fails**, if `P` depends
only on the other qubits. -/
theorem mulVec_mem_condSub {S : Finset V} {N : Matrix (V → F2) (V → F2) ℂ}
    (hN : N.IsSupportedOn (X := fun _ : V => F2) S) {P : (V → F2) → Prop}
    (hP : ∀ τ τ', (∀ u ∉ S, τ u = τ' u) → P τ' → P τ) {w : (V → F2) → ℂ}
    (hw : w ∈ condSub P) : N *ᵥ w ∈ condSub P := by
  intro τ hτ
  refine Finset.sum_eq_zero fun τ' _ => ?_
  change N τ τ' * w τ' = 0
  by_cases h : ∀ u ∉ S, τ u = τ' u
  · rw [hw τ' fun h' => hτ (hP τ τ' h h'), mul_zero]
  · push Not at h
    obtain ⟨u, hu, hne⟩ := h
    rw [hN.apply_eq_zero hu hne, zero_mul]

/-- **The `CNOT` copies the bit `a` of the qubit `q` onto the qubit `q'` found in `|0⟩`.** -/
theorem cxQ_mulVec_mem_condSub {q q' : V} (h : q ≠ q') {a : F2} {w : (V → F2) → ℂ}
    (hw : w ∈ condSub fun τ => τ q = a ∧ τ q' = 0) :
    MemEC.cxQ q q' *ᵥ w ∈ condSub fun τ => τ q' = a := by
  intro τ hτ
  rw [MemEC.cxQ, permM_mulVec_apply (MemEC.cxMap_cxMap h)]
  refine hw _ fun ⟨h1, h2⟩ => hτ ?_
  rw [MemEC.cxMap, Function.update_of_ne h] at h1
  rw [MemEC.cxMap, Function.update_self] at h2
  have key : ∀ x y z : F2, y + x = 0 → x = z → y = z := by decide
  exact key _ _ _ h2 h1

/-- **The `Z` measurement of a qubit found in `|a⟩` does not show a bit `x ≠ a`.** -/
theorem place1_hZ_mulVec_eq_zero {u : V} {a x : F2} (hx : x ≠ a) {w : (V → F2) → ℂ}
    (hw : w ∈ condSub fun τ => τ u = a) : BlockCode.place1 u (hZ x) *ᵥ w = 0 := by
  funext τ
  refine Finset.sum_eq_zero fun τ' _ => ?_
  change BlockCode.place1 u (hZ x) τ τ' * w τ' = 0
  by_cases h : τ' u = a
  · rw [BlockCode.place1, piKron_apply, Finset.prod_eq_zero (mem_univ u), zero_mul]
    rw [Function.update_self, hZ, Matrix.of_apply, ite_eq_right_iff]
    rintro ⟨-, h'⟩
    exact absurd (h'.symm.trans h) hx
  · rw [hw τ' h, mul_zero]

/-- The runs of a location without fault that shows the bit `x` map `S` into `T` if every outcome
with the bit `x` does. -/
theorem act_sp_false_le {R : Type} {a : MemEC.QOp V R} {m : R} {x : F2}
    {S T : Submodule ℂ ((V → F2) → ℂ)}
    (h : ∀ o, a.bit o = x → ∀ w ∈ S, a.gate m o *ᵥ w ∈ T) : act (a.sp False m x) S ≤ T := by
  refine act_le.2 fun N hN w hw => ?_
  induction hN using Submodule.span_induction with
  | mem N hN =>
    rcases hN with ⟨hF, -⟩ | ⟨o, ho, rfl⟩
    · exact hF.elim
    · exact h o ho w hw
  | zero => rw [zero_mulVec]; exact T.zero_mem
  | add N N' _ _ h₁ h₂ => rw [add_mulVec]; exact T.add_mem h₁ h₂
  | smul c N _ h₁ => rw [smul_mulVec]; exact T.smul_mem c h₁

/-- **Operators placed on some registers keep the vectors whose slices vanish where `P` fails**, if
`P` depends only on the other registers. -/
theorem act_map_liftA_condSub_le {B lam : Type} [Fintype B] [DecidableEq B] [Fintype lam]
    [DecidableEq lam] (j₀ : lam) {a : ℕ} (pos : Fin a ↪ B)
    (S : Submodule ℂ (Matrix (Fin a → lam → F2) (Fin a → lam → F2) ℂ)) {P : (B → F2) → Prop}
    (hP : ∀ τ τ', (∀ u ∉ univ.map pos, τ u = τ' u) → P τ' → P τ) :
    act (S.map (liftA pos).toLinearMap) (sliceSub (splitRegs B F2 j₀) (condSub P)) ≤
      sliceSub (splitRegs B F2 j₀) (condSub P) := by
  refine act_le.2 fun N hN y hy => (mem_sliceSub _).2 fun z => ?_
  obtain ⟨N', -, rfl⟩ := hN
  rw [slice_mulVec]
  exact Submodule.sum_mem _ fun z' _ => mulVec_mem_condSub
    (isSupportedOn_splitRegs (isSupportedOn_lift pos N') z z') hP ((mem_sliceSub _).1 hy z')

end Cond

/-! ### Diagonal operators next to the identity -/

section Diagonal

open HilbertStrip CMCircuit

/-- **A diagonal operator next to the identity is diagonal.** -/
theorem idleOp_diagonal {L L' U : Type} [DecidableEq L] [DecidableEq L'] [DecidableEq U]
    (e : L' ≃ L × U) (d : L → ℂ) : idleOp e (diagonal d) = diagonal fun x => d (e x).1 := by
  ext x y
  simp only [idleOp, submatrix_apply, kroneckerMap_apply, diagonal_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h
    simp
  · have h' : ¬ ((e x).1 = (e y).1 ∧ (e x).2 = (e y).2) := fun h' =>
      h (e.injective (Prod.ext h'.1 h'.2))
    simp only [h, ↓reduceIte]
    by_cases h1 : (e x).1 = (e y).1
    · have h2 : (e x).2 ≠ (e y).2 := fun h2 => h' ⟨h1, h2⟩
      simp [h2]
    · simp [h1]

variable {V L₁ W U L' : Type} [Finite V] [DecidableEq L₁] [DecidableEq W] [Finite U]
  [DecidableEq U] [Fintype L']

/-- **A diagonal operator on the qubits of a slice next to the identity** maps the vectors whose
slices vanish where `P` fails to those whose slices vanish where `P'` fails, if `P'` holds where `P`
holds and the operator does not vanish. -/
theorem act_span_idleOp_diagonal_le (φ : L' ≃ (V → F2) × U) (e : (V → F2) ≃ L₁ × W)
    (d : L₁ → ℂ) {P P' : (V → F2) → Prop} (h : ∀ τ, d (e τ).1 ≠ 0 → P τ → P' τ) :
    act (Submodule.span ℂ {idleOp (splitTrans φ e) (diagonal d)}) (sliceSub φ (condSub P)) ≤
      sliceSub φ (condSub P') := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite U
  rw [← idleOp_trans]
  refine (act_sliceSub_le φ (S' := Submodule.span ℂ {idleOp e (diagonal d)})
    (fun N hN z z' => ?_) _).trans (sliceSub_mono φ ?_)
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hN
    change (c • idleOp φ (idleOp e (diagonal d))).submatrix _ _ ∈ _
    rw [submatrix_smul]
    refine Submodule.smul_mem _ c ?_
    change block φ (idleOp φ (idleOp e (diagonal d))) z z' ∈ _
    rw [block_idleOp]
    split_ifs
    · exact Submodule.mem_span_singleton_self _
    · exact Submodule.zero_mem _
  · refine act_le.2 fun N hN w hw τ hτ => ?_
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hN
    rw [smul_mulVec, idleOp_diagonal, Pi.smul_apply, mulVec_diagonal, smul_eq_mul]
    by_cases hd : d (e τ).1 = 0
    · rw [hd, zero_mul, mul_zero]
    · rw [hw τ fun hP => hτ (h τ hd hP), mul_zero, mul_zero]

end Diagonal

/-! ### The `CNOT` and the measurement of a record -/

namespace FProg

open CSSTower MTower

variable {Out : Type} (A : FCircuit Out) (J : Finset A.C.Q) (θ : A.C.L → ℕ)

/-- **The `CNOT` onto the record qubit of a measurement** is a location of the program at the step
`2 θ l + 2`. -/
theorem exists_kind_cx {l : A.C.L} {q : A.C.Q} (h : (l, .meas q) ∈ A.C.prog) :
    ∃ j, (prog A J).kind j = .cx (.inl q) (.inr (some l)) ∧
      progTime A J θ j = 2 * θ l + 2 := by
  have hm : ((QK.cx (.inl q) (.inr (some l)) : QK (UQ A)), 2 * θ l + 2) ∈ progSt A J θ := by
    rw [progSt_eq]
    refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, h, ?_⟩))
    simp [trOp, trTs]
  rw [← map_finRange_progSt] at hm
  obtain ⟨j, -, e⟩ := List.mem_map.1 hm
  exact ⟨j, (Prod.mk.inj e).1, (Prod.mk.inj e).2⟩

/-- **The measurement of the record qubit of a measurement** is at the step `2 θ l + 3`. -/
theorem progTime_of_kind_measZ {l : A.C.L} {q : A.C.Q} (h : (l, .meas q) ∈ A.C.prog)
    {j : Fin ((progKs A J).length + 2)} (hj : (prog A J).kind j = .measZ (.inr (some l))) :
    progTime A J θ j = 2 * θ l + 3 := by
  have hm := mem_progSt A J θ j
  rw [hj, progSt_eq] at hm
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons, List.mem_nil_iff,
    or_false] at hm
  rcases hm with (⟨u, -, e⟩ | ⟨x, hx, hp⟩) | e | e
  · have e' := (Prod.mk.inj e).1
    unfold resetK at e'
    split_ifs at e'
  · have ha := (List.of_mem_zip hp).1
    have e := eq_of_inr_mem_supp_trOp A ha (l := l) (by simp [QK.op, MemEC.QOp.supp])
    obtain rfl : x = (l, .meas q) := List.inj_on_of_nodup_map A.C.nodup hx h e.symm
    simpa [trOp, trTs] using hp
  · cases (Prod.mk.inj e).1
  · cases (Prod.mk.inj e).1

section Branch

open MInj DistillTower

variable {Rm : Type} [Fintype Rm] [DecidableEq Rm] (M : MagicIn A Rm) (F : Fac)

/-- **At a measurement of the step `i`, the branch up to `i` is the value of the measured
qubit.** -/
theorem stepRec_of_meas {θ : (comp A M F).C.L → ℕ} {i : ℕ} {X : Finset A.C.Q} {l : A.C.L}
    {q : A.C.Q} (hmem : (l, .meas q) ∈ A.C.prog) (hθ : θ (.inr l) = i) (v : A.C.L → Bool)
    (x : {u // u ∈ compX A M F X} → F2) :
    stepRec A M F θ i X v x l = decide (xval A M F x q = 1) := by
  unfold stepRec
  simp only [hθ, ↓reduceIte]
  refine Bool.eq_iff_iff.2 ⟨fun h => ?_, fun h => List.any_eq_true.2 ⟨_, hmem, ?_⟩⟩
  · obtain ⟨y, hy, hb⟩ := List.any_eq_true.1 h
    rw [Bool.and_eq_true, decide_eq_true_eq] at hb
    obtain rfl : y = (l, .meas q) := List.inj_on_of_nodup_map A.C.nodup hy hmem hb.1
    exact hb.2
  · simpa [measBit] using h

/-- The value at a qubit of `X` of the configuration of the qubits `X` cut from `τ`. -/
theorem xval_splitX {X : Finset A.C.Q} {q : A.C.Q} (hq : q ∈ X) (τ : UQ (comp A M F) → F2) :
    xval A M F (splitX (compX A M F X) τ).1 q = τ (.inl (.inl q)) := by
  have h : (Sum.inl (Sum.inl q) : UQ (comp A M F)) ∈ compX A M F X := by simp [compX, hq]
  simp only [xval, h, ↓reduceDIte]
  rfl

end Branch

end FProg

end MemTower

namespace Kit

/-! ### Subspaces kept by the runs -/

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb}

/-- **A subspace kept by every location of a list is kept by the runs through it.** -/
theorem LocData.act_ops_le_of_forall {V Mm I : Type} [Fintype V] [DecidableEq V]
    (D : LocData A V Mm I) (F : I → Prop) (v : ∀ i, A.Ov (D.sh i))
    {W : Submodule ℂ ((V → Lb) → ℂ)} : ∀ (l : List I) (m : Mm),
      (∀ i ∈ l, ∀ m, act ((locSp (D.sh i) (F i) (D.sel i m) (v i)).map
        (liftA (D.pos i)).toLinearMap) W ≤ W) → act (D.ops F v l m) W ≤ W
  | [], _, _ => (act_one W).le
  | i :: l, m, h => by
    rw [LocData.ops_cons, ← act_act]
    exact (act_mono le_rfl (h i List.mem_cons_self m)).trans
      (act_ops_le_of_forall D F v l _ fun j hj => h j (List.mem_cons_of_mem _ hj))

namespace ACircuit

variable {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B] (C : ACircuit A n B M Out)

/-- **The runs with an operator at a cut**: the runs after the cut applied to the operator applied
to the runs before the cut. -/
theorem cutV_eq (U : Matrix (B → Lb) (B → Lb) ℂ) (k : ℕ) (Φ : Finset (Fin (n + 2)))
    (v : ∀ j, A.Ov (C.prog.sh j)) :
    C.cutV U k Φ v = act (C.prog.data.ops (· ∈ Φ ∪ C.startSet) v ((List.finRange (n + 2)).drop k)
      (C.prog.data.memL v ((List.finRange (n + 2)).take k) C.m0))
        (act (Submodule.span ℂ {U}) (C.prefV k Φ v)) := by
  unfold cutV prefV LocData.cutOps LocData.prefOps
  rw [act_act, act_act]
  simp only [mul_assoc]

end ACircuit

/-- The runs of the zero subspace vanish. -/
theorem act_bot {X : Type} [Fintype X] (S : Submodule ℂ (Matrix X X ℂ)) :
    act S (⊥ : Submodule ℂ (X → ℂ)) = ⊥ :=
  Submodule.map₂_bot_right _ _

/-- The vectors whose slices all vanish vanish. -/
theorem sliceSub_bot {L L' U : Type} (φ : L' ≃ L × U) :
    sliceSub φ (⊥ : Submodule ℂ (L → ℂ)) = ⊥ := by
  refine eq_bot_iff.2 fun y hy => (Submodule.mem_bot ℂ).2 (funext fun y' => ?_)
  have h := (Submodule.mem_bot ℂ).1 ((mem_sliceSub φ).1 hy (φ y').2)
  rw [← slice_split φ y y', h]
  rfl

end Kit

open HilbertStrip CMCircuit KitMeas MemEC MemTower FProg Kit CRec CSSTower MTower MInj DistillTower
  CausalLaw

namespace StabKit

open SteaneKit

variable {N L : ℕ}

/-- **A wait location without fault keeps every subspace.** -/
theorem act_locSp_wait_le {u : Prop} {Out : Type} (s : KSpec (towA N u (L + 1)) Out)
    (j₀ : Lam N L) (y : s.SWait) {F : Prop} (hF : ¬ F) (m : s.M) (o)
    (W : Submodule ℂ ((s.B → TowLb N (L + 1)) → ℂ)) :
    act ((locSp ((s.stretchData (pauliWait j₀)).sh (.inl y)) F
      ((s.stretchData (pauliWait j₀)).sel (.inl y) m) o).map
        (liftA ((s.stretchData (pauliWait j₀)).pos (.inl y))).toLinearMap) W ≤ W :=
  (act_mono (Submodule.map_mono (locSp_mono (fun h => absurd h hF) _ _)) le_rfl).trans
    ((act_mono (locSp_pauliWait_le j₀ y.2.val o) le_rfl).trans (act_one W).le)

/-- **A `CNOT` without fault copies the bit `a` of its control onto its target found in `|0⟩`.** -/
theorem act_sp_cx_le {V : Type} [Fintype V] [DecidableEq V] {K : QK V} {q q' : V}
    (hK : K = .cx q q') (hq : q ≠ q') (m : V → F2) (x a : F2) :
    act (K.op.sp False m x) (condSub fun τ => τ q = a ∧ τ q' = 0) ≤
      condSub fun τ => τ q' = a := by
  subst hK
  exact act_sp_false_le fun _ _ _ hw => cxQ_mulVec_mem_condSub hq hw

/-- **A `Z` measurement without fault of a qubit found in `|a⟩` does not show a bit `x ≠ a`.** -/
theorem act_sp_measZ_eq_bot {V : Type} [Fintype V] [DecidableEq V] {K : QK V} {q : V}
    (hK : K = .measZ q) (m : V → F2) {x a : F2} (hx : x ≠ a) :
    act (K.op.sp False m x) (condSub fun τ => τ q = a) ≤ ⊥ := by
  subst hK
  refine act_sp_false_le fun (o : F2) ho w hw => ?_
  have ho' : o = x := ho
  change BlockCode.place1 q (SteaneCh.hZ o) *ᵥ w ∈ ⊥
  rw [place1_hZ_mulVec_eq_zero (ho' ▸ hx) hw]
  exact Submodule.zero_mem _

/-- **A list in the order of a time `T`**, without repetition, is cut at two members `c` and `d`
with `T c < T d`: the members before `c` are no later than `c`, and those between `c` and `d` are
between their times. -/
theorem exists_split_of_pairwise {α : Type*} (T : α → ℕ) {l : List α}
    (hp : l.Pairwise fun x y => T x ≤ T y) (hn : l.Nodup) {c d : α} (hc : c ∈ l) (hd : d ∈ l)
    (hcd : T c < T d) :
    ∃ l₁ l₂ l₃, l = l₁ ++ c :: (l₂ ++ d :: l₃) ∧ (∀ x ∈ l₁, x ∈ l ∧ T x ≤ T c ∧ x ≠ c) ∧
      ∀ x ∈ l₂, x ∈ l ∧ T c ≤ T x ∧ T x ≤ T d ∧ x ≠ c ∧ x ≠ d := by
  obtain ⟨l₁, t, rfl⟩ := List.append_of_mem hc
  have hp1 := List.pairwise_append.1 hp
  have hp2 := List.pairwise_cons.1 hp1.2.1
  have hn1 := List.nodup_append.1 hn
  have hn2 := List.nodup_cons.1 hn1.2.1
  have hdt : d ∈ t := by
    rcases List.mem_append.1 hd with h | h
    · exact absurd (hp1.2.2 d h c List.mem_cons_self) (by omega)
    · rcases List.mem_cons.1 h with h | h
      · subst h
        omega
      · exact h
  obtain ⟨l₂, l₃, rfl⟩ := List.append_of_mem hdt
  have hp3 := List.pairwise_append.1 hp2.2
  have hn3 := List.nodup_append.1 hn2.2
  refine ⟨l₁, l₂, l₃, rfl, fun x hx => ⟨List.mem_append_left _ hx,
    hp1.2.2 x hx c List.mem_cons_self, fun e => ?_⟩, fun x hx => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · exact hn1.2.2 x hx c List.mem_cons_self e
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hx))
  · exact hp2.1 x (List.mem_append_left _ hx)
  · exact hp3.2.2 x hx d List.mem_cons_self
  · rintro rfl
    exact hn2.1 (List.mem_append_left _ hx)
  · exact hn3.2.2 x hx d List.mem_cons_self

section Programs

variable {κ R : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] [Fintype R] [DecidableEq R] {k : ℕ}
  {g : Fin k → ALetter κ R} {Out : Type} [Fintype Out] [DecidableEq Out]
  (rd : (κ → F2) → (R → F2) → Out) {σ : Fin k → ℕ}

variable (g σ) in
/-- The locations of the program of an adaptive word on registers with its wait locations. -/
noncomputable abbrev adaptD (r L : ℕ) (j₀ : Lam N L) :=
  (towSpec (adaptMem g rd σ r) L j₀).stretchData (pauliWait j₀)

omit [Nonempty κ] [Fintype R] [Fintype Out] [DecidableEq Out] in
/-- **The blocks of a location of the program on registers without fault**, between two basis
states of the unused places, are operators of the location of the program on qubits. -/
theorem block_mem_sp_adaptD (r L : ℕ) (j₀ : Lam N L) (j : Fin ((adaptMem g rd σ r).n + 2))
    {F : Prop} (hF : ¬ F) (m : AWQ g rd r → F2) (o) {M : Matrix _ _ ℂ}
    (hM : M ∈ (locSp ((adaptD g rd σ r L j₀).sh (.inr j)) F ((adaptD g rd σ r L j₀).sel (.inr j) m)
      o).map (liftA ((adaptD g rd σ r L j₀).pos (.inr j))).toLinearMap)
    (z z' : AWQ g rd r → Unused F2 j₀) :
    block (splitRegs (AWQ g rd r) F2 j₀) M z z' ∈
      ((alinSched g rd σ r).spec.kind j).op.sp False m (ovb _ o) := by
  have h1 := block_mem_locSp_toReg (adaptMem g rd σ r).circ.prog j₀ j m o (F := False)
    (Submodule.map_mono (locSp_mono (fun h => absurd h hF) _ _) hM) z z'
  have h2 : (locSp ((adaptMem g rd σ r).circ.prog.sh j) False
      ((adaptMem g rd σ r).circ.prog.sel j m) o).map
        (liftA ((adaptMem g rd σ r).circ.prog.pos j)).toLinearMap =
      ((alinSched g rd σ r).spec.kind j).op.sp False m (ovb _ o) :=
    locSp_shOf _ (injOK_true _) (cxNe_op ((alinSched g rd σ r).spec.valid j)) False m o
  exact h2 ▸ h1

omit [Nonempty κ] [Fintype R] [Fintype Out] [DecidableEq Out] in
/-- The qubits of a location of the program on registers are those of the location of the program
on qubits. -/
theorem map_pos_adaptD_inr (r L : ℕ) (j₀ : Lam N L)
    (j : Fin ((towSpec (adaptMem g rd σ r) L j₀).n + 2)) :
    univ.map ((adaptD g rd σ r L j₀).pos (.inr j)) =
      ((alinSched g rd σ r).spec.kind j).op.supp :=
  progOf_blk (fun j => ((alinSched g rd σ r).spec.kind j).op) (fun _ => injOK_true _)
    (fun j => cxNe_op ((alinSched g rd σ r).spec.valid j)) j

omit [Nonempty κ] [Fintype R] [Fintype Out] [DecidableEq Out] in
/-- **Two locations of the program in the same time step act on disjoint qubits.** -/
theorem disjoint_map_pos_adaptD (hσ : AWSched g σ) (r L : ℕ) (j₀ : Lam N L)
    {j j' : Fin ((towSpec (adaptMem g rd σ r) L j₀).n + 2)} (hne : j ≠ j')
    (ht : (alinSched g rd σ r).time j = (alinSched g rd σ r).time j') :
    Disjoint (univ.map ((adaptD g rd σ r L j₀).pos (.inr j)))
      (univ.map ((adaptD g rd σ r L j₀).pos (.inr j'))) := by
  have hτ := isSched_towSpec_adaptMem rd hσ r L j₀
  rcases lt_or_gt_of_ne hne with h | h
  · have h1 := (hτ j j' h ht.ge).1
    rwa [image_id, image_id] at h1
  · have h1 := (hτ j' j h ht.le).1
    rw [image_id, image_id] at h1
    exact h1.symm

omit [Nonempty κ] [Fintype R] [Fintype Out] [DecidableEq Out] in
/-- **A wait location is without fault** on a good fault set if an earlier location acts on its
qubit: it is not a location of the program, and not the first location on its qubit. -/
theorem notMem_inl_adaptStretch (r L : ℕ) (j₀ : Lam N L)
    {Φ : Finset (Fin ((adaptStretch g rd σ r L j₀).n + 2))} (hΦ : Φ ∈ adaptGood g rd σ r L j₀)
    (y : (towSpec (adaptMem g rd σ r) L j₀).SWait)
    (x : (towSpec (adaptMem g rd σ r) L j₀).SWait ⊕ Fin ((towSpec (adaptMem g rd σ r) L j₀).n + 2))
    (hx : y.2.val ∈ univ.map ((adaptD g rd σ r L j₀).pos x))
    (hT : (towSpec (adaptMem g rd σ r) L j₀).stretchTime (alinSched g rd σ r).time x <
      (towSpec (adaptMem g rd σ r) L j₀).stretchTime (alinSched g rd σ r).time (.inl y)) :
    (adaptEnum g rd σ r L j₀).symm (.inl y) ∉ Φ ∪ (adaptStretch g rd σ r L j₀).circ.startSet := by
  intro h
  rcases mem_union.1 h with h | h
  · obtain ⟨y', hy', -⟩ := hΦ.1 _ h
    rw [Equiv.apply_symm_apply] at hy'
    exact Sum.inl_ne_inr hy'
  · obtain ⟨b, hb⟩ := KSpec.nxt_of_mem_startSet (s := towSpec (adaptMem g rd σ r) L j₀)
      (τ := (alinSched g rd σ r).time) (w := pauliWait j₀) h
    rw [Equiv.apply_symm_apply] at hb
    have h3 := List.find?_some hb
    have hb' : b = y.2.val := (KSpec.mem_pos_inl (map_pauliWait j₀)).1 (of_decide_eq_true h3)
    subst hb'
    have := LocData.le_of_nxt_timeList _ _ hb (y := x) (by omega) hx
    omega

omit [Nonempty κ] [Fintype R] [Fintype Out] [DecidableEq Out] in
/-- **A location of the program other than an injection is without fault** on a good fault set: it
is not the first location on its qubits, which is a wait location. -/
theorem notMem_inr_adaptStretch (r L : ℕ) (j₀ : Lam N L)
    {Φ : Finset (Fin ((adaptStretch g rd σ r L j₀).n + 2))} (hΦ : Φ ∈ adaptGood g rd σ r L j₀)
    (j : Fin ((towSpec (adaptMem g rd σ r) L j₀).n + 2))
    (hj : ¬ ((alinSched g rd σ r).spec.kind j).IsInj) :
    (adaptEnum g rd σ r L j₀).symm (.inr j) ∉ Φ ∪ (adaptStretch g rd σ r L j₀).circ.startSet := by
  intro h
  rcases mem_union.1 h with h | h
  · obtain ⟨y', hy', hinj⟩ := hΦ.1 _ h
    rw [Equiv.apply_symm_apply] at hy'
    cases Sum.inr_injective hy'
    exact hj hinj
  · obtain ⟨b, hb⟩ := KSpec.nxt_of_mem_startSet (s := towSpec (adaptMem g rd σ r) L j₀)
      (τ := (alinSched g rd σ r).time) (w := pauliWait j₀) h
    rw [Equiv.apply_symm_apply] at hb
    obtain ⟨y, hy, -⟩ := KSpec.eq_inl_of_nxt (map_pauliWait j₀) 0 hb
    exact Sum.inr_ne_inl hy

omit [Nonempty κ] [Fintype R] [Fintype Out] [DecidableEq Out] in
/-- **The runs after the cut through a `CNOT` onto a record qubit and the measurement of the record
qubit vanish** on the vectors where the control is `a` and the record qubit `0`, if the measurement
shows a bit `≠ a`: before the `CNOT` only wait locations without faults act on the two qubits, and
between the `CNOT` and the measurement only such wait locations act on the record qubit. -/
theorem act_ops_adaptD_eq_bot (r L : ℕ) (j₀ : Lam N L)
    {F : (towSpec (adaptMem g rd σ r) L j₀).SWait ⊕
      Fin ((towSpec (adaptMem g rd σ r) L j₀).n + 2) → Prop}
    (v : ∀ x, (towA N True (L + 1)).Ov ((adaptD g rd σ r L j₀).sh x)) {qq qr : AWQ g rd r}
    (hne : qq ≠ qr) {a : F2} {jc jm : Fin ((towSpec (adaptMem g rd σ r) L j₀).n + 2)}
    (hjc : (alinSched g rd σ r).spec.kind jc = .cx qq qr)
    (hjm : (alinSched g rd σ r).spec.kind jm = .measZ qr) (hFc : ¬ F (.inr jc))
    (hFm : ¬ F (.inr jm)) (hb : ovb _ (v (.inr jm)) ≠ a)
    {l₁ l₂ l₃ : List ((towSpec (adaptMem g rd σ r) L j₀).SWait ⊕
      Fin ((towSpec (adaptMem g rd σ r) L j₀).n + 2))}
    (h₁ : ∀ x ∈ l₁, (∃ y, x = .inl y ∧ ¬ F x) ∨
      (qq ∉ univ.map ((adaptD g rd σ r L j₀).pos x) ∧
        qr ∉ univ.map ((adaptD g rd σ r L j₀).pos x)))
    (h₂ : ∀ x ∈ l₂, (∃ y, x = .inl y ∧ ¬ F x) ∨ qr ∉ univ.map ((adaptD g rd σ r L j₀).pos x))
    (m : AWQ g rd r → F2) :
    act ((adaptD g rd σ r L j₀).ops F v (l₁ ++ .inr jc :: (l₂ ++ .inr jm :: l₃)) m)
      (sliceSub (splitRegs (AWQ g rd r) F2 j₀) (condSub fun τ => τ qq = a ∧ τ qr = 0)) = ⊥ := by
  have hkeep : ∀ (P : (AWQ g rd r → F2) → Prop) (l : List _) (m),
      (∀ x ∈ l, (∃ y, x = .inl y ∧ ¬ F x) ∨
        ∀ τ τ', (∀ u ∉ univ.map ((adaptD g rd σ r L j₀).pos x), τ u = τ' u) → P τ' → P τ) →
      act ((adaptD g rd σ r L j₀).ops F v l m) (sliceSub (splitRegs (AWQ g rd r) F2 j₀)
        (condSub P)) ≤ sliceSub (splitRegs (AWQ g rd r) F2 j₀) (condSub P) := by
    intro P l m hl
    refine (adaptD g rd σ r L j₀).act_ops_le_of_forall F v l m fun x hx m' => ?_
    rcases hl x hx with ⟨y, rfl, hF⟩ | hP
    · exact act_locSp_wait_le _ j₀ y hF m' _ _
    · exact act_map_liftA_condSub_le j₀ ((adaptD g rd σ r L j₀).pos x) _ hP
  refine eq_bot_iff.2 ?_
  refine (act_mono (LocData.ops_append _ _ _ l₁ _ m).le le_rfl).trans ?_
  refine (act_act _ _ _).ge.trans ?_
  refine (act_mono (LocData.ops_cons _ _ _ _ _ _).le le_rfl).trans ?_
  refine (act_act _ _ _).ge.trans ?_
  refine (act_mono (LocData.ops_append _ _ _ l₂ _ _).le le_rfl).trans ?_
  refine (act_act _ _ _).ge.trans ?_
  refine (act_mono (LocData.ops_cons _ _ _ _ _ _).le le_rfl).trans ?_
  refine (act_act _ _ _).ge.trans ?_
  refine (act_mono le_rfl ?_).trans (act_bot _).le
  refine (act_mono le_rfl (?_ : _ ≤ sliceSub (splitRegs (AWQ g rd r) F2 j₀)
    (condSub fun τ => τ qr = a))).trans ?_
  · refine (act_mono le_rfl ?_).trans (hkeep _ l₂ _ fun x hx => (h₂ x hx).imp_right
      fun h τ τ' hτ hP => (hτ qr h).trans hP)
    refine (act_mono le_rfl (hkeep _ l₁ m fun x hx => (h₁ x hx).imp_right
      fun h τ τ' hτ hP => ⟨(hτ qq h.1).trans hP.1, (hτ qr h.2).trans hP.2⟩)).trans ?_
    exact (act_sliceSub_le _ (fun M hM z z' => block_mem_sp_adaptD rd r L j₀ jc hFc _ _ hM z z')
      _).trans (sliceSub_mono _ (act_sp_cx_le hjc hne _ _ a))
  · exact (act_sliceSub_le _ (fun M hM z z' => block_mem_sp_adaptD rd r L j₀ jm hFm _ _ hM z z')
      _).trans ((sliceSub_mono _ (act_sp_measZ_eq_bot hjm _ hb)).trans (sliceSub_bot _).le)

omit [Nonempty κ] [Fintype R] [Fintype Out] [DecidableEq Out] in
/-- The projection at the cut on a branch that no configuration of the qubits shows vanishes. -/
theorem adaptE_eq_zero (r L : ℕ) (j₀ : Lam N L) (i : ℕ) {v r' : (accirc g rd).C.L → Bool}
    (h : ∀ x, stepRec (accirc g rd) (amag g rd) (Fac.depth r) (awLabTime g rd σ r) i
      (usedX (accirc g rd) (amag g rd) (Fac.depth r) (awLabTime g rd σ r) i) v x ≠ r') :
    adaptE g rd σ r L j₀ i v r' = 0 := by
  have h0 : adaptN g rd σ r i v r' = 0 := by
    ext x y
    simp only [adaptN, projOn, diagonal_apply, Matrix.zero_apply]
    split_ifs with hxy hr
    · exact absurd hr.symm (h x)
    · rfl
    · rfl
  unfold adaptE
  rw [h0]
  ext x y
  simp [idleOp]

omit [Nonempty κ] [Fintype R] [Fintype Out] [DecidableEq Out] in
/-- **Off the measurements of the step `i`, the branch up to `i` does not depend on the qubits**:
it is the class of the records up to `i`. -/
theorem stepRec_eq_adaptCls (r L : ℕ) (j₀ : Lam N L) (i : ℕ)
    (o : (adaptStretch g rd σ r L j₀).circ.Rec) {l : (accirc g rd).C.L}
    (hl : ¬ ∃ q, awLabTime g rd σ r (.inr l) = i ∧ (l, .meas q) ∈ (accirc g rd).C.prog) (x) :
    stepRec (accirc g rd) (amag g rd) (Fac.depth r) (awLabTime g rd σ r) i
        (usedX (accirc g rd) (amag g rd) (Fac.depth r) (awLabTime g rd σ r) i)
        (adaptCls g rd σ r L j₀ i o) x l =
      adaptCls g rd σ r L j₀ (i + 1) o l := by
  unfold stepRec adaptCls consV
  by_cases hθ : awLabTime g rd σ r (.inr l) = i
  · have hn : ∀ y ∈ (accirc g rd).C.prog, y.1 = l → HTower.isMeas y.2 = false := by
      rintro ⟨l', op⟩ hy (rfl : l' = l)
      cases op
      case meas q => exact absurd ⟨q, hθ, hy⟩ hl
      all_goals rfl
    have ha : (accirc g rd).C.prog.any (fun y => Decidable.decide (y.1 = l) &&
        measBit (accirc g rd) (xval (accirc g rd) (amag g rd) (Fac.depth r) x) y.2) = false := by
      refine List.any_eq_false.2 fun y hy h => ?_
      rw [Bool.and_eq_true, decide_eq_true_eq] at h
      have h1 := hn y hy h.1
      obtain ⟨l', op⟩ := y
      cases op <;> simp_all [measBit, HTower.isMeas]
    have hb : (accirc g rd).C.prog.any
        (fun y => Decidable.decide (y.1 = l) && HTower.isMeas y.2) = false := by
      refine List.any_eq_false.2 fun y hy h => ?_
      rw [Bool.and_eq_true, decide_eq_true_eq] at h
      rw [hn y hy h.1] at h
      exact Bool.false_ne_true h.2
    simp only [hθ, ↓reduceIte, ha, hb, Bool.and_false, Bool.false_and]
  · rcases Nat.lt_or_ge (awLabTime g rd σ r (.inr l)) i with h | h
    · have h' : awLabTime g rd σ r (.inr l) < i + 1 := by omega
      simp [hθ, h, h']
    · have h' : ¬ awLabTime g rd σ r (.inr l) < i + 1 := by omega
      have h'' : ¬ awLabTime g rd σ r (.inr l) < i := by omega
      simp [hθ, h', h'']

omit [Nonempty κ] [Fintype R] [Fintype Out] [DecidableEq Out] in
/-- **The runs of the program on registers after a cut**, as runs of its locations with the wait
locations, in the order of the time steps. -/
theorem ops_adaptStretch_drop (r L : ℕ) (j₀ : Lam N L)
    (Φ : Finset (Fin ((adaptStretch g rd σ r L j₀).n + 2)))
    (o : (adaptStretch g rd σ r L j₀).circ.Rec) (c : ℕ) (m : AWQ g rd r → F2) :
    (adaptStretch g rd σ r L j₀).circ.prog.data.ops
        (· ∈ Φ ∪ (adaptStretch g rd σ r L j₀).circ.startSet)
        ((adaptStretch g rd σ r L j₀).circ.visR o)
        ((List.finRange ((adaptStretch g rd σ r L j₀).n + 2)).drop
          (adaptCut g rd σ r L j₀ c)) m =
      (adaptD g rd σ r L j₀).ops
        (fun x => (adaptEnum g rd σ r L j₀).symm x ∈ Φ ∪
          (adaptStretch g rd σ r L j₀).circ.startSet)
        (Equiv.piCongrLeft (fun x => (towA N True (L + 1)).Ov ((adaptD g rd σ r L j₀).sh x))
          (adaptEnum g rd σ r L j₀) ((adaptStretch g rd σ r L j₀).circ.visR o))
        (timeList ((towSpec (adaptMem g rd σ r) L j₀).stretchTime (alinSched g rd σ r).time)
          (towSpec (adaptMem g rd σ r) L j₀).two_le_card_stretch fun x =>
            ¬ (towSpec (adaptMem g rd σ r) L j₀).stretchTime (alinSched g rd σ r).time x < c)
        m := by
  have hvis : (adaptStretch g rd σ r L j₀).circ.visR o = fun j =>
      Equiv.piCongrLeft (fun x => (towA N True (L + 1)).Ov ((adaptD g rd σ r L j₀).sh x))
        (adaptEnum g rd σ r L j₀) ((adaptStretch g rd σ r L j₀).circ.visR o)
          (adaptEnum g rd σ r L j₀ j) :=
    funext fun j => (Equiv.piCongrLeft_apply_apply
      (fun x => (towA N True (L + 1)).Ov ((adaptD g rd σ r L j₀).sh x))
      (adaptEnum g rd σ r L j₀) _ j).symm
  refine (congrArg (fun w => (adaptStretch g rd σ r L j₀).circ.prog.data.ops _ w _ m) hvis).trans ?_
  refine ((adaptD g rd σ r L j₀).ops_comap (adaptEnum g rd σ r L j₀)
    (F := fun x => (adaptEnum g rd σ r L j₀).symm x ∈ Φ ∪
      (adaptStretch g rd σ r L j₀).circ.startSet) (fun j => ?_) _ _ m).trans ?_
  · rw [Equiv.symm_apply_apply]
    exact Iff.rfl
  · exact congrArg (fun l => (adaptD g rd σ r L j₀).ops _ _ l m) (map_drop_timeEnum _ _ c)

omit [Nonempty κ] [Fintype R] [Fintype Out] [DecidableEq Out] in
/-- The location of the program on registers of a location of the program on qubits. -/
theorem kind_wpos (r : ℕ)
    (j : Fin ((progKs (awCirc g rd r) (leafSet (accirc g rd) (amag g rd) (Fac.depth r))).length +
      2)) :
    (alinSched g rd σ r).spec.kind ((auProg g rd r).wpos (awordTime g rd σ r) j) =
      (prog (awCirc g rd r) (leafSet (accirc g rd) (amag g rd) (Fac.depth r))).kind j :=
  QSpec.wfill_kind_wpos _ _ j

omit [Nonempty κ] [Fintype R] [Fintype Out] [DecidableEq Out] in
/-- The step of the program on registers of a location of the program on qubits. -/
theorem stretchTime_wpos (r L : ℕ) (j₀ : Lam N L)
    (j : Fin ((progKs (awCirc g rd r) (leafSet (accirc g rd) (amag g rd) (Fac.depth r))).length +
      2)) :
    (towSpec (adaptMem g rd σ r) L j₀).stretchTime (alinSched g rd σ r).time
        (.inr ((auProg g rd r).wpos (awordTime g rd σ r) j)) =
      2 * progTime (awCirc g rd r) (leafSet (accirc g rd) (amag g rd) (Fac.depth r))
        (awLabTime g rd σ r) j + 1 := by
  change 2 * (auProg g rd r).wtime (awordTime g rd σ r) _ + 1 = _
  rw [QSpec.wtime_wpos]
  rfl

omit [Nonempty κ] [Fintype R] [Fintype Out] [DecidableEq Out] in
/-- **The reset of a qubit of the program** is a location on it at the step `2 t + 1` of the
program on registers, for the time `t` of the reset. -/
theorem exists_reset_adaptD (r L : ℕ) (j₀ : Lam N L) (u : UQ (awCirc g rd r)) :
    ∃ x, u ∈ univ.map ((adaptD g rd σ r L j₀).pos x) ∧
      (towSpec (adaptMem g rd σ r) L j₀).stretchTime (alinSched g rd σ r).time x =
        2 * resetT (awCirc g rd r) (awLabTime g rd σ r) u + 1 := by
  have h := progSt_rpos (awCirc g rd r) (leafSet (accirc g rd) (amag g rd) (Fac.depth r))
    (awLabTime g rd σ r) u
  refine ⟨.inr ((auProg g rd r).wpos (awordTime g rd σ r)
    (rpos (awCirc g rd r) (leafSet (accirc g rd) (amag g rd) (Fac.depth r)) u)), ?_, ?_⟩
  · refine (Finset.ext_iff.1 (map_pos_adaptD_inr rd r L j₀ _) u).2 ?_
    change u ∈ (((auProg g rd r).wfill (awordTime g rd σ r)).kind _).op.supp
    rw [QSpec.wfill_kind_wpos]
    change u ∈ ((prog (awCirc g rd r) _).kind _).op.supp
    rw [h.1]
    unfold resetK
    split_ifs <;> simp [QK.op, MemEC.QOp.supp]
  · change 2 * (auProg g rd r).wtime (awordTime g rd σ r) _ + 1 = _
    rw [QSpec.wtime_wpos]
    exact congrArg (fun t => 2 * t + 1) h.2

omit [Nonempty κ] [Fintype R] [Fintype Out] [DecidableEq Out] in
/-- **A wait location on a qubit after its reset is without fault** on a good fault set. -/
theorem notMem_inl_of_reset (r L : ℕ) (j₀ : Lam N L)
    {Φ : Finset (Fin ((adaptStretch g rd σ r L j₀).n + 2))} (hΦ : Φ ∈ adaptGood g rd σ r L j₀)
    (u : UQ (awCirc g rd r)) (y : (towSpec (adaptMem g rd σ r) L j₀).SWait) (hy : y.2.val = u)
    (hT : 2 * resetT (awCirc g rd r) (awLabTime g rd σ r) u + 1 <
      (towSpec (adaptMem g rd σ r) L j₀).stretchTime (alinSched g rd σ r).time (.inl y)) :
    (adaptEnum g rd σ r L j₀).symm (.inl y) ∉ Φ ∪ (adaptStretch g rd σ r L j₀).circ.startSet := by
  obtain ⟨x, hx, hxT⟩ := exists_reset_adaptD (σ := σ) rd r L j₀ u
  exact notMem_inl_adaptStretch rd r L j₀ hΦ y x (hy ▸ hx) (hxT ▸ hT)

omit [Nonempty κ] [Fintype R] [Fintype Out] [DecidableEq Out] in
/-- **After a measurement of the step `i`, the branch up to `i + 1` shows the measurement of the
record.** -/
theorem adaptCls_succ_of_meas (r L : ℕ) (j₀ : Lam N L) (i : ℕ)
    (o : (adaptStretch g rd σ r L j₀).circ.Rec) {l : (accirc g rd).C.L} {q : (accirc g rd).C.Q}
    (hmem : (l, .meas q) ∈ (accirc g rd).C.prog) (hθ : awLabTime g rd σ r (.inr l) = i)
    (h : ∃ j, (prog (awCirc g rd r) (leafSet (accirc g rd) (amag g rd) (Fac.depth r))).kind j =
      .measZ (.inr (some (.inr l)))) :
    adaptCls g rd σ r L j₀ (i + 1) o l =
      Decidable.decide
        (adaptBits g rd σ r L j₀ o ((auProg g rd r).wpos (awordTime g rd σ r) h.choose) = 1) := by
  have ha : (accirc g rd).C.prog.any
      (fun x => Decidable.decide (x.1 = l) && HTower.isMeas x.2) = true :=
    List.any_eq_true.2 ⟨_, hmem, by simp [HTower.isMeas]⟩
  unfold adaptCls consV recBit
  simp only [hθ, ha, h, ↓reduceDIte, Nat.lt_add_one, decide_true, Bool.true_and]
  rfl

omit [Nonempty κ] [Fintype R] [Fintype Out] [DecidableEq Out] in
/-- **The runs of the program on registers from the step `2 t` vanish** on the vectors where `qq`
is `a` and `qr` is `0`, if the program has a `CNOT` from `qq` onto `qr` at the step `t` and a
measurement of `qr` at `t + 1` that shows a bit `≠ a`, and both qubits are reset before `2 t`. -/
theorem act_ops_timeList_eq_bot (hσ : AWSched g σ) (r L : ℕ) (j₀ : Lam N L)
    {Φ : Finset (Fin ((adaptStretch g rd σ r L j₀).n + 2))} (hΦ : Φ ∈ adaptGood g rd σ r L j₀)
    (v : ∀ x, (towA N True (L + 1)).Ov ((adaptD g rd σ r L j₀).sh x)) {c : ℕ}
    {qq qr : UQ (awCirc g rd r)} (hne : qq ≠ qr) {a : F2}
    {jcp jmp : Fin ((progKs (awCirc g rd r)
      (leafSet (accirc g rd) (amag g rd) (Fac.depth r))).length + 2)}
    (hjc : (prog (awCirc g rd r) (leafSet (accirc g rd) (amag g rd) (Fac.depth r))).kind jcp =
      .cx qq qr)
    (hjm : (prog (awCirc g rd r) (leafSet (accirc g rd) (amag g rd) (Fac.depth r))).kind jmp =
      .measZ qr)
    (hc : c = 2 * progTime (awCirc g rd r) (leafSet (accirc g rd) (amag g rd) (Fac.depth r))
      (awLabTime g rd σ r) jcp)
    (htm : progTime (awCirc g rd r) (leafSet (accirc g rd) (amag g rd) (Fac.depth r))
      (awLabTime g rd σ r) jmp = progTime (awCirc g rd r)
        (leafSet (accirc g rd) (amag g rd) (Fac.depth r)) (awLabTime g rd σ r) jcp + 1)
    (hrq : 2 * resetT (awCirc g rd r) (awLabTime g rd σ r) qq + 1 < c)
    (hrr : 2 * resetT (awCirc g rd r) (awLabTime g rd σ r) qr + 1 < c)
    (hb : ovb _ (v (.inr ((auProg g rd r).wpos (awordTime g rd σ r) jmp))) ≠ a)
    (m : AWQ g rd r → F2) :
    act ((adaptD g rd σ r L j₀).ops
        (fun x => (adaptEnum g rd σ r L j₀).symm x ∈ Φ ∪
          (adaptStretch g rd σ r L j₀).circ.startSet) v
        (timeList ((towSpec (adaptMem g rd σ r) L j₀).stretchTime (alinSched g rd σ r).time)
          (towSpec (adaptMem g rd σ r) L j₀).two_le_card_stretch fun x =>
            ¬ (towSpec (adaptMem g rd σ r) L j₀).stretchTime (alinSched g rd σ r).time x < c) m)
      (sliceSub (splitRegs (AWQ g rd r) F2 j₀) (condSub fun τ => τ qq = a ∧ τ qr = 0)) = ⊥ := by
  have hTc := stretchTime_wpos (σ := σ) rd r L j₀ jcp
  have hTm := stretchTime_wpos (σ := σ) rd r L j₀ jmp
  have hτc : (alinSched g rd σ r).time ((auProg g rd r).wpos (awordTime g rd σ r) jcp) =
      progTime (awCirc g rd r) (leafSet (accirc g rd) (amag g rd) (Fac.depth r))
        (awLabTime g rd σ r) jcp :=
    QSpec.wtime_wpos _ _ _
  have hτm : (alinSched g rd σ r).time ((auProg g rd r).wpos (awordTime g rd σ r) jmp) =
      progTime (awCirc g rd r) (leafSet (accirc g rd) (amag g rd) (Fac.depth r))
        (awLabTime g rd σ r) jmp :=
    QSpec.wtime_wpos _ _ _
  have hkc := (kind_wpos (σ := σ) rd r jcp).trans hjc
  have hkm := (kind_wpos (σ := σ) rd r jmp).trans hjm
  have hqc : qq ∈ univ.map ((adaptD g rd σ r L j₀).pos
      (.inr ((auProg g rd r).wpos (awordTime g rd σ r) jcp))) :=
    (Finset.ext_iff.1 (map_pos_adaptD_inr rd r L j₀ _) qq).2 (by
      rw [hkc]
      simp only [QK.op, MemEC.QOp.supp]
      exact Finset.mem_insert_self _ _)
  have hrc : qr ∈ univ.map ((adaptD g rd σ r L j₀).pos
      (.inr ((auProg g rd r).wpos (awordTime g rd σ r) jcp))) :=
    (Finset.ext_iff.1 (map_pos_adaptD_inr rd r L j₀ _) qr).2 (by
      rw [hkc]
      simp only [QK.op, MemEC.QOp.supp]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hrm : qr ∈ univ.map ((adaptD g rd σ r L j₀).pos
      (.inr ((auProg g rd r).wpos (awordTime g rd σ r) jmp))) :=
    (Finset.ext_iff.1 (map_pos_adaptD_inr rd r L j₀ _) qr).2 (by
      rw [hkm]
      simp only [QK.op, MemEC.QOp.supp]
      exact Finset.mem_singleton_self _)
  obtain ⟨l₁, l₂, l₃, hsplit, h1, h2⟩ := exists_split_of_pairwise
    ((towSpec (adaptMem g rd σ r) L j₀).stretchTime (alinSched g rd σ r).time)
    (pairwise_timeList _ _ fun x =>
      ¬ (towSpec (adaptMem g rd σ r) L j₀).stretchTime (alinSched g rd σ r).time x < c)
    (nodup_timeList _ _ _)
    (c := .inr ((auProg g rd r).wpos (awordTime g rd σ r) jcp))
    (d := .inr ((auProg g rd r).wpos (awordTime g rd σ r) jmp))
    ((mem_timeList _ _).2 (by omega)) ((mem_timeList _ _).2 (by omega))
    (by omega)
  rw [hsplit]
  refine act_ops_adaptD_eq_bot rd r L j₀ v hne hkc hkm
    (notMem_inr_adaptStretch rd r L j₀ hΦ _ (by rw [hkc]; exact fun h => h))
    (notMem_inr_adaptStretch rd r L j₀ hΦ _ (by rw [hkm]; exact fun h => h)) hb
    (fun x hx => ?_) (fun x hx => ?_) m
  · obtain ⟨hxT, hxle, hxne⟩ := h1 x hx
    have hge := (mem_timeList _ _ (p := fun x =>
      ¬ (towSpec (adaptMem g rd σ r) L j₀).stretchTime (alinSched g rd σ r).time x < c)).1 hxT
    rcases x with y | j
    · by_cases hyq : y.2.val = qq
      · exact Or.inl ⟨y, rfl, notMem_inl_of_reset rd r L j₀ hΦ qq y hyq (by omega)⟩
      by_cases hyr : y.2.val = qr
      · exact Or.inl ⟨y, rfl, notMem_inl_of_reset rd r L j₀ hΦ qr y hyr (by omega)⟩
      exact Or.inr ⟨fun h => hyq ((KSpec.mem_pos_inl (map_pauliWait j₀)).1 h).symm,
        fun h => hyr ((KSpec.mem_pos_inl (map_pauliWait j₀)).1 h).symm⟩
    · have e : (towSpec (adaptMem g rd σ r) L j₀).stretchTime (alinSched g rd σ r).time (.inr j) =
          2 * (alinSched g rd σ r).time j + 1 := rfl
      have hd := disjoint_map_pos_adaptD rd hσ r L j₀ (fun h => hxne (congrArg Sum.inr h))
        (show (alinSched g rd σ r).time j = _ by omega)
      exact Or.inr ⟨fun h => Finset.disjoint_left.1 hd h hqc,
        fun h => Finset.disjoint_left.1 hd h hrc⟩
  · obtain ⟨hxT, hxle, hxle', hxne, hxne'⟩ := h2 x hx
    have hge := (mem_timeList _ _ (p := fun x =>
      ¬ (towSpec (adaptMem g rd σ r) L j₀).stretchTime (alinSched g rd σ r).time x < c)).1 hxT
    rcases x with y | j
    · by_cases hyr : y.2.val = qr
      · exact Or.inl ⟨y, rfl, notMem_inl_of_reset rd r L j₀ hΦ qr y hyr (by omega)⟩
      exact Or.inr fun h => hyr ((KSpec.mem_pos_inl (map_pauliWait j₀)).1 h).symm
    · have e : (towSpec (adaptMem g rd σ r) L j₀).stretchTime (alinSched g rd σ r).time (.inr j) =
          2 * (alinSched g rd σ r).time j + 1 := rfl
      refine Or.inr fun h => ?_
      rcases Nat.lt_or_ge ((alinSched g rd σ r).time j)
        (progTime (awCirc g rd r) (leafSet (accirc g rd) (amag g rd) (Fac.depth r))
          (awLabTime g rd σ r) jcp + 1) with hj | hj
      · have hd := disjoint_map_pos_adaptD rd hσ r L j₀ (fun h => hxne (congrArg Sum.inr h))
          (show (alinSched g rd σ r).time j = _ by omega)
        exact Finset.disjoint_left.1 hd h hrc
      · have hd := disjoint_map_pos_adaptD rd hσ r L j₀ (fun h => hxne' (congrArg Sum.inr h))
          (show (alinSched g rd σ r).time j = _ by omega)
        exact Finset.disjoint_left.1 hd h hrm

omit [Nonempty κ] [Fintype R] [Fintype Out] [DecidableEq Out] in
/-- **The runs with an operator at a cut of the program on registers** lie in the runs after the
cut, in the order of the time steps, of any subspace that holds the operator applied to the runs
before the cut. -/
theorem cutV_adaptStretch_le (r L : ℕ) (j₀ : Lam N L)
    (U : Matrix ((adaptStretch g rd σ r L j₀).B → TowLb N (L + 1))
      ((adaptStretch g rd σ r L j₀).B → TowLb N (L + 1)) ℂ) (c : ℕ)
    (Φ : Finset (Fin ((adaptStretch g rd σ r L j₀).n + 2)))
    (o : (adaptStretch g rd σ r L j₀).circ.Rec)
    {W : Submodule ℂ (((adaptStretch g rd σ r L j₀).B → TowLb N (L + 1)) → ℂ)}
    (hW : act (Submodule.span ℂ {U}) ((adaptStretch g rd σ r L j₀).circ.prefV
      (adaptCut g rd σ r L j₀ c) Φ ((adaptStretch g rd σ r L j₀).circ.visR o)) ≤ W) :
    ∃ m : AWQ g rd r → F2, (adaptStretch g rd σ r L j₀).circ.cutV U (adaptCut g rd σ r L j₀ c) Φ
        ((adaptStretch g rd σ r L j₀).circ.visR o) ≤
      act ((adaptD g rd σ r L j₀).ops
        (fun x => (adaptEnum g rd σ r L j₀).symm x ∈ Φ ∪
          (adaptStretch g rd σ r L j₀).circ.startSet)
        (Equiv.piCongrLeft (fun x => (towA N True (L + 1)).Ov ((adaptD g rd σ r L j₀).sh x))
          (adaptEnum g rd σ r L j₀) ((adaptStretch g rd σ r L j₀).circ.visR o))
        (timeList ((towSpec (adaptMem g rd σ r) L j₀).stretchTime (alinSched g rd σ r).time)
          (towSpec (adaptMem g rd σ r) L j₀).two_le_card_stretch fun x =>
            ¬ (towSpec (adaptMem g rd σ r) L j₀).stretchTime (alinSched g rd σ r).time x < c) m)
        W :=
  ⟨_, (ACircuit.cutV_eq _ _ _ _ _).le.trans ((act_mono le_rfl hW).trans
    (act_mono (ops_adaptStretch_drop rd r L j₀ Φ o c _).le le_rfl))⟩

omit [Nonempty κ] [Fintype R] [Fintype Out] [DecidableEq Out] in
/-- **The projection on a branch at a measurement** of the step `i`: the projection at the cut
before the step `i` on the branch `r'` up to `i` fixes the measured qubit to the value that `r'`
shows, and the record qubit is still `0`. -/
theorem act_adaptE_prefV_le (hσ : AWSched g σ) (r L : ℕ) (j₀ : Lam N L) (i : ℕ)
    {Φ : Finset (Fin ((adaptStretch g rd σ r L j₀).n + 2))} (hΦ : Φ ∈ adaptGood g rd σ r L j₀)
    (o : (adaptStretch g rd σ r L j₀).circ.Rec) (v r' : (accirc g rd).C.L → Bool)
    {l : (accirc g rd).C.L} {q : (accirc g rd).C.Q} (hmem : (l, .meas q) ∈ (accirc g rd).C.prog)
    (hθ : awLabTime g rd σ r (.inr l) = i)
    (hqX : q ∈ usedX (accirc g rd) (amag g rd) (Fac.depth r) (awLabTime g rd σ r) i) :
    act (Submodule.span ℂ {(adaptE g rd σ r L j₀ i v r' :
        Matrix ((adaptStretch g rd σ r L j₀).B → TowLb N (L + 1))
          ((adaptStretch g rd σ r L j₀).B → TowLb N (L + 1)) ℂ)})
      ((adaptStretch g rd σ r L j₀).circ.prefV (adaptCut g rd σ r L j₀ (2 * (2 * i + 2))) Φ
        ((adaptStretch g rd σ r L j₀).circ.visR o)) ≤
      sliceSub (splitRegs (AWQ g rd r) F2 j₀) (condSub fun τ =>
        τ (Sum.inl (Sum.inl q) : UQ (awCirc g rd r)) = (if r' l then 1 else 0) ∧
          τ (Sum.inr (some (.inr l)) : UQ (awCirc g rd r)) = 0) := by
  refine (act_mono le_rfl
    ((prefV_adaptStretch_le_zero rd hσ r L j₀ i hΦ o (l := .inr l) hθ).trans
      (congrArg _ (zeroSub_eq_condSub _)).le)).trans ?_
  unfold adaptE adaptN projOn
  refine act_span_idleOp_diagonal_le _ _ _ fun τ hd h0 => ⟨?_, h0⟩
  have hr : r' = stepRec (accirc g rd) (amag g rd) (Fac.depth r) (awLabTime g rd σ r) i
      (usedX (accirc g rd) (amag g rd) (Fac.depth r) (awLabTime g rd σ r) i) v
        (splitX (adaptX g rd σ r i) τ).1 := by
    by_contra hne
    exact hd (by simp [hne])
  have h1 : r' l = Decidable.decide (τ (Sum.inl (Sum.inl q) : UQ (awCirc g rd r)) = 1) :=
    (congrFun hr l).trans ((stepRec_of_meas _ _ _ hmem hθ _ _).trans
      (congrArg (fun t => Decidable.decide (t = 1)) (xval_splitX _ _ _ hqX τ)))
  rw [h1]
  generalize τ (Sum.inl (Sum.inl q) : UQ (awCirc g rd r)) = t
  revert t
  decide

omit [Nonempty κ] [Fintype R] [Fintype Out] [DecidableEq Out] in
/-- **A branch up to the step `i + 1` that the records do not show has no runs**, from the cut
before the step `i` of the composite (Gottesman, Section 15.8.3). Let every measured qubit of the
consumer be used before its measurement (Gottesman, Definition 10.1). With a good fault set and the
records `o`, insert at the cut before the step `i` the projection on the branch `r'` up to `i`, on
the branch of `o` before `i`; if `r'` is not the branch of `o` up to `i + 1`, the runs vanish. At a
measurement of the step `i` where they differ, the projection fixes the measured qubit, whose record
qubit is `0` at the cut; the `CNOT` onto the record qubit and its measurement, with only wait
locations without faults between, then show the value of the measured qubit, which is not the
record. -/
theorem cutV_adaptStretch_eq_bot (hσ : AWSched g σ) (r L : ℕ) (j₀ : Lam N L) (i : ℕ)
    (hused : ∀ x ∈ (accirc g rd).C.prog, ∀ q, x.2 = .meas q →
      q ∈ usedX (accirc g rd) (amag g rd) (Fac.depth r) (awLabTime g rd σ r)
        (awLabTime g rd σ r (.inr x.1)))
    {Φ : Finset (Fin ((adaptStretch g rd σ r L j₀).n + 2))} (hΦ : Φ ∈ adaptGood g rd σ r L j₀)
    (o : (adaptStretch g rd σ r L j₀).circ.Rec) {r' : (accirc g rd).C.L → Bool}
    (hr' : adaptCls g rd σ r L j₀ (i + 1) o ≠ r') :
    (adaptStretch g rd σ r L j₀).circ.cutV
        (adaptE g rd σ r L j₀ i (adaptCls g rd σ r L j₀ i o) r')
        (adaptCut g rd σ r L j₀ (2 * (2 * i + 2))) Φ ((adaptStretch g rd σ r L j₀).circ.visR o) =
      ⊥ := by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hr'
  by_cases hm : ∃ q, awLabTime g rd σ r (.inr l) = i ∧ (l, .meas q) ∈ (accirc g rd).C.prog
  swap
  · have h0 := adaptE_eq_zero rd r L j₀ i fun x hx => hl (by
      rw [← stepRec_eq_adaptCls rd r L j₀ i o hm x, hx])
    obtain ⟨m, hm⟩ := cutV_adaptStretch_le rd r L j₀ _ (2 * (2 * i + 2)) Φ o
      ((congrArg (fun S => act S _) (Submodule.span_singleton_eq_bot.2 h0)).trans
        (Submodule.map₂_bot_left _ _)).le
    exact eq_bot_iff.2 (hm.trans (act_bot _).le)
  obtain ⟨q, hθ, hmem⟩ := hm
  have hqX : q ∈ usedX (accirc g rd) (amag g rd) (Fac.depth r) (awLabTime g rd σ r) i :=
    hθ ▸ hused _ hmem q rfl
  have hmem' : ((.inr l, .meas (.inl q)) : (awCirc g rd r).C.L × Op (awCirc g rd r).C.Q) ∈
      (awCirc g rd r).C.prog := mem_consBlk (accirc g rd) (amag g rd) (Fac.depth r) hmem
  have hmz : ∃ j, (prog (awCirc g rd r) (leafSet (accirc g rd) (amag g rd) (Fac.depth r))).kind j =
      .measZ (.inr (some (.inr l))) :=
    exists_kind_measZ (awCirc g rd r) _ hmem' rfl
  obtain ⟨jcp, hcp, hct⟩ := exists_kind_cx (awCirc g rd r)
    (leafSet (accirc g rd) (amag g rd) (Fac.depth r)) (awLabTime g rd σ r) hmem'
  have hmt := progTime_of_kind_measZ (awCirc g rd r)
    (leafSet (accirc g rd) (amag g rd) (Fac.depth r)) (awLabTime g rd σ r) hmem' hmz.choose_spec
  have hba : adaptBits g rd σ r L j₀ o ((auProg g rd r).wpos (awordTime g rd σ r) hmz.choose) ≠
      if r' l then 1 else 0 := by
    rw [adaptCls_succ_of_meas rd r L j₀ i o hmem hθ hmz] at hl
    generalize adaptBits g rd σ r L j₀ o ((auProg g rd r).wpos (awordTime g rd σ r) hmz.choose) =
      b at hl ⊢
    generalize r' l = c at hl ⊢
    revert b c
    decide
  have hrr : 2 * resetT (awCirc g rd r) (awLabTime g rd σ r) (.inr (some (.inr l))) + 1 <
      2 * (2 * i + 2) := by
    change 2 * (2 * awLabTime g rd σ r (.inr l) + 1) + 1 < _
    omega
  have hrq : 2 * resetT (awCirc g rd r) (awLabTime g rd σ r) (.inl (.inl q)) + 1 <
      2 * (2 * i + 2) := by
    obtain ⟨x, hx, hxi, hqx⟩ := mem_usedX.1 hqX
    have hf := firstT_lt_of_mem (awLabTime g rd σ r) (awCirc g rd r).C.prog (.inl q)
      (mem_consBlk (accirc g rd) (amag g rd) (Fac.depth r) hx)
      (by rw [CSSTower.Op.supp_map]; exact List.mem_map_of_mem hqx) hxi
    change 2 * (2 * firstT _ _ _ + 1) + 1 < _
    omega
  obtain ⟨m, hm⟩ := cutV_adaptStretch_le rd r L j₀ _ (2 * (2 * i + 2)) Φ o
    (act_adaptE_prefV_le rd hσ r L j₀ i hΦ o _ r' hmem hθ hqX)
  exact eq_bot_iff.2 (hm.trans (act_ops_timeList_eq_bot rd hσ r L j₀ hΦ _
    (qq := Sum.inl (Sum.inl q)) (qr := Sum.inr (some (.inr l))) (a := if r' l then 1 else 0)
    Sum.inl_ne_inr hcp hmz.choose_spec (by rw [hct, hθ]) (by rw [hmt, hct]) hrq hrr hba m).le)

omit [Nonempty κ] [Fintype R] [Fintype Out] [DecidableEq Out] in
/-- **The runs with the projection on a branch at the cut vanish off the records that show it**
(Gottesman, Section 15.8.3): the support condition of one step of an adaptive word, for
`Kit.sum_abs_step_levSeq_sched`. -/
theorem eq_zero_of_mem_cutSpan_adaptE (hσ : AWSched g σ) (r L : ℕ) (j₀ : Lam N L) (i : ℕ)
    (hused : ∀ x ∈ (accirc g rd).C.prog, ∀ q, x.2 = .meas q →
      q ∈ usedX (accirc g rd) (amag g rd) (Fac.depth r) (awLabTime g rd σ r)
        (awLabTime g rd σ r (.inr x.1)))
    {Φ : Finset (Fin ((adaptStretch g rd σ r L j₀).n + 2))} (hΦ : Φ ∈ adaptGood g rd σ r L j₀)
    (v r' : (accirc g rd).C.L → Bool)
    {ξ : (adaptStretch g rd σ r L j₀).circ.Rec ×
      ((adaptStretch g rd σ r L j₀).B → TowLb N (L + 1)) → ℂ}
    (hξ : ξ ∈ (adaptStretch g rd σ r L j₀).circ.cutSpan (adaptE g rd σ r L j₀ i v r')
      (adaptCut g rd σ r L j₀ (2 * (2 * i + 2))) Φ)
    (y : (adaptStretch g rd σ r L j₀).circ.Rec ×
      ((adaptStretch g rd σ r L j₀).B → TowLb N (L + 1)))
    (hv : adaptCls g rd σ r L j₀ i y.1 = v) (hr' : adaptCls g rd σ r L j₀ (i + 1) y.1 ≠ r') :
    ξ y = 0 := by
  obtain ⟨o, w⟩ := y
  subst hv
  have h := (cutV_adaptStretch_eq_bot rd hσ r L j₀ i hused hΦ o hr').le
    ((ACircuit.mem_cutSpan _).1 hξ o)
  exact congrFun ((Submodule.mem_bot ℂ).1 h) w

end Programs

end StabKit

end HilbertMB
