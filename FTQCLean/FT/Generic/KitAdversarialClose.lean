/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.ViewClass
import FTQCLean.FT.Generic.KitIndependentClose
import FTQCLean.FT.Generic.Lemma157RegisterShare
import FTQCLean.FT.Threshold.NoisyCircuit

/-!
# Adversarial noise with a persistent environment as a coherent family

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Definitions 10.2, 10.3 and 14.1 and Section 15.8.2. Block-local CP noise chooses a fault path and
for it a completely positive map at every faulty location; the maps act on the blocks of their
location and on environments of the blocks that persist from one location to the next, and the
probability that all locations of a set `S` are faulty is at most `p ^ |S|`.

A realization on a fault path `F` is the reduced state of a state vector whose environment also
holds the labels of the Kraus operators, and its amplitudes are those of the fault runs on `F`. For
a mixture of realizations the environment also holds the choice `i` of the realization, with the
amplitude `√(w i)`. The vectors of different choices are orthogonal, so the fault paths that contain
`S` sum to a vector whose norm squared is the probability of these fault paths. This is a coherent
family of the rate `√p`: a bound on the outcome distribution for all coherent families of the rate
`√p` holds for block-local CP noise of the rate `p`.

## Main statements

* `Kit.ACircuit.sum_run_eq_state`: the state of a realization as a sum over the records and the
  labels of the Kraus operators.
* `Kit.ACircuit.CutClose.statDist_advNoise`: **block-local CP noise of the rate `p` from a bound for
  coherent families of the rate `√p`.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.2, 10.3, 14.1, Section 15.8.2, eqs. (15.33)-(15.38).
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

open HilbertStrip Compile QHam QCoh CoherentTower NonMarkovianModel

namespace Kit

/-! ### Blocks of an operator between two states of an environment -/

theorem block_refl_one {X E : Type} [DecidableEq X] [DecidableEq E] (e e' : E) :
    block (.refl (X × E)) 1 e e' = if e = e' then 1 else 0 := by
  ext q q'
  by_cases h : e = e' <;> simp [block, Matrix.one_apply, h]

theorem block_refl_kronecker {X E : Type} (e e' : E) (K : Matrix X X ℂ) (a : Matrix E E ℂ) :
    block (.refl (X × E)) (K ⊗ₖ a) e e' = a e e' • K := by
  ext q q'
  exact mul_comm _ _

namespace ACircuit

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {n : ℕ} {B M Out : Type}
  [Fintype B] [DecidableEq B] {C : ACircuit A n B M Out}

/-! ### The runs of a realization -/

section Run

variable {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F : Finset (Fin (n + 2))}
  (r : C.cm.ViewLocalRealization C.blk Eb F)

/-- The outcome reported by the Kraus operator `a` of a location in the memory `m`. -/
noncomputable def outA (i : Fin (n + 2)) (m : M) (a : r.I i) : A.O (C.prog.sh i) :=
  r.outc i (C.cm.gate i m) a

/-- **The operator of a location in a run** with the record `o` of the outcomes and the labels `κ`
of the Kraus operators: zero if the Kraus operator does not report the outcome of the record. -/
noncomputable def stepOp (o : C.Rec) (κ : ∀ i, r.I i) (i : Fin (n + 2)) :
    Matrix ((B → Lb) × (B → Eb)) ((B → Lb) × (B → Eb)) ℂ :=
  if outA r i (C.runMem o i) (κ i) = o i then
    r.op i (C.cm.gate i (C.runMem o i)) (κ i) else 0

/-- The product of the operators of the locations of a list, in time order. -/
noncomputable def runOp (l : List (Fin (n + 2))) (o : C.Rec) (κ : ∀ i, r.I i) :
    Matrix ((B → Lb) × (B → Eb)) ((B → Lb) × (B → Eb)) ℂ :=
  (l.map (stepOp r o κ)).reverse.prod

theorem runOp_append (l l' : List (Fin (n + 2))) (o : C.Rec) (κ : ∀ i, r.I i) :
    runOp r (l ++ l') o κ = runOp r l' o κ * runOp r l o κ := by
  rw [runOp, List.map_append, List.reverse_append, List.prod_append]
  rfl

theorem runOp_singleton (i : Fin (n + 2)) (o : C.Rec) (κ : ∀ i, r.I i) :
    runOp r [i] o κ = stepOp r o κ i := by
  simp [runOp]

theorem stepOp_congr {o o' : C.Rec} {κ κ' : ∀ i, r.I i} {i : Fin (n + 2)}
    (ho : ∀ j ≤ i, o j = o' j) (hκ : κ i = κ' i) : stepOp r o κ i = stepOp r o' κ' i := by
  have h1 : C.runMem o i = C.runMem o' i := C.runMem_congr fun j hj => ho j (le_of_lt hj)
  rw [stepOp, stepOp, h1, ho i le_rfl, hκ]

theorem runOp_congr {l : List (Fin (n + 2))} {o o' : C.Rec} {κ κ' : ∀ i, r.I i}
    (h : ∀ i ∈ l, (∀ j ≤ i, o j = o' j) ∧ κ i = κ' i) : runOp r l o κ = runOp r l o' κ' := by
  rw [runOp, runOp, List.map_congr_left fun i hi => stepOp_congr r (h i hi).1 (h i hi).2]

/-- **The operator of a location is one that the location may perform**, between any two states of
the environment. -/
theorem block_stepOp_mem (o : C.Rec) (κ : ∀ i, r.I i) (i : Fin (n + 2)) (e e' : B → Eb) :
    block (.refl _) (stepOp r o κ i) e e' ∈ (locSp (C.prog.sh i) (i ∈ F)
      (C.prog.sel i (C.runMem o i)) (C.visR o i)).map (liftA (C.prog.pos i)).toLinearMap := by
  rw [stepOp]
  split_ifs with h
  · by_cases hi : i ∈ F
    · exact (mem_locSp_map_iff_of_fault (C.prog.pos i) hi _ _ _).2
        ((r.loc_local i (C.runMem o i) (κ i)).isSupportedOn_slice e e')
    · obtain ⟨a, ha, -⟩ := r.ideal i hi (C.runMem o i)
      have h1 : r.op i (C.cm.gate i (C.runMem o i)) (κ i) =
          C.cm.gate i (C.runMem o i) (outA r i (C.runMem o i) (κ i)) ⊗ₖ a (κ i) :=
        ha (κ i)
      rw [h1, block_refl_kronecker]
      refine Submodule.smul_mem _ _ ⟨_, Submodule.subset_span (Or.inr
        ⟨outA r i (C.runMem o i) (κ i), congrArg (A.vis _) h, rfl⟩), rfl⟩
  · exact Submodule.zero_mem _

/-- **The operators of a run through a list of locations** are those of the fault runs on the fault
path of the realization, between any two states of the environment. -/
theorem block_runOp_mem (o : C.Rec) (κ : ∀ i, r.I i) (post : List (Fin (n + 2))) :
    ∀ l pre : List (Fin (n + 2)), pre ++ (l ++ post) = List.finRange (n + 2) → ∀ e e',
      block (.refl _) (runOp r l o κ) e e' ∈
        C.prog.data.ops (· ∈ F) (C.visR o) l (C.prog.data.memL (C.visR o) pre C.m0)
  | [], _, _, e, e' => by
    refine (LocData.ops_nil C.prog.data (· ∈ F) (C.visR o) _).ge ?_
    rw [runOp, List.map_nil, List.reverse_nil, List.prod_nil, block_refl_one]
    split_ifs
    · exact Submodule.one_le.1 le_rfl
    · exact Submodule.zero_mem _
  | i :: l, pre, hl, e, e' => by
    have h1 : C.prog.data.memL (C.visR o) pre C.m0 = C.runMem o i := by
      rw [eq_take_of_append (l := l ++ post) hl]
      rfl
    refine (LocData.ops_cons C.prog.data (· ∈ F) (C.visR o) i l _).ge ?_
    rw [← List.singleton_append, runOp_append, runOp_singleton, block_mul]
    refine Submodule.sum_mem _ fun e₁ _ => Submodule.mul_mem_mul ?_ ((congrArg (fun m =>
      block (.refl _) (stepOp r o κ i) e₁ e' ∈ (locSp (C.prog.sh i) (i ∈ F) (C.prog.sel i m)
        (C.visR o i)).map (liftA (C.prog.pos i)).toLinearMap) h1).mpr
          (block_stepOp_mem r o κ i e₁ e'))
    have h2 := block_runOp_mem o κ post l (pre ++ [i]) (by rw [List.append_assoc]; exact hl) e e₁
    exact (congrArg (fun m => block (.refl _) (runOp r l o κ) e e₁ ∈
      C.prog.data.ops (· ∈ F) (C.visR o) l m)
        (LocData.memL_append C.prog.data (C.visR o) pre [i] C.m0)).mp h2

/-- **A run with an operator `U` on the systems inserted before the location `k`.** -/
noncomputable def cutRun (k : ℕ) (U : Matrix (B → Lb) (B → Lb) ℂ) (o : C.Rec) (κ : ∀ i, r.I i) :
    Matrix ((B → Lb) × (B → Eb)) ((B → Lb) × (B → Eb)) ℂ :=
  runOp r ((List.finRange (n + 2)).drop k) o κ * (U ⊗ₖ 1) *
    runOp r ((List.finRange (n + 2)).take k) o κ

theorem block_cutRun_mem (k : ℕ) (U : Matrix (B → Lb) (B → Lb) ℂ) (o : C.Rec) (κ : ∀ i, r.I i)
    (e e' : B → Eb) : block (.refl _) (cutRun r k U o κ) e e' ∈
      C.prog.data.cutOps (· ∈ F ∪ C.startSet) (C.visR o) U ((List.finRange (n + 2)).take k)
        ((List.finRange (n + 2)).drop k) C.m0 := by
  have hl := List.take_append_drop k (List.finRange (n + 2))
  refine C.prog.data.cutOps_mono (F := (· ∈ F)) (fun _ h => mem_union_left _ h) _ _ _ _ _ ?_
  rw [cutRun, block_mul]
  refine Submodule.sum_mem _ fun e₁ _ => Submodule.mul_mem_mul ?_
    (block_runOp_mem r o κ ((List.finRange (n + 2)).drop k) _ [] hl e₁ e')
  rw [block_mul]
  refine Submodule.sum_mem _ fun e₂ _ => Submodule.mul_mem_mul
    (block_runOp_mem r o κ [] _ ((List.finRange (n + 2)).take k)
      (by rw [List.append_nil]; exact hl) e e₂) ?_
  rw [block_refl_kronecker]
  refine Submodule.smul_mem _ _ ?_
  have h := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self (R := ℂ) U)
    (C.prog.data.one_mem_jn (Lb := Lb) (· ∈ F) ((List.finRange (n + 2)).drop k))
  rwa [Matrix.mul_one] at h

/-! ### The states of a realization as sums over the runs -/

variable [Fintype M] [DecidableEq M]

/-- The outcome and the label of the Kraus operator at every location. -/
abbrev Hist : Type := ∀ i : Fin (n + 2), A.O (C.prog.sh i) × r.I i

/-- The outcomes. -/
abbrev Hist.rec {r : C.cm.ViewLocalRealization C.blk Eb F} (z : Hist r) : C.Rec := fun i => (z i).1

/-- The labels of the Kraus operators. -/
abbrev Hist.lab {r : C.cm.ViewLocalRealization C.blk Eb F} (z : Hist r) : ∀ i, r.I i :=
  fun i => (z i).2

/-- **One location**: the sum over the outcome and the label of a location is the step of the
realization. The entries of the later locations are fixed to those of `z₀`. -/
theorem sum_step (z₀ : Hist r) {j : ℕ} (hj : j < n + 2)
    (Q : Hist r → Matrix ((B → Lb) × (B → Eb)) ((B → Lb) × (B → Eb)) ℂ)
    (hQ : ∀ z v, Q (Function.update z ⟨j, hj⟩ v) = Q z) (m' : M) :
    ∑ z : Hist r with (∀ i, j + 1 ≤ i.val → z i = z₀ i) ∧ C.runMem z.rec (j + 1) = m',
      stepOp r z.rec z.lab ⟨j, hj⟩ * Q z * (stepOp r z.rec z.lab ⟨j, hj⟩)ᴴ =
        (r.loc ⟨j, hj⟩).step (fun m : M => ∑ z : Hist r with
          (∀ i, j ≤ i.val → z i = z₀ i) ∧ C.runMem z.rec j = m, Q z) m' := by
  classical
  set i₀ : Fin (n + 2) := ⟨j, hj⟩ with hi₀
  -- the operator selected after the first locations
  let K : M → r.I i₀ → Matrix ((B → Lb) × (B → Eb)) ((B → Lb) × (B → Eb)) ℂ :=
    fun m => r.op i₀ (C.cm.gate i₀ m)
  let P : Hist r → r.I i₀ → Matrix ((B → Lb) × (B → Eb)) ((B → Lb) × (B → Eb)) ℂ := fun z a =>
    if C.cm.upd i₀ (C.runMem z.rec j) (outA r i₀ (C.runMem z.rec j) a) = m' then
      K (C.runMem z.rec j) a * Q z * (K (C.runMem z.rec j) a)ᴴ else 0
  have hmem : ∀ (z : Hist r) v, C.runMem (Hist.rec (Function.update z i₀ v)) j =
      C.runMem z.rec j := fun z v => C.runMem_congr fun i hi =>
    congrArg Prod.fst (Function.update_of_ne (Fin.ne_of_val_ne (Nat.ne_of_lt hi)) _ _)
  -- the sum over the entry of the location and the other ones
  let G : A.O (C.prog.sh i₀) × r.I i₀ → Hist r →
      Matrix ((B → Lb) × (B → Eb)) ((B → Lb) × (B → Eb)) ℂ := fun v z =>
    if (∀ i, j + 1 ≤ i.val → z i = z₀ i) ∧ outA r i₀ (C.runMem z.rec j) v.2 = v.1 then P z v.2
    else 0
  have h1 : ∀ z : Hist r, (if (∀ i, j + 1 ≤ i.val → z i = z₀ i) ∧ C.runMem z.rec (j + 1) = m' then
      stepOp r z.rec z.lab i₀ * Q z * (stepOp r z.rec z.lab i₀)ᴴ else 0) =
        G (z i₀) (Function.update z i₀ (z₀ i₀)) := by
    intro z
    have h2 : (∀ i, j + 1 ≤ i.val → Function.update z i₀ (z₀ i₀) i = z₀ i) ↔
        ∀ i, j + 1 ≤ i.val → z i = z₀ i := forall₂_congr fun i hi => by
      have hne : i ≠ i₀ := Fin.ne_of_val_ne (Nat.ne_of_gt hi)
      rw [Function.update_of_ne hne]
    have h4 : C.runMem z.rec (j + 1) = C.cm.upd i₀ (C.runMem z.rec j) (z i₀).1 :=
      C.runMem_succ z.rec hj
    have h5 : stepOp r z.rec z.lab i₀ = if outA r i₀ (C.runMem z.rec j) (z i₀).2 = (z i₀).1 then
        K (C.runMem z.rec j) (z i₀).2 else 0 := by
      rw [stepOp]
    change _ = if _ ∧ outA r i₀ (C.runMem (Hist.rec (Function.update z i₀ (z₀ i₀))) j) (z i₀).2 =
        (z i₀).1 then
      (if C.cm.upd i₀ (C.runMem (Hist.rec (Function.update z i₀ (z₀ i₀))) j)
        (outA r i₀ (C.runMem (Hist.rec (Function.update z i₀ (z₀ i₀))) j) (z i₀).2) = m' then
        K (C.runMem (Hist.rec (Function.update z i₀ (z₀ i₀))) j) (z i₀).2 *
          Q (Function.update z i₀ (z₀ i₀)) *
            (K (C.runMem (Hist.rec (Function.update z i₀ (z₀ i₀))) j) (z i₀).2)ᴴ else 0) else 0
    rw [hmem, hQ, h4, h5]
    by_cases ha : ∀ i, j + 1 ≤ i.val → z i = z₀ i
    · by_cases hb : outA r i₀ (C.runMem z.rec j) (z i₀).2 = (z i₀).1
      · rw [ite_eq_left (show _ ∧ _ from ⟨h2.2 ha, hb⟩), ite_eq_left hb, hb]
        exact if_congr (and_iff_right ha) rfl rfl
      · rw [ite_eq_right hb, Matrix.zero_mul, Matrix.zero_mul, ite_self]
        exact (ite_eq_right fun h => hb h.2).symm
    · rw [ite_eq_right (fun h => ha h.1), ite_eq_right (fun h => ha (h2.1 h.1))]
  have h6 : ∀ z : Hist r, ∑ v, G v z =
      if ∀ i, j + 1 ≤ i.val → z i = z₀ i then ∑ a, P z a else 0 := by
    intro z
    rw [Fintype.sum_prod_type_right]
    by_cases ha : ∀ i, j + 1 ≤ i.val → z i = z₀ i
    · rw [ite_eq_left ha]
      refine sum_congr rfl fun a _ => ?_
      exact (sum_eq_single (outA r i₀ (C.runMem z.rec j) a)
        (fun b _ hb => ite_eq_right fun h => hb h.2.symm)
        fun h => absurd (mem_univ _) h).trans (ite_eq_left ⟨ha, rfl⟩)
    · rw [ite_eq_right ha]
      exact sum_eq_zero fun a _ => sum_eq_zero fun b _ => ite_eq_right fun h => ha h.1
  have h7 : ∀ z : Hist r, (z i₀ = z₀ i₀ ∧ ∀ i, j + 1 ≤ i.val → z i = z₀ i) ↔
      ∀ i, j ≤ i.val → z i = z₀ i := fun z => by
    refine ⟨fun h i hi => ?_, fun h => ⟨h i₀ le_rfl, fun i hi => h i (Nat.le_of_succ_le hi)⟩⟩
    rcases hi.eq_or_lt with h' | h'
    · obtain rfl : i₀ = i := Fin.ext h'
      exact h.1
    · exact h.2 i h'
  calc _ = ∑ z : Hist r, G (z i₀) (Function.update z i₀ (z₀ i₀)) := by
        rw [sum_filter]
        exact sum_congr rfl fun z _ => h1 z
    _ = ∑ z : Hist r with z i₀ = z₀ i₀, ∑ v, G v z :=
        (sum_update_blank (O := fun i => A.O (C.prog.sh i) × r.I i) i₀ (z₀ i₀) G).trans sum_comm
    _ = ∑ z : Hist r with ∀ i, j ≤ i.val → z i = z₀ i, ∑ a, P z a := by
        rw [sum_congr rfl fun z _ => h6 z, ← sum_filter, filter_filter]
        exact sum_congr (filter_congr fun z _ => h7 z) fun _ _ => rfl
    _ = ∑ m, ∑ z : Hist r with (∀ i, j ≤ i.val → z i = z₀ i) ∧ C.runMem z.rec j = m,
          ∑ a, P z a := by
        rw [← sum_fiberwise _ fun z : Hist r => C.runMem z.rec j]
        exact sum_congr rfl fun m _ => by rw [filter_filter]
    _ = _ := by
        refine sum_congr rfl fun m _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun a _ => ?_
        change _ = if C.cm.upd i₀ m (outA r i₀ m a) = m' then K m a * _ * (K m a)ᴴ else 0
        rw [Matrix.mul_sum, Matrix.sum_mul]
        split_ifs with h
        · refine sum_congr rfl fun z hz => ?_
          obtain rfl := (mem_filter.1 hz).2.2
          exact ite_eq_left h
        · refine sum_eq_zero fun z hz => ?_
          obtain rfl := (mem_filter.1 hz).2.2
          exact ite_eq_right h

omit [Fintype M] [DecidableEq M] in
/-- The first `j` locations do not see the entry of the location `j`. -/
theorem runOp_update {l : List (Fin (n + 2))} {j : ℕ} (hj : j < n + 2) (hl : ∀ i ∈ l, i.val < j)
    (z : Hist r) (v) : runOp r l (Hist.rec (Function.update z ⟨j, hj⟩ v))
      (Hist.lab (Function.update z ⟨j, hj⟩ v)) = runOp r l z.rec z.lab :=
  runOp_congr r fun i hi => ⟨fun _ hi' => congrArg Prod.fst (Function.update_of_ne
    (Fin.ne_of_val_ne (Nat.ne_of_lt (lt_of_le_of_lt hi' (hl i hi)))) _ _),
    congrArg Prod.snd (Function.update_of_ne (Fin.ne_of_val_ne (Nat.ne_of_lt (hl i hi))) _ _)⟩

/-- **The state of a realization after `j` locations** is the sum over the records of the outcomes
and the labels of the Kraus operators of these locations. -/
theorem sum_run_eq_state (z₀ : Hist r) : ∀ j ≤ n + 2, ∀ m : M,
    ∑ z : Hist r with (∀ i, j ≤ i.val → z i = z₀ i) ∧ C.runMem z.rec j = m,
      runOp r ((List.finRange (n + 2)).take j) z.rec z.lab * r.toRealization.initState *
        (runOp r ((List.finRange (n + 2)).take j) z.rec z.lab)ᴴ = r.toRealization.state j m
  | 0, _, m => by
    have h1 : r.toRealization.state 0 = Pi.single C.m0 r.toRealization.initState :=
      CKFam.step_one _
    have h2 : ∀ z : Hist r, runOp r ((List.finRange (n + 2)).take 0) z.rec z.lab *
        r.toRealization.initState * (runOp r ((List.finRange (n + 2)).take 0) z.rec z.lab)ᴴ =
          r.toRealization.initState := fun z => by
      rw [List.take_zero]
      change 1 * _ * (1 : Matrix _ _ ℂ)ᴴ = _
      rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    rw [sum_congr rfl fun z _ => h2 z, h1]
    by_cases hm : C.m0 = m
    · subst hm
      rw [Pi.single_eq_same, sum_eq_single_of_mem z₀ (mem_filter.2 ⟨mem_univ _, fun _ _ => rfl,
        rfl⟩) fun z hz hne => absurd (funext fun i => (mem_filter.1 hz).2.1 i (Nat.zero_le _)) hne]
    · rw [Pi.single_eq_of_ne (Ne.symm hm), filter_false_of_mem fun z _ h => hm h.2, sum_empty]
  | j + 1, hj, m => by
    have hl : r.toRealization.locN j = r.toRealization.loc ⟨j, hj⟩ := dite_eq_left hj
    let Q : Hist r → Matrix ((B → Lb) × (B → Eb)) ((B → Lb) × (B → Eb)) ℂ := fun z =>
      runOp r ((List.finRange (n + 2)).take j) z.rec z.lab * r.toRealization.initState *
        (runOp r ((List.finRange (n + 2)).take j) z.rec z.lab)ᴴ
    have h1 := sum_step r z₀ hj Q (fun z v => congrArg
      (fun N => N * r.toRealization.initState * Nᴴ)
        (runOp_update r hj (fun i hi => lt_of_mem_take_finRange hi) z v)) m
    have h2 : (fun m : M => ∑ z : Hist r with (∀ i, j ≤ i.val → z i = z₀ i) ∧
        C.runMem z.rec j = m, Q z) = r.toRealization.state j :=
      funext fun m => sum_run_eq_state z₀ j (Nat.le_of_succ_le hj) m
    have h3 : r.toRealization.state (j + 1) = (r.toRealization.loc ⟨j, hj⟩).step
        (r.toRealization.state j) := by
      rw [CMCircuit.Realization.state_succ, hl]
    refine Eq.trans (sum_congr rfl fun z _ => ?_) (h1.trans ((congrArg
      (fun ρ : M → Matrix ((B → Lb) × (B → Eb)) ((B → Lb) × (B → Eb)) ℂ =>
        (r.loc ⟨j, hj⟩).step ρ m) h2).trans (congrFun h3 m).symm))
    rw [take_succ_finRange hj, runOp_append, runOp_singleton, conjTranspose_mul]
    simp only [Q, Matrix.mul_assoc]

/-- **The runs with a unitary operator inserted preserve the trace.** -/
theorem sum_trace_cutRun (z₀ : Hist r) {k : ℕ} (hk : k ≤ n + 2) {U : Matrix (B → Lb) (B → Lb) ℂ}
    (hU : Uᴴ * U = 1) :
    ∑ z : Hist r, (cutRun r k U z.rec z.lab * r.toRealization.initState *
      (cutRun r k U z.rec z.lab)ᴴ).trace = 1 := by
  let Q : ℕ → Hist r → Matrix ((B → Lb) × (B → Eb)) ((B → Lb) × (B → Eb)) ℂ := fun j z =>
    (runOp r (((List.finRange (n + 2)).take j).drop k) z.rec z.lab * (U ⊗ₖ 1) *
      runOp r ((List.finRange (n + 2)).take k) z.rec z.lab) * r.toRealization.initState *
        (runOp r (((List.finRange (n + 2)).take j).drop k) z.rec z.lab * (U ⊗ₖ 1) *
          runOp r ((List.finRange (n + 2)).take k) z.rec z.lab)ᴴ
  have key : ∀ d, k + d ≤ n + 2 → ∑ m, (∑ z : Hist r with (∀ i, k + d ≤ i.val → z i = z₀ i) ∧
      C.runMem z.rec (k + d) = m, Q (k + d) z).trace = 1 := by
    intro d
    induction d with
    | zero =>
      intro _
      have h1 : ∀ z : Hist r, Q (k + 0) z = (U ⊗ₖ (1 : Matrix (B → Eb) (B → Eb) ℂ)) *
          (runOp r ((List.finRange (n + 2)).take k) z.rec z.lab * r.toRealization.initState *
            (runOp r ((List.finRange (n + 2)).take k) z.rec z.lab)ᴴ) *
              (U ⊗ₖ (1 : Matrix (B → Eb) (B → Eb) ℂ))ᴴ := fun z => by
        have h2 : ((List.finRange (n + 2)).take (k + 0)).drop k = [] :=
          List.drop_eq_nil_of_le (List.length_take_le _ _)
        change (runOp r (((List.finRange (n + 2)).take (k + 0)).drop k) z.rec z.lab * _ * _) * _ *
          (runOp r (((List.finRange (n + 2)).take (k + 0)).drop k) z.rec z.lab * _ * _)ᴴ = _
        rw [h2]
        change (1 * _ * _) * _ * (1 * _ * _)ᴴ = _
        rw [Matrix.one_mul, conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      have h3 : (U ⊗ₖ (1 : Matrix (B → Eb) (B → Eb) ℂ))ᴴ * (U ⊗ₖ 1) = 1 := by
        rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, hU, Matrix.one_mul,
          one_kronecker_one]
      refine Eq.trans (sum_congr rfl fun m _ => ?_) (r.toRealization.sum_trace_state k)
      refine Eq.trans ?_ (congrArg Matrix.trace (sum_run_eq_state r z₀ k hk m))
      rw [sum_congr rfl fun z _ => h1 z, ← Matrix.sum_mul, ← Matrix.mul_sum, trace_mul_cycle, h3,
        Matrix.one_mul]
      rfl
    | succ d ih =>
      intro hd
      have hj : k + d < n + 2 := hd
      refine Eq.trans (sum_congr rfl fun m _ => congrArg Matrix.trace ?_)
        ((CKFam.sum_trace_step (F := r.loc ⟨k + d, hj⟩) (r.toRealization.loc_tp ⟨k + d, hj⟩)
          fun m : M => ∑ z : Hist r with (∀ i, k + d ≤ i.val → z i = z₀ i) ∧
            C.runMem z.rec (k + d) = m, Q (k + d) z).trans (ih hj.le))
      refine Eq.trans (sum_congr rfl fun z _ => ?_)
        (sum_step r z₀ hj (Q (k + d)) (fun z v => congrArg₂
          (fun N N' => (N * (U ⊗ₖ 1) * N') * r.toRealization.initState * (N * (U ⊗ₖ 1) * N')ᴴ)
            (runOp_update r hj (fun i hi => lt_of_mem_take_finRange (List.mem_of_mem_drop hi)) z v)
            (runOp_update r hj (fun i hi => (lt_of_mem_take_finRange hi).trans_le
              (Nat.le_add_right k d)) z v)) m)
      have h1 : ((List.finRange (n + 2)).take (k + (d + 1))).drop k =
          ((List.finRange (n + 2)).take (k + d)).drop k ++ [⟨k + d, hj⟩] := by
        rw [← Nat.add_assoc, take_succ_finRange hj, List.drop_append_of_le_length]
        rw [List.length_take, List.length_finRange, min_eq_left hj.le]
        exact Nat.le_add_right k d
      change (runOp r (((List.finRange (n + 2)).take (k + (d + 1))).drop k) _ _ * _ * _) * _ *
        (runOp r (((List.finRange (n + 2)).take (k + (d + 1))).drop k) _ _ * _ * _)ᴴ =
          stepOp r z.rec z.lab ⟨k + d, hj⟩ * (runOp r _ _ _ * _ * _ * _ * _) * _
      rw [h1, runOp_append, runOp_singleton]
      simp only [conjTranspose_mul, Matrix.mul_assoc]
  have h1 := key (n + 2 - k) (by omega)
  rw [Nat.add_sub_cancel' hk, ← trace_sum] at h1
  rw [← trace_sum]
  refine Eq.trans (congrArg Matrix.trace ?_) h1
  have h2 : ∀ m, (univ.filter fun z : Hist r => (∀ i : Fin (n + 2), n + 2 ≤ i.val → z i = z₀ i) ∧
      C.runMem z.rec (n + 2) = m) = univ.filter fun z : Hist r => C.runMem z.rec (n + 2) = m :=
    fun m => filter_congr fun z _ => and_iff_right fun i hi => absurd i.isLt (not_lt.2 hi)
  simp only [h2]
  rw [sum_fiberwise]
  refine sum_congr rfl fun z _ => ?_
  have h3 : (List.finRange (n + 2)).take (n + 2) = List.finRange (n + 2) :=
    List.take_of_length_le (List.length_finRange).le
  change _ = (runOp r (((List.finRange (n + 2)).take (n + 2)).drop k) _ _ * _ * _) * _ *
    (runOp r (((List.finRange (n + 2)).take (n + 2)).drop k) _ _ * _ * _)ᴴ
  rw [h3]
  rfl

/-! ### The amplitudes of a realization -/

omit [Fintype M] [DecidableEq M] in
/-- The state of the environment has a square root. -/
theorem exists_envRoot : ∃ (d : ℕ) (a : Matrix (B → Eb) (Fin d) ℂ), a * aᴴ = r.env := by
  obtain ⟨d, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp r.env_psd
  refine ⟨d, Matrix.of fun e i => v i e, ?_⟩
  rw [hv]
  ext e e'
  rw [Matrix.sum_apply, Matrix.mul_apply]
  rfl

/-- The dimension of a purification of the environment. -/
noncomputable def envDim : ℕ := (exists_envRoot r).choose

/-- A square root of the state of the environment. -/
noncomputable def envRoot : Matrix (B → Eb) (Fin (envDim r)) ℂ :=
  (exists_envRoot r).choose_spec.choose

/-- A square root of the initial state of the systems and the environment. -/
noncomputable def inRoot : Matrix ((B → Lb) × (B → Eb)) (Fin (envDim r)) ℂ :=
  Matrix.of fun w c => C.input w.1 * envRoot r w.2 c

theorem inRoot_mul : inRoot r * (inRoot r)ᴴ = r.toRealization.initState := by
  ext w w'
  have h1 := congrFun₂ (exists_envRoot r).choose_spec.choose_spec w.2 w'.2
  change _ = C.input w.1 * star (C.input w'.1) * r.env w.2 w'.2
  rw [← h1, Matrix.mul_apply, Matrix.mul_apply, mul_sum]
  refine sum_congr rfl fun c _ => ?_
  change C.input w.1 * envRoot r w.2 c * star (C.input w'.1 * envRoot r w'.2 c) =
    C.input w.1 * star (C.input w'.1) * (envRoot r w.2 c * star (envRoot r w'.2 c))
  rw [star_mul']
  ring

/-- The labels of the Kraus operators, the final state of the environment and the state of the
system that purifies its initial state. -/
abbrev Junk : Type := (∀ i, r.I i) × (B → Eb) × Fin (envDim r)

/-- **The amplitude of a run** with the operator `U` before the location `k`, for the record `o`,
the final basis state `q` of the systems and `x` of the rest. -/
noncomputable def amp (k : ℕ) (U : Matrix (B → Lb) (B → Lb) ℂ) (o : C.Rec) (q : B → Lb)
    (x : Junk r) : ℂ :=
  (cutRun r k U o x.1 * inRoot r) (q, x.2.1) x.2.2

omit [Fintype M] [DecidableEq M] in
theorem amp_add (k : ℕ) (U U' : Matrix (B → Lb) (B → Lb) ℂ) (o : C.Rec) (q : B → Lb)
    (x : Junk r) : amp r k (U + U') o q x = amp r k U o q x + amp r k U' o q x := by
  rw [amp, cutRun, add_kronecker, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
  rfl

omit [Fintype M] [DecidableEq M] in
theorem amp_smul (k : ℕ) (c : ℂ) (U : Matrix (B → Lb) (B → Lb) ℂ) (o : C.Rec) (q : B → Lb)
    (x : Junk r) : amp r k (c • U) o q x = c * amp r k U o q x := by
  rw [amp, cutRun, smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
  rfl

omit [Fintype M] [DecidableEq M] in
/-- **The amplitudes of a realization on `F` are those of the fault runs on `F`.** -/
theorem amp_mem_cutV (k : ℕ) (U : Matrix (B → Lb) (B → Lb) ℂ) (o : C.Rec) (x : Junk r) :
    (fun q => amp r k U o q x) ∈ C.cutV U k F (C.visR o) := by
  have h1 : (fun q => amp r k U o q x) = ∑ e, block (.refl _) (cutRun r k U o x.1) x.2.1 e *ᵥ
      fun q => inRoot r (q, e) x.2.2 := by
    funext q
    rw [Finset.sum_apply]
    exact Fintype.sum_prod_type_right _
  rw [h1]
  exact Submodule.sum_mem _ fun e _ => mem_act (block_cutRun_mem r k U o x.1 x.2.1 e)
    Submodule.mem_top

theorem mul_conjTranspose_diag_re {X Y : Type} [Fintype Y] (N : Matrix X Y ℂ) (x : X) :
    ((N * Nᴴ) x x).re = ∑ y, ‖N x y‖ ^ 2 := by
  rw [Matrix.mul_apply, Complex.re_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [conjTranspose_apply, RCLike.star_def, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

/-- The state after a run. -/
theorem run_diag_re (N : Matrix ((B → Lb) × (B → Eb)) ((B → Lb) × (B → Eb)) ℂ)
    (w : (B → Lb) × (B → Eb)) : ((N * r.toRealization.initState * Nᴴ) w w).re =
      ∑ c, ‖(N * inRoot r) w c‖ ^ 2 := by
  rw [← mul_conjTranspose_diag_re, conjTranspose_mul, ← inRoot_mul]
  simp only [Matrix.mul_assoc]

omit [Fintype M] [DecidableEq M] in
/-- A sum over the histories is a sum over the records and the labels. -/
theorem sum_hist {γ : Type*} [AddCommMonoid γ] (f : C.Rec → (∀ i, r.I i) → γ) :
    ∑ z : Hist r, f z.rec z.lab = ∑ o, ∑ κ, f o κ := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow _ _ _) _ _ fun _ => rfl

omit [Fintype M] [DecidableEq M] in
/-- A history of a realization. -/
theorem nonempty_hist : Nonempty (Hist r) := by
  obtain ⟨b⟩ := C.nonempty_rec
  have : Nonempty (B → Lb) := (HamModel.nonempty_conf C).map Prod.snd
  have : Nonempty (B → Eb) := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact zero_ne_one ((Matrix.trace_eq_zero_of_isEmpty r.env).symm.trans r.env_trace)
  refine ⟨fun i => (b i, Classical.choice ?_)⟩
  by_contra h
  rw [not_nonempty_iff] at h
  have h1 := r.tp i C.m0
  rw [univ_eq_empty, sum_empty] at h1
  exact zero_ne_one h1

omit [Fintype M] [DecidableEq M] in
/-- **The amplitudes are those of a normalized vector.** -/
theorem sum_normSq_amp [Finite M] {k : ℕ} (hk : k ≤ n + 2) {U : Matrix (B → Lb) (B → Lb) ℂ}
    (hU : Uᴴ * U = 1) : ∑ o, ∑ q, ∑ x, ‖amp r k U o q x‖ ^ 2 = 1 := by
  classical
  have := Fintype.ofFinite M
  obtain ⟨z₀⟩ := nonempty_hist r
  have h1 := congrArg Complex.re (sum_trace_cutRun r z₀ hk hU)
  rw [Complex.re_sum, Complex.one_re] at h1
  refine Eq.trans (sum_congr rfl fun o _ => ?_) ((sum_hist r fun o κ => (cutRun r k U o κ *
    r.toRealization.initState * (cutRun r k U o κ)ᴴ).trace.re).symm.trans h1)
  calc ∑ q, ∑ x : Junk r, ‖amp r k U o q x‖ ^ 2 =
        ∑ q, ∑ κ, ∑ y : (B → Eb) × Fin (envDim r), ‖amp r k U o q (κ, y)‖ ^ 2 :=
        sum_congr rfl fun q _ => Fintype.sum_prod_type _
    _ = ∑ κ, ∑ q, ∑ y : (B → Eb) × Fin (envDim r), ‖amp r k U o q (κ, y)‖ ^ 2 := sum_comm
    _ = _ := sum_congr rfl fun κ _ => ?_
  refine Eq.trans (Eq.trans (sum_congr rfl fun q _ => ?_) (Fintype.sum_prod_type fun w =>
    ((cutRun r k U o κ * r.toRealization.initState * (cutRun r k U o κ)ᴴ) w w).re).symm)
      (Complex.re_sum _ _).symm
  exact (Fintype.sum_prod_type _).trans
    (sum_congr rfl fun e _ => (run_diag_re r (cutRun r k U o κ) (q, e)).symm)

/-- **The outcome distribution of a realization** from its amplitudes. -/
theorem out_eq_sum_amp [DecidableEq Out] (k : ℕ) (x : Out) : r.toViewRealization.out x =
    ∑ p : C.Rec × (B → Lb) with C.readR p = x, ∑ y, ‖amp r k 1 p.1 p.2 y‖ ^ 2 := by
  obtain ⟨z₀⟩ := nonempty_hist r
  have h1 : ∀ o κ, cutRun r k 1 o κ = runOp r (List.finRange (n + 2)) o κ := fun o κ => by
    rw [cutRun, one_kronecker_one, Matrix.mul_one, ← runOp_append, List.take_append_drop]
  have h2 : ∀ (m : M) (w : (B → Lb) × (B → Eb)), (r.toRealization.state (n + 2) m w w).re =
      ∑ z : Hist r with C.runMem z.rec (n + 2) = m,
        ∑ c, ‖(cutRun r k 1 z.rec z.lab * inRoot r) w c‖ ^ 2 := fun m w => by
    rw [← sum_run_eq_state r z₀ (n + 2) le_rfl m, Matrix.sum_apply, Complex.re_sum]
    refine sum_congr (filter_congr fun z _ => and_iff_right fun i hi =>
      absurd i.isLt (not_lt.2 hi)) fun z _ => ?_
    rw [List.take_of_length_le (List.length_finRange).le, ← h1]
    exact run_diag_re r _ w
  have h3 : ∀ o : C.Rec, C.runMem o (n + 2) =
      C.prog.data.memL (C.visR o) (List.finRange (n + 2)) C.m0 := fun o => by
    rw [runMem, List.take_of_length_le (List.length_finRange).le]
  symm
  calc _ = ∑ o : C.Rec, ∑ q, if C.read (C.runMem o (n + 2)) (A.rdL ∘ q) = x then
          ∑ y, ‖amp r k 1 o q y‖ ^ 2 else 0 := by
        rw [sum_filter, Fintype.sum_prod_type]
        refine sum_congr rfl fun o _ => sum_congr rfl fun q _ => ?_
        rw [h3]
        rfl
    _ = ∑ o : C.Rec, ∑ κ, ∑ q, if C.read (C.runMem o (n + 2)) (A.rdL ∘ q) = x then
          ∑ e, ∑ c, ‖(cutRun r k 1 o κ * inRoot r) (q, e) c‖ ^ 2 else 0 := by
        refine sum_congr rfl fun o _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun q _ => ?_
        split_ifs
        · rw [Fintype.sum_prod_type]
          exact sum_congr rfl fun κ _ => Fintype.sum_prod_type _
        · exact sum_const_zero.symm
    _ = ∑ z : Hist r, ∑ q, if C.read (C.runMem z.rec (n + 2)) (A.rdL ∘ q) = x then
          ∑ e, ∑ c, ‖(cutRun r k 1 z.rec z.lab * inRoot r) (q, e) c‖ ^ 2 else 0 :=
        (sum_hist r fun o κ => ∑ q, if C.read (C.runMem o (n + 2)) (A.rdL ∘ q) = x then
          ∑ e, ∑ c, ‖(cutRun r k 1 o κ * inRoot r) (q, e) c‖ ^ 2 else 0).symm
    _ = ∑ m, ∑ z : Hist r with C.runMem z.rec (n + 2) = m, ∑ q,
          if C.read m (A.rdL ∘ q) = x then
            ∑ e, ∑ c, ‖(cutRun r k 1 z.rec z.lab * inRoot r) (q, e) c‖ ^ 2 else 0 := by
        rw [← sum_fiberwise univ fun z : Hist r => C.runMem z.rec (n + 2)]
        refine sum_congr rfl fun m _ => sum_congr rfl fun z hz => ?_
        rw [(mem_filter.1 hz).2]
    _ = ∑ m, ∑ q with C.read m (A.rdL ∘ q) = x,
          ∑ e, (r.toRealization.state (n + 2) m (q, e) (q, e)).re := by
        refine sum_congr rfl fun m _ => ?_
        rw [sum_comm, sum_filter]
        refine sum_congr rfl fun q _ => ?_
        split_ifs
        · rw [sum_comm]
          exact sum_congr rfl fun e _ => (h2 m (q, e)).symm
        · exact sum_const_zero
    _ = r.toViewRealization.out x := rfl

end Run

/-! ### The coherent family of a mixture -/

section Mix

variable {I : Type} [Fintype I] [DecidableEq I]
  {path : I → Finset (Fin (n + 2))} (w : I → ℝ) (R : ∀ i, C.cm.AnyViewRealization C.blk (path i))

/-- The basis states of the environment of a mixture: the choice of the realization and the basis
states of its environment. -/
abbrev MixJunk : Type := Σ i, Junk (R i).real

/-- **The vector of the realizations in `s`**, with the operator `U` before the location `k`: the
realization `i` has the amplitude `√(w i)`, and different realizations are orthogonal. -/
noncomputable def mixV (s : Finset I) (k : ℕ) (U : Matrix (B → Lb) (B → Lb) ℂ) :
    StateSp (C.Rec × (B → Lb)) (EuclideanSpace ℂ (MixJunk R)) :=
  WithLp.toLp 2 fun p => WithLp.toLp 2 fun j =>
    if j.1 ∈ s then (√(w j.1) : ℂ) * amp (R j.1).real k U p.1 p.2 j.2 else 0

theorem mixV_apply (s : Finset I) (k : ℕ) (U : Matrix (B → Lb) (B → Lb) ℂ)
    (p : C.Rec × (B → Lb)) (j : MixJunk R) : mixV w R s k U p j =
      if j.1 ∈ s then (√(w j.1) : ℂ) * amp (R j.1).real k U p.1 p.2 j.2 else 0 := rfl

/-- **The vectors as linear maps of the inserted operator**, for the realizations with the fault
path `Φ`. -/
noncomputable def mixW (k : ℕ) (Φ : Finset (Fin (n + 2))) : Matrix (B → Lb) (B → Lb) ℂ →ₗ[ℂ]
    ℂ →L[ℂ] StateSp (C.Rec × (B → Lb)) (EuclideanSpace ℂ (MixJunk R)) where
  toFun U := ContinuousLinearMap.toSpanSingleton ℂ (mixV w R {i | path i = Φ} k U)
  map_add' U U' := by
    rw [← ContinuousLinearMap.toSpanSingleton_add]
    refine congrArg _ ?_
    ext p j
    rw [PiLp.add_apply, PiLp.add_apply, mixV_apply, mixV_apply, mixV_apply, amp_add]
    split_ifs
    · exact mul_add _ _ _
    · exact (add_zero 0).symm
  map_smul' c U := by
    rw [RingHom.id_apply, ← ContinuousLinearMap.toSpanSingleton_smul]
    refine congrArg _ ?_
    ext p j
    rw [PiLp.smul_apply, PiLp.smul_apply, mixV_apply, mixV_apply, amp_smul, smul_eq_mul]
    split_ifs
    · exact mul_left_comm _ _ _
    · exact (mul_zero c).symm

theorem sum_mixW (k : ℕ) (U : Matrix (B → Lb) (B → Lb) ℂ) (S : Finset (Fin (n + 2))) :
    ∑ Φ with S ⊆ Φ, mixW w R k Φ U =
      ContinuousLinearMap.toSpanSingleton ℂ (mixV w R {i | S ⊆ path i} k U) := by
  refine ContinuousLinearMap.ext_ring ?_
  rw [_root_.sum_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  have h1 : ∀ Φ, mixW w R k Φ U 1 = mixV w R {i | path i = Φ} k U := fun Φ => one_smul ℂ _
  rw [sum_congr rfl fun Φ _ => h1 Φ]
  ext p j
  rw [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [mixV_apply, mem_filter_univ]
  rw [sum_ite_eq]
  exact if_congr (mem_filter_univ _) rfl rfl

theorem mixV_mem_tensSp (k : ℕ) (Φ : Finset (Fin (n + 2))) (U : Matrix (B → Lb) (B → Lb) ℂ) :
    mixV w R {i | path i = Φ} k U ∈
      tensSp (EuclideanSpace ℂ (MixJunk R)) (C.cutSpan U k Φ) := by
  classical
  let ξ : MixJunk R → C.Rec × (B → Lb) → ℂ := fun j p =>
    if path j.1 = Φ then (√(w j.1) : ℂ) * amp (R j.1).real k U p.1 p.2 j.2 else 0
  have h1 : mixV w R {i | path i = Φ} k U = ∑ j, tensV (ξ j) (EuclideanSpace.single j (1 : ℂ)) := by
    ext p j
    rw [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_sum, Finset.sum_apply, mixV_apply]
    simp only [tensV_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero, mem_filter_univ, ξ]
    rw [sum_ite_eq univ j, ite_eq_left (mem_univ j)]
  rw [h1]
  refine Submodule.sum_mem _ fun j _ => tensV_mem_tensSp (fun o => ?_) _
  by_cases hj : path j.1 = Φ
  · have h2 : (fun q => ξ j (o, q)) =
        (√(w j.1) : ℂ) • fun q => amp (R j.1).real k U o q j.2 :=
      funext fun q => ite_eq_left hj
    rw [h2, ← hj]
    exact Submodule.smul_mem _ _ (amp_mem_cutV _ k U o j.2)
  · have h2 : (fun q => ξ j (o, q)) = 0 := funext fun q => ite_eq_right hj
    rw [h2]
    exact Submodule.zero_mem _

variable {w} (hw : ∀ i, 0 ≤ w i)

include hw in
theorem norm_sq_mixV_apply (s : Finset I) (k : ℕ) (U : Matrix (B → Lb) (B → Lb) ℂ)
    (p : C.Rec × (B → Lb)) : ‖mixV w R s k U p‖ ^ 2 =
      ∑ i ∈ s, w i * ∑ x, ‖amp (R i).real k U p.1 p.2 x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sigma, ← sum_subset (subset_univ s)
    (fun i _ hi => sum_eq_zero fun x _ => by
      rw [mixV_apply, ite_eq_right hi, norm_zero, zero_pow two_ne_zero])]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mixV_apply, ite_eq_left hi, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (hw i)]

include hw in
/-- **The norm squared of the vector of the realizations in `s`** is their probability. -/
theorem norm_sq_mixV [Finite M] (s : Finset I) {k : ℕ} (hk : k ≤ n + 2)
    {U : Matrix (B → Lb) (B → Lb) ℂ} (hU : Uᴴ * U = 1) : ‖mixV w R s k U‖ ^ 2 = ∑ i ∈ s, w i := by
  rw [PiLp.norm_sq_eq_of_L2, sum_congr rfl fun p _ => norm_sq_mixV_apply R hw s k U p, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum, Fintype.sum_prod_type]
  exact (congrArg (w i * ·) (sum_normSq_amp (R i).real hk hU)).trans (mul_one _)

include hw in
/-- **A mixture of realizations is a coherent family** of the rate `√p`, if the fault paths that
contain a set `S` have the probability at most `p ^ |S|`. -/
theorem isCutFamily_mixW [Finite M] (h1 : ∑ i, w i = 1) {p : ℝ} (hp : 0 ≤ p)
    (hS : ∀ S : Finset (Fin (n + 2)), ∑ i with S ⊆ path i, w i ≤ p ^ S.card) {k : ℕ}
    (hk : k ≤ n + 2) : C.IsCutFamily k (mixW w R k) √p := by
  refine ⟨fun U Φ h => ?_, fun U hU S => ?_, fun U hU h => ?_⟩
  · exact Submodule.smul_mem _ h (mixV_mem_tensSp w R k Φ U)
  · rw [sum_mixW, ContinuousLinearMap.norm_toSpanSingleton, prod_const]
    refine le_of_sq_le_sq ?_ (pow_nonneg (Real.sqrt_nonneg p) _)
    rw [norm_sq_mixV R hw _ hk hU, ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hp]
    exact hS S
  · have h2 := sum_mixW w R k U ∅
    rw [filter_true_of_mem fun Φ _ => empty_subset Φ] at h2
    rw [h2, ContinuousLinearMap.toSpanSingleton_apply, norm_smul]
    have h3 : ‖mixV w R {i | ∅ ⊆ path i} k U‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_mixV R hw _ hk hU, one_pow,
        filter_true_of_mem fun i _ => empty_subset _, h1]
    rw [h3, mul_one]

variable [Fintype M] [DecidableEq M] [DecidableEq Out]

include hw in
/-- **The outcome distribution of the coherent family** is that of the mixture. -/
theorem outDistQ_mixW (k : ℕ) (x : Out) : outDistQ C.readR ((∑ Φ, mixW w R k Φ 1) 1) x =
    ∑ i, w i * (R i).real.toViewRealization.out x := by
  have h2 := sum_mixW w R k 1 ∅
  rw [filter_true_of_mem fun Φ _ => empty_subset Φ, filter_true_of_mem fun i _ =>
    empty_subset (path i)] at h2
  rw [h2, ContinuousLinearMap.toSpanSingleton_apply, one_smul, outDistQ,
    sum_congr rfl fun p _ => norm_sq_mixV_apply R hw univ k 1 p, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum, out_eq_sum_amp (R i).real k x]

end Mix

/-! ### The outcome distribution under block-local CP noise -/

/-- **Block-local CP noise with persistent environments** (Gottesman, Definitions 10.2, 10.3, 14.1
and Section 15.8.2): if every coherent family of the rate `√p` that allows an operator before the
location `k` is within `ε` of `τ`, then for every adversarial local stochastic noise of the rate
`p` on the circuit, the outcome distribution is within `ε` of `τ`. The faults act on the blocks of
their location and on environments of these blocks that persist through the computation, and they
may depend on the gate selected by the classical control. -/
theorem CutClose.statDist_advNoise [Fintype M] [DecidableEq M] [Fintype Out] [DecidableEq Out]
    {k : ℕ} {p ε : ℝ} {τ : Out → ℝ} (h : CutClose.{0} C k √p τ ε) (hk : k ≤ n + 2) {I : Type}
    [Fintype I] (ν : AdvNoise (C.cm.noisyViewAny C.blk) I) (hν : ∀ l, ν.rate l ≤ p) :
    statDist ν.out τ ≤ ε := by
  classical
  have hp : 0 ≤ p := (ν.rate_nonneg 0).trans (hν 0)
  obtain ⟨R, hR⟩ : ∃ R : ∀ i, C.cm.AnyViewRealization C.blk (ν.path i),
      ν.out = fun x => ∑ i, ν.w i * (R i).real.toViewRealization.out x := ⟨ν.real, rfl⟩
  have h1 := h _ _ _ (isCutFamily_mixW (R := R) ν.w_nonneg ν.w_sum hp (fun S =>
    (ν.sum_superset_le S).trans ((prod_le_prod₀ (fun l _ => ν.rate_nonneg l) fun l _ => hν l).trans
      (prod_const p).le)) hk) (1 : ℂ) norm_one
  have h2 : outDistQ C.readR ((∑ Φ, mixW ν.w R k Φ 1) 1) = ν.out :=
    (funext fun x => outDistQ_mixW (R := R) ν.w_nonneg k x).trans hR.symm
  rwa [h2] at h1

end ACircuit

end Kit

end HilbertMB
