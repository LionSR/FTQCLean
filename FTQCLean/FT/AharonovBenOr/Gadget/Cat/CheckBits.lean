/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.Preparation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-!
# Check bits and the dit equality test

The schedule and instrument that compare two dits, and counterexamples for private votes and flags
on the check bits.
-/

section

open Matrix ManyBody QuantumCircuit

/-!
## Addressed SUM gates for nondestructive dit comparisons

The candidate and the verifier registers have disjoint site types. For each
addressed pair of candidate sites, inverse SUM from the first site and SUM
from the second write their difference into that pair's own verifier.
-/

section

open FTQCLean.ReversibleArithmetic

namespace FTQCLean.AharonovBenOr.Cat.Equality

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

variable (p : ℕ) [Fact p.Prime]

abbrev Site (I K : Type) := I ⊕ K

abbrev System (I K : Type) (p : ℕ) : Site I K → Type := fun _ => ZMod p

abbrev Packet (I K : Type) (p : ℕ) := Config (System I K p)

abbrev Addresses (I K : Type) := K → I × I

abbrev Candidate (I : Type) (p : ℕ) := I → ZMod p

abbrev Record (K : Type) (p : ℕ) := K → ZMod p

def pack (x : Candidate I p) (r : Record K p) : Packet I K p := fun
  | .inl i => x i
  | .inr k => r k

def split : Candidate I p × Record K p ≃ Packet I K p where
  toFun a := pack p a.1 a.2
  invFun y := (fun i => y (.inl i), fun k => y (.inr k))
  left_inv _ := rfl
  right_inv y := by funext s; cases s <;> rfl

def diff (edges : Addresses I K) (x : Candidate I p) : Record K p :=
  fun k => x (edges k).2 - x (edges k).1

def control (edges : Addresses I K) (b : K × Bool) : Site I K :=
  .inl (if b.2 then (edges b.1).2 else (edges b.1).1)

def target (b : K × Bool) : Site I K := .inr b.1

omit [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K] in
theorem control_ne_target (edges : Addresses I K) (b : K × Bool) :
    control edges b ≠ target b := by simp [control, target]

abbrev pair (edges : Addresses I K) (b : K × Bool) : Finset (Site I K) :=
  {control edges b, target b}

abbrev geometry (edges : Addresses I K) : Geometry (Site I K) where
  Cell := K × Bool
  cell := pair edges
  cost _ := 1

private def cAt (edges : Addresses I K) (b : K × Bool) : ↥(pair edges b) :=
  ⟨control edges b, by simp⟩

private def tAt (edges : Addresses I K) (b : K × Bool) : ↥(pair edges b) :=
  ⟨target b, by simp⟩

omit [Fintype I] [Fintype K] in
private theorem cAt_ne_tAt (edges : Addresses I K) (b : K × Bool) :
    cAt edges b ≠ tAt edges b := by
  intro h
  exact control_ne_target edges b (congrArg Subtype.val h)

def addEquiv (edges : Addresses I K) (b : K × Bool) : Equiv.Perm (Packet I K p) :=
  QuditClifford.sumEquiv (control edges b) (target b) (control_ne_target edges b)

noncomputable def addGate (edges : Addresses I K) (b : K × Bool) :
    UnitaryCircuit (geometry edges) (System I K p) :=
  UnitaryCircuit.gate b
    (QuditClifford.sumGateMatrix (cAt edges b) (tAt edges b) (cAt_ne_tAt edges b))
    (QuditClifford.sumGateMatrix_mem_unitaryGroup _ _ _)

omit [Fintype I] [Fintype K] in
private theorem local_sum_iff (edges : Addresses I K) (b : K × Bool) (y x : Packet I K p) :
    ((∀ j ∉ pair edges b, y j = x j) ∧
      (fun j : ↥(pair edges b) => y j.val) =
        QuditClifford.sumEquiv (cAt edges b) (tAt edges b) (cAt_ne_tAt edges b)
          (fun j => x j.val)) ↔ y = addEquiv p edges b x := by
  constructor
  · rintro ⟨hout, hin⟩
    funext j
    by_cases hj : j ∈ pair edges b
    · rcases Finset.mem_insert.mp hj with hc | ht
      · subst j
        simpa [addEquiv, QuditClifford.sumEquiv, cAt, tAt, control_ne_target] using
          congrFun hin (cAt edges b)
      · have h := Finset.mem_singleton.mp ht
        subst j
        simpa [addEquiv, QuditClifford.sumEquiv, cAt, tAt] using congrFun hin (tAt edges b)
    · have ht : j ≠ target b := fun eq => hj (by simp [eq])
      exact (hout j hj).trans (Function.update_of_ne ht _ _).symm
  · rintro rfl
    constructor
    · intro j hj
      exact Function.update_of_ne (fun he => hj (by simp [he])) _ _
    · funext ⟨j, hj⟩
      simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;>
        simp [addEquiv, QuditClifford.sumEquiv, cAt, tAt, control_ne_target]

theorem addGate_op (edges : Addresses I K) (b : K × Bool) :
    (addGate p edges b).op = forwardMatrix (addEquiv p edges b) := by
  rw [addGate, UnitaryCircuit.op_gate]
  ext y x
  rw [place_apply, QuditClifford.sumGateMatrix, Qudit.permMatrix_apply]
  have hf : forwardMatrix (addEquiv p edges b) y x =
      if y = addEquiv p edges b x then 1 else 0 := by
    simp [forwardMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.symm_apply_eq]
  rw [hf]
  change (if (∀ j ∉ pair edges b, y j = x j) then
      (if (fun j : ↥(pair edges b) => y j.val) =
        QuditClifford.sumEquiv (cAt edges b) (tAt edges b) (cAt_ne_tAt edges b)
          (fun j => x j.val) then 1 else 0) else 0) =
      (if y = addEquiv p edges b x then 1 else 0)
  by_cases h : ∀ j ∉ pair edges b, y j = x j
  · rw [ite_eq_left h]
    apply ite_congr _ (fun _ => rfl) (fun _ => rfl)
    exact propext ⟨fun he => (local_sum_iff p edges b y x).mp ⟨h, he⟩,
      fun he => ((local_sum_iff p edges b y x).mpr he).2⟩
  · exact (ite_eq_right h).trans
      (ite_eq_right (fun he => h ((local_sum_iff p edges b y x).mpr he).1)).symm

private theorem subGate_op (edges : Addresses I K) (b : K × Bool) :
    (addGate p edges b).adjoint.op = forwardMatrix (addEquiv p edges b).symm := by
  rw [UnitaryCircuit.op_adjoint, addGate_op]
  rw [forwardMatrix, Matrix.conjTranspose_permMatrix]
  rfl

/-- Subtract the first candidate dit and add the second, into the same
verifier. The order parameter lists the actual addressed comparisons. -/
noncomputable def core (edges : Addresses I K) :
    List K → UnitaryCircuit (geometry edges) (System I K p)
  | [] => UnitaryCircuit.id _ _
  | k :: ks => (((addGate p edges (k, false)).adjoint).comp
      (addGate p edges (k, true))).comp (core edges ks)

def before (edges : Addresses I K) (A : Finset K) (y : Packet I K p) : Packet I K p :=
  pack p (fun i => y (.inl i))
    (fun k => y (.inr k) - if k ∈ A then diff p edges (fun i => y (.inl i)) k else 0)

omit [Fintype I] [Fintype K] in
private theorem before_insert (edges : Addresses I K) (A : Finset K) (k : K) (hk : k ∉ A)
    (y : Packet I K p) :
    addEquiv p edges (k, false) ((addEquiv p edges (k, true)).symm (before p edges A y)) =
      before p edges (insert k A) y := by
  funext s
  cases s with
  | inl i =>
    simp [addEquiv, QuditClifford.sumEquiv, target, before, pack]
  | inr j =>
    by_cases hj : j = k
    · subst j
      simp [addEquiv, QuditClifford.sumEquiv, control, target, before, pack, diff, hk]
      ring
    · simp [addEquiv, QuditClifford.sumEquiv, target, before, pack, hj]

/-- Evaluation of the actual addressed sequence, on an arbitrary input
whose verifier registers may already be populated. -/
theorem core_mulVec (edges : Addresses I K) (ks : List K) (hn : ks.Nodup)
    (ψ : Packet I K p → ℂ) :
    (core p edges ks).op *ᵥ ψ = fun y => ψ (before p edges ks.toFinset y) := by
  induction ks generalizing ψ with
  | nil =>
    rw [core, UnitaryCircuit.op_id, Matrix.one_mulVec]
    funext y
    congr 1
    funext s
    cases s <;> simp [before, pack]
  | cons k ks ih =>
    rw [core, UnitaryCircuit.op_comp, ← Matrix.mulVec_mulVec, ih (List.nodup_cons.mp hn).2,
      UnitaryCircuit.op_comp, ← Matrix.mulVec_mulVec, addGate_op, subGate_op,
      forwardMatrix_mulVec, forwardMatrix_mulVec]
    funext y
    rw [List.toFinset_cons]
    change ψ (addEquiv p edges (k, false)
      ((addEquiv p edges (k, true)).symm (before p edges ks.toFinset y))) = _
    rw [before_insert p edges ks.toFinset k (by simpa using (List.nodup_cons.mp hn).1)]

end FTQCLean.AharonovBenOr.Cat.Equality

end

/-!
## Native preparation and readout of the dit comparison registers

The input and output ports keep the candidate in its original computational
basis. Preparation and readout occur only on the addressed verifier
registers. The complete raw report selects a diagonal candidate projector.
-/

section

open scoped Kronecker

namespace FTQCLean.AharonovBenOr.Cat.Equality

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

variable (p : ℕ) [Fact p.Prime]

abbrev Ports (I K : Type) (p : ℕ) : Site I K → Type
  | .inl _ => ZMod p
  | .inr _ => PUnit

instance (s : Site I K) : Fintype (Ports I K p s) := by
  cases s
  · exact inferInstanceAs (Fintype (ZMod p))
  · exact inferInstanceAs (Fintype PUnit)

instance (s : Site I K) : DecidableEq (Ports I K p s) := by
  cases s
  · exact inferInstanceAs (DecidableEq (ZMod p))
  · exact inferInstanceAs (DecidableEq PUnit)

def port (x : Candidate I p) : Config (Ports I K p) := fun
  | .inl i => x i
  | .inr _ => PUnit.unit

private abbrev freshAt (s : Site I K) : KrausFamily (Ports I K p s) (System I K p s) :=
  match s with
  | .inl _ => KrausFamily.single (1 : Matrix (ZMod p) (ZMod p) ℂ)
  | .inr _ => KrausFamily.prepare (0 : ZMod p)

private abbrev readAt (s : Site I K) : KrausFamily (System I K p s) (Ports I K p s) :=
  match s with
  | .inl _ => KrausFamily.single (1 : Matrix (ZMod p) (ZMod p) ℂ)
  | .inr _ => KrausFamily.discard (ZMod p)

abbrev freshLayer (edges : Addresses I K) :
    Layer (geometry edges) KrausGate (Ports I K p) (System I K p) :=
  Layer.ofOnsite (freshAt p)

abbrev readLayer (edges : Addresses I K) :
    Layer (geometry edges) KrausGate (System I K p) (Ports I K p) :=
  Layer.ofOnsite (readAt p)

def readValue {edges : Addresses I K} (q : (readLayer p edges).Index) : Record K p :=
  fun k => q.2 ⟨.inr k, by simp [Layer.ofOnsite]⟩

omit [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] [Fact p.Prime] in
private theorem pack_inj (x y : Candidate I p) (r s : Record K p) :
    pack p x r = pack p y s ↔ x = y ∧ r = s := by
  change (split p) (x,r) = (split p) (y,s) ↔ _
  rw [(split p).injective.eq_iff, Prod.mk.injEq]

theorem freshLayer_kraus {edges : Addresses I K} (q : (freshLayer p edges).Index)
    (z : Packet I K p) (x : Candidate I p) :
    (freshLayer p edges).kraus KrausGate.ev q z (port p x) =
      if z = pack p x 0 then 1 else 0 := by
  obtain ⟨⟨y,r⟩, rfl⟩ := (split p).surjective z
  rw [Layer.kraus_ofOnsite, piKronecker_apply, Fintype.prod_sum_type]
  change (∏ i, (1 : Matrix (ZMod p) (ZMod p) ℂ) (y i) (x i)) *
    (∏ k, (Matrix.single (0 : ZMod p) PUnit.unit (1 : ℂ)) (r k) PUnit.unit) =
      if pack p y r = pack p x 0 then 1 else 0
  simp only [Matrix.single_apply, and_true, Matrix.one_apply, Fintype.prod_boole,
    ← funext_iff, pack_inj]
  by_cases h : y = x
  · simp only [h, ite_true, true_and, one_mul]
    change (if (0 : Record K p) = r then (1 : ℂ) else 0) = if r = 0 then 1 else 0
    exact ite_congr (propext eq_comm) (fun _ => rfl) (fun _ => rfl)
  · simp [h]

theorem readLayer_kraus {edges : Addresses I K} (q : (readLayer p edges).Index)
    (y : Candidate I p) (z : Packet I K p) :
    (readLayer p edges).kraus KrausGate.ev q (port p y) z =
      if z = pack p y (readValue p q) then 1 else 0 := by
  obtain ⟨⟨x,r⟩, rfl⟩ := (split p).surjective z
  rw [Layer.kraus_ofOnsite, piKronecker_apply, Fintype.prod_sum_type]
  change (∏ i, (1 : Matrix (ZMod p) (ZMod p) ℂ) (y i) (x i)) *
    (∏ k, (Matrix.single PUnit.unit (readValue p q k) (1 : ℂ)) PUnit.unit (r k)) =
      if pack p x r = pack p y (readValue p q) then 1 else 0
  simp only [Matrix.single_apply, true_and, Matrix.one_apply, Fintype.prod_boole,
    ← funext_iff, pack_inj]
  by_cases h : x = y
  · subst x
    simp [eq_comm]
  · have hy : y ≠ x := fun he => h he.symm
    simp [h, hy]

noncomputable abbrev openProbe (edges : Addresses I K) (ks : List K) :
    Circuit (geometry edges) KrausGate (Ports I K p) (System I K p) :=
  (Circuit.ofLayer (freshLayer p edges)).comp (core p edges ks).toCircuit

noncomputable abbrev schedule (edges : Addresses I K) (ks : List K) :
    Circuit (geometry edges) KrausGate (Ports I K p) (Ports I K p) :=
  (openProbe p edges ks).comp (Circuit.ofLayer (readLayer p edges))

noncomputable def outcome (edges : Addresses I K) (ks : List K)
    (q : (schedule p edges ks).Index) : Record K p :=
  readValue p (((openProbe p edges ks).compIndexEquiv (Circuit.ofLayer (readLayer p edges)) q).2.1)

/-- Choose the branch for a full, unnormalized verifier record. -/
noncomputable def selected (edges : Addresses I K) (ks : List K) (r : Record K p) :
    (schedule p edges ks).Index := by
  let b : (freshLayer p edges).Index :=
    ⟨fun c => (Finset.notMem_empty _ c.property).elim, fun ⟨s, _⟩ => by cases s <;> exact ()⟩
  let o : (readLayer p edges).Index :=
    ⟨fun c => (Finset.notMem_empty _ c.property).elim, fun ⟨s, _⟩ => by
      cases s with
      | inl _ => exact ()
      | inr k => exact r k⟩
  let e := (Circuit.ofLayer (freshLayer p edges)).compIndexEquiv (core p edges ks).toCircuit
  let first := e.symm ⟨⟨b, ()⟩, default⟩
  exact ((openProbe p edges ks).compIndexEquiv (Circuit.ofLayer (readLayer p edges))).symm
    ⟨first, ⟨o, ()⟩⟩

omit [Fintype I] [Fintype K] in
private theorem freshIndex_eq {edges : Addresses I K} (q q' : (freshLayer p edges).Index) :
    q = q' := by
  apply Prod.ext
  · funext c
    exact (Finset.notMem_empty _ c.property).elim
  · funext ⟨s, _⟩
    cases s <;> exact Subsingleton.elim (α := Unit) _ _

omit [Fintype I] [Fintype K] in
private theorem readValue_inj {edges : Addresses I K} (q q' : (readLayer p edges).Index)
    (h : readValue p q = readValue p q') : q = q' := by
  apply Prod.ext
  · funext c
    exact (Finset.notMem_empty _ c.property).elim
  · funext ⟨s, _⟩
    cases s with
    | inl i => exact Subsingleton.elim (α := Unit) _ _
    | inr k => exact congrFun h k

/-- Distinct complete records label distinct physical branches. -/
noncomputable def outcomeEquiv (edges : Addresses I K) (ks : List K) :
    (schedule p edges ks).Index ≃ Record K p where
  toFun := outcome p edges ks
  invFun := selected p edges ks
  right_inv r := by
    simp only [outcome, selected, Equiv.apply_symm_apply]
    rfl
  left_inv q := by
    have hr : outcome p edges ks (selected p edges ks (outcome p edges ks q)) =
        outcome p edges ks q := by
      simp only [outcome, selected, Equiv.apply_symm_apply]
      rfl
    have hopen (a b : (openProbe p edges ks).Index) : a = b := by
      let e := (Circuit.ofLayer (freshLayer p edges)).compIndexEquiv (core p edges ks).toCircuit
      apply e.injective
      apply Prod.ext
      · have h (a b : (Circuit.ofLayer (freshLayer p edges)).Index) : a = b := by
          rcases a with ⟨a, u⟩
          rcases b with ⟨b, v⟩
          cases u
          cases v
          rw [freshIndex_eq p a b]
        exact h _ _
      · exact Subsingleton.elim _ _
    have hread (a b : (Circuit.ofLayer (readLayer p edges)).Index)
        (h : readValue p a.1 = readValue p b.1) : a = b := by
      rcases a with ⟨a, u⟩
      rcases b with ⟨b, v⟩
      cases u
      cases v
      rw [readValue_inj p a b h]
    apply ((openProbe p edges ks).compIndexEquiv (Circuit.ofLayer (readLayer p edges))).injective
    exact Prod.ext (hopen _ _) (hread _ _ hr)

private theorem core_kraus (edges : Addresses I K) (ks : List K)
    (q : (core p edges ks).toCircuit.Index) :
    (core p edges ks).toCircuit.kraus KrausGate.ev q = (core p edges ks).op := by
  have hp : (core p edges ks).phase = 1 := by
    clear q
    induction ks with
    | nil => rfl
    | cons k ks ih =>
      simp [core, addGate, UnitaryCircuit.comp, UnitaryCircuit.adjoint, UnitaryCircuit.gate,
        UnitaryCircuit.ofLayer, ih]
  rw [UnitaryCircuit.kraus_eq_smul_op, hp, star_one, one_smul]

private theorem openProbe_kraus (edges : Addresses I K) (ks : List K)
    (q : (openProbe p edges ks).Index) (y : Packet I K p) (x : Candidate I p) :
    (openProbe p edges ks).kraus KrausGate.ev q y (port p x) =
      (core p edges ks).op y (pack p x 0) := by
  rw [Circuit.kraus_comp, core_kraus, Matrix.mul_apply]
  simp only [Circuit.kraus_ofLayer, freshLayer_kraus, mul_ite, mul_zero, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- A physical branch expressed on the unchanged candidate basis. -/
noncomputable def physicalBranch (edges : Addresses I K) (ks : List K)
    (q : (schedule p edges ks).Index) : Matrix (Candidate I p) (Candidate I p) ℂ :=
  fun y x => (schedule p edges ks).kraus KrausGate.ev q (port p y) (port p x)

private theorem physicalBranch_on_record (edges : Addresses I K) (ks : List K)
    (q : (schedule p edges ks).Index) (y x : Candidate I p) :
    physicalBranch p edges ks q y x =
      (core p edges ks).op (pack p y (outcome p edges ks q)) (pack p x 0) := by
  unfold physicalBranch
  rw [Circuit.kraus_comp, Matrix.mul_apply]
  simp only [Circuit.kraus_ofLayer, readLayer_kraus, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, openProbe_kraus, outcome]

/-- Projection onto the candidate words with exactly the reported
differences. -/
noncomputable def branch (edges : Addresses I K) (r : Record K p) :
    Matrix (Candidate I p) (Candidate I p) ℂ :=
  Matrix.diagonal fun x => if diff p edges x = r then 1 else 0

theorem physicalBranch_eq (edges : Addresses I K) (ks : List K) (hn : ks.Nodup)
    (hall : ∀ k, k ∈ ks) (q : (schedule p edges ks).Index) :
    physicalBranch p edges ks q = branch p edges (outcome p edges ks q) := by
  ext y x
  rw [physicalBranch_on_record]
  let r := outcome p edges ks q
  have h := congrFun (core_mulVec p edges ks hn
    (Pi.single (pack p x 0) (1 : ℂ))) (pack p y r)
  rw [mulVec_single_one] at h
  change (core p edges ks).op (pack p y r) (pack p x 0) = _ at h
  rw [h, branch, diagonal_apply]
  have hp : before p edges ks.toFinset (pack p y r) = pack p y (r - diff p edges y) := by
    funext s
    cases s with
    | inl i => rfl
    | inr k => simp [before, pack, hall]
  rw [hp, Pi.single_apply]
  simp only [pack_inj, sub_eq_zero]
  by_cases he : y = x
  · subst x
    simp [r, eq_comm]
  · simp [he]

theorem selectedBranch_eq (edges : Addresses I K) (ks : List K) (hn : ks.Nodup)
    (hall : ∀ k, k ∈ ks) (r : Record K p) :
    physicalBranch p edges ks (selected p edges ks r) = branch p edges r := by
  rw [physicalBranch_eq p edges ks hn hall]
  exact congrArg (branch p edges) ((outcomeEquiv p edges ks).apply_symm_apply r)

end FTQCLean.AharonovBenOr.Cat.Equality

end

end

namespace FTQCLean.AharonovBenOr.CatLocalCheckCopies.Paper

open SplitX

variable {n m : ℕ}

/-!
## An exact cut at any copy of an odd edge

The order distinguishes earlier from later copies of the shared edge.
After this cut no even edge is visited again.
-/

structure Split (j : Fin m) (k : Fin n) where
  pre : List (Cell n m)
  post : List (Cell n m)
  eqn : order n m = pre ++ (j, k) :: post
  before : ∀ i, (i, k) ∈ pre → i < j
  after : ∀ i, (i, k) ∈ post → j < i
  odd : ∀ c ∈ post, c.2.val % 2 ≠ 0

theorem split_exists (j : Fin m) (k : Fin n) (hk : k.val % 2 ≠ 0) : Nonempty (Split j k) := by
  let ev := (List.finRange n).filter fun e => e.val % 2 == 0
  let od := (List.finRange n).filter fun e => !(e.val % 2 == 0)
  have he : k ∈ od := by simp [od, hk]
  obtain ⟨p, q, ho⟩ := List.append_of_mem he
  obtain ⟨u, v, hj⟩ := List.append_of_mem (List.mem_finRange j)
  have ho' : edges n = (ev ++ p) ++ k :: q := by
    change ev ++ od = _
    rw [ho, List.append_assoc]
  have hn := (edges_perm n).nodup_iff.mpr (List.nodup_finRange n)
  rw [ho', List.nodup_append, List.nodup_cons] at hn
  have hr := List.pairwise_lt_finRange m
  rw [hj, List.pairwise_append, List.pairwise_cons] at hr
  let block (e : Fin n) := (List.finRange m).map (·, e)
  refine ⟨⟨(ev ++ p).flatMap block ++ u.map (·, k),
    v.map (·, k) ++ q.flatMap block, ?_, ?_, ?_, ?_⟩⟩
  · change (edges n).flatMap block = _
    rw [ho', List.flatMap_append, List.flatMap_cons, show block k =
      u.map (·, k) ++ (j, k) :: v.map (·, k) by simp [block, hj]]
    simp [List.append_assoc]
  · intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hi
      obtain ⟨_, _, h⟩ := List.mem_map.mp hx
      exact False.elim (hn.2.2 _ he _ (List.mem_cons_self ..) (congrArg Prod.snd h))
    · obtain ⟨a, ha, heq⟩ := List.mem_map.mp hi
      have hi' : a = i := congrArg Prod.fst heq
      exact hi' ▸ hr.2.2 _ ha j (List.mem_cons_self ..)
  · intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨a, ha, heq⟩ := List.mem_map.mp hi
      have hi' : a = i := congrArg Prod.fst heq
      exact hi' ▸ hr.2.1.1 _ ha
    · obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hi
      obtain ⟨_, _, h⟩ := List.mem_map.mp hx
      have he' : e = k := congrArg Prod.snd h
      exact False.elim (hn.2.1.1 (he' ▸ he))
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc
      exact hk
    · obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hc
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      have hm : e ∈ od := ho.symm ▸ List.mem_append_right p (List.mem_cons_of_mem k he)
      simpa using (List.mem_filter.mp hm).2

namespace Split

variable {j : Fin m} {k : Fin n}

theorem pre_ne (s : Split j k) (c : Cell n m) (hc : c ∈ s.pre) : c ≠ (j, k) := by
  rintro rfl
  exact lt_irrefl j (s.before j hc)

theorem post_ne (s : Split j k) (c : Cell n m) (hc : c ∈ s.post) : c ≠ (j, k) := by
  rintro rfl
  exact lt_irrefl j (s.after j hc)

theorem observe (s : Split j k) (x y : Site n → Bool) (d : Hardware n m)
    (h : ∀ c, c ≠ (j, k) → ∀ a, d (.inr (c, a)) = zero)
    (ha : ∀ t : Bank n m, t.cat = x →
      (sample d t (j, k)).cat = y ∧ (sample d t (j, k)).tape (j, k) = true) :
    (scan d x).cat = y ∧ ∀ c : Cell n m, (scan d x).tape c =
      if c ∈ s.post then compareTarget (y c.2.castSucc) (y c.2.succ) false
      else if c = (j, k) then true
      else compareTarget (x c.2.castSucc) (x c.2.succ) false := by
  let z : Bank n m := ⟨x, fun _ => false⟩
  let t := s.pre.foldl (sample d) z
  let u := sample d t (j, k)
  have hb := quiet_block (d := d) z s.pre (fun c hc => h c (s.pre_ne c hc))
  have hm := ha t hb.1
  have he := quiet_block (d := d) u s.post (fun c hc => h c (s.post_ne c hc))
  have hex : scan d x = s.post.foldl (sample d) u := by
    unfold scan
    rw [s.eqn, List.foldl_append, List.foldl_cons]
  rw [hex]
  refine ⟨he.1.trans hm.1, fun c => ?_⟩
  have hcat : u.cat = y := hm.1
  rw [he.2, hcat]
  by_cases hp : c ∈ s.post
  · simp [hp]
  rw [ite_eq_right hp, ite_eq_right hp]
  by_cases hc : c = (j, k)
  · rw [ite_eq_left hc, hc]
    exact hm.2
  have hm' := mem_order c
  rw [s.eqn, List.mem_append, List.mem_cons] at hm'
  have hpre := hm'.resolve_right (not_or.mpr ⟨hc, hp⟩)
  have hut : u.tape c = t.tape c := by simp [u, sample, hc]
  rw [hut, ite_eq_right hc]
  exact (hb.2 c).trans (ite_eq_left hpre)

end Split

/-!
## Negative controls for edge-major verification

One early X can hide a moving wall in an arbitrary input. In the actual
factory that input itself needs a preparation fault. A different example
below starts from the clean fanout and separates *private* check bits.
Neither example concerns the polynomial verifier of the SIAM version.
-/

section

open Finset

def flip (j : Fin m) (k : Fin n) (a : Pin) : Hardware n m :=
  packet {Sum.inr ((j, k), a)} (fun _ => ⟨true, false, false⟩)

theorem flip_elsewhere (j : Fin m) (k : Fin n) (a : Pin) (c : Cell n m)
    (hc : c ≠ (j, k)) (q : Pin) : flip j k a (.inr (c, q)) = zero := by
  simp [flip, packet, hc]

theorem flip_check (j : Fin m) (k : Fin n) (a : Pin)
    (hb : a ≠ .blank) (hc : a ≠ .conjunct) (x : Site n → Bool) (i : Fin m) :
    flag (flip j k a) x i = true ↔ ∀ e, (scan (flip j k a) x).tape (i, e) = true := by
  refine quiet_conjunction _ _ ?_ (fun _ => ?_) (fun _ => ?_) <;>
    simp [flip, packet, Ne.symm hb, Ne.symm hc]

def wall (n t : ℕ) (i : Site n) : Bool := decide (t ≤ i.val)

theorem wall_edge (t : ℕ) (e : Fin n) (h : e.val + 1 ≠ t) :
    compareTarget (wall n t e.castSucc) (wall n t e.succ) false = true := by
  simp only [compareTarget_eq, Bool.false_xor, beq_iff_eq, wall, Fin.val_castSucc, Fin.val_succ]
  exact decide_eq_decide.mpr (by omega)

theorem wait_flips (j : Fin m) (k : Fin n) (s : Bank n m)
    (h : s.cat = wall n (k.val + 1)) :
    (sample (flip j k .leftWait) s (j, k)).cat = wall n k.val ∧
      (sample (flip j k .leftWait) s (j, k)).tape (j, k) = true := by
  have hl : s.cat k.castSucc = false := by simp [h, wall]
  have hr : s.cat k.succ = true := by simp [h, wall]
  simp only [sample, hl, hr, ite_true]
  suffices (fun i => (decide (i = k.castSucc) || (decide (i = k.succ) || s.cat i))) =
      wall n k.val by
    simpa [gates, flip, packet, zero, NativeX.eval, translate, positive, invertLeft,
      invertRight, toffoliTarget] using this
  funext i
  by_cases hi : i = k.castSucc
  · subst i
    simp [wall]
  have hn : i.val ≠ k.val := fun h' => hi (Fin.ext h')
  by_cases he : i = k.succ
  · subst i
    simp [wall]
  simp only [hi, he, decide_false, Bool.false_or, h, wall]
  exact decide_eq_decide.mpr (by omega)

/-- A single pre-comparison wait on lane zero and the left endpoint
moves a wall at odd edge k onto the previously sampled even edge. -/
theorem moving_wall [NeZero m] (k : Fin n) (hk : k.val % 2 ≠ 0) :
    let d := flip (0 : Fin m) k .leftWait
    let x := wall n (k.val + 1)
    (scan d x).cat = wall n k.val ∧ ∀ j, flag d x j = true := by
  obtain ⟨s⟩ := split_exists (0 : Fin m) k hk
  let d := flip (0 : Fin m) k .leftWait
  let x := wall n (k.val + 1)
  have ho := s.observe x (wall n k.val) d (flip_elsewhere _ _ _) (wait_flips _ _)
  refine ⟨ho.1, fun j => (flip_check _ _ _ (by decide) (by decide) _ _).mpr (fun e => ?_)⟩
  rw [ho.2]
  split
  · rename_i hp
    have he : e.val % 2 ≠ 0 := s.odd _ hp
    exact wall_edge _ e (by omega)
  · split
    · rfl
    · rename_i hp hc
      have hne : e ≠ k := by
        rintro rfl
        have hm := mem_order (j, e)
        rw [s.eqn, List.mem_append, List.mem_cons] at hm
        have hpre := hm.resolve_right (not_or.mpr ⟨hc, hp⟩)
        exact (Nat.not_lt_zero _) (s.before j hpre)
      exact wall_edge _ e (by omega)

/-- Counting the two constant subintervals is enough to lower bound
distance from *either* constant, without choosing a decoding convention. -/
theorem distance_lower_bound (k : Fin n) (hs : 2 * k.val + 1 ≤ n) (x : Site n → Bool)
    (b : Bool) (hl : ∀ i, i.val < k.val → x i = b)
    (hr : ∀ i, k.val < i.val → x i = !b)
    (D : Finset (Site n)) (z : Bool) (hz : ∀ i ∉ D, x i = z) : k.val ≤ D.card := by
  let f (i : Fin k.val) : Site n :=
    if b = z then ⟨k.val + 1 + i.val, by omega⟩ else ⟨i.val, by omega⟩
  have hf (i : Fin k.val) : f i ∈ D := by
    by_contra ha
    have he := hz (f i) ha
    by_cases h : b = z
    · rw [hr (f i) (by simp [f, h]; omega)] at he
      simp [h] at he
    · exact h ((hl (f i) (by simp [f, h])).symm.trans he)
  have hinj : Function.Injective f := by
    intro i j h
    apply Fin.ext
    by_cases hb : b = z <;> simpa [f, hb] using congrArg Fin.val h
  have hcard := card_le_card_of_injOn (s := (univ : Finset (Fin k.val)))
    (t := D) f (fun i _ => hf i) hinj.injOn
  simpa using hcard

/-- All m flags pass but the final control distance is at least h−1,
for every even h ≥ 4, with 2h controls. The input is external here. -/
theorem flags_insufficient (m h : ℕ) [NeZero m] (hh : 4 ≤ h) (he : h % 2 = 0) :
    let k : Fin (2 * h - 1) := ⟨h - 1, by omega⟩
    let d := flip (0 : Fin m) k .leftWait
    (∀ j, flag d (wall _ h) j = true) ∧
    ∀ (D : Finset (Site (2 * h - 1))) z, (∀ i ∉ D, (scan d (wall _ h)).cat i = z) →
      h - 1 ≤ D.card := by
  intro k d
  have hk : k.val + 1 = h := by simp [k]; omega
  have ho : (scan d (wall _ h)).cat = wall _ k.val ∧ ∀ j, flag d (wall _ h) j = true := by
    have hv := moving_wall (m := m) k (by omega)
    simp only [hk] at hv
    exact hv
  refine ⟨ho.2, fun D z hz => ?_⟩
  rw [ho.1] at hz
  refine distance_lower_bound k (by omega) (wall _ k.val) false ?_ ?_ D z hz
  · intro i hi
    simp [wall, not_le.mpr hi]
  · intro i hi
    simp [wall, hi.le]

end

/-!
## An individual data-enable mask can have macroscopic weight

On the clean all-ones term the last NOT on the left control fails in
the middle lane of the odd wall edge. Early lanes accept, later lanes
reject. This tests the *deduction* from enabled support to a constant
effective mask. It makes no claim about a complete recovery procedure.
-/

def puncture (k : Fin n) (i : Site n) := decide (i ≠ k.castSucc)

theorem after_flips (j : Fin m) (k : Fin n) (s : Bank n m)
    (h : s.cat = fun _ => true) :
    (sample (flip j k .leftAfter) s (j, k)).cat = puncture k ∧
      (sample (flip j k .leftAfter) s (j, k)).tape (j, k) = true := by
  suffices (fun i => decide (i ≠ k.castSucc)) = puncture k by
    simpa [sample, h, gates, flip, packet, zero, NativeX.eval, translate, positive, invertLeft,
      invertRight, toffoliTarget] using this
  funext i
  by_cases hi : i = k.castSucc <;> simp [hi, puncture]

theorem puncture_edge (k e : Fin n) (hk : k.val % 2 ≠ 0) (he : e.val % 2 ≠ 0) :
    compareTarget (puncture k e.castSucc) (puncture k e.succ) false = true ↔ e ≠ k := by
  have hn : e.succ ≠ k.castSucc := by
    intro h
    have hh := congrArg Fin.val h
    simp only [Fin.val_succ, Fin.val_castSucc] at hh
    omega
  simp [compareTarget_eq, puncture, hn]

theorem split_flags (j : Fin m) (k : Fin n) (hk : k.val % 2 ≠ 0) :
    let d := flip j k .leftAfter
    let x : Site n → Bool := fun _ => true
    (scan d x).cat = puncture k ∧ ∀ i, flag d x i = true ↔ i ≤ j := by
  obtain ⟨s⟩ := split_exists j k hk
  let d := flip j k .leftAfter
  let x : Site n → Bool := fun _ => true
  have ho := s.observe x (puncture k) d (flip_elsewhere _ _ _) (after_flips _ _)
  refine ⟨ho.1, fun i => ?_⟩
  rw [flip_check _ _ _ (by decide) (by decide)]
  constructor
  · intro ht
    by_contra! hji
    have hp : (i, k) ∈ s.post := by
      have hm := mem_order (i, k)
      rw [s.eqn, List.mem_append, List.mem_cons] at hm
      rcases hm with he | he | he
      · exact False.elim (lt_asymm hji (s.before _ he))
      · exact False.elim (hji.ne (congrArg Prod.fst he).symm)
      · exact he
    have hm := ht k
    rw [ho.2, ite_eq_left hp] at hm
    exact (puncture_edge _ _ hk hk).mp hm rfl
  · intro hij e
    rw [ho.2]
    split
    · rename_i hp
      refine (puncture_edge k e hk (s.odd _ hp)).mpr ?_
      rintro rfl
      exact (not_lt.mpr hij) (s.after _ hp)
    · split <;> rfl

/-- Single physical occurrence after the second Toffoli. -/
def failedNOT (k : Fin n) : Gate n (n + 1) :=
  .inr (.inl (.inr ((k.castSucc, k), .leftAfter)))

def faulty (k : Fin n) : Device n (n + 1) :=
  packet {failedNOT k} (fun _ => ⟨true, false, false⟩)

theorem faulty_tests (k : Fin n) : tests (faulty k) = flip k.castSucc k .leftAfter := by
  funext a
  simp [tests, faulty, flip, packet, failedNOT]

theorem faulty_prep (k : Fin n) : prepare (faulty k) true = fun _ => true := by
  refine prepare_quiet _ (fun a => ?_)
  simp [faulty, packet, failedNOT]

theorem raw_diverges (k : Fin n) (hk : k.val % 2 ≠ 0) :
    cat (faulty k) true = puncture k ∧
      ∀ i, raw (faulty k) true i = true ↔ i ≤ k.castSucc := by
  unfold cat raw
  rw [faulty_tests, faulty_prep]
  exact split_flags k.castSucc k hk

/-- This unreconciled circuit uses the site's own check on each control.
Unlike a *constant* enable, it can leave an arbitrarily large partial mask. -/
def unreconciled (d : Device n (n + 1)) (b : Bool) (i : Site n) :=
  cat d b i && raw d b i

theorem private_flags_insufficient (k : Fin n) (hk : k.val % 2 ≠ 0) (hs : 2 * k.val + 1 ≤ n)
    (D : Finset (Site n)) (z : Bool) (h : ∀ i ∉ D, unreconciled (faulty k) true i = z) :
    k.val ≤ D.card := by
  obtain ⟨hx, hf⟩ := raw_diverges k hk
  refine distance_lower_bound k hs _ true ?_ ?_ D z h
  · intro i hi
    have hne : i ≠ k.castSucc := fun hh => hi.ne (congrArg Fin.val hh)
    have hle : i ≤ k.castSucc := hi.le
    simp [unreconciled, hx, puncture, hne, (hf i).mpr hle]
  · intro i hi
    have hne : raw (faulty k) true i ≠ true := mt (hf i).mp (not_le.mpr hi)
    simp [unreconciled, Bool.eq_false_iff.mpr hne]

/-!
## Optional private reconciliation of the check bits

This extra circuit is a variant. Three distinct check bits feed three
separate CNOT rows. At each data site a blank and three Toffolis compute
the majority of its own triple. One row fault may reach many sites,
while one voter fault stays at its site. If the fault was upstream,
all voters receive the same triple, even when the raw checks disagree.
-/

section

open Finset

abbrev Pick (m : ℕ) := Fin 3 ↪ Fin m

def majority (a b c : Bool) : Bool := if a = b then a else c

def tally (d : Fin 4 → Wires) (a b c : Bool) : Bool :=
  let v := translate (positive ⟨a, b, (d 0).tape⟩) (d 1)
  let w := translate (positive ⟨v.right, c, v.tape⟩) (d 2)
  (translate (positive ⟨w.right, v.left, w.tape⟩) (d 3)).tape

theorem tally_quiet {d : Fin 4 → Wires} (a b c : Bool) (h : ∀ i, d i = zero) :
    tally d a b c = majority a b c := by
  simp only [tally, h]
  cases a <;> cases b <;> cases c <;> rfl

def copies (d : Device n m) (r : Fin 3) : Fan (n + 1) → Wires :=
  fun a => d (.inr (.inr (.inl (.inl (r, a)))))

def ballot (d : Device n m) (i : Site n) : Fin 4 → Wires :=
  fun a => d (.inr (.inr (.inl (.inr (i, a)))))

def endGate (d : Device n m) (i : Site n) := d (.inr (.inr (.inr i)))

def inputs (d : Device n m) (b : Bool) (s : Pick m) (i : Site n) (r : Fin 3) :=
  (fan (copies d r) (raw d b (s r))).2 i

def vote (d : Device n m) (b : Bool) (s : Pick m) (i : Site n) :=
  let x := inputs d b s i
  tally (ballot d i) (x 0) (x 1) (x 2)

def effective (d : Device n m) (b : Bool) (s : Pick m) (i : Site n) :=
  cat d b i && vote d b s i

theorem vote_agrees {d : Device n m} (b : Bool) (s : Pick m) (i : Site n)
    (h : ∀ a, d (.inr (.inr a)) = zero) :
    vote d b s i = majority (raw d b (s 0)) (raw d b (s 1)) (raw d b (s 2)) := by
  have hc (r : Fin 3) : inputs d b s i r = raw d b (s r) := by
    unfold inputs
    rw [fan_quiet (d := copies d r) _ (fun a => h (.inl (.inl (r, a))))]
  unfold vote
  simp only [tally_quiet (d := ballot d i) _ _ _ (fun a => h (.inl (.inr (i, a)))), hc]

theorem vote_one_row {d : Device n m} (b : Bool) (s : Pick m) (i : Site n)
    (h : ∀ j, raw d b j = true) (r : Fin 3)
    (hc : ∀ r' : Fin 3, r' ≠ r → ∀ a, copies d r' a = zero)
    (ht : ∀ a, ballot d i a = zero) : vote d b s i = true := by
  have hx (r' : Fin 3) (hne : r' ≠ r) : inputs d b s i r' = true := by
    unfold inputs
    rw [fan_quiet _ (hc _ hne), h]
  unfold vote
  simp only [tally_quiet _ _ _ ht]
  fin_cases r
  · rw [hx 1 (by decide), hx 2 (by decide)]
    cases inputs d b s i 0 <;> rfl
  · rw [hx 0 (by decide), hx 2 (by decide)]
    cases inputs d b s i 1 <;> rfl
  · rw [hx 0 (by decide), hx 1 (by decide)]
    rfl

/-- In a quiet downstream circuit, even alternating private raw flags
produce a single enable. A positive vote requires a real witness. -/
theorem front_only (F : Finset (Gate n m)) (p : Device n m) (b : Bool) (s : Pick m)
    (hF : F.card ≤ 1) (h : ∀ a, packet F p (.inr (.inr a)) = zero) :
    ∃ z, ∀ i ∉ touched F, effective (packet F p) b s i = z ∧ endGate (packet F p) i = zero := by
  obtain ⟨v, hv⟩ := enabled_support F p b hF
  let d := packet F p
  let t := majority (raw d b (s 0)) (raw d b (s 1)) (raw d b (s 2))
  refine ⟨v && t, fun i hi => ⟨?_, h (.inr i)⟩⟩
  unfold effective
  rw [vote_agrees _ _ _ h]
  change (cat d b i && t) = (v && t)
  by_cases ht : t = true
  · have he : ∃ j, raw d b j = true := by
      unfold t majority at ht
      split at ht
      · exact ⟨s 0, ht⟩
      · exact ⟨s 2, ht⟩
    obtain ⟨j, hj⟩ := he
    exact congrArg (· && t) (hv j hj i hi)
  · simp [Bool.eq_false_iff.mpr ht]

/-- Row and site charged by a single downstream fault. A persistent
row shift costs no exceptional data site when the voters are clean. -/
def row : Voting n ⊕ Site n → Fin 3
  | .inl (.inl (r, _)) => r
  | _ => 0

def privateSite : Voting n ⊕ Site n → Site n
  | .inl (.inr (i, _)) => i
  | .inr i => i
  | _ => 0

theorem tail_only (F : Finset (Gate n m)) (p : Device n m) (b : Bool) (s : Pick m)
    (hF : F.card ≤ 1) (a : Voting n ⊕ Site n) (ha : Sum.inr (.inr a) ∈ F)
    (i : Site n) (hi : i ≠ privateSite a) :
    effective (packet F p) b s i = b ∧ endGate (packet F p) i = zero := by
  let d := packet F p
  have elsewhere (g : Gate n m) (h : g ≠ .inr (.inr a)) : d g = zero := by
    have hg : g ∉ F := fun hm => h (card_le_one_iff.mp hF hm ha)
    simp [d, packet, hg]
  have hp (x : Prep n) : d (.inl x) = zero := elsewhere _ (by simp)
  have ht (x : Test n m) : tests d x = zero := elsewhere _ (by simp)
  have hv : vote d b s i = true := by
    refine vote_one_row _ _ _ (fun j => raw_quiet _ j hp ht) (row a) ?_ ?_
    · intro r hr c
      refine elsewhere _ (fun he => hr ?_)
      have he' := Sum.inr.inj (Sum.inr.inj he)
      rw [← he']
      rfl
    · intro c
      refine elsewhere _ (fun he => hi ?_)
      have he' := Sum.inr.inj (Sum.inr.inj he)
      rw [← he']
      rfl
  constructor
  · change (cat d b i && vote d b s i) = b
    rw [cat_quiet b hp ht, hv, Bool.and_true]
  · refine elsewhere _ (fun he => hi ?_)
    have he' := Sum.inr.inj (Sum.inr.inj he)
    rw [← he']
    rfl

/-- The fault set is one draw across preparation, both passes, AND gates,
private rechecks and data ports. The same exceptional set works for both
Hadamard terms, even for different local packets in each path. -/
theorem private_support (F : Finset (Gate n m)) (s : Pick m) (hF : F.card ≤ 1) :
    ∃ D : Finset (Site n), D.card ≤ 2 * F.card ∧
      ∀ (p : Device n m) (b : Bool), ∃ z, ∀ i ∉ D,
        effective (packet F p) b s i = z ∧ endGate (packet F p) i = zero := by
  by_cases h : ∀ a : Voting n ⊕ Site n, Sum.inr (.inr a) ∉ F
  · refine ⟨touched F, (touched_card F).trans_eq (Nat.mul_comm _ _), fun p b =>
      front_only F p b s hF (fun a => ?_)⟩
    simp [packet, h a]
  · obtain ⟨a, ha⟩ := not_forall.mp h
    have hm := Classical.not_not.mp ha
    refine ⟨{privateSite a}, ?_, fun p b => ⟨b, fun i hi =>
      tail_only F p b s hF a hm i (by simpa using hi)⟩⟩
    have hn := card_pos.mpr (show F.Nonempty from ⟨_, hm⟩)
    rw [card_singleton]
    omega

end

end FTQCLean.AharonovBenOr.CatLocalCheckCopies.Paper
