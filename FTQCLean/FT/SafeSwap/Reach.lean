/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SafeSwap.Runs
import FTQCLean.FT.Universal.ResetFirst

/-!
# The states that the fault runs of a circuit reach

Gottesman, Sections 10.1.3 and 15.8.3. In a circuit in which every qubit waits at every time step a
fault at a wait location acts on a qubit between two gates. Such a fault is charged here to the last
location on this qubit: if that location is faulty, the vectors that the fault runs reach are closed
under every operator on the qubit (`mulVec_mem_reach`), and a qubit that no location has touched yet
is in an arbitrary state, since the circuit resets it before its first use. So the wait locations of
a circuit need no bound of their own in the level reduction, whatever their number: they only raise
the fault rate of the locations before them.

## Main definitions

* `HilbertMB.MemTower.QSpec.reach`: the vectors reached by the fault runs after a list of locations,
  from any initial vector.
* `HilbertMB.MemTower.QSpec.lastOn`: the last location on a qubit.

## Main statements

* `HilbertMB.MemTower.QSpec.mulVec_mem_reach`: **an operator on qubits whose last locations are
  faulty maps reached vectors to reached vectors**.
* `HilbertMB.MemTower.QSpec.reach_le`: **the vectors reached at the end lie in the subspaces in
  which the fault runs end**, for a circuit that resets every qubit before using it.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definitions 10.1–10.3; Section 15.8.3.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip MemEC BlockCode

namespace MemTower

section Closed

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- A subspace that every operator on the qubit `q` maps into itself. -/
def ClosedAt (R : Submodule ℂ ((Q → F2) → ℂ)) (q : Q) : Prop :=
  ∀ N : Matrix (Q → F2) (Q → F2) ℂ, Matrix.IsSupportedOn (X := fun _ : Q => F2) N {q} →
    ∀ v ∈ R, N *ᵥ v ∈ R

/-- **A subspace closed under the operators on every qubit of `S`** is closed under the operators on
`S`. -/
theorem ClosedAt.mulVec_mem {R : Submodule ℂ ((Q → F2) → ℂ)} {S : Finset Q}
    (h : ∀ q ∈ S, ClosedAt R q) {N : Matrix (Q → F2) (Q → F2) ℂ}
    (hN : Matrix.IsSupportedOn (X := fun _ : Q => F2) N S) {v : (Q → F2) → ℂ} (hv : v ∈ R) :
    N *ᵥ v ∈ R := by
  have hspan : N ∈ Submodule.span ℂ (Set.range fun B : Q → Matrix F2 F2 ℂ =>
      piKron fun i => if i ∈ S then B i else 1) := by
    rw [← supportedOperators_eq_span_piKron]
    exact hN
  clear hN
  induction hspan using Submodule.span_induction with
  | mem N hN =>
    obtain ⟨B, rfl⟩ := hN
    suffices H : ∀ S' ⊆ S, (piKron fun i => if i ∈ S' then B i else 1) *ᵥ v ∈ R from
      H S Subset.rfl
    intro S'
    induction S' using Finset.induction_on with
    | empty =>
      intro _
      have h1 : (piKron fun i : Q => if i ∈ (∅ : Finset Q) then B i else 1) = 1 := by
        simp only [notMem_empty, ite_false]
        exact piKron_one
      rw [h1, one_mulVec]
      exact hv
    | insert a S' ha ih =>
      intro hS
      have h1 : (piKron fun i => if i ∈ insert a S' then B i else 1) =
          (piKron fun i => if i ∈ ({a} : Finset Q) then B i else 1) *
            piKron fun i => if i ∈ S' then B i else 1 := by
        rw [piKron_mul]
        congr 1
        funext i
        by_cases hi : i = a
        · subst hi
          simp [ha]
        · simp [hi]
      rw [h1, ← mulVec_mulVec]
      exact h a (hS (mem_insert_self a S')) _ (Matrix.isSupportedOn_piKron_ite _ _) _
        (ih ((subset_insert a S').trans hS))
  | zero =>
    rw [zero_mulVec]
    exact Submodule.zero_mem _
  | add N N' _ _ h h' =>
    rw [add_mulVec]
    exact Submodule.add_mem _ h h'
  | smul c N _ h =>
    rw [smul_mulVec]
    exact Submodule.smul_mem _ c h

theorem closedAt_top (q : Q) : ClosedAt (⊤ : Submodule ℂ ((Q → F2) → ℂ)) q :=
  fun _ _ _ _ => Submodule.mem_top

theorem closedAt_bot (q : Q) : ClosedAt (⊥ : Submodule ℂ ((Q → F2) → ℂ)) q := by
  intro N _ v hv
  rw [Submodule.mem_bot] at hv ⊢
  rw [hv, mulVec_zero]

/-- A span is closed if the operators map its generators into it. -/
theorem closedAt_span {s : Set ((Q → F2) → ℂ)} {q : Q}
    (h : ∀ N : Matrix (Q → F2) (Q → F2) ℂ, Matrix.IsSupportedOn (X := fun _ : Q => F2) N {q} →
      ∀ v ∈ s, N *ᵥ v ∈ Submodule.span ℂ s) : ClosedAt (Submodule.span ℂ s) q := by
  intro N hN v hv
  exact (Submodule.span_le (p := (Submodule.span ℂ s).comap N.mulVecLin)).2 (h N hN) hv

/-- **A reset absorbs every operator on its qubit before it.** -/
theorem mul_mem_sp_of_reset {a : QK Q} {q : Q} (ha : a = .prep q ∨ a = .inj q) {F : Prop}
    {m : Q → F2} {o : a.op.O} {N M : Matrix (Q → F2) (Q → F2) ℂ}
    (hN : N ∈ a.op.sp F m (a.op.bit o))
    (hM : Matrix.IsSupportedOn (X := fun _ : Q => F2) M {q}) :
    N * M ∈ a.op.sp F m (a.op.bit o) := by
  have hsupp : a.op.supp = {q} := by rcases ha with rfl | rfl <;> rfl
  have key : ∀ φ : F2 → ℂ, ∀ (x : F2) (M₀ : Matrix F2 F2 ℂ),
      (Matrix.of fun a b => if b = x then φ a else 0) * M₀ =
        ∑ y, M₀ x y • Matrix.of fun a b => if b = y then φ a else 0 := by
    intro φ x M₀
    ext a b
    simp [Matrix.mul_apply, Matrix.sum_apply, mul_comm]
  have hM' := CompiledEC.eq_place1_res hM 0
  set M₀ := CompiledEC.res q 0 M
  induction hN using Submodule.span_induction with
  | mem N hN =>
    rcases hN with ⟨hF, hN⟩ | ⟨o', ho', rfl⟩
    · exact QOp.mem_sp_of_fault hF (hN.mul (hM.mono hsupp.ge))
    · rw [hM', ← ho']
      rcases ha with rfl | rfl
      · have h1 : (QK.prep q).op.gate m o' = place1 q (Matrix.of fun a b : F2 =>
            if b = (show F2 from o') then (if a = 0 then (1 : ℂ) else 0) else 0) := by
          change place1 q (ket0bra o') = _
          congr 1
          ext a b
          simp only [ket0bra, Matrix.of_apply, ite_and]
          split_ifs <;> rfl
        rw [h1, place1_mul, key]
        change place1Hom q (∑ y, _) ∈ _
        rw [map_sum]
        refine Submodule.sum_mem _ fun y _ => ?_
        change place1 q (_ • _) ∈ _
        rw [place1_smul]
        refine Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨y, rfl, ?_⟩))
        change _ = place1 q (ket0bra y)
        congr 1
        ext a b
        simp only [ket0bra, Matrix.of_apply, ite_and]
        split_ifs <;> rfl
      · change place1 q (Matrix.of fun a b : F2 =>
          if b = (show F2 from o') then magicAmp a else 0) * _ ∈ _
        rw [place1_mul, key]
        change place1Hom q (∑ y, _) ∈ _
        rw [map_sum]
        refine Submodule.sum_mem _ fun y _ => ?_
        change place1 q (_ • _) ∈ _
        rw [place1_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨y, rfl, rfl⟩))
  | zero =>
    rw [zero_mul]
    exact Submodule.zero_mem _
  | add N N' _ _ h h' =>
    rw [add_mul]
    exact Submodule.add_mem _ h h'
  | smul c N _ h =>
    rw [smul_mul]
    exact Submodule.smul_mem _ c h

end Closed

namespace QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type}
  (C : QSpec Q n Out) (Ω : Finset (Fin (n + 2)))

/-- **The vectors that the fault runs reach** with the memory `m` after the locations of the list
`l` (the last one first), those of `Ω` faulty, from any initial vector. -/
noncomputable def reach : List (Fin (n + 2)) → (Q → F2) → Submodule ℂ ((Q → F2) → ℂ)
  | [], m => if m = 0 then ⊤ else ⊥
  | j :: l, m => Submodule.span ℂ {w | ∃ (m₀ : Q → F2) (o : (C.kind j).op.O)
      (N : Matrix (Q → F2) (Q → F2) ℂ) (v : (Q → F2) → ℂ),
      (C.kind j).op.next m₀ ((C.kind j).op.bit o) = m ∧
        N ∈ (C.kind j).op.sp (j ∈ Ω) m₀ ((C.kind j).op.bit o) ∧ v ∈ reach l m₀ ∧ N *ᵥ v = w}

/-- **The last location on the qubit `q`** among those of the list `l`, the last one first. -/
def lastOn (l : List (Fin (n + 2))) (q : Q) : Option (Fin (n + 2)) :=
  l.find? fun j => q ∈ C.blk j

variable {C Ω}

/-- One location more. -/
theorem mulVec_mem_reach_cons {l : List (Fin (n + 2))} {m₀ : Q → F2} {v : (Q → F2) → ℂ}
    (hv : v ∈ C.reach Ω l m₀) {j : Fin (n + 2)} (o : (C.kind j).op.O)
    {N : Matrix (Q → F2) (Q → F2) ℂ}
    (hN : N ∈ (C.kind j).op.sp (j ∈ Ω) m₀ ((C.kind j).op.bit o)) :
    N *ᵥ v ∈ C.reach Ω (j :: l) ((C.kind j).op.next m₀ ((C.kind j).op.bit o)) :=
  Submodule.subset_span ⟨m₀, o, N, v, rfl, hN, hv, rfl⟩

theorem lastOn_cons_of_mem {l : List (Fin (n + 2))} {j : Fin (n + 2)} {q : Q}
    (h : q ∈ C.blk j) : C.lastOn (j :: l) q = some j :=
  List.find?_cons_of_pos (by simpa using h)

theorem lastOn_cons_of_notMem {l : List (Fin (n + 2))} {j : Fin (n + 2)} {q : Q}
    (h : q ∉ C.blk j) : C.lastOn (j :: l) q = C.lastOn l q :=
  List.find?_cons_of_neg (by simpa using h)

theorem mem_blk_of_lastOn {l : List (Fin (n + 2))} {y : Fin (n + 2)} {q : Q}
    (h : C.lastOn l q = some y) : q ∈ C.blk y := by
  simpa using List.find?_some h

/-- The reached vectors are closed under the operators on a qubit whose last location is faulty, or
that no location has touched. -/
theorem closedAt_reach {q : Q} : ∀ {l : List (Fin (n + 2))},
    (∀ y, C.lastOn l q = some y → y ∈ Ω) → ∀ m, ClosedAt (C.reach Ω l m) q
  | [], _, m => by
    rw [reach]
    split_ifs
    · exact closedAt_top q
    · exact closedAt_bot q
  | j :: l, h, m => by
    rw [reach]
    refine closedAt_span ?_
    rintro M hM _ ⟨m₀, o, N, v, rfl, hN, hv, rfl⟩
    rw [mulVec_mulVec]
    by_cases hq : q ∈ C.blk j
    · refine mulVec_mem_reach_cons hv o (QOp.mem_sp_of_fault (h j (lastOn_cons_of_mem hq)) ?_)
      exact (hM.mono (singleton_subset_iff.2 hq)).mul (QOp.isSupportedOn_of_mem_sp hN)
    · rw [hM.commute_of_disjoint (QOp.isSupportedOn_of_mem_sp hN)
        (disjoint_singleton_left.2 hq), ← mulVec_mulVec]
      refine mulVec_mem_reach_cons (closedAt_reach (l := l) (fun y hy => h y ?_) m₀ M hM v hv) o hN
      rwa [lastOn_cons_of_notMem hq]

/-- **An operator on qubits whose last locations are faulty maps reached vectors to reached
vectors.** -/
theorem mulVec_mem_reach {l : List (Fin (n + 2))} {S : Finset Q}
    (h : ∀ q ∈ S, ∀ y, C.lastOn l q = some y → y ∈ Ω) {m : Q → F2}
    {N : Matrix (Q → F2) (Q → F2) ℂ} (hN : Matrix.IsSupportedOn (X := fun _ : Q => F2) N S)
    {v : (Q → F2) → ℂ} (hv : v ∈ C.reach Ω l m) : N *ᵥ v ∈ C.reach Ω l m :=
  ClosedAt.mulVec_mem (fun q hq => closedAt_reach (h q hq) m) hN hv

variable {E : (Q → F2) → Submodule ℂ ((Q → F2) → ℂ)}

/-- Before the location that resets a qubit every operator on this qubit is allowed. -/
theorem closedAt_futureIn {q : Q} {j : Fin (n + 2)} (hj : C.kind j = .prep q ∨ C.kind j = .inj q)
    (hi : ∀ i < j, q ∉ (C.kind i).supp) : ∀ (k t : ℕ), t + k = j.val →
      ∀ m, ClosedAt (C.futureIn Ω E t m) q := by
  intro k
  induction k with
  | zero =>
    intro t ht m M hM v hv oo N hN
    obtain rfl : t = j.val := by omega
    rw [C.steps_drop_eq_cons Ω oo j.isLt, runOps_cons] at hN
    rw [C.steps_drop_eq_cons Ω oo j.isLt, runMem_cons]
    refine Submodule.mul_induction_on hN (fun N₂ h₂ N₁ h₁ => ?_) fun A B hA hB => ?_
    · rw [mulVec_mulVec, Matrix.mul_assoc]
      have h3 := hv oo (N₂ * (N₁ * M)) (by
        rw [C.steps_drop_eq_cons Ω oo j.isLt, runOps_cons]
        exact Submodule.mul_mem_mul h₂ (mul_mem_sp_of_reset hj h₁ hM))
      rwa [C.steps_drop_eq_cons Ω oo j.isLt, runMem_cons] at h3
    · rw [add_mulVec]
      exact Submodule.add_mem _ hA hB
  | succ k ih =>
    intro t ht m M hM v hv oo N hN
    have ht' : t < n + 2 := by have := j.isLt; omega
    rw [C.steps_drop_eq_cons Ω oo ht', runOps_cons] at hN
    rw [C.steps_drop_eq_cons Ω oo ht', runMem_cons]
    refine Submodule.mul_induction_on hN (fun N₂ h₂ N₁ h₁ => ?_) fun A B hA hB => ?_
    · have h3 := mulVec_mem_futureIn ht' hv (oo ⟨t, ht'⟩) h₁
      have h4 := ih (t + 1) (by omega) _ M hM _ h3 oo N₂ h₂
      have hq : q ∉ (C.kind ⟨t, ht'⟩).op.supp := hi _ (Fin.lt_def.2 (by change t < j.val; omega))
      have h5 : (N₂ * N₁) *ᵥ M *ᵥ v = N₂ *ᵥ M *ᵥ N₁ *ᵥ v := by
        rw [← mulVec_mulVec, mulVec_mulVec v N₁ M, ← hM.commute_of_disjoint
          (QOp.isSupportedOn_of_mem_sp h₁) (disjoint_singleton_left.2 hq), ← mulVec_mulVec]
      rwa [h5]
    · rw [add_mulVec]
      exact Submodule.add_mem _ hA hB

/-- **A circuit that resets every qubit before using it may start from any vector.** -/
theorem futureIn_zero (h : C.ResetFirst) (hE : C.RunsIn Ω E) (v : (Q → F2) → ℂ) :
    v ∈ C.futureIn Ω E 0 0 := by
  have h1 : C.input ∈ C.futureIn Ω E 0 0 := by
    intro oo N hN
    rw [List.drop_zero] at hN ⊢
    exact hE oo N hN
  have h2 := ClosedAt.mulVec_mem (S := univ) (fun q _ => by
    obtain ⟨j, hj, hi⟩ := h q
    exact closedAt_futureIn hj hi j.val 0 (zero_add _) 0)
    (Matrix.isSupportedOn_univ (vecMulVec v (star C.input))) h1
  rwa [vecMulVec_mulVec, C.input_norm, MulOpposite.op_one, one_smul] at h2

/-- **The vectors reached at the end lie in the subspaces in which the fault runs end.** -/
theorem reach_le (h : C.ResetFirst) (hE : C.RunsIn Ω E) (m : Q → F2) :
    C.reach Ω (List.finRange (n + 2)).reverse m ≤ E m := by
  have key : ∀ t ≤ n + 2, ∀ m, C.reach Ω ((List.finRange (n + 2)).take t).reverse m ≤
      C.futureIn Ω E t m := by
    intro t
    induction t with
    | zero =>
      intro _ m
      rw [List.take_zero, List.reverse_nil, reach]
      split_ifs with hm
      · subst hm
        exact fun v _ => futureIn_zero h hE v
      · exact bot_le
    | succ t ih =>
      intro ht m
      have ht' : t < n + 2 := ht
      have hl : t < (List.finRange (n + 2)).length := by simpa using ht'
      rw [List.take_succ_eq_append_getElem hl, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.getElem_finRange, reach]
      refine Submodule.span_le.2 ?_
      rintro _ ⟨m₀, o, N, v, rfl, hN, hv, rfl⟩
      exact mulVec_mem_futureIn ht' (ih ht'.le m₀ hv) o hN
  have h1 := key (n + 2) le_rfl m
  rw [List.take_of_length_le (by simp)] at h1
  refine h1.trans fun v hv => ?_
  have h2 := hv (fun j => (C.kind j).op.someO) 1
  rw [List.drop_of_length_le (by simp [steps]), runOps_nil, runMem_nil, one_mulVec] at h2
  exact h2 (Submodule.one_le.1 le_rfl)

end QSpec

end MemTower

end HilbertMB
