/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Generic.CompileReorder
import FTQCSkel.FT.Generic.CompileDecode
import FTQCLean.FT.Generic.DecSim

/-!
# A level compiled from gadgets: the decoded simulation

The decoded rectangles of a realization of a compiled level, run on the decoded memory, reproduce
the realization: after any number of rectangles the decoded state for a memory `d` of the
simulated circuit is the sum of the decoded states of the realization over the memories decoding
to `d`, and the readout of the logical register after all the rectangles has the outcome
distribution of the realization. This gives the decoded simulation `SegLevel.decSim` in the sense
of `HilbertMB.DecSim`, for every truncation.

## Main statements

* `SegLevel.fibre_step_rect`: one rectangle on the sums over the memories decoding to `d`.
* `SegLevel.decRect_state_eq`: the state of the decoded rectangles.
* `SegLevel.decRect_out_eq`: their outcome distribution.

## Main definitions

* `SegLevel.decWitness`, `SegLevel.decSim`: the decoded rectangles of a compiled level.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 14.2, 14.3, Section 14.4.2, Lemma 14.5.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertStrip

namespace CMCircuit

section RunMem

variable {n : ℕ} {L M Out : Type} [Fintype L] [DecidableEq L] {C : CMCircuit n L M Out}

/-- The memory after the locations of two lists in sequence is the memory after the second
list, started from the memory after the first. -/
theorem runMem_append : ∀ {l₁ l₂ : List (Fin (n + 2))} (m : M) (o : C.OPath (l₁ ++ l₂)),
    C.runMem (l₁ ++ l₂) m o = C.runMem l₂ (C.runMem l₁ m (OPath.left C o)) (OPath.right C o)
  | [], _, _, _ => rfl
  | x :: l₁, l₂, m, o => runMem_append (l₁ := l₁) (l₂ := l₂) (C.upd x m o.1) o.2

end RunMem

namespace ViewRealization

variable {n : ℕ} {L M Out : Type} [Fintype L] [DecidableEq L] {C : CMCircuit n L M Out}
  {R : Type} [Fintype R] [DecidableEq R] {F : Finset (Fin (n + 2))} (r : C.ViewRealization R F)

/-- Two memories selecting the same instruments along a path report the same outcomes. -/
theorem pOut_eq_of_sameGates (l : List (Fin (n + 2))) (m₁ m₂ : M) (p : r.PIdx l)
    (h : C.SameGates l m₁ m₂ (r.pOut l m₁ p)) : r.pOut l m₂ p = r.pOut l m₁ p := by
  induction l generalizing m₁ m₂ with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨k, p⟩ : r.I x × r.PIdx l := p
    obtain ⟨hg, hs⟩ := h
    change (r.outc x (C.gate x m₂) k, r.pOut l (C.upd x m₂ (r.outc x (C.gate x m₂) k)) p) =
      (r.outc x (C.gate x m₁) k, r.pOut l (C.upd x m₁ (r.outc x (C.gate x m₁) k)) p)
    rw [← hg]
    exact Prod.ext rfl (ih _ _ p hs)

/-- Two memories selecting the same instruments along a path give the same Kraus operator. -/
theorem pOp_eq_of_sameGates (l : List (Fin (n + 2))) (m₁ m₂ : M) (p : r.PIdx l)
    (h : C.SameGates l m₁ m₂ (r.pOut l m₁ p)) : r.pOp l m₂ p = r.pOp l m₁ p := by
  induction l generalizing m₁ m₂ with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨k, p⟩ : r.I x × r.PIdx l := p
    obtain ⟨hg, hs⟩ := h
    change r.pOp l (C.upd x m₂ (r.outc x (C.gate x m₂) k)) p * r.op x (C.gate x m₂) k =
      r.pOp l (C.upd x m₁ (r.outc x (C.gate x m₁) k)) p * r.op x (C.gate x m₁) k
    rw [← hg, ih (C.upd x m₁ (r.outc x (C.gate x m₁) k))
      (C.upd x m₂ (r.outc x (C.gate x m₁) k)) p hs]

end ViewRealization

end CMCircuit

end HilbertStrip

namespace HilbertMB

open HilbertStrip Compile

/-- A matrix of trace one on the configurations of a nonempty family of systems: the systems
have a basis state. -/
theorem Compile.nonempty_of_trace_pi {X E : Type} [Fintype X] [Fintype E] [DecidableEq X]
    [Nonempty X] {ρ : Matrix (X → E) (X → E) ℂ} (h : ρ.trace = 1) : Nonempty E := by
  by_contra hE
  rw [not_nonempty_iff] at hE
  have hX : IsEmpty (X → E) := ⟨fun f => hE.false (f (Classical.arbitrary X))⟩
  simp [Matrix.trace] at h

namespace SegLevel

variable {Out : Type} [DecidableEq Out]
  {n : ℕ} {B Lb M : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  [Fintype M] [DecidableEq M]
  {Lk : Type} [Fintype Lk] [DecidableEq Lk]
  {n' : ℕ} {B' Lb' M' : Type} [Fintype B'] [DecidableEq B'] [Fintype Lb'] [DecidableEq Lb']
  [Fintype M'] [DecidableEq M']
  {C : CMCircuit n (B → Lb) M Out} {Λ : Layout n B Lk}
  {C' : CMCircuit n' (B' → Lb') M' Out} {blk' : Fin (n' + 2) → Finset B'}
  {W Le Lg Rb : Type} [Fintype W] [DecidableEq W] [Fintype Le] [DecidableEq Le] [Fintype Lg]
  [DecidableEq Lg] [Fintype Rb] [DecidableEq Rb] (H : SegLevel C Λ C' blk' W Le Lg Rb)
  {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F' : Finset (Fin (n' + 2))}
  (r : C'.ViewLocalRealization blk' Eb F') (e₀ : W → Eb) (Bd : Finset (Fin (n + 2)))

omit [Fintype M] [DecidableEq M] [Fintype M'] [DecidableEq M'] in
/-- The Kraus operators of the paths through the rectangle of `j` depend on the memory only
through the instrument its decoding selects at `j`. -/
theorem pOp_rect_congr (j : Fin (n + 2)) {m₁ m₂ : M'}
    (h : C.gate j (H.mdec m₁) = C.gate j (H.mdec m₂))
    (p : r.toViewRealization.PIdx (rectList H.e Λ Bd j)) :
    r.toViewRealization.pOp (rectList H.e Λ Bd j) m₁ p =
      r.toViewRealization.pOp (rectList H.e Λ Bd j) m₂ p :=
  (r.toViewRealization.pOp_eq_of_sameGates _ m₁ m₂ p (H.rect_gate Bd j m₁ m₂ h _)).symm

omit [Fintype M] [DecidableEq M] [Fintype M'] [DecidableEq M'] in
/-- The locations of EC gadgets do not change the decoded memory. -/
theorem mdec_runMem_of_isEC : ∀ (l : List (Fin (n' + 2))), (∀ x ∈ l, ∃ k, IsEC H.e x k) →
    ∀ m o, H.mdec (C'.runMem l m o) = H.mdec m
  | [], _, _, _ => rfl
  | x :: l, h, m, o => by
    obtain ⟨k, hk⟩ := h x List.mem_cons_self
    change H.mdec (C'.runMem l (C'.upd x m o.1) o.2) = _
    rw [mdec_runMem_of_isEC l (fun y hy => h y (List.mem_cons_of_mem x hy)), H.ec_mdec x k hk]

omit [Fintype M] [DecidableEq M] [Fintype M'] [DecidableEq M'] in
/-- **The decoded memory after a path through the rectangle of `j`** is updated as by the
location `j` with the label of the path in the decoded rectangle. -/
theorem mdec_pNxt_rect (j : Fin (n + 2)) (m' : M')
    (p : r.toViewRealization.PIdx (rectList H.e Λ Bd j)) :
    H.mdec (r.toViewRealization.pNxt (rectList H.e Λ Bd j) m' p) =
      C.upd j (H.mdec m') (H.rectLab r Bd j (C.rep j (C.gate j (H.mdec m')), p)) := by
  have hg : C.gate j (H.mdec m') =
      C.gate j (H.mdec (H.canon (C.rep j (C.gate j (H.mdec m'))))) := by
    rw [H.mdec_canon, C.gate_rep]
  have ho := r.toViewRealization.pOut_eq_of_sameGates _ m' _ p (H.rect_gate Bd j _ _ hg _)
  dsimp only [rectLab]
  rw [ho]
  have hmv : ∀ x ∈ movedList H.e Λ Bd j, ∃ k, IsEC H.e x k := fun x hx => by
    simp only [movedList, List.mem_filter, decide_eq_true_eq] at hx
    obtain ⟨k, hk, -⟩ := hx.2.2
    exact ⟨k, hk⟩
  have hkp : ∀ x ∈ keptList H.e Λ Bd j, ∃ k, IsEC H.e x k := fun x hx => by
    simp only [keptList, List.mem_filter, decide_eq_true_eq] at hx
    obtain ⟨k, hk, -⟩ := hx.2
    exact ⟨k, hk⟩
  have key : ∀ o : C'.OPath (movedList H.e Λ Bd j ++ gadList H.e j ++ keptList H.e Λ Bd j),
      H.mdec (C'.runMem _ m' o) =
        C.upd j (H.mdec m') (H.dlab j (CMCircuit.OPath.right C' (CMCircuit.OPath.left C' o))) := by
    intro o
    rw [CMCircuit.runMem_append, H.mdec_runMem_of_isEC _ hkp, CMCircuit.runMem_append, H.gad_upd,
      H.mdec_runMem_of_isEC _ hmv]
  exact key _

-- SKEL unit=g14.tc_fibre size=M route=unfold CKFam.step; on the right only q.1 = rep of the
--   gate of d contributes; exchange the sums over m' and the paths; pOp_rect_congr,
--   mdec_pNxt_rect; dconj is linear and multiplicative (dconj_mul and its
--   adjoint form from wd unitary)
/-- **One rectangle on the decoded memory**: summing the decoded states over the memories
decoding to `d` intertwines the paths through the rectangle of `j` with the decoded rectangle
of `j`. -/
theorem fibre_step_rect (j : Fin (n + 2))
    (ρ : M' → Matrix ((B' → Lb') × (B' → Eb)) ((B' → Lb') × (B' → Eb)) ℂ) :
    (fun d => ∑ m' with H.mdec m' = d, dconj H.code H.eb e₀
      ((CKFam.uni (r.toViewRealization.PIdx (rectList H.e Λ Bd j))
        (r.toViewRealization.pOp (rectList H.e Λ Bd j))
        (r.toViewRealization.pNxt (rectList H.e Λ Bd j))).step ρ m')) =
      ((H.decRect r e₀ Bd).loc j).step
        fun d => ∑ m' with H.mdec m' = d, dconj H.code H.eb e₀ (ρ m') := by
  sorry

-- SKEL unit=g14.tc_fibre size=M route=induction on k: DecRect.state_succ and locN_of_lt on the
--   left, List.take_succ of finRange and listComp of an append on the right, then
--   listComp_loc_eq_uni and fibre_step_rect; base case dconj_initState and mdec_m0
/-- **The state of the decoded rectangles** after the first `k` of them: for the memory `d`, the
sum over the memories decoding to `d` of the decoded states of the realization after the
rectangles of the first `k` locations. -/
theorem decRect_state_eq (k : ℕ) (hk : k ≤ n + 2) (d : M) :
    (H.decRect r e₀ Bd).state (C.inState ⊗ₖ H.env0 r) k d =
      ∑ m' with H.mdec m' = d, dconj H.code H.eb e₀
        (listComp (fun j => listComp (fun y => (r.toViewRealization.loc y).step)
            (rectList H.e Λ Bd j)) ((List.finRange (n + 2)).take k)
          (Pi.single C'.m0 r.toViewRealization.toRealization.initState) m') := by
  sorry

-- SKEL unit=g14.tc_fibre size=M route=decRect_state_eq at k = n + 2 and state_eq_listComp_rect;
--   the diagonal of dconj X summed over the syndromes with the logical readout is the trace
--   of X against the readout of C' by read_dec and read_eq (wd restricted to the register is
--   gd ⊗ 1 on the environments); sum over the fibres of mdec
/-- **The decoded rectangles have the outcome distribution of the realization.** -/
theorem decRect_out_eq (o : Out) :
    ∑ m, ∑ x with C.read m x = o, ∑ s,
        ((H.decRect r e₀ Bd).state (C.inState ⊗ₖ H.env0 r) (n + 2) m (x, s) (x, s)).re =
      r.toViewRealization.out o := by
  sorry

/-- **The decoded rectangles of a realization of a compiled level**, with their initial
syndromes and their outcome distribution (Gottesman, Lemma 14.5 in decoded coordinates). -/
noncomputable def decWitness : CMCircuit.DecWitness C Λ.blk r.toViewRealization.out where
  S := Rb × (W → Eb)
  R := H.decRect r e₀ Bd
  env0 := H.env0 r
  env0_psd := H.env0_psd r
  env0_trace := H.env0_trace r
  out_eq := H.decRect_out_eq r e₀ Bd

/-- **The decoded simulation of a compiled level** (Gottesman, Lemma 14.5 for an `FT(C)` built
from gadgets): the decoded rectangles of every realization and every truncation. The compiled
circuit is assumed to have at least one physical system. -/
noncomputable def decSim [Nonempty B'] : DecSim C' blk' C Λ Le Lg where
  e := H.e
  dec r Bd :=
    H.decWitness r.real (fun _ => Classical.choice (nonempty_of_trace_pi r.real.env_trace)) Bd

end SegLevel

end HilbertMB
