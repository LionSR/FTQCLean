/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Compiled.CompileReorder
import FTQCLean.FT.Generic.Compiled.CompileDecode
import FTQCLean.FT.Generic.Compiled.DecSim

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

namespace Compile

section Decode

variable {B B' W Lb Lb' Rb Eb : Type} [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B']
  [Fintype W] [DecidableEq W] [Fintype Lb] [DecidableEq Lb] [Fintype Lb'] [DecidableEq Lb']
  [Fintype Rb] [DecidableEq Rb] [Fintype Eb] [DecidableEq Eb]
  (Q : BlockCode (W → Lb') Lb Rb) (eb : B' ≃ B × W) (e₀ : W → Eb)

omit [DecidableEq B] in
/-- Decoding commutes with the conjugate transpose. -/
theorem dconj_conjTranspose (X : Matrix ((B' → Lb') × (B' → Eb)) ((B' → Lb') × (B' → Eb)) ℂ) :
    dconj Q eb e₀ Xᴴ = (dconj Q eb e₀ X)ᴴ := by
  simp only [dconj, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

omit [DecidableEq B] in
/-- Decoding is additive over finite sums. -/
theorem dconj_sum {ι : Type*} (s : Finset ι)
    (X : ι → Matrix ((B' → Lb') × (B' → Eb)) ((B' → Lb') × (B' → Eb)) ℂ) :
    dconj Q eb e₀ (∑ i ∈ s, X i) = ∑ i ∈ s, dconj Q eb e₀ (X i) := by
  simp only [dconj, Matrix.mul_sum, Matrix.sum_mul]

omit [DecidableEq B] in
/-- Decoding sends zero to zero. -/
theorem dconj_zero : dconj Q eb e₀ 0 = 0 := by
  simp only [dconj, Matrix.mul_zero, Matrix.zero_mul]

/-- **Decoding commutes with a memory-controlled instrument**: the decoded state after the
instrument is the state after the decoded instrument applied to the decoded state. -/
theorem dconj_step_uni {M I : Type} [Fintype M] [DecidableEq M] [Fintype I]
    (op : M → I → Matrix ((B' → Lb') × (B' → Eb)) ((B' → Lb') × (B' → Eb)) ℂ)
    (nxt : M → I → M) (ρ : M → Matrix ((B' → Lb') × (B' → Eb)) ((B' → Lb') × (B' → Eb)) ℂ)
    (m' : M) :
    dconj Q eb e₀ ((CKFam.uni I op nxt).step ρ m') =
      (CKFam.uni I (fun m p => dconj Q eb e₀ (op m p)) nxt).step
        (fun m => dconj Q eb e₀ (ρ m)) m' := by
  change dconj Q eb e₀ (∑ m, ∑ i : I, if nxt m i = m' then op m i * ρ m * (op m i)ᴴ else 0) =
    ∑ m, ∑ i : I, if nxt m i = m' then
      dconj Q eb e₀ (op m i) * dconj Q eb e₀ (ρ m) * (dconj Q eb e₀ (op m i))ᴴ else 0
  rw [dconj_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [dconj_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · rw [dconj_mul, dconj_mul, dconj_conjTranspose]
  · exact dconj_zero Q eb e₀

/-- The decoded register with the environments of a block carried in its syndrome register,
regrouped as the decoded register without environments times the environments of the physical
systems. -/
def regD (eb : B' ≃ B × W) (Lb Rb E : Type) :
    (B → Lb) × (B → Rb × (W → E)) ≃ ((B → Lb) × (B → Rb)) × (B' → E) :=
  (EnvCode.eD B (W → E) Lb Rb).trans (Equiv.prodCongr (Equiv.refl _) (cur eb E))

omit [DecidableEq B] [DecidableEq B'] in
/-- **The \*-decoder of the compiled circuit is the \*-decoder of the register times the identity
on the environments**, regrouped. -/
theorem wd_eq_gd : wd Q eb e₀ =
    (gd Q eb ⊗ₖ (1 : Matrix (B' → Eb) (B' → Eb) ℂ)).submatrix (regD eb Lb Rb Eb) id := by
  ext ⟨x, q⟩ ⟨σ, e⟩
  simp [wd, gd, BlockCode.gDec_envExt, regD, regE, Matrix.one_apply, Equiv.eq_symm_apply]

omit [DecidableEq B] [DecidableEq B'] [DecidableEq W] [Fintype Lb] [DecidableEq Lb] [Fintype Rb]
  [Fintype Eb] in
/-- An operator on the logical register, with the identity on the syndrome registers and the
environments, regrouped. -/
theorem kronecker_one_eq_submatrix (P : Matrix (B → Lb) (B → Lb) ℂ) :
    P ⊗ₖ (1 : Matrix (B → Rb × (W → Eb)) (B → Rb × (W → Eb)) ℂ) =
      ((P ⊗ₖ (1 : Matrix (B → Rb) (B → Rb) ℂ)) ⊗ₖ (1 : Matrix (B' → Eb) (B' → Eb) ℂ)).submatrix
        (regD eb Lb Rb Eb) (regD eb Lb Rb Eb) := by
  have h : (1 : Matrix (B → Rb × (W → Eb)) (B → Rb × (W → Eb)) ℂ) =
      ((1 : Matrix (B → Rb) (B → Rb) ℂ) ⊗ₖ (1 : Matrix (B' → Eb) (B' → Eb) ℂ)).submatrix
        ((BlockCode.pairEquiv B Rb (W → Eb)).trans (Equiv.prodCongr (Equiv.refl _) (cur eb Eb)))
        ((BlockCode.pairEquiv B Rb (W → Eb)).trans (Equiv.prodCongr (Equiv.refl _) (cur eb Eb))) :=
          by
    rw [one_kronecker_one, submatrix_one_equiv]
  rw [h]
  ext ⟨x, q⟩ ⟨x', q'⟩
  simp only [submatrix_apply, kroneckerMap_apply, regD, Equiv.trans_apply, Equiv.prodCongr_apply,
    Prod.map, mul_assoc]
  rfl

omit [DecidableEq B'] in
/-- **Decoding an operator on the logical register**: conjugating it, with the identity on the
syndrome registers and the environments, back by the \*-decoder of the compiled circuit gives
its conjugate by the \*-decoder of the register, with the identity on the environments. -/
theorem conjTranspose_wd_mul_kronecker_mul_wd (P : Matrix (B → Lb) (B → Lb) ℂ) :
    (wd Q eb e₀)ᴴ * (P ⊗ₖ (1 : Matrix (B → Rb × (W → Eb)) (B → Rb × (W → Eb)) ℂ)) *
        wd Q eb e₀ =
      ((gd Q eb)ᴴ * (P ⊗ₖ (1 : Matrix (B → Rb) (B → Rb) ℂ)) * gd Q eb) ⊗ₖ
        (1 : Matrix (B' → Eb) (B' → Eb) ℂ) := by
  classical
  rw [wd_eq_gd, kronecker_one_eq_submatrix eb, conjTranspose_submatrix, submatrix_mul_equiv,
    submatrix_mul_equiv, submatrix_id_id, conjTranspose_kronecker, conjTranspose_one,
    ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]

end Decode

/-- The trace of an operator on a register and an auxiliary register against the indicator of
a set of basis states of the first register is its diagonal summed over that set and over the
auxiliary register. -/
theorem trace_diagonal_kronecker_one_mul {X S : Type} [Fintype X] [DecidableEq X] [Fintype S]
    [DecidableEq S] (p : X → Prop) [DecidablePred p] (A : Matrix (X × S) (X × S) ℂ) :
    ((diagonal fun x => if p x then (1 : ℂ) else 0) ⊗ₖ (1 : Matrix S S ℂ) * A).trace =
      ∑ x with p x, ∑ s, A (x, s) (x, s) := by
  rw [← diagonal_one, diagonal_kronecker_diagonal, trace, Fintype.sum_prod_type,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp [diagonal_mul, *]

end Compile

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
    rw [CMCircuit.runMem_append, H.mdec_runMem_of_isEC _ hkp, CMCircuit.runMem_append,
      H.gad_upd_unit, H.mdec_runMem_of_isEC _ hmv]
  exact key _

omit [Fintype M'] [DecidableEq M'] in
/-- **The decoded rectangle of `j` as an instrument on the decoded memory**: given the memory
`d`, the decoded paths through the rectangle from the memory chosen for the instrument that `d`
selects at `j`, updating the memory as `j` with the label of the path. -/
theorem decRect_loc_step (j : Fin (n + 2))
    (σ : M → Matrix ((B → Lb) × (B → Rb × (W → Eb))) ((B → Lb) × (B → Rb × (W → Eb))) ℂ) :
    ((H.decRect r e₀ Bd).loc j).step σ =
      (CKFam.uni (r.toViewRealization.PIdx (rectList H.e Λ Bd j))
        (fun d p => dconj H.code H.eb e₀ (r.toViewRealization.pOp (rectList H.e Λ Bd j)
          (H.canon (C.rep j (C.gate j d))) p))
        fun d p => C.upd j d (H.rectLab r Bd j (C.rep j (C.gate j d), p))).step σ := by
  funext d
  refine Finset.sum_congr rfl fun d' _ => ?_
  change ∑ q : M × r.toViewRealization.PIdx (rectList H.e Λ Bd j),
      (if C.upd j d' (H.rectLab r Bd j q) = d then
        H.rectOp r e₀ Bd j d' q * σ d' * (H.rectOp r e₀ Bd j d' q)ᴴ else 0) =
    ∑ p : r.toViewRealization.PIdx (rectList H.e Λ Bd j),
      (if C.upd j d' (H.rectLab r Bd j (C.rep j (C.gate j d'), p)) = d then
        dconj H.code H.eb e₀ (r.toViewRealization.pOp (rectList H.e Λ Bd j)
          (H.canon (C.rep j (C.gate j d'))) p) * σ d' *
        (dconj H.code H.eb e₀ (r.toViewRealization.pOp (rectList H.e Λ Bd j)
          (H.canon (C.rep j (C.gate j d'))) p))ᴴ else 0)
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (C.rep j (C.gate j d'))]
  · refine Finset.sum_congr rfl fun p _ => ?_
    simp only [rectOp, ↓reduceIte]
  · intro m _ hm
    refine Finset.sum_eq_zero fun p _ => ?_
    simp only [rectOp, hm, ↓reduceIte, Matrix.zero_mul, ite_self]
  · exact fun h => absurd (Finset.mem_univ _) h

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
  have hop : ∀ m', (fun p => dconj H.code H.eb e₀
      (r.toViewRealization.pOp (rectList H.e Λ Bd j) m' p)) = fun p => dconj H.code H.eb e₀
      (r.toViewRealization.pOp (rectList H.e Λ Bd j)
        (H.canon (C.rep j (C.gate j (H.mdec m')))) p) :=
    fun m' => funext fun p => by
      rw [H.pOp_rect_congr r Bd j (by rw [H.mdec_canon, C.gate_rep]) p]
  have h1 := MemTower.fibreSum_step_uni H.mdec
    (op := fun m' p => dconj H.code H.eb e₀ (r.toViewRealization.pOp (rectList H.e Λ Bd j) m' p))
    (nxt := r.toViewRealization.pNxt (rectList H.e Λ Bd j))
    (opD := fun d p => dconj H.code H.eb e₀
      (r.toViewRealization.pOp (rectList H.e Λ Bd j) (H.canon (C.rep j (C.gate j d))) p))
    (nxtD := fun d p => C.upd j d (H.rectLab r Bd j (C.rep j (C.gate j d), p))) hop
    (H.mdec_pNxt_rect r Bd j) fun m' => dconj H.code H.eb e₀ (ρ m')
  rw [decRect_loc_step]
  refine Eq.trans (funext fun d => Finset.sum_congr rfl fun m' _ => ?_) h1
  exact dconj_step_uni H.code H.eb e₀ _ _ ρ m'

/-- **The state of the decoded rectangles** after the first `k` of them: for the memory `d`, the
sum over the memories decoding to `d` of the decoded states of the realization after the
rectangles of the first `k` locations. -/
theorem decRect_state_eq (k : ℕ) (hk : k ≤ n + 2) (d : M) :
    (H.decRect r e₀ Bd).state (C.inState ⊗ₖ H.env0 r) k d =
      ∑ m' with H.mdec m' = d, dconj H.code H.eb e₀
        (listComp (fun j => listComp (fun y => (r.toViewRealization.loc y).step)
            (rectList H.e Λ Bd j)) ((List.finRange (n + 2)).take k)
          (Pi.single C'.m0 r.toViewRealization.toRealization.initState) m') := by
  induction k generalizing d with
  | zero =>
    rw [CMCircuit.DecRect.state_zero]
    simp only [List.take_zero, listComp_nil, id]
    by_cases hd : d = C.m0
    · subst hd
      rw [Pi.single_eq_same, Finset.sum_eq_single C'.m0]
      · rw [Pi.single_eq_same, H.dconj_initState]
      · intro m' _ hm'
        rw [Pi.single_eq_of_ne hm', dconj_zero]
      · exact fun h => (h (Finset.mem_filter.2 ⟨Finset.mem_univ _, H.mdec_m0⟩)).elim
    · rw [Pi.single_eq_of_ne hd]
      refine (Finset.sum_eq_zero fun m' hm' => ?_).symm
      have hm : m' ≠ C'.m0 := by
        rintro rfl
        exact hd ((Finset.mem_filter.1 hm').2.symm.trans H.mdec_m0)
      rw [Pi.single_eq_of_ne hm, dconj_zero]
  | succ k ih =>
    have hlt : k < n + 2 := by omega
    have htake : (List.finRange (n + 2)).take (k + 1) =
        (List.finRange (n + 2)).take k ++ [⟨k, hlt⟩] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hlt),
        List.getElem_finRange]
      rfl
    rw [CMCircuit.DecRect.state_succ, CMCircuit.DecRect.locN_of_lt _ hlt, funext (ih (by omega)),
      htake, listComp_append, listComp_cons, listComp_nil, Function.id_comp,
      r.toViewRealization.listComp_loc_eq_uni]
    exact (congrFun (H.fibre_step_rect r e₀ Bd ⟨k, hlt⟩ _) d).symm

omit [Fintype M] [DecidableEq M] [Fintype M'] [DecidableEq M'] in
/-- **The readout of a decoded operator**: its diagonal summed over the syndrome registers and
the logical readouts with outcome `o` from the decoded memory `d` is the diagonal of the operator
summed over the environments and the physical readouts with outcome `o`. -/
theorem sum_dconj_read (d : M) (o : Out)
    (Z : Matrix ((B' → Lb') × (B' → Eb)) ((B' → Lb') × (B' → Eb)) ℂ) :
    ∑ x with C.read d x = o, ∑ s, dconj H.code H.eb e₀ Z (x, s) (x, s) =
      ∑ σ with H.rd d σ = o, ∑ e, Z (σ, e) (σ, e) := by
  refine (trace_diagonal_kronecker_one_mul (fun x => C.read d x = o) _).symm.trans
    (Eq.trans ?_ (trace_diagonal_kronecker_one_mul (fun σ => H.rd d σ = o) Z))
  rw [dconj, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, conjTranspose_wd_mul_kronecker_mul_wd, ← H.read_dec]

/-- **The decoded rectangles have the outcome distribution of the realization.** -/
theorem decRect_out_eq (o : Out) :
    ∑ m, ∑ x with C.read m x = o, ∑ s,
        ((H.decRect r e₀ Bd).state (C.inState ⊗ₖ H.env0 r) (n + 2) m (x, s) (x, s)).re =
      r.toViewRealization.out o := by
  have hst : ∀ m, (H.decRect r e₀ Bd).state (C.inState ⊗ₖ H.env0 r) (n + 2) m =
      ∑ m' with H.mdec m' = m,
        dconj H.code H.eb e₀ (r.toViewRealization.toRealization.state (n' + 2) m') := by
    intro m
    rw [H.decRect_state_eq r e₀ Bd (n + 2) le_rfl m, List.take_of_length_le (by simp),
      H.state_eq_listComp_rect r Bd]
  set Y := r.toViewRealization.toRealization.state (n' + 2)
  have h1 : ∀ m, ∑ x with C.read m x = o, ∑ s,
      ((H.decRect r e₀ Bd).state (C.inState ⊗ₖ H.env0 r) (n + 2) m (x, s) (x, s)).re =
        ∑ m' with H.mdec m' = m,
          (∑ x with C.read (H.mdec m') x = o, ∑ s,
            dconj H.code H.eb e₀ (Y m') (x, s) (x, s)).re := by
    intro m
    simp only [hst, Matrix.sum_apply, Complex.re_sum]
    rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m' hm' => ?_
    rw [(Finset.mem_filter.1 hm').2]
  change _ = ∑ m', ∑ σ with C'.read m' σ = o, ∑ e, (Y m' (σ, e) (σ, e)).re
  rw [Finset.sum_congr rfl fun m _ => h1 m, Finset.sum_fiberwise]
  refine Finset.sum_congr rfl fun m' _ => ?_
  rw [H.sum_dconj_read e₀, Complex.re_sum]
  simp only [Complex.re_sum, H.read_eq]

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
