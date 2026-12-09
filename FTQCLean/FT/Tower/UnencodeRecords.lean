/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.UnencodeSoundLevel
import FTQCLean.FT.Tower.Noiseless.OutBlock

/-!
# The records of the copies of the decoding gadget

Soundness of unencoding at level `n` (`Gadgets.Unenc.isUnencodingSound_lev`) asks, at every level
below `n`, that the record of every copy of the decoding gadget in a run of nonzero probability,
corrected by the flip of the tracked frame of its input block, lie in the additivity set `RU` of
the certificate `Gadgets.Unenc.IsDecoding` (Gottesman, `arXiv:1310.2984v3`, Section 6,
lines 449–502). This file derives that hypothesis from two certificates on single fragments, as
`Gadgets.IsLogical.SupportedIn.recordsIdeal` derives the analogous hypothesis of the threshold
theorem:

* logical gadgets `H : G.IsLogical`, which give the state of every output block at the end of the
  encoded circuit: the encoder `H.enc f` with the tracked frame `f`
  (`Gadgets.IsLogical.placeAlong_blockAt_mulVec_compile_eq_zero`);
* `Gadgets.Unenc.SupportedIn H RU`: a record of the decoding gadget at which its branch operator
  does not annihilate the encoded input `H.enc f`, with fresh ancillas, lies in `RU` after the
  correction by the flip of `f`.

The branch operator of one step of unencoding factors as the copy of the decoding gadget on the
output qubit `o`, after the encoded circuit, up to the copies of the other output qubits, which
act on disjoint qubits (`Gadgets.Unenc.locOp_step_mulVec_eq_zero`). A record of nonzero
probability therefore has a copy record at which the branch of the decoding gadget on the output
block is nonzero, and that branch vanishes unless the branch on the encoded input does.

## Main definitions

* `FTQCLean.Tower.Gadgets.Unenc.inEnc`: the encoded input of the decoding gadget.
* `FTQCLean.Tower.Gadgets.Unenc.SupportedIn`: the records of the decoding gadget on encoded
  inputs.

## Main statements

* `FTQCLean.Tower.Gadgets.Unenc.SupportedIn.mem_step`: the records of the copies of one step.
* `FTQCLean.Tower.Gadgets.Unenc.SupportedIn.mem_lev`: the record hypothesis of
  `Gadgets.Unenc.isUnencodingSound_lev` at every level.
-/

open Finset Matrix

set_option linter.unusedSectionVars false

namespace FTQCLean.Tower

open Noiseless

namespace Gadgets.Unenc

/-- A sum over the configurations of `α ⊕ β` whose summand vanishes unless the configuration is
`0` on `β` is the sum over the configurations of `α`, extended by `0`. -/
theorem sum_eq_sum_elim_zero {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (F : (α ⊕ β → F2) → ℂ) (hF : ∀ a, (∃ u, a (Sum.inr u) ≠ 0) → F a = 0) :
    ∑ a, F a = ∑ b : α → F2, F (Sum.elim b 0) := by
  rw [← (Equiv.sumArrowEquivProdArrow α β F2).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single 0]
  · rfl
  · intro c _ hc
    obtain ⟨u, hu⟩ := Function.ne_iff.1 hc
    exact hF _ ⟨u, hu⟩
  · simp

/-- **An operator on a block and fresh ancillas, after an operator on the block's register.** Let
`e` place a block `B` and ancillas `A` into a register `E ⊕ R`, the block into `E` along `β` and
the ancillas into `R`. If every operator `z, b ↦ M (z, c) (b, 0)` of the block, for a fixed
configuration `c` of the ancillas, annihilates `K |0…0⟩` when placed along `β`, then `M` placed
along `e` annihilates `K |0…0⟩ ⊗ |0…0⟩`. -/
theorem placeAlong_mulVec_placeAlong_inl_eq_zero {E R B A : Type} [Fintype E] [DecidableEq E]
    [Fintype R] [DecidableEq R] [Fintype B] [Fintype A]
    (β : B ↪ E) (e : B ⊕ A ↪ E ⊕ R) (he₁ : ∀ b, e (Sum.inl b) = Sum.inl (β b))
    (he₂ : ∀ a, ∃ r, e (Sum.inr a) = Sum.inr r) (K : Matrix (E → F2) (E → F2) ℂ)
    (M : Matrix (B ⊕ A → F2) (B ⊕ A → F2) ℂ)
    (hM : ∀ c : A → F2, ManyBody.placeAlong (X := fun _ : E => F2) β
      (Matrix.of fun z b => M (Sum.elim z c) (Sum.elim b 0)) *ᵥ (K *ᵥ Pi.single 0 1) = 0) :
    ManyBody.placeAlong (X := fun _ : E ⊕ R => F2) e M *ᵥ
      (ManyBody.placeAlong (X := fun _ : E ⊕ R => F2) Function.Embedding.inl K *ᵥ
        Pi.single 0 1) = 0 := by
  classical
  funext σ
  rw [ManyBody.placeAlong_mulVec_apply, Pi.zero_apply, sum_eq_sum_elim_zero]
  swap
  · rintro a ⟨u, hu⟩
    obtain ⟨r, hr⟩ := he₂ u
    have hne : Function.extend e a σ (Sum.inr r) ≠ 0 := by
      rwa [← hr, e.injective.extend_apply]
    rw [placeAlong_mulVec_single, ite_eq_right_iff.2 fun h =>
      absurd (h (Sum.inr r) fun x hx => Sum.inl_ne_inr hx) hne, mul_zero]
  set c : A → F2 := fun u => σ (e (Sum.inr u))
  by_cases hK : ∀ w, (∀ x, Sum.inl x ≠ w) → (∀ u, e u ≠ w) → σ w = 0
  · have hcomp : ∀ b : B → F2, Function.extend e (Sum.elim b 0) σ ∘ Sum.inl =
        Function.extend β b (σ ∘ Sum.inl) := by
      intro b
      funext x
      by_cases hx : ∃ b', β b' = x
      · obtain ⟨b', rfl⟩ := hx
        rw [Function.comp_apply, β.injective.extend_apply, ← he₁, e.injective.extend_apply]
        rfl
      · rw [Function.comp_apply, Function.extend_apply' _ _ _ hx, Function.extend_apply']
        · rfl
        rintro ⟨u, hu⟩
        rcases u with b' | a
        · exact hx ⟨b', Sum.inl_injective ((he₁ b').symm.trans hu)⟩
        · obtain ⟨r, hr⟩ := he₂ a
          exact Sum.inr_ne_inl (hr.symm.trans hu)
    have hcond : ∀ b : B → F2, ∀ w, (∀ u, Sum.inl u ≠ w) →
        Function.extend e (Sum.elim b 0) σ w = 0 := by
      intro b w hw
      by_cases hwe : ∃ u, e u = w
      · obtain ⟨u, rfl⟩ := hwe
        rw [e.injective.extend_apply]
        rcases u with b' | a
        · exact absurd (he₁ b').symm (hw _)
        · rfl
      · rw [Function.extend_apply' _ _ _ hwe]
        exact hK w hw fun u hu => hwe ⟨u, hu⟩
    have hσe : σ ∘ e = Sum.elim ((σ ∘ Sum.inl) ∘ β) c := by
      funext u
      rcases u with b | a
      · rw [Function.comp_apply, he₁]
        rfl
      · rfl
    have h1 := congrFun (hM c) (σ ∘ Sum.inl)
    rw [ManyBody.placeAlong_mulVec_apply, Pi.zero_apply] at h1
    rw [← h1]
    refine sum_congr rfl fun b _ => ?_
    rw [placeAlong_mulVec_single]
    split_ifs with h
    · exact congrArg₂ (· * ·) (congrArg (fun y => M y (Sum.elim b 0)) hσe)
        (congrArg (K *ᵥ Pi.single 0 1) (hcomp b))
    · exact absurd (hcond b) h
  · push Not at hK
    obtain ⟨w, hw, hwe, hσ⟩ := hK
    refine sum_eq_zero fun b _ => ?_
    have hne : ¬∀ v, (∀ u, Sum.inl u ≠ v) → Function.extend e (Sum.elim b 0) σ v = 0 :=
      fun h => hσ (by
        have := h w hw
        rwa [Function.extend_apply' _ _ _ fun ⟨u, hu⟩ => hwe u hu] at this)
    rw [placeAlong_mulVec_single]
    split_ifs with h
    · exact absurd h hne
    · rw [mul_zero]

variable {G : Gadgets} (U : G.Unenc)

/-- **The encoded input of the decoding gadget**: the block encoded by `E`, the ancillas in
`|0⟩`. -/
noncomputable def inEnc (E : Matrix (G.B → F2) F2 ℂ) :
    Matrix (G.B ⊕ U.UAnc → F2) (Unit → F2) ℂ :=
  encLoc (fun _ : Unit => Sum.inl) Sum.inr fun _ => E

/-- **The records of the decoding gadget on encoded inputs** (Gottesman `1310.2984v3`,
Section 6, lines 449–502; the analogue for the decoding gadget of `Gadgets.IsLogical.SupportedIn`):
a record `r` of the decoding gadget at which its branch operator does not annihilate the block
encoded with the frame `f`, with fresh ancillas, corrected by the flip of `f`, lies in `RU`. It
is a statement about the one fixed fragment of the decoding gadget, on the finitely many frames of
one block. -/
structure SupportedIn (H : G.IsLogical) (RU : Set (U.frag.Loc → F2)) : Prop where
  /-- The records on the encoded inputs, corrected by the flip of the frame, lie in `RU`. -/
  mem : ∀ f r, U.frag.locOp r * U.inEnc (H.enc f) ≠ 0 → r + U.frag.flipIn (extendInl f) 0 ∈ RU

variable {U}

/-- The entries of the branch operator of the decoding gadget on an encoded input. -/
theorem mul_inEnc_apply (M : Matrix (G.B ⊕ U.UAnc → F2) (G.B ⊕ U.UAnc → F2) ℂ)
    (E : Matrix (G.B → F2) F2 ℂ) (y : G.B ⊕ U.UAnc → F2) (w : Unit → F2) :
    (M * U.inEnc E) y w = ∑ b : G.B → F2, M y (Sum.elim b 0) * E b (w ()) := by
  rw [Matrix.mul_apply, sum_eq_sum_elim_zero]
  · refine sum_congr rfl fun b _ => ?_
    simp [inEnc, encLoc]
  · rintro a ⟨u, hu⟩
    simp only [inEnc, encLoc]
    rw [ite_eq_right fun h => hu (h u), zero_mul, mul_zero]

variable {Out O : Type} [Fintype O] [DecidableEq O]

/-- **The copy of the decoding gadget on the output block of `o`**, after the encoded circuit:
an operator `M` on the qubits of the copy that annihilates the encoded input with the tracked
frame of the block annihilates the branch of the encoded circuit with fresh copy qubits. -/
theorem placeAlong_copyEmb_mulVec_eq_zero (H : G.IsLogical) {Y : OutCirc Out O}
    (hY : Y.circ.frag.WellFormed) (o : O) (hact : ∃ L, Y.out o ∈ (Y.circ.frag.op L).support)
    (hnm : ∀ L, Y.out o ∈ (Y.circ.frag.op L).support → ¬(Y.circ.frag.op L).kind.IsMeas)
    (s₁ : G.EncLoc Y.circ → F2) (M : Matrix (G.B ⊕ U.UAnc → F2) (G.B ⊕ U.UAnc → F2) ℂ)
    (hM : M * U.inEnc (H.enc ((decState s₁ Y.circ.frag.order).1 (Y.out o))) = 0) :
    ManyBody.placeAlong (X := fun _ : (U.step Y).circ.Q => F2) (U.copyEmb Y o) M *ᵥ
      (ManyBody.placeAlong (X := fun _ : (U.step Y).circ.Q => F2) Function.Embedding.inl
        ((G.compile Y.circ).frag.locOp s₁) *ᵥ vac (U.step Y).circ.Q) = 0 := by
  refine placeAlong_mulVec_placeAlong_inl_eq_zero
    (blockAt (Anc := Y.circ.Loc × (G.GAnc ⊕ Fin 2 × G.EAnc)) (Y.out o)) (U.copyEmb Y o)
    (U.copyEmb_inl Y o) (fun a => ⟨_, U.copyEmb_inr Y o a⟩) _ M fun c => ?_
  refine H.placeAlong_blockAt_mulVec_compile_eq_zero hY s₁ hact hnm _ ?_
  ext z w
  have h := congrFun (congrFun hM (Sum.elim z c)) fun _ => w
  rw [mul_inEnc_apply] at h
  simpa [Matrix.mul_apply] using h

variable (U) in
/-- **The copy of the decoding gadget of `o` as an operator**: the product of the branch operators
of its locations in `U.step Y` is the branch operator of the decoding gadget placed on its
qubits. -/
theorem prod_locCopy_eq (Y : OutCirc Out O) (o : O) (s : (U.step Y).circ.frag.Loc → F2) :
    ((U.frag.order.map (U.locCopy Y o)).map fun l =>
        instrMat ((U.step Y).circ.frag.op l).instr (s l)).reverse.prod =
      ManyBody.placeAlong (X := fun _ : (U.step Y).circ.Q => F2) (U.copyEmb Y o)
        (U.frag.locOp fun y => s (U.locCopy Y o y)) := by
  rw [List.map_map, Frag.locOp, ← ManyBody.placeAlongHom_apply, ← List.map_reverse,
    ← List.map_reverse, map_list_prod, List.map_map]
  congr 2
  funext y
  simp only [Function.comp_apply, ManyBody.placeAlongHom_apply]
  exact Op.locMat_map (U.copyEmb Y o) (U.frag.op y) _

/-- **The branch of one step of unencoding vanishes** when the decoding gadget, at the record of
the copy of `o`, annihilates the encoded input with the tracked frame of the output block of
`o`. -/
theorem locOp_step_mulVec_eq_zero (H : G.IsLogical) {Y : OutCirc Out O}
    (hY : Y.circ.frag.WellFormed) (o : O) (hact : ∃ L, Y.out o ∈ (Y.circ.frag.op L).support)
    (hnm : ∀ L, Y.out o ∈ (Y.circ.frag.op L).support → ¬(Y.circ.frag.op L).kind.IsMeas)
    (s : (U.step Y).circ.frag.Loc → F2)
    (hM : U.frag.locOp (fun y => s (U.locCopy Y o y)) *
      U.inEnc (H.enc ((decState (G := G) (fun l => s (Sum.inl l)) Y.circ.frag.order).1
        (Y.out o))) = 0) :
    (U.step Y).circ.frag.locOp s *ᵥ vac (U.step Y).circ.Q = 0 := by
  obtain ⟨pfx, sfx, hord, hps⟩ := U.exists_order_step Y o
  have hc : Commute
      ((pfx.map fun l => instrMat ((U.step Y).circ.frag.op l).instr (s l)).reverse.prod)
      (((U.frag.order.map (U.locCopy Y o)).map fun l =>
        instrMat ((U.step Y).circ.frag.op l).instr (s l)).reverse.prod) := by
    rw [prod_locCopy_eq]
    refine Commute.list_prod_left _ _ fun x hx => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hx)
    obtain ⟨o', ho', z, rfl⟩ := hps a (List.mem_append_left _ ha)
    refine Op.commute_locMat_placeAlong _ _ _ (Finset.disjoint_left.2 fun q hq hq' => ?_) _
    obtain ⟨b, -, rfl⟩ := mem_map.1 hq'
    exact U.copyEmb_notMem_support Y ho' z b hq
  rw [(U.stepBlock Y).locOp_eq s, hord, List.filter_append, List.filter_append,
    List.filter_append, List.filter_eq_nil_iff.2 fun a ha => ?_,
    List.filter_eq_self.2 fun a ha => ?_, List.filter_eq_self.2 fun a ha => ?_,
    List.filter_eq_self.2 fun a ha => ?_, List.nil_append]
  · simp only [List.map_append, List.reverse_append, List.prod_append]
    rw [← hc.eq]
    simp only [← mulVec_mulVec]
    have h : ManyBody.placeAlong (X := fun _ : (U.step Y).circ.Q => F2) (U.copyEmb Y o)
        (U.frag.locOp fun y => s (U.locCopy Y o y)) *ᵥ
        (ManyBody.placeAlong (X := fun _ : (U.step Y).circ.Q => F2) (U.stepBlock Y).qubit
          ((G.compile Y.circ).frag.locOp (s ∘ (U.stepBlock Y).loc)) *ᵥ
            vac (U.step Y).circ.Q) = 0 :=
      placeAlong_copyEmb_mulVec_eq_zero H hY o hact hnm (fun l => s (Sum.inl l)) _ hM
    rw [prod_locCopy_eq, h, mulVec_zero, mulVec_zero]
  · obtain ⟨o', -, z, rfl⟩ := hps a (List.mem_append_right _ ha)
    simp only [stepBlock, Bool.not_eq_eq_eq_not, Bool.not_true]
    exact decide_eq_false_iff_not.2 (by rintro ⟨_, hb⟩; exact Sum.inl_ne_inr hb)
  · obtain ⟨y, -, rfl⟩ := List.mem_map.1 ha
    simp only [stepBlock, Bool.not_eq_eq_eq_not, Bool.not_true]
    exact decide_eq_false_iff_not.2 (by rintro ⟨_, hb⟩; exact Sum.inl_ne_inr hb)
  · obtain ⟨o', -, z, rfl⟩ := hps a (List.mem_append_left _ ha)
    simp only [stepBlock, Bool.not_eq_eq_eq_not, Bool.not_true]
    exact decide_eq_false_iff_not.2 (by rintro ⟨_, hb⟩; exact Sum.inl_ne_inr hb)
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
    simp only [stepBlock, Bool.not_eq_eq_eq_not, Bool.not_true]
    exact fun h => decide_eq_false_iff_not.1 h ⟨x, rfl⟩

/-- **The records of the copies of one step of unencoding** (Gottesman `1310.2984v3`, Section 6,
lines 449–502): for logical gadgets `H`, a decoding gadget whose records on encoded inputs lie in
`RU` (`SupportedIn`), and a well-formed circuit `Y` whose output qubits are acted on and never
measured, the record of the copy of every output qubit in a run of one step of unencoding of
nonzero probability, corrected by the flip of the tracked frame of its input block, lies in
`RU`. -/
theorem SupportedIn.mem_step {H : G.IsLogical} {RU : Set (U.frag.Loc → F2)}
    (hUS : U.SupportedIn H RU) {Y : OutCirc Out O} (hY : Y.circ.frag.WellFormed)
    (hact : ∀ o, ∃ L, Y.out o ∈ (Y.circ.frag.op L).support)
    (hnm : ∀ o L, Y.out o ∈ (Y.circ.frag.op L).support → ¬(Y.circ.frag.op L).kind.IsMeas)
    (s : (U.step Y).circ.frag.Loc → F2) (hs : (U.step Y).circ.frag.recLaw s ≠ 0) (o : O) :
    (fun y => s (U.locCopy Y o y)) + U.frag.flipIn (extendInl
      ((decState (G := G) (fun l => s (Sum.inl l)) Y.circ.frag.order).1 (Y.out o))) 0 ∈ RU := by
  refine hUS.mem _ _ fun hM => hs ?_
  rw [Frag.recLaw_eq_nsq, locOp_step_mulVec_eq_zero H hY o (hact o) (hnm o) s hM]
  simp [nsq]

variable (U) (X : OutCirc Out O)

/-- **The record hypothesis of unencoding at every level** (Gottesman `1310.2984v3`, Section 6,
lines 449–502): the hypothesis `hRU` of `Gadgets.Unenc.isUnencodingSound_lev`, at every level,
from logical gadgets `H`, the certificate `SupportedIn` of the decoding gadget, and
well-formedness of the gadgets, the decoding gadget and the logical circuit, whose output qubits
are acted on and never measured. -/
theorem SupportedIn.mem_lev {H : G.IsLogical} {RU : Set (U.frag.Loc → F2)}
    (hUS : U.SupportedIn H RU) (hG : G.IsWellFormed) (hUW : U.IsWellFormed)
    (hX : X.circ.frag.WellFormed) (hXout : ∀ o, ∃ L, X.out o ∈ (X.circ.frag.op L).support)
    (hmeas : ∀ o L, X.out o ∈ (X.circ.frag.op L).support → ¬ (X.circ.frag.op L).kind.IsMeas)
    (k : ℕ) (s : (U.lev X (k + 1)).circ.frag.Loc → F2)
    (hs : (U.lev X (k + 1)).circ.frag.recLaw s ≠ 0) (o : O) :
    (fun y => s (U.locCopy (U.lev X k) o y)) + U.frag.flipIn (extendInl
      ((decState (G := G) (fun l => s (Sum.inl l)) (U.lev X k).circ.frag.order).1
        ((U.lev X k).out o))) 0 ∈ RU :=
  hUS.mem_step (U.wellFormed_lev X hG hUW hX hXout hmeas k)
    (U.exists_out_mem_support X hUW hXout k) (U.not_isMeas_of_out_mem X hmeas hUW.out_not_meas k)
    s hs o

end Gadgets.Unenc

end FTQCLean.Tower
