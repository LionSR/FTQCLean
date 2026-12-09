/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSSBellPrep

/-!
# The encoded Bell pair of an arbitrary CSS code in the unencoding tower

Gottesman (`arXiv:1310.2984v3`, Section 6, lines 441–449) takes the ancillas of a teleported gate
to be encoded Bell pairs, `|0̄0̄⟩ + |1̄1̄⟩` on two blocks of the code. For every CSS code `C` on the
qubits `Q` this file builds a preparation of that state without measurement (`cssBell`), a
fragment on `Q ⊕ Q` with both blocks as outputs, and proves, once for all CSS codes, the
hypothesis `h0` of the unencoding tower: every `Z`-type input error propagates into the stabilizer
group of the encoded Bell pair (`CSSCode.bellStab`), so its `Z` sector lies in the graph subspace
`graphStab H C_Z id` for every `H` vanishing on `C_X^⊥`.

The circuit is our choice (the source only asks for some preparation): with pivot bases
(`PivotBasis`) `D₁` of `C_Z^⊥` and `D₂` of `C_X`, prepare `|+⟩` on the pivots of each block and
`|0⟩` on the other qubits, run on each block the controlled-NOT gates from a pivot `p` to the
non-pivots `j` with `(vec p)_j = 1`, and end with a transversal controlled-NOT from the first block
to the second. Before the transversal gate the first block is the CSS state with `X` stabilizers
`C_Z^⊥` and `Z` stabilizers `C_Z` (the state `|+̄⟩^{⊗k}`), the second the CSS state with `X`
stabilizers `C_X` and `Z` stabilizers `C_X^⊥` (the state `|0̄⟩^{⊗k}`); a `Z`-type input error
becomes such a stabilizer on each block (`PivotBasis.encX_mem`, `PivotBasis.encZ_mem`), and the
transversal gate carries the pair of stabilizer groups into the stabilizer group of the encoded
Bell pair (`CSSBell.propagate_transPairs_mem_bellStab`). No finite computation is involved.

## Main definitions

* `FTQCLean.Tower.CSSBell.ops`: the operations of the preparation for two pivot bases.
* `FTQCLean.Tower.cssBell`: the preparation of the encoded Bell pair of a CSS code.

## Main statements

* `FTQCLean.Tower.cssBell_mem_bellStab_of_x`, `FTQCLean.Tower.cssBell_mem_bellStab`: every
  `Z`-type input error, in particular every single-qubit `Z` error, propagates to the stabilizer
  group of the encoded Bell pair.
* `FTQCLean.Tower.cssBell_h0`: the hypothesis `h0` of the unencoding tower for the graph subspace
  of the identity correction.
* `FTQCLean.Tower.cssBell_wellFormed`, `FTQCLean.Tower.cssBell_out_mem`,
  `FTQCLean.Tower.cssBell_not_isMeas`: the circuit hypotheses of the tower.
-/

open Finset Matrix CircuitMemory

namespace FTQCLean.Tower

namespace CSSBell

variable {R : Type} [DecidableEq R]

/-! ### Propagation through the encoding networks -/

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The propagation of an error through a list of operations. -/
def propagate (ops : List (Op R)) (v : Symp R F2) : Symp R F2 :=
  ops.foldl (fun e o => o.act e) v

theorem propagate_append (l₁ l₂ : List (Op R)) (v : Symp R F2) :
    propagate (l₁ ++ l₂) v = propagate l₂ (propagate l₁ v) :=
  List.foldl_append

/-- The controlled-NOT gates of the encoding network of a pivot basis on the block `e`. -/
def blockPairs {V : LinearCode F2 Q} (D : PivotBasis V) (e : Q ↪ R) : Finset (R × R) :=
  D.pairs.map (e.prodMap e)

/-- The transversal controlled-NOT from the first block to the second. -/
def transPairs : Finset ((Q ⊕ Q) × (Q ⊕ Q)) :=
  univ.map ⟨fun q => (.inl q, .inr q), fun _ _ h => Sum.inl_injective (congrArg Prod.fst h)⟩

omit [DecidableEq Q] in
theorem sum_transPairs (g : (Q ⊕ Q) × (Q ⊕ Q) → F2) :
    ∑ pr ∈ (transPairs : Finset ((Q ⊕ Q) × (Q ⊕ Q))), g pr = ∑ q, g (.inl q, .inr q) := by
  rw [transPairs, sum_map]
  rfl

variable {V : LinearCode F2 Q} (D : PivotBasis V)

theorem sum_blockPairs_snd (e : Q ↪ R) (f : R → F2) (j : Q) :
    ∑ pr ∈ blockPairs D e, (if pr.2 = e j then f pr.1 else 0) =
      ∑ p, if p ∈ D.piv ∧ j ∉ D.piv ∧ D.vec p j = 1 then f (e p) else 0 := by
  rw [blockPairs, sum_map, PivotBasis.pairs, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_eq_single j]
  · simp
  · intro j' _ hj'
    simp [hj']
  · simp

theorem sum_blockPairs_fst (e : Q ↪ R) (f : R → F2) (p : Q) :
    ∑ pr ∈ blockPairs D e, (if pr.1 = e p then f pr.2 else 0) =
      ∑ j, if p ∈ D.piv ∧ j ∉ D.piv ∧ D.vec p j = 1 then f (e j) else 0 := by
  rw [blockPairs, sum_map, PivotBasis.pairs, sum_filter, Fintype.sum_prod_type,
    sum_eq_single p]
  · simp
  · intro p' _ hp'
    refine sum_eq_zero fun j _ => ?_
    simp [hp']
  · simp

/-- **The encoding network of a pivot basis on one block**: on the block it acts by
`PivotBasis.encX` and `PivotBasis.encZ`, elsewhere it does nothing. -/
theorem propagate_net_blockPairs (e : Q ↪ R) (u : Symp R F2) :
    (∀ j, propagate (net (blockPairs D e)) u (.inl (e j)) =
      D.encX (fun q => u (.inl (e q))) j) ∧
    (∀ p, propagate (net (blockPairs D e)) u (.inr (e p)) =
      D.encZ (fun q => u (.inr (e q))) p) ∧
    ∀ a, (∀ q, e q ≠ a) → propagate (net (blockPairs D e)) u (.inl a) = u (.inl a) ∧
      propagate (net (blockPairs D e)) u (.inr a) = u (.inr a) := by
  have hs : ∀ pr ∈ blockPairs D e,
      (fun a => ∃ p ∈ D.piv, e p = a) pr.1 ∧ ¬ (fun a => ∃ p ∈ D.piv, e p = a) pr.2 := by
    intro pr h
    obtain ⟨⟨p, j⟩, hpj, rfl⟩ := mem_map.1 h
    obtain ⟨hp, hj, -⟩ := (mem_filter.1 hpj).2
    exact ⟨⟨p, hp, rfl⟩, fun ⟨p', hp', he⟩ => hj (e.injective he ▸ hp')⟩
  rw [propagate, foldl_net (fun a => ∃ p ∈ D.piv, e p = a) _ hs]
  refine ⟨fun j => ?_, fun p => ?_, fun a ha => ⟨?_, ?_⟩⟩
  · rw [Symp.mk_inl, sum_blockPairs_snd D e (fun a => u (.inl a)) j]
    rfl
  · rw [Symp.mk_inr, sum_blockPairs_fst D e (fun a => u (.inr a)) p]
    rfl
  · rw [Symp.mk_inl, sum_eq_zero, add_zero]
    intro pr h
    obtain ⟨⟨p, j⟩, -, rfl⟩ := mem_map.1 h
    simp [ha j]
  · rw [Symp.mk_inr, sum_eq_zero, add_zero]
    intro pr h
    obtain ⟨⟨p, j⟩, -, rfl⟩ := mem_map.1 h
    simp [ha p]

omit [Fintype Q] [DecidableEq Q] in
private theorem add_add_self_F2 (a b : Q → F2) : b + (a + b) = a := by
  funext q
  simp only [Pi.add_apply]
  rw [add_comm (a q), CharTwo.add_cancel_left]

omit [Fintype Q] [DecidableEq Q] in
private theorem add_self_add_F2 (a b : Q → F2) : b + a + a = b := by
  funext q
  simp only [Pi.add_apply]
  rw [CharTwo.add_cancel_right]

/-- **The transversal controlled-NOT makes the encoded Bell pair**: if before it the first block
has `X` part in `C_Z^⊥` and `Z` part in `C_Z`, and the second block `X` part in `C_X` and `Z` part
in `C_X^⊥`, then after it the error lies in the stabilizer group of the encoded Bell pair. -/
theorem propagate_transPairs_mem_bellStab (C : CSSCode Q) (w : Symp (Q ⊕ Q) F2)
    (h1 : fstBlock (Symp.x w) ∈ C.C_Z.dual) (h2 : sndBlock (Symp.x w) ∈ C.C_X)
    (h3 : fstBlock (Symp.z w) ∈ C.C_Z) (h4 : sndBlock (Symp.z w) ∈ C.C_X.dual) :
    propagate (net transPairs) w ∈ C.bellStab := by
  have hs : ∀ pr ∈ (transPairs : Finset ((Q ⊕ Q) × (Q ⊕ Q))),
      (fun a : Q ⊕ Q => a.isLeft = true) pr.1 ∧ ¬ (fun a : Q ⊕ Q => a.isLeft = true) pr.2 := by
    intro pr h
    obtain ⟨q, -, rfl⟩ := mem_map.1 h
    exact ⟨rfl, Bool.false_ne_true⟩
  rw [propagate, foldl_net (fun a : Q ⊕ Q => a.isLeft = true) _ hs, CSSCode.mem_bellStab]
  set w' := Symp.mk (fun a => w (.inl a) +
      ∑ pr ∈ (transPairs : Finset ((Q ⊕ Q) × (Q ⊕ Q))), if pr.2 = a then w (.inl pr.1) else 0)
    (fun a => w (.inr a) + ∑ pr ∈ (transPairs : Finset ((Q ⊕ Q) × (Q ⊕ Q))),
      if pr.1 = a then w (.inr pr.2) else 0) with hw'
  have e1 : fstBlock (Symp.z w') = fstBlock (Symp.z w) + sndBlock (Symp.z w) := by
    funext q
    simp [hw', sum_transPairs, fstBlock_apply, sndBlock_apply]
  have e2 : sndBlock (Symp.z w') = sndBlock (Symp.z w) := by
    funext q
    simp [hw', sum_transPairs, sndBlock_apply]
  have e3 : fstBlock (Symp.x w') = fstBlock (Symp.x w) := by
    funext q
    simp [hw', sum_transPairs, fstBlock_apply]
  have e4 : sndBlock (Symp.x w') = sndBlock (Symp.x w) + fstBlock (Symp.x w) := by
    funext q
    simp [hw', sum_transPairs, fstBlock_apply, sndBlock_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1]
    exact C.C_X.dual.add_mem (C.C_Z_le_C_X_dual h3) h4
  · rw [e1, e2, add_add_self_F2]
    exact h3
  · rw [e3]
    exact h1
  · rw [e4, e3, add_self_add_F2]
    exact h2


/-! ### The preparation -/

/-- **The operations of the preparation of the encoded Bell pair** for pivot bases `D₁`, `D₂` of
the codes of the two blocks: preparations of `|+⟩` on the pivots and `|0⟩` elsewhere, the
encoding network of each block, and the transversal controlled-NOT from the first block to the
second. -/
noncomputable def ops {V₁ V₂ : LinearCode F2 Q} (D₁ : PivotBasis V₁) (D₂ : PivotBasis V₂) :
    List (Op (Q ⊕ Q)) :=
  (univ : Finset (Q ⊕ Q)).toList.map (prepAt (D₁.piv.disjSum D₂.piv)) ++
    (net (blockPairs D₁ (Function.Embedding.inl)) ++ net (blockPairs D₂ (Function.Embedding.inr)) ++
      net transPairs)

/-- **Every `Z`-type input error propagates into the encoded Bell pair** for pivot bases of
`C_Z^⊥` and `C_X`. -/
theorem propagate_ops_mem_bellStab (C : CSSCode Q) (D₁ : PivotBasis C.C_Z.dual)
    (D₂ : PivotBasis C.C_X) (v : Symp (Q ⊕ Q) F2) (hv : Symp.x v = 0) :
    propagate (ops D₁ D₂) v ∈ C.bellStab := by
  have hv0 : ∀ a, v (.inl a) = 0 := fun a => congrFun hv a
  simp only [ops, propagate_append]
  set v₁ := propagate ((univ : Finset (Q ⊕ Q)).toList.map (prepAt (D₁.piv.disjSum D₂.piv))) v
    with hv₁def
  have hv₁ : v₁ = Symp.mk
      (fun a => if a ∈ D₁.piv.disjSum D₂.piv then v (.inr a) else v (.inl a))
      (fun a => if a ∈ D₁.piv.disjSum D₂.piv then v (.inl a) else v (.inr a)) := by
    rw [hv₁def, propagate, foldl_prepAt _ _ (nodup_toList _)]
    simp
  obtain ⟨a₁, b₁, c₁⟩ := propagate_net_blockPairs D₁ Function.Embedding.inl v₁
  set v₂ := propagate (net (blockPairs D₁ Function.Embedding.inl)) v₁ with hv₂
  obtain ⟨a₂, b₂, c₂⟩ := propagate_net_blockPairs D₂ Function.Embedding.inr v₂
  set v₃ := propagate (net (blockPairs D₂ Function.Embedding.inr)) v₂ with hv₃
  have hne₁ : ∀ q : Q, ∀ q' : Q, Function.Embedding.inr q' ≠ (Sum.inl q : Q ⊕ Q) :=
    fun _ _ h => Sum.inr_ne_inl h
  have hne₂ : ∀ q : Q, ∀ q' : Q, Function.Embedding.inl q' ≠ (Sum.inr q : Q ⊕ Q) :=
    fun _ _ h => Sum.inl_ne_inr h
  refine propagate_transPairs_mem_bellStab C v₃ ?_ ?_ ?_ ?_
  · have e : fstBlock (Symp.x v₃) = D₁.encX (fun q => v₁ (.inl (.inl q))) := by
      funext q
      rw [fstBlock_apply, Symp.x_apply, (c₂ _ (hne₁ q)).1]
      exact a₁ q
    rw [e]
    refine D₁.encX_mem fun j hj => ?_
    simp [hv₁, hj, hv0]
  · have e : sndBlock (Symp.x v₃) = D₂.encX (fun q => v₂ (.inl (.inr q))) := by
      funext q
      exact a₂ q
    rw [e]
    refine D₂.encX_mem fun j hj => ?_
    rw [(c₁ _ (hne₂ j)).1]
    simp [hv₁, hj, hv0]
  · have e : fstBlock (Symp.z v₃) = D₁.encZ (fun q => v₁ (.inr (.inl q))) := by
      funext q
      rw [fstBlock_apply, Symp.z_apply, (c₂ _ (hne₁ q)).2]
      exact b₁ q
    rw [e]
    have h := D₁.encZ_mem (z := fun q => v₁ (.inr (.inl q))) fun p hp => by simp [hv₁, hp, hv0]
    rwa [LinearCode.dual_dual] at h
  · have e : sndBlock (Symp.z v₃) = D₂.encZ (fun q => v₂ (.inr (.inr q))) := by
      funext q
      exact b₂ q
    rw [e]
    refine D₂.encZ_mem fun p hp => ?_
    rw [(c₁ _ (hne₂ p)).2]
    simp [hv₁, hp, hv0]

end CSSBell

open CSSBell

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **The preparation of the encoded Bell pair of a CSS code** (Gottesman `1310.2984v3`,
Section 6, lines 441–449; the circuit is our choice): the fragment of `CSSBell.ops` for chosen
pivot bases of `C_Z^⊥` and `C_X`, with both blocks as outputs. It has no measurement. -/
noncomputable def cssBell (C : CSSCode Q) : OutCirc Unit (Q ⊕ Q) where
  circ :=
    { Q := Q ⊕ Q
      frag := Frag.ofOps (CSSBell.ops (PivotBasis.nonempty C.C_Z.dual).some
        (PivotBasis.nonempty C.C_X).some)
      post := fun _ => () }
  out := Function.Embedding.refl _

variable (C : CSSCode Q)

theorem comap_cssBell_out (w : Symp (cssBell C).circ.Q F2) :
    Symp.comap (cssBell C).out w = w := by
  funext i
  rcases i with q | q <;> rfl

/-- **Every `Z`-type input error of the preparation propagates to the stabilizer group of the
encoded Bell pair** (Gottesman `1310.2984v3`, Section 6, lines 441–449). -/
theorem cssBell_mem_bellStab_of_x (v : Symp (cssBell C).circ.Q F2) (hv : Symp.x v = 0) :
    Symp.comap (cssBell C).out ((cssBell C).circ.frag.outFrame v 0) ∈ C.bellStab := by
  rw [comap_cssBell_out]
  exact (congrArg (· ∈ C.bellStab) (Frag.outFrame_ofOps _ v)).mpr
    (propagate_ops_mem_bellStab C _ _ v hv)

/-- **Every single-qubit `Z` error at the input of the preparation propagates to the stabilizer
group of the encoded Bell pair** (Gottesman `1310.2984v3`, Section 6, lines 441–449), the
hypothesis of `OutCirc.h0_bellStab_of_zAt`. -/
theorem cssBell_mem_bellStab (q : (cssBell C).circ.Q) :
    Symp.comap (cssBell C).out ((cssBell C).circ.frag.outFrame (zAt q) 0) ∈ C.bellStab :=
  cssBell_mem_bellStab_of_x C _ (x_zAt q)

/-- **The hypothesis at level `0` for the encoded Bell pair of any CSS code** (link 7 of the
constant-overhead chain; Gottesman `1310.2984v3`, Section 6, lines 441–502): for every `H`
vanishing on `C_X^⊥`, the `Z` sector of the final error on the outputs of every `Z`-type input
error lies in `graphStab H C_Z id`. -/
theorem cssBell_h0 {ρ : Type*} [Fintype ρ] {H : Matrix ρ Q F2}
    (hH : ∀ z ∈ C.C_X.dual, H *ᵥ z = 0) :
    ∀ v : Symp (cssBell C).circ.Q F2, Symp.x v = 0 →
      zSector (Symp.comap (cssBell C).out ((cssBell C).circ.frag.outFrame v 0)) ∈
        graphStab H C.C_Z LinearMap.id :=
  (cssBell C).h0_bellStab_of_zAt C hH (cssBell_mem_bellStab C)

theorem mem_rest_ops {V₁ V₂ : LinearCode F2 Q} (D₁ : PivotBasis V₁) (D₂ : PivotBasis V₂)
    {o : Op (Q ⊕ Q)}
    (h : o ∈ net (blockPairs D₁ (Function.Embedding.inl)) ++
      net (blockPairs D₂ (Function.Embedding.inr)) ++ net transPairs) :
    ¬ o.kind.IsPrep ∧ ¬ o.kind.IsMeas := by
  simp only [List.mem_append] at h
  rcases h with (h | h) | h <;> exact kind_net h

/-- **The preparation is well formed**: every qubit is prepared once, first, and never
measured. -/
theorem cssBell_wellFormed : (cssBell C).circ.frag.WellFormed :=
  wellFormed_prep_append _ _ (nodup_toList _) (fun q => mem_toList.2 (mem_univ q)) _
    fun _ h => mem_rest_ops _ _ h

/-- **Every output qubit of the preparation is acted on.** -/
theorem cssBell_out_mem : ∀ o, ∃ L, (cssBell C).out o ∈ ((cssBell C).circ.frag.op L).support :=
  exists_mem_support_prep_append _ _ (fun q => mem_toList.2 (mem_univ q)) _

/-- **The preparation has no measurement.** -/
theorem cssBell_not_isMeas : ∀ o L, (cssBell C).out o ∈ ((cssBell C).circ.frag.op L).support →
    ¬ ((cssBell C).circ.frag.op L).kind.IsMeas := by
  intro _ L _
  have hL : ((cssBell C).circ.frag.op L) ∈ CSSBell.ops (PivotBasis.nonempty C.C_Z.dual).some
      (PivotBasis.nonempty C.C_X).some := List.getElem_mem _
  rcases List.mem_append.1 hL with h | h
  · obtain ⟨a, _, e⟩ := List.mem_map.1 h
    rw [← e]
    exact not_isMeas_prepAt _ _
  · exact (mem_rest_ops _ _ h).2

end FTQCLean.Tower
