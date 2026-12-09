/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSSBellPrep

/-!
# Preparations of CSS states and the ancillas of sector-preserving teleported gates

Gottesman (`arXiv:1310.2984v3`, Section 6, lines 441–443) performs a gate `U` by teleporting the
data through the encoded state `(I ⊗ U)(|00⟩ + |11⟩)` on two blocks of the code, and for `k`
logical qubits per block through `(I ⊗ U) ⊗ (I ⊗ I)^{k-1} (|00⟩ + |11⟩)^{⊗ k}`, with `U` acting on
two logical qubits of one block for a two-qubit gate between them (also FGL `arXiv:1808.03821`,
Section 4, the item on a controlled-NOT within one block). The chain of teleported gates sees an
ancilla through the graph subspace `CircuitMemory.graphStab H S L` of the Pauli-frame correction
`L` of the gate. This file gives one preparation serving every linear `L`.

For any binary code `V` on any finite set of qubits `R`, `cssState V` prepares `|+⟩` on the pivots
of a pivot basis of `V` and `|0⟩` elsewhere and runs the controlled-NOT network of that basis
(`FTQCLean/FT/Tower/CSSBellPrep.lean`). Every `Z`-type input error propagates to an operator
with `X` part in `V` and `Z` part in `V^⊥` (`cssState_mem`): at frame level the output is the
CSS state with `X` stabilizers `V` and `Z` stabilizers `V^⊥`. Taking `R = Q ⊕ Q` and
`V = (graphStab H S L)^⊥` gives `cssGate H S L`, whose `Z` sector satisfies the hypothesis `h0`
of the unencoding tower for `graphStab H S L`, for every linear `L` (`cssGate_h0`).

For the identity correction, `H` with kernel exactly `C_X^⊥` and `S = C_Z`, the `X` stabilizers
`(graphStab H C_Z id)^⊥` are those of the encoded Bell pair (`dual_graphStab_id`), and every
`Z`-type input error propagates into `CSSCode.bellStab` (`cssGate_id_mem_bellStab`): at frame
level `cssGate H C_Z id` is the preparation of the encoded Bell pair, the ancilla of the identity
gate. The first gate beyond the identity is the logical controlled-NOT between two logical qubits
of one block (`logicalCnotZ`), which is not the identity once both logical operators are nonzero
(`logicalCnotZ_ne_id`).

**Scope restriction (frame level):** the statements concern the propagation of Pauli errors.
That `cssGate H C_Z L` prepares the state `(I ⊗ Ū)|Φ̄⟩` for the logical Clifford gate `Ū` whose
action on `Z`-type operators is `L` is a statement about states, which is not proved here
(`docs/paper-gaps/gottesman_unencoding.tex`).

## Main definitions

* `FTQCLean.Tower.cssState`: the preparation of the CSS state of a binary code.
* `FTQCLean.Tower.cssGate`: the ancilla of the teleported gate with correction `L`.
* `FTQCLean.Tower.logicalCnotZ`: the action of a logical controlled-NOT on `Z`-type operators.

## Main statements

* `FTQCLean.Tower.cssState_mem`: `X` part in `V`, `Z` part in `V^⊥`.
* `FTQCLean.Tower.cssState_wellFormed`, `FTQCLean.Tower.cssState_out_mem`,
  `FTQCLean.Tower.cssState_not_isMeas`: the circuit hypotheses of the tower.
* `FTQCLean.Tower.cssGate_h0`: the hypothesis `h0` for `graphStab H S L`, for every linear `L`.
* `FTQCLean.Tower.dual_graphStab_id`, `FTQCLean.Tower.cssGate_id_mem_bellStab`: the
  specialization to the encoded Bell pair.
* `FTQCLean.Tower.logicalCnotZ_mem`: the logical controlled-NOT preserves the `Z` stabilizers.
* `FTQCLean.Tower.logicalCnotZ_ne_id`: it is not the identity for nonzero `xt` and `zc`.
-/

open Finset Matrix CircuitMemory

namespace FTQCLean.Tower

namespace CSSGate

open CSSBell

variable {R : Type} [Fintype R] [DecidableEq R]

/-- **The operations of the preparation of the CSS state of a binary code** for a pivot basis
`D` of the code: preparations of `|+⟩` on the pivots and `|0⟩` elsewhere, followed by the
controlled-NOT gates from each pivot `p` to the non-pivots `j` with `(vec p)_j = 1`. -/
noncomputable def ops {V : LinearCode F2 R} (D : PivotBasis V) : List (Op R) :=
  (univ : Finset R).toList.map (prepAt D.piv) ++ net (blockPairs D (Function.Embedding.refl R))

/-- **Every `Z`-type input error propagates to `X` part in the code and `Z` part in its dual.** -/
theorem propagate_ops_mem {V : LinearCode F2 R} (D : PivotBasis V) (v : Symp R F2)
    (hv : Symp.x v = 0) :
    Symp.x (propagate (ops D) v) ∈ V ∧ Symp.z (propagate (ops D) v) ∈ V.dual := by
  have hv0 : ∀ a, v (.inl a) = 0 := fun a => congrFun hv a
  rw [ops, propagate_append]
  set v₁ := propagate ((univ : Finset R).toList.map (prepAt D.piv)) v with hv₁def
  have hv₁ : v₁ = Symp.mk (fun a => if a ∈ D.piv then v (.inr a) else v (.inl a))
      (fun a => if a ∈ D.piv then v (.inl a) else v (.inr a)) := by
    rw [hv₁def, propagate, foldl_prepAt _ _ (nodup_toList _)]
    simp
  obtain ⟨a₁, b₁, -⟩ := propagate_net_blockPairs D (Function.Embedding.refl R) v₁
  have ex : Symp.x (propagate (net (blockPairs D (Function.Embedding.refl R))) v₁) =
      D.encX (fun q => v₁ (.inl q)) := funext fun j => a₁ j
  have ez : Symp.z (propagate (net (blockPairs D (Function.Embedding.refl R))) v₁) =
      D.encZ (fun q => v₁ (.inr q)) := funext fun p => b₁ p
  rw [ex, ez]
  exact ⟨D.encX_mem fun j hj => by simp [hv₁, hj, hv0],
    D.encZ_mem fun p hp => by simp [hv₁, hp, hv0]⟩

theorem mem_rest_ops {V : LinearCode F2 R} (D : PivotBasis V) {o : Op R}
    (h : o ∈ net (blockPairs D (Function.Embedding.refl R))) :
    ¬ o.kind.IsPrep ∧ ¬ o.kind.IsMeas :=
  kind_net h

end CSSGate

open CSSBell

section State

variable {R : Type} [Fintype R] [DecidableEq R]

/-- **The preparation of the CSS state of a binary code** `V` (the circuit is our choice): the
fragment of `CSSGate.ops` for a chosen pivot basis of `V`, with every qubit as an output. At
frame level its output is the CSS state with `X` stabilizers `V` and `Z` stabilizers `V^⊥`
(`cssState_mem`). It has no measurement. -/
noncomputable def cssState (V : LinearCode F2 R) : OutCirc Unit R where
  circ :=
    { Q := R
      frag := Frag.ofOps (CSSGate.ops (PivotBasis.nonempty V).some)
      post := fun _ => () }
  out := Function.Embedding.refl _

variable (V : LinearCode F2 R)

theorem comap_cssState_out (w : Symp (cssState V).circ.Q F2) :
    Symp.comap (cssState V).out w = w := by
  funext i
  rcases i with q | q <;> rfl

/-- **Every `Z`-type input error of the preparation of the CSS state of `V` propagates to an
operator with `X` part in `V` and `Z` part in `V^⊥`**: a stabilizer of the CSS state with `X`
stabilizers `V` and `Z` stabilizers `V^⊥`. -/
theorem cssState_mem (v : Symp (cssState V).circ.Q F2) (hv : Symp.x v = 0) :
    Symp.x (Symp.comap (cssState V).out ((cssState V).circ.frag.outFrame v 0)) ∈ V ∧
      Symp.z (Symp.comap (cssState V).out ((cssState V).circ.frag.outFrame v 0)) ∈ V.dual := by
  have e : (cssState V).circ.frag.outFrame v 0 =
      propagate (CSSGate.ops (PivotBasis.nonempty V).some) v :=
    Frag.outFrame_ofOps _ v
  rw [comap_cssState_out, e]
  exact CSSGate.propagate_ops_mem _ v hv

/-- **The preparation of a CSS state is well formed**: every qubit is prepared once, first, and
never measured. -/
theorem cssState_wellFormed : (cssState V).circ.frag.WellFormed :=
  wellFormed_prep_append _ _ (nodup_toList _) (fun q => mem_toList.2 (mem_univ q)) _
    fun _ h => CSSGate.mem_rest_ops _ h

/-- **Every output qubit of the preparation of a CSS state is acted on.** -/
theorem cssState_out_mem :
    ∀ o, ∃ L, (cssState V).out o ∈ ((cssState V).circ.frag.op L).support :=
  exists_mem_support_prep_append _ _ (fun q => mem_toList.2 (mem_univ q)) _

/-- **The preparation of a CSS state has no measurement.** -/
theorem cssState_not_isMeas :
    ∀ o L, (cssState V).out o ∈ ((cssState V).circ.frag.op L).support →
      ¬ ((cssState V).circ.frag.op L).kind.IsMeas := by
  intro _ L _
  have hL : ((cssState V).circ.frag.op L) ∈ CSSGate.ops (PivotBasis.nonempty V).some :=
    List.getElem_mem _
  rcases List.mem_append.1 hL with h | h
  · obtain ⟨a, _, e⟩ := List.mem_map.1 h
    rw [← e]
    exact not_isMeas_prepAt _ _
  · exact (CSSGate.mem_rest_ops _ h).2

end State

/-! ### The ancilla of a teleported gate with a linear correction -/

section Gate

variable {Q : Type} [Fintype Q] [DecidableEq Q] {ρ : Type*} [Fintype ρ]

/-- **The ancilla of the teleported gate with Pauli-frame correction `L`** (Gottesman
`1310.2984v3`, Section 6, lines 441–443; the circuit is our choice): the preparation of the CSS
state on two blocks with `X` stabilizers `(graphStab H S L)^⊥` and `Z` stabilizers
`graphStab H S L`.

**Scope restriction (frame level):** that for `S = C_Z` this is the state `(I ⊗ Ū)|Φ̄⟩` of the
logical Clifford gate `Ū` acting on `Z`-type operators by `L` is not proved; see the module
docstring. -/
noncomputable abbrev cssGate (H : Matrix ρ Q F2) (S : Submodule F2 (Q → F2))
    (L : (Q → F2) →ₗ[F2] (Q → F2)) : OutCirc Unit (Q ⊕ Q) :=
  cssState (LinearCode.dual (graphStab H S L))

/-- **The hypothesis at level `0` for every linear correction** (link 7 of the constant-overhead
chain; Gottesman `1310.2984v3`, Section 6, lines 441–502): the `Z` sector of the final error on
the outputs of every `Z`-type input error of `cssGate H S L` lies in `graphStab H S L`. No
hypothesis on `H`, `S` or `L` is needed: the `Z` stabilizers of the prepared state are
`((graphStab H S L)^⊥)^⊥ = graphStab H S L`. -/
theorem cssGate_h0 (H : Matrix ρ Q F2) (S : Submodule F2 (Q → F2))
    (L : (Q → F2) →ₗ[F2] (Q → F2)) :
    ∀ v : Symp (cssGate H S L).circ.Q F2, Symp.x v = 0 →
      zSector (Symp.comap (cssGate H S L).out ((cssGate H S L).circ.frag.outFrame v 0)) ∈
        graphStab H S L := by
  intro v hv
  exact (LinearCode.dual_dual _).le (cssState_mem _ v hv).2

omit [DecidableEq Q] in
/-- **For the identity correction the `X` stabilizers are those of the encoded Bell pair**: if
the kernel of `H` is exactly `C_X^⊥` (as for the `X` check matrix of `C`), the dual of
`graphStab H C_Z id` is the `X` part of `CSSCode.bellStab`, the vectors `(c, d)` with
`c ∈ C_Z^⊥` and `c + d ∈ C_X`. -/
theorem dual_graphStab_id (C : CSSCode Q) {H : Matrix ρ Q F2}
    (hH : ∀ z, H *ᵥ z = 0 ↔ z ∈ C.C_X.dual) :
    LinearCode.dual (graphStab H C.C_Z LinearMap.id) =
      C.C_Z.dual.comap fstBlock ⊓ C.C_X.comap (sndBlock + fstBlock) := by
  ext e
  simp only [Submodule.mem_inf, Submodule.mem_comap, LinearMap.add_apply]
  constructor
  · intro he
    have hd : sndBlock e ∈ C.C_Z.dual := by
      refine LinearCode.mem_dual.2 fun s hs => ?_
      have e1 : fstBlock (Sum.elim 0 s : Q ⊕ Q → F2) = 0 := rfl
      have e2 : sndBlock (Sum.elim 0 s : Q ⊕ Q → F2) = s := rfl
      have hmem : (Sum.elim 0 s : Q ⊕ Q → F2) ∈ graphStab H C.C_Z LinearMap.id := by
        refine ⟨?_, ?_⟩
        · rw [e1, mulVec_zero]
        · rw [e1, e2, map_zero, add_zero]
          exact hs
      have h := LinearCode.mem_dual.1 he _ hmem
      rw [CSSCode.dotProduct_blocks, e1, e2, zero_dotProduct, zero_add] at h
      exact h
    have hcd : sndBlock e + fstBlock e ∈ C.C_X := by
      rw [← LinearCode.dual_dual C.C_X]
      refine LinearCode.mem_dual.2 fun a ha => ?_
      have e1 : fstBlock (Sum.elim a a : Q ⊕ Q → F2) = a := rfl
      have e2 : sndBlock (Sum.elim a a : Q ⊕ Q → F2) = a := rfl
      have hmem : (Sum.elim a a : Q ⊕ Q → F2) ∈ graphStab H C.C_Z LinearMap.id := by
        refine ⟨by rw [e1]; exact (hH a).2 ha, ?_⟩
        rw [e1, e2, LinearMap.id_apply, show a + a = 0 from
          funext fun q => CharTwo.add_self_eq_zero (a q)]
        exact C.C_Z.zero_mem
      have h := LinearCode.mem_dual.1 he _ hmem
      rw [CSSCode.dotProduct_blocks, e1, e2] at h
      rw [dotProduct_add, add_comm]
      exact h
    refine ⟨?_, hcd⟩
    have hc : fstBlock e = (sndBlock e + fstBlock e) - sndBlock e := by abel
    rw [hc]
    exact C.C_Z.dual.sub_mem (C.orth hcd) hd
  · rintro ⟨hc, hcd⟩
    refine LinearCode.mem_dual.2 fun x hx => ?_
    rw [CSSCode.dotProduct_blocks]
    exact CSSCode.dotProduct_pair_eq_zero C.C_Z_le_C_X_dual ((hH _).1 hx.1) hx.2 hc hcd

/-- **For the identity correction `cssGate` prepares the encoded Bell pair at frame level**: if
the kernel of `H` is exactly `C_X^⊥`, every `Z`-type input error of `cssGate H C_Z id`
propagates into the stabilizer group `CSSCode.bellStab` of the encoded Bell pair. For
`hgp H₁ H₂` the kernel condition holds for the `X` check matrix
(`CSSCode.hgp_cssGate_id_mem_bellStab`). -/
theorem cssGate_id_mem_bellStab (C : CSSCode Q) {H : Matrix ρ Q F2}
    (hH : ∀ z, H *ᵥ z = 0 ↔ z ∈ C.C_X.dual) (v : Symp (cssGate H C.C_Z LinearMap.id).circ.Q F2)
    (hv : Symp.x v = 0) :
    Symp.comap (cssGate H C.C_Z LinearMap.id).out
      ((cssGate H C.C_Z LinearMap.id).circ.frag.outFrame v 0) ∈ C.bellStab := by
  obtain ⟨hx, hz⟩ := cssState_mem _ v hv
  have hx' := (dual_graphStab_id C hH).le hx
  have hz' := (LinearCode.dual_dual _).le hz
  simp only [Submodule.mem_inf, Submodule.mem_comap, LinearMap.add_apply] at hx'
  rw [CSSCode.mem_bellStab]
  exact ⟨(hH _).1 hz'.1, hz'.2, hx'.1, hx'.2⟩

end Gate

/-! ### The logical controlled-NOT within one block -/

section Cnot

variable {Q : Type} [Fintype Q]

/-- **The action of a logical controlled-NOT on `Z`-type operators** (Gottesman `1310.2984v3`,
Section 6, line 443, a two-qubit gate on two logical qubits of one block; FGL `1808.03821`,
Section 4, a controlled-NOT within one block): for the logical `X` operator `xt` of the target
and the logical `Z` operator `zc` of the control, `a ↦ a + (xt ⬝ᵥ a) zc`.

The orientation follows from the Heisenberg action of the controlled-NOT, `Z_t ↦ Z_c Z_t` and
`Z_c ↦ Z_c`: a `Z`-type operator `a` carries the logical `Z` of the target exactly when it
anticommutes with its logical `X`, that is when `xt ⬝ᵥ a = 1`, and then the gate adds the
logical `Z` of the control (`logicalCnotZ_apply_of_dotProduct_eq_one`). In the teleported gate,
a `Z`-type error `a` on the measured block, read as a shift of the Bell measurement outcome, is
compensated on the output block by `a + (xt ⬝ᵥ a) zc`: a logical `Z` on the target becomes the
logical `Z` on both the control and the target. -/
def logicalCnotZ (xt zc : Q → F2) : (Q → F2) →ₗ[F2] (Q → F2) where
  toFun a := a + (xt ⬝ᵥ a) • zc
  map_add' a b := by
    simp only [dotProduct_add, add_smul]
    abel
  map_smul' c a := by
    simp only [dotProduct_smul, smul_eq_mul, smul_add, mul_smul, RingHom.id_apply]

theorem logicalCnotZ_apply (xt zc a : Q → F2) : logicalCnotZ xt zc a = a + (xt ⬝ᵥ a) • zc :=
  rfl

/-- `Z̄_t ↦ Z̄_c Z̄_t`: an operator anticommuting with the logical `X` of the target gains the
logical `Z` of the control. -/
theorem logicalCnotZ_apply_of_dotProduct_eq_one {xt zc a : Q → F2} (h : xt ⬝ᵥ a = 1) :
    logicalCnotZ xt zc a = a + zc := by
  rw [logicalCnotZ_apply, h, one_smul]

/-- `Z̄_c ↦ Z̄_c`: an operator commuting with the logical `X` of the target is unchanged. -/
theorem logicalCnotZ_apply_of_dotProduct_eq_zero {xt zc a : Q → F2} (h : xt ⬝ᵥ a = 0) :
    logicalCnotZ xt zc a = a := by
  rw [logicalCnotZ_apply, h, zero_smul, add_zero]

/-- **The logical controlled-NOT preserves the `Z` stabilizers**: the logical `X` operator `xt`
of the target commutes with every `Z` stabilizer, `xt ∈ S^⊥`, so every element of `S` is
fixed. -/
theorem logicalCnotZ_mem {S : LinearCode F2 Q} {xt : Q → F2} (hx : xt ∈ S.dual) (zc : Q → F2) :
    ∀ s ∈ S, logicalCnotZ xt zc s ∈ S := by
  intro s hs
  rw [logicalCnotZ_apply_of_dotProduct_eq_zero]
  · exact hs
  · rw [dotProduct_comm]
    exact LinearCode.mem_dual.1 hx s hs

/-- **The logical controlled-NOT is not the identity** once the logical `X` operator `xt` of the
target and the logical `Z` operator `zc` of the control are nonzero: an operator `a` with
`xt ⬝ᵥ a = 1` is sent to `a + zc ≠ a`. -/
theorem logicalCnotZ_ne_id {xt zc : Q → F2} (hxt : xt ≠ 0) (hzc : zc ≠ 0) :
    logicalCnotZ xt zc ≠ LinearMap.id := by
  classical
  intro h
  obtain ⟨q, hq⟩ := Function.ne_iff.1 hxt
  have hq1 : xt q = 1 := by
    rcases F2.eq_zero_or_eq_one (xt q) with h0 | h1
    · exact absurd h0 hq
    · exact h1
  have hd : xt ⬝ᵥ Pi.single q 1 = 1 := by rw [dotProduct_single, mul_one, hq1]
  have e := LinearMap.congr_fun h (Pi.single q 1)
  rw [logicalCnotZ_apply_of_dotProduct_eq_one hd, LinearMap.id_apply] at e
  exact hzc (by simpa using e)

end Cnot

end FTQCLean.Tower
