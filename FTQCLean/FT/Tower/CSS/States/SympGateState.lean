/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSS.States.GateState
import FTQCLean.FT.ConstantOverhead.Protocol.BlockPair

/-!
# The ancillas of teleported Clifford gates on both sectors

Gottesman (`arXiv:1310.2984v3`, Section 6, lines 441–449) performs a gate `U` by teleporting the
data through the encoded state `(I ⊗ U)(|00⟩ + |11⟩)` on two blocks and correcting the output
block by a Pauli operator that depends on the Bell measurement. For a Clifford gate the
correction acts on Pauli errors by a linear map `Λ` of the symplectic space `Symp Q F2`, which
may mix the `X` and the `Z` part. This file states the hypothesis `h0` of the unencoding tower for
full Pauli errors, through the direct sum of the two sectors (`CircuitMemory.sumStab`):

* the checks `CSSCode.sympCheck HX HZ` act by `HZ` on the `X` part and by `HX` on the `Z` part,
  and the stabilizers `CSSCode.sympStab C` are the pairs `(x, z)` with `x ∈ C_X` and `z ∈ C_Z`;
* an error of two blocks, a symplectic vector on `Q ⊕ Q`, is read as a pair of symplectic vectors
  on `Q` by `CircuitMemory.pairSymp`, and the ancilla of the gate with correction `Λ` must lie in
  `graphStab (sympCheck HX HZ) (sympStab C) Λ`.

For a CSS gate, `Λ = cssFrame Lx Lz` acts by `Lx` on the `X` part and `Lz` on the `Z` part. When
`(Lx, Lz)` is a frame pair (`IsCSSFramePair`: both preserve the stabilizers, `Lx` preserves the
logical `X` operators, `Lz` reaches every logical `Z` operator up to stabilizers, and
`Lx c ⬝ᵥ Lz a = c ⬝ᵥ a` on logical operators, the transpose-inverse relation of the two actions of
one logical CSS gate), the preparation `cssGate HX C_Z Lz` of `CSSGateState` serves both
sectors: the dual of the `Z`-sector graph subspace lies in the `X`-sector graph subspace
(`dual_graphStab_le`), so every `Z`-type input error propagates into the joint graph subspace
(`cssGate_h0_symp`). The identity and the logical controlled-NOT within one block are frame
pairs. Hadamard- and phase-type logical gates mix the sectors; their corrections are
symplectic transvections `e ↦ e + ω(e, v) v`, which fix the stabilizers when `v` commutes with
them (`sympTransvection_mem_sympStab`).

**Scope restriction (frame level):** the statements concern the propagation of Pauli errors;
that the prepared state is `(I ⊗ Ū)|Φ̄⟩` for the logical Clifford gate `Ū` acting by `Λ` is not
proved (`docs/paper-gaps/gottesman_unencoding.tex`).

## Main definitions

* `CSSCode.sympCheck`, `CSSCode.sympStab`: the checks and stabilizers of full Pauli errors.
* `FTQCLean.Tower.cssFrame`, `FTQCLean.Tower.IsCSSFramePair`: the correction of a CSS gate.
* `FTQCLean.Tower.logicalCnotX`: the action of a logical controlled-NOT on `X`-type operators.
* `FTQCLean.Tower.sympTransvection`: the symplectic transvection along a vector.

## Main statements

* `FTQCLean.Tower.mem_graphStab_sympCheck_iff`: the joint graph subspace is the product of the
  two sector graph subspaces.
* `FTQCLean.Tower.dual_graphStab_le`: the dual of the `Z`-sector graph subspace lies in the
  `X`-sector one.
* `FTQCLean.Tower.cssGate_h0_symp`: the hypothesis `h0` of the tower for both sectors.
* `FTQCLean.Tower.pairSymp_mem_graphStab_of_mem_bellStab`,
  `FTQCLean.Tower.OutCirc.h0_bellStab_of_zAt`: the encoded Bell pair and the hypothesis `h0` for a
  preparation whose single-qubit `Z` errors propagate into it.
* `FTQCLean.Tower.isCSSFramePair_id`, `FTQCLean.Tower.isCSSFramePair_logicalCnot`: instances.
* `FTQCLean.Tower.sympTransvection_mem_sympStab`: transvections along commuting vectors fix the
  stabilizers.
-/

open Finset Matrix CircuitMemory

namespace CSSCode

variable {Q CX CZ : Type*} [Fintype Q]

/-- **The checks of full Pauli errors** of a CSS code with `X` check matrix `HX` and `Z` check
matrix `HZ`: on a symplectic vector `(x, z)`, the `Z` checks read the `X` part and the `X` checks
read the `Z` part. -/
abbrev sympCheck (HX : Matrix CX Q F2) (HZ : Matrix CZ Q F2) : Matrix (CZ ⊕ CX) (Q ⊕ Q) F2 :=
  sumCheck HZ HX

/-- **The stabilizers of full Pauli errors** of a CSS code: the symplectic vectors `(x, z)` with
`x ∈ C_X` and `z ∈ C_Z`. -/
def sympStab (C : CSSCode Q) : Submodule F2 (Symp Q F2) := sumStab C.C_X C.C_Z

/-- A Pauli error is a stabilizer when its `X` part lies in `C_X` and its `Z` part in `C_Z`. -/
theorem mem_sympStab {C : CSSCode Q} {v : Symp Q F2} :
    v ∈ C.sympStab ↔ Symp.x v ∈ C.C_X ∧ Symp.z v ∈ C.C_Z :=
  Iff.rfl

end CSSCode

namespace FTQCLean.Tower

/-! ### The correction of a CSS gate -/

section Frame

variable {Q CX CZ : Type*} [Fintype Q]

/-- Membership in the graph subspace of a correction, unfolded. -/
theorem mem_graphStab_iff {C : Type*} [Fintype C] {H : Matrix C Q F2} {S : Submodule F2 (Q → F2)}
    {L : (Q → F2) →ₗ[F2] (Q → F2)} {p : Q ⊕ Q → F2} :
    p ∈ graphStab H S L ↔ H *ᵥ fstBlock p = 0 ∧ sndBlock p + L (fstBlock p) ∈ S :=
  Iff.rfl

/-- **The Pauli-frame correction of a CSS gate**: `Lx` on the `X` part and `Lz` on the `Z`
part of a Pauli error. -/
def cssFrame (Lx Lz : (Q → F2) →ₗ[F2] (Q → F2)) : Symp Q F2 →ₗ[F2] Symp Q F2 where
  toFun v := Symp.mk (Lx (Symp.x v)) (Lz (Symp.z v))
  map_add' v w := by rw [map_add, map_add, map_add, map_add, Symp.mk_add]
  map_smul' c v := by
    rw [map_smul, map_smul, map_smul, map_smul, RingHom.id_apply, Symp.smul_mk]

omit [Fintype Q] in
/-- The correction of a CSS gate acts on the two parts separately. -/
theorem cssFrame_apply (Lx Lz : (Q → F2) →ₗ[F2] (Q → F2)) (v : Symp Q F2) :
    cssFrame Lx Lz v = Symp.mk (Lx (Symp.x v)) (Lz (Symp.z v)) :=
  rfl

/-- **A pair of correction maps of one logical CSS gate** (Gottesman `1310.2984v3`, Section 6,
lines 441–449, for gates mapping `X`-type to `X`-type and `Z`-type to `Z`-type operators): `Lx`
acts on `X`-type and `Lz` on `Z`-type operators. -/
structure IsCSSFramePair (C : CSSCode Q) (Lx Lz : (Q → F2) →ₗ[F2] (Q → F2)) : Prop where
  /-- `Lz` maps `Z` stabilizers to `Z` stabilizers. -/
  z_stab : ∀ s ∈ C.C_Z, Lz s ∈ C.C_Z
  /-- `Lx` maps `X` stabilizers to `X` stabilizers. -/
  x_stab : ∀ s ∈ C.C_X, Lx s ∈ C.C_X
  /-- `Lx` maps `X`-type operators commuting with the `Z` stabilizers to such operators. -/
  x_log : ∀ c ∈ C.C_Z.dual, Lx c ∈ C.C_Z.dual
  /-- Every `Z`-type operator commuting with the `X` stabilizers is `Lz` of one, up to a `Z`
  stabilizer. -/
  z_surj : C.C_X.dual ≤ C.C_X.dual.map Lz ⊔ C.C_Z
  /-- The two actions preserve the commutation of `X`-type and `Z`-type logical operators. -/
  form : ∀ c ∈ C.C_Z.dual, ∀ a ∈ C.C_X.dual, Lx c ⬝ᵥ Lz a = c ⬝ᵥ a

/-- **The correction of a CSS gate preserves the stabilizers.** -/
theorem cssFrame_mem_sympStab {C : CSSCode Q} {Lx Lz : (Q → F2) →ₗ[F2] (Q → F2)}
    (h : IsCSSFramePair C Lx Lz) : ∀ s ∈ C.sympStab, cssFrame Lx Lz s ∈ C.sympStab :=
  fun _ hs ↦ CSSCode.mem_sympStab.2
    ⟨h.x_stab _ (CSSCode.mem_sympStab.1 hs).1, h.z_stab _ (CSSCode.mem_sympStab.1 hs).2⟩

/-- **The dual of the `Z`-sector graph subspace lies in the `X`-sector graph subspace.** Let the
kernel of `HX` be `C_X^⊥` and that of `HZ` be `C_Z^⊥`. The `Z`-type graph subspace
`graphStab HX C_Z Lz` consists of the pairs `(a, b)` with `a ∈ C_X^⊥` and `b + Lz a ∈ C_Z`. A pair
`(c, d)` orthogonal to it has `d ∈ C_Z^⊥` (test on `(0, s)`, `s ∈ C_Z`), `c ∈ C_Z^⊥` (test on
`(a, Lz a)`, `a ∈ C_Z`), and `d + Lx c ∈ C_X`: every `a' ∈ C_X^⊥` is `Lz a + s` with `a ∈ C_X^⊥`
and `s ∈ C_Z`, and `(d + Lx c) ⬝ a' = d ⬝ Lz a + c ⬝ a = 0`. This is the frame-level statement that
the ancilla `(I ⊗ Ū)|Φ̄⟩` of a logical CSS gate has `X` stabilizers in the `X`-sector graph of the
correction (Gottesman `1310.2984v3`, Section 6, lines 441–449). -/
theorem dual_graphStab_le (C : CSSCode Q) {HX : Matrix CX Q F2} {HZ : Matrix CZ Q F2}
    [Fintype CX] [Fintype CZ]
    (hHX : ∀ z, HX *ᵥ z = 0 ↔ z ∈ C.C_X.dual) (hHZ : ∀ x, HZ *ᵥ x = 0 ↔ x ∈ C.C_Z.dual)
    {Lx Lz : (Q → F2) →ₗ[F2] (Q → F2)} (h : IsCSSFramePair C Lx Lz) :
    LinearCode.dual (graphStab HX C.C_Z Lz) ≤ graphStab HZ C.C_X Lx := by
  intro e he
  set c := fstBlock e
  set d := sndBlock e
  have test : ∀ a b, HX *ᵥ a = 0 → b + Lz a ∈ C.C_Z → a ⬝ᵥ c + b ⬝ᵥ d = 0 := by
    intro a b h1 h2
    have hmem : (Sum.elim a b : Q ⊕ Q → F2) ∈ graphStab HX C.C_Z Lz := ⟨h1, h2⟩
    have := LinearCode.mem_dual.1 he _ hmem
    rwa [CSSCode.dotProduct_blocks] at this
  have hd : ∀ s ∈ C.C_Z, s ⬝ᵥ d = 0 := by
    intro s hs
    have := test 0 s (mulVec_zero _) (by rw [map_zero, add_zero]; exact hs)
    rwa [zero_dotProduct, zero_add] at this
  have hself : ∀ a : Q → F2, Lz a + Lz a ∈ C.C_Z := fun a ↦ by
    rw [show Lz a + Lz a = 0 from funext fun q ↦ CharTwo.add_self_eq_zero (Lz a q)]
    exact C.C_Z.zero_mem
  have hc : c ∈ C.C_Z.dual := by
    refine LinearCode.mem_dual.2 fun a ha ↦ ?_
    have := test a (Lz a) ((hHX a).2 (C.C_Z_le_C_X_dual ha)) (hself a)
    rwa [hd _ (h.z_stab a ha), add_zero] at this
  refine ⟨(hHZ c).2 hc, ?_⟩
  rw [← LinearCode.dual_dual C.C_X]
  refine LinearCode.mem_dual.2 fun a' ha' ↦ ?_
  obtain ⟨y, hy, s, hs, rfl⟩ := Submodule.mem_sup.1 (h.z_surj ha')
  obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.1 hy
  have h1 := test a (Lz a) ((hHX a).2 ha) (hself a)
  have h2 : s ⬝ᵥ Lx c = 0 := LinearCode.mem_dual.1 (h.x_log c hc) s hs
  rw [add_dotProduct, dotProduct_add, dotProduct_add, hd s hs, h2, dotProduct_comm (Lz a) (Lx c),
    h.form c hc a ha, dotProduct_comm c a]
  linear_combination h1

/-- **The joint graph subspace is the product of the two sector graph subspaces**: a symplectic
vector `w` on two blocks lies in the graph subspace of `cssFrame Lx Lz` for the checks and
stabilizers of full Pauli errors exactly when its `X` part lies in the graph subspace of `Lx` for
`HZ` and `C_X`, and its `Z` part in the graph subspace of `Lz` for `HX` and `C_Z`. -/
theorem mem_graphStab_sympCheck_iff (C : CSSCode Q) {HX : Matrix CX Q F2}
    {HZ : Matrix CZ Q F2} [Fintype CX] [Fintype CZ] {Lx Lz : (Q → F2) →ₗ[F2] (Q → F2)}
    (w : Symp (Q ⊕ Q) F2) :
    pairSymp w ∈ graphStab (CSSCode.sympCheck HX HZ) C.sympStab (cssFrame Lx Lz) ↔
      Symp.x w ∈ graphStab HZ C.C_X Lx ∧ Symp.z w ∈ graphStab HX C.C_Z Lz := by
  simp only [mem_graphStab_iff, fstBlock_pairSymp, sndBlock_pairSymp, cssFrame_apply,
    Symp.x_mk, Symp.z_mk, Symp.mk_add, CSSCode.mem_sympStab]
  rw [Symp.mk, sumCheck_mulVec_sumElim, ← Sum.elim_zero_zero, Sum.elim_eq_iff]
  tauto

/-- **The hypothesis `h0` of the unencoding tower for a CSS gate, in both sectors** (Gottesman
`1310.2984v3`, Section 6, lines 441–502). Let the kernels of `HX` and `HZ` be `C_X^⊥` and `C_Z^⊥`
and let `(Lx, Lz)` be a frame pair. Every `Z`-type input error of `cssGate HX C_Z Lz` propagates
to an error on the two output blocks lying in the joint graph subspace of `cssFrame Lx Lz`: its
`Z` part lies in `((graphStab HX C_Z Lz)^⊥)^⊥ = graphStab HX C_Z Lz` and its `X` part in the dual
of that subspace, which lies in `graphStab HZ C_X Lx` (`dual_graphStab_le`). -/
theorem cssGate_h0_symp {Q : Type} [Fintype Q] [DecidableEq Q] (C : CSSCode Q)
    {HX : Matrix CX Q F2} {HZ : Matrix CZ Q F2} [Fintype CX] [Fintype CZ]
    (hHX : ∀ z, HX *ᵥ z = 0 ↔ z ∈ C.C_X.dual) (hHZ : ∀ x, HZ *ᵥ x = 0 ↔ x ∈ C.C_Z.dual)
    {Lx Lz : (Q → F2) →ₗ[F2] (Q → F2)} (h : IsCSSFramePair C Lx Lz) :
    ∀ v : Symp (cssGate HX C.C_Z Lz).circ.Q F2, Symp.x v = 0 →
      pairSymp (Symp.comap (cssGate HX C.C_Z Lz).out
        ((cssGate HX C.C_Z Lz).circ.frag.outFrame v 0)) ∈
        graphStab (CSSCode.sympCheck HX HZ) C.sympStab (cssFrame Lx Lz) := by
  intro v hv
  obtain ⟨hx, hz⟩ := cssState_mem _ v hv
  exact (mem_graphStab_sympCheck_iff C _).2
    ⟨dual_graphStab_le C hHX hHZ h hx, (LinearCode.dual_dual _).le hz⟩

/-- **The encoded Bell pair lies in the joint graph subspace of the identity** (Gottesman
`1310.2984v3`, Section 6, lines 441–449): for check matrices `HX` vanishing on `C_X^⊥` and `HZ`
vanishing on `C_Z^⊥` (such as the check matrices of `C`), every element of `CSSCode.bellStab`,
read as a pair of Pauli errors, lies in the graph subspace of the identity correction for the
checks and stabilizers of full Pauli errors. -/
theorem pairSymp_mem_graphStab_of_mem_bellStab (C : CSSCode Q) {HX : Matrix CX Q F2}
    {HZ : Matrix CZ Q F2} [Fintype CX] [Fintype CZ] (hHX : ∀ z ∈ C.C_X.dual, HX *ᵥ z = 0)
    (hHZ : ∀ x ∈ C.C_Z.dual, HZ *ᵥ x = 0) {e : Symp (Q ⊕ Q) F2} (he : e ∈ C.bellStab) :
    pairSymp e ∈ graphStab (CSSCode.sympCheck HX HZ) C.sympStab
      (cssFrame LinearMap.id LinearMap.id) := by
  obtain ⟨hz, hzz, hx, hxx⟩ := CSSCode.mem_bellStab.1 he
  exact (mem_graphStab_sympCheck_iff C e).2 ⟨⟨hHZ _ hx, hxx⟩, ⟨hHX _ hz, hzz⟩⟩

/-- **The hypothesis at level `0` for an encoded Bell pair, in both sectors** (link 7 of the
constant-overhead chain; Gottesman `1310.2984v3`, Section 6, lines 441–502): if every
single-qubit `Z` error at the input of the preparation `X` propagates to an element of the
stabilizer group of the encoded Bell pair of `C` on the outputs, then every `Z`-type input error
propagates into the joint graph subspace of the identity correction, for all check matrices `HX`
vanishing on `C_X^⊥` and `HZ` vanishing on `C_Z^⊥`. -/
theorem OutCirc.h0_bellStab_of_zAt {Out Q : Type} [Fintype Q] (X : OutCirc Out (Q ⊕ Q))
    (C : CSSCode Q) {HX : Matrix CX Q F2} {HZ : Matrix CZ Q F2} [Fintype CX] [Fintype CZ]
    (hHX : ∀ z ∈ C.C_X.dual, HX *ᵥ z = 0) (hHZ : ∀ x ∈ C.C_Z.dual, HZ *ᵥ x = 0)
    (hbell : ∀ q, Symp.comap X.out (X.circ.frag.outFrame (Symp.eZ q) 0) ∈ C.bellStab) :
    ∀ v : Symp X.circ.Q F2, Symp.x v = 0 →
      pairSymp (Symp.comap X.out (X.circ.frag.outFrame v 0)) ∈
        graphStab (CSSCode.sympCheck HX HZ) C.sympStab (cssFrame LinearMap.id LinearMap.id) :=
  X.comap_outFrame_mem_of_zAt
    (Sp := (graphStab (CSSCode.sympCheck HX HZ) C.sympStab
      (cssFrame LinearMap.id LinearMap.id)).comap (pairSymp (Q := Q)).toLinearMap)
    fun q => pairSymp_mem_graphStab_of_mem_bellStab C hHX hHZ (hbell q)

end Frame

/-! ### Instances: the identity and the logical controlled-NOT -/

section Instances

variable {Q : Type} [Fintype Q]

/-- **The identity gate is a frame pair.** -/
theorem isCSSFramePair_id (C : CSSCode Q) : IsCSSFramePair C LinearMap.id LinearMap.id where
  z_stab _ hs := hs
  x_stab _ hs := hs
  x_log _ hc := hc
  z_surj a ha := Submodule.mem_sup_left ⟨a, ha, rfl⟩
  form _ _ _ _ := rfl

/-- **The action of a logical controlled-NOT on `X`-type operators** (Gottesman `1310.2984v3`,
Section 6, line 443; FGL `1808.03821`, Section 4, a controlled-NOT within one block): for the
logical `X` operator `xt` of the target and the logical `Z` operator `zc` of the control,
`c ↦ c + (zc ⬝ᵥ c) xt`. By the Heisenberg action `X_c ↦ X_c X_t`, `X_t ↦ X_t`, an `X`-type
operator carrying the logical `X` of the control (`zc ⬝ᵥ c = 1`) gains the logical `X` of the
target. It is `logicalCnotZ` with the roles of `xt` and `zc` exchanged, and the transpose of
`logicalCnotZ xt zc`. -/
def logicalCnotX (xt zc : Q → F2) : (Q → F2) →ₗ[F2] (Q → F2) := logicalCnotZ zc xt

/-- `c ↦ c + (zc ⬝ᵥ c) xt`. -/
theorem logicalCnotX_apply (xt zc c : Q → F2) : logicalCnotX xt zc c = c + (zc ⬝ᵥ c) • xt :=
  rfl

/-- **The logical controlled-NOT is an involution on `Z`-type operators** when the logical `X`
of the target and the logical `Z` of the control commute. -/
theorem logicalCnotZ_logicalCnotZ {xt zc : Q → F2} (h : xt ⬝ᵥ zc = 0) (a : Q → F2) :
    logicalCnotZ xt zc (logicalCnotZ xt zc a) = a := by
  rw [logicalCnotZ_apply, logicalCnotZ_apply, dotProduct_add, dotProduct_smul, h, smul_eq_mul,
    mul_zero, add_zero, add_assoc, ← add_smul, CharTwo.add_self_eq_zero, zero_smul, add_zero]

/-- **The logical controlled-NOT within one block is a frame pair** (Gottesman `1310.2984v3`,
Section 6, line 443): `Lx = logicalCnotX xt zc` and `Lz = logicalCnotZ xt zc` for a logical `X`
operator `xt ∈ C_Z^⊥` of the target and a logical `Z` operator `zc ∈ C_X^⊥` of the control that
commute (`xt ⬝ᵥ zc = 0`, as for logical operators of two different logical qubits). `Lz` is an
involution, so it reaches every logical `Z` operator, and
`Lx c ⬝ Lz a = c ⬝ a + 2 (zc ⬝ c)(xt ⬝ a) = c ⬝ a`. -/
theorem isCSSFramePair_logicalCnot (C : CSSCode Q) {xt zc : Q → F2} (hxt : xt ∈ C.C_Z.dual)
    (hzc : zc ∈ C.C_X.dual) (h : xt ⬝ᵥ zc = 0) :
    IsCSSFramePair C (logicalCnotX xt zc) (logicalCnotZ xt zc) where
  z_stab := logicalCnotZ_mem hxt zc
  x_stab := logicalCnotZ_mem hzc xt
  x_log c hc := C.C_Z.dual.add_mem hc (C.C_Z.dual.smul_mem _ hxt)
  z_surj a ha := Submodule.mem_sup_left
    ⟨logicalCnotZ xt zc a, C.C_X.dual.add_mem ha (C.C_X.dual.smul_mem _ hzc),
      logicalCnotZ_logicalCnotZ h a⟩
  form c _ a _ := by
    have h4 : (2 : F2) = 0 := rfl
    rw [logicalCnotX_apply, logicalCnotZ_apply, add_dotProduct, dotProduct_add, dotProduct_add,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, h, dotProduct_comm c zc,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_zero, mul_zero, add_zero]
    linear_combination (xt ⬝ᵥ a) * (zc ⬝ᵥ c) * h4

end Instances

/-! ### Symplectic transvections -/

section Transvection

variable {Q : Type*} [Fintype Q]

/-- **The symplectic transvection along `v`**: `e ↦ e + ω(e, v) v`. Over `F2` the logical
Hadamard acts on the Pauli errors of one logical qubit as the transvection along `X̄ + Z̄`, and the
logical phase gate as the transvection along `Z̄`, up to stabilizers; these are the corrections
of teleported gates that mix the two sectors (Gottesman `1310.2984v3`, Section 6, Clifford gates
by teleportation). -/
def sympTransvection (v : Symp Q F2) : Symp Q F2 →ₗ[F2] Symp Q F2 :=
  LinearMap.id + (Symp.form.flip v).smulRight v

/-- `e ↦ e + ω(e, v) v`. -/
theorem sympTransvection_apply (v e : Symp Q F2) :
    sympTransvection v e = e + Symp.form e v • v :=
  rfl

/-- **A transvection along a vector commuting with the stabilizers fixes every stabilizer**, so
it preserves `sympStab`. -/
theorem sympTransvection_mem_sympStab (C : CSSCode Q) {v : Symp Q F2}
    (hv : ∀ s ∈ C.sympStab, Symp.form s v = 0) :
    ∀ s ∈ C.sympStab, sympTransvection v s ∈ C.sympStab := by
  intro s hs
  rw [sympTransvection_apply, hv s hs, zero_smul, add_zero]
  exact hs

end Transvection

end FTQCLean.Tower
