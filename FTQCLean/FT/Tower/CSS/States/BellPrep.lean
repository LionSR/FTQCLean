/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Unencode.Bell
import FTQCLean.FT.Tower.Gadgets.CompileWellFormed

/-!
# Pivot bases and fragments of preparations followed by controlled-NOT gates

The generic ingredients of the preparations of CSS states, in particular of the ancillas of
teleported gates and of the encoded Bell pair of an arbitrary CSS code
(`FTQCLean/FT/Tower/CSS/States/GateState.lean`; Gottesman, `arXiv:1310.2984v3`, Section 6, lines
441–449, where the ancillas of a teleported gate are encoded Bell pairs; the circuit is our choice).

For a binary code `V ≤ F₂^Q` a *pivot basis* (`PivotBasis`) is a set `P` of coordinates and
vectors `g_p ∈ V`, `p ∈ P`, with `g_p` equal to `δ_p` on `P`, such that every `v ∈ V` is
`∑_{p ∈ P} v_p g_p`. One exists for every `V` (`PivotBasis.nonempty`: take a largest set of
coordinates on which `V` restricts onto all functions). Preparing `|+⟩` on `P` and `|0⟩`
elsewhere, followed by `CNOT p → j` for `p ∈ P`, `j ∉ P` with `(g_p)_j = 1`, gives the CSS state
with `X` stabilizers `V` and `Z` stabilizers `V^⊥`: on Pauli errors the gates act by
`PivotBasis.encX` and `PivotBasis.encZ`, which send an `X` error on the pivots into `V`
(`PivotBasis.encX_mem`) and a `Z` error off the pivots into `V^⊥` (`PivotBasis.encZ_mem`).

The second half gives the fragment of a list of operations (`Frag.ofOps`), its final error as a
fold of `Op.act` (`Frag.outFrame_ofOps`), its well-formedness (`Frag.wellFormed_ofOps`,
`CSSBell.wellFormed_prep_append`), and the propagation of Pauli errors through preparations on
distinct qubits (`CSSBell.foldl_prepAt`) and through controlled-NOT gates whose controls are never
targets (`CSSBell.foldl_cnotOr`, `CSSBell.foldl_net`), in any order of the gates; on one block,
the network of a pivot basis acts by `encX` and `encZ` (`CSSBell.propagate_net_blockPairs`).

## Main definitions

* `FTQCLean.Tower.PivotBasis`, `FTQCLean.Tower.PivotBasis.encX`,
  `FTQCLean.Tower.PivotBasis.encZ`: pivot bases of binary codes and their encoding networks.
* `FTQCLean.Tower.Frag.ofOps`: the fragment of a list of operations, in list order.
* `FTQCLean.Tower.CSSBell.prepAt`, `FTQCLean.Tower.CSSBell.cnotOr`, `FTQCLean.Tower.CSSBell.net`:
  preparations, controlled-NOT gates, and the gates of a set of pairs.

## Main statements

* `FTQCLean.Tower.PivotBasis.nonempty`: every binary code has a pivot basis.
* `FTQCLean.Tower.PivotBasis.card_piv`: a pivot basis has as many pivots as the dimension.
* `FTQCLean.Tower.PivotBasis.encX_mem`, `FTQCLean.Tower.PivotBasis.encZ_mem`.
* `FTQCLean.Tower.Frag.outFrame_ofOps`, `FTQCLean.Tower.Frag.wellFormed_ofOps`.
* `FTQCLean.Tower.CSSBell.foldl_prepAt`, `FTQCLean.Tower.CSSBell.foldl_net`,
  `FTQCLean.Tower.CSSBell.wellFormed_prep_append`,
  `FTQCLean.Tower.CSSBell.propagate_net_blockPairs`.
-/

open Finset Matrix CircuitMemory

namespace FTQCLean.Tower

/-! ### Pivot bases of binary codes -/

/-- **A pivot basis** of a binary code `V`: a set `piv` of coordinates and vectors `vec p ∈ V`,
`p ∈ piv`, with `vec p` equal to `δ_p` on `piv`, such that every word of `V` is the combination
of the `vec p` with its own coordinates on `piv` as coefficients. -/
structure PivotBasis {Q : Type} [Fintype Q] [DecidableEq Q] (V : LinearCode F2 Q) where
  /-- The pivot coordinates. -/
  piv : Finset Q
  /-- The basis vector of a pivot. -/
  vec : Q → Q → F2
  vec_mem : ∀ p ∈ piv, vec p ∈ V
  vec_piv : ∀ p ∈ piv, ∀ p' ∈ piv, vec p p' = if p' = p then 1 else 0
  eq_sum : ∀ v ∈ V, v = ∑ p ∈ piv, v p • vec p

namespace PivotBasis

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **Every binary code has a pivot basis**: take a largest set `P` of coordinates on which the
code restricts onto all functions; a word of the code vanishing on `P` is zero, since otherwise
`P` could be enlarged by a coordinate where it does not vanish. -/
theorem nonempty (V : LinearCode F2 Q) : Nonempty (PivotBasis V) := by
  classical
  set S := (univ : Finset (Finset Q)).filter
    fun P => ∀ t : Q → F2, ∃ w ∈ V, ∀ p ∈ P, w p = t p with hS
  have hempty : ∅ ∈ S := by
    simp only [hS, mem_filter, mem_univ, true_and, notMem_empty, IsEmpty.forall_iff,
      implies_true, and_true]
    exact fun _ => ⟨0, V.zero_mem⟩
  obtain ⟨P, hPS, hmax⟩ := S.exists_max_image Finset.card ⟨∅, hempty⟩
  have hsurj : ∀ t : Q → F2, ∃ w ∈ V, ∀ p ∈ P, w p = t p := (mem_filter.1 hPS).2
  have hinj : ∀ v ∈ V, (∀ p ∈ P, v p = 0) → v = 0 := by
    intro v hv hvP
    by_contra hne
    obtain ⟨q, hq⟩ : ∃ q, v q ≠ 0 := by
      by_contra! h
      exact hne (funext h)
    have hqP : q ∉ P := fun h => hq (hvP q h)
    have hq1 : v q = 1 := by
      generalize v q = a at hq
      fin_cases a
      · exact absurd rfl hq
      · rfl
    have hins : insert q P ∈ S := by
      refine mem_filter.2 ⟨mem_univ _, fun t => ?_⟩
      obtain ⟨w, hw, hwP⟩ := hsurj t
      refine ⟨w + (t q - w q) • v, V.add_mem hw (V.smul_mem _ hv), fun p hp => ?_⟩
      rcases mem_insert.1 hp with rfl | hp
      · simp [hq1]
      · simp [hvP p hp, hwP p hp]
    have := hmax _ hins
    rw [card_insert_of_notMem hqP] at this
    omega
  choose g hgV hgP using hsurj
  refine ⟨⟨P, fun p => g (Pi.single p 1), fun p _ => hgV _, fun p _ p' hp' => ?_, fun v hv => ?_⟩⟩
  · rw [hgP _ p' hp', Pi.single_apply]
  · have hmem : v - ∑ p ∈ P, v p • g (Pi.single p 1) ∈ V :=
      V.sub_mem hv (V.sum_mem fun p _ => V.smul_mem _ (hgV _))
    have h0 := hinj _ hmem fun p' hp' => by
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [sum_congr rfl fun p _ => by rw [hgP _ p' hp', Pi.single_apply], ]
      simp [hp']
    exact sub_eq_zero.1 h0

variable {V : LinearCode F2 Q} (D : PivotBasis V)

/-- **A pivot basis has as many pivots as the dimension of the code**: restriction to the pivots
is a linear isomorphism `V ≃ F₂^P`, injective since every word is `∑_{p ∈ P} v_p g_p`, and onto
since `∑_{p ∈ P} t_p g_p` restricts to `t`. -/
theorem card_piv : #D.piv = Module.finrank F2 V := by
  let f : V →ₗ[F2] (D.piv → F2) :=
    { toFun := fun v p => (v : Q → F2) p
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hbij : Function.Bijective f := by
    refine ⟨fun v w h => Subtype.ext ?_, fun t => ?_⟩
    · have h' : ∀ p ∈ D.piv, (v : Q → F2) p = (w : Q → F2) p := fun p hp => congrFun h ⟨p, hp⟩
      rw [D.eq_sum v v.property, D.eq_sum w w.property]
      exact sum_congr rfl fun p hp => by rw [h' p hp]
    · refine ⟨⟨∑ p ∈ D.piv.attach, t p • D.vec p,
        Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (D.vec_mem p p.property)⟩, ?_⟩
      funext p
      simp only [f, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      rw [sum_eq_single p (fun b _ hb => by
          rw [D.vec_piv b b.property p p.property]
          simp [hb.symm])
        (fun h => absurd (mem_attach _ p) h), D.vec_piv p p.property p p.property]
      simp
  rw [(LinearEquiv.ofBijective f hbij).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe]

/-- The pairs `(p, j)` of a pivot `p` and a non-pivot `j` with `(vec p)_j = 1`: the controlled-NOT
gates of the encoding network. -/
def pairs : Finset (Q × Q) :=
  univ.filter fun pr => pr.1 ∈ D.piv ∧ pr.2 ∉ D.piv ∧ D.vec pr.1 pr.2 = 1

/-- The action of the encoding network on the `X` part of a block. -/
def encX (x : Q → F2) : Q → F2 :=
  fun j => x j + ∑ p, if p ∈ D.piv ∧ j ∉ D.piv ∧ D.vec p j = 1 then x p else 0

/-- The action of the encoding network on the `Z` part of a block. -/
def encZ (z : Q → F2) : Q → F2 :=
  fun p => z p + ∑ j, if p ∈ D.piv ∧ j ∉ D.piv ∧ D.vec p j = 1 then z j else 0

theorem ite_eq_one_F2 (a b : F2) : (if a = 1 then b else 0) = b * a := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> simp

theorem sum_cond (x : Q → F2) {j : Q} (hj : j ∉ D.piv) :
    ∑ p, (if p ∈ D.piv ∧ j ∉ D.piv ∧ D.vec p j = 1 then x p else 0) =
      ∑ p ∈ D.piv, x p * D.vec p j := by
  rw [← sum_filter_add_sum_filter_not univ (· ∈ D.piv), sum_eq_zero (s := univ.filter (· ∉ D.piv))
    fun p hp => by simp [(mem_filter.1 hp).2], add_zero, filter_mem_eq_inter,
    univ_inter]
  exact sum_congr rfl fun p hp => by rw [← ite_eq_one_F2]; simp [hp, hj]

/-- On a word of the code, the encoding network on the `X` part keeps the pivot coordinates and
clears the others. -/
theorem encX_of_mem {y : Q → F2} (hy : y ∈ V) :
    D.encX y = fun j => if j ∈ D.piv then y j else 0 := by
  funext j
  by_cases hj : j ∈ D.piv
  · simp [encX, hj]
  · rw [encX, D.sum_cond y hj]
    simp only [hj, ite_false]
    have h := congrFun (D.eq_sum y hy) j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [← h, CharTwo.add_self_eq_zero]

/-- **The `X` part of an `X`-type input on the pivots lands in the code.** -/
theorem encX_mem {x : Q → F2} (hx : ∀ j ∉ D.piv, x j = 0) : D.encX x ∈ V := by
  have e : D.encX x = ∑ p ∈ D.piv, x p • D.vec p := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hj : j ∈ D.piv
    · rw [encX, sum_eq_zero fun p _ => by simp [hj], add_zero,
        sum_congr rfl fun p hp => by rw [D.vec_piv p hp j hj]]
      simp [hj]
    · rw [encX, D.sum_cond x hj, hx j hj, zero_add]
  rw [e]
  exact V.sum_mem fun p hp => V.smul_mem _ (D.vec_mem p hp)

/-- The encoding networks on the two parts are adjoint. -/
theorem dotProduct_encZ (y z : Q → F2) : y ⬝ᵥ D.encZ z = D.encX y ⬝ᵥ z := by
  simp only [dotProduct, encX, encZ, mul_add, add_mul, sum_add_distrib, mul_sum, sum_mul]
  refine congrArg (_ + ·) ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun p _ => ?_
  split_ifs <;> ring

/-- **The `Z` part of a `Z`-type input off the pivots lands in the dual code.** -/
theorem encZ_mem {z : Q → F2} (hz : ∀ p ∈ D.piv, z p = 0) : D.encZ z ∈ V.dual := by
  refine LinearCode.mem_dual.2 fun y hy => ?_
  rw [D.dotProduct_encZ, D.encX_of_mem hy]
  refine sum_eq_zero fun j _ => ?_
  dsimp only
  split_ifs with hj
  · rw [hz j hj, mul_zero]
  · rw [zero_mul]

end PivotBasis

/-! ### Fragments from lists of operations -/

namespace Frag

variable {R : Type}

/-- **The fragment of a list of operations**: its locations are the positions of the list, in
list order. -/
abbrev ofOps (ops : List (Op R)) : Frag R where
  Loc := Fin ops.length
  op i := ops[i]
  order := List.finRange ops.length
  nodup := List.nodup_finRange _
  mem_order := List.mem_finRange

variable [DecidableEq R]

/-- The final error of the fragment of a list of operations, from an input error without
faults: the input error propagated through the operations in list order. -/
theorem outFrame_ofOps [Fintype R] (ops : List (Op R)) (v : Symp R F2) :
    (ofOps ops).outFrame v 0 = ops.foldl (fun e o => o.act e) v := by
  rw [outFrame_eq]
  conv_rhs => rw [← List.map_getElem_finRange ops]
  rw [List.foldl_map]
  have h : errStep (ofOps ops).op (0 : (ofOps ops).Loc → Symp R F2) =
      fun e i => (ofOps ops).op i |>.act e := by
    funext e i
    simp [errStep]
  rw [h]
  rfl

omit [DecidableEq R] in
theorem length_order_ofOps (ops : List (Op R)) : (ofOps ops).order.length = ops.length :=
  List.length_finRange

omit [DecidableEq R] in
theorem val_order_ofOps (ops : List (Op R)) (k : ℕ) (h : k < (ofOps ops).order.length) :
    Fin.val (n := ops.length) ((ofOps ops).order[k]'h) = k := by
  simp

omit [DecidableEq R] in
theorem op_order_ofOps (ops : List (Op R)) (k : ℕ) (h : k < (ofOps ops).order.length) :
    (ofOps ops).op ((ofOps ops).order[k]'h) = ops[k]'(length_order_ofOps ops ▸ h) := by
  simp

/-- **Well-formedness of the fragment of a list of operations**: no operation is a measurement,
and on every qubit some operation is a preparation, every other operation on that qubit comes
after it and is not a preparation. -/
theorem wellFormed_ofOps (ops : List (Op R)) (hmeas : ∀ o ∈ ops, ¬ o.kind.IsMeas)
    (hfirst : ∀ q, ∃ (i₀ : ℕ) (h₀ : i₀ < ops.length), q ∈ ops[i₀].support ∧
      ops[i₀].kind.IsPrep ∧ ∀ (j : ℕ) (hj : j < ops.length), q ∈ ops[j].support → j ≠ i₀ →
        i₀ < j ∧ ¬ ops[j].kind.IsPrep) :
    (ofOps ops).WellFormed := by
  rw [wellFormed_iff]
  intro q
  obtain ⟨i₀, h₀, hq₀, hp₀, hj⟩ := hfirst q
  refine ⟨fun l hl => ?_, ?_⟩
  · rw [List.find?_eq_some_iff_getElem] at hl
    obtain ⟨hlq, i, hi, hil, hlt⟩ := hl
    simp only [decide_eq_true_eq] at hlq
    have hli : Fin.val (n := ops.length) l = i := by
      rw [← hil]
      exact val_order_ofOps ops i hi
    by_cases hne : l.val = i₀
    · have : l = ⟨i₀, h₀⟩ := Fin.ext hne
      subst this
      exact hp₀
    · have hlt' := (hj l.val l.isLt hlq hne).1
      have := hlt i₀ (hli ▸ hlt')
      rw [op_order_ofOps] at this
      simp [hq₀] at this
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj' hij hqi hqj
    rw [op_order_ofOps] at hqi hqj ⊢
    rw [op_order_ofOps]
    rw [length_order_ofOps] at hi hj'
    refine ⟨fun hpj => ?_, hmeas _ (List.getElem_mem _)⟩
    by_cases hji : j = i₀
    · subst hji
      have hne : i ≠ j := Nat.ne_of_lt hij
      exact absurd hij (Nat.not_lt.2 (hj i hi hqi hne).1.le)
    · exact (hj j hj' hqj hji).2 hpj

end Frag

/-! ### The operations of the preparation -/

namespace CSSBell

variable {R : Type}

/-- The qubit `a` as the qubits of a one-qubit operation. -/
def oneQ (a : R) : Fin 1 ↪ R := ⟨fun _ => a, fun i j _ => Subsingleton.elim i j⟩

/-- Two distinct qubits as the qubits of a two-qubit operation. -/
def twoQ (c t : R) (h : c ≠ t) : Fin 2 ↪ R :=
  ⟨![c, t], fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]⟩

variable [DecidableEq R]

/-- The preparation of the qubit `a`: of `|+⟩` if `a ∈ Pl`, of `|0⟩` otherwise. -/
def prepAt (Pl : Finset R) (a : R) : Op R :=
  if a ∈ Pl then ⟨.prepPlus, oneQ a⟩ else ⟨.prep0, oneQ a⟩

/-- The controlled-NOT from `c` to `t` (a wait if `c = t`, which does not occur below). -/
def cnotOr (c t : R) : Op R :=
  if h : c = t then ⟨.wait, oneQ c⟩ else ⟨.cnot, twoQ c t h⟩

/-- The controlled-NOT gates of a set of pairs (control, target), in the order of
`Finset.toList`. -/
noncomputable def net (s : Finset (R × R)) : List (Op R) :=
  s.toList.map fun pr => cnotOr pr.1 pr.2

theorem act_prepAt (Pl : Finset R) (a : R) (v : Symp R F2) :
    (prepAt Pl a).act v = if a ∈ Pl then hAct a v else v := by
  unfold prepAt
  split_ifs <;> rfl

theorem act_cnotOr {c t : R} (h : c ≠ t) (v : Symp R F2) : (cnotOr c t).act v =
    Symp.cnotAct c t v := by
  simp only [cnotOr, h, ↓reduceDIte]
  rfl

theorem mem_support_prepAt (Pl : Finset R) (a q : R) : q ∈ (prepAt Pl a).support ↔ a = q := by
  unfold prepAt
  split_ifs <;>
    exact Finset.mem_map.trans ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨⟨0, Nat.zero_lt_one⟩, mem_univ _, h⟩⟩

theorem isPrep_prepAt (Pl : Finset R) (a : R) : (prepAt Pl a).kind.IsPrep := by
  unfold prepAt
  split_ifs <;> trivial

theorem not_isMeas_prepAt (Pl : Finset R) (a : R) : ¬ (prepAt Pl a).kind.IsMeas := by
  unfold prepAt
  split_ifs <;> exact id

theorem kind_cnotOr (c t : R) : ¬ (cnotOr c t).kind.IsPrep ∧ ¬ (cnotOr c t).kind.IsMeas := by
  unfold cnotOr
  split_ifs <;> exact ⟨id, id⟩

theorem kind_net {s : Finset (R × R)} {o : Op R} (h : o ∈ net s) :
    ¬ o.kind.IsPrep ∧ ¬ o.kind.IsMeas := by
  obtain ⟨pr, _, rfl⟩ := List.mem_map.1 h
  exact kind_cnotOr _ _

/-- **Propagation through preparations on distinct qubits**: the preparation of `|+⟩` exchanges
the `X` and `Z` parts on its qubit, the preparation of `|0⟩` does nothing. -/
theorem foldl_prepAt (Pl : Finset R) (l : List R) (hl : l.Nodup) (v : Symp R F2) :
    (l.map (prepAt Pl)).foldl (fun e o => o.act e) v =
      Symp.mk (fun a => if a ∈ l ∧ a ∈ Pl then v (.inr a) else v (.inl a))
        (fun a => if a ∈ l ∧ a ∈ Pl then v (.inl a) else v (.inr a)) := by
  induction l generalizing v with
  | nil =>
    funext s
    rcases s with a | a <;> simp [Symp.mk]
  | cons b l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.foldl_cons, ih hl.2, act_prepAt]
    funext s
    rcases s with a | a <;> by_cases hab : a = b
    all_goals
      first
      | (subst hab; by_cases hb : a ∈ Pl <;> simp [hb, hl.1, hAct])
      | (by_cases hb : b ∈ Pl <;> simp [hb, hab, hAct, Function.update_apply])

/-- **Propagation through controlled-NOT gates whose controls are never targets**: the `X` part
of a target gains the `X` parts of its controls, the `Z` part of a control gains the `Z` parts of
its targets, whatever the order of the gates. -/
theorem foldl_cnotOr (Ctl : R → Prop) (L : List (R × R))
    (hL : ∀ pr ∈ L, Ctl pr.1 ∧ ¬ Ctl pr.2) (v : Symp R F2) :
    (L.map fun pr => cnotOr pr.1 pr.2).foldl (fun e o => o.act e) v =
      Symp.mk (fun a => v (.inl a) + (L.map fun pr => if pr.2 = a then v (.inl pr.1) else 0).sum)
        (fun a => v (.inr a) + (L.map fun pr => if pr.1 = a then v (.inr pr.2) else 0).sum) := by
  induction L generalizing v with
  | nil =>
    funext s
    rcases s with a | a <;> simp [Symp.mk]
  | cons pr L ih =>
    obtain ⟨c, t⟩ := pr
    have hct := hL (c, t) List.mem_cons_self
    have hne : c ≠ t := fun h => hct.2 (h ▸ hct.1)
    have hL' : ∀ pr ∈ L, Ctl pr.1 ∧ ¬ Ctl pr.2 := fun pr h => hL pr (List.mem_cons_of_mem _ h)
    rw [List.map_cons, List.foldl_cons, act_cnotOr hne, ih hL']
    have h1 : ∀ pr ∈ L, Symp.cnotAct c t v (.inl pr.1) = v (.inl pr.1) := fun pr h => by
      have : pr.1 ≠ t := fun e => hct.2 (e ▸ (hL' pr h).1)
      simp [Symp.cnotAct, this]
    have h2 : ∀ pr ∈ L, Symp.cnotAct c t v (.inr pr.2) = v (.inr pr.2) := fun pr h => by
      have : pr.2 ≠ c := fun e => (hL' pr h).2 (e ▸ hct.1)
      simp [Symp.cnotAct, this]
    funext s
    rcases s with a | a
    · simp only [Symp.mk_inl, List.map_cons, List.sum_cons]
      rw [List.map_congr_left (g := fun pr => if pr.2 = a then v (.inl pr.1) else 0)
        fun pr hpr => by rw [h1 pr hpr]]
      simp only [Symp.cnotAct, Symp.mk_inl, Function.update_apply, Symp.x_apply]
      by_cases ha : a = t
      · subst ha
        simp only [ite_true]
        ring
      · simp only [ha, ite_false, Ne.symm ha]
        ring
    · simp only [Symp.mk_inr, List.map_cons, List.sum_cons]
      rw [List.map_congr_left (g := fun pr => if pr.1 = a then v (.inr pr.2) else 0)
        fun pr hpr => by rw [h2 pr hpr]]
      simp only [Symp.cnotAct, Symp.mk_inr, Function.update_apply, Symp.z_apply]
      by_cases ha : a = c
      · subst ha
        simp only [ite_true]
        ring
      · simp only [ha, ite_false, Ne.symm ha]
        ring

/-- `foldl_cnotOr` for the gates of a set of pairs. -/
theorem foldl_net (Ctl : R → Prop) (s : Finset (R × R)) (hs : ∀ pr ∈ s, Ctl pr.1 ∧ ¬ Ctl pr.2)
    (v : Symp R F2) :
    (net s).foldl (fun e o => o.act e) v =
      Symp.mk (fun a => v (.inl a) + ∑ pr ∈ s, if pr.2 = a then v (.inl pr.1) else 0)
        (fun a => v (.inr a) + ∑ pr ∈ s, if pr.1 = a then v (.inr pr.2) else 0) := by
  rw [net, foldl_cnotOr Ctl _ fun pr h => hs pr (mem_toList.1 h)]
  simp only [Finset.sum_map_toList]

/-- **Well-formedness of preparations followed by gates**: preparations of every qubit once,
followed by operations that neither prepare nor measure. -/
theorem wellFormed_prep_append (Pl : Finset R) (l : List R) (hl : l.Nodup) (hcov : ∀ q, q ∈ l)
    (rest : List (Op R)) (hrest : ∀ o ∈ rest, ¬ o.kind.IsPrep ∧ ¬ o.kind.IsMeas) :
    (Frag.ofOps (l.map (prepAt Pl) ++ rest)).WellFormed := by
  refine Frag.wellFormed_ofOps _ (fun o ho => ?_) fun q => ?_
  · rcases List.mem_append.1 ho with h | h
    · obtain ⟨a, _, rfl⟩ := List.mem_map.1 h
      exact not_isMeas_prepAt _ _
    · exact (hrest o h).2
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hcov q)
    have hi' : i < (l.map (prepAt Pl) ++ rest).length := by simp; omega
    refine ⟨i, hi', ?_, ?_, fun j hj hqj hji => ?_⟩
    · rw [List.getElem_append_left (by simpa using hi), List.getElem_map, mem_support_prepAt]
    · rw [List.getElem_append_left (by simpa using hi), List.getElem_map]
      exact isPrep_prepAt _ _
    · by_cases hjl : j < l.length
      · rw [List.getElem_append_left (by simpa using hjl), List.getElem_map,
          mem_support_prepAt] at hqj
        exact absurd (hl.getElem_inj_iff.1 hqj) hji
      · rw [List.getElem_append_right (by simpa using hjl)]
        exact ⟨by omega, (hrest _ (List.getElem_mem _)).1⟩

/-- In preparations of every qubit followed by gates, every qubit is acted on. -/
theorem exists_mem_support_prep_append (Pl : Finset R) (l : List R) (hcov : ∀ q, q ∈ l)
    (rest : List (Op R)) (q : R) :
    ∃ L, q ∈ ((Frag.ofOps (l.map (prepAt Pl) ++ rest)).op L).support := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hcov q)
  have hi' : i < (l.map (prepAt Pl) ++ rest).length := by simp; omega
  refine ⟨⟨i, hi'⟩, ?_⟩
  change _ ∈ ((l.map (prepAt Pl) ++ rest)[i]'hi').support
  rw [List.getElem_append_left (by simpa using hi), List.getElem_map, mem_support_prepAt]

/-! ### Propagation through the encoding network of a pivot basis -/

/-- The propagation of an error through a list of operations. -/
def propagate (ops : List (Op R)) (v : Symp R F2) : Symp R F2 :=
  ops.foldl (fun e o => o.act e) v

theorem propagate_append (l₁ l₂ : List (Op R)) (v : Symp R F2) :
    propagate (l₁ ++ l₂) v = propagate l₂ (propagate l₁ v) :=
  List.foldl_append

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The controlled-NOT gates of the encoding network of a pivot basis on the block `e`. -/
def blockPairs {V : LinearCode F2 Q} (D : PivotBasis V) (e : Q ↪ R) : Finset (R × R) :=
  D.pairs.map (e.prodMap e)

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

end CSSBell

end FTQCLean.Tower
