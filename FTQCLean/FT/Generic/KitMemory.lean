/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.KitBase
/-!
# The classical memory of the circuit compiled from a kit

The memory of the compiled circuit is the memory of the circuit together with a scratch memory
per block. Its first component follows the circuit: the EC gadgets keep it, the gadget of a
location updates it by the decoded outcome of the gadget, and the instruments of a gadget
depend on it only through the instrument of the location.

## Main definitions and statements

* `Kit.dlab`: the decoded outcome of the gadget of a location.
* `Kit.mem_comm`, `Kit.ec_mdec`, `Kit.gad_upd`, `Kit.rect_gate`.
* `Kit.Prog.Twin`: two memories reached by a program from two initial memories with the same
  outcomes.
* `Kit.gadList_ce_eq`: the locations of the gadget of a location, in time order.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.5, 10.6, 14.2, 14.3, Section 14.4.2.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertStrip

namespace CMCircuit

variable {n : ℕ} {L M Out : Type} [Fintype L] [DecidableEq L] {C : CMCircuit n L M Out}

/-- A location of a list along which there are outcomes has an outcome. -/
theorem OPath.nonempty_of_mem :
    ∀ {l : List (Fin (n + 2))}, C.OPath l → ∀ {x : Fin (n + 2)}, x ∈ l → Nonempty (C.O x)
  | [], _, _, h => absurd h List.not_mem_nil
  | y :: l, o, x, h => by
    by_cases hxy : x = y
    · subst hxy
      exact ⟨o.1⟩
    · exact OPath.nonempty_of_mem (l := l) o.2 (List.mem_of_ne_of_mem hxy h)

/-- Two memories select the same instruments along `x :: l` when they select the same
instrument at `x` and the updated memories select the same instruments along `l`. -/
theorem sameGates_cons_iff (x : Fin (n + 2)) (l : List (Fin (n + 2))) (m₁ m₂ : M)
    (o : C.OPath (x :: l)) :
    C.SameGates (x :: l) m₁ m₂ o ↔
      C.gate x m₁ = C.gate x m₂ ∧ C.SameGates l (C.upd x m₁ o.1) (C.upd x m₂ o.1) o.2 :=
  Iff.rfl

/-- Two memories select the same instruments along two lists in sequence when they do along the
first list and the memories after it do along the second. -/
theorem sameGates_append_of : ∀ {l₁ l₂ : List (Fin (n + 2))} {m₁ m₂ : M}
    (o : C.OPath (l₁ ++ l₂)), C.SameGates l₁ m₁ m₂ (OPath.left C o) →
    C.SameGates l₂ (C.runMem l₁ m₁ (OPath.left C o)) (C.runMem l₁ m₂ (OPath.left C o))
      (OPath.right C o) →
    C.SameGates (l₁ ++ l₂) m₁ m₂ o
  | [], _, _, _, _, _, h₂ => h₂
  | x :: l₁, l₂, m₁, m₂, o, h₁, h₂ =>
    (sameGates_cons_iff x (l₁ ++ l₂) m₁ m₂ o).2
      ⟨h₁.1, sameGates_append_of (l₁ := l₁) (l₂ := l₂) o.2 h₁.2 h₂⟩

end CMCircuit

end HilbertStrip

namespace HilbertMB

open HilbertStrip Compile

namespace Kit

/-! ### Programs run from two initial memories -/

namespace Prog

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {V Mm : Type} {n : ℕ}
  (P : Prog A V Mm n)

/-- The memory before a location is the memory before the previous one, updated by it. -/
theorem runTo_succ (m : Mm) (o : ∀ i, A.Ov (P.sh i)) (i : Fin (n + 2)) :
    P.runTo m o (i.val + 1) = P.upd i (P.runTo m o i.val) (o i) := by
  unfold runTo
  rw [List.take_add_one, List.foldl_append, List.getElem?_eq_getElem (by simp)]
  simp

/-- The memory before the location `k` depends only on the outcomes of the earlier locations. -/
theorem runTo_congr (m : Mm) {o o' : ∀ i, A.Ov (P.sh i)} (k : ℕ)
    (h : ∀ i : Fin (n + 2), i.val < k → o i = o' i) : P.runTo m o k = P.runTo m o' k := by
  unfold runTo
  refine List.foldl_ext _ _ _ fun m i hi => ?_
  have hik : i.val < k := by
    obtain ⟨r, hr, hri⟩ := List.mem_iff_getElem.1 hi
    rw [List.length_take] at hr
    rw [List.getElem_take, List.getElem_finRange] at hri
    rw [← hri]
    simp only [Fin.val_cast]
    omega
  rw [h i hik]

/-- **Two memories reached before the location `k`** from two initial memories with the same
outcomes. -/
def Twin (k : ℕ) (s s' : Mm) : Prop :=
  ∃ (t t' : Mm) (o : ∀ i, A.Ov (P.sh i)), s = P.runTo t o k ∧ s' = P.runTo t' o k

/-- Any two memories are reached before the first location. -/
theorem twin_zero (h : Nonempty (∀ i, A.Ov (P.sh i))) (s s' : Mm) : P.Twin 0 s s' :=
  ⟨s, s', h.some, rfl, rfl⟩

variable {P} in
/-- Two memories reached before a location, updated by it with the same outcome, are reached
before the next location. -/
theorem Twin.upd {i : Fin (n + 2)} {s s' : Mm} (h : P.Twin i.val s s')
    (v : A.Ov (P.sh i)) : P.Twin (i.val + 1) (P.upd i s v) (P.upd i s' v) := by
  obtain ⟨t, t', o, rfl, rfl⟩ := h
  have hc : ∀ u, P.runTo u (Function.update o i v) i.val = P.runTo u o i.val := fun u =>
    P.runTo_congr u i.val fun i' hi' => Function.update_of_ne (Fin.ne_of_lt hi') _ _
  refine ⟨t, t', Function.update o i v, ?_, ?_⟩ <;>
    rw [runTo_succ, Function.update_self, hc]

end Prog

/-! ### The locations of the compiled circuit -/

variable {Lb' Lb : Type} [Fintype Lb'] [DecidableEq Lb'] [Fintype Lb] [DecidableEq Lb]
  {A' : Alphabet Lb'} {A : Alphabet Lb} {W Sc Rb : Type}
  [Fintype W] [DecidableEq W] [Fintype Rb] [DecidableEq Rb] (K : Kit A' A W Sc Rb)
  {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B] (C : ACircuit A' n B M Out)

/-- A location of the compiled circuit belongs to the EC gadget of `k` exactly when it is a
location of this EC gadget. -/
theorem isEC_ce_iff (x : Fin (K.nc C + 2)) (k : Layout.ULink C.blk) :
    IsEC (K.ce C) x k ↔ ∃ a, K.locE C x = .inr (k, a) := by
  constructor
  · rintro ⟨a, h⟩
    change K.csite C (K.locE C x) = _ at h
    rcases hl : K.locE C x with ⟨j, i⟩ | ⟨k', i⟩ <;> rw [hl] at h
    · exact absurd h.symm (DagExRec.Site.ec_ne_gad _ _ _ _)
    · obtain ⟨rfl, rfl⟩ := DagExRec.Site.ec_injective2 h
      exact ⟨i, rfl⟩
  · rintro ⟨a, h⟩
    exact ⟨a, by change K.csite C (K.locE C x) = _; rw [h]; rfl⟩

/-- A location of the compiled circuit belongs to the gadget of `j` exactly when it is a
location of this gadget. -/
theorem isGad_ce_iff (x : Fin (K.nc C + 2)) (j : Fin (n + 2)) :
    IsGad (K.ce C) x j ↔ ∃ i, K.locE C x = .inl ⟨j, i⟩ := by
  constructor
  · rintro ⟨a, h⟩
    change K.csite C (K.locE C x) = _ at h
    rcases hl : K.locE C x with ⟨j', i⟩ | ⟨k, i⟩ <;> rw [hl] at h
    · obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.1 (Sum.inr_injective h)
      exact ⟨i, rfl⟩
    · exact absurd h (DagExRec.Site.ec_ne_gad _ _ _ _)
  · rintro ⟨i, h⟩
    exact ⟨_, by change K.csite C (K.locE C x) = _; rw [h]; rfl⟩

/-- The segment of a location of the EC gadget of a link is the producer of the link. -/
theorem segOf_ce_of_inr {x : Fin (K.nc C + 2)} {k : Layout.ULink C.blk} {a : Fin (K.ne + 2)}
    (h : K.locE C x = .inr (k, a)) : segOf (K.ce C) C.layout x = k.val.1 := by
  have he : K.ce C x = DagExRec.Site.ec k a := by
    change K.csite C (K.locE C x) = _
    rw [h]
    rfl
  unfold segOf
  rw [he]
  rfl

/-- The segment of a location of the gadget of `j` is `j`. -/
theorem segOf_ce_of_inl {x : Fin (K.nc C + 2)} {j : Fin (n + 2)}
    {i : Fin (K.ng (C.prog.sh j) + 2)} (h : K.locE C x = .inl ⟨j, i⟩) :
    segOf (K.ce C) C.layout x = j := by
  have he : K.ce C x = DagExRec.Site.gad (Lg := fun _ => Fin K.glen) j
      (Fin.castLE (K.ng_le (C.prog.sh j)) i) := by
    change K.csite C (K.locE C x) = _
    rw [h]
    rfl
  unfold segOf
  rw [he]
  rfl

/-- The locations of the EC gadget of a link are in the order of their positions. -/
theorem locE_symm_inr_lt_iff (k : Layout.ULink C.blk) (a a' : Fin (K.ne + 2)) :
    (K.locE C).symm (.inr (k, a)) < (K.locE C).symm (.inr (k, a')) ↔ a < a' := by
  rw [← K.ckey_locE_lt, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  simp [ckey, Prod.Lex.toLex_lt_toLex]

/-- The locations of the gadget of a location are in the order of their positions. -/
theorem locE_symm_inl_lt_iff (j : Fin (n + 2)) (i i' : Fin (K.ng (C.prog.sh j) + 2)) :
    (K.locE C).symm (.inl ⟨j, i⟩) < (K.locE C).symm (.inl ⟨j, i'⟩) ↔ i < i' := by
  rw [← K.ckey_locE_lt, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  simp [ckey, Prod.Lex.toLex_lt_toLex]

/-- The update of the memory by a location of the compiled circuit, as the update of its
location of `FT(C)` with a visible outcome. -/
theorem exists_compile_upd_eq {x : Fin (K.nc C + 2)} {c : K.CLoc C} (hc : K.locE C x = c)
    (o : (K.compile C).cm.O x) :
    ∃ v : A.Ov (K.csh C c), ∀ m, (K.compile C).cm.upd x m o = K.cupd C c m v := by
  subst hc
  exact ⟨A.vis _ o, fun _ => rfl⟩

/-- Two memories selecting the same parameter at a location of the compiled circuit select the
same instrument there. -/
theorem compile_gate_eq {x : Fin (K.nc C + 2)} {c : K.CLoc C} (hc : K.locE C x = c)
    {m₁ m₂ : M × (B → Sc)} (h : K.csel C c m₁ = K.csel C c m₂) :
    (K.compile C).cm.gate x m₁ = (K.compile C).cm.gate x m₂ := by
  subst hc
  change (fun o => lift (K.cpos C (K.locE C x)) (A.gate _ (K.csel C (K.locE C x) m₁) o)) =
    fun o => lift (K.cpos C (K.locE C x)) (A.gate _ (K.csel C (K.locE C x) m₂) o)
  rw [h]

/-- A location of the compiled circuit with an outcome has a visible outcome. -/
theorem nonempty_ov_of_locE {x : Fin (K.nc C + 2)} {c : K.CLoc C} (hc : K.locE C x = c)
    (h : Nonempty ((K.compile C).cm.O x)) : Nonempty (A.Ov (K.csh C c)) := by
  subst hc
  exact h.map (A.vis _)

/-- Placing a function along a map whose range avoids `b` commutes with updating at `b`. -/
theorem extend_update_of_forall_ne {α β γ : Type*} [DecidableEq β] {f : α → β} (g : α → γ)
    (e : β → γ) {b : β} (hb : ∀ a, f a ≠ b) (c : γ) :
    Function.extend f g (Function.update e b c) = Function.update (Function.extend f g e) b c := by
  classical
  funext z
  rcases eq_or_ne z b with rfl | hz
  · rw [Function.update_self, Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hb a ha,
      Function.update_self]
  · simp only [Function.extend_def, Function.update_of_ne hz]

/-- The EC locations of a link are independent through the memory of the later locations before
the consumer of the link. -/
theorem mem_comm (x y : Fin (K.nc C + 2)) (k : Layout.ULink C.blk) (hx : IsEC (K.ce C) x k)
    (hxy : x < y) (hy : segOf (K.ce C) C.layout y < C.layout.W.cons k)
    (hyk : ¬ IsEC (K.ce C) y k) : (K.compile C).cm.MemIndep x y := by
  obtain ⟨a, hxa⟩ := (K.isEC_ce_iff C x k).1 hx
  have hlt := (K.ckey_locE_lt C x y).2 hxy
  rw [hxa] at hlt
  intro m
  rcases hyl : K.locE C y with ⟨j', i⟩ | ⟨k', a'⟩
  · rw [hyl] at hlt
    rw [K.segOf_ce_of_inl C hyl] at hy
    have h1 : k.val.1.val < j'.val := by
      simpa [ckey, Prod.Lex.toLex_lt_toLex] using hlt
    have hb : ∀ c, C.prog.pos j' c ≠ k.val.2 := fun c hc =>
      C.layout.lblk_between k j' h1 hy (by
        change k.val.2 ∈ Finset.univ.map (C.prog.pos j')
        rw [← hc]
        exact Finset.mem_map_of_mem _ (Finset.mem_univ c))
    have hread : ∀ (s : B → Sc) X c,
        Function.update s k.val.2 X (C.prog.pos j' c) = s (C.prog.pos j' c) :=
      fun s X c => Function.update_of_ne (hb c) _ _
    have hkeep : ∀ g (s : B → Sc), Function.extend (C.prog.pos j') g s k.val.2 = s k.val.2 :=
      fun g s => Function.extend_apply' _ _ _ fun ⟨c, hc⟩ => hb c hc
    refine ⟨fun o => ?_, fun o => ?_, fun ox oy => ?_⟩
    · obtain ⟨v, hv⟩ := K.exists_compile_upd_eq C hxa o
      rw [hv]
      refine K.compile_gate_eq C hyl ?_
      simp only [csel, cupd, hread]
      rfl
    · obtain ⟨w, hw⟩ := K.exists_compile_upd_eq C hyl o
      rw [hw]
      refine K.compile_gate_eq C hxa ?_
      simp only [csel, cupd, hkeep]
      rfl
    · obtain ⟨v, hv⟩ := K.exists_compile_upd_eq C hxa ox
      obtain ⟨w, hw⟩ := K.exists_compile_upd_eq C hyl oy
      simp only [hv, hw, cupd, hread, hkeep,
        fun g e c => extend_update_of_forall_ne (f := C.prog.pos j') g e hb c]
  · rw [hyl] at hlt
    rw [K.segOf_ce_of_inr C hyl] at hy
    have hkk : k ≠ k' := fun h => hyk ((K.isEC_ce_iff C y k).2 ⟨a', h ▸ hyl⟩)
    have hle : k.val.1.val ≤ k'.val.1.val := by
      simp only [ckey, Prod.Lex.toLex_lt_toLex] at hlt
      omega
    have hbb : k.val.2 ≠ k'.val.2 :=
      C.layout.lblk_ne_of_live (v := k'.val.1.val + 1) ⟨by change k.val.1.val < _; omega, hy⟩
        (C.layout.live_of_prod_eq rfl) hkk
    refine ⟨fun o => ?_, fun o => ?_, fun ox oy => ?_⟩
    · obtain ⟨v, hv⟩ := K.exists_compile_upd_eq C hxa o
      rw [hv]
      refine K.compile_gate_eq C hyl ?_
      simp only [csel, cupd, Function.update_of_ne hbb.symm]
      rfl
    · obtain ⟨w, hw⟩ := K.exists_compile_upd_eq C hyl o
      rw [hw]
      refine K.compile_gate_eq C hxa ?_
      simp only [csel, cupd, Function.update_of_ne hbb]
      rfl
    · obtain ⟨v, hv⟩ := K.exists_compile_upd_eq C hxa ox
      obtain ⟨w, hw⟩ := K.exists_compile_upd_eq C hyl oy
      simp only [hv, hw, cupd, Function.update_of_ne hbb, Function.update_of_ne hbb.symm,
        Function.update_comm hbb]

/-- The EC locations do not change the memory of `C`. -/
theorem ec_mdec (x : Fin (K.nc C + 2)) (k : Layout.ULink C.blk) (h : IsEC (K.ce C) x k)
    (m : M × (B → Sc)) (o : (K.compile C).cm.O x) : ((K.compile C).cm.upd x m o).1 = m.1 := by
  obtain ⟨a, ha⟩ := (K.isEC_ce_iff C x k).1 h
  obtain ⟨v, hv⟩ := K.exists_compile_upd_eq C ha o
  rw [hv]
  rfl

/-- **The decoded outcome of the gadget of `j`**: an outcome whose visible part is read by
`fin` off the scratch of the blocks of `j` after the gadget, run from the initial memory with
the given outcomes. -/
noncomputable def dlab (j : Fin (n + 2))
    (o : (K.compile C).cm.OPath (gadList (K.ce C) j)) : C.cm.O j :=
  A'.rep (C.prog.sh j) (K.fin (C.prog.sh j) fun c =>
    ((K.compile C).cm.runMem (gadList (K.ce C) j) (C.m0, fun _ => K.s0) o).2 (C.prog.pos j c))

/-- **The locations of the gadget of `j` in time order** are its locations in the order of their
positions. -/
theorem gadList_ce_eq (j : Fin (n + 2)) :
    gadList (K.ce C) j = (List.finRange (K.ng (C.prog.sh j) + 2)).map
      fun i => (K.locE C).symm (.inl ⟨j, i⟩) := by
  refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) ((List.pairwise_lt_finRange _).filter _)
    (List.pairwise_map.2 ((List.pairwise_lt_finRange _).imp fun h =>
      (K.locE_symm_inl_lt_iff C j _ _).2 h)) fun x => ?_
  simp only [gadList, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
    List.mem_map, K.isGad_ce_iff C x j, Equiv.symm_apply_eq]
  exact exists_congr fun i => eq_comm

/-- When the gadget of `j` has outcomes, each of its locations has a visible outcome. -/
theorem nonempty_gad_ov (j : Fin (n + 2)) (o : (K.compile C).cm.OPath (gadList (K.ce C) j)) :
    Nonempty (∀ i, A.Ov (K.gsh (C.prog.sh j) i)) :=
  ⟨fun i => (K.nonempty_ov_of_locE C (Equiv.apply_symm_apply (K.locE C) (.inl ⟨j, i⟩))
    (CMCircuit.OPath.nonempty_of_mem o (by
      rw [K.gadList_ce_eq C j]
      exact List.mem_map_of_mem (List.mem_finRange i)))).some⟩

/-- Along the locations of the gadget of `j` at the positions of a list without repetition, the
compiled circuit updates its memory as these locations do with some visible outcomes. -/
theorem exists_runMem_gad (j : Fin (n + 2)) (ov₀ : ∀ i, A.Ov (K.gsh (C.prog.sh j) i)) :
    ∀ (L : List (Fin (K.ng (C.prog.sh j) + 2))), L.Nodup →
    ∀ o : (K.compile C).cm.OPath (L.map fun i => (K.locE C).symm (.inl ⟨j, i⟩)),
    ∃ ov : ∀ i, A.Ov (K.gsh (C.prog.sh j) i), ∀ m,
      (K.compile C).cm.runMem (L.map fun i => (K.locE C).symm (.inl ⟨j, i⟩)) m o =
        L.foldl (fun m i => K.cupd C (.inl ⟨j, i⟩) m (ov i)) m
  | [], _, _ => ⟨ov₀, fun _ => rfl⟩
  | i :: L, hL, o => by
    obtain ⟨hi, hL⟩ := List.nodup_cons.1 hL
    obtain ⟨v, hv⟩ : ∃ v : A.Ov (K.gsh (C.prog.sh j) i), ∀ m,
        (K.compile C).cm.upd ((K.locE C).symm (.inl ⟨j, i⟩)) m o.1 =
          K.cupd C (.inl ⟨j, i⟩) m v :=
      K.exists_compile_upd_eq C (Equiv.apply_symm_apply (K.locE C) (.inl ⟨j, i⟩)) o.1
    obtain ⟨ov, hov⟩ := exists_runMem_gad j ov₀ L hL o.2
    refine ⟨Function.update ov i v, fun m => ?_⟩
    change (K.compile C).cm.runMem _ ((K.compile C).cm.upd _ m o.1) o.2 = _
    have h1 : K.cupd C (.inl ⟨j, i⟩) m (Function.update ov i v i) = K.cupd C (.inl ⟨j, i⟩) m v :=
      congrArg (K.cupd C (.inl ⟨j, i⟩) m) (Function.update_self i v ov)
    rw [hv, hov, List.foldl_cons, h1]
    exact List.foldl_ext _ _ _ fun m i' hi' => by
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hi' hi)]

/-- **The memory after the first `k` locations of the gadget of `j`**: the memory of `C` is
kept up to the last location, which updates it as `j` with the outcome read by `fin`; the
scratch of the blocks of `j` is that of the gadget run alone. -/
theorem foldl_take_gad (j : Fin (n + 2)) (ov : ∀ i, A.Ov (K.gsh (C.prog.sh j) i))
    (m : M × (B → Sc)) (k : ℕ) (hk : k ≤ K.ng (C.prog.sh j) + 2) :
    (((List.finRange (K.ng (C.prog.sh j) + 2)).take k).foldl
        (fun m i => K.cupd C (.inl ⟨j, i⟩) m (ov i)) m).1 =
      (if k = K.ng (C.prog.sh j) + 2 then C.prog.upd j m.1 (K.fin (C.prog.sh j)
        ((K.gadAt (C.prog.sh j) (C.prog.sel j m.1)).runTo (fun c => m.2 (C.prog.pos j c)) ov k))
      else m.1) ∧
    (fun c => (((List.finRange (K.ng (C.prog.sh j) + 2)).take k).foldl
        (fun m i => K.cupd C (.inl ⟨j, i⟩) m (ov i)) m).2 (C.prog.pos j c)) =
      (K.gadAt (C.prog.sh j) (C.prog.sel j m.1)).runTo (fun c => m.2 (C.prog.pos j c)) ov k := by
  induction k with
  | zero => exact ⟨(ite_eq_right (by omega)).symm, rfl⟩
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    rw [ite_eq_right (by omega)] at ih1
    set F := ((List.finRange (K.ng (C.prog.sh j) + 2)).take k).foldl
      (fun m i => K.cupd C (.inl ⟨j, i⟩) m (ov i)) m with hF
    have hk' : k < K.ng (C.prog.sh j) + 2 := by omega
    have hfr : (List.finRange (K.ng (C.prog.sh j) + 2))[k]? = some ⟨k, hk'⟩ := by
      rw [List.getElem?_eq_getElem (by simpa using hk')]
      simp
    have hR : K.gupd (C.prog.sh j) ⟨k, hk'⟩ (C.prog.sel j m.1) (fun c => F.2 (C.prog.pos j c))
        (ov ⟨k, hk'⟩) = (K.gadAt (C.prog.sh j) (C.prog.sel j m.1)).runTo
          (fun c => m.2 (C.prog.pos j c)) ov (k + 1) := by
      rw [ih2]
      exact ((K.gadAt (C.prog.sh j) (C.prog.sel j m.1)).runTo_succ _ ov ⟨k, hk'⟩).symm
    rw [List.take_add_one, List.foldl_append, hfr, ← hF]
    simp only [Option.toList_some, List.foldl_cons, List.foldl_nil, cupd, ih1]
    refine ⟨?_, funext fun c => ?_⟩
    · by_cases hl : k + 1 = K.ng (C.prog.sh j) + 2
      · rw [ite_eq_left hl, ite_eq_left (Fin.ext (by simp; omega))]
        exact congrArg _ (congrArg _ hR)
      · rw [ite_eq_right hl, ite_eq_right fun h => hl (by simpa [Fin.ext_iff] using h)]
    · rw [(C.prog.pos j).injective.extend_apply]
      exact congrFun hR c

/-- The gadget of `j` updates the memory of `C` as `j` with its decoded outcome. -/
theorem gad_upd (j : Fin (n + 2)) (m : M × (B → Sc))
    (o : (K.compile C).cm.OPath (gadList (K.ce C) j)) :
    ((K.compile C).cm.runMem (gadList (K.ce C) j) m o).1 = C.cm.upd j m.1 (K.dlab C j o) := by
  obtain ⟨ov₀⟩ := K.nonempty_gad_ov C j o
  unfold dlab
  generalize hl : gadList (K.ce C) j = l at o ⊢
  rw [K.gadList_ce_eq C j] at hl
  subst hl
  obtain ⟨ov, hov⟩ := K.exists_runMem_gad C j ov₀ _ (List.nodup_finRange _) o
  have hN : (List.finRange (K.ng (C.prog.sh j) + 2)).take (K.ng (C.prog.sh j) + 2) =
      List.finRange (K.ng (C.prog.sh j) + 2) :=
    List.take_of_length_le List.length_finRange.le
  obtain ⟨h1, -⟩ := K.foldl_take_gad C j ov m _ le_rfl
  obtain ⟨-, h2⟩ := K.foldl_take_gad C j ov (C.m0, fun _ => K.s0) _ le_rfl
  rw [hN, ite_eq_left rfl] at h1
  rw [hN] at h2
  rw [hov, hov, h1, h2]
  change C.prog.upd j m.1 _ = C.prog.upd j m.1 (A'.vis _ (A'.rep _ _))
  rw [A'.vis_rep]
  exact congrArg _ (K.fin_indep _ _ _ _ _ ov)

/-- The locations of EC gadgets keep the memory of `C`. -/
theorem runMem_fst_of_isEC : ∀ (l : List (Fin (K.nc C + 2))),
    (∀ x ∈ l, ∃ k, IsEC (K.ce C) x k) →
    ∀ (m : M × (B → Sc)) (o : (K.compile C).cm.OPath l), ((K.compile C).cm.runMem l m o).1 = m.1
  | [], _, _, _ => rfl
  | x :: l, h, m, o => by
    obtain ⟨k, hk⟩ := h x List.mem_cons_self
    change ((K.compile C).cm.runMem l ((K.compile C).cm.upd x m o.1) o.2).1 = _
    rw [runMem_fst_of_isEC l (fun y hy => h y (List.mem_cons_of_mem x hy)), K.ec_mdec C x k hk]

/-- Along the locations of the gadget of `j` at consecutive positions, two memories select the
same instruments when, at the first position, they select the parameter `p` of `j` and their
scratches of the blocks of `j` are reached by the gadget with the same outcomes. -/
theorem sameGates_gad_aux (j : Fin (n + 2)) (p : A'.P (C.prog.sh j)) :
    ∀ (L : List (Fin (K.ng (C.prog.sh j) + 2))), L.Pairwise (· < ·) →
    (∀ i ∈ L, ∀ i', i < i' → i' ∈ L) →
    ∀ m₁ m₂ : M × (B → Sc), (∀ i ∈ L, (∀ i' ∈ L, i ≤ i') →
      C.prog.sel j m₁.1 = p ∧ C.prog.sel j m₂.1 = p ∧
      (K.gadAt (C.prog.sh j) p).Twin i.val (fun c => m₁.2 (C.prog.pos j c))
        (fun c => m₂.2 (C.prog.pos j c))) →
    ∀ o : (K.compile C).cm.OPath (L.map fun i => (K.locE C).symm (.inl ⟨j, i⟩)),
    (K.compile C).cm.SameGates (L.map fun i => (K.locE C).symm (.inl ⟨j, i⟩)) m₁ m₂ o
  | [], _, _, _, _, _, _ => trivial
  | i :: L, hs, hup, m₁, m₂, hinv, o => by
    obtain ⟨hlt, hs⟩ := List.pairwise_cons.1 hs
    obtain ⟨h₁, h₂, htw⟩ := hinv i List.mem_cons_self fun i' hi' => by
      rcases List.mem_cons.1 hi' with rfl | hi'
      · exact le_rfl
      · exact (hlt i' hi').le
    have hc := Equiv.apply_symm_apply (K.locE C) (.inl ⟨j, i⟩)
    obtain ⟨v, hv⟩ : ∃ v : A.Ov (K.gsh (C.prog.sh j) i), ∀ m,
        (K.compile C).cm.upd ((K.locE C).symm (.inl ⟨j, i⟩)) m o.1 =
          K.cupd C (.inl ⟨j, i⟩) m v :=
      K.exists_compile_upd_eq C hc o.1
    refine (CMCircuit.sameGates_cons_iff _ _ _ _ o).2 ⟨K.compile_gate_eq C hc ?_, ?_⟩
    · obtain ⟨t₁, t₂, ov, e₁, e₂⟩ := htw
      change K.gsel _ i (C.prog.sel j m₁.1) _ = K.gsel _ i (C.prog.sel j m₂.1) _
      rw [h₁, h₂, e₁, e₂]
      exact K.gad_self _ p t₁ t₂ ov i
    · rw [hv, hv]
      refine sameGates_gad_aux j p L hs (fun i' hi' i'' h => ?_) _ _ (fun i' hi' hmin => ?_) o.2
      · rcases List.mem_cons.1 (hup i' (List.mem_cons_of_mem _ hi') i'' h) with rfl | h''
        · exact absurd (hlt i' hi') (not_lt.2 h.le)
        · exact h''
      · have hii : i < i' := hlt i' hi'
        have hval : i'.val = i.val + 1 := by
          by_contra hne
          have hlt' : i.val + 1 < i'.val := by
            have := Fin.lt_def.1 hii
            omega
          have hmem : (⟨i.val + 1, by omega⟩ : Fin _) ∈ L := by
            rcases List.mem_cons.1 (hup i List.mem_cons_self ⟨i.val + 1, by omega⟩
              (Fin.lt_def.2 (by simp))) with h | h
            · exact absurd (congrArg Fin.val h) (by simp)
            · exact h
          exact absurd (Fin.le_def.1 (hmin _ hmem)) (by simp only; omega)
        have hnl : i ≠ Fin.last _ := fun h => by
          have := i'.isLt
          rw [Fin.ext_iff, Fin.val_last] at h
          omega
        have hfst : ∀ m, (K.cupd C (.inl ⟨j, i⟩) m v).1 = m.1 := fun m => ite_eq_right hnl
        have hsnd : ∀ m, (fun c => (K.cupd C (.inl ⟨j, i⟩) m v).2 (C.prog.pos j c)) =
            K.gupd (C.prog.sh j) i (C.prog.sel j m.1) (fun c => m.2 (C.prog.pos j c)) v :=
          fun m => funext fun c => (C.prog.pos j).injective.extend_apply _ _ _
        refine ⟨by rw [hfst, h₁], by rw [hfst, h₂], ?_⟩
        rw [hsnd, hsnd, h₁, h₂, hval]
        exact htw.upd v

/-- Along the gadget of `j`, two memories selecting the same parameter of `j` select the same
instruments. -/
theorem sameGates_gadList (j : Fin (n + 2)) (m₁ m₂ : M × (B → Sc))
    (h : C.prog.sel j m₁.1 = C.prog.sel j m₂.1)
    (o : (K.compile C).cm.OPath (gadList (K.ce C) j)) :
    (K.compile C).cm.SameGates (gadList (K.ce C) j) m₁ m₂ o := by
  have hne := K.nonempty_gad_ov C j o
  generalize hl : gadList (K.ce C) j = l at o ⊢
  rw [K.gadList_ce_eq C j] at hl
  subst hl
  refine K.sameGates_gad_aux C j (C.prog.sel j m₁.1) _ (List.pairwise_lt_finRange _)
    (fun _ _ i' _ => List.mem_finRange i') m₁ m₂ (fun i _ hmin => ⟨rfl, h.symm, ?_⟩) o
  have hi : i.val = 0 := Nat.le_zero.1 (hmin ⟨0, by omega⟩ (List.mem_finRange _))
  rw [hi]
  exact Prog.twin_zero _ hne _ _

/-- Along a time-ordered list of locations of EC gadgets of links on distinct blocks, two
memories select the same instruments when, for every link, their scratches of its block are
reached by its EC gadget with the same outcomes before its first location in the list. -/
theorem sameGates_ec_aux (P : Layout.ULink C.blk → Prop)
    (hP : ∀ k k', P k → P k' → k.val.2 = k'.val.2 → k = k')
    (q : Fin (K.nc C + 2) → Bool) (hq : ∀ x, q x = true ↔ ∃ k, P k ∧ IsEC (K.ce C) x k) :
    ∀ (l : List (Fin (K.nc C + 2))) (t : ℕ), l.Pairwise (· < ·) →
    (∀ x, x ∈ l ↔ q x = true ∧ t ≤ x.val) →
    ∀ m₁ m₂ : M × (B → Sc), (∀ k, P k → ∀ a, (K.locE C).symm (.inr (k, a)) ∈ l →
      (∀ a' < a, (K.locE C).symm (.inr (k, a')) ∉ l) →
      K.ec.Twin a.val (m₁.2 k.val.2) (m₂.2 k.val.2)) →
    ∀ o : (K.compile C).cm.OPath l, (K.compile C).cm.SameGates l m₁ m₂ o
  | [], _, _, _, _, _, _, _ => trivial
  | y :: l, t, hs, hmem, m₁, m₂, hinv, o => by
    obtain ⟨hlt, hs⟩ := List.pairwise_cons.1 hs
    have hty : t ≤ y.val := ((hmem y).1 List.mem_cons_self).2
    have hmem' : ∀ x, x ∈ l ↔ q x = true ∧ y.val + 1 ≤ x.val := fun x =>
      ⟨fun hx => ⟨((hmem x).1 (List.mem_cons_of_mem _ hx)).1, hlt x hx⟩, fun ⟨hqx, hyx⟩ => by
        rcases List.mem_cons.1 ((hmem x).2 ⟨hqx, by omega⟩) with rfl | h
        · omega
        · exact h⟩
    obtain ⟨k₀, hPk₀, hk₀⟩ := (hq y).1 ((hmem y).1 List.mem_cons_self).1
    obtain ⟨a₀, hya⟩ := (K.isEC_ce_iff C y k₀).1 hk₀
    have hy : y = (K.locE C).symm (.inr (k₀, a₀)) := (Equiv.eq_symm_apply _).2 hya
    have htw := hinv k₀ hPk₀ a₀ (hy ▸ List.mem_cons_self) fun a' ha' h => by
      rcases List.mem_cons.1 h with h | h
      · rw [hy] at h
        have := congrArg Prod.snd (Sum.inr_injective ((K.locE C).symm.injective h))
        exact absurd this (Fin.ne_of_lt ha')
      · have := hlt _ h
        rw [hy, K.locE_symm_inr_lt_iff] at this
        exact absurd ha' (not_lt.2 this.le)
    obtain ⟨v, hv⟩ := K.exists_compile_upd_eq C hya o.1
    refine (CMCircuit.sameGates_cons_iff _ _ _ _ o).2 ⟨K.compile_gate_eq C hya ?_, ?_⟩
    · obtain ⟨t₁, t₂, ov, e₁, e₂⟩ := htw
      change K.ec.sel a₀ (m₁.2 k₀.val.2) = K.ec.sel a₀ (m₂.2 k₀.val.2)
      rw [e₁, e₂]
      exact K.ec_self t₁ t₂ ov a₀
    · rw [hv, hv]
      refine sameGates_ec_aux P hP q hq l (y.val + 1) hs hmem' _ _
        (fun k hPk a ha hmin => ?_) o.2
      by_cases hk : k = k₀
      · rw [hk] at ha hmin ⊢
        have hya' : y < (K.locE C).symm (.inr (k₀, a)) := hlt _ ha
        rw [hy, K.locE_symm_inr_lt_iff] at hya'
        have hval : a.val = a₀.val + 1 := by
          by_contra hne
          have h2 : a₀.val + 1 < a.val := by
            have := Fin.lt_def.1 hya'
            omega
          have hlt₁ : y < (K.locE C).symm (.inr (k₀, ⟨a₀.val + 1, by omega⟩)) := by
            rw [hy, K.locE_symm_inr_lt_iff]
            exact Fin.lt_def.2 (by simp)
          exact hmin ⟨a₀.val + 1, by omega⟩ (Fin.lt_def.2 h2) ((hmem' _).2
            ⟨(hq _).2 ⟨k₀, hPk₀, (K.isEC_ce_iff C _ k₀).2 ⟨_, Equiv.apply_symm_apply _ _⟩⟩,
              hlt₁⟩)
        rw [hval]
        change K.ec.Twin (a₀.val + 1) (Function.update m₁.2 k₀.val.2 _ k₀.val.2)
          (Function.update m₂.2 k₀.val.2 _ k₀.val.2)
        rw [Function.update_self, Function.update_self]
        exact htw.upd v
      · have hb : k.val.2 ≠ k₀.val.2 := fun h => hk (hP k k₀ hPk hPk₀ h)
        change K.ec.Twin a.val (Function.update m₁.2 k₀.val.2 _ k.val.2)
          (Function.update m₂.2 k₀.val.2 _ k.val.2)
        rw [Function.update_of_ne hb, Function.update_of_ne hb]
        refine hinv k hPk a (List.mem_cons_of_mem _ ha) fun a' ha' h => ?_
        rcases List.mem_cons.1 h with h | h
        · rw [hy] at h
          exact hk (congrArg Prod.fst (Sum.inr_injective ((K.locE C).symm.injective h)))
        · exact hmin a' ha' h

/-- Along the time-ordered locations of the EC gadgets of links on distinct blocks, any two
memories select the same instruments. -/
theorem sameGates_filter_ec (P : Layout.ULink C.blk → Prop)
    (hP : ∀ k k', P k → P k' → k.val.2 = k'.val.2 → k = k')
    (q : Fin (K.nc C + 2) → Bool) (hq : ∀ x, q x = true ↔ ∃ k, P k ∧ IsEC (K.ce C) x k)
    (m₁ m₂ : M × (B → Sc))
    (o : (K.compile C).cm.OPath ((List.finRange (K.nc C + 2)).filter q)) :
    (K.compile C).cm.SameGates ((List.finRange (K.nc C + 2)).filter q) m₁ m₂ o := by
  have hmemq : ∀ k, P k → ∀ a,
      (K.locE C).symm (.inr (k, a)) ∈ (List.finRange (K.nc C + 2)).filter q := fun k hk a =>
    List.mem_filter.2 ⟨List.mem_finRange _,
      (hq _).2 ⟨k, hk, (K.isEC_ce_iff C _ k).2 ⟨a, Equiv.apply_symm_apply _ _⟩⟩⟩
  refine K.sameGates_ec_aux C P hP q hq _ 0 ((List.pairwise_lt_finRange _).filter _)
    (fun x => by simp) m₁ m₂ (fun k hk a _ hmin => ?_) o
  have ha : a.val = 0 := by
    by_contra h
    exact hmin ⟨0, by omega⟩ (Fin.lt_def.2 (by simp only; omega)) (hmemq k hk _)
  rw [ha]
  exact Prog.twin_zero _ ⟨fun i => (K.nonempty_ov_of_locE C
    (Equiv.apply_symm_apply (K.locE C) (.inr (k, i)))
    (CMCircuit.OPath.nonempty_of_mem o (hmemq k hk i))).some⟩ _ _

/-- The instruments selected along a rectangle depend on the initial memory only through the
instrument it selects at `j`. -/
theorem rect_gate (Bd : Finset (Fin (n + 2))) (j : Fin (n + 2)) (m₁ m₂ : M × (B → Sc))
    (h : C.cm.gate j m₁.1 = C.cm.gate j m₂.1)
    (o : (K.compile C).cm.OPath (rectList (K.ce C) C.layout Bd j)) :
    (K.compile C).cm.SameGates (rectList (K.ce C) C.layout Bd j) m₁ m₂ o := by
  have hsel : C.prog.sel j m₁.1 = C.prog.sel j m₂.1 := by
    have := nonempty_of_norm C.input_norm
    exact A'.gate_inj _ (funext fun o => lift_injective (C.prog.pos j) (congrFun h o))
  have hmoved : ∀ m₁ m₂ o,
      (K.compile C).cm.SameGates (movedList (K.ce C) C.layout Bd j) m₁ m₂ o :=
    K.sameGates_filter_ec C (fun k => j ∈ Bd ∧ C.layout.W.cons k = j)
      (fun k k' hk hk' hb => by_contra fun hne => C.layout.lblk_ne_of_live
        (C.layout.live_of_cons_eq hk.2) (C.layout.live_of_cons_eq hk'.2) hne hb) _
      fun x => by
        simp only [decide_eq_true_eq]
        exact ⟨fun ⟨hj, k, hk, hc⟩ => ⟨k, ⟨hj, hc⟩, hk⟩, fun ⟨k, ⟨hj, hc⟩, hk⟩ => ⟨hj, k, hk, hc⟩⟩
  have hkept : ∀ m₁ m₂ o,
      (K.compile C).cm.SameGates (keptList (K.ce C) C.layout Bd j) m₁ m₂ o :=
    K.sameGates_filter_ec C (fun k => C.layout.W.prod k = j ∧ C.layout.W.cons k ∉ Bd)
      (fun k k' hk hk' hb => C.layout.lblk_inj k k' (hk.1.trans hk'.1.symm) hb) _
      fun x => by
        simp only [decide_eq_true_eq]
        exact ⟨fun ⟨k, hk, hp, hc⟩ => ⟨k, ⟨hp, hc⟩, hk⟩, fun ⟨k, ⟨hp, hc⟩, hk⟩ => ⟨k, hk, hp, hc⟩⟩
  have hec : ∀ x ∈ movedList (K.ce C) C.layout Bd j, ∃ k, IsEC (K.ce C) x k := fun x hx => by
    obtain ⟨-, k, hk, -⟩ := of_decide_eq_true (List.mem_filter.1 hx).2
    exact ⟨k, hk⟩
  unfold rectList
  refine CMCircuit.sameGates_append_of o
    (CMCircuit.sameGates_append_of _ (hmoved _ _ _) ?_) (hkept _ _ _)
  refine K.sameGates_gadList C j _ _ ?_ _
  rw [K.runMem_fst_of_isEC C _ hec, K.runMem_fst_of_isEC C _ hec]
  exact hsel

end Kit

end HilbertMB
