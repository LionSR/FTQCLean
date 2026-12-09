/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.UnencodeSoundOne

/-!
# Well-formedness of preparation and unencoding at every level

A circuit is well formed when on every qubit the first operation is a preparation and no
preparation follows and no measurement precedes another operation on it (Gottesman,
`arXiv:1310.2984v3`, Definition 10.1). This file proves that one step of unencoding
(`Gadgets.Unenc.step`) is well formed (`Gadgets.Unenc.wellFormed_step`), so that preparation and
unencoding at every level is (`Gadgets.Unenc.wellFormed_lev`), when the gadgets are well formed
(`Gadgets.IsWellFormed`, under which encoding preserves well-formedness), the logical circuit is
well formed with output qubits that are acted on and never measured, and the decoding gadget is
well formed in the sense of `Gadgets.Unenc.IsWellFormed`: its ancillas are well formed, it never
prepares a qubit of its input block, any two of its operations on a qubit of the block may follow
each other, and its output ancilla is acted on and never measured (Gottesman, Section 6, lines
449–502; Aliferis–Gottesman–Preskill, `quant-ph/0504218`, the decoding of a block to the physical
level). The input block of the decoding gadget is the output block of the encoded
circuit, which no measurement acts on, so the operations of the gadget on it may follow those of
the encoded circuit.

## Main definitions

* `FTQCLean.Tower.KindListWF`: well-formedness of a list of operations on one qubit.
* `FTQCLean.Tower.Gadgets.Unenc.IsWellFormed`: well-formedness of a decoding gadget.

## Main statements

* `FTQCLean.Tower.Gadgets.Unenc.wellFormed_step`: one step of unencoding is well formed.
* `FTQCLean.Tower.Gadgets.Unenc.exists_out_mem_support`: the output qubits are acted on at every
  level.

**Scope restriction (unencoding semantics):** this file supplies the well-formedness hypothesis of
the soundness of unencoding; the remaining hypotheses are recorded in
`docs/paper-gaps/gottesman_unencoding.tex`.
-/

open Finset

namespace FTQCLean.Tower

/-! ### Well-formedness of a list of operations on one qubit -/

/-- **Well-formedness on one qubit** of a list of operations with kinds `κ`, the operations on the
qubit being those satisfying `h`: the first of them is a preparation, and any two of them may
follow each other in the order of the list. -/
def KindListWF {α : Type*} (κ : α → Kind) (h : α → Prop) (ℓ : List α) : Prop :=
  (∀ l, ℓ.find? (fun x => @decide (h x) (Classical.dec _)) = some l → (κ l).IsPrep) ∧
    ℓ.Pairwise fun l l' => h l → h l' → Kind.MayPrecede (κ l) (κ l')

namespace KindListWF

variable {α β : Type*} {κ : α → Kind} {h : α → Prop}

attribute [local instance] Classical.dec

theorem of_noHit {ℓ : List α} (hn : ∀ a ∈ ℓ, ¬ h a) : KindListWF κ h ℓ :=
  ⟨fun l hl => absurd (by simpa using List.find?_some hl) (hn l (List.mem_of_find?_eq_some hl)),
    List.pairwise_of_forall_mem_list fun a ha _ _ ha' _ => absurd ha' (hn a ha)⟩

theorem find?_eq_none_of_noHit {ℓ : List α} (hn : ∀ a ∈ ℓ, ¬ h a) :
    ℓ.find? (fun x => decide (h x)) = none :=
  List.find?_eq_none.2 fun b hb hb' => hn b hb (of_decide_eq_true hb')

theorem append_right {ℓ₁ ℓ₂ : List α} (h₁ : KindListWF κ h ℓ₁) (hn : ∀ b ∈ ℓ₂, ¬ h b) :
    KindListWF κ h (ℓ₁ ++ ℓ₂) := by
  refine ⟨fun l hl => h₁.1 l ?_, List.pairwise_append.2
    ⟨h₁.2, (of_noHit hn).2, fun _ _ b hb _ hb' => absurd hb' (hn b hb)⟩⟩
  rwa [List.find?_append, find?_eq_none_of_noHit hn, Option.or_none] at hl

theorem append_left {ℓ₁ ℓ₂ : List α} (hn : ∀ a ∈ ℓ₁, ¬ h a) (h₂ : KindListWF κ h ℓ₂) :
    KindListWF κ h (ℓ₁ ++ ℓ₂) := by
  refine ⟨fun l hl => h₂.1 l ?_, List.pairwise_append.2
    ⟨(of_noHit hn).2, h₂.2, fun a ha _ _ ha' _ => absurd ha' (hn a ha)⟩⟩
  rwa [List.find?_append, find?_eq_none_of_noHit hn, Option.none_or] at hl

theorem append {ℓ₁ ℓ₂ : List α} (h₁ : KindListWF κ h ℓ₁) (hex : ∃ a ∈ ℓ₁, h a)
    (h₂ : ℓ₂.Pairwise fun l l' => h l → h l' → Kind.MayPrecede (κ l) (κ l'))
    (hx : ∀ a ∈ ℓ₁, ∀ b ∈ ℓ₂, h a → h b → Kind.MayPrecede (κ a) (κ b)) :
    KindListWF κ h (ℓ₁ ++ ℓ₂) := by
  obtain ⟨a, ha, hha⟩ := hex
  obtain ⟨l₀, hl₀⟩ : ∃ l₀, ℓ₁.find? (fun x => decide (h x)) = some l₀ :=
    Option.ne_none_iff_exists'.1 fun h' => List.find?_eq_none.1 h' a ha (decide_eq_true hha)
  refine ⟨fun l hl => ?_, List.pairwise_append.2 ⟨h₁.2, h₂, hx⟩⟩
  rw [List.find?_append, hl₀, Option.some_or] at hl
  exact h₁.1 l (hl₀.trans hl)

theorem of_map {f : β → α} {ℓ : List β} (H : KindListWF (κ ∘ f) (h ∘ f) ℓ) :
    KindListWF κ h (ℓ.map f) := by
  refine ⟨fun l hl => ?_, List.pairwise_map.2 H.2⟩
  rw [List.find?_map] at hl
  obtain ⟨l', hl', rfl⟩ := Option.map_eq_some_iff.1 hl
  exact H.1 l' hl'

theorem congr {κ' : α → Kind} {h' : α → Prop} {ℓ : List α}
    (hκ : ∀ a, κ a = κ' a) (hh : ∀ a, h a ↔ h' a) (H : KindListWF κ h ℓ) :
    KindListWF κ' h' ℓ := by
  have hp : (fun x => decide (h x)) = fun x => decide (h' x) :=
    funext fun x => decide_eq_decide.2 (hh x)
  refine ⟨fun l hl => hκ l ▸ H.1 l (hp ▸ hl), H.2.imp fun H' ha hb => ?_⟩
  rw [← hκ, ← hκ]
  exact H' ((hh _).2 ha) ((hh _).2 hb)

theorem pairwise_of_map {f : β → α} {ℓ : List β}
    (H : ℓ.Pairwise fun l l' => h (f l) → h (f l') → Kind.MayPrecede (κ (f l)) (κ (f l'))) :
    (ℓ.map f).Pairwise fun l l' => h l → h l' → Kind.MayPrecede (κ l) (κ l') :=
  List.pairwise_map.2 H

end KindListWF

theorem Frag.qubitWF_iff {Q : Type} [DecidableEq Q] (P : Frag Q) (q : Q) :
    P.QubitWF q ↔ KindListWF (fun l => (P.op l).kind) (fun l => q ∈ (P.op l).support) P.order := by
  have hp : (fun l => decide (q ∈ (P.op l).support)) =
      fun l => @decide (q ∈ (P.op l).support) (Classical.dec _) :=
    funext fun _ => decide_eq_decide.2 Iff.rfl
  unfold QubitWF KindListWF
  rw [hp]

/-! ### The encoded circuit on the blocks of its qubits -/

namespace Gadgets

variable {G : Gadgets} {Out : Type}

/-- **Encoding acts on the block of every qubit that the circuit acts on**: the first location
on the qubit is a preparation, whose gadget acts on every qubit of the block. -/
theorem IsWellFormed.exists_mem_support_data (hG : G.IsWellFormed) {C : Circ Out}
    (hC : C.frag.WellFormed) {q : C.Q} (hq : ∃ L, q ∈ (C.frag.op L).support) (b : G.B) :
    ∃ x, (Sum.inl (q, b) : G.EncQ C) ∈ ((G.compile C).frag.op x).support := by
  obtain ⟨L, hL⟩ := hq
  obtain ⟨L₀, hL₀⟩ : ∃ L₀, C.frag.order.find? (fun L => decide (q ∈ (C.frag.op L).support)) =
      some L₀ := Option.ne_none_iff_exists'.1 fun h' =>
    List.find?_eq_none.1 h' L (C.frag.mem_order L) (decide_eq_true hL)
  have hL₀q : q ∈ (C.frag.op L₀).support := by simpa using List.find?_some hL₀
  have hk₀ := (((Frag.wellFormed_iff _).1 hC) q).1 L₀ hL₀
  obtain ⟨j₀, -, hj₀⟩ := mem_map.1 hL₀q
  obtain ⟨g₀, hg₀, -⟩ := hG.gate_prep _ hk₀ (j₀, b)
  have hg₀' : Sum.inl (j₀, b) ∈ ((G.gate (C.frag.op L₀).kind).op g₀).support := by
    simpa using List.find?_some hg₀
  exact ⟨⟨L₀, .inl g₀⟩, (G.data_mem_inl C).2 ⟨j₀, hj₀, hg₀'⟩⟩

/-- **Encoding does not measure the block of a qubit that the circuit does not measure.** -/
theorem IsWellFormed.not_isMeas_of_mem_support_data (hG : G.IsWellFormed) {C : Circ Out}
    {q : C.Q} (hq : ∀ L, q ∈ (C.frag.op L).support → ¬ (C.frag.op L).kind.IsMeas) {b : G.B}
    {x : G.EncLoc C} (hx : (Sum.inl (q, b) : G.EncQ C) ∈ ((G.compile C).frag.op x).support) :
    ¬ ((G.compile C).frag.op x).kind.IsMeas := by
  obtain ⟨L, g | p⟩ := x
  · obtain ⟨j, hj, hj'⟩ := (G.data_mem_inl C).1 hx
    exact hG.gate_not_meas _ (hq L (hj ▸ mem_map_of_mem _ (mem_univ j))) g _ hj'
  · exact (hG.ec_data p.2 b ((G.data_mem_inr C).1 hx).2).2

/-! ### One step of unencoding -/

namespace Unenc

variable (U : G.Unenc) {O : Type} [Fintype O] [DecidableEq O]

/-- **A well-formed decoding gadget** (Gottesman `1310.2984v3`, Definition 10.1 and Section 6):
its ancillas are well formed; it never prepares a qubit of its input block; any two of its
operations on a qubit of the block may follow each other; its output ancilla is acted on and
never measured. -/
structure IsWellFormed : Prop where
  /-- The ancillas are well formed. -/
  anc (a : U.UAnc) : U.frag.QubitWF (.inr a)
  /-- No preparation acts on the input block. -/
  block_not_prep (y : U.frag.Loc) (b : G.B) :
    .inl b ∈ (U.frag.op y).support → ¬ (U.frag.op y).kind.IsPrep
  /-- Any two operations on a qubit of the input block may follow each other. -/
  block_pairwise (b : G.B) : U.frag.order.Pairwise fun y y' =>
    .inl b ∈ (U.frag.op y).support → .inl b ∈ (U.frag.op y').support →
      Kind.MayPrecede (U.frag.op y).kind (U.frag.op y').kind
  /-- The output ancilla is acted on. -/
  out_mem : ∃ y, .inr U.out ∈ (U.frag.op y).support
  /-- The output ancilla is never measured. -/
  out_not_meas (y : U.frag.Loc) : .inr U.out ∈ (U.frag.op y).support →
    ¬ (U.frag.op y).kind.IsMeas

variable {U}

theorem mem_support_op_inl_iff {Y : OutCirc Out O} {l : (G.compile Y.circ).frag.Loc}
    {y : (G.compile Y.circ).Q} :
    (Sum.inl y : (U.step Y).circ.Q) ∈ ((U.step Y).circ.frag.op (Sum.inl l)).support ↔
      y ∈ ((G.compile Y.circ).frag.op l).support := by
  constructor
  · intro h
    obtain ⟨i, -, hi⟩ := mem_map.1 h
    have hi' : (Sum.inl (((G.compile Y.circ).frag.op l).qubit i) : (U.step Y).circ.Q) =
      Sum.inl y := hi
    exact mem_map.2 ⟨i, mem_univ _, Sum.inl_injective hi'⟩
  · intro h
    obtain ⟨i, -, hi⟩ := mem_map.1 h
    exact mem_map.2 ⟨i, mem_univ _, congrArg Sum.inl hi⟩

theorem inr_notMem_support_op_inl {Y : OutCirc Out O} {l : (G.compile Y.circ).frag.Loc}
    {z : O × (G.B ⊕ U.UAnc)} :
    (Sum.inr z : (U.step Y).circ.Q) ∉ ((U.step Y).circ.frag.op (Sum.inl l)).support := by
  intro h
  obtain ⟨i, -, hi⟩ := mem_map.1 h
  have hi' : (Sum.inl (((G.compile Y.circ).frag.op l).qubit i) : (U.step Y).circ.Q) =
    Sum.inr z := hi
  exact Sum.inl_ne_inr hi'

theorem mem_support_op_inr_iff {Y : OutCirc Out O} {o : O} {y : U.frag.Loc}
    {x : (U.step Y).circ.Q} :
    x ∈ ((U.step Y).circ.frag.op (Sum.inr (o, y))).support ↔
      ∃ u ∈ (U.frag.op y).support, U.copyEmb Y o u = x := by
  constructor
  · intro h
    obtain ⟨i, -, hi⟩ := mem_map.1 h
    exact ⟨_, mem_map_of_mem _ (mem_univ i), hi⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨i, -, rfl⟩ := mem_map.1 hu
    exact mem_map_of_mem _ (mem_univ i)

theorem copyEmb_eq_inl_inl {Y : OutCirc Out O} {o : O} {u : G.B ⊕ U.UAnc} {q : Y.circ.Q}
    {b : G.B} (h : U.copyEmb Y o u = Sum.inl (Sum.inl (q, b))) :
    u = Sum.inl b ∧ Y.out o = q := by
  rcases u with b' | a
  · rw [copyEmb_inl] at h
    have h' := Prod.mk.inj (Sum.inl.inj (Sum.inl.inj h))
    exact ⟨h'.2 ▸ rfl, h'.1⟩
  · rw [copyEmb_inr] at h
    exact absurd h Sum.inr_ne_inl

variable (U)

/-- **One step of unencoding is well formed** if the gadgets are well formed, `Y` is well formed
with output qubits that are acted on and never measured, and the decoding gadget is well
formed. -/
theorem wellFormed_step (hG : G.IsWellFormed) (hU : U.IsWellFormed) {Y : OutCirc Out O}
    (hY : Y.circ.frag.WellFormed) (hYout : ∀ o, ∃ L, Y.out o ∈ (Y.circ.frag.op L).support)
    (hYmeas : ∀ o L, Y.out o ∈ (Y.circ.frag.op L).support → ¬ (Y.circ.frag.op L).kind.IsMeas) :
    (U.step Y).circ.frag.WellFormed := by
  have hCq := (Frag.wellFormed_iff _).1 (hG.wellFormed_compile hY)
  have hUq := fun a => (Frag.qubitWF_iff _ _).1 (hU.anc a)
  rw [Frag.wellFormed_iff]
  intro x
  rw [Frag.qubitWF_iff]
  rcases x with y | ⟨o, b | a⟩
  · by_cases hy : ∃ o b, y = Sum.inl (Y.out o, b)
    · obtain ⟨o, b, rfl⟩ := hy
      obtain ⟨pfx, sfx, hord, hother⟩ := U.exists_order_step Y o
      have hno : ∀ c ∈ pfx ++ sfx, ¬ (Sum.inl (Sum.inl (Y.out o, b)) : (U.step Y).circ.Q) ∈
          ((U.step Y).circ.frag.op c).support := by
        intro c hc hm
        obtain ⟨o', ho', z, rfl⟩ := hother c hc
        obtain ⟨u, -, hu⟩ := mem_support_op_inr_iff.1 hm
        exact ho' (Y.out.injective (copyEmb_eq_inl_inl hu).2)
      rw [hord]
      refine KindListWF.append_right (KindListWF.append
        (KindListWF.append_right (KindListWF.of_map (KindListWF.congr (fun _ => rfl)
          (fun _ => mem_support_op_inl_iff.symm) ((Frag.qubitWF_iff _ _).1 (hCq _))))
          fun c hc => hno c (List.mem_append_left _ hc)) ?_ ?_ ?_)
        fun c hc => hno c (List.mem_append_right _ hc)
      · obtain ⟨x, hx⟩ := hG.exists_mem_support_data hY (hYout o) b
        exact ⟨Sum.inl x, List.mem_append_left _
          (List.mem_map_of_mem ((G.compile Y.circ).frag.mem_order x)),
          mem_support_op_inl_iff.2 hx⟩
      · refine KindListWF.pairwise_of_map ((hU.block_pairwise b).imp fun H h₁ h₂ => H ?_ ?_)
        · obtain ⟨u, hu, he⟩ := mem_support_op_inr_iff.1 h₁
          exact (copyEmb_eq_inl_inl he).1 ▸ hu
        · obtain ⟨u, hu, he⟩ := mem_support_op_inr_iff.1 h₂
          exact (copyEmb_eq_inl_inl he).1 ▸ hu
      · intro c hc d hd hc' hd'
        obtain ⟨y', -, rfl⟩ := List.mem_map.1 hd
        obtain ⟨u, hu, he⟩ := mem_support_op_inr_iff.1 hd'
        refine ⟨hU.block_not_prep y' b ((copyEmb_eq_inl_inl he).1 ▸ hu), ?_⟩
        rcases List.mem_append.1 hc with hc | hc
        · obtain ⟨l, -, rfl⟩ := List.mem_map.1 hc
          exact hG.not_isMeas_of_mem_support_data (hYmeas o) (mem_support_op_inl_iff.1 hc')
        · exact absurd hc' (hno c (List.mem_append_left _ hc))
    · refine KindListWF.append_right (KindListWF.of_map (KindListWF.congr (fun _ => rfl)
        (fun _ => mem_support_op_inl_iff.symm) ((Frag.qubitWF_iff _ _).1 (hCq _))))
        fun c hc hm => ?_
      obtain ⟨⟨o', z⟩, -, rfl⟩ := List.mem_map.1 hc
      obtain ⟨u, -, hu⟩ := mem_support_op_inr_iff.1 hm
      rcases u with b' | a
      · rw [copyEmb_inl] at hu
        exact hy ⟨o', b', (Sum.inl.inj hu).symm⟩
      · rw [copyEmb_inr] at hu
        exact Sum.inr_ne_inl hu
  · refine KindListWF.of_noHit fun c _ hm => ?_
    rcases c with l | ⟨o', z⟩
    · exact inr_notMem_support_op_inl hm
    · obtain ⟨u, -, hu⟩ := mem_support_op_inr_iff.1 hm
      rcases u with b' | a
      · rw [copyEmb_inl] at hu
        exact Sum.inl_ne_inr hu
      · rw [copyEmb_inr] at hu
        exact Sum.inr_ne_inl (Prod.mk.inj (Sum.inr.inj hu)).2
  · obtain ⟨pfx, sfx, hord, hother⟩ := U.exists_order_step Y o
    have hno : ∀ c ∈ (((G.compile Y.circ).frag.order.map Sum.inl :
        List (U.step Y).circ.frag.Loc) ++ pfx) ++ sfx,
        ¬ (Sum.inr (o, Sum.inr a) : (U.step Y).circ.Q) ∈ ((U.step Y).circ.frag.op c).support := by
      intro c hc hm
      rcases List.mem_append.1 hc with hc | hc
      · rcases List.mem_append.1 hc with hc | hc
        · obtain ⟨l, -, rfl⟩ := List.mem_map.1 hc
          exact inr_notMem_support_op_inl hm
        · obtain ⟨o', ho', z, rfl⟩ := hother c (List.mem_append_left _ hc)
          obtain ⟨u, -, hu⟩ := mem_support_op_inr_iff.1 hm
          rcases u with b' | a'
          · rw [copyEmb_inl] at hu
            exact Sum.inl_ne_inr hu
          · rw [copyEmb_inr] at hu
            exact ho' (Prod.mk.inj (Sum.inr.inj hu)).1
      · obtain ⟨o', ho', z, rfl⟩ := hother c (List.mem_append_right _ hc)
        obtain ⟨u, -, hu⟩ := mem_support_op_inr_iff.1 hm
        rcases u with b' | a'
        · rw [copyEmb_inl] at hu
          exact Sum.inl_ne_inr hu
        · rw [copyEmb_inr] at hu
          exact ho' (Prod.mk.inj (Sum.inr.inj hu)).1
    rw [hord]
    refine KindListWF.append_right (KindListWF.append_left
      (fun c hc => hno c (List.mem_append_left _ hc)) (KindListWF.of_map
        (KindListWF.congr (fun _ => rfl) (fun y => ?_) (hUq a))))
      fun c hc => hno c (List.mem_append_right _ hc)
    refine ⟨fun h => mem_support_op_inr_iff.2 ⟨_, h, copyEmb_inr U Y o a⟩, fun h => ?_⟩
    obtain ⟨u, hu, he⟩ := mem_support_op_inr_iff.1 h
    rcases u with b' | a'
    · rw [copyEmb_inl] at he
      exact absurd he Sum.inl_ne_inr
    · rw [copyEmb_inr] at he
      obtain rfl := Sum.inr.inj (Prod.mk.inj (Sum.inr.inj he)).2
      exact hu

variable (X : OutCirc Out O)

/-- The output qubits are acted on at every level. -/
theorem exists_out_mem_support (hU : U.IsWellFormed)
    (hXout : ∀ o, ∃ L, X.out o ∈ (X.circ.frag.op L).support) :
    ∀ (n : ℕ) (o : O), ∃ L, (U.lev X n).out o ∈ ((U.lev X n).circ.frag.op L).support
  | 0, o => hXout o
  | n + 1, o => by
    obtain ⟨y, hy⟩ := hU.out_mem
    exact ⟨Sum.inr (o, y), mem_support_op_inr_iff.2 ⟨_, hy, rfl⟩⟩

end Unenc

end Gadgets

end FTQCLean.Tower
