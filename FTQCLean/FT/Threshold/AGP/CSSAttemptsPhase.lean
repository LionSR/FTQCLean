/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.CSSAttemptsStep

/-!
# `FT(D)` with attempts, on the attempts of the ancillas

On the locations of the attempts of a gadget (arXiv:quant-ph/0504218, §8.3), `FT(D)` with
`M + 1` attempts per ancilla (`AGP.Compile.ftN`) runs a copy of every location in every attempt,
on the qubits of that attempt, and then fills the blocks of the ancillas from the attempts chosen.
This file compares this stretch with `FT(D)` (`AGP.Compile.ftS`), which runs the attempt once on
the blocks themselves:

* with the attempts `u` used, the copies in the attempts `u` act as `FT(D)` does, through the map
  `AGP.Compile.attMap` that reads a qubit of an ancilla on its copy in the attempt used
  (`AGP.Compile.liftRel_phase`); the other copies touch nothing that this map reads;
* the copies in the attempt `a` of the instance `x` record what the attempt of `x` records when
  run alone with the faults of the attempt `a` (`AGP.Compile.rec_attempt`);
* the choice of an instance is its first accepted attempt, or the last one
  (`AGP.Compile.find_getD_eq_used`);
* the moves of the choices fill the blocks from the attempts used (`AGP.Compile.move_attSel`,
  `AGP.Compile.liftRel_moves`).

## Main statements

* `AGP.Compile.liftRel_phase`, `AGP.Compile.rec_attempt`, `AGP.Compile.find_getD_eq_used`,
  `AGP.Compile.liftRel_moves`.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §8.3; D. Gottesman,
*Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026), Section 14.5.2.
-/

namespace AGP

namespace Compile

open CSSTower (Select FQ Lnk SelectCircuit PSt LiftRel IsApart)

section Map

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × CSSTower.Op Q)} {M : ℕ}

/-- **The qubits of the attempts used**, for an assignment `ins` of qubits to the instances of
the ancillas: a qubit of the instance `x` is read on its copy in the attempt `u x`, any other
qubit on itself. -/
def attMap (u : AInst P → Fin (M + 1)) (ins : FQ P → Option (AInst P)) (q : FQ P) : QN P M :=
  match ins q with
  | none => Sum.inl q
  | some x => attQ x (u x) q

theorem attMap_of_none (u : AInst P → Fin (M + 1)) {ins : FQ P → Option (AInst P)} {q : FQ P}
    (h : ins q = none) : attMap u ins q = Sum.inl q := by
  simp [attMap, h]

theorem attMap_of_some (u : AInst P → Fin (M + 1)) {ins : FQ P → Option (AInst P)} {q : FQ P}
    {x : AInst P} (h : ins q = some x) : attMap u ins q = attQ x (u x) q := by
  simp [attMap, h]

theorem attMap_injective (u : AInst P → Fin (M + 1)) (ins : FQ P → Option (AInst P)) :
    Function.Injective (attMap u ins) := by
  intro q q' h
  rcases hq : ins q with _ | x <;> rcases hq' : ins q' with _ | x'
  · rw [attMap_of_none u hq, attMap_of_none u hq'] at h
    exact Sum.inl_injective h
  · rw [attMap_of_none u hq, attMap_of_some u hq'] at h
    cases h
  · rw [attMap_of_some u hq, attMap_of_none u hq'] at h
    cases h
  · rw [attMap_of_some u hq, attMap_of_some u hq'] at h
    simp only [attQ, Sum.inr.injEq, Prod.mk.injEq] at h
    exact h.2.2

/-- Two sites placed in attempts are equal only when the sites are. -/
theorem eq_of_embA_eq {a a' : Fin (M + 1)} {s s' : Site P}
    (h : embA M a s = embA M a' s') : s = s' := by
  rw [← proj_embA (P := P) a s, h, proj_embA]

/-- The site read for a site is not a copy of another site. -/
theorem eq_of_labU_eq (u : AInst P → Fin (M + 1)) {a : Fin (M + 1)} {l s : Site P}
    (h : labU u l = Sum.inl (embA M a s)) : l = s := by
  have h' := Sum.inl_injective h
  rw [← PSWiring.proj_emb ecAnc (gadAnc P) u l, h', proj_embA]

/-- **A copy of a location of the instance `x` in an attempt other than `u x` is not read.** -/
theorem labU_ne_embA (u : AInst P → Fin (M + 1)) {s : Site P} {x : AInst P}
    (hs : instOf P s = some x) {a : Fin (M + 1)} (ha : a ≠ u x) (l : Site P) :
    labU u l ≠ Sum.inl (embA M a s) := by
  intro h
  obtain rfl := eq_of_labU_eq u h
  rw [labU_of_some u hs] at h
  have e := congrArg attIdxOf (Sum.inl_injective h)
  rw [attIdxOf_embA hs, attIdxOf_embA hs] at e
  exact ha e.symm

/-- **The copies of a location of the instance `x`**, around its copy in the attempt `a`. -/
theorem expand_split {y : Site P × CSSTower.Op (FQ P)} {x : AInst P}
    (hx : instOf P y.1 = some x) (a : Fin (M + 1)) :
    ∃ pre post, expand M y =
      pre ++ (Sum.inl (embA M a y.1), y.2.map (attQ x a) (attQ_injective x a)) :: post ∧
      (∀ z ∈ pre, ∃ a' ≠ a,
        z = (Sum.inl (embA M a' y.1), y.2.map (attQ x a') (attQ_injective x a'))) ∧
      ∀ z ∈ post, ∃ a' ≠ a,
        z = (Sum.inl (embA M a' y.1), y.2.map (attQ x a') (attQ_injective x a')) := by
  obtain ⟨as, bs, e⟩ := List.append_of_mem (List.mem_finRange a)
  have hnd := List.nodup_finRange (M + 1)
  rw [e] at hnd
  have h1 : a ∉ as := fun h => List.disjoint_of_nodup_append hnd h List.mem_cons_self
  have h2 : a ∉ bs := (List.nodup_cons.mp hnd.of_append_right).1
  refine ⟨as.map fun a' => (Sum.inl (embA M a' y.1), y.2.map (attQ x a') (attQ_injective x a')),
    bs.map fun a' => (Sum.inl (embA M a' y.1), y.2.map (attQ x a') (attQ_injective x a')),
    ?_, ?_, ?_⟩
  · rw [expand_of_some hx, e, List.map_append, List.map_cons]
  · intro z hz
    obtain ⟨a', ha', rfl⟩ := List.mem_map.mp hz
    exact ⟨a', fun h => h1 (h ▸ ha'), rfl⟩
  · intro z hz
    obtain ⟨a', ha', rfl⟩ := List.mem_map.mp hz
    exact ⟨a', fun h => h2 (h ▸ ha'), rfl⟩

/-- **A copy in an attempt other than the one used is apart from the map of the attempts used.** -/
theorem isApart_copy (u : AInst P → Fin (M + 1)) (ins : FQ P → Option (AInst P))
    {y : Site P × CSSTower.Op (FQ P)} {x : AInst P} (hx : instOf P y.1 = some x)
    {a : Fin (M + 1)} (ha : a ≠ u x) :
    IsApart (attMap u ins) (labU u) (fun _ => True)
      (Sum.inl (embA M a y.1), y.2.map (attQ x a) (attQ_injective x a)) := by
  refine ⟨fun q hq => ?_, fun l _ => labU_ne_embA u hx ha l⟩
  rw [CSSTower.Op.supp_map] at hq
  obtain ⟨q', -, e⟩ := List.mem_map.mp hq
  rcases hi : ins q with _ | x'
  · rw [attMap_of_none u hi] at e
    cases e
  · rw [attMap_of_some u hi] at e
    simp only [attQ, Sum.inr.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, -⟩ := e
    exact ha rfl

/-- **The attempts used act as the attempts of `FT(D)`**: on a stretch of locations of the
ancillas, each acting on qubits of its own instance, the copies in the attempts `u` keep the
relation through the map `attMap u ins`, and the other copies touch nothing that it reads. -/
theorem liftRel_phase (u : AInst P → Fin (M + 1)) (ins : FQ P → Option (AInst P))
    (seg : List (Site P × CSSTower.Op (FQ P)))
    (hseg : ∀ y ∈ seg, ∃ x, instOf P y.1 = some x ∧ ∀ q ∈ y.2.supp, ins q = some x)
    (dA : FQ P → Bool) (hok : CSSTower.DeadOK seg dA) {β₁ : Site P → Bool}
    {F₁ : Site P → CSSTower.PF} {ω₁ : Site P → Bool} {β₂ : LN P M → Bool}
    {F₂ : LN P M → CSSTower.PF} {ω₂ : LN P M → Bool} (hβ : ∀ s, β₂ (labU u s) = β₁ s)
    (hF : ∀ s, F₂ (labU u s) = F₁ s) (hω : ∀ s, ω₂ (labU u s) = ω₁ s)
    {s₁ : PSt (FQ P) (Site P)} {s₂ : PSt (QN P M) (LN P M)}
    (h : LiftRel (attMap u ins) (labU u) (fun _ => True) dA s₁ s₂) :
    LiftRel (attMap u ins) (labU u) (fun _ => True) (CSSTower.deadAfter seg dA)
      (CSSTower.run β₁ seg F₁ ω₁ s₁) (CSSTower.run β₂ (seg.flatMap (expand M)) F₂ ω₂ s₂) := by
  have hf : seg.filter (fun _ => true) = seg := List.filter_true seg
  have key := CSSTower.liftRel_run (attMap u ins) (attMap_injective u ins) (labU u)
    (fun _ => True) (fun _ _ _ _ e => labU_injective u e) seg (fun _ => true) (expand M)
    (fun y hy _ => by
      obtain ⟨x, hx, hq⟩ := hseg y hy
      obtain ⟨pre, post, e, hpre, hpost⟩ := expand_split (M := M) hx (u x)
      have hm : y.2.map (attQ x (u x)) (attQ_injective x (u x)) =
          y.2.map (attMap u ins) (attMap_injective u ins) :=
        CSSTower.Op.map_congr _ _ _ fun q hq' => (attMap_of_some u (hq q hq')).symm
      refine ⟨pre, post, ?_, fun z hz => ?_, fun z hz => ?_⟩
      · rw [e, labU_of_some u hx, hm]
      · obtain ⟨a', ha', rfl⟩ := hpre z hz
        exact isApart_copy u ins hx ha'
      · obtain ⟨a', ha', rfl⟩ := hpost z hz
        exact isApart_copy u ins hx ha')
    (fun _ _ h => by cases h) dA (by rw [hf]; exact hok) (fun _ _ _ => trivial)
    (fun y _ _ => hβ y.1) (fun y _ _ => hF y.1) (fun y _ _ => hω y.1) h
  rw [hf] at key
  exact key

/-- **The copies in the attempt `a` of the instance `x` record what the attempt of `x` records
when run alone**, from the zero state, with the faults and the tape of the attempt `a`, when the
attempt prepares its qubits before reading them and nothing was recorded at its copies yet. -/
theorem rec_attempt (x : AInst P) (a : Fin (M + 1)) (seg : List (Site P × CSSTower.Op (FQ P)))
    (hok : CSSTower.DeadOK (seg.filter fun y => instOf P y.1 == some x) fun _ => true)
    {β₁ : Site P → Bool} {F₁ : Site P → CSSTower.PF} {ω₁ : Site P → Bool}
    {β₂ : LN P M → Bool} {F₂ : LN P M → CSSTower.PF} {ω₂ : LN P M → Bool}
    (hβ : ∀ s, β₂ (Sum.inl (embA M a s)) = β₁ s) (hF : ∀ s, F₂ (Sum.inl (embA M a s)) = F₁ s)
    (hω : ∀ s, ω₂ (Sum.inl (embA M a s)) = ω₁ s) {s₂ : PSt (QN P M) (LN P M)}
    (hz : ∀ l, instOf P l = some x → s₂.r (Sum.inl (embA M a l)) = false) {l : Site P}
    (hl : instOf P l = some x) :
    (CSSTower.run β₁ (seg.filter fun y => instOf P y.1 == some x) F₁ ω₁ 0).r l =
      (CSSTower.run β₂ (seg.flatMap (expand M)) F₂ ω₂ s₂).r (Sum.inl (embA M a l)) := by
  have key := CSSTower.liftRel_run (attQ x a) (attQ_injective x a)
    (fun l => (Sum.inl (embA M a l) : LN P M)) (fun l => instOf P l = some x)
    (fun _ _ _ _ e => eq_of_embA_eq (Sum.inl_injective e)) seg
    (fun y => instOf P y.1 == some x) (expand M)
    (fun y _ hp => by
      have hx : instOf P y.1 = some x := by simpa using hp
      obtain ⟨pre, post, e, hpre, hpost⟩ := expand_split (M := M) hx a
      have hap : ∀ a' ≠ a, IsApart (attQ x a) (fun l => (Sum.inl (embA M a l) : LN P M))
          (fun l => instOf P l = some x)
          (Sum.inl (embA M a' y.1), y.2.map (attQ x a') (attQ_injective x a')) := by
        intro a' ha'
        refine ⟨fun q hq => ?_, fun l hl e => ?_⟩
        · rw [CSSTower.Op.supp_map] at hq
          obtain ⟨q', -, e⟩ := List.mem_map.mp hq
          simp only [attQ, Sum.inr.injEq, Prod.mk.injEq] at e
          exact ha' e.2.1
        · have e' := Sum.inl_injective e
          obtain rfl := eq_of_embA_eq e'
          have := congrArg attIdxOf e'
          rw [attIdxOf_embA hl, attIdxOf_embA hl] at this
          exact ha' this.symm
      refine ⟨pre, post, e, fun z hz => ?_, fun z hz => ?_⟩
      · obtain ⟨a', ha', rfl⟩ := hpre z hz
        exact hap a' ha'
      · obtain ⟨a', ha', rfl⟩ := hpost z hz
        exact hap a' ha')
    (fun y _ hp z hz => by
      have hx : instOf P y.1 ≠ some x := by simpa using hp
      refine ⟨fun q hq => ?_, fun l hl e => ?_⟩
      · unfold expand at hz
        split at hz
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          subst hz
          rw [CSSTower.Op.supp_map] at hq
          obtain ⟨q', -, e⟩ := List.mem_map.mp hq
          cases e
        · next x' hx' =>
          obtain ⟨a', -, rfl⟩ := List.mem_map.mp hz
          rw [CSSTower.Op.supp_map] at hq
          obtain ⟨q', -, e⟩ := List.mem_map.mp hq
          simp only [attQ, Sum.inr.injEq, Prod.mk.injEq] at e
          exact hx (e.1 ▸ hx')
      · obtain ⟨a', e', -⟩ := mem_expand_fst (M := M) (List.mem_map_of_mem (f := Prod.fst) hz)
        rw [e'] at e
        obtain rfl := eq_of_embA_eq (Sum.inl_injective e)
        exact hx hl)
    (fun _ => true) hok (fun y _ hp => by simpa using hp) (fun y _ _ => hβ y.1)
    (fun y _ _ => hF y.1) (fun y _ _ => hω y.1)
    (s₁ := 0) (s₂ := s₂) ⟨fun _ h => by simp at h, fun l hl => (hz l hl).symm⟩
  exact key.2 l hl

end Map

/-! ### The choices -/

section Choice

variable {Lk Le αe : Type} {Loc : Type} {Lg αg : Loc → Type} {se : Le → Option αe}
  {sg : ∀ j, Lg j → Option (αg j)} {F : Type} [Zero F] (A : PSWiring.Acc se sg F) {M : ℕ}

/-- **The choice of an instance is the attempt used**: the first attempt whose verifier accepts,
or the last one if none does, when the test of the verifier is acceptance. -/
theorem find_getD_eq_used (φ : PSWiring.SN Lk se sg (M + 1) → F)
    (x : PSWiring.Inst Lk αe αg) (t : Fin (M + 1) → Bool)
    (ht : ∀ a, t a = true ↔ A.Accepted φ x a) :
    ((List.finRange (M + 1)).find? t).getD (Fin.last M) = A.used φ x := by
  by_cases hex : ∃ a, A.Accepted φ x a
  · have hu := A.accepted_used hex
    obtain ⟨b, hb⟩ : ∃ b, (List.finRange (M + 1)).find? t = some b := by
      rcases h : (List.finRange (M + 1)).find? t with _ | b
      · have h' := List.find?_eq_none.mp h _ (List.mem_finRange (A.used φ x))
        rw [(ht _).mpr hu] at h'
        exact absurd h' (by decide)
      · exact ⟨b, rfl⟩
    rw [hb, Option.getD_some]
    obtain ⟨htb, as, bs, e, has⟩ := List.find?_eq_some_iff_append.mp hb
    have hle : A.used φ x ≤ b := not_lt.mp fun h =>
      A.not_accepted_of_lt_used hex h ((ht b).mp htb)
    have hpw := List.pairwise_lt_finRange (M + 1)
    rw [e, List.pairwise_append, List.pairwise_cons] at hpw
    rcases List.mem_append.mp (e ▸ List.mem_finRange (A.used φ x)) with h | h
    · have := has _ h
      rw [(ht _).mpr hu] at this
      cases this
    · rcases List.mem_cons.mp h with h | h
      · exact h.symm
      · exact absurd (hpw.2.1.1 _ h) (not_lt.mpr hle)
  · have hn : (List.finRange (M + 1)).find? t = none :=
      List.find?_eq_none.mpr fun a _ h => hex ⟨a, (ht a).mp (by simpa using h)⟩
    rw [hn, Option.getD_none]
    unfold PSWiring.Acc.used
    simp only [hex, ↓reduceDIte]
    exact Fin.ext (by simp)

end Choice

/-! ### The moves of the choices -/

section Moves

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × CSSTower.Op Q)} {M : ℕ}
  (β : L → Bool)

/-- The block that an instance fills holds distinct qubits. -/
theorem mvQ_injective (x : AInst P) : Function.Injective (mvQ β x) := by
  intro i i' h
  rcases x with ⟨k, b⟩ | ⟨j, u⟩ <;> simpa [mvQ] using h

/-- **The move of the choice of an instance** fills its block from the attempt chosen and keeps
every other qubit and the records. -/
theorem move_attSel (x : AInst P) (a : Fin (M + 1)) (s : PSt (QN P M) (LN P M)) :
    (∀ i, ((attSel M β x).move a s).v (Sum.inl (mvQ β x i)) = s.v (attQ x a (mvQ β x i))) ∧
      (∀ q, (∀ i, q ≠ Sum.inl (mvQ β x i)) → ((attSel M β x).move a s).v q = s.v q) ∧
      ((attSel M β x).move a s).r = s.r := by
  have hz : (attSel M β x).slot.zip ((attSel M β x).blk a) =
      (List.finRange 7).map fun i => ((Sum.inl (mvQ β x i) : QN P M), attQ x a (mvQ β x i)) := by
    change ((List.finRange 7).map fun i => (Sum.inl (mvQ β x i) : QN P M)).zip
      ((List.finRange 7).map fun i => attQ x a (mvQ β x i)) = _
    exact List.zip_map'
  have hnd : (((attSel M β x).slot.zip ((attSel M β x).blk a)).map Prod.fst).Nodup := by
    rw [hz, List.map_map]
    exact (List.nodup_finRange 7).map fun i i' e =>
      mvQ_injective β x (Sum.inl_injective e)
  refine ⟨fun i => ?_, fun q hq => ?_, rfl⟩
  · refine Select.moveV_of_mem _ _ _ hnd ?_
    rw [hz]
    exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  · refine Select.moveV_of_notMem _ _ _ ?_
    rw [hz, List.map_map]
    simp only [List.mem_map, List.mem_finRange, true_and, Function.comp_apply, not_exists]
    exact fun i e => hq i e.symm

/-- **The moves of the choices of several instances**, with distinct blocks: each block is filled
from the attempt chosen, and every other qubit of `FT(D)` and every qubit of the attempts is
kept, as are the records. -/
theorem foldl_move_attSel (c : AInst P → Fin (M + 1)) :
    ∀ (xs : List (AInst P)), xs.Pairwise (fun x x' => ∀ i i', mvQ β x i ≠ mvQ β x' i') →
      ∀ s : PSt (QN P M) (LN P M),
      (∀ x ∈ xs, ∀ i, (xs.foldl (fun s x => (attSel M β x).move (c x) s) s).v
        (Sum.inl (mvQ β x i)) = s.v (attQ x (c x) (mvQ β x i))) ∧
      (∀ q, (∀ x ∈ xs, ∀ i, q ≠ mvQ β x i) →
        (xs.foldl (fun s x => (attSel M β x).move (c x) s) s).v (Sum.inl q) = s.v (Sum.inl q)) ∧
      (∀ z, (xs.foldl (fun s x => (attSel M β x).move (c x) s) s).v (Sum.inr z) =
        s.v (Sum.inr z)) ∧
      (xs.foldl (fun s x => (attSel M β x).move (c x) s) s).r = s.r
  | [], _, s => ⟨fun _ h => absurd h List.not_mem_nil, fun _ _ => rfl, fun _ => rfl, rfl⟩
  | x :: xs, hp, s => by
    obtain ⟨h1, h2, h3⟩ := move_attSel (M := M) β x (c x) s
    obtain ⟨ih1, ih2, ih3, ih4⟩ := foldl_move_attSel c xs (List.pairwise_cons.mp hp).2
      ((attSel M β x).move (c x) s)
    have hsrc : ∀ x' ∈ xs, ∀ i, ((attSel M β x).move (c x) s).v (attQ x' (c x') (mvQ β x' i)) =
        s.v (attQ x' (c x') (mvQ β x' i)) := fun x' _ i => h2 _ fun i' e => by cases e
    refine ⟨fun x' hx' i => ?_, fun q hq => ?_, fun z => ?_, ?_⟩
    · rcases List.mem_cons.mp hx' with rfl | hx'
      · rw [List.foldl_cons, ih2 _ fun x'' hx'' i' e =>
          (List.pairwise_cons.mp hp).1 x'' hx'' i i' e, h1]
      · rw [List.foldl_cons, ih1 x' hx' i, hsrc x' hx' i]
    · rw [List.foldl_cons, ih2 q fun x' hx' i => hq x' (List.mem_cons_of_mem _ hx') i,
        h2 _ fun i e => hq x List.mem_cons_self i (Sum.inl_injective e)]
    · rw [List.foldl_cons, ih3 z, h2 _ fun i e => by cases e]
    · rw [List.foldl_cons, ih4, h3]

/-- **After the moves the relation is read on the blocks themselves**: a qubit of an instance
filled from the attempt used, or a qubit of no instance, keeps its agreement; the others become
dead. -/
theorem liftRel_moves (u : AInst P → Fin (M + 1)) (ins : FQ P → Option (AInst P))
    (xs : List (AInst P)) (hslot : ∀ x ∈ xs, ∀ i, ins (mvQ β x i) = some x)
    {dA dB : FQ P → Bool}
    (hdB : ∀ q, dB q = false → dA q = false ∧ (ins q = none ∨ ∃ x ∈ xs, ∃ i, q = mvQ β x i))
    {s₁ : PSt (FQ P) (Site P)} {s₂ s₂' : PSt (QN P M) (LN P M)}
    (h : LiftRel (attMap u ins) (labU u) (fun _ => True) dA s₁ s₂)
    (hm1 : ∀ x ∈ xs, ∀ i, s₂'.v (Sum.inl (mvQ β x i)) = s₂.v (attQ x (u x) (mvQ β x i)))
    (hm2 : ∀ q, (∀ x ∈ xs, ∀ i, q ≠ mvQ β x i) → s₂'.v (Sum.inl q) = s₂.v (Sum.inl q))
    (hr : s₂'.r = s₂.r) : LiftRel Sum.inl (labU u) (fun _ => True) dB s₁ s₂' := by
  refine ⟨fun q hq => ?_, fun l _ => by rw [hr]; exact h.2 l trivial⟩
  obtain ⟨hdA, hc⟩ := hdB q hq
  rcases hc with hn | ⟨x, hx, i, rfl⟩
  · rw [h.1 q hdA, attMap_of_none u hn, hm2 q fun x hx i e => by
      rw [e, hslot x hx i] at hn
      cases hn]
  · rw [h.1 _ hdA, attMap_of_some u (hslot x hx i), hm1 x hx i]

end Moves

end Compile

end AGP
