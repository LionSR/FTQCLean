/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.CSSAttemptsShapeOrder

/-!
# Following the qubits of a circuit with selected attempts at fixed choices

At fixed choices `c` a circuit with selected attempts `D` (`CSSTower.SelectCircuit`) is the CSS
circuit `D^c = D.fix c` (`CSSTower.SelectCircuit.fix`): every location acts on the qubits that its
qubits are moved to by the later moves. For the circuits of the simulation of Aliferis, Gottesman
and Preskill (arXiv:quant-ph/0504218, §8.3), whose choices are switched
(`CSSTower.SelectCircuit.IsSwitched`) and hold a qubit only between its uses
(`CSSTower.SelectCircuit.ChoiceGap`), this file describes the moves made after one location and
follows a qubit of `D` along them (`CSSTower.SelectCircuit.trackUse`).

## Main statements

* `CSSTower.SelectCircuit.renSwaps_movesAt_mem`: after a location, a slot qubit goes to the qubit
  of the chosen attempt at its position, a qubit of the chosen attempt to the slot qubit at its
  position, and a qubit of another attempt stays.
* `CSSTower.SelectCircuit.trackUse_of_mem_qubits`: after a choice, a qubit of it is followed to
  its next use.
* `CSSTower.SelectCircuit.gap_or_choice`: before its first use a qubit is held by no choice, or
  there is a first location holding it in a choice.
* `CSSTower.SelectCircuit.isSome_trackUse_iff`: a qubit of a location has a next use at fixed
  choices exactly when it has one in `D`.
* `CSSTower.SelectCircuit.isLink_fix_iff`: the links of `D` and of `D^c` correspond, each leaving
  the same location (`CSSTower.SelectCircuit.renAt` renames the qubits of a location).

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §5, §8.3;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Definitions 14.2, 14.3.
-/

namespace BitTower

section Lists

variable {I Q L : Type} [HasSupp I Q] [DecidableEq Q]

open HasSupp

omit [DecidableEq Q] in
theorem firstUse_append [DecidableEq Q] (A B : List (L × I)) (q : Q) :
    firstUse (A ++ B) q = (firstUse A q).or (firstUse B q) := by
  induction A with
  | nil => rfl
  | cons x A ih =>
    obtain ⟨l, ins⟩ := x
    rw [List.cons_append, firstUse_cons, firstUse_cons, ih]
    split_ifs <;> rfl

/-- **The first use of a bit splits the circuit**: before it, no location acts on the bit. -/
theorem exists_of_firstUse_eq_some {P : List (L × I)} {q : Q} {j : L}
    (h : firstUse P q = some j) :
    ∃ A ins B, P = A ++ (j, ins) :: B ∧ q ∈ supp ins ∧ ∀ z ∈ A, q ∉ supp z.2 := by
  induction P with
  | nil => simp only [firstUse, reduceCtorEq] at h
  | cons x P ih =>
    obtain ⟨l, ins⟩ := x
    rw [firstUse_cons] at h
    split_ifs at h with hq
    · obtain rfl := Option.some_inj.mp h
      exact ⟨[], ins, P, rfl, hq, fun _ hz => absurd hz List.not_mem_nil⟩
    · obtain ⟨A, ins', B, e, h1, h2⟩ := ih h
      refine ⟨(l, ins) :: A, ins', B, by rw [e]; rfl, h1, fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hq
      · exact h2 z hz

end Lists

end BitTower

namespace CSSTower

open BitTower

/-- A label of a list with distinct labels is not repeated before or after it. -/
theorem fst_notMem_of_split {α β : Type*} {P A B : List (α × β)} {y : α × β}
    (hP : (P.map Prod.fst).Nodup) (h : P = A ++ y :: B) :
    y.1 ∉ A.map Prod.fst ∧ y.1 ∉ B.map Prod.fst := by
  rw [h, List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hP
  exact ⟨fun hm => hP.2.2 y.1 hm y.1 List.mem_cons_self rfl, hP.2.1.1⟩

/-! ### First uses in a skeleton -/

section Skel

variable {Q L : Type} [DecidableEq Q]

theorem firstUse_skel_eq_none_iff {P : List (L × Op Q)} {q : Q} :
    firstUse (skel P) q = none ↔ ∀ z ∈ P, q ∉ z.2.supp := by
  rw [firstUse_eq_none_iff]
  constructor
  · intro h z hz
    have := h (z.1, z.2.toBit) (List.mem_map_of_mem hz)
    rwa [Op.hasSupp_toBit] at this
  · intro h z hz
    obtain ⟨z', hz', rfl⟩ := List.mem_map.mp hz
    change q ∉ HasSupp.supp z'.2.toBit
    rw [Op.hasSupp_toBit]
    exact h z' hz'

theorem exists_of_firstUse_skel {P : List (L × Op Q)} {q : Q} {j : L}
    (h : firstUse (skel P) q = some j) :
    ∃ A op B, P = A ++ (j, op) :: B ∧ q ∈ op.supp ∧ ∀ z ∈ A, q ∉ z.2.supp := by
  induction P with
  | nil =>
    change firstUse [] q = some j at h
    simp only [firstUse, reduceCtorEq] at h
  | cons x P ih =>
    rw [skel_cons, firstUse_cons, Op.hasSupp_toBit] at h
    split_ifs at h with hq
    · obtain rfl := Option.some_inj.mp h
      exact ⟨[], x.2, P, rfl, hq, fun _ hz => absurd hz List.not_mem_nil⟩
    · obtain ⟨A, op, B, e, h1, h2⟩ := ih h
      refine ⟨x :: A, op, B, by rw [e]; rfl, h1, fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hq
      · exact h2 z hz

theorem firstUse_skel_append_of {A : List (L × Op Q)} {q : Q} (hA : ∀ z ∈ A, q ∉ z.2.supp)
    (B : List (L × Op Q)) : firstUse (skel (A ++ B)) q = firstUse (skel B) q := by
  induction A with
  | nil => rfl
  | cons x A ih =>
    rw [List.cons_append, skel_cons, firstUse_cons, Op.hasSupp_toBit]
    simp only [hA x List.mem_cons_self, ↓reduceIte]
    exact ih fun z hz => hA z (List.mem_cons_of_mem _ hz)

theorem firstUse_skel_append_cons {A B : List (L × Op Q)} {q : Q} {x : L × Op Q}
    (hA : ∀ z ∈ A, q ∉ z.2.supp) (hq : q ∈ x.2.supp) :
    firstUse (skel (A ++ x :: B)) q = some x.1 := by
  rw [firstUse_skel_append_of hA, skel_cons, firstUse_cons, Op.hasSupp_toBit]
  simp only [hq, ↓reduceIte]

variable [DecidableEq L]

/-- The next use after a location is the first use after it. -/
theorem nextUse_skel_of_split {P A B : List (L × Op Q)} {y : L × Op Q}
    (hP : (P.map Prod.fst).Nodup) (h : P = A ++ y :: B) (q : Q) :
    nextUse (skel P) y.1 q = firstUse (skel B) q := by
  have hy : y.1 ∉ (skel A).map Prod.fst := by
    rw [map_fst_skel]
    exact (fst_notMem_of_split hP h).1
  subst h
  rw [skel_append, skel_cons]
  exact nextUse_append _ hy q

omit [DecidableEq Q] in
/-- The bits of a location are those of its operation. -/
theorem outs_skel_of_split {P A B : List (L × Op Q)} {y : L × Op Q}
    (hP : (P.map Prod.fst).Nodup) (h : P = A ++ y :: B) :
    outs (skel P) y.1 = y.2.supp := by
  have hy : y.1 ∉ (skel A).map Prod.fst := by
    rw [map_fst_skel]
    exact (fst_notMem_of_split hP h).1
  subst h
  rw [skel_append, skel_cons, outs_append _ hy]
  exact Op.supp_toBit y.2

end Skel

/-! ### The renaming along moves -/

section Swaps

variable {Q : Type} [DecidableEq Q]

/-- **A slot qubit goes to the qubit moved into it**, when the qubits of the pairs are
distinct. -/
theorem renSwaps_fst {ps : List (Q × Q)} (hnd : (ps.map Prod.fst ++ ps.map Prod.snd).Nodup)
    {p : Q × Q} (hp : p ∈ ps) : renSwaps ps p.1 = p.2 := by
  induction ps with
  | nil => exact absurd hp List.not_mem_nil
  | cons x ps ih =>
    obtain ⟨h1, h2, h12⟩ := List.nodup_append.mp hnd
    simp only [List.map_cons, List.nodup_cons] at h1 h2
    have h12' : ∀ a ∈ ps.map Prod.fst, ∀ b ∈ ps.map Prod.snd, a ≠ b := fun a ha b hb =>
      h12 a (by simp only [List.map_cons, List.mem_cons]; exact Or.inr ha) b
        (by simp only [List.map_cons, List.mem_cons]; exact Or.inr hb)
    rw [renSwaps_cons, Equiv.trans_apply]
    rcases List.mem_cons.mp hp with rfl | hp
    · have hx1 : p.2 ∉ ps.map Prod.fst := fun h =>
        h12 p.2 (by simp only [List.map_cons, List.mem_cons]; exact Or.inr h) p.2
          (List.mem_map_of_mem List.mem_cons_self) rfl
      rw [Equiv.swap_apply_right, renSwaps_of_notMem hx1 h2.1]
    · have hm1 : p.1 ∈ ps.map Prod.fst := List.mem_map_of_mem hp
      have hne1 : p.1 ≠ x.2 :=
        h12 p.1 (by simp only [List.map_cons, List.mem_cons]; exact Or.inr hm1) x.2
          (List.mem_map_of_mem List.mem_cons_self)
      have hne2 : p.1 ≠ x.1 := fun e => h1.1 (e ▸ hm1)
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      exact ih (List.nodup_append.mpr ⟨h1.2, h2.2, h12'⟩) hp

end Swaps

/-- **An element of the images of two members of a list whose images are pairwise disjoint**:
the two members are equal. -/
theorem eq_of_pairwise_disjoint {α β : Type*} {l : List α} {f : α → List β}
    (h : l.Pairwise fun a a' => List.Disjoint (f a) (f a')) {a a' : α} (ha : a ∈ l) (ha' : a' ∈ l)
    {b : β} (hb : b ∈ f a) (hb' : b ∈ f a') : a = a' := by
  by_contra hne
  have : Std.Symm fun a a' => List.Disjoint (f a) (f a') := ⟨fun _ _ h => h.symm⟩
  exact h.forall ha ha' hne hb hb'

/-- In a zip with a duplicate-free right list, an element on the right has one partner. -/
theorem eq_of_mem_zip_of_nodup {α β : Type*} {l₁ : List α} {l₂ : List β} (h : l₂.Nodup)
    {a a' : α} {b : β} (ha : (a, b) ∈ l₁.zip l₂) (ha' : (a', b) ∈ l₁.zip l₂) : a = a' := by
  induction l₁ generalizing l₂ with
  | nil =>
    rw [List.zip_nil_left] at ha
    exact absurd ha List.not_mem_nil
  | cons x l₁ ih =>
    cases l₂ with
    | nil =>
      rw [List.zip_nil_right] at ha
      exact absurd ha List.not_mem_nil
    | cons y l₂ =>
      rw [List.zip_cons_cons, List.mem_cons] at ha ha'
      rw [List.nodup_cons] at h
      rcases ha with ha | ha <;> rcases ha' with ha' | ha'
      · simp only [Prod.mk.injEq] at ha ha'
        rw [ha.1, ha'.1]
      · simp only [Prod.mk.injEq] at ha
        exact absurd (ha.2 ▸ (List.of_mem_zip ha').2) h.1
      · simp only [Prod.mk.injEq] at ha'
        exact absurd (ha'.2 ▸ (List.of_mem_zip ha).2) h.1
      · exact ih h.2 ha ha'

/-- An element of the right list of a zip has a partner, when the left list is not shorter. -/
theorem exists_mem_zip_of_mem_right {α β : Type*} {l₁ : List α} {l₂ : List β} {b : β}
    (hb : b ∈ l₂) (hl : l₂.length ≤ l₁.length) : ∃ a, (a, b) ∈ l₁.zip l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact absurd hb List.not_mem_nil
    | cons y l₂ => exact absurd hl (Nat.not_succ_le_zero _)
  | cons x l₁ ih =>
    cases l₂ with
    | nil => exact absurd hb List.not_mem_nil
    | cons y l₂ =>
      rw [List.zip_cons_cons]
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨x, List.mem_cons_self⟩
      · obtain ⟨a, ha⟩ := ih hb (Nat.le_of_succ_le_succ hl)
        exact ⟨a, List.mem_cons_of_mem _ ha⟩

/-- An element of the left list of a zip has a partner, when the right list is not shorter. -/
theorem exists_mem_zip_of_mem_left {α β : Type*} {l₁ : List α} {l₂ : List β} {a : α}
    (ha : a ∈ l₁) (hl : l₁.length ≤ l₂.length) : ∃ b, (a, b) ∈ l₁.zip l₂ := by
  induction l₂ generalizing l₁ with
  | nil =>
    cases l₁ with
    | nil => exact absurd ha List.not_mem_nil
    | cons x l₁ => exact absurd hl (Nat.not_succ_le_zero _)
  | cons y l₂ ih =>
    cases l₁ with
    | nil => exact absurd ha List.not_mem_nil
    | cons x l₁ =>
      rw [List.zip_cons_cons]
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨y, List.mem_cons_self⟩
      · obtain ⟨b, hb⟩ := ih ha (Nat.le_of_succ_le_succ hl)
        exact ⟨b, List.mem_cons_of_mem _ hb⟩

namespace Select

variable {Q L : Type} (g : Select Q L)

theorem blk_sublist_blocks (i : Fin (g.N + 1)) : (g.blk i).Sublist g.blocks := by
  have h : g.blk i ∈ (List.finRange (g.N + 1)).map g.blk :=
    List.mem_map_of_mem (List.mem_finRange i)
  have h' := List.sublist_flatten_of_mem h
  rwa [← List.flatMap_def] at h'

variable {g}

/-- The two qubits of a pair of the slot and an attempt are qubits of the choice. -/
theorem mem_qubits_of_mem_zip {i : Fin (g.N + 1)} {s a : Q} (h : (s, a) ∈ g.slot.zip (g.blk i)) :
    s ∈ g.qubits ∧ a ∈ g.qubits :=
  ⟨List.mem_append_left _ (List.of_mem_zip h).1,
    List.mem_append_right _ (blk_subset_blocks g i (List.of_mem_zip h).2)⟩

end Select

namespace SelectCircuit

variable {Out : Type} {C : SelectCircuit Out} (c : Choice C.Q C.L)

/-! ### The moves after one location -/

theorem mem_movesAt {x : C.L × Op C.Q} {p : C.Q × C.Q} :
    p ∈ C.movesAt c x ↔ ∃ g ∈ C.sel x.1, p ∈ g.slot.zip (g.blk (c g)) :=
  List.mem_flatMap

/-- The qubits of a switched choice are distinct. -/
theorem nodup_qubits (hS : C.IsSwitched) {x : C.L × Op C.Q} (hx : x ∈ C.prog)
    {g : Select C.Q C.L} (hg : g ∈ C.sel x.1) : g.qubits.Nodup :=
  (hS x hx g hg).2.1

theorem mem_prog_of_split {pre rest : List (C.L × Op C.Q)} {x : C.L × Op C.Q}
    (hsplit : C.prog = pre ++ x :: rest) : x ∈ C.prog := by
  rw [hsplit]
  exact List.mem_append_right _ List.mem_cons_self

/-- **The choice holding a qubit after one location is unique.** -/
theorem eq_of_mem_qubits (hG : C.ChoiceGap) {pre rest : List (C.L × Op C.Q)} {x : C.L × Op C.Q}
    (hsplit : C.prog = pre ++ x :: rest) {g g' : Select C.Q C.L} (hg : g ∈ C.sel x.1)
    (hg' : g' ∈ C.sel x.1) {q : C.Q} (hq : q ∈ g.qubits) (hq' : q ∈ g'.qubits) : g = g' :=
  eq_of_pairwise_disjoint (hG pre x rest hsplit).1 hg hg' hq hq'

/-- **A qubit of no choice made after `x` is not moved there.** -/
theorem renSwaps_movesAt_of_notMem {x : C.L × Op C.Q} {q : C.Q}
    (hq : ∀ g ∈ C.sel x.1, q ∉ g.qubits) : renSwaps (C.movesAt c x) q = q := by
  refine renSwaps_of_notMem (fun h => ?_) (fun h => ?_)
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    obtain ⟨g, hg, hp⟩ := (mem_movesAt c).mp hp
    exact hq g hg (List.mem_append_left _ (List.of_mem_zip hp).1)
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    obtain ⟨g, hg, hp⟩ := (mem_movesAt c).mp hp
    exact hq g hg (List.mem_append_right _ (Select.blk_subset_blocks g _ (List.of_mem_zip hp).2))

/-- The moves made after a location have distinct qubits. -/
theorem nodup_movesAt (hS : C.IsSwitched) (hG : C.ChoiceGap) {pre rest : List (C.L × Op C.Q)}
    {x : C.L × Op C.Q} (hsplit : C.prog = pre ++ x :: rest) :
    ((C.movesAt c x).map Prod.fst ++ (C.movesAt c x).map Prod.snd).Nodup := by
  have hx := mem_prog_of_split hsplit
  have e1 : (C.movesAt c x).map Prod.fst = (C.sel x.1).flatMap Select.slot := by
    simp only [movesAt, List.map_flatMap]
    exact List.flatMap_congr fun g hg => List.map_fst_zip (by rw [(hS x hx g hg).1 (c g)])
  have e2 : (C.movesAt c x).map Prod.snd = (C.sel x.1).flatMap fun g => g.blk (c g) := by
    simp only [movesAt, List.map_flatMap]
    exact List.flatMap_congr fun g hg => List.map_snd_zip (by rw [(hS x hx g hg).1 (c g)])
  rw [e1, e2]
  have hsub := (List.Sublist.flatMap_right (C.sel x.1)
    fun g _ => Select.blk_sublist_blocks g (c g)).append_left ((C.sel x.1).flatMap Select.slot)
  have hperm := List.flatMap_append_perm (C.sel x.1) Select.slot Select.blocks
  have hnd : ((C.sel x.1).flatMap Select.qubits).Nodup :=
    List.nodup_flatMap.mpr ⟨fun g hg => nodup_qubits hS hx hg, (hG pre x rest hsplit).1⟩
  exact hsub.nodup (hperm.nodup_iff.mpr hnd)

/-- **How the moves after `x` act on a qubit of a choice made there**: a slot qubit goes to the
qubit of the chosen attempt at its position, a qubit of the chosen attempt to the slot qubit at
its position, a qubit of another attempt stays. In each case the image is a qubit of the
choice. -/
theorem renSwaps_movesAt_mem (hS : C.IsSwitched) (hG : C.ChoiceGap)
    {pre rest : List (C.L × Op C.Q)} {x : C.L × Op C.Q} (hsplit : C.prog = pre ++ x :: rest)
    {g : Select C.Q C.L} (hg : g ∈ C.sel x.1) {t : C.Q} (ht : t ∈ g.qubits) :
    renSwaps (C.movesAt c x) t ∈ g.qubits ∧
      ((t ∈ g.slot ∧ (t, renSwaps (C.movesAt c x) t) ∈ g.slot.zip (g.blk (c g))) ∨
        ((renSwaps (C.movesAt c x) t, t) ∈ g.slot.zip (g.blk (c g))) ∨
        ((∃ i, i ≠ c g ∧ t ∈ g.blk i) ∧ renSwaps (C.movesAt c x) t = t)) := by
  have hx := mem_prog_of_split hsplit
  have hnd := nodup_movesAt c hS hG hsplit
  have hgq := nodup_qubits hS hx hg
  have hlen := (hS x hx g hg).1 (c g)
  rcases List.mem_append.mp ht with hs | hb
  · obtain ⟨a, ha⟩ := exists_mem_zip_of_mem_left hs hlen.ge
    have e := renSwaps_fst hnd ((mem_movesAt c).mpr ⟨g, hg, ha⟩)
    simp only at e
    rw [e]
    exact ⟨(Select.mem_qubits_of_mem_zip ha).2, Or.inl ⟨hs, ha⟩⟩
  · obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp hb
    by_cases hic : i = c g
    · subst hic
      obtain ⟨s, hsa⟩ := exists_mem_zip_of_mem_right hi hlen.le
      have e := renSwaps_snd hnd ((mem_movesAt c).mpr ⟨g, hg, hsa⟩)
      simp only at e
      rw [e]
      exact ⟨(Select.mem_qubits_of_mem_zip hsa).1, Or.inr (Or.inl hsa)⟩
    · have hfix : renSwaps (C.movesAt c x) t = t := by
        refine renSwaps_of_notMem (fun h => ?_) (fun h => ?_)
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
          obtain ⟨g', hg', hp⟩ := (mem_movesAt c).mp hp
          obtain rfl := eq_of_mem_qubits hG hsplit hg' hg (Select.mem_qubits_of_mem_zip hp).1 ht
          exact (List.nodup_append.mp hgq).2.2 _ (List.of_mem_zip hp).1 _ hb rfl
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
          obtain ⟨g', hg', hp⟩ := (mem_movesAt c).mp hp
          obtain rfl := eq_of_mem_qubits hG hsplit hg' hg (Select.mem_qubits_of_mem_zip hp).2 ht
          have hb' : (g'.blocks).Nodup := (List.nodup_append.mp hgq).2.1
          have := eq_of_pairwise_disjoint (List.nodup_flatMap.mp hb').2 (List.mem_finRange _)
            (List.mem_finRange _) hi (List.of_mem_zip hp).2
          exact hic this
      rw [hfix]
      exact ⟨ht, Or.inr (Or.inr ⟨⟨i, hic, hi⟩, rfl⟩)⟩

/-! ### Following a qubit along the moves -/

/-- **A qubit held by no choice before its first use is followed to its first use.** -/
theorem trackUse_eq_firstUse_of_gap {ys : List (C.L × Op C.Q)} {t : C.Q}
    (h : ∀ (A : List (C.L × Op C.Q)) (y : C.L × Op C.Q) (B : List (C.L × Op C.Q)),
      ys = A ++ y :: B → (∀ z ∈ A ++ [y], t ∉ z.2.supp) → ∀ g ∈ C.sel y.1, t ∉ g.qubits) :
    C.trackUse c ys t = firstUse (skel ys) t := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rw [skel_cons, firstUse_cons, Op.hasSupp_toBit]
    by_cases ht : t ∈ y.2.supp
    · rw [C.trackUse_cons_of_mem c ht]
      simp only [ht, ↓reduceIte]
    · have hy : ∀ z ∈ [] ++ [y], t ∉ z.2.supp := fun z hz => by
        rw [List.nil_append, List.mem_singleton] at hz
        subst hz
        exact ht
      rw [C.trackUse_cons_of_notMem c ht, renSwaps_movesAt_of_notMem c (h [] y ys rfl hy)]
      simp only [ht, ↓reduceIte]
      refine ih fun A y' B e hz => h (y :: A) y' B (by rw [e]; rfl) fun z hz' => ?_
      rw [List.cons_append, List.mem_cons] at hz'
      rcases hz' with rfl | hz'
      · exact ht
      · exact hz z hz'

/-- **After a choice, a qubit of it is followed to its next use.** -/
theorem trackUse_of_mem_qubits (hG : C.ChoiceGap) {pre post : List (C.L × Op C.Q)}
    {y : C.L × Op C.Q} (hsplit : C.prog = pre ++ y :: post) {g : Select C.Q C.L}
    (hg : g ∈ C.sel y.1) {t : C.Q} (ht : t ∈ g.qubits) :
    C.trackUse c post t = nextUse (skel C.prog) y.1 t := by
  rw [nextUse_skel_of_split C.nodup hsplit]
  exact trackUse_eq_firstUse_of_gap c fun A y' B e hz =>
    (hG pre y post hsplit).2 g hg t ht A y' B e hz

/-- **The first event on a qubit**: either no choice holds it before its first use, or there is a
first location that holds it in a choice before any use. -/
theorem gap_or_choice (ys : List (C.L × Op C.Q)) (t : C.Q) :
    (∀ (A : List (C.L × Op C.Q)) (y : C.L × Op C.Q) (B : List (C.L × Op C.Q)),
      ys = A ++ y :: B → (∀ z ∈ A ++ [y], t ∉ z.2.supp) → ∀ g ∈ C.sel y.1, t ∉ g.qubits) ∨
    ∃ (mid : List (C.L × Op C.Q)) (y : C.L × Op C.Q) (post : List (C.L × Op C.Q)),
      ys = mid ++ y :: post ∧ (∀ z ∈ mid ++ [y], t ∉ z.2.supp) ∧
      (∀ z ∈ mid, ∀ g ∈ C.sel z.1, t ∉ g.qubits) ∧ ∃ g ∈ C.sel y.1, t ∈ g.qubits := by
  induction ys with
  | nil =>
    refine Or.inl fun A y B e => absurd e.symm ?_
    exact List.append_ne_nil_of_right_ne_nil A (List.cons_ne_nil y B)
  | cons y ys ih =>
    by_cases ht : t ∈ y.2.supp
    · refine Or.inl fun A y' B e hz => absurd ht (hz y ?_)
      cases A with
      | nil =>
        rw [List.nil_append] at e
        obtain ⟨rfl, -⟩ := List.cons.inj e
        exact List.mem_append_right _ (List.mem_singleton_self _)
      | cons a A =>
        rw [List.cons_append] at e
        obtain ⟨rfl, -⟩ := List.cons.inj e
        exact List.mem_append_left _ List.mem_cons_self
    · have hy : ∀ z ∈ [] ++ [y], t ∉ z.2.supp := fun z hz => by
        rw [List.nil_append, List.mem_singleton] at hz
        subst hz
        exact ht
      by_cases hc : ∃ g ∈ C.sel y.1, t ∈ g.qubits
      · exact Or.inr ⟨[], y, ys, rfl, hy, fun z hz => absurd hz List.not_mem_nil, hc⟩
      · push Not at hc
        rcases ih with ih | ⟨mid, y', post, e, h1, h2, h3⟩
        · refine Or.inl fun A y' B e hz => ?_
          cases A with
          | nil =>
            rw [List.nil_append] at e
            obtain ⟨rfl, -⟩ := List.cons.inj e
            exact hc
          | cons a A =>
            rw [List.cons_append] at e
            obtain ⟨rfl, e'⟩ := List.cons.inj e
            exact ih A y' B e' fun z hz' => hz z (by
              rw [List.cons_append]
              exact List.mem_cons_of_mem _ hz')
        · refine Or.inr ⟨y :: mid, y', post, by rw [e]; rfl, fun z hz => ?_, fun z hz => ?_, h3⟩
          · rw [List.cons_append, List.mem_cons] at hz
            rcases hz with rfl | hz
            · exact ht
            · exact h1 z hz
          · rcases List.mem_cons.mp hz with rfl | hz
            · exact hc
            · exact h2 z hz

/-- Passing locations that neither act on a qubit nor hold it in a choice. -/
theorem trackUse_append_of_gap {mid post : List (C.L × Op C.Q)} {t : C.Q}
    (h1 : ∀ z ∈ mid, t ∉ z.2.supp) (h2 : ∀ z ∈ mid, ∀ g ∈ C.sel z.1, t ∉ g.qubits) :
    C.trackUse c (mid ++ post) t = C.trackUse c post t := by
  induction mid with
  | nil => rfl
  | cons z mid ih =>
    rw [List.cons_append, C.trackUse_cons_of_notMem c (h1 z List.mem_cons_self),
      renSwaps_movesAt_of_notMem c (h2 z List.mem_cons_self)]
    exact ih (fun z' hz => h1 z' (List.mem_cons_of_mem _ hz))
      fun z' hz => h2 z' (List.mem_cons_of_mem _ hz)

/-- After a choice made after `y`, every qubit of it has a next use. -/
theorem isSome_nextUse_of_mem_qubits (hS : C.IsSwitched) {y : C.L × Op C.Q} (hy : y ∈ C.prog)
    {g : Select C.Q C.L} (hg : g ∈ C.sel y.1) {t : C.Q} (ht : t ∈ g.qubits) :
    (nextUse (skel C.prog) y.1 t).isSome := by
  obtain ⟨-, -, hA, hsl⟩ := hS y hy g hg
  rcases List.mem_append.mp ht with hs | hb
  · obtain ⟨j, hj, -⟩ := hsl t hs
    rw [hj]
    rfl
  · obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp hb
    obtain ⟨j, hj, -⟩ := hA i t hi
    rw [hj]
    rfl

/-- Next uses agree across locations that do not act on the qubit. -/
theorem nextUse_eq_of_gap {pre mid post : List (C.L × Op C.Q)} {x y : C.L × Op C.Q}
    (hsplit : C.prog = pre ++ x :: (mid ++ y :: post)) {t : C.Q}
    (h : ∀ z ∈ mid ++ [y], t ∉ z.2.supp) :
    nextUse (skel C.prog) x.1 t = nextUse (skel C.prog) y.1 t := by
  have hsplit' : C.prog = (pre ++ x :: mid) ++ y :: post := by
    rw [hsplit, List.append_assoc, List.cons_append]
  rw [nextUse_skel_of_split C.nodup hsplit, nextUse_skel_of_split C.nodup hsplit',
    List.append_cons, firstUse_skel_append_of h]

/-- **A qubit of a location has a next use at fixed choices exactly when it has one.** -/
theorem isSome_trackUse_iff (hS : C.IsSwitched) (hG : C.ChoiceGap)
    {pre rest : List (C.L × Op C.Q)} {x : C.L × Op C.Q} (hsplit : C.prog = pre ++ x :: rest)
    (q : C.Q) :
    (C.trackUse c rest (renSwaps (C.movesAt c x) q)).isSome ↔
      (nextUse (skel C.prog) x.1 q).isSome := by
  have hx := mem_prog_of_split hsplit
  by_cases hc : ∃ g ∈ C.sel x.1, q ∈ g.qubits
  · obtain ⟨g, hg, hq⟩ := hc
    have hm := (renSwaps_movesAt_mem c hS hG hsplit hg hq).1
    rw [trackUse_of_mem_qubits c hG hsplit hg hm]
    exact iff_of_true (isSome_nextUse_of_mem_qubits hS hx hg hm)
      (isSome_nextUse_of_mem_qubits hS hx hg hq)
  · push Not at hc
    rw [renSwaps_movesAt_of_notMem c hc]
    rcases gap_or_choice (C := C) rest q with h | ⟨mid, y, post, e, h1, h2, g, hg, hq⟩
    · rw [trackUse_eq_firstUse_of_gap c h, nextUse_skel_of_split C.nodup hsplit]
    · have hsplit' : C.prog = (pre ++ x :: mid) ++ y :: post := by
        rw [hsplit, e, List.append_assoc, List.cons_append]
      have hy := mem_prog_of_split hsplit'
      have hm := (renSwaps_movesAt_mem c hS hG hsplit' hg hq).1
      rw [e, trackUse_append_of_gap c (fun z hz => h1 z (List.mem_append_left _ hz)) h2,
        C.trackUse_cons_of_notMem c (h1 y (List.mem_append_right _ (List.mem_singleton_self y))),
        trackUse_of_mem_qubits c hG hsplit' hg hm,
        nextUse_eq_of_gap (hsplit.trans (by rw [e])) h1]
      exact iff_of_true (isSome_nextUse_of_mem_qubits hS hy hg hm)
        (isSome_nextUse_of_mem_qubits hS hy hg hq)

/-! ### The links at fixed choices -/

variable (C) in
/-- **The renaming of the qubits of a location** in the circuit at fixed choices: along the moves
made after it. -/
def renAt (l : C.L) : Equiv.Perm C.Q :=
  renSwaps (C.movesOf c (C.prog.drop (lpos C.prog l)))

theorem renAt_of_split {pre rest : List (C.L × Op C.Q)} {x : C.L × Op C.Q}
    (hsplit : C.prog = pre ++ x :: rest) : C.renAt c x.1 = renSwaps (C.movesOf c (x :: rest)) := by
  have hx := (fst_notMem_of_split C.nodup hsplit).1
  obtain ⟨j, op⟩ := x
  unfold renAt
  rw [hsplit, lpos_append_cons hx, List.drop_left]

/-- The split of the program at the location of a label. -/
theorem exists_split (l : C.L) :
    ∃ (pre : List (C.L × Op C.Q)) (x : C.L × Op C.Q) (rest : List (C.L × Op C.Q)),
      C.prog = pre ++ x :: rest ∧ x.1 = l := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (C.complete l)
  obtain ⟨pre, rest, h⟩ := List.append_of_mem hx
  exact ⟨pre, x, rest, h, rfl⟩

/-- **A qubit leaving a location is a link exactly when its renamed qubit is one at fixed
choices.** -/
theorem isLink_fix_iff (hS : C.IsSwitched) (hG : C.ChoiceGap) (l : C.L) (q : C.Q) :
    IsLink (skel C.prog) (l, q) ↔ IsLink (skel (C.fixAux c C.prog)) (l, C.renAt c l q) := by
  obtain ⟨pre, x, rest, hsplit, rfl⟩ := exists_split (C := C) l
  unfold IsLink
  dsimp only
  rw [renAt_of_split c hsplit, outs_skel_of_split C.nodup hsplit, C.outs_fix c hsplit,
    C.nextUse_fix c hsplit, List.mem_map_of_injective (Equiv.injective _)]
  exact and_congr Iff.rfl (isSome_trackUse_iff c hS hG hsplit q).symm

end SelectCircuit

end CSSTower
