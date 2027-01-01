/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.CSSCircuit.SelectFixedEnds

/-!
# Where a link of a circuit with selected attempts arrives at fixed choices

A link `k` of a switched circuit with selected attempts `D` (`CSSTower.SelectCircuit`) enters the
location `consS k` in the wiring of the switches (`CSSTower.SelectCircuit.wiringS`); at fixed
choices `c` it is the link `fixLink c k` of the circuit `D^c = D.fix c`. This file shows on which
qubit `k` arrives at fixed choices, for the circuits of the simulation of Aliferis, Gottesman and
Preskill (arXiv:quant-ph/0504218, §8.3).

* At a location `j` into which no attempt is routed, a link entering `j` arrives on its own qubit
  for every choice: the renaming of its qubit after the location it leaves is the renaming after
  `j` (`CSSTower.SelectCircuit.renAt_of_consS`).
* At a switch `j`, fed by the choice `g` made after `x` with the slot qubit `s` next used at `j`,
  a link entering `j` at fixed choices `c` is a link of the attempt chosen by `c`, at the position
  of `s` (`CSSTower.SelectCircuit.mem_zip_of_cons_fixLink`).

A switch is fed by one choice only (`CSSTower.SelectCircuit.feed_eq`), so the qubits routed into it
are those of its attempts at one position (`CSSTower.SelectCircuit.exists_mem_zip_of_mem_routedIn`),
at most one per attempt (`CSSTower.SelectCircuit.card_routedIn_le`). The links entering a location
that is not a placeholder are distinguished by their qubits
(`CSSTower.SelectCircuit.link_eq_of_consS`).

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §5, §8.3;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Definitions 14.2, 14.3.
-/

namespace BitTower

variable {I Q L : Type} [HasSupp I Q] [DecidableEq Q]

/-- A first use after a list that does not contain its label is not in the list. -/
theorem firstUse_eq_none_of_append {A B : List (L × I)} {q : Q} {j : L}
    (h : firstUse (A ++ B) q = some j) (hj : j ∉ A.map Prod.fst) : firstUse A q = none := by
  rw [firstUse_append] at h
  cases e : firstUse A q with
  | none => rfl
  | some j' =>
    rw [e, Option.some_or, Option.some_inj] at h
    subst h
    exact absurd (mem_of_firstUse e) hj

end BitTower

namespace CSSTower

namespace SelectCircuit

open BitTower

variable {Out : Type} {C : SelectCircuit Out}

/-! ### Lists -/

/-- A qubit whose first use comes after the list `A` is not used in `A`. -/
theorem fst_notMem_of_firstUse_skel {A B : List (C.L × Op C.Q)} {q : C.Q} {j : C.L}
    (h : firstUse (skel (A ++ B)) q = some j) (hj : j ∉ A.map Prod.fst) :
    ∀ z ∈ A, q ∉ z.2.supp := by
  rw [skel_append] at h
  refine firstUse_skel_eq_none_iff.mp (firstUse_eq_none_of_append h ?_)
  rwa [map_fst_skel]

/-- **The split of a first use in the skeleton of the switches.** -/
theorem exists_of_firstUse_suppS {ys : List (C.L × Op C.Q)} {q : C.Q} {j : C.L}
    (h : firstUse (ys.map fun z => (z.1, C.suppS z)) q = some j) :
    ∃ (A : List (C.L × Op C.Q)) (w : C.L × Op C.Q) (B : List (C.L × Op C.Q)),
      ys = A ++ w :: B ∧ w.1 = j ∧ q ∈ C.suppS w ∧ ∀ z ∈ A, q ∉ C.suppS z := by
  induction ys with
  | nil =>
    change firstUse [] q = some j at h
    simp only [firstUse, reduceCtorEq] at h
  | cons x ys ih =>
    rw [List.map_cons, firstUse_cons, supp_list] at h
    split_ifs at h with hq
    · exact ⟨[], x, ys, rfl, Option.some_inj.mp h, hq, fun _ hz => absurd hz List.not_mem_nil⟩
    · obtain ⟨A, w, B, e, h1, h2, h3⟩ := ih h
      refine ⟨x :: A, w, B, by rw [e]; rfl, h1, h2, fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hq
      · exact h3 z hz

/-- The moves after locations holding a qubit in no choice fix it. -/
theorem renSwaps_movesOf_of_notMem (c : Choice C.Q C.L) {xs : List (C.L × Op C.Q)} {q : C.Q}
    (h : ∀ z ∈ xs, ∀ g ∈ C.sel z.1, q ∉ g.qubits) : renSwaps (C.movesOf c xs) q = q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [movesOf_cons, renSwaps_append, Equiv.trans_apply,
      renSwaps_movesAt_of_notMem c (h x List.mem_cons_self)]
    exact ih fun z hz => h z (List.mem_cons_of_mem _ hz)

/-- In a zip with a duplicate-free left list, an element on the left has one partner. -/
theorem eq_of_mem_zip_left {α β : Type*} {l₁ : List α} {l₂ : List β} (h : l₁.Nodup) {a : α}
    {b b' : β} (hb : (a, b) ∈ l₁.zip l₂) (hb' : (a, b') ∈ l₁.zip l₂) : b = b' := by
  have e := List.zip_swap (l₁ := l₁) (l₂ := l₂)
  have h1 : (b, a) ∈ l₂.zip l₁ := e ▸ List.mem_map_of_mem (f := Prod.swap) hb
  have h2 : (b', a) ∈ l₂.zip l₁ := e ▸ List.mem_map_of_mem (f := Prod.swap) hb'
  exact eq_of_mem_zip_of_nodup h h1 h2

/-! ### Placeholders and the skeleton of the switches -/

/-- **A qubit used later is not the qubit of a placeholder**: a location acting on a qubit that a
later location acts on is not a placeholder. -/
theorem isPlaceholder_eq_false_of_later (hS : C.IsSwitched) {pre rest : List (C.L × Op C.Q)}
    {z : C.L × Op C.Q} (hsplit : C.prog = pre ++ z :: rest) {q : C.Q} (hq : q ∈ z.2.supp)
    {w : C.L × Op C.Q} (hw : w ∈ rest) (hqw : q ∈ w.2.supp) : C.isPlaceholder z.1 = false := by
  by_contra hp
  rw [Bool.not_eq_false] at hp
  obtain ⟨a, h1, h2⟩ := exists_wait_of_isPlaceholder hS hp
  have hop := C.toCircuit.op_eq_of_mem h1 (mem_prog_of_split hsplit)
  rw [← hop] at hq
  obtain rfl : q = a := List.mem_singleton.mp hq
  rw [nextUse_skel_of_split C.nodup hsplit] at h2
  exact firstUse_skel_eq_none_iff.mp h2 w hw hqw

/-- The qubits of a location in the skeleton of the switches. -/
theorem outs_skelS {x : C.L × Op C.Q} (hx : x ∈ C.prog) : outs C.skelS x.1 = C.suppS x :=
  outs_eq_of_mem C.nodup_skelS (List.mem_map_of_mem (f := fun z => (z.1, C.suppS z)) hx)

/-- **The location a link enters, when it is not a placeholder**: the next use of its qubit in
the skeleton of the switches. -/
theorem consS_eq_iff {j : C.L} (hj : C.isPlaceholder j = false) (k : C.Link) :
    C.consS k = j ↔ nextUse C.skelS k.val.1 k.val.2 = some j := by
  unfold consS
  constructor
  · intro h
    cases e : nextUse C.skelS k.val.1 k.val.2 with
    | some j' =>
      rw [e, Option.getD_some] at h
      rw [h]
    | none =>
      rw [e, Option.getD_none] at h
      exfalso
      obtain ⟨pre, x, rest, hsplit, hx⟩ := exists_split (C := C) k.val.1
      have h1 := k.nextUse_eq
      rw [← hx, nextUse_skel_of_split C.nodup hsplit, h] at h1
      obtain ⟨A, op, B, eB, hq, -⟩ := exists_of_firstUse_skel h1
      rw [← hx, nextUse_skelS_of_split hsplit, firstUse_eq_none_iff] at e
      refine e (j, C.suppS (j, op)) ?_ ?_
      · rw [eB]
        exact List.mem_map_of_mem (f := fun z => (z.1, C.suppS z))
          (List.mem_append_right _ List.mem_cons_self)
      · rw [supp_list]
        exact mem_suppS_iff.mpr ⟨hj, Or.inl hq⟩
  · intro h
    rw [h, Option.getD_some]

/-- A link is a link of the skeleton of the switches when its qubit has a next use there. -/
theorem isLink_skelS (hS : C.IsSwitched) (k : C.Link)
    (h : (nextUse C.skelS k.val.1 k.val.2).isSome) : IsLink C.skelS k.val := by
  obtain ⟨pre, x, rest, hsplit, hx⟩ := exists_split (C := C) k.val.1
  refine ⟨?_, h⟩
  have hq : k.val.2 ∈ x.2.supp := by
    have h1 := k.property.1
    rw [← hx, outs_skel_of_split C.nodup hsplit] at h1
    exact h1
  have hp : C.isPlaceholder x.1 = false := by
    by_contra hp
    rw [Bool.not_eq_false] at hp
    exact prod_ne_of_isPlaceholder hS hp k hx.symm
  rw [← hx, outs_skelS (mem_prog_of_split hsplit)]
  exact mem_suppS_iff.mpr ⟨hp, Or.inl hq⟩

/-- **The links entering a location that is not a placeholder are distinguished by their
qubits.** -/
theorem link_eq_of_consS (hS : C.IsSwitched) {j : C.L} (hj : C.isPlaceholder j = false)
    {k k' : C.Link} (hq : k.val.2 = k'.val.2) (hk : C.consS k = j) (hk' : C.consS k' = j) :
    k = k' := by
  have h := (consS_eq_iff hj k).mp hk
  have h' := (consS_eq_iff hj k').mp hk'
  let K : BitTower.Link C.skelS := ⟨k.val, isLink_skelS hS k (by rw [h]; rfl)⟩
  let K' : BitTower.Link C.skelS := ⟨k'.val, isLink_skelS hS k' (by rw [h']; rfl)⟩
  have hc : K.cons = K'.cons := by
    have e := K.nextUse_eq
    have e' := K'.nextUse_eq
    change nextUse C.skelS k.val.1 k.val.2 = _ at e
    change nextUse C.skelS k'.val.1 k'.val.2 = _ at e'
    rw [h] at e
    rw [h'] at e'
    exact (Option.some_inj.mp e).symm.trans (Option.some_inj.mp e')
  have e := link_eq_of_cons_eq C.nodup_skelS (k := K) (k' := K') hq hc
  exact Subtype.ext (congrArg (fun K : BitTower.Link C.skelS => K.val) e)

/-- The qubit of a link entering a location that is not a placeholder is one of its qubits in the
skeleton of the switches. -/
theorem mem_suppS_of_consS {j : C.L} (hj : C.isPlaceholder j = false) {k : C.Link}
    (hk : C.consS k = j) {op : Op C.Q} (hop : (j, op) ∈ C.prog) :
    k.val.2 ∈ C.suppS (j, op) := by
  have h := (consS_eq_iff hj k).mp hk
  have h1 := mem_outs_of_nextUse C.nodup_skelS h
  rwa [outs_skelS (x := (j, op)) hop] at h1

/-! ### Links into a location into which no attempt is routed -/

variable (c : Choice C.Q C.L)

/-- **A qubit without choices up to a later use is followed there.** -/
theorem trackUse_renAt_of_gap {pre A B : List (C.L × Op C.Q)} {x w : C.L × Op C.Q}
    (hsplit : C.prog = pre ++ x :: (A ++ w :: B)) {q : C.Q} (hA : ∀ z ∈ A, q ∉ z.2.supp)
    (hm : ∀ z ∈ x :: A, ∀ g ∈ C.sel z.1, q ∉ g.qubits) (hw : q ∈ w.2.supp) :
    C.trackUse c (A ++ w :: B) (renSwaps (C.movesAt c x) q) = some w.1 ∧
      C.renAt c x.1 q = C.renAt c w.1 q := by
  have hx : renSwaps (C.movesAt c x) q = q := renSwaps_movesAt_of_notMem c (hm x List.mem_cons_self)
  have hsw : C.prog = (pre ++ x :: A) ++ w :: B := by
    rw [hsplit, List.append_assoc, List.cons_append]
  refine ⟨?_, ?_⟩
  · rw [hx, trackUse_append_of_gap c hA fun z hz => hm z (List.mem_cons_of_mem _ hz)]
    exact C.trackUse_cons_of_mem c hw B
  · rw [renAt_of_split c hsplit, renAt_of_split c hsw, movesOf_cons, renSwaps_append,
      Equiv.trans_apply, hx, movesOf, List.flatMap_append, ← movesOf, ← movesOf, renSwaps_append,
      Equiv.trans_apply, renSwaps_movesOf_of_notMem c fun z hz => hm z (List.mem_cons_of_mem _ hz)]

/-- **A link into a location into which no attempt is routed arrives on its own qubit**: for every
choice, the renaming of its qubit after the location it leaves is the renaming after the location
it enters. -/
theorem renAt_of_consS (hS : C.IsSwitched) (hG : C.ChoiceGap) {j : C.L}
    (hj : C.isPlaceholder j = false) (hr : C.routedIn j = []) (k : C.Link) (hk : C.consS k = j) :
    C.renAt c k.val.1 k.val.2 = C.renAt c j k.val.2 := by
  obtain ⟨pre, x, rest, hsplit, hx⟩ := exists_split (C := C) k.val.1
  have h1 := (consS_eq_iff hj k).mp hk
  rw [← hx, nextUse_skelS_of_split hsplit] at h1
  obtain ⟨A, w, B, e, hwj, hqw, hA⟩ := exists_of_firstUse_suppS h1
  have hsplit' : C.prog = pre ++ x :: (A ++ w :: B) := by rw [hsplit, e]
  have hsw : C.prog = (pre ++ x :: A) ++ w :: B := by
    rw [hsplit', List.append_assoc, List.cons_append]
  have hqw' : k.val.2 ∈ w.2.supp := by
    rcases (mem_suppS_iff.mp hqw).2 with h | h
    · exact h
    · rw [hwj, hr] at h
      exact absurd h List.not_mem_nil
  have hAs : ∀ z ∈ A, k.val.2 ∉ z.2.supp := by
    intro z hz hqz
    obtain ⟨A₁, A₂, eA⟩ := List.append_of_mem hz
    have hz' : C.prog = (pre ++ x :: A₁) ++ z :: (A₂ ++ w :: B) := by
      rw [hsplit', eA]
      simp only [List.append_assoc, List.cons_append]
    have hp := isPlaceholder_eq_false_of_later hS hz' hqz
      (List.mem_append_right _ List.mem_cons_self) hqw'
    exact hA z hz (mem_suppS_iff.mpr ⟨hp, Or.inl hqz⟩)
  have hgap : ∀ (P₁ A₂ : List (C.L × Op C.Q)) (z : C.L × Op C.Q),
      C.prog = P₁ ++ z :: (A₂ ++ w :: B) → (∀ z' ∈ A₂, k.val.2 ∉ z'.2.supp) →
        ∀ g ∈ C.sel z.1, k.val.2 ∉ g.qubits := by
    intro P₁ A₂ z hz hA₂ g hg hqg
    have hzp := mem_prog_of_split hz
    have hnu : nextUse (skel C.prog) z.1 k.val.2 = some j := by
      rw [nextUse_skel_of_split C.nodup hz, firstUse_skel_append_cons hA₂ hqw', hwj]
    rcases List.mem_append.mp hqg with hs | hb
    · obtain ⟨a, ha⟩ := exists_mem_zip_of_mem_left hs ((hS z hzp g hg).1 0).ge
      have hr' := (mem_routedIn_iff hS hG hz hg ha j).mpr hnu
      rw [hr] at hr'
      exact absurd hr' List.not_mem_nil
    · obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp hb
      exact Bool.false_ne_true (hj.symm.trans (isPlaceholder_of_nextUse hzp hg hi hnu))
  have hm : ∀ z ∈ x :: A, ∀ g ∈ C.sel z.1, k.val.2 ∉ g.qubits := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hgap pre A z hsplit' hAs
    · obtain ⟨A₁, A₂, eA⟩ := List.append_of_mem hz
      refine hgap (pre ++ x :: A₁) A₂ z ?_ fun z' hz' => hAs z' (by rw [eA]; simp [hz'])
      rw [hsplit', eA]
      simp only [List.append_assoc, List.cons_append]
  rw [← hx, ← hwj]
  exact (trackUse_renAt_of_gap c hsplit' hAs hm hqw').2

/-! ### Links into a switch -/

/-- **A switch is fed by one choice**: two choices made after locations whose slot qubits are next
used at the same location are the same choice after the same location, on the same slot qubit. -/
theorem feed_eq (hS : C.IsSwitched) (hG : C.ChoiceGap) {pre rest : List (C.L × Op C.Q)}
    {x : C.L × Op C.Q} (hsplit : C.prog = pre ++ x :: rest) {g : Select C.Q C.L}
    (hg : g ∈ C.sel x.1) {s : C.Q} (hs : s ∈ g.slot) {j : C.L}
    (hsj : nextUse (skel C.prog) x.1 s = some j) {x' : C.L × Op C.Q} (hx' : x' ∈ C.prog)
    {g' : Select C.Q C.L} (hg' : g' ∈ C.sel x'.1) {s' : C.Q} (hs' : s' ∈ g'.slot)
    (hsj' : nextUse (skel C.prog) x'.1 s' = some j) : s' = s ∧ x' = x ∧ g' = g := by
  have hx := mem_prog_of_split hsplit
  have hw : ∀ (y : C.L × Op C.Q), y ∈ C.prog → ∀ h ∈ C.sel y.1, ∀ t ∈ h.slot,
      nextUse (skel C.prog) y.1 t = some j → (j, Op.wait t) ∈ C.prog := by
    intro y hy h hh t ht ht'
    obtain ⟨j', h1, h2⟩ := (hS y hy h hh).2.2.2 t ht
    rw [ht', Option.some_inj] at h1
    rwa [h1]
  obtain rfl : s = s' := by
    have := C.toCircuit.op_eq_of_mem (hw x' hx' g' hg' s' hs' hsj') (hw x hx g hg s hs hsj)
    exact (Op.wait.inj this).symm
  have hno : ∀ (P A B : List (C.L × Op C.Q)) (y y' : C.L × Op C.Q),
      C.prog = P ++ y :: (A ++ y' :: B) → ∀ h ∈ C.sel y.1, s ∈ h.slot →
        nextUse (skel C.prog) y.1 s = some j → ∀ h' ∈ C.sel y'.1, s ∈ h'.slot →
          nextUse (skel C.prog) y'.1 s = some j → False := by
    intro P A B y y' e h hh hsh hy h' hh' hsh' hy'
    have e' : C.prog = (P ++ y :: A) ++ y' :: B := by
      rw [e, List.append_assoc, List.cons_append]
    have hjB : j ∈ B.map Prod.fst := by
      rw [nextUse_skel_of_split C.nodup e'] at hy'
      have := mem_of_firstUse hy'
      rwa [map_fst_skel] at this
    have hjA : j ∉ (A ++ [y']).map Prod.fst := by
      intro hm
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
      obtain ⟨v, hv, hvu⟩ := List.mem_map.mp hjB
      have e'' : C.prog = (P ++ y :: (A ++ [y'])) ++ B := by
        rw [e]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      exact fst_ne_of_split C.nodup e'' (List.mem_append_right _ (List.mem_cons_of_mem _ hu)) hv
        hvu.symm
    rw [nextUse_skel_of_split C.nodup e, List.append_cons] at hy
    exact (hG P y (A ++ y' :: B) e).2 h hh s (List.mem_append_left _ hsh) A y' B rfl
      (fst_notMem_of_firstUse_skel hy hjA) h' hh' (List.mem_append_left _ hsh')
  have hxx : x' = x := by
    rw [hsplit, List.mem_append, List.mem_cons] at hx'
    rcases hx' with hx' | rfl | hx'
    · obtain ⟨P, A, e⟩ := List.append_of_mem hx'
      refine absurd (hno P A rest x' x ?_ g' hg' hs' hsj' g hg hs hsj) id
      rw [hsplit, e, List.append_assoc, List.cons_append]
    · rfl
    · obtain ⟨A, B, e⟩ := List.append_of_mem hx'
      exact absurd (hno pre A B x x' (by rw [hsplit, e]) g hg hs hsj g' hg' hs' hsj') id
  subst hxx
  exact ⟨rfl, rfl, eq_of_mem_qubits hG hsplit hg' hg (List.mem_append_left _ hs')
    (List.mem_append_left _ hs)⟩

/-- **The qubits routed into a switch** are those of the attempts of the choice feeding it, at the
position of its slot qubit. -/
theorem exists_mem_zip_of_mem_routedIn (hS : C.IsSwitched) (hG : C.ChoiceGap)
    {pre rest : List (C.L × Op C.Q)} {x : C.L × Op C.Q} (hsplit : C.prog = pre ++ x :: rest)
    {g : Select C.Q C.L} (hg : g ∈ C.sel x.1) {s : C.Q} (hs : s ∈ g.slot) {j : C.L}
    (hsj : nextUse (skel C.prog) x.1 s = some j) {a : C.Q} (ha : a ∈ C.routedIn j) :
    ∃ i, (s, a) ∈ g.slot.zip (g.blk i) := by
  unfold routedIn at ha
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq] at ha
  obtain ⟨x', hx', g', hg', i', -, ⟨s', a'⟩, ⟨hp, hnu⟩, hpa⟩ := ha
  dsimp only at hpa hnu
  subst hpa
  obtain ⟨rfl, rfl, rfl⟩ := feed_eq hS hG hsplit hg hs hsj hx' hg' (List.of_mem_zip hp).1 hnu
  exact ⟨i', hp⟩

open scoped Classical in
/-- **At most one qubit of each attempt is routed into a switch.** -/
theorem card_routedIn_le (hS : C.IsSwitched) (hG : C.ChoiceGap) {pre rest : List (C.L × Op C.Q)}
    {x : C.L × Op C.Q} (hsplit : C.prog = pre ++ x :: rest) {g : Select C.Q C.L}
    (hg : g ∈ C.sel x.1) {s : C.Q} (hs : s ∈ g.slot) {j : C.L}
    (hsj : nextUse (skel C.prog) x.1 s = some j) : (C.routedIn j).toFinset.card ≤ g.N + 1 := by
  have hnd : g.slot.Nodup :=
    (List.nodup_append.mp (nodup_qubits hS (mem_prog_of_split hsplit) hg)).1
  let idx : C.Q → Fin (g.N + 1) := fun a =>
    if h : ∃ i, (s, a) ∈ g.slot.zip (g.blk i) then h.choose else 0
  have hidx : ∀ a ∈ C.routedIn j, (s, a) ∈ g.slot.zip (g.blk (idx a)) := by
    intro a ha
    have h := exists_mem_zip_of_mem_routedIn hS hG hsplit hg hs hsj ha
    simp only [idx, h, ↓reduceDIte]
    exact h.choose_spec
  refine (Finset.card_le_card_of_injOn idx (t := Finset.univ) (fun _ _ => Finset.mem_coe.mpr
    (Finset.mem_univ _)) fun a ha a' ha' e => ?_).trans (by rw [Finset.card_univ, Fintype.card_fin])
  have h1 := hidx a (List.mem_toFinset.mp (Finset.mem_coe.mp ha))
  have h2 := hidx a' (List.mem_toFinset.mp (Finset.mem_coe.mp ha'))
  rw [e] at h1
  exact eq_of_mem_zip_left hnd h1 h2

/-- **A link entering a switch at fixed choices comes from the chosen attempt**: at the fixed
choices `c`, a link that enters the switch `j` in the wiring of the switches and in the circuit at
fixed choices holds the qubit of the attempt chosen by `c` at the position of the slot qubit of
`j`. -/
theorem mem_zip_of_cons_fixLink (hS : C.IsSwitched) (hG : C.ChoiceGap)
    {pre rest : List (C.L × Op C.Q)} {x : C.L × Op C.Q} (hsplit : C.prog = pre ++ x :: rest)
    {g : Select C.Q C.L} (hg : g ∈ C.sel x.1) {s : C.Q} (hs : s ∈ g.slot) {j : C.L}
    (hsj : nextUse (skel C.prog) x.1 s = some j) (hj : C.isPlaceholder j = false) (k : C.Link)
    (hk : C.consS k = j) (hc : (fixLink c hS hG k).cons = j) :
    (s, k.val.2) ∈ g.slot.zip (g.blk (c g)) := by
  have hx := mem_prog_of_split hsplit
  have hj2 : (j, Op.wait s) ∈ C.prog := by
    obtain ⟨j', hj1, hj2⟩ := (hS x hx g hg).2.2.2 s hs
    rw [hsj, Option.some_inj] at hj1
    rwa [← hj1] at hj2
  have hnd : g.slot.Nodup := (List.nodup_append.mp (nodup_qubits hS hx hg)).1
  -- the qubit of `k` is the slot qubit or an attempt qubit routed into `j`
  have hcase : k.val.2 = s ∨ ∃ i, (s, k.val.2) ∈ g.slot.zip (g.blk i) := by
    rcases (mem_suppS_iff.mp (mem_suppS_of_consS hj hk hj2)).2 with h | h
    · exact Or.inl (List.mem_singleton.mp h)
    · exact Or.inr (exists_mem_zip_of_mem_routedIn hS hG hsplit hg hs hsj h)
  have hqg : k.val.2 ∈ g.qubits := by
    rcases hcase with h | ⟨i, hi⟩
    · rw [h]
      exact List.mem_append_left _ hs
    · exact (Select.mem_qubits_of_mem_zip hi).2
  -- a later use of the qubit after `x`
  have hlater : ∃ w ∈ rest, k.val.2 ∈ w.2.supp := by
    rcases hcase with h | ⟨i, hi⟩
    · have hsj' := hsj
      rw [nextUse_skel_of_split C.nodup hsplit] at hsj'
      obtain ⟨A, op, B, e, hsop, -⟩ := exists_of_firstUse_skel hsj'
      rw [h]
      exact ⟨(j, op), by rw [e]; exact List.mem_append_right _ List.mem_cons_self, hsop⟩
    · obtain ⟨p, A, B, e, -, -, -, -, -⟩ := exists_attempt_split hS hsplit hg
        (Select.blk_subset_blocks g i (List.of_mem_zip hi).2)
      exact ⟨(p, Op.wait k.val.2), by rw [e]; exact List.mem_append_right _ List.mem_cons_self,
        List.mem_singleton_self _⟩
  have hjr : j ∈ rest.map Prod.fst := by
    have hsj' := hsj
    rw [nextUse_skel_of_split C.nodup hsplit] at hsj'
    have := mem_of_firstUse hsj'
    rwa [map_fst_skel] at this
  -- the location `y` that `k` leaves comes at or before `x`
  obtain ⟨preY, y, restY, hys, hy⟩ := exists_split (C := C) k.val.1
  have hyP := mem_prog_of_split hys
  have hqy : k.val.2 ∈ y.2.supp := by
    have h1 := k.property.1
    rw [← hy, outs_skel_of_split C.nodup hys] at h1
    exact h1
  have ht : C.trackUse c rest (renSwaps (C.movesAt c x) k.val.2) = some j := by
    rw [← hc]
    rw [hsplit, List.mem_append, List.mem_cons] at hyP
    rcases hyP with hyP | rfl | hyP
    · obtain ⟨P₁, P₂, eP⟩ := List.append_of_mem hyP
      have hsy : C.prog = P₁ ++ y :: (P₂ ++ x :: rest) := by
        rw [hsplit, eP, List.append_assoc, List.cons_append]
      -- no use of the qubit between `y` and `x`
      have hi : ∀ z ∈ P₂ ++ [x], k.val.2 ∉ z.2.supp := by
        intro z hz hqz
        obtain ⟨w, hw, hqw⟩ := hlater
        have hp : C.isPlaceholder z.1 = false := by
          rcases List.mem_append.mp hz with hz | hz
          · obtain ⟨Z₁, Z₂, eZ⟩ := List.append_of_mem hz
            refine isPlaceholder_eq_false_of_later hS (pre := P₁ ++ y :: Z₁)
              (rest := Z₂ ++ x :: rest) ?_ hqz
              (List.mem_append_right _ (List.mem_cons_of_mem _ hw)) hqw
            rw [hsy, eZ]
            simp only [List.append_assoc, List.cons_append]
          · rw [List.mem_singleton.mp hz]
            exact isPlaceholder_eq_false_of_later hS hsplit (List.mem_singleton.mp hz ▸ hqz) hw hqw
        have h1 := (consS_eq_iff hj k).mp hk
        rw [← hy, nextUse_skelS_of_split hsy, List.append_cons, List.map_append] at h1
        have h2 := firstUse_eq_none_of_append h1 (by
          rw [List.map_map]
          intro hm
          obtain ⟨u, hu, hue⟩ := List.mem_map.mp hm
          obtain ⟨v, hv, hve⟩ := List.mem_map.mp hjr
          have e'' : C.prog = (P₁ ++ y :: (P₂ ++ [x])) ++ rest := by
            rw [hsy]
            simp only [List.append_assoc, List.cons_append, List.nil_append]
          exact fst_ne_of_split C.nodup e'' (List.mem_append_right _ (List.mem_cons_of_mem _ hu))
            hv (hue.trans hve.symm))
        rw [firstUse_eq_none_iff] at h2
        exact h2 (z.1, C.suppS z) (List.mem_map_of_mem (f := fun z => (z.1, C.suppS z)) hz)
          (by rw [supp_list]; exact mem_suppS_iff.mpr ⟨hp, Or.inl hqz⟩)
      -- no choice holds the qubit between `y` and `x`
      have hii : ∀ z ∈ y :: P₂, ∀ g' ∈ C.sel z.1, k.val.2 ∉ g'.qubits := by
        intro z hz g' hg' hq'
        obtain ⟨Z₀, M, eZ, hM⟩ : ∃ Z₀ M, C.prog = Z₀ ++ z :: (M ++ x :: rest) ∧
            ∀ z' ∈ M ++ [x], k.val.2 ∉ z'.2.supp := by
          rcases List.mem_cons.mp hz with rfl | hz
          · exact ⟨P₁, P₂, hsy, hi⟩
          · obtain ⟨Z₁, Z₂, eZ⟩ := List.append_of_mem hz
            refine ⟨P₁ ++ y :: Z₁, Z₂, ?_, fun z' hz' => hi z' ?_⟩
            · rw [hsy, eZ]
              simp only [List.append_assoc, List.cons_append]
            · rcases List.mem_append.mp hz' with hz' | hz'
              · rw [eZ]
                exact List.mem_append_left _
                  (List.mem_append_right _ (List.mem_cons_of_mem _ hz'))
              · exact List.mem_append_right _ hz'
        exact (hG Z₀ z (M ++ x :: rest) eZ).2 g' hg' _ hq' M x rest rfl hM g hg hqg
      have h1 := trackUse_fixLink c hS hG k hsy hy
      rw [renSwaps_movesAt_of_notMem c (hii y List.mem_cons_self),
        trackUse_append_of_gap c (fun z hz => hi z (List.mem_append_left _ hz))
          (fun z hz => hii z (List.mem_cons_of_mem _ hz)),
        C.trackUse_cons_of_notMem c (hi x (List.mem_append_right _ (List.mem_singleton_self x)))]
        at h1
      exact h1
    · exact trackUse_fixLink c hS hG k hsplit hy
    · exfalso
      obtain ⟨A, B, e⟩ := List.append_of_mem hyP
      rcases hcase with h | ⟨i, hi⟩
      · have hprec : Precedes C.prog x.1 y.1 :=
          ⟨pre ++ [x] ++ A, y :: B, by rw [hsplit, e]; simp, by simp, by simp⟩
        have hlt := C.toCircuit.time_lt_of_precedes hprec
        rw [hy] at hlt
        have hle := lpos_nextUse_le (l' := k.val.1) C.toCircuit.nodup_skel hsj
          (by rw [← h]; exact k.property.1) hlt
        have hc' := C.lpos_lt_consS k
        rw [hk] at hc'
        omega
      · obtain ⟨p, A', B', e', -, hp, hA', hB', -⟩ := exists_attempt_split hS hsplit hg
          (Select.blk_subset_blocks g i (List.of_mem_zip hi).2)
        have hyr : y ∈ rest := by rw [e]; exact List.mem_append_right _ List.mem_cons_self
        rw [e', List.mem_append, List.mem_cons] at hyr
        rcases hyr with h | rfl | h
        · exact hA' _ h hqy
        · exact prod_ne_of_isPlaceholder hS hp k hy.symm
        · exact hB' _ h hqy
  have hm := renSwaps_movesAt_mem c hS hG hsplit hg hqg
  rw [trackUse_of_mem_qubits c hG hsplit hg hm.1] at ht
  rcases hm.2 with ⟨-, ha⟩ | ha | ⟨⟨i, -, hi⟩, he⟩
  · exact absurd (isPlaceholder_of_nextUse hx hg (List.of_mem_zip ha).2 ht) (by rw [hj]; decide)
  · obtain ⟨j', h1, h2⟩ := (hS x hx g hg).2.2.2 _ (List.of_mem_zip ha).1
    rw [ht, Option.some_inj] at h1
    rw [← h1] at h2
    have := Op.wait.inj (C.toCircuit.op_eq_of_mem h2 hj2)
    rwa [this] at ha
  · rw [he] at ht
    exact absurd (isPlaceholder_of_nextUse hx hg hi ht) (by rw [hj]; decide)

/-- **A location fed by no choice receives no attempt.** -/
theorem routedIn_eq_nil {j : C.L} (h : ¬ ∃ x ∈ C.prog, ∃ g ∈ C.sel x.1, ∃ s ∈ g.slot,
    nextUse (skel C.prog) x.1 s = some j) : C.routedIn j = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro a ha
  unfold routedIn at ha
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq] at ha
  obtain ⟨x, hx, g, hg, i, -, ⟨s, a'⟩, ⟨hp, hnu⟩, -⟩ := ha
  exact h ⟨x, hx, g, hg, s, (List.of_mem_zip hp).1, hnu⟩

/-- **The links entering a location at two fixed choices that agree on the choice feeding it**
come from the same link of `C`, when their qubits, renamed back along the moves after the
location, agree. At a switch the qubits need not be compared: the link comes from the attempt of
the common choice at the position of the slot qubit. -/
theorem symm_fixLink_eq (hS : C.IsSwitched) (hG : C.ChoiceGap) (c' : Choice C.Q C.L) {j : C.L}
    (hj : C.isPlaceholder j = false)
    (hcc : ∀ x ∈ C.prog, ∀ g ∈ C.sel x.1, ∀ s ∈ g.slot,
      nextUse (skel C.prog) x.1 s = some j → c g = c' g)
    {k : (C.fix c).Link} {k' : (C.fix c').Link} (hk : k.cons = j) (hk' : k'.cons = j)
    (hq : (C.renAt c j).symm k.val.2 = (C.renAt c' j).symm k'.val.2) :
    (fixLink c hS hG).symm k = (fixLink c' hS hG).symm k' := by
  have h1 := consS_symm_fixLink c hS hG hj k hk
  have h2 := consS_symm_fixLink c' hS hG hj k' hk'
  refine link_eq_of_consS hS hj ?_ h1 h2
  by_cases hf : ∃ x ∈ C.prog, ∃ g ∈ C.sel x.1, ∃ s ∈ g.slot, nextUse (skel C.prog) x.1 s = some j
  · obtain ⟨x, hx, g, hg, s, hs, hsj⟩ := hf
    obtain ⟨pre, rest, hsplit⟩ := List.append_of_mem hx
    have hnd : g.slot.Nodup := (List.nodup_append.mp (nodup_qubits hS hx hg)).1
    have e1 := mem_zip_of_cons_fixLink c hS hG hsplit hg hs hsj hj _ h1
      (by rw [Equiv.apply_symm_apply]; exact hk)
    have e2 := mem_zip_of_cons_fixLink c' hS hG hsplit hg hs hsj hj _ h2
      (by rw [Equiv.apply_symm_apply]; exact hk')
    rw [hcc x hx g hg s hs hsj] at e1
    exact eq_of_mem_zip_left hnd e1 e2
  · have hr := routedIn_eq_nil hf
    have r1 := renAt_of_consS c hS hG hj hr _ h1
    have r2 := renAt_of_consS c' hS hG hj hr _ h2
    have v1 : ((fixLink c hS hG) ((fixLink c hS hG).symm k)).val.2 = k.val.2 := by
      rw [Equiv.apply_symm_apply]
    have v2 : ((fixLink c' hS hG) ((fixLink c' hS hG).symm k')).val.2 = k'.val.2 := by
      rw [Equiv.apply_symm_apply]
    rw [fixLink_val] at v1 v2
    simp only at v1 v2
    rw [r1] at v1
    rw [r2] at v2
    rw [← v1, ← v2, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hq
    exact hq

end SelectCircuit

end CSSTower
