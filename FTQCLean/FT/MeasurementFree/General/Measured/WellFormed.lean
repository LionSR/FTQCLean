/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.General.Measured.Programs
import FTQCLean.FT.MeasurementFree.Universal.Magic.Circ
/-!
# The translation of a program with measurements is well formed (Section 15.3.1)

Gottesman, Section 15.3.1 (pp. 286–291). The locations of the circuit that simulates a program
with measurements by processors and votes (`Prog.compileP`) are well typed, every copy of a qubit
writes onto a bit reset before, a magic state is prepared only where the program prepares one,
the number of locations and the numbers of wires of the locations are bounded.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–291).
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire MFGad WRun

/-! ### Rounds of votes -/

section Votes

variable {P A V : Type} [Fintype P] [DecidableEq V] {qw : A ↪ V}
  (w : WRun.VoteWires P qw)

/-- **The locations of a round of votes** act on bits of the vote only, are reversible gates or
resets, and act on at most `|P| + 1` bits. -/
theorem VoteWires.mem_rounds {n : ℕ} {k : WLoc V} (hk : k ∈ w.rounds n) :
    (∀ v ∈ k.supp, w.IsBit v) ∧ k.supp.card ≤ Fintype.card P + 1 ∧
      ((∃ c, k = WLoc.reset c) ∨ ∃ S g, k = WLoc.bgate S g) := by
  classical
  induction n with
  | zero => exact absurd hk List.not_mem_nil
  | succ n ih =>
    have hone : ∀ {T : Finset V}, T.card ≤ 1 → T.card ≤ Fintype.card P + 1 := fun h => by omega
    rcases List.mem_append.1 hk with hk | hk
    · rcases List.mem_append.1 hk with hk | hk
      · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hk
        exact ⟨fun v hv => Or.inr ⟨x, (mem_singleton.1 hv).symm⟩, hone (card_singleton _).le,
          Or.inl ⟨_, rfl⟩⟩
      rcases List.mem_append.1 hk with hk | hk
      · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hk
        refine ⟨fun v hv => ?_, (card_union_le _ _).trans ?_, Or.inr ⟨_, _, rfl⟩⟩
        · rcases mem_union.1 hv with hv | hv
          · exact Or.inl ⟨p, (mem_singleton.1 hv).symm⟩
          · obtain ⟨y, -, rfl⟩ := mem_image.1 hv
            exact Or.inr ⟨_, rfl⟩
        · rw [card_singleton, Nat.add_comm]
          exact Nat.add_le_add_right card_image_le 1
      rcases List.mem_append.1 hk with hk | hk
      · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hk
        exact ⟨fun v hv => Or.inl ⟨p, (mem_singleton.1 hv).symm⟩, hone (card_singleton _).le,
          Or.inl ⟨_, rfl⟩⟩
      · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hk
        refine ⟨fun v hv => ?_, (card_union_le _ _).trans ?_, Or.inr ⟨_, _, rfl⟩⟩
        · rcases mem_union.1 hv with hv | hv
          · obtain ⟨y, -, rfl⟩ := mem_image.1 hv
            exact Or.inr ⟨_, rfl⟩
          · exact Or.inl ⟨p, (mem_singleton.1 hv).symm⟩
        · rw [card_singleton]
          exact Nat.add_le_add_right card_image_le 1
    · exact ih hk

/-- **The number of locations of `n` rounds of votes.** -/
theorem VoteWires.length_rounds (n : ℕ) : (w.rounds n).length =
    n * (Fintype.card P * Fintype.card P + 3 * Fintype.card P) := by
  induction n with
  | zero => rw [Nat.zero_mul]; rfl
  | succ n ih =>
    rw [VoteWires.rounds, List.length_append, ih, VoteWires.round]
    simp only [List.length_append, List.length_map, length_toList, card_univ, Fintype.card_prod]
    ring

variable [Fintype V]

/-- The locations of the rounds of votes have gadgets, if the bits of the vote are bits. -/
theorem VoteWires.mem_mfDom {bit : V → Bool} (hb : ∀ v, w.IsBit v → bit v = true) {n : ℕ}
    {k : WLoc V} (hk : k ∈ w.rounds n) : k ∈ mfDom bit := by
  obtain ⟨h, -, ⟨c, rfl⟩ | ⟨S, g, rfl⟩⟩ := VoteWires.mem_rounds w hk
  · exact ⟨hb _ (h c (mem_singleton_self c)), fun _ _ e => nomatch e⟩
  · exact ⟨fun v hv => hb _ (h v hv), fun _ _ e => nomatch e⟩

omit [Fintype V] in
/-- The rounds of votes contain no copy of a qubit. -/
theorem VoteWires.copyFresh_rounds (n : ℕ) : CopyFresh (w.rounds n) :=
  copyFresh_of_forall fun k hk q c h => by
    obtain ⟨-, -, ⟨c, rfl⟩ | ⟨S, g, rfl⟩⟩ := VoteWires.mem_rounds w hk <;> cases h

end Votes

/-- **Bits reset one after the other and a qubit copied onto them one after the other**: the
copies are fresh. -/
theorem copyFresh_resets {ι V : Type} [DecidableEq V] {l : List ι} (hl : l.Nodup) {f : ι → V}
    (hf : Function.Injective f) {q : V} (hq : ∀ i, f i ≠ q) :
    CopyFresh (l.map (fun i => WLoc.reset (f i)) ++ l.map fun i => WLoc.copy q (f i)) := by
  set L := l.map (fun i => WLoc.reset (f i)) ++ l.map fun i => WLoc.copy q (f i)
  have h1 : ∀ (m) (hm : m < l.length), L.getD m (WLoc.idle ∅) = WLoc.reset (f l[m]) :=
    fun m hm => by
      rw [List.getD_append _ _ _ _ (by rwa [List.length_map]),
        List.getD_eq_getElem _ _ (by rwa [List.length_map]), List.getElem_map]
  have h2 : ∀ (m) (hm : m < l.length), L.getD (l.length + m) (WLoc.idle ∅) =
      WLoc.copy q (f l[m]) := fun m hm => by
    rw [List.getD_append_right _ _ _ _ (by rw [List.length_map]; omega), List.length_map,
      Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ (by rwa [List.length_map]),
      List.getElem_map]
  have hne : ∀ {i j : ℕ} (hi : i < l.length) (hj : j < l.length), i ≠ j → f l[i] ≠ f l[j] :=
    fun hi hj h e => h ((List.Nodup.getElem_inj_iff hl).1 (hf e))
  intro n q' c h
  rcases lt_or_ge n l.length with hn | hn
  · rw [h1 n hn] at h
    cases h
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hn
  rcases lt_or_ge n l.length with hn' | hn'
  · rw [h2 n hn'] at h
    obtain ⟨-, rfl⟩ := WLoc.copy.inj h
    refine ⟨n, by omega, h1 n hn', fun m hm hm' hc => ?_⟩
    rcases lt_or_ge m l.length with hml | hml
    · rw [h1 m hml] at hc
      exact hne hn' hml (by omega) (mem_singleton.1 hc)
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hml
      rw [h2 m (by omega)] at hc
      rcases mem_insert.1 hc with hc | hc
      · exact hq _ hc
      · exact hne hn' (by omega) (by omega) (mem_singleton.1 hc)
  · rw [List.getD_eq_default _ _ (by
      rw [List.length_append, List.length_map, List.length_map]; omega)] at h
    cases h

/-! ### Programs -/

namespace Prog

variable {A Bc O V : Type} {L : ℕ} (w : GWire A Bc O L ↪ V) [DecidableEq V] [Fintype Bc]
  [Fintype O]

/-- **The wires of a translation are typed**: the qubits of the program are qubits, the other
wires are bits. -/
structure Typed (bit : V → Bool) : Prop where
  /-- The qubits of the program are qubits. -/
  q : ∀ a, bit (w (.q a)) = false
  /-- The bits for the outcomes are bits. -/
  o : ∀ l p, bit (w (.o l p)) = true
  /-- The bits of the votes are bits. -/
  v : ∀ x, bit (w (.v x)) = true
  /-- The copies of the parameters are bits. -/
  c : ∀ b m, bit (w (.c b m)) = true

variable {w}

omit [Fintype O] in
/-- The bits that a processor reads are bits. -/
theorem Typed.reads {bit : V → Bool} (h : Typed w bit) (μ : ℕ → Bool) (l : Fin L) :
    ∀ v ∈ Prog.reads w μ l, bit v = true := by
  intro v hv
  rcases mem_union.1 hv with hv | hv
  · obtain ⟨i, -, rfl⟩ := mem_image.1 hv
    exact h.o _ _
  · obtain ⟨b, -, rfl⟩ := mem_image.1 hv
    exact h.c _ _

omit [DecidableEq V] [Fintype Bc] [Fintype O] in
/-- The bits of a vote are bits. -/
theorem Typed.votes {bit : V → Bool} (h : Typed w bit) (l : Fin L) :
    ∀ v, (Prog.votes w l).IsBit v → bit v = true := by
  rintro v (⟨p, rfl⟩ | ⟨x, rfl⟩)
  · exact h.o l p
  · exact h.v x

/-- **The locations of the translation of a location have gadgets**, and a magic state is
prepared only by the preparation of a magic state. -/
theorem mem_compile [Fintype V] {bit : V → Bool} (h : Typed w bit) {μ : ℕ → Bool} {n : ℕ}
    {l : Fin L} {m : MLoc A Bc} (hm : ∀ a b, m = .cnot a b → a ≠ b) {k : WLoc V}
    (hk : k ∈ compile w μ n l m) :
    (k ∈ mfDom bit ∧ ∀ a, m ≠ .prepT a) ∨ ∃ a, m = .prepT a ∧ k = MFGad.prepT (w (.q a)) := by
  cases m with
  | idle a =>
    obtain rfl := List.mem_singleton.1 hk
    exact Or.inl ⟨⟨fun v hv => by rw [mem_singleton.1 hv]; exact h.q a, fun _ _ e => nomatch e⟩,
      fun _ => nofun⟩
  | cnot a b =>
    obtain rfl := List.mem_singleton.1 hk
    exact Or.inl ⟨⟨⟨fun e => hm a b rfl (by simpa using w.injective e), h.q a, h.q b⟩,
      fun _ _ e => nomatch e⟩, fun _ => nofun⟩
  | had a =>
    obtain rfl := List.mem_singleton.1 hk
    exact Or.inl ⟨⟨h.q a, fun _ _ e => nomatch e⟩, fun _ => nofun⟩
  | prep0 a =>
    obtain rfl := List.mem_singleton.1 hk
    exact Or.inl ⟨⟨(tabLoc_prep0 (h.q a)).1, (tabLoc_prep0 (h.q a)).2.1⟩, fun _ => nofun⟩
  | prepT a => exact Or.inr ⟨a, rfl, List.mem_singleton.1 hk⟩
  | phase a j =>
    obtain rfl := List.mem_singleton.1 hk
    exact Or.inl ⟨⟨⟨fun v hv => absurd hv (notMem_empty v), h.q a⟩, fun _ _ e => nomatch e⟩,
      fun _ => nofun⟩
  | cphase c a j =>
    obtain rfl := List.mem_singleton.1 hk
    exact Or.inl ⟨⟨⟨fun v hv => by rw [mem_singleton.1 hv]; exact h.c c l, h.q a⟩,
      fun _ _ e => nomatch e⟩, fun _ => nofun⟩
  | meas a =>
    refine Or.inl ⟨?_, fun _ => nofun⟩
    rcases List.mem_append.1 hk with hk | hk
    · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hk
      exact ⟨h.o l p, fun _ _ e => nomatch e⟩
    rcases List.mem_append.1 hk with hk | hk
    · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hk
      exact ⟨⟨h.q a, h.o l p⟩, fun _ _ e => nomatch e⟩
    · exact VoteWires.mem_mfDom _ (h.votes l) hk
  | pauli a f g =>
    obtain rfl := List.mem_singleton.1 hk
    exact Or.inl ⟨⟨⟨h.reads μ l, h.q a⟩, fun _ _ e => nomatch e⟩, fun _ => nofun⟩

/-- **The wires of the translation of a location** are wires of the translation. -/
theorem supp_compile {μ : ℕ → Bool} {n : ℕ} {l : Fin L} {m : MLoc A Bc} {k : WLoc V}
    (hk : k ∈ compile w μ n l m) : ∀ v ∈ k.supp, ∃ y, w y = v := by
  intro v hv
  have hs : ∀ y, v ∈ ({w y} : Finset V) → ∃ y, w y = v := fun y h => ⟨y, (mem_singleton.1 h).symm⟩
  have hr : v ∈ reads w μ l → ∃ y, w y = v := fun h => by
    rcases mem_union.1 h with h | h <;> obtain ⟨i, -, rfl⟩ := mem_image.1 h <;> exact ⟨_, rfl⟩
  cases m with
  | meas a =>
    rcases List.mem_append.1 hk with hk | hk
    · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hk
      exact hs _ hv
    rcases List.mem_append.1 hk with hk | hk
    · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hk
      rcases mem_insert.1 hv with hv | hv
      · exact ⟨_, hv.symm⟩
      · exact hs _ hv
    · obtain ⟨p, rfl⟩ | ⟨x, rfl⟩ := (VoteWires.mem_rounds _ hk).1 v hv
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
  | pauli a f g =>
    obtain rfl := List.mem_singleton.1 hk
    rcases mem_insert.1 hv with hv | hv
    · exact ⟨_, hv.symm⟩
    · exact hr hv
  | cnot a b =>
    obtain rfl := List.mem_singleton.1 hk
    rcases mem_insert.1 hv with hv | hv
    · exact ⟨_, hv.symm⟩
    · exact hs _ hv
  | cphase c a j =>
    obtain rfl := List.mem_singleton.1 hk
    rcases mem_insert.1 hv with hv | hv
    · exact ⟨_, hv.symm⟩
    · exact hs _ hv
  | phase a j =>
    obtain rfl := List.mem_singleton.1 hk
    rcases mem_insert.1 hv with hv | hv
    · exact ⟨_, hv.symm⟩
    · exact absurd hv (notMem_empty _)
  | _ =>
    obtain rfl := List.mem_singleton.1 hk
    exact hs _ hv

/-- **The numbers of wires of the locations of a translation**: a location reads the bits of
the outcomes of the measurements and the parameters, or acts on at most two bits per
processor. -/
theorem card_supp_compile {μ : ℕ → Bool} {n : ℕ} {l : Fin L} {m : MLoc A Bc} {k : WLoc V}
    (hk : k ∈ compile w μ n l m) : k.supp.card ≤ max (Fintype.card Bc + 1 +
      (univ.filter fun i : Fin L => μ i = true).card) (L + Fintype.card O + 2) := by
  have h2 : ∀ {T : Finset V}, T.card ≤ 2 → T.card ≤ max (Fintype.card Bc + 1 +
      (univ.filter fun i : Fin L => μ i = true).card) (L + Fintype.card O + 2) := fun h =>
    h.trans ((Nat.le_add_left _ _).trans (le_max_right _ _))
  have h1 : ∀ v : V, ({v} : Finset V).card ≤ 2 := fun v => by rw [card_singleton]; omega
  cases m with
  | meas a =>
    rcases List.mem_append.1 hk with hk | hk
    · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hk
      exact h2 (h1 _)
    rcases List.mem_append.1 hk with hk | hk
    · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hk
      exact h2 card_le_two
    · refine (VoteWires.mem_rounds _ hk).2.1.trans (le_trans ?_ (le_max_right _ _))
      rw [Fintype.card_sum, Fintype.card_fin]
      omega
  | pauli a f g =>
    obtain rfl := List.mem_singleton.1 hk
    refine (card_insert_le _ _).trans (le_trans ?_ (le_max_left _ _))
    have h3 : (reads w μ l).card ≤ (univ.filter fun i : Fin L => μ i = true).card +
        Fintype.card Bc := by
      refine (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans
        (card_le_card fun i hi => ?_)) card_image_le)
      exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hi).2.2⟩
    omega
  | cnot a b =>
    obtain rfl := List.mem_singleton.1 hk
    exact h2 card_le_two
  | cphase c a j =>
    obtain rfl := List.mem_singleton.1 hk
    exact h2 card_le_two
  | _ =>
    obtain rfl := List.mem_singleton.1 hk
    exact h2 (h1 _)

/-- **The copies of a translation are fresh**: the bits of an outcome are reset before the
measured qubit is copied onto them. -/
theorem copyFresh_compile {μ : ℕ → Bool} {n : ℕ} {l : Fin L} (m : MLoc A Bc) :
    CopyFresh (compile w μ n l m) := by
  cases m with
  | meas a =>
    rw [compile, ← List.append_assoc]
    exact (copyFresh_resets (nodup_toList _)
      (fun p p' h => by simpa using w.injective h)
      fun p h => by simpa using w.injective h).append (VoteWires.copyFresh_rounds _ n)
  | _ =>
    refine copyFresh_of_forall fun k hk q c h => ?_
    rw [List.mem_singleton.1 hk] at h
    cases h

/-- **The number of locations of the translation of a location.** -/
theorem length_compile {μ : ℕ → Bool} {n : ℕ} {l : Fin L} (m : MLoc A Bc) :
    (compile w μ n l m).length ≤ 1 + 2 * (L + Fintype.card O) + n *
      ((L + Fintype.card O) * (L + Fintype.card O) + 3 * (L + Fintype.card O)) := by
  have hP : Fintype.card (Fin L ⊕ O) = L + Fintype.card O := by
    rw [Fintype.card_sum, Fintype.card_fin]
  cases m with
  | meas a =>
    rw [compile, List.length_append, List.length_append, VoteWires.length_rounds, List.length_map,
      List.length_map, length_toList, card_univ, hP]
    omega
  | _ => exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)

/-- A location of the translation of a program belongs to the translation of one location. -/
theorem mem_compileP {μ : ℕ → Bool} {n l : ℕ} {P : List (MLoc A Bc)} {k : WLoc V}
    (hk : k ∈ compileP w μ n l P) : ∃ m ∈ P, ∃ i, k ∈ compile w μ n i m := by
  induction P generalizing l with
  | nil => exact absurd hk List.not_mem_nil
  | cons m P ih =>
    rcases List.mem_append.1 hk with hk | hk
    · split_ifs at hk with h
      · exact ⟨m, List.mem_cons_self, _, hk⟩
      · exact absurd hk List.not_mem_nil
    · obtain ⟨m', hm', i, hi⟩ := ih hk
      exact ⟨m', List.mem_cons_of_mem _ hm', i, hi⟩

/-- **The copies of the translation of a program are fresh.** -/
theorem copyFresh_compileP {μ : ℕ → Bool} {n l : ℕ} (P : List (MLoc A Bc)) :
    CopyFresh (compileP w μ n l P) := by
  induction P generalizing l with
  | nil => exact copyFresh_of_forall fun k hk => absurd hk List.not_mem_nil
  | cons m P ih =>
    refine CopyFresh.append ?_ ih
    split_ifs
    · exact copyFresh_compile m
    · exact copyFresh_of_forall fun k hk => absurd hk List.not_mem_nil

/-- **The number of locations of the translation of a program.** -/
theorem length_compileP {μ : ℕ → Bool} {n l : ℕ} (P : List (MLoc A Bc)) :
    (compileP w μ n l P).length ≤ P.length * (1 + 2 * (L + Fintype.card O) + n *
      ((L + Fintype.card O) * (L + Fintype.card O) + 3 * (L + Fintype.card O))) := by
  induction P generalizing l with
  | nil => exact Nat.zero_le _
  | cons m P ih =>
    rw [compileP, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    refine Nat.add_le_add ih ?_
    split_ifs
    · exact length_compile m
    · exact Nat.zero_le _

/-- **The translation prepares at most one magic state** if the program does. -/
theorem pairwise_compileP [Finite V] {bit : V → Bool} (h : Typed w bit) {μ : ℕ → Bool}
    {n l : ℕ} {P : List (MLoc A Bc)} (hm : ∀ m ∈ P, ∀ a b, m = .cnot a b → a ≠ b)
    (hP : P.Pairwise fun m m' => (∃ a, m = .prepT a) → ¬∃ a, m' = .prepT a) :
    (compileP w μ n l P).Pairwise fun k k' => k ∈ (tFr : Set (WLoc V)) →
      k' ∉ (tFr : Set (WLoc V)) := by
  have := Fintype.ofFinite V
  have hT : ∀ {i : Fin L} {m : MLoc A Bc}, (∀ a b, m = .cnot a b → a ≠ b) → ∀ {k : WLoc V},
      k ∈ compile w μ n i m → k ∈ (tFr : Set (WLoc V)) → ∃ a, m = .prepT a :=
    fun hm k hk hf => by
      rcases mem_compile h hm hk with h' | ⟨a, ha, -⟩
      · exact absurd hf (notMem_tFr_of_mem_mfDom h'.1)
      · exact ⟨a, ha⟩
  induction P generalizing l with
  | nil => exact List.Pairwise.nil
  | cons m P ih =>
    rw [List.pairwise_cons] at hP
    refine List.pairwise_append.2 ⟨?_, ih (fun m' hm' => hm m' (List.mem_cons_of_mem _ hm')) hP.2,
      fun k hk k' hk' hf hf' => ?_⟩
    · split_ifs with hl
      · by_cases ha : ∃ a, m = .prepT a
        · obtain ⟨a, rfl⟩ := ha
          exact List.pairwise_singleton _ _
        · exact List.pairwise_of_forall_mem_list fun k hk _ _ hf =>
            absurd (hT (hm m List.mem_cons_self) hk hf) ha
      · exact List.Pairwise.nil
    · split_ifs at hk with hl
      · obtain ⟨m', hm', i, hi⟩ := mem_compileP hk'
        exact hP.1 m' hm' (hT (hm m List.mem_cons_self) hk hf)
          (hT (hm m' (List.mem_cons_of_mem _ hm')) hi hf')
      · exact absurd hk List.not_mem_nil

end Prog

/-- Two entries of a list of which at most one is the preparation of a magic state. -/
theorem eq_of_pairwise_tFr {V : Type} {l : List (WLoc V)}
    (h : l.Pairwise fun k k' => k ∈ (tFr : Set (WLoc V)) → k' ∉ (tFr : Set (WLoc V))) {i j : ℕ}
    (hi : l.getD i (WLoc.idle ∅) ∈ (tFr : Set (WLoc V)))
    (hj : l.getD j (WLoc.idle ∅) ∈ (tFr : Set (WLoc V))) : i = j := by
  have hd : (WLoc.idle ∅ : WLoc V) ∉ (tFr : Set (WLoc V)) := fun ⟨a, ha⟩ => nomatch ha
  have hlt : ∀ {i}, l.getD i (WLoc.idle ∅) ∈ (tFr : Set (WLoc V)) → i < l.length := fun {i} hi => by
    by_contra hn
    rw [List.getD_eq_default _ _ (not_lt.1 hn)] at hi
    exact hd hi
  have hi' := hlt hi
  have hj' := hlt hj
  rw [List.getD_eq_getElem _ _ hi'] at hi
  rw [List.getD_eq_getElem _ _ hj'] at hj
  rw [List.pairwise_iff_getElem] at h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd hj (h i j hi' hj' hij hi)
  · exact hij
  · exact absurd hi (h j i hj' hi' hij hj)

end HilbertMB
