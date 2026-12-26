import FTQCLean.FT.AharonovBenOr.CatAcceptanceLanes
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.Comparators

/-! Route a separate ledger of acceptance-prefix faults using the actual
addressed comparison records. A check certifies a final cat edge only if
its two controls are untouched by the comparator schedule. -/

namespace FTQCLean.AharonovBenOr.CatLocalCheckCopies.Addressed

open CatAcceptanceLanes

variable {I : Type} [DecidableEq I]

/-- An address initialized before the comparator and written exactly once. -/
def OnceWritten (xs : List (Slot I)) (j : I) (e : Nat) : Prop :=
  ∃ pre post a, xs = pre ++ a :: post ∧ a.copy = j ∧ a.edge = e ∧
    (∀ y ∈ pre, (j, e) ≠ (y.copy, y.edge)) ∧
    (∀ y ∈ post, (j, e) ≠ (y.copy, y.edge))

/-- Keep each comparator tape packet on this edge at its actual copy ID. -/
def tapeFaultLanes (xs : List (Slot I)) (e : Nat) : List I :=
  (xs.filter (fun a => (a.edge == e) && a.packet.tape)).map Slot.copy

def decision (out : History.State I) (lanes : List I)
    (edges : List Nat) (faults : List (Fault I)) : Bool :=
  lanes.all (fun j => report faults j (edges.map (fun k => out.tape (j, k))))

omit [DecidableEq I] in
theorem tapeFaultLanes_mem {xs : List (Slot I)} {a : Slot I} (h : a ∈ xs)
    (ht : a.packet.tape = true) : a.copy ∈ tapeFaultLanes xs a.edge := by
  apply List.mem_map.mpr
  exact ⟨a, List.mem_filter.mpr ⟨h, by simp [ht]⟩, rfl⟩

omit [DecidableEq I] in
theorem packet_eq_zero_of_untouched {xs : List (Slot I)} {a : Slot I}
    (h : a ∈ xs) (hl : a.edge ∉ flipLedger xs)
    (hr : a.edge + 1 ∉ flipLedger xs)
    (ht : a.copy ∉ tapeFaultLanes xs a.edge) :
    a.packet = ⟨false, false, false⟩ := by
  have ha (k : Nat) (hk : k ∈ flipSites a) : k ∈ flipLedger xs :=
    List.mem_flatMap.mpr ⟨a, h, hk⟩
  have hleft : a.packet.left = false := by
    cases t : a.packet.left
    · rfl
    · exact (hl (ha _ ((mem_flipSites a _).mpr (Or.inl ⟨rfl, t⟩)))).elim
  have hright : a.packet.right = false := by
    cases t : a.packet.right
    · rfl
    · exact (hr (ha _ ((mem_flipSites a _).mpr (Or.inr ⟨rfl, t⟩)))).elim
  have htape : a.packet.tape = false := by
    cases t : a.packet.tape
    · rfl
    · exact (ht (tapeFaultLanes_mem h t)).elim
  have heta : (⟨a.packet.left, a.packet.right, a.packet.tape⟩ : SplitX.Wires) =
      a.packet := by cases a.packet <;> rfl
  rw [hleft, hright, htape] at heta
  exact heta.symm

theorem untouched_verified_tape (s : History.State I) (xs : List (Slot I))
    (j : I) (e : Nat) (ho : OnceWritten xs j e)
    (hf : s.tape (j, e) = false) (hl : e ∉ flipLedger xs)
    (hr : e + 1 ∉ flipLedger xs) (ht : j ∉ tapeFaultLanes xs e) :
    (run s xs).tape (j, e) = true ↔ (run s xs).cat e = (run s xs).cat (e + 1) := by
  rcases ho with ⟨pre, post, a, rfl, hc, he, hp, hq⟩
  have hm : a ∈ pre ++ a :: post := List.mem_append.mpr (Or.inr (by simp))
  have hz : a.packet = ⟨false, false, false⟩ :=
    packet_eq_zero_of_untouched hm (by rw [he]; exact hl) (by rw [he]; exact hr)
      (by rw [hc, he]; exact ht)
  have heq : a = cleanSlot a.cut (j, e) := by
    cases a
    simp_all [cleanSlot]
  rw [heq] at hl hr ⊢
  exact run_clean_sample_pass_iff s pre post j e a.cut hf hp hq hl hr

/-- At each untouched edge, every accepting lane must account for a
false tape bit. It needs a tape packet at this same edge or a later
acceptance-prefix fault on the lane. -/
theorem touched_lanes_of_accepted_unequal (s : History.State I) (xs : List (Slot I))
    (lanes : List I) (edges : List Nat) (faults : List (Fault I)) (e : Nat)
    (hem : e ∈ edges) (hs : ∀ j ∈ lanes, OnceWritten xs j e)
    (hf : ∀ j ∈ lanes, s.tape (j, e) = false)
    (hl : e ∉ flipLedger xs) (hr : e + 1 ∉ flipLedger xs)
    (hp : decision (run s xs) lanes edges faults = true)
    (hne : (run s xs).cat e ≠ (run s xs).cat (e + 1)) :
    ∀ j ∈ lanes, j ∈ tapeFaultLanes xs e ++ faults.map Fault.lane := by
  intro j hj
  by_cases ht : j ∈ tapeFaultLanes xs e
  · exact List.mem_append.mpr (Or.inl ht)
  · apply List.mem_append.mpr
    right
    have hh := untouched_verified_tape s xs j e (hs j hj) (hf j hj) hl hr ht
    have hpass := List.all_eq_true.mp hp j hj
    apply faulted_lane_of_report_ne faults j
    intro heq
    have ha := List.all_eq_true.mp (heq ▸ hpass) ((run s xs).tape (j, e))
      (List.mem_map.mpr ⟨e, hem, rfl⟩)
    exact hne (hh.mp ha)

theorem final_edge_eq_of_accepted (s : History.State I) (xs : List (Slot I))
    (lanes : List I) (edges : List Nat) (faults : List (Fault I)) (e : Nat)
    (hem : e ∈ edges) (hs : ∀ j ∈ lanes, OnceWritten xs j e)
    (hf : ∀ j ∈ lanes, s.tape (j, e) = false)
    (hl : e ∉ flipLedger xs) (hr : e + 1 ∉ flipLedger xs)
    (hp : decision (run s xs) lanes edges faults = true) (hn : lanes.Nodup)
    (hb : (tapeFaultLanes xs e).length + faults.length < lanes.length) :
    (run s xs).cat e = (run s xs).cat (e + 1) := by
  by_cases he : (run s xs).cat e = (run s xs).cat (e + 1)
  · exact he
  · have hc := hn.length_le_of_subset
      (touched_lanes_of_accepted_unequal s xs lanes edges faults e hem hs hf hl hr hp he)
    simp only [List.length_append, List.length_map] at hc
    omega

/-- A touching control packet can affect an edge at its own site, or
one edge to the left. Keep multiplicity for the bound. -/
def candidateEdges (xs : List (Slot I)) : List Nat :=
  flipLedger xs ++ (flipLedger xs).map (fun i => i - 1)

def unequalEdges (out : History.State I) (edges : List Nat) : List Nat :=
  edges.filter (fun e => out.cat e != out.cat (e + 1))

theorem unequalEdges_subset_of_accepted (s : History.State I) (xs : List (Slot I))
    (lanes : List I) (edges : List Nat) (faults : List (Fault I))
    (hn : lanes.Nodup) (hp : decision (run s xs) lanes edges faults = true)
    (hs : ∀ e ∈ edges, ∀ j ∈ lanes, OnceWritten xs j e)
    (hf : ∀ e ∈ edges, ∀ j ∈ lanes, s.tape (j, e) = false)
    (hb : ∀ e ∈ edges, (tapeFaultLanes xs e).length + faults.length < lanes.length) :
    ∀ e ∈ unequalEdges (run s xs) edges, e ∈ candidateEdges xs := by
  intro e he
  obtain ⟨hm, hd⟩ := List.mem_filter.mp he
  have hne : (run s xs).cat e ≠ (run s xs).cat (e + 1) := by
    simpa using hd
  by_cases hl : e ∈ flipLedger xs
  · exact List.mem_append.mpr (Or.inl hl)
  by_cases hr : e + 1 ∈ flipLedger xs
  · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨e + 1, hr, by omega⟩))
  exact (hne (final_edge_eq_of_accepted s xs lanes edges faults e hm (hs e hm)
    (hf e hm) hl hr hp hn (hb e hm))).elim

theorem unequalEdges_length_le_of_accepted (s : History.State I) (xs : List (Slot I))
    (lanes : List I) (edges : List Nat) (faults : List (Fault I))
    (hn : lanes.Nodup) (he : edges.Nodup)
    (hp : decision (run s xs) lanes edges faults = true)
    (hs : ∀ e ∈ edges, ∀ j ∈ lanes, OnceWritten xs j e)
    (hf : ∀ e ∈ edges, ∀ j ∈ lanes, s.tape (j, e) = false)
    (hb : ∀ e ∈ edges, (tapeFaultLanes xs e).length + faults.length < lanes.length) :
    (unequalEdges (run s xs) edges).length ≤ 4 * controlPacketCount xs := by
  have hn' : (unequalEdges (run s xs) edges).Nodup := he.filter _
  have hlength := hn'.length_le_of_subset
    (unequalEdges_subset_of_accepted s xs lanes edges faults hn hp hs hf hb)
  have hc := flipLedger_length_le xs
  simp only [candidateEdges, List.length_append, List.length_map] at hlength
  omega

end FTQCLean.AharonovBenOr.CatLocalCheckCopies.Addressed
