import FTQCLean.FT.AharonovBenOr.CatAcceptanceChronology

/-!
# An accepted clean sweep gives a constant intermediate cat word

Whole sweeps are contiguous, and each scratch address belongs to only one
lane. The conclusion bounds distance to a constant by the control packets
after the certified sweep, even for an arbitrary supplied input word.
This is the basis X-packet model, not the physical factory fault count.
-/

namespace FTQCLean.AharonovBenOr.CatLocalCheckCopies.Addressed

open CatAcceptanceLanes

variable {I : Type} [DecidableEq I]

def sweep (edges : List Nat) (packets : I → Nat → Nat × SplitX.Wires)
    (j : I) : List (Slot I) :=
  edges.map fun e => ⟨j, e, (packets j e).1, (packets j e).2⟩

def sweepHistory (lanes : List I) (edges : List Nat)
    (packets : I → Nat → Nat × SplitX.Wires) : List (Slot I) :=
  lanes.flatMap (sweep edges packets)

def badPacket (a : Slot I) : Bool :=
  a.packet.left || a.packet.right || a.packet.tape

def badLanes (xs : List (Slot I)) (faults : List (Fault I)) : List I :=
  (xs.filter badPacket).map Slot.copy ++ faults.map Fault.lane

omit [DecidableEq I] in
theorem sweep_copy {edges : List Nat} {packets : I → Nat → Nat × SplitX.Wires}
    {j : I} {a : Slot I} (h : a ∈ sweep edges packets j) : a.copy = j := by
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp h
  rfl

omit [DecidableEq I] in
theorem badPacket_mem_badLanes {xs : List (Slot I)} {a : Slot I}
    {faults : List (Fault I)} (ha : a ∈ xs) (hb : badPacket a = true) :
    a.copy ∈ badLanes xs faults :=
  List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha, hb⟩, rfl⟩))

omit [DecidableEq I] in
theorem exists_clean_lane (lanes : List I) (xs : List (Slot I)) (faults : List (Fault I))
    (hn : lanes.Nodup) (hb : (xs.filter badPacket).length + faults.length < lanes.length) :
    ∃ j ∈ lanes, j ∉ badLanes xs faults := by
  by_cases h : ∃ j ∈ lanes, j ∉ badLanes xs faults
  · exact h
  · have hs : lanes ⊆ badLanes xs faults := by
      intro j hj
      by_cases hj' : j ∈ badLanes xs faults
      · exact hj'
      · exact (h ⟨j, hj, hj'⟩).elim
    have hc := hn.length_le_of_subset hs
    simp only [badLanes, List.length_append, List.length_map] at hc
    omega

omit [DecidableEq I] in
theorem clean_word_ledger (xs : List (Slot I)) (h : ∀ a ∈ xs, badPacket a = false) :
    flipLedger xs = [] := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have h₀ := h a (List.mem_cons_self ..)
    have h₁ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    change flipSites a ++ flipLedger xs = []
    rw [h₁]
    cases hl : a.packet.left <;> cases hr : a.packet.right <;>
      simp_all [flipSites, badPacket]

omit [DecidableEq I] in
theorem packet_zero_of_clean {a : Slot I} (h : badPacket a = false) :
    a.packet = ⟨false, false, false⟩ := by
  cases a with
  | mk j e k p =>
    cases p with
    | mk l r t => cases l <;> cases r <;> cases t <;> simp_all [badPacket]

theorem run_sweep_cat (s : History.State I) (xs : List (Slot I))
    (h : ∀ a ∈ xs, badPacket a = false) (i : Nat) :
    (run s xs).cat i = s.cat i := by
  apply run_cat_of_not_mem
  simp [clean_word_ledger xs h]

theorem run_sweep_tape (s : History.State I) (edges : List Nat)
    (packets : I → Nat → Nat × SplitX.Wires) (j : I) (e : Nat)
    (hn : edges.Nodup) (he : e ∈ edges) (hf : s.tape (j, e) = false)
    (hc : ∀ a ∈ sweep edges packets j, badPacket a = false) :
    (run s (sweep edges packets j)).tape (j, e) = true ↔ s.cat e = s.cat (e + 1) := by
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem he
  let a : Slot I := ⟨j, e, (packets j e).1, (packets j e).2⟩
  have hm : sweep (pre ++ e :: post) packets j =
      sweep pre packets j ++ a :: sweep post packets j := by
    simp [sweep, a]
  have hpre : e ∉ pre := by
    intro he'
    exact ((List.nodup_append.mp hn).2.2 _ he' e (List.mem_cons_self ..)) rfl
  have hpost : e ∉ post := (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).1
  have avoid (es : List Nat) (hes : e ∉ es) :
      ∀ b ∈ sweep es packets j, (a.copy, a.edge) ≠ (b.copy, b.edge) := by
    intro b hb heq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
    have hindex : e = i := congrArg Prod.snd heq
    exact hes (hindex.symm ▸ hi)
  have hca : a ∈ sweep (pre ++ e :: post) packets j := by
    rw [hm]
    exact List.mem_append.mpr (Or.inr (List.mem_cons_self ..))
  have hprefix : ∀ b ∈ sweep pre packets j, badPacket b = false := by
    intro b hb
    apply hc b
    rw [hm]
    exact List.mem_append.mpr (Or.inl hb)
  rw [hm, run_selected _ _ _ a (avoid pre hpre) (avoid post hpost),
    packet_zero_of_clean (hc _ hca), gateCut_zero]
  change (SplitX.compare ⟨(run s (sweep pre packets j)).cat e,
    (run s (sweep pre packets j)).cat (e+1), s.tape (j,e)⟩).tape = true ↔ _
  rw [run_sweep_cat _ _ hprefix, run_sweep_cat _ _ hprefix, hf]
  cases s.cat e <;> cases s.cat (e+1) <;> decide

theorem run_sweep_append (s : History.State I) (pre post : List (Slot I)) :
    run s (pre ++ post) = run (run s pre) post := by
  simp [run, List.foldl_append]

theorem accepted_clean_cut (s : History.State I) (lanes : List I) (n : Nat)
    (packets : I → Nat → Nat × SplitX.Wires) (faults : List (Fault I))
    (hn : lanes.Nodup) (hf : ∀ j ∈ lanes, ∀ e < n, s.tape (j, e) = false)
    (hb : ((sweepHistory lanes (List.range n) packets).filter badPacket).length +
      faults.length < lanes.length)
    (ha : decision (run s (sweepHistory lanes (List.range n) packets))
      lanes (List.range n) faults = true) :
    ∃ pre post j,
      sweepHistory lanes (List.range n) packets =
        pre ++ sweep (List.range n) packets j ++ post ∧
      j ∈ lanes ∧ (∀ i ≤ n, (run s pre).cat i = (run s pre).cat 0) ∧
      (∀ i, (run s (sweepHistory lanes (List.range n) packets)).cat i =
        ((run s pre).cat i ^^ flipParity i (flipLedger post))) := by
  obtain ⟨j, hj, hclean⟩ := exists_clean_lane lanes _ faults hn hb
  obtain ⟨ls, rs, hl⟩ := List.append_of_mem hj
  let es := List.range n
  let pre := sweepHistory ls es packets
  let post := sweepHistory rs es packets
  let mid := sweep es packets j
  have hsplit : sweepHistory lanes es packets = pre ++ mid ++ post := by
    simp [hl, es, pre, post, mid, sweepHistory, List.flatMap_append, List.append_assoc]
  have hbad : ∀ a ∈ mid, badPacket a = false := by
    intro a hm
    cases hb' : badPacket a
    · rfl
    · have hmx : a ∈ sweepHistory lanes es packets := by
        rw [hsplit]
        exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hm)))
      exact (hclean (sweep_copy hm ▸ badPacket_mem_badLanes hmx hb')).elim
  have hjpre : j ∉ ls := by
    rw [hl] at hn
    intro hm
    exact ((List.nodup_append.mp hn).2.2 j hm j (List.mem_cons_self ..)) rfl
  have hjpost : j ∉ rs := by
    rw [hl] at hn
    exact (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).1
  have avoid (ys : List I) (hj' : j ∉ ys) (e : Nat) :
      ∀ a ∈ sweepHistory ys es packets, (j, e) ≠ (a.copy, a.edge) := by
    intro a ha' heq
    obtain ⟨j', hj'', has⟩ := List.mem_flatMap.mp ha'
    have hindex : j = j' := (show j = a.copy from congrArg Prod.fst heq).trans (sweep_copy has)
    exact hj' (hindex.symm ▸ hj'')
  have hbits := List.all_eq_true.mp ha j hj
  rw [report_clean _ _ _ (fun f hm he => hclean (List.mem_append.mpr
    (Or.inr (List.mem_map.mpr ⟨f, hm, he⟩))))] at hbits
  have hedge (e : Nat) (he : e < n) :
      (run s pre).cat e = (run s pre).cat (e + 1) := by
    have hr : e ∈ es := List.mem_range.mpr he
    have ht := List.all_eq_true.mp hbits _ (List.mem_map.mpr ⟨e, hr, rfl⟩)
    change (run s (sweepHistory lanes es packets)).tape (j, e) = true at ht
    rw [hsplit, run_sweep_append, run_sweep_append,
      run_tape_outside _ _ _ (avoid rs hjpost e)] at ht
    have hz : (run s pre).tape (j, e) = false := by
      rw [run_tape_outside _ _ _ (avoid ls hjpre e)]
      exact hf j hj e he
    exact (run_sweep_tape _ es packets j e List.nodup_range hr hz hbad).mp ht
  refine ⟨pre, post, j, hsplit, hj, ?_, ?_⟩
  · intro i hi
    induction i with
    | zero => rfl
    | succ k ih => exact (hedge k (by omega)).symm.trans (ih (by omega))
  · intro i
    change (run s (sweepHistory lanes es packets)).cat i = _
    rw [hsplit, run_sweep_append, run_sweep_append, run_cat_eq_xor,
      run_sweep_cat _ _ hbad]

/-- The selected constant may be either bit. The bound never treats a
global complement as a high-weight cat error. -/
def disagreements (word : Nat → Bool) (n : Nat) (b : Bool) : List Nat :=
  (List.range (n + 1)).filter fun i => word i != b

omit [DecidableEq I] in
theorem disagreements_le_of_suffix (word : Nat → Bool) (n : Nat) (b : Bool)
    (xs : List (Slot I))
    (h : ∀ i ≤ n, word i = (b ^^ flipParity i (flipLedger xs))) :
    (disagreements word n b).length ≤ 2 * controlPacketCount xs := by
  have hn : (disagreements word n b).Nodup := List.nodup_range.filter _
  have sub : disagreements word n b ⊆ flipLedger xs := by
    intro i hi
    have ⟨hr, hne⟩ := List.mem_filter.mp hi
    by_cases hm : i ∈ flipLedger xs
    · exact hm
    · have h' := h i (by have := List.mem_range.mp hr; omega)
      rw [flipParity_eq_false_of_not_mem _ _ hm, Bool.xor_false] at h'
      simp [h'] at hne
  exact Nat.le_trans (hn.length_le_of_subset sub) (flipLedger_length_le xs)

omit [DecidableEq I] in
theorem controlPacketCount_append (xs ys : List (Slot I)) :
    controlPacketCount (xs ++ ys) = controlPacketCount xs + controlPacketCount ys := by
  simp [controlPacketCount, List.filter_append]

/-- Joint budget: if preparation needed at least one fault, at most
one fewer verification packet/lane fault remains than there are sweeps.
If the input is known ideal, there is no need to find a clean sweep. -/
theorem accepted_cat_distance_joint_budget (s : History.State I)
    (lanes : List I) (n preparationFaults : Nat)
    (packets : I → Nat → Nat × SplitX.Wires) (faults : List (Fault I))
    (hn : lanes.Nodup) (hf : ∀ j ∈ lanes, ∀ e < n, s.tape (j, e) = false)
    (hprep : preparationFaults = 0 → ∀ i ≤ n, s.cat i = s.cat 0)
    (hb : preparationFaults +
      ((sweepHistory lanes (List.range n) packets).filter badPacket).length +
      faults.length ≤ lanes.length)
    (ha : decision (run s (sweepHistory lanes (List.range n) packets))
      lanes (List.range n) faults = true) :
    let xs := sweepHistory lanes (List.range n) packets
    ∃ b, (disagreements (run s xs).cat n b).length ≤ 2 * controlPacketCount xs := by
  let xs := sweepHistory lanes (List.range n) packets
  by_cases hz : preparationFaults = 0
  · refine ⟨s.cat 0, disagreements_le_of_suffix _ _ _ xs ?_⟩
    intro i hi
    rw [run_cat_eq_xor, hprep hz i hi]
  · obtain ⟨pre, post, j, hs, _, hconst, hout⟩ :=
      accepted_clean_cut s lanes n packets faults hn hf (by omega) ha
    refine ⟨(run s pre).cat 0, ?_⟩
    have hh := disagreements_le_of_suffix (run s xs).cat n ((run s pre).cat 0) post
      (fun i hi => (hout i).trans (by rw [hconst i hi]))
    change (disagreements (run s xs).cat n ((run s pre).cat 0)).length ≤
      2 * controlPacketCount xs
    have hl : controlPacketCount post ≤ controlPacketCount xs := by
      change controlPacketCount post ≤ controlPacketCount (sweepHistory lanes (List.range n) packets)
      rw [hs, controlPacketCount_append]
      omega
    exact Nat.le_trans hh (by omega)

end FTQCLean.AharonovBenOr.CatLocalCheckCopies.Addressed
