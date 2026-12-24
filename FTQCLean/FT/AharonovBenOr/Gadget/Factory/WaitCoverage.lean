/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.PrivateWireCoverage

/-!
# Waits in resource preparation and selection

Every wait in the preparation of the resources, in the scratch allocation and in the selection has a
position in the schedule.
-/

/-!
## Position-indexed resource preparation waits

A block is live only after its own allocations. The native earlier
blocks are completely allocated, and later blocks have no live wires.
-/

namespace FTQCLean.AharonovBenOr.FactoryResourceCoverage

open PreparedFactory.Schedule (Step NativeSegments nativeSegments nativeSchedule)
open FactoryWireClock
open FactoryResourceClock (resourceOrder seedSites)
open ElementaryReplacement (coordinates)

variable {I : Type} [Fintype I] [DecidableEq I]

variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p

private inductive LocalStep (I : Type) where
  | allocate (i : I)
  | seed (i : I)
  | fill (g : FeedbackGate I p)

open scoped Classical in
private noncomputable def label {d : ℕ} (e : Fin d ↪ I) (b : Fin 5) :
    LocalStep p I → Step I p
  | .allocate i => if i ∈ Set.range e then .initializeSeed b i else .initializeResource b i
  | .seed i => .seedFourier b i
  | .fill g => .fill b g

private noncomputable def localBody {d : ℕ} (e : Fin d ↪ I)
    (gs : List (FeedbackGate I p)) : List (LocalStep p I) :=
  (coordinates I).map .allocate ++ (seedSites e).map .seed ++ gs.map .fill

noncomputable abbrev Fill (p : ℕ) [Fact p.Prime] (α : I → ZMod p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) :=
  ZeroLabelEncoder.schedule e (ZeroLabelEncoder.encode α ha h₀ e)

noncomputable abbrev Wait (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) := FactoryResourceClock.Slot p e (Fill p α ha h₀ e)

def resourceSlice (s : NativeSegments p I) : Slice p (s.steps p) s.resources :=
  ⟨[], s.forward ++ s.preCopyAlloc ++ s.preCopy ++ s.preWorkAlloc ++ s.preArithmetic ++
      s.coupling ++ s.inverse ++ s.finalCopyAlloc ++ s.finalCopy ++ s.finalWorkAlloc ++
      s.finalArithmetic ++ s.scratch ++ s.swap ++ s.delay ++ s.read,
    by simp [NativeSegments.steps, List.append_assoc]⟩

private theorem resource_labels (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) :
    (nativeSegments p α ha h₀ e).resources =
      (AddressedLaneClock.schedule (I := Fin 5) (localBody p e (Fill p α ha h₀ e))).map
        (fun x => label p e x.1 x.2) := by
  rw [AddressedLaneClock.schedule_labels]
  unfold nativeSegments
  simp only [localBody, List.map_append, List.map_map, Function.comp_def, seedSites, label]

private abbrev RStep {d : ℕ} (e : Fin d ↪ I) (gs : List (FeedbackGate I p)) :=
  FactoryResourceClock.Tick p e gs

private noncomputable def index {d : ℕ} {e : Fin d ↪ I} {gs : List (FeedbackGate I p)} :
    RStep p e gs → ℕ
  | .allocate j => j.val
  | .seed j => (coordinates I).length + j.val
  | .fill j => (coordinates I).length + (seedSites e).length + j.val

private noncomputable def action {d : ℕ} {e : Fin d ↪ I} {gs : List (FeedbackGate I p)} :
    RStep p e gs → LocalStep p I
  | .allocate j => .allocate (coordinates I)[j.val]
  | .seed j => .seed (seedSites e)[j.val]
  | .fill j => .fill gs[j.val]

omit [DecidableEq I] [Fact p.Prime] in
private theorem index_lt {d : ℕ} {e : Fin d ↪ I} {gs : List (FeedbackGate I p)}
    (t : RStep p e gs) : index p t < (localBody p e gs).length := by
  cases t <;> simp only [index, localBody, List.length_append, List.length_map] <;>
    have := ‹Fin _›.isLt <;> omega

omit [DecidableEq I] [Fact p.Prime] in
private theorem getElem_localBody {d : ℕ} {e : Fin d ↪ I} {gs : List (FeedbackGate I p)}
    (t : RStep p e gs) :
    (localBody p e gs)[index p t]'(index_lt p t) = action p t := by
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem (index_lt p t)]
  cases t with
  | allocate j =>
    have hj := j.isLt
    simp only [localBody, index, action]
    rw [List.getElem?_append_left (by simp only [List.length_append, List.length_map]; omega),
      List.getElem?_append_left (by simpa only [List.length_map] using hj),
      List.getElem?_map, List.getElem?_eq_getElem hj]
    rfl
  | seed j =>
    have hj := j.isLt
    simp only [localBody, index, action]
    rw [List.getElem?_append_left (by simp [hj]), List.getElem?_append_right (by simp),
      List.length_map, Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_eq_getElem hj]
    rfl
  | fill j =>
    simp only [localBody, index, action]
    rw [List.getElem?_append_right (by simp), List.length_append, List.length_map, List.length_map,
      Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_eq_getElem j.isLt]
    rfl

omit [DecidableEq I] [Fact p.Prime] in
private theorem local_exists {d : ℕ} (e : Fin d ↪ I) (gs : List (FeedbackGate I p))
    (j : Fin (localBody p e gs).length) : ∃ t : RStep p e gs, index p t = j.val := by
  have hj := j.isLt
  simp only [localBody, List.length_append, List.length_map] at hj
  by_cases ha : j.val < (coordinates I).length
  · exact ⟨.allocate ⟨j.val, ha⟩, rfl⟩
  by_cases hs : j.val < (coordinates I).length + (seedSites e).length
  · refine ⟨.seed ⟨j.val - (coordinates I).length, by omega⟩, ?_⟩
    simp only [index]
    omega
  refine ⟨.fill ⟨j.val - ((coordinates I).length + (seedSites e).length), by omega⟩, ?_⟩
  simp only [index]
  omega

abbrev BlockTick := Fin (coordinates (Fin 5)).length

private noncomputable def laneTick {d : ℕ} {e : Fin d ↪ I} {gs : List (FeedbackGate I p)}
    (b : BlockTick) (t : RStep p e gs) :
    AddressedLaneClock.Tick (I := Fin 5) (localBody p e gs) :=
  ⟨b, ⟨index p t, index_lt p t⟩⟩

noncomputable def occurrence (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (b : BlockTick) (t : RStep p e (Fill p α ha h₀ e)) :
    Occurrence p (nativeSchedule p α ha h₀ e) :=
  let k := laneTick p b t
  (resourceSlice p _).at p ⟨k.position _, by
    rw [resource_labels p α ha h₀ e, List.length_map]
    exact k.position_lt _⟩

/-- A resource position transports to a schedule with the same resource
prefix, independently of the final arithmetic gates. -/
noncomputable def occurrenceWithin (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (s : NativeSegments p I)
    (hs : s.resources = (nativeSegments p α ha h₀ e).resources)
    (b : BlockTick) (t : RStep p e (Fill p α ha h₀ e)) : Occurrence p (s.steps p) :=
  let q := laneTick p b t
  (resourceSlice p s).at p ⟨q.position _, by
    rw [hs, resource_labels p α ha h₀ e, List.length_map]
    exact q.position_lt _⟩

/-- Transport preserves both the occurrence number and the addressed label. -/
theorem occurrenceWithin_eq (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (s : NativeSegments p I)
    (hs : s.resources = (nativeSegments p α ha h₀ e).resources)
    (b : BlockTick) (t : RStep p e (Fill p α ha h₀ e)) :
    (occurrenceWithin p α ha h₀ e s hs b t).val = (occurrence p α ha h₀ e b t).val ∧
      operation p (occurrenceWithin p α ha h₀ e s hs b t) =
        operation p (occurrence p α ha h₀ e b t) := by
  constructor
  · simp only [occurrenceWithin, occurrence, Slice.at, resourceSlice]
  · simp only [occurrenceWithin, occurrence, nativeSchedule]
    rw [Slice.operation_at, Slice.operation_at]
    simp only [operation, List.getElem_of_eq hs]

def IsResource (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (t : Occurrence p (nativeSchedule p α ha h₀ e)) : Prop :=
  (resourceSlice p (nativeSegments p α ha h₀ e)).Contains p t

theorem occurrence_exists (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (t : Occurrence p (nativeSchedule p α ha h₀ e))
    (h : IsResource p α ha h₀ e t) : ∃ b j, occurrence p α ha h₀ e b j = t := by
  obtain ⟨k, rfl⟩ := Slice.at_exists p _ t h
  have hn : k.val < (AddressedLaneClock.schedule
      (I := Fin 5) (localBody p e (Fill p α ha h₀ e))).length := by
    simpa only [resource_labels p α ha h₀ e, List.length_map] using k.isLt
  obtain ⟨j, hj⟩ := AddressedLaneClock.exists_tick_at _ ⟨k.val, hn⟩
  obtain ⟨q, hq⟩ := local_exists p e (Fill p α ha h₀ e) j.gate
  refine ⟨j.lane, q, congrArg ((resourceSlice p _).at p) (Fin.ext ?_)⟩
  simp only [laneTick, AddressedLaneClock.Tick.position, hq]
  exact hj

private theorem occurrence_operation (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (b : BlockTick)
    (t : RStep p e (Fill p α ha h₀ e)) :
    operation p (occurrence p α ha h₀ e b t) =
      label p e (coordinates (Fin 5))[b.val] (action p t) := by
  unfold nativeSchedule
  rw [occurrence, Slice.operation_at]
  unfold operation
  rw [List.getElem_of_eq (resource_labels p α ha h₀ e), List.getElem_map]
  rw [(laneTick p b t).getElem_position]
  exact congrArg (label p e (coordinates (Fin 5))[b.val]) (getElem_localBody p t)

/-- The physical label at a seed Fourier tick of a resource block. -/
theorem seed_operation (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (b : BlockTick) (j : Fin (seedSites e).length) :
    operation p (occurrence p α ha h₀ e b (.seed j)) =
      .seedFourier (coordinates (Fin 5))[b.val] (seedSites e)[j.val] :=
  occurrence_operation p α ha h₀ e b (.seed j)

/-- The physical label at one addressed fill gate. -/
theorem fill_operation (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (b : BlockTick) (j : Fin (Fill p α ha h₀ e).length) :
    operation p (occurrence p α ha h₀ e b (.fill j)) =
      .fill (coordinates (Fin 5))[b.val] (Fill p α ha h₀ e)[j.val] :=
  occurrence_operation p α ha h₀ e b (.fill j)

open scoped Classical in
/-- Both seed and nonseed resource allocations are the native birth
of the coordinate named by their tick. -/
theorem allocation_operation (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (b : BlockTick) (j : Fin (coordinates I).length) :
    let k := (coordinates (Fin 5))[b.val]
    let i := (coordinates I)[j.val]
    operation p (occurrence p α ha h₀ e b (.allocate j)) =
      if i ∈ Set.range e then .initializeSeed k i else .initializeResource k i :=
  occurrence_operation p α ha h₀ e b (.allocate j)

private theorem label_birth {d : ℕ} (e : Fin d ↪ I) (b : Fin 5) (u : LocalStep p I) :
    birth p (label p e b u) = match u with
      | .allocate i => some (.word b i)
      | _ => none := by
  cases u with
  | allocate i => by_cases h : i ∈ Set.range e <;> simp [label, birth, h]
  | seed _ | fill _ => rfl

private theorem label_retirement {d : ℕ} (e : Fin d ↪ I) (b : Fin 5) (u : LocalStep p I) :
    retirement p (label p e b u) = none := by
  cases u with
  | allocate i => by_cases h : i ∈ Set.range e <;> simp [label, retirement, h]
  | seed _ | fill _ => rfl

private theorem local_allocated {d : ℕ} (e : Fin d ↪ I) (gs : List (FeedbackGate I p))
    (b : Fin 5) (n : ℕ) :
    allocated p ((localBody p e gs).take n |>.map (label p e b)) =
      (((coordinates I).take n).map (Wire.word b)).toFinset := by
  simp only [localBody, List.take_append, List.length_append, List.length_map, List.map_append]
  simp only [← List.map_take]
  simp only [allocated, List.filterMap_append, List.filterMap_map, List.map_map,
    Function.comp_def, label_birth]
  simp

private theorem all_sites_live (n : ℕ) (hn : (coordinates I).length ≤ n) (i : I) :
    i ∈ FactoryResourceClock.live n := by
  rw [FactoryResourceClock.live, List.take_of_length_le hn]
  simp [coordinates]

omit [Fact p.Prime] in
private theorem full_slot_live {d : ℕ} {e : Fin d ↪ I} {gs : List (FeedbackGate I p)}
    (j : RStep p e gs) (i : I) :
    i ∈ FactoryResourceClock.live (index p j + 1) ↔ (j.cut p).Live p i := by
  cases j with
  | allocate j => rfl
  | seed j =>
    exact iff_true_intro (all_sites_live _ (by simp only [index]; omega) i)
  | fill j =>
    exact iff_true_intro (all_sites_live _ (by simp only [index]; omega) i)

private theorem full_allocated {d : ℕ} (e : Fin d ↪ I) (gs : List (FeedbackGate I p))
    (b : Fin 5) (w : Wire p I) :
    w ∈ allocated p ((localBody p e gs).map (label p e b)) ↔ ∃ i, w = .word b i := by
  have hn : (coordinates I).length ≤ (localBody p e gs).length := by
    simp only [localBody, List.length_append, List.length_map]
    omega
  have he := local_allocated p e gs b (localBody p e gs).length
  rw [List.take_length, List.take_of_length_le hn] at he
  rw [he]
  simp [coordinates, eq_comm]

private theorem earlier_allocated {d : ℕ} (e : Fin d ↪ I) (gs : List (FeedbackGate I p))
    (bs : List (Fin 5)) (w : Wire p I) :
    w ∈ allocated p (bs.flatMap (fun b => (localBody p e gs).map (label p e b))) ↔
      ∃ b ∈ bs, ∃ i, w = .word b i := by
  simp only [mem_allocated, List.mem_flatMap]
  constructor
  · rintro ⟨a, ⟨b, hb, ha⟩, he⟩
    exact ⟨b, hb, (full_allocated p e gs b w).mp ((mem_allocated p).mpr ⟨a, ha, he⟩)⟩
  · rintro ⟨b, hb, hi⟩
    obtain ⟨a, ha, he⟩ := (mem_allocated p).mp ((full_allocated p e gs b w).mpr hi)
    exact ⟨a, ⟨b, hb, ha⟩, he⟩

private theorem resource_live_prefix (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (b : BlockTick)
    (t : RStep p e (Fill p α ha h₀ e)) (after : Bool) (w : Wire p I) :
    let n := (laneTick p b t).position _ + after.toNat
    w ∈ live p ((nativeSegments p α ha h₀ e).resources.take n) ↔
      (∃ a ∈ resourceOrder.take b.val, ∃ i, w = .word a i) ∨
      ∃ i ∈ FactoryResourceClock.live (index p t + after.toNat),
        w = .word (coordinates (Fin 5))[b.val] i := by
  have hr : retired p ((nativeSegments p α ha h₀ e).resources.take
      ((laneTick p b t).position _ + after.toNat)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨a, hm, he⟩ := (mem_retired p).mp hz
    have hm' := List.mem_of_mem_take hm
    rw [resource_labels p α ha h₀ e] at hm'
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hm'
    rw [label_retirement] at he
    cases he
  dsimp only
  rw [live, hr, Finset.sdiff_empty, resource_labels p α ha h₀ e,
    (laneTick p b t).take_position_map _ (label p e) after, allocated_append, Finset.mem_union,
    earlier_allocated, local_allocated]
  simp only [FactoryResourceClock.live, List.mem_toFinset, List.mem_map,
    AddressedLaneClock.Tick.activeLane, laneTick, eq_comm]
  rfl

private theorem touches_iff {d : ℕ} {e : Fin d ↪ I} {gs : List (FeedbackGate I p)}
    (t : RStep p e gs) (b : Fin 5) (i : I) :
    Wire.word b i ∈ ports p (label p e b (action p t)) ↔ t.touches p i := by
  cases t with
  | allocate j =>
    by_cases h : (coordinates I)[j.val] ∈ Set.range e <;>
      simp [action, label, h, ports, FactoryResourceClock.Tick.touches]
  | seed j => simp [action, label, ports, FactoryResourceClock.Tick.touches]
  | fill j => simp [action, label, ports, FactoryResourceClock.Tick.touches]

noncomputable def Wait.block {α : W} {ha : Function.Injective α} {h₀ : ∀ i, α i ≠ 0}
    {d : ℕ} {e : Fin d ↪ I} : Wait p α ha h₀ e → Fin 5
  | .onBlock b .. => b
  | .earlier _ b .. => b

def Wait.tick {α : W} {ha : Function.Injective α} {h₀ : ∀ i, α i ≠ 0} {d : ℕ}
    {e : Fin d ↪ I} : Wait p α ha h₀ e → RStep p e (Fill p α ha h₀ e)
  | .onBlock _ t .. | .earlier _ _ _ t _ => t

def Wait.wire {α : W} {ha : Function.Injective α} {h₀ : ∀ i, α i ≠ 0}
    {d : ℕ} {e : Fin d ↪ I} : Wait p α ha h₀ e → Wire p I
  | .onBlock b _ i .. | .earlier b _ _ _ i => .word b i

noncomputable def blockTick (b : Fin 5) : BlockTick :=
  ⟨resourceOrder.idxOf b, List.idxOf_lt_length_iff.mpr (by simp [resourceOrder])⟩

private theorem blockTick_get (b : BlockTick) :
    blockTick (coordinates (Fin 5))[b.val] = b := by
  apply Fin.ext
  exact (Finset.nodup_toList _).idxOf_getElem b.val b.isLt

/-- Preparation waits affect exactly a disjoint initialized wire of
the current block or a wire of an earlier completed block. -/
theorem wait_at_occurrence (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (t : Occurrence p (nativeSchedule p α ha h₀ e))
    (w : Wire p I) (ht : IsResource p α ha h₀ e t) (hw : IsWait p t w) :
    ∃ z : Wait p α ha h₀ e,
      occurrence p α ha h₀ e (blockTick (z.block p)) (z.tick p) = t ∧ z.wire p = w := by
  obtain ⟨b, j, rfl⟩ := occurrence_exists p α ha h₀ e t ht
  obtain ⟨hl, hn⟩ := hw
  unfold nativeSchedule at hl
  rw [occurrence, Slice.through_at, through] at hl
  simp only [resourceSlice, List.nil_append] at hl
  have h := (resource_live_prefix p α ha h₀ e b j true w).mp hl
  rcases h with ⟨a, ha', i, rfl⟩ | ⟨i, hi, rfl⟩
  · have hlt : resourceOrder.idxOf a < b.val :=
      (List.mem_take_iff_idxOf_lt (by simp [resourceOrder])).mp ha'
    have hactive : resourceOrder.idxOf (coordinates (Fin 5))[b.val] = b.val :=
      congrArg Fin.val (blockTick_get b)
    refine ⟨.earlier a (coordinates (Fin 5))[b.val] (hactive ▸ hlt) j i, ?_, rfl⟩
    simp only [Wait.block, Wait.tick, blockTick_get]
  · rw [occurrence_operation, touches_iff] at hn
    refine ⟨.onBlock (coordinates (Fin 5))[b.val] j i ((full_slot_live p j i).mp hi) hn,
      ?_, rfl⟩
    simp only [Wait.block, Wait.tick, blockTick_get]

/-- A native resource gate touches only live wires, except for its
declared initializer port. -/
theorem ports_live_or_birth (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (t : Occurrence p (nativeSchedule p α ha h₀ e))
    (ht : IsResource p α ha h₀ e t) (w : Wire p I) (hw : w ∈ ports p (operation p t)) :
    w ∈ live p (before p t) ∨ birth p (operation p t) = some w := by
  obtain ⟨b, j, rfl⟩ := occurrence_exists p α ha h₀ e t ht
  rw [occurrence_operation] at hw ⊢
  have hm : ∃ i, w = .word (coordinates (Fin 5))[b.val] i := by
    cases j with
    | allocate j =>
      refine ⟨(coordinates I)[j.val], ?_⟩
      by_cases h : (coordinates I)[j.val] ∈ Set.range e
      · simpa only [action, label, ite_eq_left h, ports, Finset.mem_singleton] using hw
      · simpa only [action, label, ite_eq_right h, ports, Finset.mem_singleton] using hw
    | seed j =>
      exact ⟨(seedSites e)[j.val], Finset.mem_singleton.mp hw⟩
    | fill j =>
      obtain ⟨i, _, he⟩ := Finset.mem_image.mp hw
      exact ⟨i, he.symm⟩
  obtain ⟨i, rfl⟩ := hm
  cases j with
  | allocate j =>
    rw [touches_iff] at hw
    change i = (coordinates I)[j.val] at hw
    rw [hw]
    exact Or.inr (label_birth p e _ (.allocate _))
  | seed j =>
    left
    unfold nativeSchedule
    rw [occurrence, Slice.before_at, before]
    apply (resource_live_prefix p α ha h₀ e b (.seed j) false _).mpr
    exact Or.inr ⟨i, all_sites_live _ (by simp only [index]; omega) i, rfl⟩
  | fill j =>
    left
    unfold nativeSchedule
    rw [occurrence, Slice.before_at, before]
    apply (resource_live_prefix p α ha h₀ e b (.fill j) false _).mpr
    exact Or.inr ⟨i, all_sites_live _ (by simp only [index]; omega) i, rfl⟩

end FTQCLean.AharonovBenOr.FactoryResourceCoverage

/-!
## Native scratch allocation and selection waits
-/

section

open Matrix

namespace FTQCLean.AharonovBenOr.FactorySelectionCoverage

open PreparedFactory
open PreparedFactory.Schedule (Step NativeSegments nativeSegments nativeSchedule)
open FactoryWireClock
open FactoryPrivateWireCoverage (ProgramStage)
open ElementaryReplacement (coordinates)

variable {I : Type} [Fintype I] [DecidableEq I]

variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "DitOp" => Matrix (ZMod p) (ZMod p) ℂ

abbrev ScratchTick (I : Type) [Fintype I] := Fin (coordinates I).length

noncomputable abbrev gates := ElementarySwap.addressedSteps p (coordinates I)

abbrev SelectionTick := Fin (gates (I := I) p).length

def scratchSlice (s : NativeSegments p I) : Slice p (s.steps p) s.scratch :=
  ⟨(ProgramStage.finalPredicate.slice p s).prior ++ s.finalArithmetic,
    s.swap ++ s.delay ++ s.read,
    by simp [ProgramStage.slice, NativeSegments.steps, List.append_assoc]⟩

def selectionSlice (s : NativeSegments p I) : Slice p (s.steps p) s.swap :=
  ⟨(scratchSlice p s).prior ++ s.scratch, s.delay ++ s.read,
    by simp [scratchSlice, ProgramStage.slice, NativeSegments.steps, List.append_assoc]⟩

def IsScratch (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (t : Occurrence p (nativeSchedule p α ha h₀ e)) : Prop :=
  (scratchSlice p (nativeSegments p α ha h₀ e)).Contains p t

def IsSelection (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (t : Occurrence p (nativeSchedule p α ha h₀ e)) : Prop :=
  (selectionSlice p (nativeSegments p α ha h₀ e)).Contains p t

noncomputable def scratchOccurrence (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (j : ScratchTick I) : Occurrence p (nativeSchedule p α ha h₀ e) :=
  (scratchSlice p _).at p ⟨j.val, by simpa only [nativeSegments, List.length_map] using j.isLt⟩

noncomputable def selectionOccurrence (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (j : SelectionTick (I := I) p) :
    Occurrence p (nativeSchedule p α ha h₀ e) :=
  (selectionSlice p _).at p ⟨j.val, by simpa only [nativeSegments, List.length_map] using j.isLt⟩

theorem scratchOccurrence_exists (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (t : Occurrence p (nativeSchedule p α ha h₀ e))
    (h : IsScratch p α ha h₀ e t) : ∃ j, scratchOccurrence p α ha h₀ e j = t := by
  obtain ⟨j, rfl⟩ := Slice.at_exists p _ t h
  exact ⟨⟨j.val, by simpa only [nativeSegments, List.length_map] using j.isLt⟩, rfl⟩

theorem selectionOccurrence_exists (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (t : Occurrence p (nativeSchedule p α ha h₀ e))
    (h : IsSelection p α ha h₀ e t) : ∃ j, selectionOccurrence p α ha h₀ e j = t := by
  obtain ⟨j, rfl⟩ := Slice.at_exists p _ t h
  exact ⟨⟨j.val, by simpa only [nativeSegments, List.length_map] using j.isLt⟩, rfl⟩

theorem scratch_operation (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (j : ScratchTick I) :
    operation p (scratchOccurrence p α ha h₀ e j) = .initializeSwapScratch (coordinates I)[j.val] :=
  (Slice.operation_at p _ _).trans (List.getElem_map ..)

theorem selection_operation (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (j : SelectionTick (I := I) p) :
    operation p (selectionOccurrence p α ha h₀ e j) = .swap (gates p)[j.val] :=
  (Slice.operation_at p _ _).trans (List.getElem_map ..)

private def Ready (n : ℕ) : Wire p I → Prop
  | .scratch i => i ∈ FactoryResourceClock.live n
  | _ => True

private theorem scratch_live_prefix (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (n : ℕ) (w : Wire p I) :
    let s := nativeSegments p α ha h₀ e
    w ∈ live p ((scratchSlice p s).prior ++ s.scratch.take n) ↔ Ready p n w := by
  let s := nativeSegments p α ha h₀ e
  let g := ProgramStage.finalPredicate
  have ha' : w ∈ allocated p (scratchSlice p s).prior ↔ g.Ready p w := by
    simpa only [s, g, scratchSlice, ProgramStage.body, List.take_length] using
      g.allocated_prefix_iff p α ha h₀ e (nativeSegments p α ha h₀ e).finalArithmetic.length w
  have hr : retired p (scratchSlice p s).prior = ∅ := by
    simpa only [s, g, scratchSlice, ProgramStage.body, List.take_length] using
      g.retired_prefix p α ha h₀ e (nativeSegments p α ha h₀ e).finalArithmetic.length
  have hl : s.scratch.take n = ((coordinates I).take n).map Step.initializeSwapScratch := by
    rw [List.map_take]
    rfl
  change w ∈ live p ((scratchSlice p s).prior ++ s.scratch.take n) ↔ _
  rw [live, allocated_append, retired_append, hl, hr]
  have hf : ∀ i : I, birth p (Step.initializeSwapScratch i) = some (.scratch i) := fun _ => rfl
  have hnew : allocated p (((coordinates I).take n).map Step.initializeSwapScratch) =
      (((coordinates I).take n).map Wire.scratch).toFinset := by
    rw [allocated, List.filterMap_map]
    exact congrArg List.toFinset (List.filterMap_eq_map_iff_forall_eq_some.mpr (fun i _ => hf i))
  have hret : retired p (((coordinates I).take n).map Step.initializeSwapScratch) = ∅ := by
    unfold retired
    rw [List.filterMap_map]
    simp [retirement]
  rw [hnew, hret, Finset.union_empty, Finset.sdiff_empty, Finset.mem_union, ha']
  cases w with
  | word _ _ | preliminary _ _ | paired _ _ => simp [g, ProgramStage.Ready, Ready]
  | scratch i =>
    simp only [ProgramStage.Ready, FactoryResourceClock.live, Ready, List.mem_toFinset,
      List.mem_map, Wire.scratch.injEq, exists_eq_right, false_or]

private theorem selection_live_prefix (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (n : ℕ) (w : Wire p I) :
    let s := nativeSegments p α ha h₀ e
    w ∈ live p ((selectionSlice p s).prior ++ s.swap.take n) := by
  let s := nativeSegments p α ha h₀ e
  have hm (g : Step I p) (hg : g ∈ s.swap) : ∃ k, g = Step.swap k := by
    obtain ⟨k, _, he⟩ := List.mem_map.mp hg
    exact ⟨k, he.symm⟩
  change w ∈ live p ((selectionSlice p s).prior ++ s.swap.take n)
  rw [live_append_quiet p _ _ _ (fun g hg => by obtain ⟨_, rfl⟩ := hm g hg; rfl)
    (fun g hg => by obtain ⟨_, rfl⟩ := hm g hg; rfl)]
  have hs := (scratch_live_prefix p α ha h₀ e s.scratch.length w).mpr
  simp only [s, List.take_length] at hs
  apply hs
  cases w with
  | word _ _ | preliminary _ _ | paired _ _ => trivial
  | scratch i =>
    change i ∈ FactoryResourceClock.live
      ((coordinates I).map (Step.initializeSwapScratch (p := p))).length
    rw [List.length_map, FactoryResourceClock.live, List.take_length]
    simp [ElementaryReplacement.coordinates]

def recordWire : FactorySelectionLifetime.Wire p I → Wire p I
  | .probe i => pairedSource p i
  | .workspace j s => .paired j s.val
  | .earlyRecord (.fourth i) => .word 3 i
  | .earlyRecord (.preliminary j s) => .preliminary j s

omit [DecidableEq I] in
private theorem wire_partition (w : Wire p I) :
    (∃ s, selectionPort p s = w) ∨ ∃ r, recordWire p r = w := by
  cases w with
  | word b i =>
    fin_cases b
    · exact .inl ⟨(i, some .data), rfl⟩
    · exact .inr ⟨.probe (false, i), rfl⟩
    · exact .inr ⟨.probe (true, i), rfl⟩
    · exact .inr ⟨.earlyRecord (.fourth i), rfl⟩
    · exact .inl ⟨(i, some .target), rfl⟩
  | preliminary j s => exact .inr ⟨.earlyRecord (.preliminary j s), rfl⟩
  | paired j s =>
    by_cases he : s = PrivateRejectionFlags.flagSite p
    · subst s
      exact .inl ⟨(j, some .reject), rfl⟩
    · exact .inr ⟨.workspace j ⟨s, he⟩, rfl⟩
  | scratch i => exact .inl ⟨(i, none), rfl⟩

def scratchTick : FactoryScratchClock.Wait p I → ScratchTick I
  | .selectionPort s => s.tick
  | .record j _ => j

def scratchWire : FactoryScratchClock.Wait p I → Wire p I
  | .selectionPort s => selectionPort p s.site
  | .record _ w => recordWire p w

theorem scratch_wait (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (t : Occurrence p (nativeSchedule p α ha h₀ e))
    (w : Wire p I) (ht : IsScratch p α ha h₀ e t) (hw : IsWait p t w) :
    ∃ z : FactoryScratchClock.Wait p I,
      scratchOccurrence p α ha h₀ e (scratchTick p z) = t ∧ scratchWire p z = w := by
  obtain ⟨j, rfl⟩ := scratchOccurrence_exists p α ha h₀ e t ht
  obtain ⟨hl, hd⟩ := hw
  unfold nativeSchedule at hl
  rw [scratchOccurrence, Slice.through_at, through] at hl
  have hs := (scratch_live_prefix p α ha h₀ e (j.val + 1) w).mp hl
  rw [scratch_operation, ports, Finset.mem_singleton] at hd
  rcases wire_partition p w with ⟨⟨i, s⟩, rfl⟩ | ⟨r, rfl⟩
  · have hp : FactoryScratchClock.Present j.val (i, s) := by
      cases s with
      | some _ => trivial
      | none =>
        exact ((FactoryScratchClock.admissible_iff j (i, none)).mp
          ⟨hs, fun he => hd (congrArg (selectionPort p) he)⟩)
    exact ⟨.selectionPort ⟨j, (i, s), hp⟩, rfl, rfl⟩
  · exact ⟨.record j r, rfl, rfl⟩

/-- Selection has an addressed swap idle or a disjoint retained
record at every live nonport. -/
inductive SelectionWait (I : Type) [Fintype I] [DecidableEq I] where
  | addressed (z : FactoryClockedIdle.SwapSlot p I)
  | record (j : SelectionTick (I := I) p) (w : FactorySelectionLifetime.Wire p I)

def SelectionWait.tick : SelectionWait p I → SelectionTick (I := I) p
  | .addressed z => z.tick
  | .record j _ => j

def SelectionWait.wire : SelectionWait p I → Wire p I
  | .addressed z => selectionPort p z.wire
  | .record _ w => recordWire p w

theorem selection_wait (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (t : Occurrence p (nativeSchedule p α ha h₀ e))
    (w : Wire p I) (ht : IsSelection p α ha h₀ e t) (hw : IsWait p t w) :
    ∃ z : SelectionWait p I, selectionOccurrence p α ha h₀ e (z.tick p) = t ∧ z.wire p = w := by
  obtain ⟨j, rfl⟩ := selectionOccurrence_exists p α ha h₀ e t ht
  have hd := hw.2
  rw [selection_operation, ports] at hd
  rcases wire_partition p w with ⟨s, rfl⟩ | ⟨r, rfl⟩
  · have hs : s ∈ AddressedIdle.idleSites Finset.univ (gates p)[j.val] := by
      simp only [AddressedIdle.idleSites, Finset.mem_sdiff, Finset.mem_univ, true_and]
      exact fun h => hd (Finset.mem_image.mpr ⟨s, h, rfl⟩)
    exact ⟨.addressed ⟨j, s, hs⟩, rfl, rfl⟩
  · exact ⟨.record j r, rfl, rfl⟩

theorem selection_ports_live (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (t : Occurrence p (nativeSchedule p α ha h₀ e))
    (ht : IsSelection p α ha h₀ e t) : ports p (operation p t) ⊆ live p (before p t) := by
  obtain ⟨j, rfl⟩ := selectionOccurrence_exists p α ha h₀ e t ht
  intro w _
  unfold nativeSchedule
  rw [selectionOccurrence, Slice.before_at, before]
  exact selection_live_prefix p α ha h₀ e j.val w

/-- Every allocated physical address remains live at the end of
selection, before any paired flag is measured. -/
theorem selection_end_live (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (w : Wire p I) :
    let s := nativeSegments p α ha h₀ e
    w ∈ live p ((selectionSlice p s).prior ++ s.swap) := by
  simpa only [List.take_length] using
    selection_live_prefix p α ha h₀ e (nativeSegments p α ha h₀ e).swap.length w

theorem scratch_ports_are_birth (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (t : Occurrence p (nativeSchedule p α ha h₀ e))
    (ht : IsScratch p α ha h₀ e t) (w : Wire p I) (hw : w ∈ ports p (operation p t)) :
    birth p (operation p t) = some w := by
  obtain ⟨j, rfl⟩ := scratchOccurrence_exists p α ha h₀ e t ht
  rw [scratch_operation, ports, Finset.mem_singleton] at hw
  rw [scratch_operation, hw]
  rfl

variable {R : Type} [Fintype R] [DecidableEq R]

local instance : Fintype (TailReference R I p) := inferInstance
local instance : Fintype (PairedReplacement.Live (TailReference R I p) I p) := inferInstance
local instance : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance : Fintype (PairedReplacement.Output (TailReference R I p) I p) := inferInstance
local instance : Fintype (TailOutput R I p) := inferInstance

/-- The active and retained-record branches share the original
physical selection and the original flag readout. -/
noncomputable def SelectionWait.branch (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (z : SelectionWait p I)
    (K : DitOp) (f : W) : Matrix (TailOutput R I p) R ℂ :=
  match z with
  | .addressed s =>
    (FactoryTailChronology.IdleLocation.selection s).factoryBranch p α ha h₀ e K f
  | .record j s => FactorySelectionLifetime.factoryBranch p α ha h₀ e (.selection j) s K f

theorem SelectionWait.resolve [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (z : SelectionWait p I) (K : DitOp) :
    ∃ r : LocatedFault p α ha h₀ e ⊕ FactorySelectionLifetime.Wire p I, ∀ f : W,
      z.branch (R := R) p α ha h₀ e K f =
        match r with
        | .inl loc => loc.branch p f
        | .inr w => FactoryClockedIdle.heldOutputOp (R := R) p (w.op p K) *
            nativeFactoryBranch p R α ha h₀ e 0 f := by
  cases z with
  | addressed s =>
    obtain ⟨r, hr⟩ := (FactoryTailChronology.IdleLocation.selection s).factoryBranch_resolve
      (R := R) p α ha h₀ e K
    exact ⟨.inl (.finalTail (.swap r)), hr⟩
  | record j s =>
    exact ⟨.inr s,
      FactorySelectionLifetime.factoryBranch_terminal (R := R) p α ha h₀ e (.selection j) s K⟩

end FTQCLean.AharonovBenOr.FactorySelectionCoverage

end
