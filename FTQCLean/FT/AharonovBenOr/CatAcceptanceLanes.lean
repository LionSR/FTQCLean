import FTQCLean.FT.AharonovBenOr.Gadget.Cat.Comparators

/-! A basis-level acceptance circuit for read-only check records. A lane has
fresh prefix targets and a separate output flag. Addressed X faults affect
only one lane in this model; common readout and output faults are not covered. -/

namespace FTQCLean.AharonovBenOr.CatAcceptanceLanes

/-- Each slot allocates a fresh prefix target. Its two controls are the last
prefix and the next check bit. The admitted fault is a post-Toffoli target X. -/
def samplePrefixes (seed : Bool) : List (Bool × Bool) → List Bool
  | [] => []
  | (bit, flip) :: slots =>
    let next := Bool.xor (CatLocalCheckCopies.toffoliTarget seed bit false) flip
    next :: samplePrefixes next slots

def finalPrefix (seed : Bool) : List (Bool × Bool) → Bool
  | [] => seed
  | (bit, flip) :: slots =>
    finalPrefix (Bool.xor (CatLocalCheckCopies.toffoliTarget seed bit false) flip) slots

theorem finalPrefix_append (seed : Bool) (xs ys : List (Bool × Bool)) :
    finalPrefix seed (xs ++ ys) = finalPrefix (finalPrefix seed xs) ys := by
  induction xs generalizing seed with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨bit, flip⟩ := x
    exact ih _

theorem samplePrefixes_append (seed : Bool) (xs ys : List (Bool × Bool)) :
    samplePrefixes seed (xs ++ ys) = samplePrefixes seed xs ++ samplePrefixes (finalPrefix seed xs) ys := by
  induction xs generalizing seed with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨bit, flip⟩ := x
    simp only [List.cons_append, samplePrefixes, finalPrefix, List.cons.injEq, true_and]
    exact ih _

theorem finalPrefix_clean (seed : Bool) (bits : List Bool) :
    finalPrefix seed (bits.map (fun b => (b, false))) = (seed && bits.all id) := by
  induction bits generalizing seed with
  | nil => cases seed <;> rfl
  | cons b bits ih =>
    simp [finalPrefix, CatLocalCheckCopies.toffoliTarget, ih, Bool.and_assoc]

/-- The suffix after a single faulty target either propagates or erases its
difference. Earlier scratch may still retain that difference. -/
theorem single_flip_final_ne_iff (seed bit : Bool) (before after : List Bool) :
    finalPrefix seed ((before.map (fun b => (b, false))) ++
      (bit, true) :: after.map (fun b => (b, false))) ≠
    finalPrefix seed ((before.map (fun b => (b, false))) ++
      (bit, false) :: after.map (fun b => (b, false))) ↔
      after.all id = true := by
  simp only [finalPrefix_append, finalPrefix_clean]
  rw [finalPrefix, finalPrefix, finalPrefix_clean, finalPrefix_clean]
  generalize (seed && before.all id) = c
  generalize after.all id = a
  cases a <;> cases bit <;> cases c <;> decide

/-- Faults in this ledger are **target** X insertions after the corresponding
prefix gate, or after the final copy. They neither change input records nor
fan out between lanes. -/
structure Fault (I : Type) where
  lane : I
  location : Option Nat

variable {I : Type} [DecidableEq I]

def parity (faults : List (Fault I)) (lane : I) (location : Option Nat) : Bool :=
  (faults.filter (fun f => decide (f.lane = lane ∧ f.location = location))).length % 2 == 1

theorem parity_eq_false_of_absent (faults : List (Fault I)) (lane : I)
    (location : Option Nat) (h : ∀ f ∈ faults, f.lane ≠ lane) :
    parity faults lane location = false := by
  have hn : faults.filter (fun f => decide (f.lane = lane ∧ f.location = location)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro f hf
    simp [h f hf]
  unfold parity
  rw [hn]
  rfl

def records (faults : List (Fault I)) (lane : I) (offset : Nat) :
    List Bool → List (Bool × Bool)
  | [] => []
  | b :: bs => (b, parity faults lane (some offset)) ::
      records faults lane (offset + 1) bs

theorem records_clean (faults : List (Fault I)) (lane : I)
    (offset : Nat) (bits : List Bool) (h : ∀ f ∈ faults, f.lane ≠ lane) :
    records faults lane offset bits = bits.map (fun b => (b, false)) := by
  induction bits generalizing offset with
  | nil => rfl
  | cons b bs ih =>
    simp [records, parity_eq_false_of_absent faults lane _ h, ih]

/-- A fresh output is copied by a CNOT from the last prefix (the seed when
there are no checks). Optional location none is a separate post-copy X. -/
def report (faults : List (Fault I)) (lane : I) (bits : List Bool) : Bool :=
  Bool.xor (finalPrefix true (records faults lane 0 bits)) (parity faults lane none)

theorem report_clean (faults : List (Fault I)) (lane : I) (bits : List Bool)
    (h : ∀ f ∈ faults, f.lane ≠ lane) :
    report faults lane bits = bits.all id := by
  simp [report, records_clean faults lane 0 bits h, finalPrefix_clean,
    parity_eq_false_of_absent faults lane none h]

theorem faulted_lane_of_report_ne (faults : List (Fault I)) (lane : I) (bits : List Bool)
    (h : report faults lane bits ≠ bits.all id) : lane ∈ faults.map Fault.lane := by
  by_cases hm : lane ∈ faults.map Fault.lane
  · exact hm
  · exfalso
    apply h
    apply report_clean
    intro f hf he
    exact hm (List.mem_map.mpr ⟨f, hf, he⟩)

/-- The checked lane list must be duplicate-free. Unanimity provides
one-sided protection; a single spurious rejecting lane can still reject. -/
def unanimous (faults : List (Fault I)) (lanes : List I) (bits : List Bool) : Bool :=
  lanes.all (fun lane => report faults lane bits)

theorem touched_all_of_false_accept (faults : List (Fault I)) (lanes : List I)
    (bits : List Bool) (hpass : unanimous faults lanes bits = true)
    (hideal : bits.all id = false) :
    ∀ lane ∈ lanes, lane ∈ faults.map Fault.lane := by
  intro lane hl
  have hr := List.all_eq_true.mp hpass lane hl
  exact faulted_lane_of_report_ne faults lane bits (by rw [hr, hideal]; decide)

theorem reject_of_budget (faults : List (Fault I)) (lanes : List I)
    (bits : List Bool) (hn : lanes.Nodup) (hb : faults.length < lanes.length)
    (hideal : bits.all id = false) :
    unanimous faults lanes bits = false := by
  cases h : unanimous faults lanes bits with
  | false => rfl
  | true =>
    have hlen := hn.length_le_of_subset (touched_all_of_false_accept faults lanes bits h hideal)
    simp only [List.length_map] at hlen
    omega

/-- Consume the reported bit as a selector, not as a quantum measurement of
the data: on a rejecting basis branch the reserve value is delivered. -/
def deliver {A : Type} (decision : Bool) (compared reserve : A) : A :=
  if decision then compared else reserve

theorem deliver_reserve_of_budget {A : Type} (faults : List (Fault I)) (lanes : List I)
    (bits : List Bool) (compared reserve : A) (hn : lanes.Nodup)
    (hb : faults.length < lanes.length) (hideal : bits.all id = false) :
    deliver (unanimous faults lanes bits) compared reserve = reserve := by
  rw [reject_of_budget faults lanes bits hn hb hideal]
  rfl

end FTQCLean.AharonovBenOr.CatAcceptanceLanes
