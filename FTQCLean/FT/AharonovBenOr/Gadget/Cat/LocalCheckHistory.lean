import FTQCLean.FT.AharonovBenOr.Gadget.Cat.LocalCheckCopies

/-!
# Shared cat history with copy-addressed comparison records

Each event occurs once in chronological order. A cat shift can affect many
later copies, whereas a scratch shift touches only its assigned address.
Stable comparisons certify equality of untouched endpoints; no claim is
made here about Pauli phases or faults inside the comparison/AND gates.
-/

namespace FTQCLean.AharonovBenOr.CatLocalCheckCopies
namespace History

variable {I : Type} [DecidableEq I]

/-- Comparison copy and left edge, or an imposed cat/scratch bit shift. -/
inductive Event (I : Type) where
  | sample (copy : I) (edge : Nat)
  | catX (site : Nat)
  | scratchX (copy : I) (edge : Nat)

structure State (I : Type) where
  cat : Nat → Bool
  tape : I × Nat → Bool

def step (s : State I) : Event I → State I
  | .sample j e =>
    { s with tape := fun a => if a = (j, e) then
          compareTarget (s.cat e) (s.cat (e + 1)) (s.tape a) else s.tape a }
  | .catX k => { s with cat := fun i => if i = k then !s.cat i else s.cat i }
  | .scratchX j e =>
    { s with tape := fun a => if a = (j, e) then !s.tape a else s.tape a }

def run (s : State I) (events : List (Event I)) : State I :=
  events.foldl step s

def Event.avoidsCat (i : Nat) : Event I → Prop
  | .catX k => i ≠ k
  | _ => True

def Event.avoidsTape (a : I × Nat) : Event I → Prop
  | .sample j e | .scratchX j e => a ≠ (j, e)
  | _ => True

theorem run_append (s : State I) (pre post : List (Event I)) :
    run s (pre ++ post) = run (run s pre) post := by
  simp [run, List.foldl_append]

theorem step_cat_of_avoids (s : State I) (ev : Event I) (i : Nat)
    (h : ev.avoidsCat i) : (step s ev).cat i = s.cat i := by
  cases ev <;> simp_all [step, Event.avoidsCat]

theorem step_tape_of_avoids (s : State I) (ev : Event I) (a : I × Nat)
    (h : ev.avoidsTape a) : (step s ev).tape a = s.tape a := by
  cases ev <;> simp_all [step, Event.avoidsTape]

theorem run_cat_of_avoids (s : State I) (events : List (Event I)) (i : Nat)
    (h : ∀ ev ∈ events, ev.avoidsCat i) : (run s events).cat i = s.cat i := by
  induction events generalizing s with
  | nil => rfl
  | cons ev tail ih =>
    change (run (step s ev) tail).cat i = s.cat i
    rw [ih _ (fun ev' he => h ev' (List.mem_cons_of_mem _ he))]
    exact step_cat_of_avoids s ev i (h ev (List.mem_cons_self ..))

theorem run_tape_of_avoids (s : State I) (events : List (Event I)) (a : I × Nat)
    (h : ∀ ev ∈ events, ev.avoidsTape a) : (run s events).tape a = s.tape a := by
  induction events generalizing s with
  | nil => rfl
  | cons ev tail ih =>
    change (run (step s ev) tail).tape a = s.tape a
    rw [ih _ (fun ev' he => h ev' (List.mem_cons_of_mem _ he))]
    exact step_tape_of_avoids s ev a (h ev (List.mem_cons_self ..))

/-- The selected tape cell reports the two cat bits at the instant of
sampling, even with arbitrarily many other samples and shifts. -/
theorem run_sample (s : State I) (pre post : List (Event I)) (j : I) (e : Nat)
    (hp : ∀ ev ∈ pre, ev.avoidsTape (j, e))
    (hq : ∀ ev ∈ post, ev.avoidsTape (j, e)) :
    (run s (pre ++ .sample j e :: post)).tape (j, e) =
      compareTarget ((run s pre).cat e) ((run s pre).cat (e + 1)) (s.tape (j, e)) := by
  rw [run_append]
  change (run (step (run s pre) (.sample j e)) post).tape (j, e) = _
  rw [run_tape_of_avoids _ _ _ hq]
  simp [step, run_tape_of_avoids _ _ _ hp]

/-- One undisturbed tape cell sampled once, certifying endpoint equality. -/
def StableSample (events : List (Event I)) (j : I) (e : Nat) : Prop :=
  ∃ pre post, events = pre ++ .sample j e :: post ∧
    (∀ ev ∈ pre, ev.avoidsTape (j, e)) ∧
    (∀ ev ∈ post, ev.avoidsTape (j, e)) ∧
    (∀ ev ∈ events, ev.avoidsCat e) ∧ (∀ ev ∈ events, ev.avoidsCat (e + 1))

theorem stableSample_final_eq_iff (s : State I) (events : List (Event I)) (j : I) (e : Nat)
    (h : StableSample events j e) (hzero : s.tape (j, e) = false) :
    (run s events).tape (j, e) = true ↔ (run s events).cat e = (run s events).cat (e + 1) := by
  obtain ⟨pre, post, hsplit, hp, hq, hl, hr⟩ := h
  have hpre (i : Nat) (hi : ∀ ev ∈ events, ev.avoidsCat i) :
      ∀ ev ∈ pre, ev.avoidsCat i := by
    intro ev hev
    exact hi ev (hsplit ▸ List.mem_append_left _ hev)
  have hc := run_sample s pre post j e hp hq
  rw [run_cat_of_avoids _ _ _ (hpre e hl), run_cat_of_avoids _ _ _ (hpre (e + 1) hr),
    hzero, compareTarget_eq] at hc
  rw [run_cat_of_avoids _ _ _ hl, run_cat_of_avoids _ _ _ hr, hsplit, hc]
  simp

/-- Different clean copies may certify different edges. To infer equality
across a chain interval one needs one stable accepted sample per edge,
not one wholly untouched copy and not a separate cat per copy. -/
theorem final_cat_eq_on_interval (s : State I) (events : List (Event I))
    (lo hi : Nat) (hle : lo ≤ hi)
    (h : ∀ e, lo ≤ e → e < hi → ∃ j, StableSample events j e ∧
      s.tape (j, e) = false ∧ (run s events).tape (j, e) = true) :
    (run s events).cat lo = (run s events).cat hi := by
  induction hi with
  | zero =>
    have heq : lo = 0 := by omega
    rw [heq]
  | succ k ih =>
    by_cases hk : lo ≤ k
    · obtain ⟨j, hj, hz, ha⟩ := h k hk (by omega)
      exact (ih hk (fun e he he' => h e he (by omega))).trans
        ((stableSample_final_eq_iff s events j k hj hz).mp ha)
    · have heq : lo = k + 1 := by omega
      rw [heq]

end History
end FTQCLean.AharonovBenOr.CatLocalCheckCopies
