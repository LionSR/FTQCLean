/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.RepeatedTargets
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The prepared input invariant and private enable bits

A seed and a serial CNOT fanout precede all the comparisons on the same
register. The two branches of the Hadamard carry separate basis labels.
At most one fault in the entire apparatus suffices for the support
implication below, including a faulty fanout control which persists.
-/

namespace FTQCLean.AharonovBenOr.CatLocalCheckCopies.Paper

open SplitX

variable {n m : ℕ}

open Finset

abbrev Fan (n : ℕ) := Fin n × Bool

/-- At each target, allocate a blank, apply CNOT with the current
control, then apply the packet on the two ports. -/
def fanStep (d : Fan n → Wires) (s : Bool × (Fin n → Bool)) (i : Fin n) :=
  (s.1 ^^ (d (i, true)).left, fun j =>
    if j = i then ((d (i, false)).right ^^ s.1 ^^ (d (i, true)).right) else s.2 j)

def fan (d : Fan n → Wires) (b : Bool) : Bool × (Fin n → Bool) :=
  (List.finRange n).foldl (fanStep d) (b, fun _ => false)

theorem fan_quiet {d : Fan n → Wires} (b : Bool) (h : ∀ a, d a = zero) :
    fan d b = (b, fun _ => b) := by
  have aux (l : List (Fin n)) (x : Fin n → Bool) :
      l.foldl (fanStep d) (b, x) = (b, fun j => if j ∈ l then b else x j) := by
    induction l generalizing x with
    | nil => simp
    | cons i l ih =>
      simp only [List.foldl_cons, fanStep, h, zero, Bool.xor_false, Bool.false_xor, ih]
      congr 1
      funext j
      by_cases hj : j = i <;> simp [hj]
  simp [fan, aux]

abbrev Prep (n : ℕ) := Unit ⊕ Fan n
abbrev Copies (n : ℕ) := Fin 3 × Fan (n + 1)
abbrev Ballot (n : ℕ) := Site n × Fin 4
abbrev Voting (n : ℕ) := Copies n ⊕ Ballot n

/-- One physical fault alphabet. The last two stages are optional
extra error containment before the data couplings. -/
abbrev Gate (n m : ℕ) := Prep n ⊕ Test n m ⊕ Voting n ⊕ Site n
set_option synthInstance.maxSize 512 in
instance gateDecEq : DecidableEq (Gate n m) := inferInstance

set_option synthInstance.maxSize 512 in
instance gateFintype : Fintype (Gate n m) := inferInstance

abbrev Device (n m : ℕ) := Gate n m → Wires

/-- The basis label b follows the seed Hadamard. An X fault on that
output changes the label seen by the first CNOT. -/
def prepare (d : Device n m) (b : Bool) : Site n → Bool :=
  let v := fan (fun a => d (.inl (.inr a))) (b ^^ (d (.inl (.inl ()))).left)
  Fin.cases v.1 v.2

theorem prepare_quiet {d : Device n m} (b : Bool) (h : ∀ a, d (.inl a) = zero) :
    prepare d b = fun _ => b := by
  unfold prepare
  rw [fan_quiet _ (fun a => h (.inr a)), h]
  funext i
  refine Fin.cases ?_ (fun _ => ?_) i <;> simp [zero]

def tests (d : Device n m) : Hardware n m :=
  fun a => d (.inr (.inl a))

def cat (d : Device n m) (b : Bool) := (scan (tests d) (prepare d b)).cat
def raw (d : Device n m) (b : Bool) := flag (tests d) (prepare d b)

theorem raw_quiet {d : Device n m} (b : Bool) (j : Fin m)
    (hp : ∀ a, d (.inl a) = zero) (ht : ∀ a, tests d a = zero) :
    raw d b j = true :=
  (quiet_flag _ _ ht).mpr (by rw [prepare_quiet b hp]; intro; rfl)

theorem cat_quiet {d : Device n m} (b : Bool)
    (hp : ∀ a, d (.inl a) = zero) (ht : ∀ a, tests d a = zero) :
    cat d b = fun _ => b :=
  (quiet_scan _ ht).1.trans (prepare_quiet b hp)

/-- Influence on the surviving cat controls after preparation. One
faulty Toffoli can affect both endpoints at once. -/
def incident : Gate n m → Finset (Site n)
  | .inr (.inl (.inr (c, _))) => {c.2.castSucc, c.2.succ}
  | _ => ∅

def touched (F : Finset (Gate n m)) : Finset (Site n) := F.biUnion incident

theorem touched_card (F : Finset (Gate n m)) : (touched F).card ≤ F.card * 2 := by
  calc
    _ ≤ ∑ a ∈ F, (incident a).card := card_biUnion_le
    _ ≤ ∑ _ ∈ F, 2 := by
      refine sum_le_sum (fun a _ => ?_)
      rcases a with a | ((j | ⟨c, pin⟩) | a)
      · simp [incident]
      · simp [incident]
      · exact le_trans (card_insert_le _ _) (by simp)
      · simp [incident]
    _ = _ := by simp

theorem cat_untouched (F : Finset (Gate n m)) (p : Device n m) (b : Bool)
    (i : Site n) (hi : i ∉ touched F) :
    cat (packet F p) b i = prepare (packet F p) b i := by
  refine scan_outside _ _ (fun c h a => ?_)
  have ha : (Sum.inr (.inl (.inr (c, a))) : Gate n m) ∉ F := by
    intro hm
    exact hi (mem_biUnion.mpr ⟨_, hm, by simpa [incident] using h⟩)
  simp [tests, packet, ha]

/-- Every enabled lane sees a common value away from the charged sites.
There is no premise that the controls are already constant, and no
conclusion that all private flags agree. -/
theorem enabled_support (F : Finset (Gate n m)) (p : Device n m) (b : Bool)
    (hF : F.card ≤ 1) :
    ∃ z, ∀ j, raw (packet F p) b j = true →
      ∀ i ∉ touched F, cat (packet F p) b i = z := by
  by_cases hp : ∀ a : Prep n, Sum.inl a ∉ F
  · have hq : ∀ a, packet F p (.inl a) = zero := fun a => by simp [packet, hp a]
    refine ⟨b, fun _ _ i hi => ?_⟩
    rw [cat_untouched _ _ _ i hi, prepare_quiet _ hq]
  · obtain ⟨a, ha⟩ := not_forall.mp hp
    have hm := Classical.not_not.mp ha
    have ht (x : Test n m) : tests (packet F p) x = zero := by
      have hx : Sum.inr (.inl x) ∉ F := by
        intro h
        cases card_le_one_iff.mp hF hm h
      simp [tests, packet, hx]
    refine ⟨prepare (packet F p) b 0, fun j hj i hi => ?_⟩
    rw [cat_untouched _ _ _ i hi]
    exact (quiet_flag _ j ht).mp hj i

end FTQCLean.AharonovBenOr.CatLocalCheckCopies.Paper
