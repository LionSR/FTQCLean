/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MFGeneral.MeasProg
import FTQCLean.FT.MFGeneral.StabRounds
/-!
# Runs of composite programs with measurements (Sections 10.2 and 15.3.1)

The gadgets of Chapters 10 to 13 of Gottesman are sequences of smaller programs whose locations
depend on the outcomes of the earlier ones. This file splits the runs of such sequences.

## Main definitions and statements

* `MRun.append_inv`: a run of two programs is a run of the first followed by one of the second.
* `MRun.agree`: a run changes the outcomes of its own locations only.
* `forE P ks l`, `valE P v ks l`: the programs `P k` for the `k` of a list, and their outcomes.
* `rds R n N l`, `hist`: `N` rounds of the program `R`, and their outcomes; `rounds_of_run`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 10.2, 12.2.3 and 15.3.1.
-/

open Finset Matrix

namespace HilbertMB

variable {A Bc C : Type} [Fintype A] [DecidableEq A] [DecidableEq C] {p : A → C} {θ : Bc → F2}

/-- A step changes the outcome of its own location only. -/
theorem MStep.agree {l : ℕ} {k : MLoc A Bc} {s : ℕ} {r r' : ℕ → F2}
    {B : Matrix (A → F2) (A → F2) ℂ} (h : MStep p θ l k s r r' B) {i : ℕ} (hi : i ≠ l) :
    r' i = r i := by
  have h1 : ∀ b, Function.update r l b i = r i := fun b => Function.update_of_ne hi _ _
  cases h with
  | ok h =>
    cases k <;> simp only [MLoc.Ideal] at h
    case meas a =>
      obtain ⟨b, rfl, -⟩ := h
      exact h1 b
    all_goals rw [h.1]
  | fault _ hr =>
    rcases hr with rfl | ⟨-, b, rfl⟩
    · rfl
    · exact h1 b

/-- **A run changes the outcomes of its own locations only.** -/
theorem MRun.agree {l : ℕ} {P : List (MLoc A Bc)} {s : ℕ} {r r' : ℕ → F2}
    {M : Matrix (A → F2) (A → F2) ℂ} (h : MRun p θ l P s r r' M) {i : ℕ}
    (hi : i < l ∨ l + P.length ≤ i) : r' i = r i := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    rw [List.length_cons] at hi
    rw [ih (by omega), h.agree (by omega)]

/-- **A run of two programs.** -/
theorem MRun.append_inv {P Q : List (MLoc A Bc)} {l s : ℕ} {r r' : ℕ → F2}
    {M : Matrix (A → F2) (A → F2) ℂ} (h : MRun p θ l (P ++ Q) s r r' M) :
    ∃ s₁ s₂ r₁ M₁ M₂, MRun p θ l P s₁ r r₁ M₁ ∧ MRun p θ (l + P.length) Q s₂ r₁ r' M₂ ∧
      s = s₁ + s₂ ∧ M = M₂ * M₁ := by
  induction P generalizing l s r M with
  | nil => exact ⟨0, s, r, 1, M, .nil l r, h, (Nat.zero_add _).symm, (Matrix.mul_one _).symm⟩
  | cons k P ih =>
    rw [List.cons_append] at h
    cases h with
    | @cons _ _ _ s₁ s₂ _ r₁ _ B₁ B₂ h hr =>
      obtain ⟨u₁, u₂, r₂, M₁, M₂, h1, h2, rfl, rfl⟩ := ih hr
      refine ⟨s₁ + u₁, u₂, r₂, M₁ * B₁, M₂, .cons h h1, ?_, (add_assoc _ _ _).symm,
        Matrix.mul_assoc _ _ _⟩
      rwa [List.length_cons, add_comm P.length 1, ← add_assoc]

/-- A run of one location. -/
theorem MRun.single_inv {k : MLoc A Bc} {l s : ℕ} {r r' : ℕ → F2}
    {M : Matrix (A → F2) (A → F2) ℂ} (h : MRun p θ l [k] s r r' M) : MStep p θ l k s r r' M := by
  cases h with
  | cons h hr =>
    cases hr
    rwa [Matrix.one_mul]

/-- A run of a location followed by a program. -/
theorem MRun.cons_inv {k : MLoc A Bc} {P : List (MLoc A Bc)} {l s : ℕ} {r r' : ℕ → F2}
    {M : Matrix (A → F2) (A → F2) ℂ} (h : MRun p θ l (k :: P) s r r' M) :
    ∃ s₁ s₂ r₁ M₁ M₂, MStep p θ l k s₁ r r₁ M₁ ∧ MRun p θ (l + 1) P s₂ r₁ r' M₂ ∧
      s = s₁ + s₂ ∧ M = M₂ * M₁ := by
  cases h with
  | cons h hr => exact ⟨_, _, _, _, _, h, hr, rfl, rfl⟩

/-- A run without fault of a location followed by a program. -/
theorem MRun.cons_ideal {k : MLoc A Bc} {P : List (MLoc A Bc)} {l : ℕ} {r r' : ℕ → F2}
    {M : Matrix (A → F2) (A → F2) ℂ}
    (h : MRun p θ l (k :: P) 0 r r' M) : ∃ r₁ M₁ M₂, k.Ideal θ l r r₁ M₁ ∧
      MRun p θ (l + 1) P 0 r₁ r' M₂ ∧ M = M₂ * M₁ := by
  obtain ⟨s₁, s₂, r₁, M₁, M₂, h1, h2, hs, rfl⟩ := h.cons_inv
  obtain rfl : s₁ = 0 := by omega
  obtain rfl : s₂ = 0 := by omega
  cases h1 with | ok h1 => exact ⟨r₁, M₁, M₂, h1, h2, rfl⟩

/-- A run without fault of two programs. -/
theorem MRun.append_ideal {P Q : List (MLoc A Bc)} {l : ℕ} {r r' : ℕ → F2}
    {M : Matrix (A → F2) (A → F2) ℂ}
    (h : MRun p θ l (P ++ Q) 0 r r' M) : ∃ r₁ M₁ M₂, MRun p θ l P 0 r r₁ M₁ ∧
      MRun p θ (l + P.length) Q 0 r₁ r' M₂ ∧ M = M₂ * M₁ := by
  obtain ⟨s₁, s₂, r₁, M₁, M₂, h1, h2, hs, rfl⟩ := h.append_inv
  obtain rfl : s₁ = 0 := by omega
  obtain rfl : s₂ = 0 := by omega
  exact ⟨r₁, M₁, M₂, h1, h2, rfl⟩

/-- A run without fault does not depend on the registers of the wires. -/
theorem MRun.ideal_id {P : List (MLoc A Bc)} {l : ℕ} {r r' : ℕ → F2}
    {M : Matrix (A → F2) (A → F2) ℂ} (h : MRun p θ l P 0 r r' M) : MRun id θ l P 0 r r' M := by
  induction P generalizing l r M with
  | nil =>
    cases h
    exact .nil _ _
  | cons k P ih =>
    obtain ⟨r₁, M₁, M₂, h1, h2, rfl⟩ := h.cons_ideal
    exact .cons (.ok h1) (ih h2)

/-- **The operator of a run** on some registers `S` acts on `S` only. -/
theorem MRun.isSupportedOn {P : List (MLoc A Bc)} {l s : ℕ} {r r' : ℕ → F2}
    {M : Matrix (A → F2) (A → F2) ℂ} (h : MRun p θ l P s r r' M) {S : Finset A}
    (hS : ∀ k ∈ P, spread p k.wires ⊆ S) (hid : ∀ k ∈ P, ∀ l r r' B, k.Ideal θ l r r' B →
      Matrix.IsSupportedOn (X := fun _ : A => F2) B S) :
    Matrix.IsSupportedOn (X := fun _ : A => F2) M S := by
  induction h with
  | nil => exact Matrix.isSupportedOn_one S
  | @cons l k L s₁ s₂ r r₁ r' B₁ B₂ h _ ih =>
    refine (ih (fun k hk => hS k (List.mem_cons_of_mem _ hk)) fun k hk =>
      hid k (List.mem_cons_of_mem _ hk)).mul ?_
    cases h with
    | ok h => exact hid k List.mem_cons_self _ _ _ _ h
    | fault hB => exact hB.mono (hS k List.mem_cons_self)

namespace StabKit

omit [Fintype A] [DecidableEq A] [DecidableEq C]

variable {K : Type}

/-- **The programs `P k` for the `k` of a list**, the first of which starts at the number `l`. -/
def forE (P : K → ℕ → List (MLoc A Bc)) : List K → ℕ → List (MLoc A Bc)
  | [], _ => []
  | k :: ks, l => P k l ++ forE P ks (l + (P k l).length)

/-- **The outcomes of the programs `P k`**, where `v k` reads the outcome of `P k`. -/
def valE [DecidableEq K] (P : K → ℕ → List (MLoc A Bc)) (v : K → ℕ → (ℕ → F2) → F2) :
    List K → ℕ → (ℕ → F2) → K → F2
  | [], _, _ => 0
  | k :: ks, l, r => Function.update (valE P v ks (l + (P k l).length) r) k (v k l r)

/-- The outcomes of the programs depend on the outcomes of their locations only. -/
theorem valE_congr [DecidableEq K] {P : K → ℕ → List (MLoc A Bc)} {v : K → ℕ → (ℕ → F2) → F2}
    (hv : ∀ k l r r', (∀ i, l ≤ i → i < l + (P k l).length → r i = r' i) → v k l r = v k l r')
    (ks : List K) (l : ℕ) {r r' : ℕ → F2}
    (h : ∀ i, l ≤ i → i < l + (forE P ks l).length → r i = r' i) :
    valE P v ks l r = valE P v ks l r' := by
  induction ks generalizing l with
  | nil => rfl
  | cons k ks ih =>
    rw [forE, List.length_append] at h
    rw [valE, valE, hv k l r r' fun i h1 h2 => h i h1 (by omega),
      ih _ fun i h1 h2 => h i (by omega) (by omega)]

/-- The length of the programs does not depend on the number of the first location. -/
theorem length_forE {P : K → ℕ → List (MLoc A Bc)} (hP : ∀ k l l', (P k l).length = (P k l').length)
    (ks : List K) (l l' : ℕ) : (forE P ks l).length = (forE P ks l').length := by
  induction ks generalizing l l' with
  | nil => rfl
  | cons k ks ih => rw [forE, forE, List.length_append, List.length_append, hP k l l', ih]

/-- A bound of the length of the programs. -/
theorem length_forE_le {P : K → ℕ → List (MLoc A Bc)} {n : ℕ} {ks : List K}
    (hP : ∀ k ∈ ks, ∀ l, (P k l).length ≤ n) (l : ℕ) :
    (forE P ks l).length ≤ ks.length * n := by
  induction ks generalizing l with
  | nil => simp [forE]
  | cons k ks ih =>
    rw [forE, List.length_append, List.length_cons, Nat.succ_mul, add_comm]
    exact Nat.add_le_add (ih (fun k hk => hP k (List.mem_cons_of_mem _ hk)) _)
      (hP k List.mem_cons_self l)

/-- The locations of the programs. -/
theorem mem_forE {P : K → ℕ → List (MLoc A Bc)} {ks : List K} {l : ℕ} {m : MLoc A Bc}
    (h : m ∈ forE P ks l) : ∃ k ∈ ks, ∃ l', m ∈ P k l' := by
  induction ks generalizing l with
  | nil => exact absurd h List.not_mem_nil
  | cons k ks ih =>
    rw [forE, List.mem_append] at h
    rcases h with h | h
    · exact ⟨k, List.mem_cons_self, l, h⟩
    · obtain ⟨k', hk', h'⟩ := ih h
      exact ⟨k', List.mem_cons_of_mem _ hk', h'⟩

/-- **`N` rounds of the program `R`** with `n` locations, the first of which starts at the number
`l` (Gottesman, Section 12.2.3). -/
def rds (R : ℕ → List (MLoc A Bc)) (n : ℕ) : ℕ → ℕ → List (MLoc A Bc)
  | 0, _ => []
  | N + 1, l => rds R n N l ++ R (l + N * n)

/-- The length of the rounds. -/
theorem length_rds {R : ℕ → List (MLoc A Bc)} {n : ℕ} (hR : ∀ l, (R l).length = n) (N l : ℕ) :
    (rds R n N l).length = N * n := by
  induction N with
  | zero => rw [Nat.zero_mul]; rfl
  | succ N ih => rw [rds, List.length_append, ih, hR, Nat.succ_mul]

/-- The locations of the rounds. -/
theorem mem_rds {R : ℕ → List (MLoc A Bc)} {n N l : ℕ} {m : MLoc A Bc} (h : m ∈ rds R n N l) :
    ∃ l', m ∈ R l' := by
  induction N with
  | zero => exact absurd h List.not_mem_nil
  | succ N ih =>
    rw [rds, List.mem_append] at h
    exact h.elim ih fun h => ⟨_, h⟩

/-- **The outcomes of the rounds**, where `v` reads the outcome of one round. -/
def hist {O : Type} (v : ℕ → (ℕ → F2) → O) (n N l : ℕ) (r : ℕ → F2) : List O :=
  (List.range N).map fun i => v (l + i * n) r

/-- There is one outcome for each round. -/
theorem length_hist {O : Type} (v : ℕ → (ℕ → F2) → O) (n N l : ℕ) (r : ℕ → F2) :
    (hist v n N l r).length = N := by
  rw [hist, List.length_map, List.length_range]

/-- The outcomes of the rounds depend on the outcomes of their locations only. -/
theorem hist_congr {O : Type} {v : ℕ → (ℕ → F2) → O} {n : ℕ}
    (hv : ∀ l r r', (∀ i, l ≤ i → i < l + n → r i = r' i) → v l r = v l r') {N l : ℕ}
    {r r' : ℕ → F2} (h : ∀ i, l ≤ i → i < l + N * n → r i = r' i) :
    hist v n N l r = hist v n N l r' := by
  refine List.map_congr_left fun j hj => hv _ _ _ fun i h1 h2 => h i (by omega) ?_
  have : (j + 1) * n ≤ N * n := Nat.mul_le_mul_right _ (List.mem_range.1 hj)
  rw [Nat.succ_mul] at this
  omega

variable [Fintype A] [DecidableEq A] [DecidableEq C]

/-- **A run of the rounds is a sequence of runs of the rounds.** -/
theorem rounds_of_run {O : Type} {v : ℕ → (ℕ → F2) → O} {R : ℕ → List (MLoc A Bc)} {n : ℕ}
    (hR : ∀ l, (R l).length = n)
    (hv : ∀ l r r', (∀ i, l ≤ i → i < l + n → r i = r' i) → v l r = v l r') {N l s : ℕ}
    {r r' : ℕ → F2} {M : Matrix (A → F2) (A → F2) ℂ} (h : MRun p θ l (rds R n N l) s r r' M) :
    Rounds (fun s o M => ∃ l r r', MRun p θ l (R l) s r r' M ∧ v l r' = o)
    (hist v n N l r') s M := by
  induction N generalizing s r' M with
  | zero =>
    cases h
    exact .nil
  | succ N ih =>
    obtain ⟨s₁, s₂, r₁, M₁, M₂, h1, h2, rfl, rfl⟩ := MRun.append_inv h
    rw [length_rds hR] at h2
    have h3 : hist v n (N + 1) l r' = hist v n N l r₁ ++ [v (l + N * n) r'] := by
      rw [hist, List.range_succ, List.map_append, List.map_singleton]
      congr 1
      exact hist_congr hv fun i _ hi => h2.agree (.inl hi)
    rw [h3]
    exact .snoc (ih h1) ⟨_, _, _, h2, rfl⟩

end StabKit

end HilbertMB
