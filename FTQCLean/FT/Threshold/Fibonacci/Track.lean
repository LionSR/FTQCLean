/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Compiled.TapeShift
import FTQCLean.FT.Threshold.Fibonacci.Cells

/-!
# Decoded values as faults

In the encoded circuit every location of `D` records two tests in every picture, and the decoder
finds a value for each. The frame that these values give to the qubits of `D` is updated exactly as
the bits of `D` by faults: `FibonacciScheme.asFault` is the fault that a pair of test values makes
at a location. So the decoder tracks its frame by the run of `D` itself, with the decoded values
as faults and the tape zero.

The decoded value of a test is the sum of the values of its blocks and of an error. The values of
the blocks alone make faults whose run, with a suitable tape, holds the value of its block at every
qubit and records zero (`FibonacciScheme.run_values`). By linearity the outcome of the decoder is
the outcome of `D` with the errors as faults (`FibonacciScheme.outcome_track`).

## Main statements

* `FibonacciScheme.run_values`: the run of the values of the blocks.
* `FibonacciScheme.outcome_track`: the outcome of the decoder.
* `CSSTower.lawOf_comp_of_triangular`: a map of tapes is uniform if its coordinates can be flipped
  one after the other.

Source: P. Aliferis and J. Preskill, *Fibonacci scheme for fault-tolerant quantum computation*,
arXiv:0809.5063, Section III; D. Gottesman, *Surviving as a Quantum Computer in a Classical World*
(draft of 31 March 2026), Section 13.1.
-/

open Finset CSSTower

namespace CSSTower

section Law

variable {α β Out : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [DecidableEq Out]

/-- The assignments of prescribed values to the coordinates of a list, each of which can be flipped
without changing the ones before it, are equally many. -/
theorem card_fiber_of_triangular (f : (β → Bool) → α → Bool) (T : α → β → Bool)
    (hT : ∀ ω a, f (ω + T a) a = f ω a + 1) (y : α → Bool) (l : List α)
    (hl : l.Pairwise fun a a' => ∀ ω, f (ω + T a') a = f ω a) :
    2 ^ l.length * #{ω | ∀ a ∈ l, f ω a = y a} = 2 ^ Fintype.card β := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [List.pairwise_append] at hl
    have h1 := ih hl.1
    have h2 : #{ω | ∀ b ∈ l, f ω b = y b} = #{ω | ∀ b ∈ l ++ [a], f ω b = y b} +
        #{ω | (∀ b ∈ l, f ω b = y b) ∧ f ω a ≠ y a} := by
      rw [← card_filter_add_card_filter_not (s := {ω | ∀ b ∈ l, f ω b = y b})
        (fun ω => f ω a = y a), filter_filter, filter_filter]
      congr 2
      ext ω
      simp [or_imp, forall_and]
    have h4 : ∀ ω, ω + T a + T a = ω := fun ω => by
      funext b
      simp only [Pi.add_apply]
      grind
    have h3 : #{ω | (∀ b ∈ l, f ω b = y b) ∧ f ω a ≠ y a} =
        #{ω | ∀ b ∈ l ++ [a], f ω b = y b} := by
      refine card_nbij' (· + T a) (· + T a) ?_ ?_ ?_ ?_
      · intro ω hω
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, List.mem_append,
          List.mem_singleton] at hω ⊢
        rintro b (hb | rfl)
        · rw [hl.2.2 b hb a (List.mem_singleton_self a)]
          exact hω.1 b hb
        · rw [hT]
          have := hω.2
          revert this
          cases f ω b <;> cases y b <;> decide
      · intro ω hω
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, List.mem_append,
          List.mem_singleton] at hω ⊢
        refine ⟨fun b hb => ?_, ?_⟩
        · rw [hl.2.2 b hb a (List.mem_singleton_self a)]
          exact hω b (Or.inl hb)
        · rw [hT, hω a (Or.inr rfl)]
          cases y a <;> decide
      · exact fun ω _ => h4 ω
      · exact fun ω _ => h4 ω
    rw [List.length_append, List.length_singleton, pow_succ, ← h1, h2, h3]
    ring

/-- **A map of tapes whose coordinates can be flipped one after the other has a uniform image**: if
adding `T a` to the tape flips the coordinate `a` of the image and keeps the coordinates before `a`
in a list of all coordinates, the law of `g (f ω)` under the uniform `ω` is the law of `g`. -/
theorem lawOf_comp_of_triangular (f : (β → Bool) → α → Bool) (T : α → β → Bool)
    (hT : ∀ ω a, f (ω + T a) a = f ω a + 1) (l : List α) (hc : ∀ a, a ∈ l)
    (hl : l.Pairwise fun a a' => ∀ ω, f (ω + T a') a = f ω a) (g : (α → Bool) → Out) :
    lawOf (fun ω => g (f ω)) = lawOf g := by
  refine lawOf_comp_of_card_fiber f (K := #{ω | f ω = 0}) (fun y => ?_) g
  have h : ∀ y : α → Bool, 2 ^ l.length * #{ω | f ω = y} = 2 ^ Fintype.card β := fun y => by
    rw [← card_fiber_of_triangular f T hT y l hl]
    congr 2
    ext ω
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h a _ => congrFun h a, fun h => funext fun a => h a (hc a)⟩
  exact Nat.eq_of_mul_eq_mul_left (by positivity) ((h y).trans (h 0).symm)

end Law

end CSSTower

namespace FibonacciScheme

section Track

variable {Q L : Type}

/-- **The fault that the test values `d₀`, `d₁` make at a location**: flips of its two qubits, and
at a measurement a flip of the record by `d₀` and of the qubit by the sum. -/
def asFault : Op Q → Bool → Bool → PF
  | .meas _, d₀, d₁ => ((d₀ + d₁, 0), d₀)
  | _, d₀, d₁ => ((d₀, d₁), 0)

theorem asFault_add (op : Op Q) (d₀ d₁ e₀ e₁ : Bool) :
    asFault op (d₀ + e₀) (d₁ + e₁) = asFault op d₀ d₁ + asFault op e₀ e₁ := by
  cases op <;> cases d₀ <;> cases d₁ <;> cases e₀ <;> cases e₁ <;> rfl

theorem asFault_zero (op : Op Q) : asFault op 0 0 = 0 := by
  cases op <;> rfl

variable [DecidableEq Q] [DecidableEq L]

/-- The values of the tests of a location when the blocks have the values `V`. -/
def testVal (V : Blk Q L → Bool) (c : Cell Q L) (b t : Bool) : Bool :=
  if active c.2.1 b t then ((testBlk c b t).map V).sum else 0

/-- The tape bit of a location when the blocks have the values `V`: the value of its first Bell
pair, and at a measurement also the value of the measured block. -/
def tapeVal (V : Blk Q L → Bool) (c : Cell Q L) : Bool :=
  V (half c.1 false true) + match c.2.1 with
    | .meas q => V (c.2.2 q)
    | _ => 0

omit [DecidableEq Q] [DecidableEq L] in
theorem tapeVal_congr {V V' : Blk Q L → Bool} {c : Cell Q L} {x : Bool}
    (h : V (half c.1 false true) = V' (half c.1 false true) + x)
    (h' : ∀ q ∈ c.2.1.supp, V (c.2.2 q) = V' (c.2.2 q)) : tapeVal V c = tapeVal V' c + x := by
  obtain ⟨l, op, H⟩ := c
  rw [tapeVal, tapeVal, h]
  cases op with
  | meas q =>
    simp only [h' q (List.mem_singleton_self q)]
    ring
  | _ =>
    simp only
    ring

/-- **The run of the values of the blocks**: with the values of the tests as faults and the value of
the Bell pairs as tape, every qubit holds the value of its block, and the records are zero. -/
theorem run_values {β : L → Bool} {F : L → PF} {τ : L → Bool} {V : Blk Q L → Bool}
    (hV : ∀ (l : L) p, V (half l p true) = V (half l p false)) {H : Q → Blk Q L}
    {P : List (L × Op Q)} (hP : Valid H P) (hn : (P.map Prod.fst).Nodup)
    (hF : ∀ c ∈ cells H P, F c.1 =
      asFault c.2.1 (testVal V c (β c.1) false) (testVal V c (β c.1) true))
    (hτ : ∀ c ∈ cells H P, β c.1 = true → τ c.1 = tapeVal V c) :
    (CSSTower.run β P F τ ⟨V ∘ H, 0⟩).r = 0 := by
  induction P generalizing H with
  | nil => rfl
  | cons x P ih =>
    have h1 := hF _ List.mem_cons_self
    have h2 := hτ _ List.mem_cons_self
    have hs : step (β x.1) x.1 x.2 (F x.1) (τ x.1) (⟨V ∘ H, 0⟩ : PSt Q L) =
        ⟨V ∘ next x.1 x.2 H, 0⟩ := by
      obtain ⟨l, op⟩ := x
      have hv : ∀ p, V (half l p true) = V (half l p false) := hV l
      simp only at h1 h2 ⊢
      rw [h1]
      cases op with
      | cnot a c hac =>
        cases hb : β l <;> refine PSt.ext (funext fun q => ?_) rfl <;>
          change _ = V (next l _ H q) <;> rw [next] <;>
          by_cases hc : q = c <;> by_cases ha : q = a <;>
          simp [step, asFault, testVal, active, testBlk, port, Op.supp, hc, ha, hac, hv] <;> grind
      | wait q' =>
        refine PSt.ext (funext fun q => ?_) rfl
        change _ = V (next l _ H q)
        rw [next]
        by_cases hc : q = q'
        · simp [step, asFault, testVal, active, testBlk, port, Op.supp, hc, hv]
          grind
        · simp [step, asFault, Op.supp, hc]
      | prep q' =>
        cases hb : β l <;> refine PSt.ext (funext fun q => ?_) rfl <;>
          change _ = V (next l _ H q) <;> rw [next] <;> by_cases hc : q = q' <;>
          simp [step, asFault, testVal, active, testBlk, port, Op.supp, hc, hv, h2, hb, tapeVal]
      | meas q' =>
        cases hb : β l
        · refine PSt.ext (funext fun q => ?_) (funext fun k => ?_)
          · change _ = V (next l _ H q)
            rw [next]
            by_cases hc : q = q'
            · simp [step, asFault, testVal, active, testBlk, port, Op.supp, hc, hv]
              grind
            · simp [step, asFault, Op.supp, hc]
          · by_cases hk : k = l
            · simp [step, asFault, testVal, active, testBlk, hk]
            · simp [step, hk]
        · refine PSt.ext (funext fun q => ?_) rfl
          change _ = V (next l _ H q)
          rw [next]
          by_cases hc : q = q'
          · simp [step, asFault, testVal, active, port, Op.supp, hc, hv, h2, hb, tapeVal]
            grind
          · simp [step, asFault, Op.supp, hc]
    rw [run_cons, hs]
    exact ih (hP.next hn) (List.nodup_cons.mp hn).2 (fun c hc => hF c (List.mem_cons_of_mem _ hc))
      fun c hc => hτ c (List.mem_cons_of_mem _ hc)

end Track

section Outcome

variable {Out : Type} (D : Circuit Out)

theorem basis_xor (m : Bool) (l : D.L) : (D.basis l ^^ m) = picBasis D m l := by
  cases m
  · exact Bool.xor_false _
  · exact Bool.xor_true _

theorem record_eq_picRun (F : D.L → Fault) (ω : D.L → Bool) (l : D.L) :
    D.record F ω l = (picRun D (D.basis l) F ω 0).r l := by
  rw [Circuit.record]
  cases D.basis l <;> rfl

/-- **The faults of `D` that the values `d m l t` of the tests make.** -/
noncomputable def trackF (d : Bool → D.L → Bool → Bool) (l : D.L) : Fault :=
  (asFault (cellAt D l).2.1 (d false l false) (d false l true),
    asFault (cellAt D l).2.1 (d true l false) (d true l true))

theorem pic_trackF (d : Bool → D.L → Bool → Bool) (l : D.L) (m : Bool) :
    pic m (trackF D d l) = asFault (cellAt D l).2.1 (d m l false) (d m l true) := by
  cases m <;> rfl

/-- The values of the tests of `D` when the blocks have the values `V`, picture by picture. -/
noncomputable def valAt (V : Bool → Blk D.Q D.L → Bool) (m : Bool) (l : D.L) (t : Bool) : Bool :=
  testVal (V m) (cellAt D l) (D.basis l ^^ m) t

/-- The tape of `D` when the blocks have the values `V`: the free bit of a location is in the
picture that does not see its basis. -/
noncomputable def tapeAt (V : Bool → Blk D.Q D.L → Bool) (l : D.L) : Bool :=
  tapeVal (V (!D.basis l)) (cellAt D l)

/-- **The outcome of the decoder** is the outcome of `D` with the errors `e` of the tests as faults,
and with the values of the Bell pairs as tape. -/
theorem outcome_track {V : Bool → Blk D.Q D.L → Bool}
    (hV : ∀ m l p, V m (half l p true) = V m (half l p false)) (h0 : ∀ m q, V m (Sum.inl q) = 0)
    (e : Bool → D.L → Bool → Bool) :
    D.outcome (trackF D fun m l t => e m l t + valAt D V m l t) 0 =
      D.outcome (trackF D e) (tapeAt D V) := by
  have key : ∀ m, (picRun D m (trackF D fun m l t => e m l t + valAt D V m l t) 0 0).r =
      (picRun D m (trackF D e) (tapeAt D V) 0).r := fun m => by
    have h1 : (picRun D m (trackF D (valAt D V)) (tapeAt D V) 0).r = 0 := by
      have h2 := run_values (β := picBasis D m) (F := fun l => pic m (trackF D (valAt D V) l))
        (τ := tapeAt D V) (hV m) (valid_inl D.prog) D.nodup (fun c hc => ?_) (fun c hc hb => ?_)
      · rwa [show V m ∘ Sum.inl = (0 : D.Q → Bool) from funext (h0 m)] at h2
      · rw [pic_trackF, valAt, valAt, basis_xor, cellAt_eq D hc]
      · rw [tapeAt, cellAt_eq D hc]
        refine congrArg (fun m => tapeVal (V m) c) ?_
        revert hb
        rw [picBasis]
        cases m <;> cases D.basis c.1 <;> decide
    have h3 := run_add (picBasis D m) D.prog
      (fun l => pic m (trackF D (fun m l t => e m l t + valAt D V m l t) l))
      (fun l => pic m (trackF D (valAt D V) l)) 0 (tapeAt D V) 0 0
    have h4 : (fun l => pic m (trackF D (fun m l t => e m l t + valAt D V m l t) l)) +
        (fun l => pic m (trackF D (valAt D V) l)) = fun l => pic m (trackF D e l) := by
      funext l
      rw [Pi.add_apply, pic_trackF, pic_trackF, pic_trackF, ← asFault_add]
      congr 1 <;> grind
    rw [h4, zero_add, show (0 + 0 : PSt D.Q D.L) = 0 from rfl] at h3
    have h5 := congrArg PSt.r h3
    rw [PSt.add_r] at h5
    exact ((h5.trans (congrArg (_ + ·) h1)).trans (add_zero _)).symm
  unfold Circuit.outcome
  refine congrArg D.readout (funext fun l => ?_)
  rw [record_eq_picRun, record_eq_picRun, key]

/-- A location with a fault made by test values has a value that is not zero. -/
theorem exists_of_trackF_ne_zero {e : Bool → D.L → Bool → Bool} {l : D.L} (h : trackF D e l ≠ 0) :
    ∃ m t, e m l t = true := by
  by_contra hc
  have h1 : ∀ m t, e m l t = 0 := fun m t => by
    cases he : e m l t
    · rfl
    · exact absurd ⟨m, t, he⟩ hc
  refine h ?_
  rw [trackF, h1, h1, h1, h1, asFault_zero]
  rfl

end Outcome

end FibonacciScheme
