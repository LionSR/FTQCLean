/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Native.SUMTapeBudget

/-!
# Single-address appending in the signed record schedule

A physical microstep writes exactly one raw label. At the point of writing,
the coordinate is still at its designated blank value on the support of
the input. The output block then has one canonical predecessor. Nothing in
this statement requires positivity, normalization, or a probability law.
-/

open Matrix Finset
open scoped Matrix BigOperators
namespace FTQCLean.AharonovBenOr.NativeFlaggedSUM

open HermitianRecordChronology RecordChronology KrausRecordTraceNorm
open NativeFlaggedPattern NativeSUMRawAlphabet TwoBlockSumBoundary

noncomputable section

section Append

variable {H J O : Type} [Fintype H] [Fintype O] [DecidableEq J] {m n : ℕ}

/-- On the eligible input records, an append leaf with a single
predecessor is an actual Kraus sandwich, not a renormalized state. -/
theorem routed_unique_apply (K : H → O → Matrix (Fin n) (Fin m) ℂ)
    (route : H → O → J) (x : H → Hermitian m) (ok : H → Prop)
    (hx : ∀ h, ¬ ok h → x h = 0)
    (j : J) (h₀ : H) (o₀ : O) (hr : route h₀ o₀ = j)
    (hu : ∀ h o, ok h → route h o = j → h = h₀ ∧ o = o₀) :
    routedStep K route x j = sandwich (K h₀ o₀) (x h₀) := by
  classical
  by_cases hh₀ : ok h₀
  · rw [routedStep, stream_apply, sum_eq_single h₀]
    · rw [routedColumn_apply, sum_eq_single o₀]
      · intro o ho hn
        exact (hn (hu h₀ o hh₀ (mem_filter.mp ho).2).2).elim
      · simp [hr]
    · intro h _ hne
      by_cases hh : ok h
      · rw [routedColumn_apply]
        apply sum_eq_zero
        intro o ho
        exact (hne (hu h o hh (mem_filter.mp ho).2).1).elim
      · rw [hx h hh, map_zero]
    · simp
  · rw [hx h₀ hh₀, map_zero, routedStep, stream_apply]
    apply sum_eq_zero
    intro h _
    by_cases hh : ok h
    · rw [routedColumn_apply]
      apply sum_eq_zero
      intro o ho
      exact (hh₀ ((hu h o hh (mem_filter.mp ho).2).1 ▸ hh)).elim
    · rw [hx h hh, map_zero]

/-- A forbidden output cannot receive amplitude from supported histories.
This also applies after subtraction of two schedules with the same route. -/
theorem routed_zero_of_no_preimage (K : H → O → Matrix (Fin n) (Fin m) ℂ)
    (route : H → O → J) (x : H → Hermitian m) (ok : H → Prop)
    (hx : ∀ h, ¬ ok h → x h = 0)
    (j : J) (hj : ∀ h o, ok h → route h o ≠ j) :
    routedStep K route x j = 0 := by
  classical
  rw [routedStep, stream_apply]
  apply sum_eq_zero
  intro h _
  by_cases hh : ok h
  · rw [routedColumn_apply]
    apply sum_eq_zero
    intro o ho
    exact (hj h o hh (mem_filter.mp ho).2).elim
  · rw [hx h hh, map_zero]

end Append

section Tape

variable {S : Type} [Fintype S] [DecidableEq S] {T : S → Type}
  [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] {m : ℕ}

/-- At one address, the predecessor is obtained by restoring the blank
coordinate. Every other already written label is unchanged. -/
theorem routed_update_apply (i : S) (blank : T i)
    (K : (∀ i, T i) → T i → Matrix (Fin m) (Fin m) ℂ)
    (x : (∀ i, T i) → Hermitian m) (hx : ∀ u, u i ≠ blank → x u = 0)
    (v : ∀ i, T i) :
    routedStep K (fun u o => Function.update u i o) x v =
      sandwich (K (Function.update v i blank) (v i)) (x (Function.update v i blank)) := by
  apply routed_unique_apply _ _ _ (fun u => u i = blank) hx _ _ _
  · simp
  · intro u o hu ho
    refine ⟨?_, ?_⟩
    · funext j
      by_cases hj : j = i
      · subst j
        simpa using hu
      · simpa [Function.update_of_ne hj] using congrFun ho j
    · simpa using congrFun ho i

/-- Writing an address cannot populate records with a nonblank value
at a distinct still-unused address. -/
theorem routed_update_preserves_blank (i j : S) (hji : j ≠ i) (blank : T j)
    (K : (∀ i, T i) → T i → Matrix (Fin m) (Fin m) ℂ)
    (x : (∀ i, T i) → Hermitian m) (hx : ∀ u, u j ≠ blank → x u = 0)
    (v : ∀ i, T i) (hv : v j ≠ blank) :
    routedStep K (fun u o => Function.update u i o) x v = 0 := by
  refine routed_zero_of_no_preimage _ _ _ (fun u => u j = blank) hx _ ?_
  intro u o hu he
  exact hv ((congrFun he j).symm.trans (by simpa [Function.update_of_ne hji] using hu))

/-- The selected-minus-ideal operation at an address uses one common
record predecessor and one common outcome label. -/
theorem routed_update_sub_apply (i : S) (blank : T i)
    (A B : (∀ i, T i) → T i → Matrix (Fin m) (Fin m) ℂ)
    (x : (∀ i, T i) → Hermitian m) (hx : ∀ u, u i ≠ blank → x u = 0)
    (v : ∀ i, T i) :
    (routedStep A (fun u o => Function.update u i o) -
      routedStep B (fun u o => Function.update u i o)) x v =
      sandwich (A (Function.update v i blank) (v i)) (x (Function.update v i blank)) -
        sandwich (B (Function.update v i blank) (v i)) (x (Function.update v i blank)) := by
  simp only [LinearMap.sub_apply, Pi.sub_apply, routed_update_apply i blank _ x hx]

end Tape

namespace FeedbackPlan

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
  {order₀ order₁ : List I}
  {K₀ : SUMClock I p order₀ → Type} [∀ i, Fintype (K₀ i)]
  {K₁ : SUMClock I p order₁ → Type} [∀ i, Fintype (K₁ i)]
  {R : Type} [Finite R] [DecidableEq R] {m : ℕ}

local notation "Clock" => SUMClock I p order₀ ⊕ SUMClock I p order₁
local notation "Tape" => RawHistory K₀ × RawHistory K₁

/-- The raw label type varies with the addressed microstep. -/
def addressRaw {S₀ S₁ : Type} (A₀ : S₀ → Type) (A₁ : S₁ → Type) :
    S₀ ⊕ S₁ → Type
  | .inl i => Option (A₀ i)
  | .inr i => Option (A₁ i)

instance addressRawFintype {S₀ S₁ : Type} {A₀ : S₀ → Type} {A₁ : S₁ → Type}
    [∀ s, Fintype (A₀ s)] [∀ s, Fintype (A₁ s)] (i : S₀ ⊕ S₁) : Fintype (addressRaw A₀ A₁ i) := by
  cases i <;> dsimp [addressRaw] <;> infer_instance

/-- Record exactly one outcome without altering the other tape. -/
def appendAddress : (i : Clock) → Tape → addressRaw K₀ K₁ i → Tape
  | .inl i, h, o => (Function.update h.1 i o, h.2)
  | .inr i, h, o => (h.1, Function.update h.2 i o)

/-- Both marking patterns use the same total pre-existing feedback
table. In particular there is no fallback chosen by the marking. -/
def addressKraus (F : FeedbackPlan (K₀ := K₀) (K₁ := K₁))
    (a : SUMClock I p order₀ → Bool) (b : SUMClock I p order₁ → Bool)
    (e : Fin m ≃ R × WordPair I p) :
    (i : Clock) → Tape → addressRaw K₀ K₁ i → Matrix (Fin m) (Fin m) ℂ
  | .inl i, _, o => referenced e e ((F.first i).raw (a i) o)
  | .inr i, h, o => referenced e e ((F.next h.1 i).raw (b i) o)

theorem addressKraus_complete (F : FeedbackPlan (K₀ := K₀) (K₁ := K₁))
    (a : SUMClock I p order₀ → Bool) (b : SUMClock I p order₁ → Bool)
    (e : Fin m ≃ R × WordPair I p) (i : Clock) (h : Tape) :
    ∑ o, (F.addressKraus a b e i h o)ᴴ * F.addressKraus a b e i h o = 1 := by
  cases i with
  | inl i =>
      exact referenced_complete _ (raw_family_complete (F.first i) (a i)) e e
  | inr i =>
      exact referenced_complete _ (raw_family_complete (F.next h.1 i) (b i)) e e


/-- Chronological concatenation of the two addressed lists, with no
duplication of slot tags. Their identification with physical IDs still
requires the disjointness of the prior ledger theorem. -/
def twoListOrder :
    Fin ((addressedSUM (p := p) order₀).length + (addressedSUM (p := p) order₁).length) ↪ Clock :=
  finSumFinEquiv.symm.toEmbedding

@[simp] theorem twoListOrder_first (i : SUMClock I p order₀) :
    twoListOrder (I := I) (p := p) (order₁ := order₁)
      (Fin.castAdd (addressedSUM (p := p) order₁).length i) = .inl i :=
  finSumFinEquiv_symm_apply_castAdd i

@[simp] theorem twoListOrder_second (i : SUMClock I p order₁) :
    twoListOrder (I := I) (p := p) (order₀ := order₀)
      (Fin.natAdd (addressedSUM (p := p) order₀).length i) = .inr i :=
  finSumFinEquiv_symm_apply_natAdd i

/-- The append-only route for use with the addressed physical schedule. -/
def addressedRoute {n : ℕ} (addr : Fin n ↪ Clock) :
    (i : Fin n) → Tape → addressRaw K₀ K₁ (addr i) → Tape :=
  fun i => appendAddress (addr i)

/-- A schedule reads the local family for the original address. The
embedding precludes repeated execution under the same address tag. -/
def addressedSchedule (F : FeedbackPlan (K₀ := K₀) (K₁ := K₁))
    {n : ℕ} (addr : Fin n ↪ Clock)
    (a : SUMClock I p order₀ → Bool) (b : SUMClock I p order₁ → Bool)
    (e : Fin m ≃ R × WordPair I p) :
    PhysicalSchedule (fun i => addressRaw K₀ K₁ (addr i)) (fun _ => Tape) (fun _ => m) :=
  fun i => F.addressKraus a b e (addr i)

theorem addressedSchedule_complete
    (F : FeedbackPlan (K₀ := K₀) (K₁ := K₁)) {n : ℕ} (addr : Fin n ↪ Clock)
    (a : SUMClock I p order₀ → Bool) (b : SUMClock I p order₁ → Bool)
    (e : Fin m ≃ R × WordPair I p) (i : Fin n) (h : Tape) :
    ∑ o, (F.addressedSchedule addr a b e i h o)ᴴ *
      F.addressedSchedule addr a b e i h o = 1 :=
  F.addressKraus_complete a b e (addr i) h

/-- Instantiate the native per-column budget consumed by the signed
chronology. It is tested before coalescing any reported histories. -/
theorem addressedSchedule_rawBudget
    (F : FeedbackPlan (K₀ := K₀) (K₁ := K₁)) {n : ℕ} (addr : Fin n ↪ Clock)
    (a : SUMClock I p order₀ → Bool) (b : SUMClock I p order₁ → Bool)
    (e : Fin m ≃ R × WordPair I p) (c : Clock → ℝ)
    (hc₀ : ∀ i, (if a i then 2 * (F.first i).mass else 0) ≤ c (.inl i))
    (hc₁ : ∀ u i, (if b i then 2 * (F.next u i).mass else 0) ≤ c (.inr i)) :
    RawBudget (F.addressedSchedule addr a b e)
      (F.addressedSchedule addr (fun _ => false) (fun _ => false) e) (fun i => c (addr i)) := by
  intro i h X
  have bound (j : Clock) :
      (∑ o, (traceGauge m).size (sandwich (F.addressKraus a b e j h o) X -
        sandwich (F.addressKraus (fun _ => false) (fun _ => false) e j h o) X)) ≤
        c j * (traceGauge m).size X := by
    cases j with
    | inl j =>
        exact (referenced_raw_budget (F.first j) (a j) e X).trans
          (mul_le_mul_of_nonneg_right (hc₀ j) ((traceGauge m).nonneg X))
    | inr j =>
        exact (referenced_raw_budget (F.next h.1 j) (b j) e X).trans
          (mul_le_mul_of_nonneg_right (hc₁ h.1 j) ((traceGauge m).nonneg X))
  exact bound (addr i)

variable [DecidableEq (RawHistory K₀)] [DecidableEq (RawHistory K₁)]

omit [Finite R] in
/-- A second-list event reads the same complete first tape at both its
source and target. The predecessor restores only its own second slot. -/
theorem append_second_apply (F : FeedbackPlan (K₀ := K₀) (K₁ := K₁))
    (a : SUMClock I p order₀ → Bool) (b : SUMClock I p order₁ → Bool)
    (e : Fin m ≃ R × WordPair I p) (i : SUMClock I p order₁)
    (x : Tape → Hermitian m) (hx : ∀ h, h.2 i ≠ none → x h = 0) (v : Tape) :
    routedStep (F.addressKraus a b e (.inr i)) (appendAddress (.inr i)) x v =
      sandwich (referenced e e ((F.next v.1 i).raw (b i) (v.2 i)))
        (x (v.1, Function.update v.2 i none)) := by
  apply routed_unique_apply _ _ _ (fun h => h.2 i = none) hx _ (v.1, Function.update v.2 i none)
    (v.2 i)
  · simp [appendAddress]
  · intro h o hh ho
    have e₁ := congrArg (fun z : Tape => z.1) ho
    change h.1 = v.1 at e₁
    have e₂ : Function.update h.2 i o = v.2 := congrArg Prod.snd ho
    refine ⟨Prod.ext e₁ ?_, ?_⟩
    · funext j
      by_cases hj : j = i
      · subst j
        simpa using hh
      · simpa [Function.update_of_ne hj] using congrFun e₂ j
    · simpa using congrFun e₂ i

omit [Finite R] in
/-- A first-list event writes just its own raw outcome, without using
the current or future second-list transcript. -/
theorem append_first_apply (F : FeedbackPlan (K₀ := K₀) (K₁ := K₁))
    (a : SUMClock I p order₀ → Bool) (b : SUMClock I p order₁ → Bool)
    (e : Fin m ≃ R × WordPair I p) (i : SUMClock I p order₀)
    (x : Tape → Hermitian m) (hx : ∀ h, h.1 i ≠ none → x h = 0) (v : Tape) :
    routedStep (F.addressKraus a b e (.inl i)) (appendAddress (.inl i)) x v =
      sandwich (referenced e e ((F.first i).raw (a i) (v.1 i)))
        (x (Function.update v.1 i none, v.2)) := by
  apply routed_unique_apply _ _ _ (fun h => h.1 i = none) hx _ (Function.update v.1 i none, v.2)
    (v.1 i)
  · simp [appendAddress]
  · intro h o hh ho
    have e₁ : Function.update h.1 i o = v.1 := congrArg Prod.fst ho
    have e₂ := congrArg (fun z : Tape => z.2) ho
    change h.2 = v.2 at e₂
    refine ⟨Prod.ext ?_ e₂, ?_⟩
    · funext j
      by_cases hj : j = i
      · subst j
        simpa using hh
      · simpa [Function.update_of_ne hj] using congrFun e₁ j
    · simpa using congrFun e₁ i

/-- Pull a set of selected schedule slots back to the native address
tags. No quantum outcome participates in this decision. -/
def selectedAddress {n : ℕ} (addr : Fin n ↪ Clock) (G : Finset (Fin n)) (j : Clock) : Bool :=
  decide (∃ i ∈ G, addr i = j)

theorem selectedAddress_apply {n : ℕ} (addr : Fin n ↪ Clock) (G : Finset (Fin n))
    (i : Fin n) : selectedAddress addr G (addr i) = decide (i ∈ G) := by
  simp [selectedAddress, addr.injective.eq_iff]

omit [Finite R] in
/-- Every mixed schedule is exactly the same addressed evaluator with
the original marks restricted to the selected addresses. -/
theorem addressed_piecewise
    (F : FeedbackPlan (K₀ := K₀) (K₁ := K₁)) {n : ℕ} (addr : Fin n ↪ Clock)
    (a : SUMClock I p order₀ → Bool) (b : SUMClock I p order₁ → Bool)
    (e : Fin m ≃ R × WordPair I p) (G : Finset (Fin n)) :
    let route := addressedRoute (K₀ := K₀) (K₁ := K₁) addr
    G.piecewise (scheduledStep route (F.addressedSchedule addr a b e))
        (scheduledStep route (F.addressedSchedule addr (fun _ => false) (fun _ => false) e)) =
      scheduledStep route (F.addressedSchedule addr
        (fun i => a i && selectedAddress addr G (.inl i))
        (fun i => b i && selectedAddress addr G (.inr i)) e) := by
  dsimp only
  funext i
  have hs := selectedAddress_apply addr G i
  have on (j : Clock) (hj : selectedAddress addr G j = true) :
      F.addressKraus a b e j = F.addressKraus
        (fun k => a k && selectedAddress addr G (.inl k))
        (fun k => b k && selectedAddress addr G (.inr k)) e j := by
    funext h o
    cases j <;> simp [addressKraus, hj]
  have off (j : Clock) (hj : selectedAddress addr G j = false) :
      F.addressKraus (fun _ => false) (fun _ => false) e j = F.addressKraus
        (fun k => a k && selectedAddress addr G (.inl k))
        (fun k => b k && selectedAddress addr G (.inr k)) e j := by
    funext h o
    cases j <;> simp [addressKraus, hj]
  by_cases hi : i ∈ G
  · rw [piecewise_eq_of_mem G _ _ hi]
    simp only [scheduledStep, addressedSchedule]
    rw [on (addr i) (by simpa [hi] using hs)]
  · rw [piecewise_eq_of_notMem G _ _ hi]
    simp only [scheduledStep, addressedSchedule]
    rw [off (addr i) (by simpa [hi] using hs)]

open SignedExpansion

/-- The signed chronological bound with the actual raw SUM columns.
The witness-free hypothesis is about the same routed microstep
evaluator and fixed decoder; it is not inferred from slot budgets. -/
theorem addressed_decoded_bound
    (F : FeedbackPlan (K₀ := K₀) (K₁ := K₁)) {n : ℕ} (addr : Fin n ↪ Clock)
    (a : SUMClock I p order₀ → Bool) (b : SUMClock I p order₁ → Bool)
    (e : Fin m ≃ R × WordPair I p) (c : Clock → ℝ)
    (hc : ∀ j, 0 ≤ c j)
    (hc₀ : ∀ i, (if a i then 2 * (F.first i).mass else 0) ≤ c (.inl i))
    (hc₁ : ∀ u i, (if b i then 2 * (F.next u i).mass else 0) ≤ c (.inr i))
    {Out : Type} [AddCommGroup Out] [Module ℝ Out]
    (g : Gauge Out) (x : Tape → Hermitian m)
    (decode : (Tape → Hermitian m) →ₗ[ℝ] Out)
    (ws : List (Finset (Fin n))) (h0 : ∅ ∉ ws)
    (hD : ∀ y, g.size (decode y) ≤ (Gauge.record fun _ : Tape => traceGauge m).size y) :
    let route := addressedRoute (K₀ := K₀) (K₁ := K₁) addr
    let A := scheduledStep route (F.addressedSchedule addr a b e)
    let B := scheduledStep route (F.addressedSchedule addr (fun _ => false) (fun _ => false) e)
    let V := fun _ : ℕ => Tape → Hermitian m
    (∀ G ∈ witnessFree ws, decode (eval V n x (G.piecewise A B)) = decode (eval V n x B)) →
    g.size (decode (eval V n x A) - decode (eval V n x B)) ≤
      (∑ S : Finset (Fin n), (witnessCoefficients ws S).natAbs * ∏ i ∈ S, c (addr i)) *
        (Gauge.record fun _ : Tape => traceGauge m).size x := by
  dsimp only
  intro hGood
  exact signed_routed_decoded_le (addressedRoute addr) g x decode
    (F.addressedSchedule addr a b e) (F.addressedSchedule addr (fun _ => false) (fun _ => false) e)
    (fun i => c (addr i)) (fun i => hc (addr i)) (F.addressedSchedule_complete addr a b e)
    (F.addressedSchedule_rawBudget addr a b e c hc₀ hc₁) ws h0 hGood hD

end FeedbackPlan
end
end FTQCLean.AharonovBenOr.NativeFlaggedSUM
