/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.Automata.AsyncMachine
import FTQCLean.FT.LocalDecoder.Latency.CoarseNoise

/-!
# Noise and measurements without a common clock

The sites of the torus measure their checks in their own rounds, as in `AsyncMachine.lean`, where
the counters of neighbours differ by at most one. An error on an edge can occur when both ends have
made `r` rounds, or when one end is one round ahead. In the second case one end sees the error one
round earlier than the other. Such an error is equivalent to an error that both ends see in the
later round and a wrong outcome at the end that is behind.

* `StageFault`: the errors in each of these stages, and the measurement errors.
* `stageOutcome`: the outcomes. `outcome_of_events` derives them from errors at arbitrary times
  between the events.
* `toFault`, `outcome_toFault`: the equivalent faults of the synchronous model, with the same
  outcomes and the same total error.
* `isLocalStochastic_toFault`: if the faults of the stages are local stochastic with rate `p ≤ q²`,
  `q ≤ 1`, then the equivalent faults are local stochastic with rate `(2D+3) q`.
-/

open Finset Peeling UnionFind

/-! ### A local change of the locations -/

/-- Let every new fault have a cause among at most `κ` old locations, where every old location is a
possible cause of at most `β` new faults. If the old faults are local stochastic with rate
`p ≤ q ^ β`, `q ≤ 1`, the new faults are local stochastic with rate `κ q`. -/
theorem IsLocalStochastic.of_causes {Loc Loc' : Type*} [Fintype Loc] [DecidableEq Loc]
    [Fintype Loc'] [DecidableEq Loc'] {w : Finset Loc → ℝ} {p q : ℝ}
    (h : IsLocalStochastic w fun _ => p) (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {β : ℕ} (hpq : p ≤ q ^ β) (g : Finset Loc → Finset Loc') (cause : Loc' → Finset Loc) {κ : ℕ}
    (hκ : ∀ l', #(cause l') ≤ κ) (h2 : ∀ l, #(univ.filter fun l' => l ∈ cause l') ≤ β)
    (hg : ∀ Φ, ∀ l' ∈ g Φ, ∃ l ∈ cause l', l ∈ Φ) :
    IsLocalStochastic (pathPushWeight g w) fun _ => κ * q where
  nonneg Φ' := sum_nonneg fun Φ _ => by split_ifs; exacts [h.nonneg Φ, le_rfl]
  sum_eq_one := by
    have h1 := sum_pathPushWeight g w fun _ => True
    simp only [filter_true] at h1
    rw [h1, h.sum_eq_one]
  sum_superset_le S := by
    classical
    rw [sum_pathPushWeight]
    -- a choice of the causes
    let U : (∀ l' ∈ S, Loc) → Finset Loc := fun f => S.attach.image fun l => f l.val l.property
    have hU : ∀ f ∈ S.pi cause, #S ≤ β * #(U f) := by
      intro f hf
      have hf' := mem_pi.1 hf
      have h3 : #S.attach ≤ β * #(U f) := by
        refine card_le_mul_card_image S.attach β fun l _ => ?_
        refine le_trans ?_ (h2 l)
        refine card_le_card_of_injOn (fun x => x.val) (fun x hx => ?_)
          fun x _ y _ hxy => Subtype.ext hxy
        rw [mem_coe, mem_filter] at hx
        refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
        rw [← hx.2]
        exact hf' _ x.property
      rwa [card_attach] at h3
    refine (h.sum_le_sum_of_exists_subset (fun Φ => S ⊆ g Φ) ((S.pi cause).image U)
      fun Φ hΦ => ?_).trans ?_
    · have h3 : ∀ l' ∈ S, ∃ l ∈ cause l', l ∈ Φ := fun l' hl' => hg Φ l' (hΦ hl')
      choose f hf hfΦ using h3
      refine ⟨U f, mem_image_of_mem _ (mem_pi.2 hf), fun l hl => ?_⟩
      obtain ⟨x, -, rfl⟩ := mem_image.1 hl
      exact hfΦ _ _
    · have h3 : ∀ A ∈ (S.pi cause).image U, ∏ _l ∈ A, p ≤ q ^ #S := by
        intro A hA
        obtain ⟨f, hf, rfl⟩ := mem_image.1 hA
        rw [prod_const]
        calc p ^ #(U f) ≤ (q ^ β) ^ #(U f) := pow_le_pow_left₀ hp0 hpq _
          _ = q ^ (β * #(U f)) := (pow_mul _ _ _).symm
          _ ≤ q ^ #S := pow_le_pow_of_le_one hq0 hq1 (hU f hf)
      calc _ ≤ ∑ _A ∈ (S.pi cause).image U, q ^ #S := sum_le_sum h3
        _ = #((S.pi cause).image U) * q ^ #S := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (κ : ℝ) ^ #S * q ^ #S := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq0 _)
            have h4 : #((S.pi cause).image U) ≤ κ ^ #S := by
              refine card_image_le.trans ?_
              rw [card_pi]
              exact prod_le_pow_card _ _ _ fun l' _ => hκ l'
            exact_mod_cast h4
        _ = ∏ _l ∈ S, (κ * q) := by rw [prod_const, mul_pow]

namespace LocalDecoder.Memory.Async

open Torus

variable {D L T : ℕ}

/-- The edges of the torus. -/
abbrev Edge (D L : ℕ) : Type := Site D L × Fin D

/-- An end of an edge. -/
def edgeEnd (e : Edge D L) (b : Bool) : Site D L := endOf ends (e, b)

/-- The faults without a common clock: an error on the edge `e` while both ends have made `r`
rounds; an error while the end `b` has made `s` rounds and the other end `s + 1`; and a wrong
outcome at the site `x` in its round `s < T`. The outcomes of the round `T` are correct. -/
abbrev StageFault (D L T : ℕ) : Type :=
  ((Edge D L × Fin (T + 1)) ⊕ ((Edge D L × Fin T) × Bool)) ⊕ (Site D L × Fin T)

noncomputable instance : DecidableEq (StageFault D L T) := Classical.decEq _

/-- The part of the outcome of the round `n` at the end `b` of the edge `e` from this edge. The end
sees the errors that occurred while it had made at most `n` rounds. -/
def seenOn (y : StageFault D L T → F2) (n : ℕ) (e : Edge D L) (b : Bool) : F2 :=
  ∑ r : Fin (T + 1), (if (r : ℕ) ≤ n then y (.inl (.inl (e, r))) else 0) +
    ∑ s : Fin T, ((if (s : ℕ) ≤ n then y (.inl (.inr ((e, s), b))) else 0) +
      if (s : ℕ) + 1 ≤ n then y (.inl (.inr ((e, s), !b))) else 0)

/-- **The outcome** of the round `n` at the site `x`. -/
def stageOutcome [NeZero L] (y : StageFault D L T → F2) (n : ℕ) (x : Site D L) : F2 :=
  if n ≤ T then ∑ h : Edge D L × Bool with edgeEnd h.1 h.2 = x, seenOn y n h.1 h.2 +
    if h : n < T then y (.inr (x, ⟨n, h⟩)) else 0
  else 0

/-- **The equivalent faults** of the synchronous model. -/
def toFault [NeZero L] (y : StageFault D L T → F2) : Fault D L T → F2
  | .inl (e, r) => y (.inl (.inl (e, r))) +
      if h : 0 < (r : ℕ) then ∑ b, y (.inl (.inr ((e, ⟨r - 1, by omega⟩), b))) else 0
  | .inr (x, s) => y (.inr (x, s)) +
      ∑ h : Edge D L × Bool with edgeEnd h.1 h.2 = x, y (.inl (.inr ((h.1, s), h.2)))

/-- The total error on an edge. -/
def totalError (y : StageFault D L T → F2) (e : Edge D L) : F2 :=
  ∑ r : Fin (T + 1), y (.inl (.inl (e, r))) + ∑ s : Fin T, ∑ b, y (.inl (.inr ((e, s), b)))

variable [NeZero L]

/-- The accumulated error of the equivalent faults. -/
theorem accum_toFault (y : StageFault D L T → F2) (n : ℕ) (e : Edge D L) :
    accum (toFault y) n e =
      ∑ r : Fin (T + 1), (if (r : ℕ) ≤ n then y (.inl (.inl (e, r))) else 0) +
        ∑ s : Fin T, if (s : ℕ) + 1 ≤ n then ∑ b, y (.inl (.inr ((e, s), b))) else 0 := by
  unfold accum
  rw [Finset.sum_apply, sum_filter]
  have h1 : ∀ r : Fin (T + 1), (if (r : ℕ) ≤ n then dataErr (toFault y) r e else 0) =
      (if (r : ℕ) ≤ n then y (.inl (.inl (e, r))) else 0) + if (r : ℕ) ≤ n then
        (if h : 0 < (r : ℕ) then ∑ b, y (.inl (.inr ((e, ⟨r - 1, by omega⟩), b))) else 0)
          else 0 := fun r => by
    split_ifs with h h'
    · simp only [dataErr, toFault, h', dite_true]
    · simp only [dataErr, toFault, h', dite_false]
    · rw [add_zero]
  rw [sum_congr rfl fun r _ => h1 r, sum_add_distrib]
  congr 1
  rw [Fin.sum_univ_succ]
  simp

/-- The boundary is a sum over the ends at the site. -/
theorem relBd_eq_sum_ends (c : Edge D L → F2) (x : Site D L) :
    relBd ends noOpen c x = ∑ h : Edge D L × Bool with edgeEnd h.1 h.2 = x, c h.1 := by
  rw [relBd_eq_ite, ite_eq_right not_false, bd_apply, sum_filter]
  symm
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_bool]
  simp only [EndpointPairing.mark, Pi.add_apply, Pi.single_apply, edgeEnd, endOf, ite_true,
    Bool.false_eq_true, ite_false, eq_comm (a := x)]
  split_ifs <;> ring

/-- **The equivalent faults have the same outcomes.** -/
theorem outcome_toFault (y : StageFault D L T → F2) :
    outcome (toFault y) = stageOutcome y := by
  funext n x
  unfold outcome stageOutcome
  split_ifs with hn hT
  · -- the end that is behind sees the errors of its round
    rw [relBd_eq_sum_ends]
    change _ + (y (.inr (x, ⟨n, hT⟩)) + _) = _
    rw [add_comm (y _), ← add_assoc, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun h _ => ?_
    rw [accum_toFault]
    unfold seenOn
    rw [add_assoc]
    congr 1
    have h1 : y (.inl (.inr ((h.1, ⟨n, hT⟩), h.2))) = ∑ s : Fin T,
        if (s : ℕ) = n then y (.inl (.inr ((h.1, s), h.2))) else 0 := by
      rw [sum_eq_single_of_mem (⟨n, hT⟩ : Fin T) (mem_univ _) fun s _ hs =>
        ite_eq_right fun h' => hs (Fin.ext h')]
      exact (ite_eq_left rfl).symm
    rw [h1, ← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    have h2 : ∑ b, y (.inl (.inr ((h.1, s), b))) =
        y (.inl (.inr ((h.1, s), h.2))) + y (.inl (.inr ((h.1, s), !h.2))) := by
      rw [Fintype.sum_bool]
      cases h.2
      · exact add_comm _ _
      · rfl
    rw [h2]
    rcases lt_trichotomy (s : ℕ) n with h3 | h3 | h3
    · simp [h3.le, Nat.succ_le_of_lt h3, h3.ne]
    · simp [h3]
    · simp [not_le.2 h3, h3.ne', show ¬ (s : ℕ) + 1 ≤ n by omega]
  · -- the last round
    rw [relBd_eq_sum_ends, add_zero, add_zero]
    refine sum_congr rfl fun h _ => ?_
    rw [accum_toFault]
    unfold seenOn
    congr 1
    refine sum_congr rfl fun s _ => ?_
    have hs := s.isLt
    rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), Fintype.sum_bool]
    cases h.2
    · exact add_comm _ _
    · rfl
  · rfl

/-- The equivalent faults have the same total error. -/
theorem accum_toFault_last (y : StageFault D L T → F2) (e : Edge D L) :
    accum (toFault y) T e = totalError y e := by
  rw [accum_toFault]
  unfold totalError
  congr 1
  · exact sum_congr rfl fun r _ => ite_eq_left (Nat.lt_succ_iff.1 r.isLt)
  · exact sum_congr rfl fun s _ => ite_eq_left s.isLt

/-! ### Local stochastic noise -/

open Classical in
/-- The possible causes of a fault of the synchronous model. -/
noncomputable def cause : Fault D L T → Finset (StageFault D L T)
  | .inl (e, r) => insert (.inl (.inl (e, r))) (univ.filter fun l => ∃ s : Fin T, ∃ b,
      (s : ℕ) + 1 = r ∧ l = .inl (.inr ((e, s), b)))
  | .inr (x, s) => insert (.inr (x, s)) (univ.filter fun l => ∃ h : Edge D L × Bool,
      edgeEnd h.1 h.2 = x ∧ l = .inl (.inr ((h.1, s), h.2)))

theorem exists_cause {y : StageFault D L T → F2} {l' : Fault D L T} (h : toFault y l' ≠ 0) :
    ∃ l ∈ cause l', y l ≠ 0 := by
  classical
  by_contra hno
  push Not at hno
  refine h ?_
  obtain ⟨e, r⟩ | ⟨x, s⟩ := l'
  · have h1 : y (.inl (.inl (e, r))) = 0 := hno _ (mem_insert_self _ _)
    simp only [toFault]
    rw [h1, zero_add]
    split_ifs with hr
    · refine sum_eq_zero fun b _ => hno _ (mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, ?_⟩))
      exact ⟨⟨r - 1, by omega⟩, b, by simp only; omega, rfl⟩
    · rfl
  · have h1 : y (.inr (x, s)) = 0 := hno _ (mem_insert_self _ _)
    simp only [toFault]
    rw [h1, zero_add]
    refine sum_eq_zero fun h hh => ?_
    exact hno _ (mem_insert_of_mem (mem_filter.2
      ⟨mem_univ _, h, (mem_filter.1 hh).2, rfl⟩))

theorem card_cause_le (l' : Fault D L T) : #(cause l') ≤ 2 * D + 3 := by
  classical
  obtain ⟨e, r⟩ | ⟨x, s⟩ := l'
  · have h1 : #(univ.filter fun l : StageFault D L T => ∃ s : Fin T, ∃ b,
        (s : ℕ) + 1 = r ∧ l = .inl (.inr ((e, s), b))) ≤ 2 := by
      have h2 : (univ.filter fun l : StageFault D L T => ∃ s : Fin T, ∃ b,
          (s : ℕ) + 1 = r ∧ l = .inl (.inr ((e, s), b))) ⊆ (univ : Finset Bool).biUnion fun b =>
            (univ.filter fun s : Fin T => (s : ℕ) + 1 = r).image fun s =>
              .inl (.inr ((e, s), b)) := fun l hl => by
        obtain ⟨s, b, hs, rfl⟩ := (mem_filter.1 hl).2
        exact mem_biUnion.2 ⟨b, mem_univ _, mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hs⟩)⟩
      refine (card_le_card h2).trans (card_biUnion_le.trans ?_)
      refine (sum_le_sum fun b _ => card_image_le.trans (?_ : _ ≤ 1)).trans (by simp)
      exact card_le_one.2 fun s hs s' hs' => Fin.ext (by
        have := (mem_filter.1 hs).2; have := (mem_filter.1 hs').2; omega)
    exact (card_insert_le _ _).trans (by omega)
  · have h1 : #(univ.filter fun l : StageFault D L T => ∃ h : Edge D L × Bool,
        edgeEnd h.1 h.2 = x ∧ l = .inl (.inr ((h.1, s), h.2))) ≤ 2 * D := by
      -- an edge at `x` is given by its direction and the end at `x`
      let f : Fin D × Bool → StageFault D L T := fun a =>
        .inl (.inr (((if a.2 then x - Pi.single a.1 1 else x, a.1), s), a.2))
      have h2 : (univ.filter fun l : StageFault D L T => ∃ h : Edge D L × Bool,
          edgeEnd h.1 h.2 = x ∧ l = .inl (.inr ((h.1, s), h.2))) ⊆ univ.image f := fun l hl => by
        obtain ⟨⟨⟨z, i⟩, b⟩, hx, rfl⟩ := (mem_filter.1 hl).2
        refine mem_image.2 ⟨(i, b), mem_univ _, ?_⟩
        cases b
        · have h3 : z = x := hx
          simp [f, h3]
        · have h3 : z + Pi.single i 1 = x := hx
          simp [f, ← h3]
      refine (card_le_card h2).trans (card_image_le.trans ?_)
      simp [mul_comm]
    exact (card_insert_le _ _).trans (by omega)

theorem card_effect_le (l : StageFault D L T) :
    #(univ.filter fun l' : Fault D L T => l ∈ cause l') ≤ 2 := by
  classical
  obtain (⟨e, r⟩ | ⟨⟨e, s⟩, b⟩) | ⟨x, s⟩ := l
  · refine (card_le_card (t := {.inl (e, r)}) fun l' hl' => ?_).trans (by simp)
    have h := (mem_filter.1 hl').2
    obtain ⟨e', r'⟩ | ⟨x', s'⟩ := l'
    · rcases mem_insert.1 h with h | h
      · rw [← Sum.inl.inj (Sum.inl.inj h)]; exact mem_singleton_self _
      · obtain ⟨s, b, -, h2⟩ := (mem_filter.1 h).2
        cases h2
    · rcases mem_insert.1 h with h | h
      · cases h
      · obtain ⟨h', -, h2⟩ := (mem_filter.1 h).2
        cases h2
  · refine (card_le_card (t := {.inl (e, s.succ), .inr (edgeEnd e b, s)}) fun l' hl' => ?_).trans
      card_le_two
    have h := (mem_filter.1 hl').2
    obtain ⟨e', r'⟩ | ⟨x', s'⟩ := l'
    · refine mem_insert.2 (Or.inl ?_)
      rcases mem_insert.1 h with h | h
      · simp at h
      · obtain ⟨s'', b', h1, h2⟩ := (mem_filter.1 h).2
        simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at h2
        obtain ⟨⟨rfl, rfl⟩, -⟩ := h2
        exact congrArg _ (Prod.ext rfl (Fin.ext h1.symm))
    · refine mem_insert_of_mem (mem_singleton.2 ?_)
      rcases mem_insert.1 h with h | h
      · simp at h
      · obtain ⟨h', h1, h2⟩ := (mem_filter.1 h).2
        simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at h2
        obtain ⟨⟨h3, h4⟩, h5⟩ := h2
        rw [← h1, ← h3, ← h4, ← h5]
  · refine (card_le_card (t := {.inr (x, s)}) fun l' hl' => ?_).trans (by simp)
    have h := (mem_filter.1 hl').2
    obtain ⟨e', r'⟩ | ⟨x', s'⟩ := l'
    · rcases mem_insert.1 h with h | h
      · cases h
      · obtain ⟨s, b, -, h2⟩ := (mem_filter.1 h).2
        cases h2
    · rcases mem_insert.1 h with h | h
      · rw [← Sum.inr.inj h]; exact mem_singleton_self _
      · obtain ⟨h', -, h2⟩ := (mem_filter.1 h).2
        cases h2

/-- The set of the equivalent faults. -/
noncomputable def faultSet (Φ : Finset (StageFault D L T)) : Finset (Fault D L T) :=
  univ.filter fun l' => toFault (F2.indicator Φ) l' ≠ 0

theorem chi_faultSet (Φ : Finset (StageFault D L T)) :
    F2.indicator (faultSet Φ) = toFault (F2.indicator Φ) := by
  have h0 : ∀ a : F2, a ≠ 0 → a = 1 := by decide
  funext l'
  unfold F2.indicator faultSet
  by_cases h : toFault (F2.indicator Φ) l' = 0
  · rw [ite_eq_right (by simpa using h)]
    exact h.symm
  · rw [ite_eq_left (by simpa using h)]
    exact (h0 _ h).symm

/-- **The equivalent faults are local stochastic.** -/
theorem isLocalStochastic_toFault {w : Finset (StageFault D L T) → ℝ} {p q : ℝ}
    (h : IsLocalStochastic w fun _ => p) (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hpq : p ≤ q ^ 2) :
    IsLocalStochastic (pathPushWeight faultSet w) fun _ => ((2 * D + 3 : ℕ) : ℝ) * q :=
  h.of_causes hp0 hq0 hq1 hpq faultSet cause card_cause_le card_effect_le fun Φ l' hl' => by
    obtain ⟨l, hl, hne⟩ := exists_cause (mem_filter.1 hl').2
    refine ⟨l, hl, ?_⟩
    by_contra hno
    exact hne (by simp only [F2.indicator, ite_eq_right hno])

/-! ### Errors between the events -/

/-- The faults of the stages for errors `flips k` on the edges just before the event `k < K` and
wrong outcomes `μ`, where `n k x` is the number of rounds of the site `x` before the event `k`. -/
def stagesOf (n : ℕ → Site D L → ℕ) (K : ℕ) (flips : ℕ → Edge D L → F2)
    (μ : Site D L × Fin T → F2) : StageFault D L T → F2
  | .inl (.inl (e, r)) => ∑ k ∈ range K,
      if n k (edgeEnd e false) = r ∧ n k (edgeEnd e true) = r then flips k e else 0
  | .inl (.inr ((e, s), b)) => ∑ k ∈ range K,
      if n k (edgeEnd e b) = s ∧ n k (edgeEnd e (!b)) = s + 1 then flips k e else 0
  | .inr a => μ a

/-- **The outcomes for errors at arbitrary times.** Let the counters of the ends of an edge differ
by at most one, and let there be no error on an edge once an end has made the round `T`. When the
site `x` measures in its round `n`, at the event `k`, the syndrome of all errors so far, up to the
measurement error, is the outcome of the stages. -/
theorem outcome_of_events {n : ℕ → Site D L → ℕ} (hmono : ∀ x, Monotone fun k => n k x)
    (hnear : ∀ k e b, n k (edgeEnd e b) ≤ n k (edgeEnd e (!b)) + 1) {K : ℕ}
    {flips : ℕ → Edge D L → F2} (hflips : ∀ k e, flips k e ≠ 0 → ∀ b, n k (edgeEnd e b) ≤ T)
    (μ : Site D L × Fin T → F2) {k : ℕ} (hk : k < K) {x : Site D L}
    (hround : n (k + 1) x = n k x + 1) (hT : n k x ≤ T) :
    stageOutcome (stagesOf n K flips μ) (n k x) x =
      relBd ends noOpen (fun e => ∑ j ∈ range (k + 1), flips j e) x +
        if h : n k x < T then μ (x, ⟨n k x, h⟩) else 0 := by
  unfold stageOutcome
  rw [ite_eq_left hT, relBd_eq_sum_ends]
  congr 1
  refine sum_congr rfl fun h hh => ?_
  obtain ⟨e, b⟩ := h
  have hx : edgeEnd e b = x := (mem_filter.1 hh).2
  -- the errors before the event are those while the counter is at most `n k x`
  have h1 : ∑ j ∈ range (k + 1), flips j e =
      ∑ j ∈ range K, if n j x ≤ n k x then flips j e else 0 := by
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext j
    rw [mem_filter, mem_range, mem_range]
    constructor
    · intro hj
      exact ⟨by omega, hmono x (by omega)⟩
    · rintro ⟨-, hj⟩
      by_contra hlt
      have h2 : n (k + 1) x ≤ n j x := hmono x (by omega)
      omega
  simp only
  rw [h1]
  unfold seenOn stagesOf
  have hboth : ∀ (j : ℕ) (r : ℕ), (n j (edgeEnd e false) = r ∧ n j (edgeEnd e true) = r) ↔
      (n j (edgeEnd e b) = r ∧ n j (edgeEnd e (!b)) = r) := fun j r => by
    cases b
    · exact Iff.rfl
    · exact and_comm
  simp only [hboth, Bool.not_not]
  have h2 : ∀ (c : Prop) [Decidable c] (f : ℕ → F2), (if c then ∑ j ∈ range K, f j else 0) =
      ∑ j ∈ range K, if c then f j else 0 := fun c _ f => by
    split_ifs
    · rfl
    · exact sum_const_zero.symm
  simp only [h2, ← sum_add_distrib]
  rw [sum_comm, sum_comm (s := univ) (t := range K), ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [hx]
  by_cases h0 : flips j e = 0
  · simp [h0]
  -- the stage of this error
  have ha : n j x ≤ T := hx ▸ hflips j e h0 b
  have ha' := hflips j e h0 (!b)
  have h3 : n j x ≤ n j (edgeEnd e (!b)) + 1 := hx ▸ hnear j e b
  have h4 : n j (edgeEnd e (!b)) ≤ n j x + 1 := by
    have := hnear j e (!b)
    rwa [Bool.not_not, hx] at this
  set a := n j x
  set a' := n j (edgeEnd e (!b))
  set m := n k x
  set f := flips j e
  have h5 : ∑ r : Fin (T + 1), (if (r : ℕ) ≤ m then (if a = r ∧ a' = r then f else 0) else 0) =
      if a = a' ∧ a ≤ m then f else 0 := by
    rw [sum_eq_single_of_mem (⟨a, by omega⟩ : Fin (T + 1)) (mem_univ _) fun r _ hr => ?_]
    · simp only [true_and]
      by_cases h6 : a = a' <;> by_cases h7 : a ≤ m <;> simp [h6, h7, eq_comm]
    · have : a ≠ r := fun h => hr (Fin.ext h.symm)
      simp [this]
  have h6 : ∑ s : Fin T, ((if (s : ℕ) ≤ m then (if a = s ∧ a' = s + 1 then f else 0) else 0) +
      if (s : ℕ) + 1 ≤ m then (if a' = s ∧ a = s + 1 then f else 0) else 0) =
        if a ≠ a' ∧ a ≤ m then f else 0 := by
    rw [sum_add_distrib]
    rcases lt_trichotomy a a' with h7 | h7 | h7
    · have h8 : a' = a + 1 := by omega
      rw [sum_eq_single_of_mem (⟨a, by omega⟩ : Fin T) (mem_univ _) fun s _ hs => ?_,
        sum_eq_zero fun s _ => ?_]
      · simp [h8]
      · have : ¬ (a' = s ∧ a = s + 1) := by omega
        simp [this]
      · have : a ≠ s := fun h => hs (Fin.ext h.symm)
        simp [this]
    · rw [sum_eq_zero fun s _ => ?_, sum_eq_zero fun s _ => ?_]
      · simp [h7]
      · have : ¬ (a' = s ∧ a = s + 1) := by omega
        simp [this]
      · have : ¬ (a = s ∧ a' = s + 1) := by omega
        simp [this]
    · have h8 : a = a' + 1 := by omega
      rw [sum_eq_zero fun s _ => ?_, sum_eq_single_of_mem (⟨a', by omega⟩ : Fin T)
        (mem_univ _) fun s _ hs => ?_]
      · simp [h8]
      · have : a' ≠ s := fun h => hs (Fin.ext h.symm)
        simp [this]
      · have : ¬ (a = s ∧ a' = s + 1) := by omega
        simp [this]
  rw [h5, h6]
  by_cases h7 : a = a' <;> by_cases h8 : a ≤ m <;> simp [h7, h8]

end LocalDecoder.Memory.Async
