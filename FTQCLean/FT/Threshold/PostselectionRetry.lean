/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.CorrelatedFactoryReduction
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local retry keeps the delivered faults local stochastic

`FTQCLean.FT.Threshold.PostselectionLimits` shows that *global* postselection breaks local
stochastic noise: conditioning on the acceptance of many gadgets can make every accepted run
bad. This file proves the positive counterpart for *local* postselection, in which each slot
retries on its own until its own check accepts.

## The model (`RetrySlots`)

There are slots `i : K`; slot `i` makes `m + 1` attempts `j : Fin (m + 1)` in pairwise disjoint
physical regions `region i j`. A virtual location `v : X` belongs to the slot `slot v` and sits at
the physical location `emb v j` in attempt `j`. A shared record `o : Ω` (all verifier outcomes,
arbitrarily correlated with the faults; a `FaultRecordLaw`) decides whether attempt `j` of slot
`i` is rejected. Slot `i` delivers its first accepted attempt, and its last attempt, unverified,
if all earlier ones are rejected (`RetrySlots.Delivers`). The **delivered fault set**
(`RetrySlots.delivered`) consists of the virtual locations whose physical location in the
delivered attempt is faulty.

The only physical hypothesis (`RetrySlots.Certifies`): on every branch of positive probability,
a rejection of attempt `j` of slot `i` is witnessed by a member of `rejectWitness i j`, a family
of sets of locations inside `region i j`. For a check that rejects only if some location of its
attempt is faulty, `rejectWitness i j = (region i j).powersetCard 1`, of budget `≤ N p` for `N`
locations of rate `≤ p`.

## Main statements

* `RetrySlots.pairMass_subset_delivered_le` (**the product bound**): the probability that the
  delivered faults contain a set `T` is at most
  `∏_{i} (∑_{j ≤ m} q ^ j) * p̄ ^ #(T ∩ slot i)`.
* `RetrySlots.isLocalStochastic_delivered` (**delivered faults are local stochastic**): under a
  single local stochastic law for all slots, attempts and records, if every physical location of
  every attempt has rate at most `p̄` and every rejection budget is at most `q < 1`, then the
  delivered fault set is local stochastic with rate `p̄ / (1 - q)`, uniformly in the number
  `m + 1` of attempts. Nothing is conditioned on acceptance.
* `RetrySlots.deliveredLaw`: the delivered faults together with the same record form a new
  `FaultRecordLaw` on the virtual locations, so the statement **iterates** (nested
  postselection).
* `nested_rate_step`: with single-fault witnesses (`q = N p_k`), the rates of `k` nested levels
  are `p_k = p / (1 - k N p)`.

Compared with `FTQCLean.FT.Threshold.CorrelatedFactory` (a fixed bank, failure counted as
exhaustion or a first accepted bad output, and only the coarse failure bit made local
stochastic), here the whole delivered fault pattern is local stochastic, with no exhaustion
term, a bound uniform in the number of attempts, and the output is again a `FaultRecordLaw`.
-/

open Finset

namespace FTQCLean

namespace FaultRecordLaw

variable {Loc Ω : Type*} [Fintype Loc] [DecidableEq Loc] [Fintype Ω]
variable (a : FaultRecordLaw Loc Ω)

/-- Probability of an event on the pair (fault set, record). -/
noncomputable def pairMass (E : Finset Loc → Ω → Prop) : ℝ := by
  classical
  exact ∑ F : Finset Loc, ∑ o with E F o, a.joint F o

theorem pairMass_nonneg (E : Finset Loc → Ω → Prop) : 0 ≤ a.pairMass E := by
  classical
  exact sum_nonneg fun F _ => sum_nonneg fun o _ => a.joint_nonneg F o

/-- Product bound for events on pairs: if every positive branch of the event contains, for each
`x ∈ T`, a member of `Mal x`, the chosen members pairwise disjoint, then the event has
probability at most `∏ x ∈ T, budget (Mal x)`. -/
theorem pairMass_le_prod {ι : Type*} (T : Finset ι) (Mal : ι → Finset (Finset Loc))
    (E : Finset Loc → Ω → Prop)
    (hE : ∀ F o, 0 < a.joint F o → E F o → ∃ g : ι → Finset Loc,
      (∀ x ∈ T, g x ∈ Mal x ∧ g x ⊆ F) ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → Disjoint (g x) (g y)) :
    a.pairMass E ≤ ∏ x ∈ T, a.budget (Mal x) := by
  classical
  let P := fun F => ∃ o, 0 < a.joint F o ∧ E F o
  have h1 : a.pairMass E ≤ ∑ F with P F, ∑ o, a.joint F o := by
    unfold pairMass
    rw [sum_filter]
    refine sum_le_sum fun F _ => ?_
    split_ifs with hF
    · convert sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun o _ _ => a.joint_nonneg F o
    · refine sum_nonpos fun o ho => le_of_not_gt fun hpos => hF ⟨o, hpos, ?_⟩
      exact (mem_filter.mp ho).2
  refine h1.trans ?_
  exact a.stochastic.sum_le_prod_of_disjoint_witness T Mal P fun F ⟨o, ho, he⟩ => hE F o ho he

/-- Union bound for events on pairs over a finite index of alternatives. -/
theorem pairMass_le_sum {κ : Type*} [Fintype κ] (E : Finset Loc → Ω → Prop)
    (G : κ → Finset Loc → Ω → Prop)
    (h : ∀ F o, 0 < a.joint F o → E F o → ∃ c, G c F o) :
    a.pairMass E ≤ ∑ c, a.pairMass (G c) := by
  classical
  unfold pairMass
  have key : ∀ F, ∑ o with E F o, a.joint F o ≤ ∑ c, ∑ o with G c F o, a.joint F o := by
    intro F
    calc ∑ o with E F o, a.joint F o = ∑ o, if E F o then a.joint F o else 0 := sum_filter _ _
      _ ≤ ∑ o, ∑ c, if G c F o then a.joint F o else 0 := by
          refine sum_le_sum fun o _ => ?_
          split_ifs with hE
          · rcases (a.joint_nonneg F o).eq_or_lt with h0 | hpos
            · rw [← h0]
              exact sum_nonneg fun c _ => by split_ifs <;> simp
            · obtain ⟨c, hc⟩ := h F o hpos hE
              calc a.joint F o = if G c F o then a.joint F o else 0 := by rw [ite_eq_left hc]
                _ ≤ ∑ c', if G c' F o then a.joint F o else 0 :=
                    single_le_sum (f := fun c' => if G c' F o then a.joint F o else 0)
                      (fun c' _ => by split_ifs <;> simp [a.joint_nonneg F o]) (mem_univ c)
          · exact sum_nonneg fun c _ => by split_ifs <;> simp [a.joint_nonneg F o]
      _ = ∑ c, ∑ o, if G c F o then a.joint F o else 0 := sum_comm
      _ = ∑ c, ∑ o with G c F o, a.joint F o := by simp_rw [sum_filter]
  calc ∑ F : Finset Loc, ∑ o with E F o, a.joint F o
      ≤ ∑ F : Finset Loc, ∑ c, ∑ o with G c F o, a.joint F o := sum_le_sum fun F _ => key F
    _ = _ := sum_comm

end FaultRecordLaw

/-- Slots that retry on their own: `m + 1` attempts per slot in pairwise disjoint regions,
virtual locations embedded in every attempt, and rejections read off a shared record. -/
structure RetrySlots (Loc Ω X K : Type*) (m : ℕ) where
  /-- The slot of a virtual location. -/
  slot : X → K
  /-- The physical region of attempt `j` of slot `i`. -/
  region : K → Fin (m + 1) → Finset Loc
  /-- Regions of different attempts, in the same or in different slots, are disjoint. -/
  separate : ∀ i j i' j', (i, j) ≠ (i', j') → Disjoint (region i j) (region i' j')
  /-- The physical location of a virtual location in attempt `j`. -/
  emb : X → Fin (m + 1) → Loc
  emb_mem : ∀ v j, emb v j ∈ region (slot v) j
  /-- Distinct virtual locations of a slot sit at distinct physical locations. -/
  emb_inj : ∀ v v' j, slot v = slot v' → emb v j = emb v' j → v = v'
  /-- The record rejects attempt `j` of slot `i`. -/
  reject : K → Fin (m + 1) → Ω → Prop
  /-- The physical witnesses of a rejection. -/
  rejectWitness : K → Fin (m + 1) → Finset (Finset Loc)
  rejectFits : ∀ i j S, S ∈ rejectWitness i j → S ⊆ region i j

namespace RetrySlots

variable {Loc Ω X K : Type*} {m : ℕ}
variable (c : RetrySlots Loc Ω X K m)

/-- Slot `i` delivers attempt `j`: all earlier attempts are rejected, and `j` is accepted or is
the last attempt. -/
def Delivers (i : K) (j : Fin (m + 1)) (o : Ω) : Prop :=
  (∀ j' < j, c.reject i j' o) ∧ (¬ c.reject i j o ∨ j = Fin.last m)

/-- The delivered attempt is unique. -/
theorem delivers_unique {i : K} {j j' : Fin (m + 1)} {o : Ω} (h : c.Delivers i j o)
    (h' : c.Delivers i j' o) : j = j' := by
  rcases lt_trichotomy j j' with hlt | heq | hgt
  · rcases h.2 with hr | hl
    · exact absurd (h'.1 j hlt) hr
    · exact absurd hlt (by rw [hl]; exact not_lt.mpr (Fin.le_last _))
  · exact heq
  · rcases h'.2 with hr | hl
    · exact absurd (h.1 j' hgt) hr
    · exact absurd hgt (by rw [hl]; exact not_lt.mpr (Fin.le_last _))

/-- Some attempt is delivered. -/
theorem exists_delivers (i : K) (o : Ω) : ∃ j, c.Delivers i j o := by
  classical
  by_cases h : ∃ j, ¬ c.reject i j o
  · have hne : (univ.filter fun j : Fin (m + 1) => ¬ c.reject i j o).Nonempty := by
      obtain ⟨j, hj⟩ := h
      exact ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
    refine ⟨Finset.min' _ hne, fun j' hj' => ?_, Or.inl ?_⟩
    · by_contra hr
      have := Finset.min'_le (univ.filter fun j : Fin (m + 1) => ¬ c.reject i j o) j'
        (by simpa using hr)
      exact absurd hj' (not_lt.mpr this)
    · exact (mem_filter.mp (Finset.min'_mem _ hne)).2
  · push Not at h
    exact ⟨Fin.last m, fun j' _ => h j', Or.inr rfl⟩

/-- Every positive branch has a physical witness for every rejection. -/
def Certifies [Fintype Loc] [DecidableEq Loc] [Fintype Ω] (a : FaultRecordLaw Loc Ω) : Prop :=
  ∀ F o i j, 0 < a.joint F o → c.reject i j o → ∃ S ∈ c.rejectWitness i j, S ⊆ F

variable [Fintype X]

/-- The delivered fault set: the virtual locations faulty in the delivered attempt. -/
noncomputable def delivered (F : Finset Loc) (o : Ω) : Finset X := by
  classical
  exact univ.filter fun v => ∃ j, c.Delivers (c.slot v) j o ∧ c.emb v j ∈ F

theorem mem_delivered {F : Finset Loc} {o : Ω} {v : X} :
    v ∈ c.delivered F o ↔ ∃ j, c.Delivers (c.slot v) j o ∧ c.emb v j ∈ F := by
  classical
  unfold delivered
  simp

variable [Fintype Loc] [DecidableEq Loc] [Fintype Ω] [DecidableEq K]

/-- **Product bound for the delivered faults.** If every location of every attempt has rate at
most `pb` and every rejection budget is at most `q`, the delivered faults contain `T` with
probability at most `∏_{i ∈ slots of T} (∑_{j ≤ m} q ^ j) * pb ^ #(T ∩ slot i)`. -/
theorem pairMass_subset_delivered_le (a : FaultRecordLaw Loc Ω) (hc : c.Certifies a)
    {pb q : ℝ} (hpb : ∀ v j, a.rates (c.emb v j) ≤ pb)
    (hq : ∀ i j, a.budget (c.rejectWitness i j) ≤ q) (T : Finset X) :
    a.pairMass (fun F o => T ⊆ c.delivered F o) ≤
      ∏ i ∈ T.image c.slot, (∑ j : Fin (m + 1), q ^ j.val) *
        pb ^ #(T.filter fun v => c.slot v = i) := by
  classical
  set I := T.image c.slot with hI
  let Ti : K → Finset X := fun i => T.filter fun v => c.slot v = i
  -- choose the delivered attempt of every slot met by `T`
  let G : (I → Fin (m + 1)) → Finset Loc → Ω → Prop := fun ch F o =>
    ∀ i : I, c.Delivers i.val (ch i) o ∧ ∀ v ∈ Ti i.val, c.emb v (ch i) ∈ F
  have hcover : ∀ F o, 0 < a.joint F o → T ⊆ c.delivered F o → ∃ ch, G ch F o := by
    intro F o _ hT
    have hi : ∀ i : I, ∃ j, c.Delivers i.val j o ∧ ∀ v ∈ Ti i.val, c.emb v j ∈ F := by
      intro i
      obtain ⟨v₀, hv₀, hv₀i⟩ := mem_image.mp i.property
      obtain ⟨j, hj, -⟩ := (c.mem_delivered).mp (hT hv₀)
      refine ⟨j, hv₀i ▸ hj, fun v hv => ?_⟩
      obtain ⟨hvT, hvi⟩ := mem_filter.mp hv
      obtain ⟨j', hj', hF⟩ := (c.mem_delivered).mp (hT hvT)
      rw [hvi, ← hv₀i] at hj'
      rw [c.delivers_unique hj hj']
      exact hF
    choose ch hch using hi
    exact ⟨ch, hch⟩
  refine (a.pairMass_le_sum _ G hcover).trans ?_
  -- bound each alternative by the disjoint-witness product
  have hbound : ∀ ch : I → Fin (m + 1),
      a.pairMass (G ch) ≤ ∏ i : I, q ^ (ch i).val * pb ^ #(Ti i.val) := by
    intro ch
    let img : I → Finset Loc := fun i => (Ti i.val).image fun v => c.emb v (ch i)
    let Mal : I × Fin (m + 1) → Finset (Finset Loc) := fun x =>
      if x.2 < ch x.1 then c.rejectWitness x.1.val x.2
      else if x.2 = ch x.1 then {img x.1} else {∅}
    have hfit : ∀ x S, S ∈ Mal x → S ⊆ c.region x.1.val x.2 := by
      intro x S hS
      simp only [Mal] at hS
      split_ifs at hS with h1 h2
      · exact c.rejectFits _ _ S hS
      · rw [mem_singleton.mp hS, h2]
        intro l hl
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hl
        have := c.emb_mem v (ch x.1)
        rwa [(mem_filter.mp hv).2] at this
      · rw [mem_singleton.mp hS]
        exact empty_subset _
    have h1 : a.pairMass (G ch) ≤ ∏ x : I × Fin (m + 1), a.budget (Mal x) := by
      refine a.pairMass_le_prod univ Mal (G ch) fun F o hpos hG => ?_
      have hw : ∀ x : I × Fin (m + 1), ∃ S ∈ Mal x, S ⊆ F := by
        intro x
        simp only [Mal]
        split_ifs with h1 h2
        · exact hc F o x.1.val x.2 hpos ((hG x.1).1.1 x.2 h1)
        · refine ⟨img x.1, mem_singleton_self _, fun l hl => ?_⟩
          obtain ⟨v, hv, rfl⟩ := mem_image.mp hl
          exact (hG x.1).2 v hv
        · exact ⟨∅, mem_singleton_self _, empty_subset _⟩
      choose g hg using hw
      refine ⟨g, fun x _ => hg x, fun x _ y _ hxy => ?_⟩
      refine (c.separate _ _ _ _ ?_).mono (hfit x _ (hg x).1) (hfit y _ (hg y).1)
      intro he
      apply hxy
      obtain ⟨he1, he2⟩ := Prod.mk.inj he
      exact Prod.ext (Subtype.ext he1) he2
    refine h1.trans ?_
    rw [Fintype.prod_prod_type]
    refine prod_le_prod₀ (fun i _ => prod_nonneg fun j _ => a.budget_nonneg _) fun i _ => ?_
    -- one slot: the rejected attempts, the delivered one, and empty factors
    calc ∏ j : Fin (m + 1), a.budget (Mal (i, j))
        ≤ ∏ j : Fin (m + 1), ((if j < ch i then q else 1) *
            (if j = ch i then pb ^ #(Ti i.val) else 1)) := by
          refine prod_le_prod₀ (fun j _ => a.budget_nonneg _) fun j _ => ?_
          simp only [Mal]
          split_ifs with h1 h2 h2
          · exact absurd h2 (ne_of_lt h1)
          · rw [mul_one]; exact hq _ _
          · rw [one_mul]
            unfold FaultRecordLaw.budget
            rw [sum_singleton]
            calc ∏ l ∈ img i, a.rates l ≤ ∏ _l ∈ img i, pb := by
                  refine prod_le_prod₀ (fun l _ => a.stochastic.rate_nonneg l) fun l hl => ?_
                  obtain ⟨v, _, rfl⟩ := mem_image.mp hl
                  exact hpb v _
              _ = pb ^ #(Ti i.val) := by
                  rw [prod_const]
                  congr 1
                  refine card_image_of_injOn fun v hv v' hv' he => ?_
                  exact c.emb_inj v v' _ (by
                    rw [(mem_filter.mp (mem_coe.mp hv)).2, (mem_filter.mp (mem_coe.mp hv')).2])
                    he
          · simp [FaultRecordLaw.budget]
      _ = q ^ (ch i).val * pb ^ #(Ti i.val) := by
          rw [prod_mul_distrib, prod_ite_eq' univ (ch i), ite_eq_left (mem_univ _),
            prod_ite, prod_const_one, mul_one, prod_const]
          congr 2
          change #{j : Fin (m + 1) | j.val < (ch i).val} = (ch i).val
          rw [Fin.card_filter_val_lt, min_eq_right (ch i).isLt.le]
  calc ∑ ch : I → Fin (m + 1), a.pairMass (G ch)
      ≤ ∑ ch : I → Fin (m + 1), ∏ i : I, q ^ (ch i).val * pb ^ #(Ti i.val) :=
        sum_le_sum fun ch _ => hbound ch
    _ = ∏ i : I, ∑ j : Fin (m + 1), q ^ j.val * pb ^ #(Ti i.val) :=
        (Fintype.prod_sum fun (i : I) (j : Fin (m + 1)) => q ^ j.val * pb ^ #(Ti i.val)).symm
    _ = ∏ i ∈ I, (∑ j : Fin (m + 1), q ^ j.val) * pb ^ #(Ti i) := by
        rw [← prod_coe_sort I]
        refine prod_congr rfl fun i _ => ?_
        rw [sum_mul]

/-- The joint law of the delivered faults and the record. -/
noncomputable def deliveredJoint (a : FaultRecordLaw Loc Ω) (D : Finset X) (o : Ω) : ℝ := by
  classical
  exact ∑ F with c.delivered F o = D, a.joint F o

omit [DecidableEq K] in
theorem sum_filter_deliveredJoint (a : FaultRecordLaw Loc Ω) (P : Finset X → Prop)
    [DecidablePred P] :
    ∑ D with P D, ∑ o, c.deliveredJoint a D o = a.pairMass (fun F o => P (c.delivered F o)) := by
  classical
  unfold deliveredJoint FaultRecordLaw.pairMass
  rw [sum_comm]
  have h : ∀ o : Ω, ∑ D with P D, ∑ F with c.delivered F o = D, a.joint F o =
      ∑ F with P (c.delivered F o), a.joint F o := by
    intro o
    rw [sum_fiberwise_eq_sum_filter]
    congr 1
    ext F
    simp
  simp_rw [h, sum_filter]
  exact sum_comm

omit [DecidableEq K] in
private theorem sum_fin_pow_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∑ j : Fin (m + 1), q ^ j.val ≤ 1 / (1 - q) := by
  have h := sum_range_pow_mul_le zero_le_one hq0 hq1 (m + 1)
  simp only [mul_one] at h
  rwa [Fin.sum_univ_eq_sum_range (fun j => q ^ j) (m + 1)]

omit [DecidableEq K] in
/-- **Delivered faults are local stochastic** (the positive counterpart of
`FTQCLean.Postselection.globalPostselection_nogo`; it answers, for local retry, the concern of
Aliferis-Gottesman-Preskill, quant-ph/0703264, Section 3, that conditioning on acceptance could
boost fault paths). Under one local stochastic law for all slots, attempts and records, if
every rejection is witnessed in its own attempt with budget at most `q < 1`, and every location
of every attempt has rate at most `pb`, then the delivered fault set is local stochastic with
rate `pb / (1 - q)`, whatever the number `m + 1` of attempts. -/
theorem isLocalStochastic_delivered [DecidableEq X] (a : FaultRecordLaw Loc Ω) (hc : c.Certifies a)
    {pb q : ℝ} (hpb0 : 0 ≤ pb) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hpb : ∀ v j, a.rates (c.emb v j) ≤ pb)
    (hq : ∀ i j, a.budget (c.rejectWitness i j) ≤ q) :
    IsLocalStochastic (fun D => ∑ o, c.deliveredJoint a D o) (fun _ => pb / (1 - q)) where
  nonneg D := by
    classical
    exact sum_nonneg fun o _ => sum_nonneg fun F _ => a.joint_nonneg F o
  sum_eq_one := by
    classical
    have h := c.sum_filter_deliveredJoint a (fun _ => True)
    simp only [filter_true] at h
    rw [h]
    unfold FaultRecordLaw.pairMass
    simp only [filter_true]
    exact a.stochastic.sum_eq_one
  sum_superset_le T := by
    classical
    rw [c.sum_filter_deliveredJoint a (T ⊆ ·)]
    refine (c.pairMass_subset_delivered_le a hc hpb hq T).trans ?_
    have h1q : 0 < 1 - q := sub_pos.mpr hq1
    have hS := sum_fin_pow_le (m := m) hq0 hq1
    have hr0 : 0 ≤ pb / (1 - q) := div_nonneg hpb0 h1q.le
    calc ∏ i ∈ T.image c.slot, (∑ j : Fin (m + 1), q ^ j.val) *
          pb ^ #(T.filter fun v => c.slot v = i)
        ≤ ∏ i ∈ T.image c.slot, (pb / (1 - q)) ^ #(T.filter fun v => c.slot v = i) := by
          refine prod_le_prod₀ (fun i _ => mul_nonneg (sum_nonneg fun j _ => pow_nonneg hq0 _)
            (pow_nonneg hpb0 _)) fun i hi => ?_
          obtain ⟨v, hv, rfl⟩ := mem_image.mp hi
          have hn : #(T.filter fun v' => c.slot v' = c.slot v) ≠ 0 :=
            Finset.card_ne_zero.mpr ⟨v, by simp [hv]⟩
          set n := #(T.filter fun v' => c.slot v' = c.slot v)
          calc (∑ j : Fin (m + 1), q ^ j.val) * pb ^ n ≤ 1 / (1 - q) * pb ^ n :=
                mul_le_mul_of_nonneg_right hS (pow_nonneg hpb0 _)
            _ = pb ^ n / (1 - q) := by ring
            _ ≤ pb ^ n / (1 - q) ^ n :=
                div_le_div_of_nonneg_left (pow_nonneg hpb0 _) (pow_pos h1q n)
                  (pow_le_of_le_one h1q.le (by linarith) hn)
            _ = (pb / (1 - q)) ^ n := (div_pow pb (1 - q) n).symm
      _ = ∏ v ∈ T, pb / (1 - q) := by
          rw [← prod_fiberwise_of_maps_to (g := c.slot) (t := T.image c.slot)
            (fun v hv => mem_image_of_mem _ hv)]
          refine prod_congr rfl fun i _ => ?_
          rw [prod_const]

omit [DecidableEq K] in
/-- **The delivered faults and the record form a new fault-record law** on the virtual
locations, with rate `pb / (1 - q)`. Its records are the same; a later level of postselection
reads them, so the theorem iterates (nested postselection). -/
noncomputable def deliveredLaw [DecidableEq X] (a : FaultRecordLaw Loc Ω) (hc : c.Certifies a)
    {pb q : ℝ} (hpb0 : 0 ≤ pb) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hpb : ∀ v j, a.rates (c.emb v j) ≤ pb)
    (hq : ∀ i j, a.budget (c.rejectWitness i j) ≤ q) : FaultRecordLaw X Ω where
  joint := c.deliveredJoint a
  rates := fun _ => pb / (1 - q)
  joint_nonneg D o := by
    classical
    exact sum_nonneg fun F _ => a.joint_nonneg F o
  stochastic := c.isLocalStochastic_delivered a hc hpb0 hq0 hq1 hpb hq

/-- The single-fault rejection witness: a check of an attempt rejects only if some location of
the attempt is faulty. Its budget is the sum of the rates of the attempt. -/
theorem budget_powersetCard_one_le (a : FaultRecordLaw Loc Ω) (R : Finset Loc) {pb : ℝ}
    (hpb : ∀ l ∈ R, a.rates l ≤ pb) : a.budget (R.powersetCard 1) ≤ #R * pb := by
  unfold FaultRecordLaw.budget
  rw [powersetCard_one, sum_map]
  simp only [Function.Embedding.coeFn_mk, prod_singleton]
  calc ∑ l ∈ R, a.rates l ≤ ∑ _l ∈ R, pb := sum_le_sum hpb
    _ = #R * pb := by rw [sum_const, nsmul_eq_mul]

end RetrySlots

/-- **Rates of nested postselection.** If level `k` has rate `p / (1 - k N p)` and each attempt
has `N` locations with single-fault rejection witnesses, level `k + 1` has rate
`p / (1 - (k + 1) N p)`: after `k` nested levels the rate is `p / (1 - k N p)`. -/
theorem nested_rate_step {p N : ℝ} (k : ℕ) (h : (k + 1) * N * p < 1) (hp : 0 ≤ p) (hN : 0 ≤ N) :
    p / (1 - k * N * p) / (1 - N * (p / (1 - k * N * p))) = p / (1 - (k + 1) * N * p) := by
  have h1 : 0 < 1 - k * N * p := by nlinarith [mul_nonneg hN hp]
  have e : 1 - N * (p / (1 - k * N * p)) = (1 - (k + 1) * N * p) / (1 - k * N * p) := by
    have hm : N * (p / (1 - k * N * p)) * (1 - k * N * p) = N * p := by
      rw [mul_assoc, div_mul_cancel₀ p h1.ne']
    rw [eq_div_iff h1.ne', sub_mul, hm]
    ring
  rw [e, div_div_div_cancel_right₀ h1.ne']

end FTQCLean
