/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.PermutationCat.Syndrome
import FTQCLean.FT.Decoding.PairedRecords

/-!
# Destructive memory readout with random cat flags

For one basis sector the decoder needs just the individual comparison flags of
the spreading cats, the sensing checks' raw reports, and the measured data word.
The terminal syndrome is computed from this word. No error-free quantum
syndrome round is needed at the end. The final data measurement errors must
then be included among the data-site faults, as made explicit below.

Recovery uses a minimum-cost explanation of the observations. Its guarantee is
simultaneous for all choices of histories on a fixed fault set. This file gives
the deterministic interface between the physical histories and the stochastic
bound in `PermutationSyndrome`.
-/

open Finset Matrix Equiv

namespace PermutationCat.Syndrome

variable {K Q : Type} {T : ℕ}

theorem atTime_add (t : Fin (T + 1)) (x y : K → F2) :
    atTime t (x + y) = atTime t x + atTime t y := by
  funext d
  by_cases h : d.1 = t <;> simp [atTime, h]

theorem atTime_sum {I : Type} [Fintype I] (t : Fin (T + 1)) (x : I → K → F2) :
    ∑ i, atTime t (x i) = atTime t (∑ i, x i) := by
  funext d
  by_cases h : d.1 = t <;> simp [atTime, h, Finset.sum_apply]

/-- Differences of the raw syndrome words. The implicit left boundary is zero.
At the right boundary add the checksum of the measured data. -/
def differences (m : Fin T → K → F2) (terminal : K → F2) : Detector K T → F2 :=
  (∑ t : Fin T, (atTime t.castSucc (m t) + atTime t.succ (m t))) +
    atTime (Fin.last T) terminal

/-- Early sampling of an error type that occurs after the sensing measurements,
or late sampling for errors that occur before them. -/
def sample {Y : Type} (late : Bool) (v : Fin (T + 1) → Y) (t : Fin T) : Y :=
  if late then v t.castSucc else v t.succ

private theorem differences_eq (late : Bool) {v : Fin (T + 1) → K → F2}
    (h0 : v 0 = 0) (m : Fin T → K → F2) :
    differences (fun t => sample late v t + m t) (v (Fin.last T)) =
      ∑ t : Fin T, (atTime (stamp late t) (v t.castSucc + v t.succ) +
        atTime t.castSucc (m t) + atTime t.succ (m t)) := by
  have h := (Fin.sum_univ_succ (fun t => atTime t (v t))).symm.trans
    (Fin.sum_univ_castSucc (fun t => atTime t (v t)))
  rw [h0, show atTime (0 : Fin (T + 1)) (0 : K → F2) = 0 by
    funext d; simp [atTime], zero_add] at h
  have h' := congrArg (fun x => x + atTime (Fin.last T) (v (Fin.last T))) h
  simp only [add_assoc, F2.vec_add_self, add_zero] at h'
  cases late
  · simp only [differences, stamp, sample, Bool.false_eq_true, ite_false, atTime_add,
      sum_add_distrib]
    rw [← h']
    abel
  · simp only [differences, stamp, sample, ite_true, atTime_add, sum_add_distrib]
    rw [h]
    abel

/-- The difference of the first and last word is the sum of changes at cuts. -/
theorem telescope {v : Fin (T + 1) → Q → F2} {e : Fin T → Q → F2}
    (h : ∀ t, v t.succ = v t.castSucc + e t) :
    v (Fin.last T) = v 0 + ∑ t, e t := by
  have ht := (Fin.sum_univ_castSucc v).symm.trans (Fin.sum_univ_succ v)
  simp_rw [h] at ht
  rw [sum_add_distrib, ← add_assoc, add_comm (v 0), add_assoc, add_right_inj] at ht
  exact ht

variable {J O V : Type} {r : ℕ} [Fintype J] [Fintype K] [Fintype O] [Fintype Q]
  {P : DistProblem K O Q} {A : Matrix J Q F2} {a : Ports A V} {p : Fin r → Perm V}
  {z : Flags J V r T}

/-- The hidden data change in a round, up to arbitrary full spreading rows. -/
def stepData (x : ∀ i, Choice p a P z i) (t : Fin T) :=
  ∑ g, (x (t, g)).val.data

/-- The net report disturbance. This need not be independent of the data. -/
def stepMask (x : ∀ i, Choice p a P z i) (t : Fin T) :=
  ∑ g, (x (t, g)).val.mask

/-- A history leading from a classical basis word to raw data and check
measurements. The measured word is `v (Fin.last T)`. -/
structure Trace (late : Bool) (x : ∀ i, Choice p a P z i)
    (v : Fin (T + 1) → Q → F2) (m : Fin T → K → F2) : Prop where
  init : P.H *ᵥ v 0 = 0
  step : ∀ t, v t.succ = v t.castSucc + stepData x t
  read : ∀ t, m t = P.H *ᵥ sample late v t + stepMask x t

variable [Fintype V] [DecidableEq J] [DecidableEq K] [DecidableEq Q] [DecidableEq V]
  {x : ∀ i, Choice p a P z i} {late : Bool} {v : Fin (T + 1) → Q → F2}
  {m : Fin T → K → F2}

omit [Fintype V] [DecidableEq J] [DecidableEq K] [DecidableEq Q] [DecidableEq V] in
theorem Trace.terminal (h : Trace late x v m) : v (Fin.last T) = v 0 + total x := by
  rw [total, Fintype.sum_prod_type]
  exact telescope h.step

/-- Raw observations give precisely the shared detector word of the model. -/
theorem Trace.record (h : Trace late x v m) (hp : PermutationExpansion.Expands p)
    (ha : Harmless P A) :
    (model hp ha a late z).record x = differences m (P.H *ᵥ v (Fin.last T)) := by
  let S (t : Fin (T + 1)) := P.H *ᵥ v t
  have hm : m = fun t => sample late S t + stepMask x t := by
    funext t
    rw [h.read]
    cases late <;> rfl
  have he (t : Fin T) : S t.castSucc + S t.succ = P.H *ᵥ stepData x t := by
    simp only [S, h.step, Matrix.mulVec_add, ← add_assoc, F2.vec_add_self, zero_add]
  rw [hm, differences_eq late (v := S) h.init]
  change (∑ i, changes P late i.1 (x i).val) = _
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun t _ => ?_
  rw [he, stepData, stepMask, Matrix.mulVec_sum]
  simp only [changes, sum_add_distrib, atTime_sum]

/-- A Pauli frame from the private flags, raw reports and a terminal
syndrome. The value on an unattainable shared record is irrelevant. -/
noncomputable def estimate (hp : PermutationExpansion.Expands p) (ha : Harmless P A)
    (a : Ports A V) (late : Bool) (z : Flags J V r T) (m : Fin T → K → F2)
    (terminal : K → F2) : Q → F2 := by
  classical
  let R := model hp ha a late z
  let s := differences m terminal
  exact if h : ∃ y, R.record y = s then total (R.decode s h) else 0

/-- A deterministic recovery function of the raw observation string only. -/
noncomputable def recover (hp : PermutationExpansion.Expands p) (ha : Harmless P A)
    (a : Ports A V) (late : Bool) (z : Flags J V r T) (m : Fin T → K → F2)
    (b : Q → F2) : Q → F2 :=
  b + estimate hp ha a late z m (P.H *ᵥ b)

/-- A fixed public transcript and terminal checksum suffice for recovery.
This hypothesis permits errors on different transcripts of the same fault set. -/
theorem Trace.recover_record (h : Trace late x v m) (hp : PermutationExpansion.Expands p)
    (ha : Harmless P A) {F : Finset (Site J K Q V r T)}
    (hx : (model hp ha a late z).Fits x F)
    (hgood : ¬ (model hp ha a late z).Mismatch F (differences m (P.H *ᵥ v (Fin.last T)))) :
    P.L *ᵥ (Syndrome.recover hp ha a late z m (v (Fin.last T)) + v 0) = 0 := by
  classical
  let R := model hp ha a late z
  let s := differences m (P.H *ᵥ v (Fin.last T))
  have hz : ∃ y, R.record y = s := ⟨x, h.record hp ha⟩
  let y := R.decode s hz
  have hl : R.label x = R.label y :=
    not_not.mp fun hne => hgood ⟨x, hx, h.record hp ha, hne⟩
  rw [show Syndrome.recover hp ha a late z m (v (Fin.last T)) = v (Fin.last T) + total y by
    unfold Syndrome.recover estimate
    exact congrArg (v (Fin.last T) + ·) (dite_eq_left hz)]
  change (model hp ha a late z).label x = (model hp ha a late z).label y at hl
  rw [label_total, label_total] at hl
  rw [h.terminal, add_assoc (v 0), add_comm _ (v 0), ← add_assoc, F2.vec_add_self,
    zero_add, Matrix.mulVec_add, F2.vec_add_eq_zero_iff]
  exact hl

/-- Outside the fault-set failure event of `risk`, recovery preserves every
logical bit. This holds simultaneously for all attainable measurement records
on the given set and all initial words of zero syndrome. -/
theorem Trace.recover (h : Trace late x v m) (hp : PermutationExpansion.Expands p)
    (ha : Harmless P A) {F : Finset (Site J K Q V r T)}
    (hx : (model hp ha a late z).Fits x F) (hgood : ¬ (model hp ha a late z).Failure F) :
    P.L *ᵥ (Syndrome.recover hp ha a late z m (v (Fin.last T)) + v 0) = 0 :=
  h.recover_record hp ha hx fun hm => hgood hm.failure

variable {F : Finset (Site J K Q V r T)}

/-- Faults on a particular cat or data site, in local coordinates. -/
noncomputable def localSet (F : Finset (Site J K Q V r T)) (i : Node J K Q T) :=
  F.preimage (tag i) (tag i).injective.injOn

omit [Fintype J] [Fintype K] [Fintype Q] [Fintype V] [DecidableEq J]
  [DecidableEq K] [DecidableEq Q] [DecidableEq V] in
@[simp] theorem mem_localSet {i : Node J K Q T} {l : Loc V r} :
    l ∈ localSet F i ↔ (i, l) ∈ F := by
  rw [localSet, mem_preimage]
  rfl

/-- The wire equations in one basis. On each clean wire the data changes
by the controls of spreading cats incident to that wire. A sensing check
with clean ancillas and clean incident wires reports the correct parity.
On the other wires or reports there is no constraint.

For errors affecting the final data measurement, mark the corresponding
data sites of the last round faulty. A faulty sensor alone does not
authorize changing incident data. -/
structure Run (p : Fin r → Perm V) (a : Ports A V) (P : DistProblem K O Q)
    (late : Bool) (F : Finset (Site J K Q V r T)) (z : Flags J V r T)
    (v : Fin (T + 1) → Q → F2) (m : Fin T → K → F2) : Prop where
  init : P.H *ᵥ v 0 = 0
  write : ∀ t : Fin T, ∃ X : J → Path V r,
    (∀ j, Consistent p (z t j) (localSet F (t, .inl j)) (X j)) ∧
    ∀ q, localSet F (t, .inr (.inl q)) = ∅ →
      v t.succ q = v t.castSucc q + ∑ j, spread a j (out (X j)) q
  read : ∀ t k, localSet F (t, .inr (.inr k)) = ∅ →
    (∀ q, P.H k q ≠ 0 → localSet F (t, .inr (.inl q)) = ∅) →
      m t k = (P.H *ᵥ sample late v t) k

omit [Fintype V] [DecidableEq J] [DecidableEq K] [DecidableEq Q] [DecidableEq V] in
/-- Attribute a disturbed report either to its own sensor or to one of
the faulty incident data wires. -/
private theorem Run.attribute (h : Run p a P late F z v m) (t : Fin T) (k : K) :
    ∃ u : Q ⊕ K, m t k ≠ (P.H *ᵥ sample late v t) k →
      localSet F (t, .inr u) ≠ ∅ ∧
      (∀ q, u = .inl q → P.H k q ≠ 0) ∧ ∀ k', u = .inr k' → k = k' := by
  classical
  by_cases hq : ∃ q, P.H k q ≠ 0 ∧ localSet F (t, .inr (.inl q)) ≠ ∅
  · obtain ⟨q, hq, hf⟩ := hq
    exact ⟨.inl q, fun _ => ⟨hf, by simpa using hq, by simp⟩⟩
  push Not at hq
  exact ⟨.inr k, fun hm => ⟨fun hf => hm (h.read t k hf hq), by simp, by simp⟩⟩

/-- The clean wire equations suffice to produce a feasible history.
Each physical site is charged at most once even if it changes many reports. -/
theorem Run.trace (h : Run p a P late F z v m) (hp : PermutationExpansion.Expands p)
    (ha : Harmless P A) :
    ∃ x, Trace late x v m ∧ (model hp ha a late z).Fits x F := by
  choose X hX hw using h.write
  choose owner ho using h.attribute
  let diff (t : Fin T) (k : K) := m t k + (P.H *ᵥ sample late v t) k
  let mask (t : Fin T) (u : Q ⊕ K) (k : K) := if u = owner t k then diff t k else 0
  have hm (t : Fin T) (u : Q ⊕ K) (k : K) (hne : mask t u k ≠ 0) :
      localSet F (t, .inr u) ≠ ∅ ∧
      (∀ q, u = .inl q → P.H k q ≠ 0) ∧ ∀ k', u = .inr k' → k = k' := by
    have hu : u = owner t k := by by_contra hu; simp [mask, hu] at hne
    subst u
    exact ho t k fun he => hne (by simp [mask, diff, he, F2.add_self])
  have hzero (t : Fin T) (u : Q ⊕ K) (hf : localSet F (t, .inr u) = ∅) :
      mask t u = 0 :=
    funext fun k => not_not.mp fun hne => (hm t u k hne).1 hf
  let s (t : Fin T) := ∑ j, spread a j (out (X t j))
  let err (t : Fin T) (q : Q) := v t.succ q + (v t.castSucc q + s t q)
  let data (t : Fin T) : (J ⊕ Q ⊕ K) → Q → F2 :=
    Sum.elim (fun j => spread a j (out (X t j)))
      (Sum.elim (fun q => Pi.single q (err t q)) (fun _ => 0))
  let y (i : Node J K Q T) : Action Q K V r :=
    ⟨localSet F i, data i.1 i.2, Sum.elim (fun _ => 0) (mask i.1) i.2⟩
  have hy (i : Node J K Q T) : Allows p a P z i (y i) := by
    rcases i with ⟨t, j | q | k⟩
    · exact ⟨rfl, X t j, hX t j, rfl⟩
    · refine ⟨fun hf => ⟨?_, hzero t (.inl q) hf⟩, ?_, ?_⟩
      · have he : err t q = 0 := by
          simp only [err, hw t q hf, s, Finset.sum_apply, F2.add_self]
        change (Pi.single q (err t q) : Q → F2) = 0
        simp [he]
      · intro q' hq'
        exact Pi.single_eq_of_ne hq' _
      · exact fun k hk => not_not.mp fun hne => (hm t (.inl q) k hne).2.1 q rfl hk
    · exact ⟨rfl, hzero t (.inr k), fun k' hk' =>
        not_not.mp fun hne => hk' ((hm t (.inr k) k' hne).2.2 k rfl)⟩
  let x (i : Node J K Q T) : Choice p a P z i := ⟨y i, hy i⟩
  refine ⟨x, ⟨h.init, ?_, ?_⟩, ?_⟩
  · intro t
    funext q
    change v t.succ q = (v t.castSucc + ∑ g, data t g) q
    simp only [data, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.add_apply,
      Finset.sum_apply, sum_const_zero, add_zero]
    simp only [Pi.single_apply, sum_ite_eq, mem_univ, ite_true, err, s, Finset.sum_apply]
    rw [← add_assoc, add_comm (v t.succ q), ← add_assoc, F2.add_self, zero_add]
  · intro t
    funext k
    change m t k = (P.H *ᵥ sample late v t +
      ∑ g : J ⊕ Q ⊕ K, Sum.elim (fun _ => 0) (mask t) g) k
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, sum_const_zero, zero_add,
      Pi.add_apply, Finset.sum_apply, mask, sum_ite_eq', mem_univ, ite_true, diff]
    rw [add_comm (m t k), ← add_assoc, F2.add_self, zero_add]
  · intro i l hl
    change l ∈ (localSet F i).map (tag i) at hl
    obtain ⟨l', hl', rfl⟩ := mem_map.mp hl
    exact mem_localSet.mp hl'

theorem Run.compatible (h : Run p a P late F z v m) (hp : PermutationExpansion.Expands p)
    (ha : Harmless P A) :
    (model hp ha a late z).Compatible F (differences m (P.H *ᵥ v (Fin.last T))) := by
  obtain ⟨x, ht, hx⟩ := h.trace hp ha
  exact ⟨x,hx,ht.record hp ha⟩

theorem Run.recover_record (h : Run p a P late F z v m) (hp : PermutationExpansion.Expands p)
    (ha : Harmless P A)
    (hg : ¬ (model hp ha a late z).Mismatch F (differences m (P.H *ᵥ v (Fin.last T)))) :
    P.L *ᵥ (Syndrome.recover hp ha a late z m (v (Fin.last T)) + v 0) = 0 := by
  obtain ⟨x, ht, hx⟩ := h.trace hp ha
  exact ht.recover_record hp ha hx hg

theorem Run.recover (h : Run p a P late F z v m) (hp : PermutationExpansion.Expands p)
    (ha : Harmless P A) (hgood : ¬ (model hp ha a late z).Failure F) :
    P.L *ᵥ (Syndrome.recover hp ha a late z m (v (Fin.last T)) + v 0) = 0 := by
  obtain ⟨x, ht, hx⟩ := h.trace hp ha
  exact ht.recover hp ha hx hgood

/-- A readout error on any combination of logical bits requires at least
half the data distance in charged physical faults. -/
theorem Run.correct (h : Run p a P late F z v m) (hp : PermutationExpansion.Expands p)
    (ha : Harmless P A) {d : ℕ} (hd : P.DistGE d) (hf : 2 * #F < d) :
    P.L *ᵥ (Syndrome.recover hp ha a late z m (v (Fin.last T)) + v 0) = 0 := by
  apply h.recover hp ha
  rintro ⟨x, y, hx, hy, he, hne⟩
  exact hne ((model hp ha a late z).correct hd hy he hx hf)

/-- A bad fault set admits at least one allowed input, transcript and hidden
history giving an incorrect logical output. There are no distributional
assumptions on the outcomes conditional on a set of faults. -/
def ReadoutFailure (hp : PermutationExpansion.Expands p) (ha : Harmless P A)
    (a : Ports A V) (late : Bool) (F : Finset (Site J K Q V r T)) : Prop :=
  ∃ z v m, Run p a P late F z v m ∧
    P.L *ᵥ (recover hp ha a late z m (v (Fin.last T)) + v 0) ≠ 0

/-- Thus the finite-size estimate of `risk_le` controls destructive readout
in either basis, even with adversarial choices of hidden histories. -/
theorem prob_readoutFailure_le (hp : PermutationExpansion.Expands p) (ha : Harmless P A)
    (a : Ports A V) (late : Bool) {μ : Finset (Site J K Q V r T) → ℝ}
    (hμ : ∀ F, 0 ≤ μ F) [DecidablePred (ReadoutFailure hp ha a late (T := T))] :
    (∑ F with ReadoutFailure hp ha a late F, μ F) ≤ risk hp ha a late μ := by
  classical
  refine sum_le_sum_of_subset_of_nonneg ?_ fun F _ _ => hμ F
  intro F hF
  obtain ⟨z, v, m, h, hne⟩ := (mem_filter.mp hF).2
  exact mem_filter.mpr ⟨mem_univ _, z, not_not.mp fun hf => hne (h.recover hp ha hf)⟩

end PermutationCat.Syndrome
