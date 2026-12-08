/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.AddressedFaultSupport
import FTQCLean.FT.AharonovBenOr.PolynomialFeedbackCircuit

/-!
# The coordinate-local correction and replacement stage

This formalizes the terminal arithmetic of published §§4.10–4.11.
Each coordinate receives its own correction dit and reject
indicator, together with the corresponding site of the replacement
block. The local schedule either applies the correction or exchanges
the two data sites, and uncomputes a scratch qudit.

The supplied reports and replacement block are inputs to this substage.
The single-fault result is for faults inside this gate list.
-/

open Matrix ManyBody
open scoped Matrix

namespace FTQCLean.AharonovBenOr

variable {p : ℕ} [Fact p.Prime]

namespace FeedbackGate

variable {S : Type} [DecidableEq S]

/-- Every input/output port of this physical gate, including its controls. -/
def ports : FeedbackGate S p → Finset S
  | .shift t _ => {t}
  | .sum c t _ => {c, t}
  | .multiplyAdd l r t _ _ _ => {l, r, t}

omit [Fact p.Prime] in
theorem target_mem_ports (g : FeedbackGate S p) : g.target ∈ g.ports := by
  cases g <;> simp [ports, target]

private theorem offset_eq_on_ports (g : FeedbackGate S p) {x y : S → ZMod p}
    (h : ∀ s ∈ g.ports, x s = y s) : g.offset x = g.offset y := by
  cases g with
  | shift => rfl
  | sum c t hct => exact h c (by simp [ports])
  | multiplyAdd l r t hlr hlt hrt =>
    exact congrArg₂ (· * ·) (h l (by simp [ports])) (h r (by simp [ports]))

private theorem perm_eq_on_ports (g : FeedbackGate S p) {x y : S → ZMod p}
    (h : ∀ s ∈ g.ports, x s = y s) (s : S) (hs : s ∈ g.ports) :
    g.perm x s = g.perm y s := by
  by_cases ht : s = g.target
  · subst s
    simp only [perm_apply, Function.update_self]
    rw [h _ g.target_mem_ports, offset_eq_on_ports g h]
  · simpa only [perm_apply, Function.update_of_ne ht] using h s hs

theorem perm_apply_of_notMem_ports (g : FeedbackGate S p) (x : S → ZMod p)
    (s : S) (hs : s ∉ g.ports) : g.perm x s = x s := by
  have ht : s ≠ g.target := fun h => hs (h ▸ g.target_mem_ports)
  simp only [perm_apply, Function.update_of_ne ht]

variable [Fintype S]

/-- The connected ideal matrix acts as identity off the physical ports. -/
theorem permMatrix_supported (g : FeedbackGate S p) :
    ManyBody.IsSupportedOn (X := fun _ : S => ZMod p) (Qudit.permMatrix g.perm) g.ports := by
  constructor
  · intro y x ⟨s, hs, hne⟩
    apply ite_eq_right
    intro he
    exact hne ((congrFun he s).trans (g.perm_apply_of_notMem_ports x s hs))
  · intro y x y' x' hy hx ho ho'
    have heq {a b : S → ZMod p} (h : ∀ s ∉ g.ports, a s = b s) :
        a = g.perm b ↔ ∀ s ∈ g.ports, a s = g.perm b s := by
      refine ⟨fun he s _ => congrFun he s, fun hs => funext fun s => ?_⟩
      by_cases hm : s ∈ g.ports
      · exact hs s hm
      · exact (h s hm).trans (g.perm_apply_of_notMem_ports b s hm).symm
    simp only [Qudit.permMatrix_apply, heq ho, heq ho']
    apply ite_congr _ (fun _ => rfl) (fun _ => rfl)
    apply propext
    exact ⟨fun h s hs => (hy s hs).symm.trans ((h s hs).trans (g.perm_eq_on_ports hx s hs)),
      fun h s hs => (hy s hs).trans ((h s hs).trans (g.perm_eq_on_ports hx s hs).symm)⟩

/-- Retain the ports when passing the verified arithmetic gate to the
generic support calculus. -/
def addressed (g : FeedbackGate S p) : AddressedFaultSupport.Gate (fun _ : S => ZMod p) where
  ports := g.ports
  op := Qudit.permMatrix g.perm
  unitary := Qudit.permMatrix_mem_unitaryGroup _
  supported := g.permMatrix_supported

theorem eval_addressed (gs : List (FeedbackGate S p)) :
    AddressedFaultSupport.eval (gs.map addressed) = Qudit.permMatrix (schedulePerm gs) := by
  induction gs with
  | nil =>
    ext x y
    simp only [List.map_nil, AddressedFaultSupport.eval, schedulePerm, Qudit.permMatrix_apply,
      Matrix.one_apply, Equiv.refl_apply]
    by_cases h : x = y <;> simp [h]
  | cons g gs ih =>
    rw [List.map_cons, AddressedFaultSupport.eval, ih]
    ext x y
    change (Qudit.permMatrix (schedulePerm gs) * Qudit.permMatrix g.perm) x y = _
    rw [Qudit.mul_permMatrix_apply]
    rfl

end FeedbackGate

namespace CoordinateRecovery

open FeedbackGate

/-- Five distinct sites for each output coordinate. The replacement
coordinate is a physical member of the supplied replacement block. -/
inductive Port
  | data | replacement | correction | reject | work
  deriving DecidableEq

instance : Fintype Port where
  elems := {.data, .replacement, .correction, .reject, .work}
  complete s := by cases s <;> simp

abbrev Site (I : Type) := I × Port
abbrev Basis (I : Type) (p : ℕ) := Site I → ZMod p

variable {I : Type} [DecidableEq I]

private def addGate (i : I) (c t : Port) (h : c ≠ t) : FeedbackGate (Site I) p :=
  .sum (i, c) (i, t) (fun he => h (congrArg Prod.snd he))

private def productGate (i : I) (a b t : Port) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    FeedbackGate (Site I) p :=
  .multiplyAdd (i, a) (i, b) (i, t) (fun h => hab (congrArg Prod.snd h))
    (fun h => hat (congrArg Prod.snd h)) (fun h => hbt (congrArg Prod.snd h))

/-- Add (1 - reject) * correction. The control dits are retained. -/
private def guardedAdd (i : I) : List (FeedbackGate (Site I) p) :=
  [addGate i .correction .data (by decide)] ++
    undoSchedule [productGate i .reject .correction .data (by decide) (by decide) (by decide)]

/-- Form reject * (data - replacement) on the work site. A second
application after the two data updates uncomputes it on binary flags. -/
private def difference (i : I) : List (FeedbackGate (Site I) p) :=
  [productGate i .reject .data .work (by decide) (by decide) (by decide)] ++
    undoSchedule [productGate i .reject .replacement .work (by decide) (by decide) (by decide)]

/-- The published correction and conditional exchange at one coordinate.
Inverse additions are expanded into native gates by `undoSchedule`. -/
def laneSchedule (i : I) : List (FeedbackGate (Site I) p) :=
  guardedAdd i ++ difference i ++ undoSchedule [addGate i .work .data (by decide)] ++
    [addGate i .work .replacement (by decide)] ++ difference i

private theorem guardedAdd_apply (i : I) (x : Basis I p) :
    schedulePerm (guardedAdd i) x =
      Function.update x (i, .data)
        (x (i, .data) + x (i, .correction) - x (i, .reject) * x (i, .correction)) := by
  simp [guardedAdd, addGate, productGate, schedulePerm_undoSchedule,
    schedulePerm, target, offset]

private theorem difference_apply (i : I) (x : Basis I p) :
    schedulePerm (difference i) x =
      Function.update x (i, .work)
        (x (i, .work) + x (i, .reject) * (x (i, .data) - x (i, .replacement))) := by
  simp [difference, productGate, schedulePerm_undoSchedule,
    schedulePerm, target, offset, mul_sub, add_sub_assoc]

private theorem laneSchedule_formula (i : I) (x : Basis I p) :
    let r := x (i, .reject)
    let z := x (i, .replacement)
    let d := x (i, .data) + x (i, .correction) - r * x (i, .correction)
    let w := x (i, .work) + r * (d - z)
    schedulePerm (laneSchedule i) x =
      Function.update (Function.update (Function.update x (i, .data) (d - w))
        (i, .replacement) (z + w)) (i, .work) (w + r * ((d - w) - (z + w))) := by
  simp only [laneSchedule, addGate, List.append_assoc, List.cons_append, List.nil_append,
    schedulePerm_append, guardedAdd_apply, difference_apply, ne_eq, Prod.mk.injEq, reduceCtorEq,
    and_false, not_false_eq_true, Function.update_of_ne, Function.update_self, schedulePerm,
    schedulePerm_undoSchedule, Equiv.trans_refl, perm_symm_apply, target, offset, Equiv.trans_apply,
    perm_apply]
  funext s
  by_cases h : s = (i, .work)
  · subst s
    simp
  · by_cases h' : s = (i, .replacement)
    · subst s
      simp
    · by_cases hd : s = (i, .data)
      · subst s
        simp
      · simp [h, h', hd]

/-- With no rejection, install the supplied correction. The zero work
site and every other input site are restored exactly. -/
theorem laneSchedule_accept (i : I) (x : Basis I p)
    (hr : x (i, .reject) = 0) (hw : x (i, .work) = 0) :
    schedulePerm (laneSchedule i) x =
      Function.update x (i, .data) (x (i, .data) + x (i, .correction)) := by
  rw [laneSchedule_formula]
  simp only [hr, hw, zero_mul, sub_zero, add_zero]
  funext s
  by_cases h : s = (i, .work)
  · subst s
    simp [hw]
  · by_cases h' : s = (i, .replacement)
    · subst s
      simp
    · simp [h, h']

/-- With rejection, exchange data with the supplied replacement.
This is a coherent exchange even when the replacement block is entangled. -/
theorem laneSchedule_reject (i : I) (x : Basis I p)
    (hr : x (i, .reject) = 1) (hw : x (i, .work) = 0) :
    schedulePerm (laneSchedule i) x =
      Function.update (Function.update x (i, .data) (x (i, .replacement)))
        (i, .replacement) (x (i, .data)) := by
  rw [laneSchedule_formula]
  have hw' : x (i, .data) - x (i, .replacement) +
      (x (i, .replacement) - x (i, .data)) = 0 := by abel
  simp only [hr, hw, one_mul, zero_add, add_sub_cancel_right, sub_sub_cancel, add_sub_cancel,
    hw']
  funext s
  by_cases h : s = (i, .work)
  · subst s
    simp [hw]
  · simp [h]


/-- All ports of one physical coordinate. -/
def laneSites (i : I) : Finset (Site I) := Finset.univ.image (fun t : Port => (i, t))

@[simp] theorem mem_laneSites (i : I) (s : Site I) : s ∈ laneSites i ↔ s.1 = i := by
  rcases s with ⟨j, t⟩
  simp [laneSites, eq_comm]

theorem disjoint_laneSites {i j : I} (h : i ≠ j) : Disjoint (laneSites i) (laneSites j) := by
  apply Finset.disjoint_left.mpr
  intro s hs ht
  exact h (((mem_laneSites i s).mp hs).symm.trans ((mem_laneSites j s).mp ht))

/-- Each lane contains exactly one kept data site. -/
theorem laneSites_data (i : I) :
    (laneSites i).filter (fun s => s.2 = .data) = {(i, .data)} := by
  ext s
  obtain ⟨j, t⟩ := s
  simp

omit [Fact p.Prime] in
private theorem addGate_ports_lane (i : I) (c t : Port) (hne : c ≠ t) :
    (addGate (p := p) i c t hne).ports ⊆ laneSites i := by
  intro s hs
  change s ∈ ({(i, c), (i, t)} : Finset (Site I)) at hs
  rcases Finset.mem_insert.mp hs with rfl | ht
  · simp
  · rw [Finset.mem_singleton.mp ht]
    simp

omit [Fact p.Prime] in
private theorem productGate_ports_lane (i : I) (a b t : Port)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    (productGate (p := p) i a b t hab hat hbt).ports ⊆ laneSites i := by
  intro s hs
  change s ∈ ({(i, a), (i, b), (i, t)} : Finset (Site I)) at hs
  rcases Finset.mem_insert.mp hs with rfl | hb
  · simp
  · rcases Finset.mem_insert.mp hb with rfl | ht
    · simp
    · rw [Finset.mem_singleton.mp ht]
      simp

private theorem undo_single_ports {S : Type} [DecidableEq S]
    (g h : FeedbackGate S p) (hh : h ∈ undoSchedule [g]) : h.ports = g.ports := by
  change h ∈ g.undo at hh
  cases g with
  | shift t a =>
    have he := List.mem_singleton.mp hh
    subst h
    rfl
  | sum c t hct =>
    have he := (List.mem_replicate.mp hh).2
    subst h
    rfl
  | multiplyAdd l r t hlr hlt hrt =>
    have he := (List.mem_replicate.mp hh).2
    subst h
    rfl

/-- Each primitive in the terminal lane uses only physical ports of that lane. -/
theorem laneSchedule_ports (i : I) (g : FeedbackGate (Site I) p)
    (hg : g ∈ laneSchedule i) : g.ports ⊆ laneSites i := by
  unfold laneSchedule guardedAdd difference at hg
  simp only [List.mem_append, List.mem_singleton] at hg
  rcases hg with (((((h | h) | (h | h)) | h) | h) | (h | h))
  all_goals
    first
    | subst g
      first | exact addGate_ports_lane _ _ _ _ | exact productGate_ports_lane _ _ _ _ _ _ _
    | rw [undo_single_ports _ _ h]
      first | exact addGate_ports_lane _ _ _ _ | exact productGate_ports_lane _ _ _ _ _ _ _

/-- The order is explicit. One ordinarily passes an enumeration containing
each output coordinate once. -/
def recoverySchedule (order : List I) : List (FeedbackGate (Site I) p) :=
  order.flatMap laneSchedule

private theorem laneSchedule_on_other (i : I) (x : Basis I p) (s : Site I)
    (hs : s.1 ≠ i) : schedulePerm (laneSchedule i) x s = x s := by
  rw [laneSchedule_formula]
  have h (t : Port) : s ≠ (i, t) := fun he => hs (congrArg Prod.fst he)
  simp only [Function.update_of_ne (h _)]

private theorem laneSchedule_eq_on_lane (i : I) {x y : Basis I p}
    (h : ∀ t : Port, x (i, t) = y (i, t)) (t : Port) :
    schedulePerm (laneSchedule i) x (i, t) = schedulePerm (laneSchedule i) y (i, t) := by
  rw [laneSchedule_formula, laneSchedule_formula]
  cases t <;> simp [h]

private theorem recoverySchedule_on_absent (order : List I) (i : I) (t : Port)
    (hi : i ∉ order) (x : Basis I p) :
    schedulePerm (recoverySchedule order) x (i, t) = x (i, t) := by
  induction order generalizing x with
  | nil => rfl
  | cons j js ih =>
    rw [recoverySchedule, List.flatMap_cons, schedulePerm_append]
    have hs : i ≠ j := fun h => hi (List.mem_cons.mpr (Or.inl h))
    rw [show js.flatMap laneSchedule = recoverySchedule js from rfl,
      ih (fun hh => hi (List.mem_cons_of_mem _ hh)), laneSchedule_on_other j _ (i, t) hs]

/-- A block schedule that visits each coordinate once acts on each lane
exactly as the isolated coherent correction/replacement. -/
theorem recoverySchedule_apply (order : List I) (hn : order.Nodup) (i : I)
    (hi : i ∈ order) (x : Basis I p) (t : Port) :
    schedulePerm (recoverySchedule order) x (i, t) = schedulePerm (laneSchedule i) x (i, t) := by
  induction order generalizing x with
  | nil => simp at hi
  | cons j js ih =>
    rw [recoverySchedule, List.flatMap_cons, schedulePerm_append]
    change schedulePerm (recoverySchedule js) (schedulePerm (laneSchedule j) x) (i, t) = _
    rcases List.mem_cons.mp hi with rfl | hi'
    · exact recoverySchedule_on_absent js i t (List.nodup_cons.mp hn).1 _
    · rw [ih (List.nodup_cons.mp hn).2 hi']
      apply laneSchedule_eq_on_lane
      exact fun u => laneSchedule_on_other j x (i, u)
        (fun he => (List.nodup_cons.mp hn).1 (he ▸ hi'))

variable [Fintype I]

/-- Retain each physical location and its ports in the matrix schedule. -/
def addressedSchedule (order : List I) :
    List (AddressedFaultSupport.Gate (fun _ : Site I => ZMod p)) :=
  (recoverySchedule order).map addressed

theorem addressedSchedule_eval (order : List I) :
    AddressedFaultSupport.eval (addressedSchedule (p := p) order) =
      Qudit.permMatrix (schedulePerm (recoverySchedule order)) :=
  eval_addressed _

private theorem addressedSchedule_ports (order : List I)
    {g : AddressedFaultSupport.Gate (fun _ : Site I => ZMod p)}
    (hg : g ∈ addressedSchedule order) : ∃ i ∈ order, g.ports ⊆ laneSites i := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hg
  obtain ⟨i, hi, hq'⟩ := List.mem_flatMap.mp hq
  exact ⟨i, hi, laneSchedule_ports i q hq'⟩

/-- One arbitrary local replacement Kraus operator inside this substage
becomes an output operator supported on one lane, hence on at most one
kept data site. The exact equation is on unnormalized joint amplitudes.
No assumption on the incoming reports or ideal input state is needed. -/
theorem addressedSchedule_one_fault (order : List I)
    (before after : List (AddressedFaultSupport.Gate (fun _ : Site I => ZMod p)))
    (g : AddressedFaultSupport.Gate (fun _ : Site I => ZMod p))
    (hsplit : addressedSchedule order = before ++ g :: after)
    (F : Matrix (Basis I p) (Basis I p) ℂ)
    (hF : F ∈ ManyBody.supportedOperators (fun _ : Site I => ZMod p) g.ports) :
    ∃ i ∈ order, ∃ E ∈ ManyBody.supportedOperators (fun _ : Site I => ZMod p) (laneSites i),
      AddressedFaultSupport.eval after * F * AddressedFaultSupport.eval before =
        E * AddressedFaultSupport.eval (addressedSchedule order) := by
  have hg : g ∈ addressedSchedule order := hsplit ▸ List.mem_append_right before List.mem_cons_self
  obtain ⟨i, hi, hports⟩ := addressedSchedule_ports order hg
  have hsuffix : ∀ q ∈ after, Disjoint (laneSites i) q.ports ∨ q.ports ⊆ laneSites i := by
    intro q hq
    have hmem : q ∈ addressedSchedule order :=
      hsplit ▸ List.mem_append_right before (List.mem_cons_of_mem g hq)
    obtain ⟨j, _, hJ⟩ := addressedSchedule_ports order hmem
    by_cases h : i = j
    · exact Or.inr (h ▸ hJ)
    · exact Or.inl (Finset.disjoint_of_subset_right hJ (disjoint_laneSites h))
  obtain ⟨E, hE, he⟩ := AddressedFaultSupport.replace_one before after g F hF
  exact ⟨i, hi, E, ManyBody.supportedOperators_mono
    (AddressedFaultSupport.forward_subset_of_closed after hports hsuffix) hE,
    he.trans (congrArg (fun gs => E * AddressedFaultSupport.eval gs) hsplit.symm)⟩

end CoordinateRecovery
end FTQCLean.AharonovBenOr
