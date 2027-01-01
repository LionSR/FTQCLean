/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Exposure.Threshold

/-!
# Thresholds with encoded quantum inputs

Measured outputs of a circuit whose inputs are encoded quantum states or internal preparations,
uniformly in the input state, with the cost of both boundary registers.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.Network.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script H S S}
    {P : Book G S m} {R : Reader G S m}

section

open PhysicalClock SignedClock RecordChronology

section

variable [DecidableEq J] [Fintype J] {u : Net G J A B} {p : J → Bool}

/-!
## Level reduction with an encoded input and a hidden auxiliary circuit
-/

theorem Watch.gain (t : Watch P c ℓ w u p (fun _ => Rule.zero)) :
    Gain (confine (u.events.filter p).toFinset t.marks) univ univ := by
  refine gain_internal fun a => ?_
  have h := t.charge a
  rw [heat_zero, Nat.add_zero] at h
  exact (Nat.le_add_right _ _).trans h

omit [Fintype J] in
theorem Watch.reduce {f : A → Rule J m 1} (t : Watch P c ℓ w u p f)
    (hc : Corrects c q v) (hl : 1 ≤ ℓ) (hk : ℓ ≤ q)
    (a : Record J m) (z : J → Bool) (hz : ∀ j ∈ u.events.filter p, z j = (t.marks j).run a)
    {M : Act Q (grid B S) (grid A S)} (hm : M ∈ (P.grow u).path (retain (child p) a))
    (i : (compareBlocks c v B).Index) :
    (compareBlocks c v B).op i * M * c.columns A ∈ u.path (retain p z) := by
  rw [compare_matrix, group_columns]
  exact (t.fits a z hz).val.remove
    (fun j => hc.use_reads ((upper hl _ _ _).trans hk) (i j))
    (fun _ => code_writes _ _) (blocks_mem hm)

def Trimmed (c : Code Q S) (v : Script H S S) (P : Book G S m)
    (u : Net G J A B) (p : J → Bool) (d : Chain m w r (univ : Finset J)) :=
  ∀ F, ∀ M ∈ (P.compile r u).path (retain (scope m r p) (flatten m r (marks F))),
    ∀ i j, (repeatedRead c v r B).op i * M * (repeatedEncode c r A).op j ∈
      u.path (retain p (bits (d.project F)))

theorem trimmed_recursion (hc : Corrects c q v) (hl : 1 < ℓ) (hk : ℓ ≤ q) (x : Q)
    (hp : Holds P c ℓ) (hs : P.Schedule d b) (hw : Bounded G w)
    (r : ℕ) (u : Net G J A B) (hd : (u.events.filter p).Nodup) :
    ∃ t : Chain m w r univ, Trimmed c v P u p t := by
  induction r generalizing J A B with
  | zero =>
    refine ⟨leaf _ _ _, ?_⟩
    intro F M hm i j
    rw [leaf_flags]
    let N : Act Q B A := M
    change (1 : Act Q B B) * N * (1 : Act Q A A) ∈ _
    rw [Matrix.one_mul, Matrix.mul_one]
    exact hm
  | succ r ih =>
    let t := watch x hl hp hw u p hd (fun _ => Rule.zero)
    obtain ⟨a, ha⟩ := ih (P.grow u) (grow_active hs _ hd)
    refine ⟨join t.gain a, ?_⟩
    intro F M hm i j
    rw [join_flags]
    have hi := ha (pull (SignedClock.regroup J m r) F)
    rw [regroup_marks] at hi
    have hu := t.reduce hc hl.le hk _
      (flags (confine (u.events.filter p).toFinset t.marks) _) (fun j hj => by
        rw [flags, confine_on (List.mem_toFinset.mpr hj)]) (hi M hm i.2 j.1) i.1
    exact reassociate _ _ _ _ _ hu

/-!
## Comparison on the full logical operator space
-/

section

variable [Nonempty Q] {t : Chain m w r (univ : Finset J)}
    {F : Finset (J × Address m r)}

theorem Trimmed.pure (h : Trimmed c v P u p t) (hu : u.Simple) (hF : t.project F = ∅)
    {K : Pull Q (region S r A) (region S r B)}
    (hk : K ∈ Network.cross ((P.compile r u).path
      (retain (scope m r p) (flatten m r (marks F))))) :
    ∃ z : ℂ, (repeatedEncode c r A).adjoint.map.comp
      (K.comp (repeatedRead c v r B).adjoint.map) = z • u.ideal.adjoint.map := by
  refine cross_pure u.ideal u.ideal_tp (Classical.arbitrary Q) u.ideal_mem (u.simple_thin hu)
    (cross_enclose _ _ ?_ hk)
  intro M hm i j
  have hh := h F M hm i j
  have he : retain p (bits (t.project F)) = fun _ => false := by
    funext j
    simp [retain, hF, bits]
  rwa [he] at hh

omit [DecidableEq J] [Fintype J] [Nonempty Q] in
theorem enclosed_scope (P : Book G S m) (hu : ∀ i ∈ u.events, p i) (r : ℕ) :
    ∀ i ∈ (P.compile r u).events, scope m r p i := by
  induction r generalizing J A B with
  | zero => exact hu
  | succ r ih =>
    exact ih (u := P.grow u) (p := child p) (fun i hi => hu _ (P.parent_mem u i hi))

/-- Every unital element of the full marked space acts on the encoded input as the ideal circuit.
A channel is not required, so linear comparison maps after restricting a noisy input to one basis
word are covered. -/
def Logical (c : Code Q S) (v : Script H S S) (P : Book G S m)
    (u : Net G J A B) (t : Chain m w r (univ : Finset J)) :=
  ∀ F, t.project F = ∅ → ∀ K : Pull Q (region S r A) (region S r B),
    K ∈ (P.compile r u).full (G.intact _) (flatten m r (marks F)) → K 1 = 1 →
      ∀ M : Act Q B B, (repeatedEncode c r A).adjoint.map
        (K ((repeatedRead c v r B).adjoint.map M)) = u.ideal.adjoint.map M

end

/-!
## Normalize by the identity and forget unobserved wires
-/

section

variable [Nonempty Q] {t : Chain m w r (univ : Finset J)} {D : Companion G}

theorem Trimmed.logical {y : Net G J A C} {o : B → C}
    (h : Trimmed c v P y p t) (hr : RecoveryRange c v)
    (hy : y.Simple) (hs : Shadow D id o u y) (ha : P.Aligned D)
    (hu : ∀ i ∈ u.events, p i) : Logical c v P u t := by
  intro F hF K hm ht M
  have hh := hs.compile ha r
  rw [regionMap_id] at hh
  rw [← full_restrict _ (enclosed_scope P hu r)] at hm
  obtain ⟨N, hn, he⟩ := hh.full (Classical.arbitrary Q) _ hm
  obtain ⟨z, hz⟩ := h.pure hy hF (Net.full_le _ _ hn)
  have h1 := he 1
  rw [expose_id] at h1
  rw [expose_one, ht] at h1
  have hi := LinearMap.congr_fun hz 1
  rw [LinearMap.comp_apply, LinearMap.comp_apply, pull_one _ (hr.repeatedRead_tp _ _), h1,
    pull_one _ (repeatedEncode_tp _ _ _), LinearMap.smul_apply, pull_one _ y.ideal_tp] at hi
  let x : Wire A Q := fun _ => Classical.arbitrary Q
  have hu : z = 1 := by
    have hdiag := congrArg (fun Z : Act Q A A => Z x x) hi
    simpa only [Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, mul_one] using hdiag.symm
  rw [hu, one_smul] at hz
  have hv := LinearMap.congr_fun hz (expose o M)
  have hm : Link id o u.ideal y.ideal := hs.extension.run _ _
  rwa [LinearMap.comp_apply, LinearMap.comp_apply, hr.repeated_link r (visible_injection hs),
    he, expose_id, hm, expose_id] at hv

theorem logical_recursion [Nonempty B] (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hl : 1 < ℓ) (hk : ℓ ≤ q) (hp : Holds P c ℓ) (hw : Bounded G w)
    (hs : P.Schedule d b) (ha : P.Aligned D) (r : ℕ)
    (hu : Completed D u) {o : B ↪ J} (hn : (Terminal.root G o).Paid u) :
    ∃ t : Chain m w r univ, Logical c v P u t := by
  let i := Classical.arbitrary B
  let p := fun j => decide (j ≠ o i)
  have hc' (j) (hj : j ∈ u.events) : p j := by
    change decide (j ≠ o i) = true
    exact decide_eq_true fun he => hn.fresh i (he ▸ hj)
  obtain ⟨_, _, y, hy, hx⟩ := hu
  obtain ⟨z, hz, hz', hm⟩ := hide_spares hx hy (o i) (by simp [p] : p (o i) = false)
  rw [List.filter_eq_self.mpr hc'] at hm
  obtain ⟨t, ht⟩ := trimmed_recursion hc hl hk (Classical.arbitrary Q) hp hs hw r z
    (p := p) (by rw [hm]; exact hn.once)
  exact ⟨t, ht.logical hr hz' hz ha hc'⟩

end

end

/-!
## Ordinary sparse recursion as a special case of the weighted chain
-/

section

variable [DecidableEq J] [Fintype J]

def twoMarks (j : J) : Rule J m 1 := Rule.fromSlot j (fun f => decide (1 < tally f))

theorem twoMarks_gain :
    Gain (confine univ (twoMarks (m := m) (J := J))) univ univ := by
  refine gain_internal fun a => ?_
  rw [paid, mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases h : 1 < tally (slot a i)
  · simpa [twoMarks, Rule.fromSlot, flags, h] using (show 2 ≤ tally (slot a i) from h)
  simp [twoMarks, Rule.fromSlot, flags, h]

def Ordinary (t : Chain m 1 r (univ : Finset J)) :=
  ∀ F, bits (t.project F) = fun j => Labels.bad 1 (marks F j)

theorem ordinary (m r : ℕ) (J : Type) [DecidableEq J] [Fintype J] :
    ∃ t : Chain m 1 r (univ : Finset J), Ordinary t := by
  induction r generalizing J with
  | zero =>
    exact ⟨leaf _ _ _, fun F => leaf_flags _ F⟩
  | succ r ih =>
    obtain ⟨t, ht⟩ := ih (J × Fin m)
    refine ⟨join twoMarks_gain t, fun F => ?_⟩
    rw [join_flags, ht, regroup_marks]
    funext j
    rw [flags, confine_on (mem_univ j)]
    rfl

theorem Ordinary.sparse {t : Chain m 1 r (univ : Finset J)} (h : Ordinary t)
    {F : Finset (J × Address m r)} (he : t.project F = ∅) :
    ∀ j, Labels.Sparse 1 (marks F j) := by
  intro j
  have hh := congrFun (h F) j
  rw [he] at hh
  exact hh.symm.trans (by simp [bits])

omit [Fintype J] [DecidableEq J] in
theorem entire (m r : ℕ) (J : Type) :
    scope m r (fun _ : J => true) = fun _ => true := by
  induction r generalizing J with
  | zero => rfl
  | succ _ ih => exact ih (J × Fin m)

theorem Ordinary.trimmed [Nonempty Q] {t : Chain m 1 r (univ : Finset J)}
    (h : Ordinary t) (hc : Corrects c q v) (hq : 1 ≤ q) (hp : P.LocalRule (cut c 1) 1)
    (u : Net G J A B) : Trimmed c v P u (fun _ => true) t := by
  intro F M hm i j
  rw [entire] at hm
  have hh {I : Type} (a : I → Bool) : retain (fun _ => true) a = a := by
    funext i
    simp [retain]
  rw [hh] at hm
  rw [hh, h]
  exact hc.recursive hq hp (Classical.arbitrary Q) _ u _ M hm i j

end

/-!
## Observe both types of passing decoder record with one statement
-/

section

variable [DecidableEq J] [Fintype J] [Nonempty S] [Nonempty B]
    {u : Net G J A B} {o : B ↪ J} {U : Finset J} {s : Chain m w r U}

def Visible (c : Code Q S) (v : Script H S S) (P : Book G S m) (R : Reader G S m)
    (u : Net G J A B) (o : B ↪ J) (s : Chain m w r U) :=
  ∀ F, s.project F = ∅ → ∀ (O : Type) [DecidableEq O] (f : Wire B Q → O),
    Observes ((Terminal.root G o).compile P R r) (P.compile r u)
      (flatten m r (marks F)) (fun z => (repeatedRead c v r B).adjoint.map (Matrix.fiberProj f z))
      (f ∘ R.ballot r B)

def AlignedTests (c : Code Q S) (v : Script H S S) (P : Book G S m) (R : Reader G S m)
    (u : Net G J A B) (o : B ↪ J) (w r : ℕ) :=
  ∃ (t : Chain m w r (univ : Finset J)) (U : Finset J) (s : Chain m w r U),
    Logical c v P u t ∧ Visible c v P R u o s

variable [Nonempty Q] {D : Companion G}

theorem standard_tests (hc : Corrects c q v) (hr : RecoveryRange c v) (hq : 2 ≤ q)
    (hp : P.LocalRule (cut c 1) 1) (hd : Consistent R c 1)
    (ha : P.Aligned D) (r : ℕ) (hu : Completed D u) (o : B ↪ J) :
    AlignedTests c v P R u o 1 r := by
  obtain ⟨t, ht⟩ := ordinary m r J
  obtain ⟨_, _, y, hy, hx⟩ := hu
  refine ⟨t, univ, t, (ht.trimmed hc (by omega) hp y).logical hr hy hx ha (fun _ _ => rfl),
    fun _ hF _ _ f => ?_⟩
  exact sparse_observation hc hr hq hp hd u o f (ht.sparse hF)

theorem charged_tests (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hl : 1 < ℓ) (hq : 2 * ℓ ≤ q) (hp : Holds P c ℓ) (hd : Consistent R c 1)
    (hw : Bounded G w) (h₂ : 2 ≤ w) (hs : P.Schedule d b) (ha : P.Aligned D)
    (r : ℕ) (hu : Completed D u) (hn : (Terminal.root G o).Paid u) :
    AlignedTests c v P R u o w r := by
  obtain ⟨t, ht⟩ := logical_recursion hc hr hl (by omega) hp hw hs ha r hu hn
  obtain ⟨s, hg⟩ := read_recursion hc hr hl (by omega) hp hd hw h₂ hs r hn
  exact ⟨t, _, s, ht, fun _ hF _ _ f => hg.report hF f⟩

end

/-!
## Exact probabilities for every operator on the input code
-/

section

variable [DecidableEq J] [Fintype J] [Nonempty S] [Nonempty B]
    {u : Net G J A B} {o : B ↪ J} {U : Finset J} {s : Chain m w r U}
    {t : Chain m w r (univ : Finset J)} {F : Finset (J × Address m r)}
    [Finite O] [DecidableEq O]

omit [Nonempty B] [Nonempty S] [Finite O] in
theorem Logical.mass (h : Logical c v P u t) (ht : t.project F = ∅)
    {K : Device Q (region S r A) (region S r B)} (hk : K.IsTP)
    (ha : Admitted (P.compile r u) (flatten m r (marks F)) K)
    (ρ : Act Q A A) (f : Wire B Q → O) :
    born f ((repeatedRead c v r B).map (K.map ((repeatedEncode c r A).map ρ))) =
      born f (u.ideal.map ρ) := by
  funext z
  rw [born, born, Terminal.Records.mass_at, Terminal.Records.mass_at, K.trace_map_mul,
    (repeatedEncode c r A).trace_map_mul, h F ht _ ha.full (pull_one _ hk)]

theorem Visible.mass (h : Visible c v P R u o s) (hs : s.project F = ∅)
    (ρ : Act Q (region S r A) (region S r A)) (f : Wire B Q → O)
    (d : Hardware G (sites m r J)) :
    let a := flatten m r (marks F)
    let T := (Terminal.root G o).compile P R r
    let b := P.compile r u
    born (f ∘ R.ballot r B) (((T.finish b).run a d).map ρ) =
      born f ((repeatedRead c v r B).map ((b.run a d).map ρ)) := by
  intro a T b
  funext z
  rw [born, born, Terminal.Records.mass_at, Terminal.Records.mass_at, (b.run a d).trace_map_mul,
    (h F hs O f).replaced d z]

theorem exact_state (h : Logical c v P u t) (g : Visible c v P R u o s)
    (ht : t.project F = ∅) (hs : s.project F = ∅) (ρ : Act Q A A) (f : Wire B Q → O) :
    let a := flatten m r (marks F)
    let T := (Terminal.root G o).compile P R r
    let b := P.compile r u
    ∀ (hn : (T.finish b).Timed) (d : (T.timeline b hn).Adversary a),
      born (f ∘ R.ballot r B) (d.channel.map ((repeatedEncode c r A).map ρ)) =
        born f (u.ideal.map ρ) := by
  intro a T b hn d
  obtain ⟨K, hK, hK', hm⟩ := T.factor b hn a d
  rw [← h.mass ht hK (.inl hK') ρ f]
  funext z
  rw [born, born, Terminal.Records.mass_at, Terminal.Records.mass_at,
    cut_value hm fun _ hl _ hr h₁ => (g F hs O f).pull_complete hr h₁ (b.response_le _ hl) z,
    K.trace_map_mul]

end

/-!
## Joint faults over an arbitrary encoded quantum input
-/

section

variable [DecidableEq J] [Fintype J] [Nonempty S] [Nonempty B]
    {u : Net G J A B} {o : B ↪ J} [Fintype O] [DecidableEq O]

theorem AlignedTests.stochastic [DecidableEq (sites m r J)] (h : AlignedTests c v P R u o w r)
    (ρ : Act Q A A) (hp : ρ.PosSemidef) (ht : ρ.trace.re = 1) (f : Wire B Q → O) :
    let T := (Terminal.root G o).compile P R r
    let b := P.compile r u
    ∀ hn, StateBound (T.timeline b hn) ((repeatedEncode c r A).map ρ) (f ∘ R.ballot r B)
      (born f (u.ideal.map ρ)) (strength m w) (2 * amount m w r (Fintype.card J)) := by
  intro T b hn
  obtain ⟨t, U, s, h, g⟩ := h
  refine state_mixture t s _ _ ((repeatedEncode c r A).map_posSemidef hp) ?_ _
    (born_dist _ (u.ideal.map_posSemidef hp) ?_) ?_
  · rw [KrausFamily.trace_map (repeatedEncode_tp c r A), ht]
  · rw [KrausFamily.trace_map u.ideal_tp, ht]
  exact fun _ hF hG => exact_state h g hF hG ρ f hn

end

end

/-!
## View the padded slots as physical labels without reusing any mark
-/

section

open SignedClock

def slotsWire (m r : ℕ) (J : Type) (x : J × Address m r) : Option (sites m r J) :=
  some ((address m r J).symm x)

theorem slots_once (m r : ℕ) (J : Type) [Fintype J] [DecidableEq (sites m r J)] :
    ReuseLE (slotsWire m r J) 1 :=
  reuseLE_one _ fun _ _ _ a b => (address m r J).symm.injective
    (Option.some.inj (a.trans b.symm))

variable [DecidableEq J] [Fintype J] [DecidableEq (sites m r J)]
    {E F : Finset (sites m r J)}

theorem inside_slots (h : E ⊆ F) (i : sites m r J) :
    enabled (mask (active _) E) i →
      flatten m r (marks (pull (slotsWire m r J) F)) i := by
  rw [flatten_marks, decide_eq_true_eq, mem_pull]
  intro hi
  have he : i ∈ E := by
    by_contra hn
    simp [enabled, mask, hn] at hi
  exact ⟨i, h he, congrArg some ((address m r J).symm_apply_apply i)⟩

end

section

open PhysicalClock SignedClock RecordChronology

/-!
## Comparisons on the subsets of a passing draw
-/

section

variable [DecidableEq J] [Fintype J] [Nonempty S] [Nonempty B]
    {u : Net G J A B} {o : B ↪ J} [Finite O] [DecidableEq O]
    [DecidableEq (sites m r J)] {d' : Hardware G (sites m r J)}
    {E F : Finset (sites m r J)} {U : Finset J} {s : Chain m w r U}
    {t : Chain m w r (univ : Finset J)}

theorem Visible.subset (hs : Visible c v P R u o s)
    (hF : s.coarse (slotsWire m r J) F = ∅) (hE : E ⊆ F)
    (ρ : Act Q (region S r A) (region S r A)) (f : Wire B Q → O) :
    let b := P.compile r u
    let T := (Terminal.root G o).compile P R r
    (T.finish b).reports d' ρ (f ∘ R.ballot r B) (mask (active _) E) =
      measuredAfter b d' ρ (repeatedRead c v r B) f (mask (active _) E) := by
  intro b T
  rw [Net.reports, measuredAfter, enlarge (inside_slots hE) (T.finish b),
    enlarge (inside_slots hE) b]
  exact hs.mass (F := pull (slotsWire m r J) F) hF ρ f _

omit [Nonempty B] [Nonempty S] [Finite O] in
theorem Logical.subset (ht : Logical c v P u t)
    (hF : t.coarse (slotsWire m r J) F = ∅) (hE : E ⊆ F)
    (ρ : Act Q A A) (f : Wire B Q → O) :
    measuredAfter (P.compile r u) d' ((repeatedEncode c r A).map ρ) (repeatedRead c v r B) f
      (mask (active _) E) = born f (u.ideal.map ρ) := by
  rw [measuredAfter, enlarge (inside_slots hE)]
  exact ht.mass (F := pull (slotsWire m r J) F) hF ((P.compile r u).run_tp _ _)
    (.inr ⟨_, rfl⟩) ρ f

end

/-!
## Physical measurement bound after encoding a quantum input
-/

section

variable [DecidableEq J] [Fintype J] [Nonempty S] [Nonempty B]
    {u : Net G J A B} {o : B ↪ J} [Fintype O] [DecidableEq O]

def StateLocal (z : Net G I A B) (ρ : Act Q A A) (f : Wire B Q → O)
    (ideal : O → ℝ) (q ε : ℝ) : Prop :=
  ∀ d : Hardware G I, d.Close q →
    IsProbDist (z.noisy d ρ f) ∧ statDist (z.noisy d ρ f) ideal ≤ ε

theorem AlignedTests.local_bound [Nonempty Q]
    (h : AlignedTests c v P R u o w r) (hr : RecoveryRange c v)
    (ρ : Act Q A A) (hp : ρ.PosSemidef) (ht : ρ.trace.re = 1) (f : Wire B Q → O) :
    let T := (Terminal.root G o).compile P R r
    let b := P.compile r u
    (T.finish b).events.Nodup → ∀ hn,
      StateLocal (T.timeline b hn).net ((repeatedEncode c r A).map ρ) (f ∘ R.ballot r B)
        (born f (u.ideal.map ρ)) (strength m w) (2 * amount m w r (Fintype.card J)) := by
  classical
  let _ := Fintype.ofEquiv (J × Address m r) (address m r J).symm
  intro T b ho hn d hd
  obtain ⟨t, U, s, h, g⟩ := h
  let M := (repeatedEncode c r A).map ρ
  have hm := (repeatedEncode c r A).map_posSemidef hp
  have hh : M.trace.re = 1 := by
    unfold M
    rw [KrausFamily.trace_map (repeatedEncode_tp c r A), ht]
  refine ⟨Net.noisy_dist _ _ hm hh _, ?_⟩
  let X := (T.finish b).reports d M (f ∘ R.ballot r B)
  let Y := measuredAfter b d M (repeatedRead c v r B) f
  let Z := born f (u.ideal.map ρ)
  have he : rectangularTraceNorm M = 1 := by
    rw [rectangularTraceNorm_eq_re_trace_of_posSemidef hm, hh]
  have hx := Net.inclusive_bound _ ho d hd (strength_pos m w).le M (f ∘ R.ballot r B)
  have hy := after_bound _ (ho.sublist (part T b)) d hd (strength_pos m w).le M _
    (hr.repeatedRead_tp r B) f
  rw [he] at hx hy
  have hz : IsProbDist Z := born_dist _ (u.ideal.map_posSemidef hp)
    (by rw [KrausFamily.trace_map u.ideal_tp, ht])
  have h₁ := s.distance _ (slots_once m r J) X Y hx hy
    (fun _ hF _ hE => g.subset hF hE M f)
  have h₂ := t.distance _ (slots_once m r J) Y (fun _ => Z) hy
    (constant_bound _ hz (strength_pos m w).le)
    (fun _ hF _ hE => h.subset hF hE ρ f)
  have ha : enabled (active (sites m r J)) = fun _ => true := by
    funext i
    simp [enabled, active]
  rw [Net.noisy, (T.timeline_spec b hn).run d, ← ha, two_mul]
  exact (statDist_triangle _ (Y (active _)) _).trans (add_le_add h₁ h₂)

end

end

section

open PhysicalClock Release Target

/-!
## Certifying a native library for quantum inputs without a controlled operation
-/

section

variable (h : Definition20 (alphabet W) W S q ℓ) (hf : W.letters.Finite)
    (hl : 1 < ℓ) (hq : 2 * ℓ ≤ q)

def aligned : NativeCompiler W S 1 := by
  let _ := h.sites
  let L := prepared h hf hl hq
  let m := Reader.slots h.decode L.count
  have hm : L.count ≤ m := by unfold m Reader.slots; omega
  have hs : 1 ≤ m := by
    have hp : 1 ≤ Fintype.card S := Fintype.card_pos_iff.mpr h.sites
    unfold m Reader.slots
    omega
  exact ⟨m, L.time, L.width, L.matched hm,
    Reader.install h.decode L.count h.readSpread.choose W.blank, hs,
    L.time_pos, L.width_pos, L.schedule hm h.ports⟩

def Certified [Nonempty S] (Y : NativeCompiler W S 1) (h : Definition20 (alphabet W) W S q ℓ)
    (w : ℕ) :=
  ∀ (I : Type) [DecidableEq I] [Fintype I] (A B : Ports) [Nonempty B]
    (u : Net (alphabet W).clocked I A B), u.events.Nodup → u.Timed → ∀ r,
      AlignedTests h.code h.recovery Y.book Y.reader (front u) (Release.leaf I B) w r

include hf hq in
theorem certified :
    let _ := h.sites
    ∃ (Y : NativeCompiler W S 1) (w : ℕ), Certified Y h w := by
  let _ := h.sites
  let _ := h.universal.alphabet_size
  by_cases he : ℓ = 1
  · subst ℓ
    have hy := h.native_compatible hf hq
    refine ⟨h.native hf hq, 1, ?_⟩
    intro I _ _ A B _ u hn ht r
    exact standard_tests h.corrects h.range (by omega) hy.localRule hy.readerRule
      hy.alignment r (source_completed _) _
  have hl : 1 < ℓ := by have := h.positive; omega
  let _ := Target.finite_symbol hf
  let L := prepared h hf hl hq
  let m := Reader.slots h.decode L.count
  have hm : L.count ≤ m := by unfold m Reader.slots; omega
  obtain ⟨w, hw⟩ := finite_width (G := (alphabet W).clocked)
  refine ⟨aligned h hf hl hq, max w 2, ?_⟩
  intro I _ _ A B _ u hn ht r
  exact charged_tests h.corrects h.range hl hq (prepared_holds h hl hq hf hm)
    (h.cool_install L.count hq) (fun g => (hw g).trans (le_max_left _ _)) (le_max_right _ _)
    (L.schedule hm h.ports) (L.aligned hm) r (source_completed _) (Release.paid u hn ht)

end

/-!
## Count both boundary registers and every timed event
-/

section

variable (Y : NativeCompiler W S 1) [Nonempty B] [Nonempty S] [Fintype I]
    (u : Net (alphabet W).clocked I A B) (hn : u.Numbered) (ht : u.Timed) {ε : ℝ}

include hn ht in
theorem expense (ε : ℝ) :
    Cost Y.book Y.reader Y.period Y.width 1 (precision ε) (depth 1 (volume u) (precision ε)) u :=
  cost Y.book Y.reader Y.schedule Y.goodPeriod Y.goodWidth Y.goodSlots Nat.one_pos _ u hn ht

def stage (ε : ℝ) : LoadedRun W S A B :=
  let r := depth 1 (volume u) (precision ε)
  let ho := expense Y u hn ht ε
  ⟨r, labelsAt Y.slots r (I ⊕ B), fullTimeline Y.book Y.reader r u ho.timed,
    Y.reader.ballot r B⟩

def boundary (W : SetUp Q) (S : Ports) : Entrance.Polylog :=
  Entrance.charge (maxPorts W) 0 (Fintype.card S) 1

theorem costed (hε : 0 < ε) :
    (stage Y u hn ht ε).Costed u Y.budget (boundary W S) ε := by
  let ho := expense Y u hn ht ε
  have he := fullTimeline_spec Y.book Y.reader _ u ho.timed
  refine ⟨he.events.nodup_iff.mp ho.once, he.timed ho.timed,
    timed_budget Nat.one_pos hε Y.goodWidth Y.goodPeriod Y.goodSlots ho, fun X => ?_⟩
  rw [Entrance.region_count]
  exact (resource_at_depth _ Nat.one_pos _ _ _ Fintype.card_pos).trans
    (native_charge u Nat.one_pos hε Fintype.card_pos (Entrance.flat_bound _ _ _ _ _))

end

/-!
## Uniformity in the input state, outcome and physical noise
-/

section

variable {Y : NativeCompiler W S 1} {h : Definition20 (alphabet W) W S q ℓ}
    [Nonempty B] [Nonempty S] [Fintype I] {ε : ℝ}

def Encoded (z : LoadedRun W S A B) (c : Code Q S) (u : Net G J A B) (μ ε : ℝ) :=
  ∀ (ρ : Act Q A A), ρ.PosSemidef → ρ.trace.re = 1 →
    ∀ (O : Type) [Fintype O] [DecidableEq O] (f : Wire B Q → O),
      let M := (repeatedEncode c z.level A).map ρ
      let g := f ∘ z.vote
      let p := born f (u.ideal.map ρ)
      StateBound z.rows M g p μ (ε / 2) ∧ StateLocal z.rows.net M g p μ (ε / 2)

theorem Certified.encoded (hy : Certified Y h w)
    (u : Net (alphabet W).clocked I A B) (hn : u.Numbered) (ht : u.Timed) (hε : 0 < ε) :
    Encoded (stage Y u hn ht ε) h.code u (strength Y.slots w) ε := by
  classical
  let _ := h.universal.alphabet_size
  let r := depth 1 (volume u) (precision ε)
  let ho := expense Y u hn ht ε
  have ha := hy I A B u hn.once ht r
  have hm := amount_at_depth Y.slots w (volume u) hε
  have hc : 2 * amount Y.slots w r (Fintype.card (I ⊕ B)) ≤ ε / 2 := by
    rw [← volume_eq u hn]
    exact hm
  intro ρ hp hs O _ _ f M g p
  have he : p = born f ((front u).ideal.map ρ) := by
    rw [front, Net.ideal_index]
  rw [he]
  constructor
  · intro Ω _ law hl d
    obtain ⟨hd, hd'⟩ := ha.stochastic ρ hp hs f ho.timed Ω law hl d
    exact ⟨hd, hd'.trans hc⟩
  intro d hd
  obtain ⟨hp', hl⟩ := ha.local_bound h.range ρ hp hs f ho.once ho.timed d hd
  exact ⟨hp', hl.trans hc⟩

end

end

/-!
## The schedule and estimates require no numbering hypothesis on the input
-/

section

open PhysicalClock Target Entrance

variable {Y : NativeCompiler W S 1} {h : Definition20 (alphabet W) W S q ℓ}
    [Nonempty B] [Nonempty S] {ε : ℝ}

def output (Y : NativeCompiler W S 1) (u : Net (alphabet W).clocked J A B)
    (ht : u.Timed) (ε : ℝ) : LoadedRun W S A B :=
  stage Y (canonical u) (canonical_numbered u) ((canonical_timed u).mpr ht) ε

theorem Certified.schedule (hy : Certified Y h w)
    (u : Net (alphabet W).clocked J A B) (ht : u.Timed) (hε : 0 < ε) :
    let z := output Y u ht ε
    z.level = depth 1 (Release.volume u) (precision ε) ∧
      z.Costed u Y.budget (boundary W S) ε ∧ Encoded z h.code u (strength Y.slots w) ε := by
  intro z
  have hn := canonical_numbered u
  have ht' := (canonical_timed u).mpr ht
  have hb := costed Y (canonical u) hn ht' hε
  refine ⟨?_, ⟨hb.once, hb.timed, ?_, ?_⟩, ?_⟩
  · change depth 1 (Release.volume (canonical u)) (precision ε) = _
    rw [Release.volume, Release.volume, canonical_length]
  · have hc := hb.cost
    rw [canonical_space] at hc
    constructor
    · simpa only [z, output, canonical_length] using hc.space
    · simpa only [z, output, canonical_length, canonical_ticks] using hc.time
    simpa only [z, output, canonical_length] using hc.size
  · intro X
    simpa only [z, output, canonical_length] using hb.registers X
  have hh := hy.encoded (canonical u) hn ht' hε
  unfold Encoded at hh
  rwa [canonical_ideal] at hh

end

/-!
## Internal preparations have no external encoding cost
-/

section

open Target Entrance

def close (z : LoadedRun W S start B) : Execution W S B :=
  ⟨z.level, z.names, z.rows, z.vote⟩

theorem Encoded.closed {z : LoadedRun W S start B} {u : Net (alphabet W).clocked J start B}
    {C : Budget} {E : Polylog} {μ ε : ℝ}
    (h : Encoded z c u μ ε) (hc : z.Costed u C E ε) :
    (close z).Simulates u C μ ε := by
  refine ⟨hc.once, hc.timed, hc.cost, fun O _ _ f => ?_⟩
  have he := h 1 Matrix.PosSemidef.one (by rw [closed_identity, Complex.one_re]) O f
  dsimp only at he
  let x : Wire (region S z.level start) Q := fun _ => W.blank
  rw [repeated_closed, ← empty_density x] at he
  exact ⟨he.1, fun _ _ h₁ d hd => he.2 d (hd.mono h₁.le)⟩

end

end Seam

/-!
## Native measured thresholds with encoded inputs or internal preparation
-/

section

open PhysicalClock Entrance Target SupportedChannel

variable {W : SetUp Q}

/-- The state presented at the boundary is the ideal recursive encoding.
The physical circuit includes the noisy terminal decoder and vote. -/
theorem Definition20.theorem12_13_encoded
    (h : Definition20 (alphabet W) W S q ℓ) (hf : W.letters.Finite)
    (hq : 2 * ℓ ≤ q) :
    ∃ (μ : ℝ) (C : Budget) (E : Polylog), 0 < μ ∧ μ ≤ 1 ∧
    ∀ (J : Type) (A B : Ports) [Nonempty B]
      (u : Net (alphabet W).clocked J A B), u.Timed → ∀ ε : ℝ, 0 < ε →
    ∃ z : LoadedRun W S A B,
      z.level = depth 1 (Release.volume u) (precision ε) ∧ z.Costed u C E ε ∧
      ∀ (ρ : Act Q A A), ρ.PosSemidef → ρ.trace.re = 1 →
      ∀ (O : Type) [Fintype O] [DecidableEq O] (f : Wire B Q → O),
        let M := (repeatedEncode h.code z.level A).map ρ
        let p := born f (u.ideal.map ρ)
        (∀ (Ω : Type) [Fintype Ω] (law : FaultRecordLaw z.rows.net.Live Ω),
          (∀ i, law.rates i ≤ μ) → ∀ d : ∀ F, Ω → z.rows.Strategy F,
          let out := Seam.stateLaw z.rows M (f ∘ z.vote) law d
          IsProbDist out ∧ variation out p ≤ ε) ∧
        (∀ η : ℝ, 0 ≤ η → η ≤ μ →
          ∀ d : PostGate (alphabet W).clocked z.names, d.Within η →
          let out := z.rows.net.noisy d.after M (f ∘ z.vote)
          IsProbDist out ∧ variation out p ≤ ε) := by
  let _ := h.sites
  obtain ⟨Y, w, hy⟩ := Seam.certified h hf hq
  refine ⟨Seam.strength Y.slots w, Y.budget, Seam.boundary W S, Seam.strength_pos _ _,
    Seam.strength_le _ _, ?_⟩
  intro J A B _ u ht ε hε
  obtain ⟨he, hc, ho⟩ := hy.schedule u ht hε
  refine ⟨Seam.output Y u ht ε, he, hc, ?_⟩
  intro ρ hp hs O _ _ f M p
  obtain ⟨ha, hb⟩ := ho ρ hp hs O f
  constructor
  · intro Ω _ law hl d
    obtain ⟨hd, hd'⟩ := ha Ω law hl d
    exact ⟨hd, variation_le hd'⟩
  intro η h₀ h₁ d hd
  obtain ⟨hp', hl⟩ := hb d.after ((hd.close h₀).mono h₁)
  exact ⟨hp', variation_le hl⟩

/-- An empty input domain leaves no ideal preparation at either end.
The protected circuit performs its own preparations. -/
theorem Definition20.theorem12_13_closed
    (h : Definition20 (alphabet W) W S q ℓ) (hf : W.letters.Finite)
    (hq : 2 * ℓ ≤ q) :
    ∃ (μ : ℝ) (C : Budget), 0 < μ ∧ μ ≤ 1 ∧
    ∀ (J : Type) (B : Ports) [Nonempty B]
      (u : Net (alphabet W).clocked J start B), u.Timed → ∀ ε : ℝ, 0 < ε →
    ∃ z : Execution W S B,
      z.level = depth 1 (Release.volume u) (precision ε) ∧ z.Simulates u C μ ε := by
  let _ := h.sites
  obtain ⟨Y, w, hy⟩ := Seam.certified h hf hq
  refine ⟨Seam.strength Y.slots w, Y.budget, Seam.strength_pos _ _, Seam.strength_le _ _, ?_⟩
  intro J B _ u ht ε hε
  obtain ⟨he, hc, ho⟩ := hy.schedule u ht hε
  exact ⟨_, he, ho.closed hc⟩

end

end

end FTQCLean.AharonovBenOr.Network.ComputationCode
