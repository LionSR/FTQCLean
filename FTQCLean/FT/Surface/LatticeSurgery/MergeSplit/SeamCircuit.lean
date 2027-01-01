/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.LatticeSurgery.MergeSplit.PostMeasurement

/-!
# One circuit for separate rounds, merge, and separate rounds

`seamCircuit b m T k t₁ t₂` consists of `T + 1` rounds on the data qubits of two patches. In the
rounds `r` with `t₁ ≤ r < t₂` the patches are merged, and in the other rounds they are separate. It
is made from the printed circuit of Fowler (`1206.0800v2`) by a rule for every operation
(`convert`):

* the qubits of the seam are prepared in the basis `b` at the start of round `t₁` and measured in
  the basis `b` at the end of round `t₂ - 1`; they have no other operations outside the merge;
* the ancillas of the checks on the seam have operations only during the merge;
* a qubit that loses the partner of a `CNOT` gate waits;
* the other data qubits are neither prepared nor measured. They wait in the first step.

All these operations are noisy. In the rounds with separate patches the checks at the seam act on
two or three qubits, like the checks at the sides.

* `prep_mem_seam`, `meas_mem_seam`: the preparation and the measurement of the seam.
* `isRegionT_seam`: the regions of both bases, from the regions of the memory experiment.
-/

open Finset Matrix FTQCLean.Semantics QuantumCircuit ComposableFT

/-! ### The wire of a fault -/

/-- **A fault has a sign for a region with an operator at the end iff the region contains the wire
of the fault.** -/
theorem TimedCircuit.IsRegionT.faultSign_eq {ι : Type} [DecidableEq ι] [Fintype ι]
    {C : TimedCircuit ι} {φ : ℕ → ι → CheckBasis} {u : ι → F2} {R : ℕ → ι → F2}
    (h : C.IsRegionT φ u R) (μ : C.Mech) :
    C.faultSign φ R μ = (C.wire φ μ).elim 0 fun w => R w.1 w.2 := by
  obtain ⟨n, op, e₁, e₂⟩ := μ
  have h0 : ∀ b : CheckBasis, b.flips (0, 0) = 0 := by decide
  by_cases hop : op ∈ C.ops n
  swap
  · simp [faultSign, faultModel, wire, hop, h0]
  have hpauli : C.faultModel.pauli (n, op, e₁, e₂) = op.error (e₁, e₂) := ite_eq_left hop
  unfold faultSign
  rw [hpauli]
  simp only [wire, hop, ite_true]
  have hpull := h.pull n n.isLt op hop
  have hone : ∀ (b : CheckBasis) (x : F2), b.flips (0, 0) * x = 0 := fun b x => by
    rw [h0, zero_mul]
  have hsingle : ∀ (ψ : ι → CheckBasis) (r : ι → F2) (q : ι),
      ∑ i, (ψ i).flips ((Pi.single q e₁.1 : ι → F2) i, (Pi.single q e₁.2 : ι → F2) i) * r i =
        (ψ q).flips e₁ * r q := by
    intro ψ r q
    refine (sum_eq_single q (fun i _ hi => ?_) (by simp)).trans ?_
    · rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi]
      exact hone _ _
    · rw [Pi.single_eq_same, Pi.single_eq_same]
  have hval : ∀ (x y : F2) (w : ℕ × ι), y = R w.1 w.2 →
      x * y = (if x = 1 then some w else none).elim 0 fun w => R w.1 w.2 := by
    intro x y w hy
    rcases F2.eq_zero_or_eq_one x with rfl | rfl <;> simp [hy]
  cases op with
  | cnot c t =>
    have hct := C.cnot_ne n c t hop
    obtain ⟨-, -, h3, h4, h5⟩ := hpull
    have hE : ∑ i, (φ (n + 1) i).flips ((TimedOp.error (e₁, e₂) (.cnot c t) : Pauli ι).x i,
        (TimedOp.error (e₁, e₂) (.cnot c t) : Pauli ι).z i) * R (n + 1) i =
        (φ (n + 1) c).flips e₁ * R (n + 1) c + (φ (n + 1) c).flips e₂ * R (n + 1) t := by
      rw [← sum_subset (subset_univ {c, t}), sum_pair hct, ← h3]
      · simp [TimedOp.error, hct, hct.symm]
      · intro i _ hi
        simp only [mem_insert, mem_singleton, not_or] at hi
        simp [TimedOp.error, hi.1, hi.2, hone]
    refine hE.trans ?_
    simp only [TimedOp.wire]
    rcases F2.eq_zero_or_eq_one ((φ (n + 1) c).flips e₁) with a | a <;>
      rcases F2.eq_zero_or_eq_one ((φ (n + 1) c).flips e₂) with b | b <;>
      simp only [a, b, zero_mul, one_mul, zero_add, add_zero, zero_ne_one, ite_true, ite_false,
        Option.elim_none, Option.elim_some]
    split_ifs with hz
    · rw [h4, ite_eq_left hz]
    · rw [h5, ite_eq_right hz, add_comm]
  | meas b q => exact (hsingle _ _ q).trans (hval _ _ (↑n, q) rfl)
  | _ => exact (hsingle _ _ _).trans (hval _ _ (↑n + 1, _) rfl)

/-- The wire of an error of an operation is a wire of the operation, before or after it. -/
theorem TimedOp.wire_mem {ι : Type*} [DecidableEq ι] {φ φ' : ι → CheckBasis} {n : ℕ}
    {P : (F2 × F2) × (F2 × F2)} {op : TimedOp ι} {w : ℕ × ι} (h : op.wire φ φ' n P = some w) :
    w.2 ∈ op.support ∧ (w.1 = n ∨ w.1 = n + 1 ∧ ∀ b q, op ≠ .meas b q) := by
  cases op <;> simp only [wire] at h <;> split_ifs at h <;> cases h <;> simp [support]

namespace FowlerCircuit

variable {m T : ℕ} {a b : CheckBasis} {k t₁ t₂ : ℕ}

/-! ### The circuit -/

/-- A qubit of the seam, by its role in the basis `b`. -/
def IsSeamQubit (b : CheckBasis) (k : ℕ) (q : Qubit m T) : Prop :=
  match q.role b with
  | .v _ Y => Y.val = k
  | _ => False

/-- An ancilla of a check on the seam in a round without merge. -/
def IsIdleSeamAncilla (b : CheckBasis) (k t₁ t₂ : ℕ) (q : Qubit m T) : Prop :=
  match q.role b with
  | .xa r _ Y => Y.val = k ∧ ¬ (t₁ ≤ r.val ∧ r.val < t₂)
  | _ => False

/-- The qubit has no operation in step `n`: a qubit of the seam outside the merge, or an ancilla of
a check on the seam in a round without merge. -/
def Absent (b : CheckBasis) (k t₁ t₂ n : ℕ) (q : Qubit m T) : Prop :=
  (IsSeamQubit b k q ∧ ¬ (8 * t₁ ≤ n ∧ n < 8 * t₂)) ∨ IsIdleSeamAncilla b k t₁ t₂ q

open Classical in
/-- **The operation of the new circuit** in the place of an operation of the printed circuit. -/
noncomputable def convert (b : CheckBasis) (k t₁ t₂ n : ℕ) :
    TimedOp (Qubit m T) → Option (TimedOp (Qubit m T))
  | .prep b' q => if Absent b k t₁ t₂ n q then none
      else if IsData q ∧ ¬ IsSeamQubit b k q then some (.idle q) else some (.prep b' q)
  | .idle q => if Absent b k t₁ t₂ n q then none
      else if IsSeamQubit b k q ∧ n = 8 * t₁ then some (.prep b q)
      else if IsSeamQubit b k q ∧ n + 1 = 8 * t₂ then some (.meas b q) else some (.idle q)
  | .had q => if Absent b k t₁ t₂ n q then none else some (.had q)
  | .cnot c t => if Absent b k t₁ t₂ n c then
        (if Absent b k t₁ t₂ n t then none else some (.idle t))
      else if Absent b k t₁ t₂ n t then some (.idle c) else some (.cnot c t)
  | .meas b' q => if Absent b k t₁ t₂ n q then none
      else if IsData q ∧ ¬ IsSeamQubit b k q then none else some (.meas b' q)

theorem support_convert {n : ℕ} {op op' : TimedOp (Qubit m T)}
    (h : convert b k t₁ t₂ n op = some op') : op'.support ⊆ op.support := by
  cases op <;> simp only [convert] at h <;> split_ifs at h <;>
    cases h <;> simp [TimedOp.support]

/-- An operation on one qubit becomes an operation on this qubit. -/
theorem support_mem_of_convert {n : ℕ} {op op' : TimedOp (Qubit m T)} {q : Qubit m T}
    (h : convert b k t₁ t₂ n op = some op') (ho : op.support = {q}) : q ∈ op'.support := by
  have h1 := support_convert h
  rw [ho] at h1
  obtain ⟨q', hq'⟩ : op'.support.Nonempty := by cases op' <;> simp [TimedOp.support]
  exact mem_singleton.1 (h1 hq') ▸ hq'

/-- A qubit of an operation of the new circuit is present. -/
theorem not_absent_of_convert {n : ℕ} {op op' : TimedOp (Qubit m T)}
    (h : convert b k t₁ t₂ n op = some op') {q : Qubit m T} (hq : q ∈ op'.support) :
    ¬ Absent b k t₁ t₂ n q := by
  cases op <;> simp only [convert] at h <;> split_ifs at h <;>
    cases h <;> simp only [TimedOp.support, mem_singleton, mem_insert] at hq <;>
    first
    | (subst hq; assumption)
    | (rcases hq with rfl | rfl <;> assumption)

open Classical in
/-- **The circuit with separate rounds, merge, and separate rounds.** -/
noncomputable def seamCircuit (b : CheckBasis) (m T k t₁ t₂ : ℕ) : TimedCircuit (Qubit m T) where
  N := 8 * T + 8
  ops n := ((circuit b m T).ops n).biUnion fun op => (convert b k t₁ t₂ n op).toFinset
  disjoint n op h op' h' hne := by
    obtain ⟨o, ho, h1⟩ := mem_biUnion.1 h
    obtain ⟨o', ho', h1'⟩ := mem_biUnion.1 h'
    rw [Option.mem_toFinset, Option.mem_def] at h1 h1'
    refine disjoint_of_subset_left (support_convert h1) (disjoint_of_subset_right
      (support_convert h1') ((circuit b m T).disjoint n o ho o' ho' ?_))
    rintro rfl
    exact hne (Option.some.inj (h1.symm.trans h1'))
  cnot_ne n c t h := by
    obtain ⟨o, ho, h1⟩ := mem_biUnion.1 h
    rw [Option.mem_toFinset, Option.mem_def] at h1
    cases o <;> simp only [convert] at h1 <;> split_ifs at h1 <;>
      cases h1
    exact (circuit b m T).cnot_ne n _ _ ho

theorem seam_N (b : CheckBasis) (m T k t₁ t₂ : ℕ) :
    (seamCircuit b m T k t₁ t₂).N = 8 * T + 8 := rfl

theorem mem_seam {n : ℕ} {op' : TimedOp (Qubit m T)} :
    op' ∈ (seamCircuit b m T k t₁ t₂).ops n ↔
      ∃ op, HasOp b n op ∧ convert b k t₁ t₂ n op = some op' := by
  refine mem_biUnion.trans (exists_congr fun op => ?_)
  rw [mem_ops, Option.mem_toFinset, Option.mem_def]

/-! ### Regions -/

open Classical in
/-- The frames of the regions: those of the memory experiment in the basis `a`, but an ancilla that
is never used keeps its frame. -/
noncomputable def seamFrame (b : CheckBasis) (k t₁ t₂ : ℕ) (a : CheckBasis) (n : ℕ)
    (q : Qubit m T) : CheckBasis :=
  if IsIdleSeamAncilla b k t₁ t₂ q then .Z else frame a n q

open Classical in
/-- **The region of a function on the vertices**: that of the memory experiment on the present
qubits. A qubit of the seam keeps its region before the preparation and has none after the
measurement, and the other data qubits keep their region after the last round. -/
noncomputable def seamRegion (b : CheckBasis) (k t₁ t₂ : ℕ) (a : CheckBasis) (f : ℤ × ℤ × ℤ → F2)
    (n : ℕ) (q : Qubit m T) : F2 :=
  if IsIdleSeamAncilla b k t₁ t₂ q then 0
  else if IsSeamQubit b k q then
    if n < 8 * t₂ then potential a f (max n (8 * t₁)) (q.role a) else 0
  else if IsData q then potential a f (min n (8 * T + 7)) (q.role a)
  else potential a f n (q.role a)

open Classical in
/-- The outcomes in the parity of a function on the vertices. -/
noncomputable def seamParity (b : CheckBasis) (k t₁ t₂ : ℕ) (a : CheckBasis) (f : ℤ × ℤ × ℤ → F2)
    (q : Qubit m T) : F2 :=
  if IsIdleSeamAncilla b k t₁ t₂ q then 0
  else if IsSeamQubit b k q then potential a f (8 * t₂ - 1) (q.role a)
  else if IsData q then 0
  else potential a f (measStep q) (q.role a)

theorem IsSeamQubit.isData {q : Qubit m T} (h : IsSeamQubit b k q) : IsData q := by
  rw [← isData_role b]
  unfold IsSeamQubit at h
  cases hq : q.role b <;> rw [hq] at h
  · exact h.elim
  · trivial
  · exact h.elim
  · exact h.elim

theorem IsIdleSeamAncilla.not_isData {q : Qubit m T} (h : IsIdleSeamAncilla b k t₁ t₂ q) :
    ¬ IsData q := by
  rw [← isData_role b]
  unfold IsIdleSeamAncilla at h
  cases hq : q.role b <;> rw [hq] at h
  · exact h.elim
  · exact h.elim
  · exact id
  · exact h.elim

theorem frame_of_isData {q : Qubit m T} (h : IsData q) (n : ℕ) : frame a n q = a :=
  frame_data (by
    cases q with
    | h X Y => exact Or.inl ⟨X, Y, rfl⟩
    | v i Y => exact Or.inr ⟨i, Y, rfl⟩
    | _ => exact h.elim)

/-- **The qubits of the seam are prepared in the basis `b`** in the first step of the merge. -/
theorem prep_mem_seam (ht : t₁ < t₂) (ht₂ : t₂ ≤ T + 1) {q : Qubit m T} (h : IsSeamQubit b k q) :
    .prep b q ∈ (seamCircuit b m T k t₁ t₂).ops (8 * t₁) := by
  have hd := h.isData
  have hA : ¬ Absent b k t₁ t₂ (8 * t₁) q := by
    rintro (⟨-, h1⟩ | h1)
    · exact h1 (by omega)
    · exact h1.not_isData hd
  by_cases h0 : t₁ = 0
  · refine mem_seam.2 ⟨.prep b q, ?_, ?_⟩
    · cases q <;> first | exact ⟨rfl, by omega⟩ | exact hd.elim
    · simp only [convert]
      rw [ite_eq_right hA, ite_eq_right fun h' => h'.2 h]
  · refine mem_seam.2 ⟨.idle q, ?_, ?_⟩
    · cases q
      · exact ⟨by omega, by omega, Or.inl (by omega)⟩
      · exact ⟨by omega, by omega, Or.inl (by omega)⟩
      all_goals exact hd.elim
    · simp only [convert]
      rw [ite_eq_right hA, ite_eq_left ⟨h, rfl⟩]

/-- **The qubits of the seam are measured in the basis `b`** in the last step of the merge. -/
theorem meas_mem_seam (ht : t₁ < t₂) (ht₂ : t₂ ≤ T + 1) {q : Qubit m T} (h : IsSeamQubit b k q) :
    .meas b q ∈ (seamCircuit b m T k t₁ t₂).ops (8 * t₂ - 1) := by
  have hd := h.isData
  have hA : ¬ Absent b k t₁ t₂ (8 * t₂ - 1) q := by
    rintro (⟨-, h1⟩ | h1)
    · exact h1 (by omega)
    · exact h1.not_isData hd
  by_cases h0 : t₂ = T + 1
  · refine mem_seam.2 ⟨.meas b q, ?_, ?_⟩
    · cases q
      · exact ⟨rfl, show 8 * t₂ - 1 = 8 * T + 7 by omega⟩
      · exact ⟨rfl, show 8 * t₂ - 1 = 8 * T + 7 by omega⟩
      all_goals exact hd.elim
    · simp only [convert]
      rw [ite_eq_right hA, ite_eq_right fun h' => h'.2 h]
  · refine mem_seam.2 ⟨.idle q, ?_, ?_⟩
    · cases q
      · exact ⟨by omega, by omega, Or.inr (Or.inr (Or.inr (Or.inl (by omega))))⟩
      · exact ⟨by omega, by omega, Or.inr (Or.inr (Or.inr (by omega)))⟩
      all_goals exact hd.elim
    · simp only [convert]
      rw [ite_eq_right hA, ite_eq_right fun h' => by have := h'.2; omega,
        ite_eq_left ⟨h, by omega⟩]

section Region

variable {f : ℤ × ℤ × ℤ → F2} {n : ℕ} {q : Qubit m T}

theorem seamRegion_eq (h : ¬ Absent b k t₁ t₂ n q) (hd : IsData q → n ≤ 8 * T + 7) :
    seamRegion b k t₁ t₂ a f n q = potential a f n (q.role a) := by
  have h0 : ¬ IsIdleSeamAncilla b k t₁ t₂ q := fun h' => h (Or.inr h')
  have h4 : IsSeamQubit b k q → 8 * t₁ ≤ n ∧ n < 8 * t₂ := fun h1 => by
    by_contra h2
    exact h (Or.inl ⟨h1, h2⟩)
  unfold seamRegion
  rw [ite_eq_right h0]
  split_ifs with h1 h2 h3
  · rw [max_eq_left (h4 h1).1]
  · exact absurd (h4 h1).2 h2
  · rw [min_eq_left (hd h3)]
  · rfl

theorem seamRegion_succ_eq (h : ¬ Absent b k t₁ t₂ n q) (hs : IsSeamQubit b k q → n + 1 ≠ 8 * t₂)
    (hd : IsData q → n + 1 ≤ 8 * T + 7) :
    seamRegion b k t₁ t₂ a f (n + 1) q = potential a f (n + 1) (q.role a) := by
  refine seamRegion_eq (fun h' => h ?_) hd
  simp only [Absent] at h' ⊢
  rcases h' with ⟨h1, h2⟩ | h1
  · have := hs h1
    refine Or.inl ⟨h1, fun h3 => h2 ?_⟩
    omega
  · exact Or.inr h1

theorem seamFrame_eq (h : ¬ Absent b k t₁ t₂ n q) (n' : ℕ) :
    seamFrame b k t₁ t₂ a n' q = frame a n' q :=
  ite_eq_right fun h' => h (Or.inr h')

/-- **The condition for the regions**: an absent qubit has no region after a step in which a gate of
the printed circuit would copy its region to a present qubit, and a qubit of the seam has no region
when it is measured in the other basis. -/
structure IsSeamFun (b : CheckBasis) (m T k t₁ t₂ : ℕ) (a : CheckBasis) (f : ℤ × ℤ × ℤ → F2) :
    Prop where
  /-- The function is constant on the first side. -/
  left : ∃ c, ∀ t Y, f (t, 0, Y) = c
  /-- The function is constant on the second side. -/
  right : ∃ c, ∀ t Y, f (t, (m : ℤ) + 1, Y) = c
  /-- An absent target in the frame `Z`. -/
  target : a = .Z → ∀ n (c t : Qubit m T), HasCNOT n c t → ¬ Absent b k t₁ t₂ n c →
    Absent b k t₁ t₂ n t → potential a f (n + 1) (t.role a) = 0
  /-- An absent control in the frame `X`. -/
  control : a = .X → ∀ n (c t : Qubit m T), HasCNOT n c t → Absent b k t₁ t₂ n c →
    ¬ Absent b k t₁ t₂ n t → potential a f (n + 1) (c.role a) = 0
  /-- The measurement of the seam in the other basis. -/
  meas : a ≠ b → ∀ q : Qubit m T, IsSeamQubit b k q → potential a f (8 * t₂ - 1) (q.role a) = 0

/-- A present qubit with an operation in the printed circuit has one in the new circuit, except a
data qubit off the seam in the last step. -/
theorem last_of_no_op {n : ℕ} {q : Qubit m T} {op : TimedOp (Qubit m T)}
    (hA : ¬ Absent b k t₁ t₂ n q) (hop : HasOp b n op) (hqo : q ∈ op.support)
    (hq : ∀ op ∈ (seamCircuit b m T k t₁ t₂).ops n, q ∉ op.support) :
    IsData q ∧ ¬ IsSeamQubit b k q ∧ n = 8 * T + 7 := by
  have hsome : ∀ op', convert b k t₁ t₂ n op = some op' → q ∉ op'.support := fun op' h1 =>
    hq op' (mem_seam.2 ⟨op, hop, h1⟩)
  cases op with
  | cnot c t =>
    exfalso
    by_cases hAc : Absent b k t₁ t₂ n c <;> by_cases hAt : Absent b k t₁ t₂ n t <;>
      simp only [convert, hAc, hAt, ite_true, ite_false, Option.some.injEq, forall_eq',
        TimedOp.support, mem_singleton, mem_insert, reduceCtorEq] at hsome hqo
    · rcases hqo with rfl | rfl
      · exact hA hAc
      · exact hA hAt
    · rcases hqo with rfl | rfl
      · exact hA hAc
      · exact hsome rfl
    · rcases hqo with rfl | rfl
      · exact hsome rfl
      · exact hA hAt
    · exact hsome hqo
  | meas b' q' =>
    obtain rfl := mem_singleton.1 hqo
    by_cases hd : IsData q ∧ ¬ IsSeamQubit b k q
    · refine ⟨hd.1, hd.2, ?_⟩
      have hd1 := hd.1
      cases q <;> first | exact hop.2 | exact hd1.elim
    · simp only [convert, ite_eq_right hA, ite_eq_right hd, Option.some.injEq, forall_eq',
        TimedOp.support, mem_singleton, not_true_eq_false] at hsome
  | had q' =>
    obtain rfl := mem_singleton.1 hqo
    exact absurd (mem_singleton_self q) (hsome (.had q) (ite_eq_right hA))
  | _ =>
    obtain rfl := mem_singleton.1 hqo
    exfalso
    simp only [convert, ite_eq_right hA] at hsome
    split_ifs at hsome <;> exact hsome _ rfl (mem_singleton_self _)

/-- **The regions of the circuit with separate rounds, merge, and separate rounds.** -/
theorem isRegionT_seam (ht : t₁ < t₂) (ht₂ : t₂ ≤ T + 1) (hf : IsSeamFun b m T k t₁ t₂ a f) :
    (seamCircuit b m T k t₁ t₂).IsRegionT (seamFrame b k t₁ t₂ a) (seamParity b k t₁ t₂ a f)
      (seamRegion b k t₁ t₂ a f) := by
  obtain ⟨c₀, ha⟩ := hf.left
  obtain ⟨c₁, hb⟩ := hf.right
  have h := isRegion_potential (b := a) (T := T) ha hb
  -- a preparation or a waiting qubit of the printed circuit
  have hone : ∀ n < 8 * T + 8, ∀ q : Qubit m T,
      (∃ b', HasOp b n (.prep b' q)) ∨ HasOp b n (.idle q) →
      frame a n q = frame a (n + 1) q ∧
        potential a f n (q.role a) = potential a f (n + 1) (q.role a) := by
    rintro n hn q (⟨b', h1⟩ | h1)
    · have h2 := h.pull n hn _ (mem_ops.2 (h1.rebase a))
      cases q <;> exact h2
    · exact h.pull n hn _ (mem_ops.2 (h1.rebase a))
  have hcnot : ∀ n < 8 * T + 8, ∀ c t : Qubit m T, HasOp b n (.cnot c t) → _ :=
    fun n hn c t h1 => h.pull n hn _ (mem_ops.2 (h1.rebase a))
  refine ⟨fun n hn op' hop' => ?_, fun n hn q hq => ?_⟩
  · have hn : n < 8 * T + 8 := hn
    obtain ⟨op, hop, hc⟩ := mem_seam.1 hop'
    have hab := fun q hq => not_absent_of_convert (q := q) hc hq
    -- a qubit of a new operation that is neither the last one of the seam nor in the last step
    have hq2 : ∀ q ∈ op'.support, (IsSeamQubit b k q → n + 1 ≠ 8 * t₂) →
        (IsData q → n + 1 ≤ 8 * T + 7) → frame a n q = frame a (n + 1) q →
        potential a f n (q.role a) = potential a f (n + 1) (q.role a) →
        seamFrame b k t₁ t₂ a n q = seamFrame b k t₁ t₂ a (n + 1) q ∧
          seamRegion b k t₁ t₂ a f n q = seamRegion b k t₁ t₂ a f (n + 1) q := by
      intro q hq hs hd h1 h2
      rw [seamFrame_eq (hab q hq), seamFrame_eq (hab q hq), seamRegion_succ_eq (hab q hq) hs hd,
        seamRegion_eq (hab q hq) fun h => by have := hd h; omega]
      exact ⟨h1, h2⟩
    -- the measurement of a qubit of the seam
    have hseam : ∀ q : Qubit m T, op' = .meas b q → IsSeamQubit b k q → n + 1 = 8 * t₂ →
        op'.Pull (seamParity b k t₁ t₂ a f) (seamFrame b k t₁ t₂ a n)
          (seamFrame b k t₁ t₂ a (n + 1)) (seamRegion b k t₁ t₂ a f n)
          (seamRegion b k t₁ t₂ a f (n + 1)) := by
      rintro q rfl hs hn2
      have hq := hab q (mem_singleton_self _)
      have hi : ¬ IsIdleSeamAncilla b k t₁ t₂ q := fun h' => hq (Or.inr h')
      have hdat := frame_of_isData (a := a) hs.isData
      have h0 : seamRegion b k t₁ t₂ a f (n + 1) q = 0 := by
        unfold seamRegion
        rw [ite_eq_right hi, ite_eq_left hs, ite_eq_right (by omega)]
      have hu : seamParity b k t₁ t₂ a f q = potential a f n (q.role a) := by
        unfold seamParity
        rw [ite_eq_right hi, ite_eq_left hs, show 8 * t₂ - 1 = n by omega]
      refine ⟨by rw [seamFrame_eq hq, seamFrame_eq hq, hdat, hdat], ?_, fun hne => ⟨?_, h0⟩⟩
      · rw [h0, zero_add, hu, seamRegion_eq hq fun _ => by omega]
      · rw [seamFrame_eq hq, hdat] at hne
        rw [hu, show n = 8 * t₂ - 1 by omega]
        exact hf.meas hne q hs
    cases op with
    | prep b' q =>
      obtain ⟨h1, h2⟩ := hone n hn q (Or.inl ⟨b', hop⟩)
      have hd : IsData q → n = 0 := fun hd => by
        cases q <;> first | exact hop.2 | exact hd.elim
      have hgoal := hq2 q (support_mem_of_convert hc rfl)
        (fun hs => by have := hd hs.isData; omega) (fun h' => by have := hd h'; omega) h1 h2
      simp only [convert] at hc
      split_ifs at hc <;> cases hc <;> exact hgoal
    | idle q =>
      obtain ⟨h1, h2⟩ := hone n hn q (Or.inr hop)
      have hd : IsData q → n + 1 ≤ 8 * T + 7 := fun hd => by
        cases q <;> first | exact hop.2.1 | exact hd.elim
      by_cases hlast : IsSeamQubit b k q ∧ n + 1 = 8 * t₂
      · refine hseam q ?_ hlast.1 hlast.2
        have hne : ¬ (IsSeamQubit b k q ∧ n = 8 * t₁) := fun h' => by
          have := h'.2; have := hlast.2; omega
        simp only [convert, ite_eq_right hne, ite_eq_left hlast] at hc
        split_ifs at hc
        cases hc
        rfl
      · have hgoal := hq2 q (support_mem_of_convert hc rfl) (fun hs h' => hlast ⟨hs, h'⟩) hd h1 h2
        simp only [convert, ite_eq_right hlast] at hc
        split_ifs at hc <;> cases hc <;> exact hgoal
    | had q =>
      have h1 := h.pull n hn _ (mem_ops.2 (hop.rebase a))
      have hd : ¬ IsData q := fun hd => by cases q <;> first | exact hop | exact hd
      have hq := hab q (support_mem_of_convert hc rfl)
      simp only [convert] at hc
      split_ifs at hc
      cases hc
      refine h1.congr fun q' hq' => ?_
      obtain rfl := mem_singleton.1 hq'
      exact ⟨(seamFrame_eq hq _).symm, (seamFrame_eq hq _).symm,
        (seamRegion_eq hq fun h' => (hd h').elim).symm,
        (seamRegion_succ_eq hq (fun h' => (hd h'.isData).elim) fun h' => (hd h').elim).symm⟩
    | cnot c t =>
      obtain ⟨p1, p2, -, p4, p5⟩ := hcnot n hn c t hop
      have hn8 : 2 ≤ n % 8 ∧ n % 8 ≤ 5 ∧ n + 1 ≤ 8 * T + 7 := by
        cases c <;> cases t <;> simp only [HasOp, HasCNOT] at hop <;> omega
      have hfr : frame a (n + 1) c = a := (HasCNOT.frame_eq (b := a) hop).1
      by_cases hAc : Absent b k t₁ t₂ n c
      · by_cases hAt : Absent b k t₁ t₂ n t
        · simp only [convert, ite_eq_left hAc, ite_eq_left hAt] at hc
          cases hc
        · simp only [convert, ite_eq_left hAc, ite_eq_right hAt] at hc
          cases hc
          refine hq2 t (mem_singleton_self _) (fun _ => by omega) (fun _ => hn8.2.2) p2 ?_
          rw [hfr] at p5
          refine p5.trans ?_
          cases a
          · rw [ite_eq_right (by decide)]
            exact (congrArg (_ + ·) (hf.control rfl n c t hop hAc hAt)).trans (add_zero _)
          · rw [ite_eq_left rfl, add_zero]
      · by_cases hAt : Absent b k t₁ t₂ n t
        · simp only [convert, ite_eq_right hAc, ite_eq_left hAt] at hc
          cases hc
          refine hq2 c (mem_singleton_self _) (fun _ => by omega) (fun _ => hn8.2.2) p1 ?_
          rw [hfr] at p4
          refine p4.trans ?_
          cases a
          · rw [ite_eq_right (by decide), add_zero]
          · rw [ite_eq_left rfl]
            exact (congrArg (_ + ·) (hf.target rfl n c t hop hAc hAt)).trans (add_zero _)
        · simp only [convert, ite_eq_right hAc, ite_eq_right hAt] at hc
          cases hc
          refine (hcnot n hn c t hop).congr fun q' hq' => ?_
          have hq := hab q' hq'
          exact ⟨(seamFrame_eq hq _).symm, (seamFrame_eq hq _).symm,
            (seamRegion_eq hq fun _ => by omega).symm,
            (seamRegion_succ_eq hq (fun _ => by omega) fun _ => by omega).symm⟩
    | meas b' q =>
      have hq := hab q (support_mem_of_convert hc rfl)
      by_cases hs : IsSeamQubit b k q
      · have hd := hs.isData
        have hn7 : b' = b ∧ n = 8 * T + 7 := by cases q <;> first | exact hop | exact hd.elim
        have hrange : n < 8 * t₂ := by
          by_contra h'
          exact hq (Or.inl ⟨hs, fun h'' => h' h''.2⟩)
        refine hseam q ?_ hs (by omega)
        have hne : ¬ (IsData q ∧ ¬ IsSeamQubit b k q) := fun h' => h'.2 hs
        simp only [convert, ite_eq_right hq, ite_eq_right hne] at hc
        cases hc
        rw [hn7.1]
      · have hd : ¬ IsData q := fun hd => by
          simp only [convert, ite_eq_right hq, ite_eq_left (And.intro hd hs)] at hc
          cases hc
        have h1 := h.pull n hn _ (mem_ops.2 (hop.rebase a))
        simp only [convert, ite_eq_right hq, ite_eq_right fun h' : IsData q ∧ _ => hd h'.1] at hc
        cases hc
        have hi : ¬ IsIdleSeamAncilla b k t₁ t₂ q := fun h' => hq (Or.inr h')
        have hu : seamParity b k t₁ t₂ a f q = potential a f (measStep q) (q.role a) := by
          unfold seamParity
          rw [ite_eq_right hi, ite_eq_right hs, ite_eq_right hd]
        have h2 : (TimedOp.meas b' q).Pull (fun q => potential a f (measStep q) (q.role a))
            (frame a n) (frame a (n + 1)) (fun q => potential a f n (q.role a))
            fun q => potential a f (n + 1) (q.role a) := by
          cases q <;> first | exact (hd trivial).elim | exact h1
        have h3 := h2.congr (ψ := seamFrame b k t₁ t₂ a n) (ψ' := seamFrame b k t₁ t₂ a (n + 1))
          (s := seamRegion b k t₁ t₂ a f n) (s' := seamRegion b k t₁ t₂ a f (n + 1))
          fun q' hq' => by
            obtain rfl := mem_singleton.1 hq'
            exact ⟨(seamFrame_eq hq _).symm, (seamFrame_eq hq _).symm,
              (seamRegion_eq hq fun h' => (hd h').elim).symm,
              (seamRegion_succ_eq hq (fun h' => (hs h').elim) fun h' => (hd h').elim).symm⟩
        simpa only [TimedOp.Pull, hu] using h3
  · have hn : n < 8 * T + 8 := hn
    -- a data qubit off the seam at the last step
    have hlast : IsData q → ¬ IsSeamQubit b k q → n = 8 * T + 7 →
        seamFrame b k t₁ t₂ a n q = seamFrame b k t₁ t₂ a (n + 1) q ∧
          seamRegion b k t₁ t₂ a f n q = seamRegion b k t₁ t₂ a f (n + 1) q := by
      intro hd hs hn7
      have hi : ¬ IsIdleSeamAncilla b k t₁ t₂ q := fun h' => h'.not_isData hd
      unfold seamFrame seamRegion
      simp only [ite_eq_right hi, ite_eq_right hs, ite_eq_left hd, frame_of_isData hd, true_and]
      rw [min_eq_left (by omega), min_eq_right (by omega), hn7]
    by_cases hi : IsIdleSeamAncilla b k t₁ t₂ q
    · unfold seamFrame seamRegion
      simp only [ite_eq_left hi, and_self]
    by_cases hA : Absent b k t₁ t₂ n q
    · obtain ⟨hs, hr⟩ := hA.resolve_right hi
      unfold seamFrame seamRegion
      simp only [ite_eq_right hi, ite_eq_left hs, frame_of_isData hs.isData, true_and]
      by_cases h1 : n < 8 * t₁
      · rw [ite_eq_left (by omega), ite_eq_left (by omega), max_eq_right (by omega),
          max_eq_right (by omega)]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    by_cases hop : ∃ op, HasOp b n op ∧ q ∈ op.support
    · obtain ⟨op, hop, hqo⟩ := hop
      obtain ⟨h1, h2, h3⟩ := last_of_no_op hA hop hqo hq
      exact hlast h1 h2 h3
    · have hno : ∀ op ∈ (circuit a m T).ops n, q ∉ op.support := fun op h1 h2 =>
        hop ⟨rebase b op, (mem_ops.1 h1).rebase b, by rwa [rebase_support]⟩
      have hd : ¬ IsData q := fun hd => by
        obtain ⟨op, ⟨h1, h2⟩, -⟩ := existsUnique_op b hn (q := q)
          (by cases q <;> trivial)
        exact hop ⟨op, h1, h2⟩
      obtain ⟨h1, h2⟩ := h.stay n hn q hno
      rw [seamFrame_eq hA, seamFrame_eq hA, seamRegion_eq hA fun h' => (hd h').elim,
        seamRegion_succ_eq hA (fun h' => (hd h'.isData).elim) fun h' => (hd h').elim]
      exact ⟨h1, h2⟩

end Region

/-! ### The links of the faults -/

/-- The operations in the last step are measurements. -/
theorem lt_of_mem_seam {n : ℕ} {op : TimedOp (Qubit m T)}
    (h : op ∈ (seamCircuit b m T k t₁ t₂).ops n) (hm : ∀ b' q, op ≠ .meas b' q) {q : Qubit m T}
    (hq : q ∈ op.support) :
    (IsSeamQubit b k q → n + 1 ≠ 8 * t₂) ∧ (IsData q → n + 1 ≤ 8 * T + 7) := by
  obtain ⟨o, ho, hc⟩ := mem_seam.1 h
  cases o with
  | prep b' q' =>
    obtain rfl := mem_singleton.1 (support_convert hc hq)
    have hd : IsData q → n = 0 := fun hd => by
      cases q <;> first | exact ho.2 | exact hd.elim
    exact ⟨fun hs => by have := hd hs.isData; omega, fun h' => by have := hd h'; omega⟩
  | idle q' =>
    obtain rfl := mem_singleton.1 (support_convert hc hq)
    refine ⟨fun hs h2 => ?_, fun hd => ?_⟩
    · have hA := not_absent_of_convert hc hq
      simp only [convert, ite_eq_right hA, ite_eq_left (And.intro hs h2)] at hc
      split_ifs at hc with h3
      · have h4 := h3.2
        have hn : ¬ (8 * t₁ + 1 = 8 * t₂) := by omega
        exact hn (h4 ▸ h2)
      · cases hc
        exact hm b q rfl
    · cases q <;> first | exact ho.2.1 | exact hd.elim
  | had q' =>
    obtain rfl := mem_singleton.1 (support_convert hc hq)
    have hd : ¬ IsData q := fun hd => by cases q <;> first | exact ho | exact hd
    exact ⟨fun hs => (hd hs.isData).elim, fun h' => (hd h').elim⟩
  | cnot c t =>
    have hn8 : 2 ≤ n % 8 ∧ n % 8 ≤ 5 ∧ n + 1 ≤ 8 * T + 7 := by
      cases c <;> cases t <;> simp only [HasOp, HasCNOT] at ho <;> omega
    exact ⟨fun _ => by omega, fun _ => hn8.2.2⟩
  | meas b' q' =>
    simp only [convert] at hc
    split_ifs at hc
    cases hc
    exact (hm b' q' rfl).elim

/-- The wires of the faults, with the frames of the memory experiment. -/
theorem wire_seam (a : CheckBasis) (μ : (seamCircuit b m T k t₁ t₂).Mech) :
    (seamCircuit b m T k t₁ t₂).wire (seamFrame b k t₁ t₂ a) μ =
      (seamCircuit b m T k t₁ t₂).wire (frame a) μ := by
  unfold TimedCircuit.wire
  split_ifs with h
  · obtain ⟨o, ho, hc⟩ := mem_seam.1 h
    have hA := fun q hq => seamFrame_eq (a := a) (not_absent_of_convert (q := q) hc hq)
    generalize μ.2.1 = op at hA
    cases op with
    | cnot c t =>
      simp only [TimedOp.wire, hA c (by simp [TimedOp.support])]
    | _ => simp only [TimedOp.wire, hA _ (mem_singleton_self _)]
  · rfl

/-- **The link of a fault**, as in the memory experiment. -/
noncomputable def seamLab (b : CheckBasis) (m T k t₁ t₂ : ℕ) (a : CheckBasis)
    (μ : (seamCircuit b m T k t₁ t₂).Mech) : Option (Sym2 (ℤ × ℤ × ℤ)) :=
  ((seamCircuit b m T k t₁ t₂).wire (frame a) μ).bind fun w => link a w.1 (w.2.role a)

/-- **The sign of a fault for a function on the vertices** is the sum of the function over the ends
of the link of the fault. -/
theorem faultSign_seam {f : ℤ × ℤ × ℤ → F2} (ht : t₁ < t₂) (ht₂ : t₂ ≤ T + 1)
    (hf : IsSeamFun b m T k t₁ t₂ a f) (μ : (seamCircuit b m T k t₁ t₂).Mech) :
    (seamCircuit b m T k t₁ t₂).faultSign (seamFrame b k t₁ t₂ a) (seamRegion b k t₁ t₂ a f) μ =
      (seamLab b m T k t₁ t₂ a μ).elim 0 (endSum f) := by
  rw [(isRegionT_seam ht ht₂ hf).faultSign_eq, wire_seam]
  unfold seamLab
  cases hw : (seamCircuit b m T k t₁ t₂).wire (frame a) μ with
  | none => rfl
  | some w =>
    rw [Option.elim_some, Option.bind_some]
    refine Eq.trans ?_ (show potential a f w.1 (w.2.role a) = _ from rfl)
    unfold TimedCircuit.wire at hw
    split_ifs at hw with h
    obtain ⟨n, op, P⟩ := μ
    have hA := fun q hq => (mem_seam.1 h).elim fun o ho => not_absent_of_convert (q := q) ho.2 hq
    obtain ⟨hq, hn⟩ := TimedOp.wire_mem hw
    rcases hn with hn | ⟨hn, hm⟩
    · rw [hn]
      exact seamRegion_eq (hA _ hq) fun _ => by
        have h1 : (n : ℕ) < 8 * T + 8 := n.isLt
        change (n : ℕ) ≤ 8 * T + 7
        omega
    · rw [hn]
      obtain ⟨h1, h2⟩ := lt_of_mem_seam h hm hq
      exact seamRegion_succ_eq (hA _ hq) h1 h2

/-! ### Functions on the vertices with regions -/

/-- In the preserved basis every function on the vertices that is constant on the two sides has
regions. -/
theorem isSeamFun_preserved {f : ℤ × ℤ × ℤ → F2} {c c' : F2} (hl : ∀ t Y, f (t, 0, Y) = c)
    (hr : ∀ t Y, f (t, (m : ℤ) + 1, Y) = c') : IsSeamFun b m T k t₁ t₂ b f where
  left := ⟨c, hl⟩
  right := ⟨c', hr⟩
  target := by
    rintro rfl n c t h hc ht
    exfalso
    cases c <;> cases t <;> simp only [HasCNOT] at h <;>
      first
      | (simp only [Absent, IsSeamQubit, IsIdleSeamAncilla, Qubit.role, false_and, false_or,
          or_false, not_false_eq_true] at hc ht; done)
      | (simp only [Absent, IsSeamQubit, IsIdleSeamAncilla, Qubit.role, false_and, false_or,
          or_false] at hc ht; omega)
  control := by
    rintro rfl n c t h hc ht
    exfalso
    cases c <;> cases t <;> simp only [HasCNOT] at h <;>
      first
      | (simp only [Absent, IsSeamQubit, IsIdleSeamAncilla, Qubit.role, Qubit.transpose, false_and,
          false_or, or_false] at hc ht; done)
      | (simp only [Absent, IsSeamQubit, IsIdleSeamAncilla, Qubit.role, Qubit.transpose, false_and,
          false_or, or_false] at hc ht; omega)
  meas h := absurd rfl h

/-- The region of an absent qubit in the measured basis, if the function is constant on the past and
on the future of the seam. -/
theorem potential_absent (hab : a ≠ b) {f : ℤ × ℤ × ℤ → F2} {c c' : F2}
    (hp : ∀ t Y, t ≤ (t₁ : ℤ) → f (t, (k : ℤ) + 1, Y) = c)
    (hq : ∀ t Y, (t₂ : ℤ) ≤ t → f (t, (k : ℤ) + 1, Y) = c') {n : ℕ} {q : Qubit m T}
    (h : (IsSeamQubit b k q ∧ (n ≤ 8 * t₁ ∨ 8 * t₂ ≤ n + 1)) ∨ IsIdleSeamAncilla b k t₁ t₂ q) :
    potential a f n (q.role a) = 0 := by
  have hl := lag_mem a
  have hcc : ∀ x : F2, x + x = 0 := CharTwo.add_self_eq_zero
  -- the role in the measured basis
  have hrole : (∃ i Y, q.role a = .v i Y ∧ i.val = k ∧ (n ≤ 8 * t₁ ∨ 8 * t₂ ≤ n + 1)) ∨
      ∃ r i Y, q.role a = .za r i Y ∧ i.val = k ∧ ¬ (t₁ ≤ r.val ∧ r.val < t₂) := by
    cases a <;> cases b <;> try exact absurd rfl hab
    all_goals
      cases q <;> simp only [IsSeamQubit, IsIdleSeamAncilla, Qubit.role, Qubit.transpose,
        false_and, false_or, or_false] at h <;>
        first
        | exact Or.inl ⟨_, _, rfl, h⟩
        | exact Or.inr ⟨_, _, _, rfl, h⟩
  rcases hrole with ⟨i, Y, hr, hi, hn⟩ | ⟨r, i, Y, hr, hi, hr2⟩
  · rw [hr]
    by_cases hT : n ≤ 8 * T + 7
    · rw [potential_v f hT rfl rfl, hi]
      rcases hn with hn | hn
      · rw [hp _ _ (by omega), hp _ _ (by omega), hcc]
      · rw [hq _ _ (by omega), hq _ _ (by omega), hcc]
    · exact potential_data_last f (by omega)
  · rw [hr]
    by_cases hT : n ≤ 8 * r + 7
    · rw [potential_za f hT, hi]
      by_cases h1 : t₁ ≤ r.val
      · rw [hq _ _ (by omega), hq _ _ (by omega), hcc]
      · rw [hp _ _ (by omega), hp _ _ (by omega), hcc]
    · exact potential_za_eq_zero f (by omega) _ _

/-- In the measured basis a function on the vertices has regions if it is constant on the two sides,
on the past, and on the future of the seam. -/
theorem isSeamFun_measured (hab : a ≠ b) {f : ℤ × ℤ × ℤ → F2} {c₀ c₁ c c' : F2}
    (hl : ∀ t Y, f (t, 0, Y) = c₀) (hr : ∀ t Y, f (t, (m : ℤ) + 1, Y) = c₁)
    (hp : ∀ t Y, t ≤ (t₁ : ℤ) → f (t, (k : ℤ) + 1, Y) = c)
    (hq : ∀ t Y, (t₂ : ℤ) ≤ t → f (t, (k : ℤ) + 1, Y) = c') :
    IsSeamFun b m T k t₁ t₂ a f where
  left := ⟨c₀, hl⟩
  right := ⟨c₁, hr⟩
  target _ n c t _ _ h := potential_absent hab hp hq
    (h.imp (fun h => ⟨h.1, by have := h.2; omega⟩) id)
  control _ n c t _ h _ := potential_absent hab hp hq
    (h.imp (fun h => ⟨h.1, by have := h.2; omega⟩) id)
  meas _ q h := potential_absent hab hp hq (Or.inl ⟨h, by omega⟩)

end FowlerCircuit
