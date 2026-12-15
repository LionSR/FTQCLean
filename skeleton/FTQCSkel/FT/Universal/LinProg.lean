/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.Program
import FTQCSkel.FT.Universal.LinSpan

/-!
# A parallel schedule of the program of a circuit with feed-forward

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.1 (locations
in time steps, several locations per step on disjoint qubits, classical results controlling
later locations) and Theorem 10.4 (size `O(T polylog (T / ε))`).

`FProg.prog A J` lists the locations of the memory model of a circuit with feed-forward `A`:
one reset per qubit, then the translation `trOp` of every location of `A`. `ParBook` runs it
one location per step, which makes the filled circuit quadratic. Here the locations of `A` get
time steps `θ : A.C.L → ℕ`; the condition `OpSched` says that two locations sharing a step, or
listed against the order of their steps, act on disjoint qubits and do not read each other's
records. The program then runs at the steps `progTime A J θ`: the location of `A` at step `θ l`
at the steps `2 θ l + 2` (and `2 θ l + 3` for the measurement of its record qubit), the reset
of a qubit one step before its first location, the reset of a record qubit one step before its
location, the two final idle locations at the steps `1` and `2`. This is a valid schedule, and
the spans of its qubits are twice those of the circuit plus a constant per qubit and per
label, so the filled circuit has size linear in the number of locations plus the spans.

## Main definitions

* `FProg.PhIndep`, `FProg.OpSched`: a schedule of the labels of a list of locations.
* `FProg.labelsOn`, `FProg.opSpan`, `FProg.firstT`: the locations on a qubit, its span, its
  first step.
* `FProg.progTime`: the schedule of the program.

## Main statements

* `FProg.isSched_progTime`: the schedule of the program is valid.
* `FProg.sum_span_progTime_le`, `FProg.wtot_prog_le`, `FProg.wlen_prog_le`: the size of the
  filled program and the wait locations before one location.
-/

open Finset

namespace HilbertMB

namespace MemTower

namespace QK

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **Two locations with their steps that may be listed in this order**: if the second is not
at a later step than the first, they act on disjoint qubits and neither reads a memory slot the
other writes. -/
def SchedPair (p p' : QK Q × ℕ) : Prop :=
  p'.2 ≤ p.2 → Disjoint p.1.supp p'.1.supp ∧ p.1.ReadsOn {x | x ∉ p'.1.wr} ∧
    p'.1.ReadsOn {x | x ∉ p.1.wr}

/-- Two locations at increasing steps may be listed in this order. -/
theorem schedPair_of_lt {p p' : QK Q × ℕ} (h : p.2 < p'.2) : SchedPair p p' :=
  fun h' => absurd h (not_lt.mpr h')

end QK

namespace QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type}

/-- **A valid schedule from a list of located steps**: if the entry `j` of a list is the
location `j` with its step and the entries of the list may be listed in their order, the
schedule is valid. -/
theorem isSched_of_pairwise (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) {l : List (QK Q × ℕ)}
    (hl : ∀ j : Fin (n + 2), l[j.val]? = some (A.kind j, τ j))
    (hp : l.Pairwise QK.SchedPair) : A.IsSched τ := by
  intro i j hij hji
  obtain ⟨hi, ei⟩ := List.getElem?_eq_some_iff.1 (hl i)
  obtain ⟨hj, ej⟩ := List.getElem?_eq_some_iff.1 (hl j)
  have h := List.pairwise_iff_getElem.1 hp i j hi hj hij
  rw [ei, ej] at h
  exact h hji

/-- **The span of a qubit from a list of located steps** containing every location with its
step: at most a bound on the differences of the steps of two entries on the qubit. -/
theorem span_le_of_mem (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) {l : List (QK Q × ℕ)}
    (hl : ∀ j : Fin (n + 2), (A.kind j, τ j) ∈ l) {q : Q} {B : ℕ}
    (h : ∀ p ∈ l, ∀ p' ∈ l, q ∈ p.1.supp → q ∈ p'.1.supp → p'.2 - p.2 ≤ B) :
    A.span τ q ≤ B :=
  Finset.sup_le fun ij hij => by
    obtain ⟨hi, hj⟩ := Finset.mem_product.1 hij
    exact h _ (hl ij.1) _ (hl ij.2) (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2

end QSpec

namespace FProg

open HilbertStrip CSSTower MTower

/-- Zipping two concatenations of blocks of equal lengths zips the blocks. -/
theorem zip_flatMap {α β γ : Type*} {P : List α} {f : α → List β} {g : α → List γ}
    (h : ∀ x ∈ P, (f x).length = (g x).length) :
    (P.flatMap f).zip (P.flatMap g) = P.flatMap fun x => (f x).zip (g x) := by
  induction P with
  | nil => rfl
  | cons x P ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons,
      List.zip_append (h x List.mem_cons_self),
      ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

section Reset

variable {Q : Type} [Fintype Q] [DecidableEq Q]

omit [Fintype Q] in
/-- The reset of `u` acts on `u` only. -/
theorem supp_resetK (J : Finset Q) (u : Q) : (resetK J u).supp = {u} := by
  unfold resetK
  split_ifs <;> rfl

omit [Fintype Q] in
/-- The reset of `u` writes no memory slot. -/
theorem wr_resetK (J : Finset Q) (u : Q) : (resetK J u).wr = ∅ := by
  unfold resetK
  split_ifs <;> rfl

/-- The reset of `u` reads no memory slot. -/
theorem readsOn_resetK (J : Finset Q) (u : Q) (S : Set Q) : (resetK J u).ReadsOn S := by
  unfold resetK
  split_ifs
  · exact QK.readsOn_inj _ _
  · exact QK.readsOn_prep _ _

end Reset

section Generic

variable {L Q : Type}

/-- **The flag of `l` does not read the record of `z`**: the phase flag `ph κ l` is unchanged
when the record `κ` changes at `z` only. -/
def PhIndep (ph : (L → Bool) → L → Bool) (z l : L) : Prop :=
  ∀ κ κ' : L → Bool, (∀ w, w ≠ z → κ w = κ' w) → ph κ l = ph κ' l

/-- **A schedule of the labels of a list of locations** (Definition 10.1): two locations of the
list whose steps are not in the order of the list act on disjoint qubits, and neither flag
reads the record of the other. -/
def OpSched (ph : (L → Bool) → L → Bool) (θ : L → ℕ) (P : List (L × Op Q)) : Prop :=
  P.Pairwise fun x y => θ y.1 ≤ θ x.1 →
    x.2.supp.Disjoint y.2.supp ∧ PhIndep ph x.1 y.1 ∧ PhIndep ph y.1 x.1

/-- **Steps increasing along the list** are a schedule. -/
theorem opSched_of_lt (ph : (L → Bool) → L → Bool) {θ : L → ℕ} {P : List (L × Op Q)}
    (h : P.Pairwise fun x y => θ x.1 < θ y.1) : OpSched ph θ P :=
  h.imp fun hxy hyx => absurd hxy (not_lt.mpr hyx)

variable [DecidableEq L] [DecidableEq Q]

/-- **The labels of the locations on the qubit `q`.** -/
def labelsOn (P : List (L × Op Q)) (q : Q) : Finset L :=
  ((P.filter fun x => decide (q ∈ x.2.supp)).map Prod.fst).toFinset

/-- **The span of the qubit `q`**: the largest number of steps from one location on `q` to
another; `0` without two locations on `q`. -/
def opSpan (θ : L → ℕ) (P : List (L × Op Q)) (q : Q) : ℕ :=
  (labelsOn P q ×ˢ labelsOn P q).sup fun p => θ p.2 - θ p.1

/-- **The first step of the qubit `q`**: the least step of a location on `q`; `0` without a
location on `q`. -/
def firstT (θ : L → ℕ) (P : List (L × Op Q)) (q : Q) : ℕ :=
  ((P.filter fun x => decide (q ∈ x.2.supp)).map fun x => θ x.1).min?.getD 0

/-- Two locations on `q` are at most the span of `q` apart. -/
theorem sub_le_opSpan (θ : L → ℕ) {P : List (L × Op Q)} {q : Q} {x y : L × Op Q} (hx : x ∈ P)
    (hy : y ∈ P) (hqx : q ∈ x.2.supp) (hqy : q ∈ y.2.supp) : θ y.1 - θ x.1 ≤ opSpan θ P q := by
  have hm : ∀ z ∈ P, q ∈ z.2.supp → z.1 ∈ labelsOn P q := fun z hz hq =>
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨z, List.mem_filter.mpr ⟨hz, by simpa using hq⟩,
      rfl⟩)
  have h : (x.1, y.1) ∈ labelsOn P q ×ˢ labelsOn P q :=
    Finset.mem_product.mpr ⟨hm x hx hqx, hm y hy hqy⟩
  exact Finset.le_sup (f := fun p : L × L => θ p.2 - θ p.1) h

omit [DecidableEq L] in
/-- **The first step of a qubit with a location**: the step of a location on `q`, at most the
step of every location on `q`. -/
theorem firstT_spec (θ : L → ℕ) {P : List (L × Op Q)} {q : Q} {x : L × Op Q} (hx : x ∈ P)
    (hq : q ∈ x.2.supp) : (∃ x₀ ∈ P, q ∈ x₀.2.supp ∧ firstT θ P q = θ x₀.1) ∧
      ∀ y ∈ P, q ∈ y.2.supp → firstT θ P q ≤ θ y.1 := by
  set M := (P.filter fun x => decide (q ∈ x.2.supp)).map fun x => θ x.1 with hM
  have hmem : ∀ y ∈ P, q ∈ y.2.supp → θ y.1 ∈ M := fun y hy hqy =>
    List.mem_map.2 ⟨y, List.mem_filter.2 ⟨hy, decide_eq_true hqy⟩, rfl⟩
  obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1
    (mt List.min?_eq_none_iff.1 (List.ne_nil_of_mem (hmem x hx hq)))
  have hf : firstT θ P q = m := by
    change M.min?.getD 0 = m
    rw [hm, Option.getD_some]
  obtain ⟨hmM, hle⟩ := List.min?_eq_some_iff.1 hm
  obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.1 hmM
  obtain ⟨hx₀P, hq₀⟩ := List.mem_filter.1 hx₀
  exact ⟨⟨x₀, hx₀P, of_decide_eq_true hq₀, hf⟩, fun y hy hqy => hf ▸ hle _ (hmem y hy hqy)⟩

end Generic

section Prog

variable {Out : Type} (A : FCircuit Out)

/-- **The steps of the locations of `trOp A x`**: `2 θ l + 2`, and `2 θ l + 3` for the
measurement of the record qubit. -/
def trTs (θ : A.C.L → ℕ) (x : A.C.L × Op A.C.Q) : List ℕ :=
  match x.2 with
  | .meas _ => [2 * θ x.1 + 2, 2 * θ x.1 + 3]
  | _ => [2 * θ x.1 + 2]

/-- **The step of the reset of a qubit of the program**: one step before the first location on
a qubit of the circuit, one step before its location on a record qubit, the step `0` on the
spare qubit. -/
def resetT (θ : A.C.L → ℕ) : UQ A → ℕ
  | .inl q => 2 * firstT θ A.C.prog q + 1
  | .inr (some l) => 2 * θ l + 1
  | .inr none => 0

/-- **The steps of the locations of the program**, in the order of `progKs A J`. -/
noncomputable def progTs (θ : A.C.L → ℕ) : List ℕ :=
  (Finset.univ : Finset (UQ A)).toList.map (resetT A θ) ++ A.C.prog.flatMap (trTs A θ)

/-- **The schedule of the program of a circuit with feed-forward**: the steps `progTs`, and
the steps `1` and `2` for the two final idle locations on the spare qubit. -/
noncomputable def progTime (J : Finset A.C.Q) (θ : A.C.L → ℕ)
    (j : Fin ((progKs A J).length + 2)) : ℕ :=
  (progTs A θ).getD j.val (j.val - (progKs A J).length + 1)

/-- The steps of the translation of a location are as many as its locations. -/
theorem length_trTs (θ : A.C.L → ℕ) (x : A.C.L × Op A.C.Q) :
    (trTs A θ x).length = (trOp A x).length := by
  obtain ⟨l, op⟩ := x
  cases op <;> simp [trTs, trOp, apply_ite List.length]

/-- The steps of the program are as many as its locations. -/
theorem length_progTs (J : Finset A.C.Q) (θ : A.C.L → ℕ) :
    (progTs A θ).length = (progKs A J).length := by
  simp only [progTs, progKs, bodyKs, resetKs, List.length_append, List.length_map,
    List.length_flatMap, length_trTs]

/-- **The locations of the program with their steps**: the pairs of `progKs` and `progTs`,
then the two final idle locations on the spare qubit at the steps `1` and `2`. -/
noncomputable def progSt (J : Finset A.C.Q) (θ : A.C.L → ℕ) : List (QK (UQ A) × ℕ) :=
  (progKs A J).zip (progTs A θ) ++ [(QK.idle (.inr none), 1), (QK.idle (.inr none), 2)]

/-- The entry `j` of `progSt` is the location `j` of the program with its step. -/
theorem getElem?_progSt (J : Finset A.C.Q) (θ : A.C.L → ℕ)
    (j : Fin ((progKs A J).length + 2)) :
    (progSt A J θ)[j.val]? = some ((prog A J).kind j, progTime A J θ j) := by
  have hl := length_progTs A J θ
  change _ = some ((progKs A J).getD j.val (QK.idle (.inr none)),
    (progTs A θ).getD j.val (j.val - (progKs A J).length + 1))
  rcases lt_or_ge j.val (progKs A J).length with hj | hj
  · rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (by rw [hl]; exact hj), progSt,
      List.getElem?_append_left (by simpa [hl] using hj), List.getElem?_zip_eq_some]
    exact ⟨List.getElem?_eq_getElem _, List.getElem?_eq_getElem _⟩
  · rw [List.getD_eq_default _ _ hj, List.getD_eq_default _ _ (by rw [hl]; exact hj), progSt,
      List.getElem?_append_right (by simpa [hl] using hj)]
    rcases (by omega : j.val = (progKs A J).length ∨ j.val = (progKs A J).length + 1) with
      e | e <;> simp [e, hl]

/-- **The located steps of the program**: the resets, the translations of the locations of the
circuit, the two final idle locations. -/
theorem progSt_eq (J : Finset A.C.Q) (θ : A.C.L → ℕ) :
    progSt A J θ = (Finset.univ : Finset (UQ A)).toList.map (fun u =>
        (resetK (J.map ⟨Sum.inl, Sum.inl_injective⟩) u, resetT A θ u)) ++
      A.C.prog.flatMap (fun x => (trOp A x).zip (trTs A θ x)) ++
      [(QK.idle (.inr none), 1), (QK.idle (.inr none), 2)] := by
  rw [progSt, progKs, progTs, resetKs, bodyKs, List.zip_append (by simp), List.zip_map',
    zip_flatMap fun x _ => (length_trTs A θ x).symm]

/-- **The locations of the translation of `x` with their steps**: at the steps `2 θ x.1 + 2`
and `2 θ x.1 + 3`; a qubit of such a location is a qubit `inl q` of `x`, at the step
`2 θ x.1 + 2`, or the record qubit of `x`; it writes only the record qubit of `x`; and it does
not read the record qubit of a label `w` whose record the flag of `x` does not read. -/
theorem mem_zip_trOp (θ : A.C.L → ℕ) {x : A.C.L × Op A.C.Q} {p : QK (UQ A) × ℕ}
    (hp : p ∈ (trOp A x).zip (trTs A θ x)) :
    2 * θ x.1 + 2 ≤ p.2 ∧ p.2 ≤ 2 * θ x.1 + 3 ∧
      (∀ u ∈ p.1.supp, (∃ q ∈ x.2.supp, u = .inl q ∧ p.2 = 2 * θ x.1 + 2) ∨
        u = .inr (some x.1)) ∧
      p.1.wr ⊆ {.inr (some x.1)} ∧
      ∀ w, PhIndep A.ph w x.1 → p.1.ReadsOn {z | z ≠ .inr (some w)} := by
  obtain ⟨l, op⟩ := x
  dsimp only
  cases op with
  | prep q =>
    obtain rfl : p = (.prep (.inl q), 2 * θ l + 2) := by simpa [trOp, trTs] using hp
    refine ⟨le_rfl, by omega, fun u hu => Or.inl ⟨q, by simp [Op.supp], ?_, rfl⟩,
      by simp [QK.wr], fun _ _ => QK.readsOn_prep _ _⟩
    simpa [QK.supp, QK.op, MemEC.QOp.supp] using hu
  | cnot a b h =>
    obtain rfl : p = (.cx (.inl a) (.inl b), 2 * θ l + 2) := by simpa [trOp, trTs] using hp
    refine ⟨le_rfl, by omega, fun u hu => Or.inl ?_, by simp [QK.wr],
      fun _ _ => QK.readsOn_cx _ _ _⟩
    simp only [QK.supp, QK.op, MemEC.QOp.supp, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact ⟨a, by simp [Op.supp], rfl, rfl⟩
    · exact ⟨b, by simp [Op.supp], rfl, rfl⟩
  | meas q =>
    have hp' : p = (.cx (.inl q) (.inr (some l)), 2 * θ l + 2) ∨
        p = (.measZ (.inr (some l)), 2 * θ l + 3) := by
      simpa [trOp, trTs] using hp
    rcases hp' with rfl | rfl
    · refine ⟨le_rfl, by omega, fun u hu => ?_, by simp [QK.wr],
        fun _ _ => QK.readsOn_cx _ _ _⟩
      simp only [QK.supp, QK.op, MemEC.QOp.supp, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact Or.inl ⟨q, by simp [Op.supp], rfl, rfl⟩
      · exact Or.inr rfl
    · refine ⟨by omega, le_rfl, fun u hu => Or.inr ?_, by simp [QK.wr],
        fun _ _ => QK.readsOn_measZ _ _⟩
      simpa [QK.supp, QK.op, MemEC.QOp.supp] using hu
  | wait q =>
    cases hh : A.had (fun _ => false) l
    · obtain rfl : p = (.phase (.inl q) fun m =>
          if A.ph (recOf A m) l then (if A.C.dg l then 3 else 1) else 0, 2 * θ l + 2) := by
        simpa [trOp, trTs, hh] using hp
      refine ⟨le_rfl, by omega, fun u hu => Or.inl ⟨q, by simp [Op.supp], ?_, rfl⟩,
        by simp [QK.wr], fun w hw => QK.readsOn_phase _ fun m m' hm => ?_⟩
      · simpa [QK.supp, QK.op, MemEC.QOp.supp] using hu
      · have he : A.ph (recOf A m) l = A.ph (recOf A m') l :=
          hw _ _ fun v hv => by
            simp only [recOf]
            rw [hm _ (by simpa using hv)]
        simp only [he]
    · obtain rfl : p = (.had (.inl q), 2 * θ l + 2) := by simpa [trOp, trTs, hh] using hp
      refine ⟨le_rfl, by omega, fun u hu => Or.inl ⟨q, by simp [Op.supp], ?_, rfl⟩,
        by simp [QK.wr], fun _ _ => QK.readsOn_had _ _⟩
      simpa [QK.supp, QK.op, MemEC.QOp.supp] using hu

/-- The steps of the translation of a location increase along it. -/
theorem pairwise_zip_trOp (θ : A.C.L → ℕ) (x : A.C.L × Op A.C.Q) :
    ((trOp A x).zip (trTs A θ x)).Pairwise fun p p' => p.2 < p'.2 := by
  obtain ⟨l, op⟩ := x
  cases op with
  | wait q => cases hh : A.had (fun _ => false) l <;> simp [trOp, trTs, hh]
  | _ => simp [trOp, trTs]

/-- **A reset before a location of the body**: the body acts on a qubit only after its reset. -/
theorem schedPair_reset_trOp (J' : Finset (UQ A)) (θ : A.C.L → ℕ) (u : UQ A)
    {x : A.C.L × Op A.C.Q} (hx : x ∈ A.C.prog) {p : QK (UQ A) × ℕ}
    (hp : p ∈ (trOp A x).zip (trTs A θ x)) : QK.SchedPair (resetK J' u, resetT A θ u) p := by
  intro hle
  obtain ⟨h1, -, h3, -, -⟩ := mem_zip_trOp A θ hp
  refine ⟨?_, readsOn_resetK _ _ _, p.1.readsOn_of_forall_mem fun z => by simp [wr_resetK]⟩
  rw [supp_resetK, Finset.disjoint_singleton_left]
  intro hu
  rcases h3 u hu with ⟨q, hq, rfl, he⟩ | rfl
  · have := (firstT_spec θ hx hq).2 x hx hq
    simp only [resetT] at hle
    omega
  · simp only [resetT] at hle
    omega

/-- **Two locations of the body listed against their steps** belong to locations of the circuit
listed against their steps, which act on disjoint qubits and do not read each other's records. -/
theorem schedPair_trOp {θ : A.C.L → ℕ} {x y : A.C.L × Op A.C.Q} (hne : x.1 ≠ y.1)
    (hθ : θ y.1 ≤ θ x.1 →
      x.2.supp.Disjoint y.2.supp ∧ PhIndep A.ph x.1 y.1 ∧ PhIndep A.ph y.1 x.1)
    {p p' : QK (UQ A) × ℕ} (hp : p ∈ (trOp A x).zip (trTs A θ x))
    (hp' : p' ∈ (trOp A y).zip (trTs A θ y)) : QK.SchedPair p p' := by
  intro hle
  obtain ⟨h1, h2, h3, h4, h5⟩ := mem_zip_trOp A θ hp
  obtain ⟨h1', h2', h3', h4', h5'⟩ := mem_zip_trOp A θ hp'
  obtain ⟨hd, hi, hi'⟩ := hθ (by omega)
  refine ⟨Finset.disjoint_left.2 fun u hu hu' => ?_,
    (h5 _ hi').mono fun z hz hzw => hz (Finset.mem_singleton.1 (h4' hzw)),
    (h5' _ hi).mono fun z hz hzw => hz (Finset.mem_singleton.1 (h4 hzw))⟩
  rcases h3 u hu with ⟨q, hq, rfl, -⟩ | rfl <;> rcases h3' _ hu' with ⟨q', hq', e, -⟩ | e
  · exact hd hq (by rwa [Sum.inl_injective e])
  · exact Sum.inl_ne_inr e
  · exact Sum.inr_ne_inl e
  · exact hne (Option.some_injective _ (Sum.inr_injective e))

/-- **The located steps of the program may be listed in their order** when the steps of the
circuit are a schedule. -/
theorem pairwise_progSt (J : Finset A.C.Q) {θ : A.C.L → ℕ} (hθ : OpSched A.ph θ A.C.prog) :
    (progSt A J θ).Pairwise QK.SchedPair := by
  rw [progSt_eq, List.pairwise_append, List.pairwise_append]
  refine ⟨⟨?_, ?_, ?_⟩, List.pairwise_pair.2 (QK.schedPair_of_lt (by simp)), ?_⟩
  · refine List.pairwise_map.2 ((Finset.nodup_toList _).imp fun hne _ =>
      ⟨?_, readsOn_resetK _ _ _, readsOn_resetK _ _ _⟩)
    rw [supp_resetK, supp_resetK, Finset.disjoint_singleton]
    exact hne
  · refine List.pairwise_flatMap.2 ⟨fun x _ => (pairwise_zip_trOp A θ x).imp
      QK.schedPair_of_lt, ?_⟩
    exact (hθ.and (List.pairwise_map.1 A.C.nodup)).imp fun h _ hp _ hp' =>
      schedPair_trOp A h.2 h.1 hp hp'
  · intro a ha b hb
    obtain ⟨u, -, rfl⟩ := List.mem_map.1 ha
    obtain ⟨x, hx, hb⟩ := List.mem_flatMap.1 hb
    exact schedPair_reset_trOp A _ θ u hx hb
  · intro a ha b hb hle
    obtain ⟨hb1, hb2⟩ : b.1 = QK.idle (.inr none) ∧ 1 ≤ b.2 := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
      rcases hb with rfl | rfl <;> simp
    refine ⟨?_, QSpec.readsOn_pair_of_idle (Or.inr hb1)⟩
    rw [hb1, QK.supp_idle, Finset.disjoint_singleton_right]
    rcases List.mem_append.1 ha with ha | ha
    · obtain ⟨u, -, rfl⟩ := List.mem_map.1 ha
      rw [supp_resetK, Finset.mem_singleton]
      rintro rfl
      simp only [resetT] at hle
      omega
    · obtain ⟨x, -, hx⟩ := List.mem_flatMap.1 ha
      intro h
      rcases (mem_zip_trOp A θ hx).2.2.1 _ h with ⟨q, -, e, -⟩ | e
      · exact Sum.inr_ne_inl e
      · simp at e

/-- **The schedule of the program is valid** (Definition 10.1) when the steps of the circuit
are a schedule. -/
theorem isSched_progTime (J : Finset A.C.Q) {θ : A.C.L → ℕ} (hθ : OpSched A.ph θ A.C.prog) :
    (prog A J).IsSched (progTime A J θ) :=
  QSpec.isSched_of_pairwise _ _ (getElem?_progSt A J θ) (pairwise_progSt A J hθ)

/-- Every location of the program with its step is an entry of `progSt`. -/
theorem mem_progSt (J : Finset A.C.Q) (θ : A.C.L → ℕ) (j : Fin ((progKs A J).length + 2)) :
    ((prog A J).kind j, progTime A J θ j) ∈ progSt A J θ :=
  List.mem_of_getElem? (getElem?_progSt A J θ j)

/-- **The located steps on a qubit `u`**: the reset of `u`, a location of the translation of a
location of the circuit, or a final idle location on the spare qubit at the step `1` or `2`. -/
theorem mem_progSt_supp {J : Finset A.C.Q} {θ : A.C.L → ℕ} {p : QK (UQ A) × ℕ}
    (hp : p ∈ progSt A J θ) {u : UQ A} (hu : u ∈ p.1.supp) :
    p.2 = resetT A θ u ∨ (∃ x ∈ A.C.prog, p ∈ (trOp A x).zip (trTs A θ x)) ∨
      (u = .inr none ∧ (p.2 = 1 ∨ p.2 = 2)) := by
  rw [progSt_eq] at hp
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons, List.mem_nil_iff,
    or_false] at hp
  rcases hp with (⟨u', -, rfl⟩ | h) | rfl | rfl
  · rw [supp_resetK, Finset.mem_singleton] at hu
    exact Or.inl (by rw [hu])
  · exact Or.inr (Or.inl h)
  · rw [QK.supp_idle, Finset.mem_singleton] at hu
    exact Or.inr (Or.inr ⟨hu, Or.inl rfl⟩)
  · rw [QK.supp_idle, Finset.mem_singleton] at hu
    exact Or.inr (Or.inr ⟨hu, Or.inr rfl⟩)

/-- **The steps on a qubit of the circuit**: its reset, one step before its first location, or
the location of `x` on it, at the step `2 θ x.1 + 2`. -/
theorem step_inl {J : Finset A.C.Q} {θ : A.C.L → ℕ} {p : QK (UQ A) × ℕ}
    (hp : p ∈ progSt A J θ) {q : A.C.Q} (hq : .inl q ∈ p.1.supp) :
    p.2 = 2 * firstT θ A.C.prog q + 1 ∨
      ∃ x ∈ A.C.prog, q ∈ x.2.supp ∧ p.2 = 2 * θ x.1 + 2 := by
  rcases mem_progSt_supp A hp hq with h | ⟨x, hx, h⟩ | ⟨h, -⟩
  · exact Or.inl h
  · rcases (mem_zip_trOp A θ h).2.2.1 _ hq with ⟨q', hq', e, he⟩ | e
    · exact Or.inr ⟨x, hx, Sum.inl_injective e ▸ hq', he⟩
    · exact absurd e Sum.inl_ne_inr
  · exact absurd h Sum.inl_ne_inr

/-- **The span of a qubit of the circuit** in the program is at most twice its span in the
circuit, plus two. -/
theorem span_inl_le (J : Finset A.C.Q) (θ : A.C.L → ℕ) (q : A.C.Q) :
    (prog A J).span (progTime A J θ) (.inl q) ≤ 2 * opSpan θ A.C.prog q + 2 := by
  refine QSpec.span_le_of_mem _ _ (mem_progSt A J θ) fun p hp p' hp' hq hq' => ?_
  rcases step_inl A hp hq with h | ⟨x, hx, hqx, h⟩ <;>
    rcases step_inl A hp' hq' with h' | ⟨y, hy, hqy, h'⟩
  · omega
  · obtain ⟨⟨x₀, hx₀, hq₀, e⟩, hle⟩ := firstT_spec θ hy hqy
    have := sub_le_opSpan θ hx₀ hy hq₀ hqy
    have := hle y hy hqy
    omega
  · have := (firstT_spec θ hx hqx).2 x hx hqx
    omega
  · have := sub_le_opSpan θ hx hy hqx hqy
    omega

/-- **The span of a record qubit** is at most `2`. -/
theorem span_rec_le (J : Finset A.C.Q) (θ : A.C.L → ℕ) (l : A.C.L) :
    (prog A J).span (progTime A J θ) (.inr (some l)) ≤ 2 := by
  have key : ∀ p ∈ progSt A J θ, (.inr (some l) : UQ A) ∈ p.1.supp →
      2 * θ l + 1 ≤ p.2 ∧ p.2 ≤ 2 * θ l + 3 := by
    intro p hp hu
    rcases mem_progSt_supp A hp hu with h | ⟨x, -, hx⟩ | ⟨h, -⟩
    · simp only [resetT] at h
      omega
    · obtain ⟨h1, h2, h3, -⟩ := mem_zip_trOp A θ hx
      rcases h3 _ hu with ⟨q, -, e, -⟩ | e
      · exact absurd e Sum.inr_ne_inl
      · obtain rfl : l = x.1 := Option.some_injective _ (Sum.inr_injective e)
        omega
    · simp at h
  refine QSpec.span_le_of_mem _ _ (mem_progSt A J θ) fun p hp p' hp' hu hu' => ?_
  have := key p hp hu
  have := key p' hp' hu'
  omega

/-- **The span of the spare qubit** is at most `2`. -/
theorem span_spare_le (J : Finset A.C.Q) (θ : A.C.L → ℕ) :
    (prog A J).span (progTime A J θ) (.inr none) ≤ 2 := by
  have key : ∀ p ∈ progSt A J θ, (.inr none : UQ A) ∈ p.1.supp → p.2 ≤ 2 := by
    intro p hp hu
    rcases mem_progSt_supp A hp hu with h | ⟨x, -, hx⟩ | ⟨-, h | h⟩
    · simp only [resetT] at h
      omega
    · rcases (mem_zip_trOp A θ hx).2.2.1 _ hu with ⟨q, -, e, -⟩ | e
      · exact absurd e Sum.inr_ne_inl
      · simp at e
    · omega
    · omega
  refine QSpec.span_le_of_mem _ _ (mem_progSt A J θ) fun p hp p' hp' hu hu' => ?_
  have := key p' hp' hu'
  omega

/-- **The spans of the program**: twice the spans of the circuit, plus two per qubit, two per
label and two. -/
theorem sum_span_progTime_le (J : Finset A.C.Q) (θ : A.C.L → ℕ) :
    ∑ q, (prog A J).span (progTime A J θ) q ≤
      ∑ q : A.C.Q, (2 * opSpan θ A.C.prog q + 2) + 2 * Fintype.card A.C.L + 2 := by
  rw [Fintype.sum_sum_type, Fintype.sum_option]
  have h1 := Finset.sum_le_sum fun q (_ : q ∈ (univ : Finset A.C.Q)) => span_inl_le A J θ q
  have h2 := Finset.sum_le_sum fun l (_ : l ∈ (univ : Finset A.C.L)) => span_rec_le A J θ l
  have h3 := span_spare_le A J θ
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h2
  omega

/-- **The size of the filled program** under a schedule of the circuit. -/
theorem wtot_prog_le (J : Finset A.C.Q) {θ : A.C.L → ℕ} (hθ : OpSched A.ph θ A.C.prog) :
    (prog A J).wtot (progTime A J θ) ≤ (progKs A J).length + 2 +
      (∑ q : A.C.Q, (2 * opSpan θ A.C.prog q + 2) + 2 * Fintype.card A.C.L + 2) :=
  (QSpec.wtot_le_span (isSched_progTime A J hθ)).trans
    (Nat.add_le_add_left (sum_span_progTime_le A J θ) _)

/-- **The wait locations before one location of the program**, uniformly. -/
theorem wlen_prog_le (J : Finset A.C.Q) (θ : A.C.L → ℕ) (j : Fin ((progKs A J).length + 2)) :
    (prog A J).wlen (progTime A J θ) j ≤
      1 + (∑ q : A.C.Q, (2 * opSpan θ A.C.prog q + 2) + 2 * Fintype.card A.C.L + 2) :=
  ((prog A J).wlen_le_sum_span _ j).trans (Nat.add_le_add_left (sum_span_progTime_le A J θ) 1)

end Prog

end FProg

end MemTower

end HilbertMB
