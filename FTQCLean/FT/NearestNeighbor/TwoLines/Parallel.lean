/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.NearestNeighbor.TwoLines.Tower
import FTQCLean.FT.Universal.Schedule.LinSpan

/-!
# Circuits on a line run in parallel, converted to two lines

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 15.2.2: the logical
circuit is first given gates that are local on a line, and the blocks are then stored next to each
other. Here the qubits of a scheduled circuit have columns on a line such that (`QSpec.OnLine`)

* the qubits of a `CNOT` are at most `H` columns apart;
* two distinct qubits in use at the same step are at distinct columns, so that a column serves many
  qubits one after the other;
* the columns between the qubits of two `CNOT`s of the same step do not meet.

Such a circuit runs on two lines at its own steps (`QSpec.lineBase`): its `CNOT`s are routed along
the lanes of the top line, `H + 1` ancillas long, and the routes of one step do not meet. The cost
is a factor that depends on `H` only.

A schedule becomes suitable for the line by two changes: a qubit that is only reset can be reset at
any step (`QSpec.retime`), and every step is stretched to `s` steps, over which its locations are
distributed (`QSpec.stretch`).

## Main definitions

* `QSpec.ColSep`, `QSpec.OnLine`: a scheduled circuit on a line.
* `QSpec.retime`, `QSpec.stretch`: the two changes of a schedule.
* `QSpec.InCells`: a scheduled circuit in cells of `w` columns, whose `CNOT`s within the cells may
  be at one step.
* `QSpec.lineBase`: the circuit on two lines, filled with wait locations.
* `SiteSpec.mapSite`: the sites moved along a map, as from two lines to the square lattice.

## Main statements

* `QSpec.isSched_retime`, `QSpec.isSched_stretch`, `QSpec.span_retime_le`,
  `QSpec.span_stretch_le`: the changed schedules are valid, and their spans.
* `QSpec.InCells.onLine`: a circuit in cells is on the line, with every step stretched to `w + 1`
  steps.
* `QSpec.OnLine.placed_lineBase`: the circuit is placed on two lines.
* `QSpec.lineBase_card_le`, `QSpec.OnLine.profileReduces_lineBase`: its size and its noise.
-/

open Finset

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC

namespace QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type}

/-! ### Changes of a schedule -/

/-- **The schedule with the resets of some qubits moved**: the reset of a qubit `q` with
`f q = some t` runs at the step `t`. -/
def retime (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) (f : Q → Option ℕ) (j : Fin (n + 2)) : ℕ :=
  match A.kind j with
  | .prep q => (f q).getD (τ j)
  | .inj q => (f q).getD (τ j)
  | _ => τ j

/-- **The schedule with every step stretched to `s` steps**, the location `j` in the slot `o j`. -/
def stretch (s : ℕ) (τ o : Fin (n + 2) → ℕ) (j : Fin (n + 2)) : ℕ :=
  s * τ j + o j

variable {A : QSpec Q n Out} {τ : Fin (n + 2) → ℕ} {f : Q → Option ℕ}

/-- A location without a moved qubit keeps its step. -/
theorem retime_eq_of_none {j : Fin (n + 2)} {q : Q} (hq : q ∈ A.blk j) (h : f q = none) :
    A.retime τ f j = τ j := by
  unfold retime
  rw [blk] at hq
  cases hk : A.kind j with
  | prep q' =>
    rw [hk] at hq
    obtain rfl : q = q' := mem_singleton.1 hq
    simp [h]
  | inj q' =>
    rw [hk] at hq
    obtain rfl : q = q' := mem_singleton.1 hq
    simp [h]
  | _ => rfl

/-- A location keeps its step unless it is the reset of a moved qubit. -/
theorem retime_eq_or (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) (f : Q → Option ℕ)
    (j : Fin (n + 2)) : A.retime τ f j = τ j ∨
      ∃ q t, f q = some t ∧ A.blk j = {q} ∧ (A.kind j).wr = ∅ ∧
        (∀ S, (A.kind j).ReadsOn S) ∧ A.retime τ f j = t := by
  unfold retime blk
  cases hk : A.kind j with
  | prep q =>
    cases hf : f q with
    | none => exact Or.inl (by simp [hf])
    | some t => exact Or.inr ⟨q, t, hf, rfl, rfl, fun S => QK.readsOn_prep _ _, by simp [hf]⟩
  | inj q =>
    cases hf : f q with
    | none => exact Or.inl (by simp [hf])
    | some t => exact Or.inr ⟨q, t, hf, rfl, rfl, fun S => QK.readsOn_inj _ _, by simp [hf]⟩
  | _ => exact Or.inl rfl

/-- **The schedule with moved resets is valid** if a moved qubit has no other location. -/
theorem isSched_retime (h : A.IsSched τ) (hf : ∀ q t, f q = some t → ∀ j j', q ∈ A.blk j →
    q ∈ A.blk j' → j = j') : A.IsSched (A.retime τ f) := by
  intro i j hij hle
  have key : ∀ i j : Fin (n + 2), i ≠ j → (∃ q t, f q = some t ∧ A.blk i = {q} ∧
      (A.kind i).wr = ∅ ∧ (∀ S, (A.kind i).ReadsOn S) ∧ A.retime τ f i = t) →
      Disjoint (A.blk i) (A.blk j) ∧ (A.kind i).ReadsOn {x | x ∉ (A.kind j).wr} ∧
        (A.kind j).ReadsOn {x | x ∉ (A.kind i).wr} := by
    rintro i j hne ⟨q, t, hq, hb, hw, hr, -⟩
    refine ⟨?_, hr _, (A.kind j).readsOn_of_forall_mem fun x => by simp [hw]⟩
    rw [hb, disjoint_singleton_left]
    exact fun hqj => hne (hf q t hq i j (by simp [hb]) hqj)
  rcases A.retime_eq_or τ f i with hi | hi
  · rcases A.retime_eq_or τ f j with hj | hj
    · exact h i j hij (by rwa [hi, hj] at hle)
    · obtain ⟨h1, h2, h3⟩ := key j i hij.ne' hj
      exact ⟨h1.symm, h3, h2⟩
  · exact key i j hij.ne hi

/-- **Moving the reset of a qubit without other locations does not increase the spans.** -/
theorem span_retime_le (hf : ∀ q t, f q = some t → ∀ j j', q ∈ A.blk j → q ∈ A.blk j' → j = j')
    (q : Q) : A.span (A.retime τ f) q ≤ A.span τ q := by
  refine Finset.sup_le fun p hp => ?_
  obtain ⟨h1, h2⟩ := mem_product.1 hp
  rw [mem_onQ] at h1 h2
  cases hq : f q with
  | none =>
    rw [retime_eq_of_none h1 hq, retime_eq_of_none h2 hq]
    exact A.sub_le_span τ h1 h2
  | some t =>
    rw [hf q t hq _ _ h1 h2, Nat.sub_self]
    exact Nat.zero_le _

variable {s : ℕ} {o : Fin (n + 2) → ℕ}

omit [Fintype Q] [DecidableEq Q] in
/-- A location of the stretched schedule determines its step. -/
theorem stretch_div {n : ℕ} {τ o : Fin (n + 2) → ℕ} (ho : ∀ j, o j < s) (j : Fin (n + 2)) :
    stretch s τ o j / s = τ j := by
  have h := ho j
  unfold stretch
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt h, add_zero]

/-- **The stretched schedule is valid.** -/
theorem isSched_stretch (h : A.IsSched τ) (ho : ∀ j, o j < s) : A.IsSched (stretch s τ o) :=
  fun i j hij hle => h i j hij (by
    have h1 := Nat.div_le_div_right (c := s) hle
    rwa [stretch_div ho, stretch_div ho] at h1)

/-- **The spans of the stretched schedule**: at most `s` times those of the schedule, plus `s`. -/
theorem span_stretch_le (ho : ∀ j, o j < s) (q : Q) :
    A.span (stretch s τ o) q ≤ s * A.span τ q + s := by
  refine Finset.sup_le fun p hp => ?_
  obtain ⟨h1, h2⟩ := mem_product.1 hp
  rw [mem_onQ] at h1 h2
  have h := A.sub_le_span τ h1 h2
  have h3 := ho p.2
  unfold stretch
  have h4 : s * τ p.2 ≤ s * τ p.1 + s * A.span τ q := by
    rw [← mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  omega

/-! ### Circuits on a line -/

/-- **The columns between two pairs of qubits do not meet.** -/
def ColSep (col : Q → ℕ) (a b a' b' : Q) : Prop :=
  max (col a) (col b) < min (col a') (col b') ∨ max (col a') (col b') < min (col a) (col b)

/-- **A scheduled circuit on a line** (Section 15.2.2): its qubits at the columns `col`, the qubits
of a `CNOT` at most `H` columns apart, two distinct qubits in use at one step at distinct columns,
and the columns between the qubits of two `CNOT`s of one step disjoint. -/
structure OnLine (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) (col : Q → ℕ) (H : ℕ) : Prop where
  /-- The schedule is valid. -/
  sched : A.IsSched τ
  /-- The qubits of a `CNOT` are at most `H` columns apart. -/
  near : ∀ j a b, A.kind j = .cx a b → walkDist col a b ≤ H
  /-- Distinct qubits in use at one step are at distinct columns. -/
  live : ∀ q q' t, q ≠ q' → A.Live τ q t → A.Live τ q' t → col q ≠ col q'
  /-- The columns between the qubits of two `CNOT`s of one step do not meet. -/
  sep : ∀ j j' a b a' b', j ≠ j' → τ j = τ j' → A.kind j = .cx a b → A.kind j' = .cx a' b' →
    ColSep col a b a' b'

/-- **A `CNOT` of a filled circuit** is a `CNOT` of the circuit at its own step. -/
theorem eq_last_of_wfill_cx {y : Fin (A.wn τ + 2)} {a b : Q} (h : (A.wfill τ).kind y = .cx a b) :
    ∃ j, y = A.wEq τ ⟨j, A.wlast τ j⟩ ∧ A.kind j = .cx a b ∧ A.wtime τ y = τ j := by
  obtain ⟨⟨j, t⟩, rfl⟩ := (A.wEq τ).surjective y
  by_cases ht : t.val < (A.wcells τ j).length
  · rw [A.wfill_kind_wait τ j t ht] at h
    cases h
  · obtain rfl := A.eq_wlast_of_not_lt τ ht
    exact ⟨j, rfl, by rwa [wfill_kind_last] at h, by rw [wtime_wEq, wstep_last]⟩

variable {col : Q → ℕ} {H : ℕ}

/-- **The circuit filled with wait locations is on the line.** -/
theorem OnLine.wfill (h : A.OnLine τ col H) : (A.wfill τ).OnLine (A.wtime τ) col H where
  sched := isSched_wfill h.sched
  near y a b hy := by
    obtain ⟨j, -, hj, -⟩ := eq_last_of_wfill_cx hy
    exact h.near j a b hj
  live q q' t hne hq hq' := h.live q q' t hne (live_of_live_wfill hq) (live_of_live_wfill hq')
  sep y y' a b a' b' hne ht hy hy' := by
    obtain ⟨j, e, hj, hτ⟩ := eq_last_of_wfill_cx hy
    obtain ⟨j', e', hj', hτ'⟩ := eq_last_of_wfill_cx hy'
    refine h.sep j j' a b a' b' (fun he => hne ?_) (by rw [← hτ, ← hτ', ht]) hj hj'
    subst he
    rw [e, e']

/-- **A circuit on a line, on two lines**: filled with wait locations, its `CNOT`s routed along
lanes of `H + 1` ancillas at its own steps, and filled again. -/
noncomputable def lineBase (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) (col : Q → ℕ) (H : ℕ) :
    SiteSpec (ℕ × Bool) (LQ Q (H + 1)) Out :=
  (A.wfill τ).routed (Routes.lane Q col (H + 1)) (A.wtime τ) (lsite col)

/-- **A circuit on a line, routed along lanes of `H + 1` ancillas, is placed on two lines**
(Section 15.2.2): every `CNOT` acts on neighbours of two lines, and a site holds one qubit in use at
a time. -/
theorem OnLine.placed_routed (h : A.OnLine τ col H) :
    (A.routed (Routes.lane Q col (H + 1)) τ (lsite col)).Placed LadderAdj := by
  refine QSpec.placed_routed (fun _ _ => LadderAdj.symm) (onSites_lane col)
    (fun j a b hj => isWalk_lane col (Nat.succ_le_succ (h.near j a b hj)))
    (fun q q' t hne hq hq' he => h.live q q' t hne hq hq' (congrArg Prod.fst he)) ?_
  intro j j' a a' x x' hne hτ hj hj' hm hm' _ _ he
  have h1 := lsite_mem_routePath_le col hm
  have h2 := lsite_mem_routePath_le col hm'
  rw [he] at h1
  rcases h.sep j j' a x.1 a' x'.1 hne hτ hj hj' with h3 | h3 <;> omega

/-- **The circuit on two lines is placed** (Section 15.2.2). -/
theorem OnLine.placed_lineBase (h : A.OnLine τ col H) :
    (A.lineBase τ col H).Placed LadderAdj :=
  h.wfill.placed_routed

/-- The circuit on two lines is a circuit in time steps. -/
theorem isSched_lineBase (h : A.IsSched τ) (col : Q → ℕ) (H : ℕ) :
    (A.lineBase τ col H).spec.IsSched (A.lineBase τ col H).time :=
  isSched_routed (isSched_wfill h) _ _

/-- No qubit of the circuit on two lines is idle. -/
theorem isFull_lineBase (h : A.IsSched τ) (col : Q → ℕ) (H : ℕ) :
    (A.lineBase τ col H).spec.IsFull (A.lineBase τ col H).time :=
  isFull_routed (isSched_wfill h) _ _

/-- The circuit on two lines resets every qubit before using it. -/
theorem resetFirst_lineBase (h : A.ResetFirst) (τ : Fin (n + 2) → ℕ) (col : Q → ℕ) (H : ℕ) :
    (A.lineBase τ col H).spec.ResetFirst :=
  resetFirst_routed (resetFirst_wfill h _) _ _ _

/-- No qubit of a filled circuit is idle before a location. -/
theorem gap_wfill_le (h : A.IsSched τ) (y : Fin (A.wn τ + 2)) (q : Q)
    (hq : q ∈ (A.wfill τ).blk y) : (A.wfill τ).gap (A.wtime τ) y q ≤ 0 := by
  unfold gap
  split_ifs with hr
  · exact le_rfl
  · cases hp : (A.wfill τ).prev y q with
    | none => exact le_rfl
    | some i =>
      have := isFull_wfill h y q hq hr i hp
      simp only [Option.elim]
      omega

/-- **The number of locations a location of a circuit on a line stands for** on two lines, without
the wait locations of the circuit itself. -/
def lineM (H : ℕ) : ℕ :=
  (7 * (H + 1) + 1) * rD (H + 1) 0

/-- **The size of the circuit on two lines**, its qubits included: for a circuit of at most `N`
qubits and `N` locations, wait locations included, at most `(4 H + 5 + lineM H) N`. -/
theorem lineBase_card_le (h : A.IsSched τ) (col : Q → ℕ) (H : ℕ) {N : ℕ} (hN : A.wn τ + 2 ≤ N)
    (hQ : Fintype.card Q ≤ N) :
    (A.lineBase τ col H).n + 2 + Fintype.card (LQ Q (H + 1)) ≤ (4 * H + 5 + lineM H) * N := by
  have h1 := routed_card_le (isSched_wfill h) (gap_wfill_le h) (Routes.lane Q col (H + 1))
    (lsite col)
  refine h1.trans ?_
  rw [add_mul (4 * H + 5), mul_comm (lineM H)]
  exact Nat.add_le_add (Nat.mul_le_mul (by omega) hQ) (Nat.mul_le_mul_right _ hN)

/-- **Noise on the circuit on two lines is noise on the circuit** (Theorem 14.6): the rate of an
ordinary location is multiplied by `lineM H · D` if at most `D` locations, waits and itself, are
attributed to every location; the rate of an injection is unchanged. -/
theorem profileReduces_lineBase [Nonempty Q] [Fintype Out] [DecidableEq Out] (h : A.IsSched τ)
    (col : Q → ℕ) (H : ℕ) {D : ℕ} (hD : ∀ j, A.wlen τ j ≤ D) (I : Type) [Fintype I]
    {r : Bool → ℝ} (hr : 0 ≤ r) :
    ProfileReduces I ((A.lineBase τ col H).spec.circuit.noisyViewAny
        (A.lineBase τ col H).spec.layout.blk)
      (A.circuit.noisyViewAny A.layout.blk) (A.lineBase τ col H).spec.injKind A.injKind r
      (fun b => if b then r true else (lineM H * D : ℕ) * r false) := by
  intro ν hν
  have hr₁ : (0 : Bool → ℝ) ≤ fun b => if b then r true else (lineM H : ℕ) * r false := by
    rintro (_ | _)
    · exact mul_nonneg (by positivity) (hr false)
    · exact hr true
  obtain ⟨ν₁, h1, hν₁⟩ := profileReduces_routed (isSched_wfill h) (gap_wfill_le h)
    (Routes.lane Q col (H + 1)) (lsite col) I hr ν hν
  obtain ⟨ν₀, h0, hν₀⟩ := A.profileReduces_wfill τ hD I hr₁ ν₁ hν₁
  refine ⟨ν₀, h0.trans h1, fun L => (hν₀ L).trans_eq ?_⟩
  cases A.injKind L
  · simp only [Bool.false_eq_true, ite_false]
    push_cast
    ring
  · simp only [ite_true]

/-! ### Circuits in cells -/

/-- **The slot of a location** of a circuit in cells of `w` columns: a `CNOT` within a cell at the
offset of its control, a `CNOT` between two cells in the last slot, another location in the first
one. -/
def cellSlot (A : QSpec Q n Out) (cell : Q → ℕ) {w : ℕ} (off : Q → Fin w) (j : Fin (n + 2)) : ℕ :=
  match A.kind j with
  | .cx a b => if cell a = cell b then (off a).val else w
  | _ => 0

/-- **A scheduled circuit in cells on a line**: the qubit `q` in the cell `cell q` at the offset
`off q`; the qubits of a `CNOT` at most `h` cells apart; two distinct qubits in use at one step at
distinct places; the cells between the qubits of two `CNOT`s between cells of one step disjoint. The
`CNOT`s within the cells may be at one step. -/
structure InCells (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) (cell : Q → ℕ) {w : ℕ}
    (off : Q → Fin w) (h : ℕ) : Prop where
  /-- The schedule is valid. -/
  sched : A.IsSched τ
  /-- The qubits of a `CNOT` are at most `h` cells apart. -/
  near : ∀ j a b, A.kind j = .cx a b → walkDist cell a b ≤ h
  /-- Distinct qubits in use at one step are at distinct places. -/
  live : ∀ q q' t, q ≠ q' → A.Live τ q t → A.Live τ q' t → cell q = cell q' → off q ≠ off q'
  /-- The cells between the qubits of two `CNOT`s of one step do not meet. -/
  sep : ∀ j j' a b a' b', j ≠ j' → τ j = τ j' → A.kind j = .cx a b → A.kind j' = .cx a' b' →
    cell a ≠ cell b → cell a' ≠ cell b' → ColSep cell a b a' b'

variable {cell : Q → ℕ} {w h : ℕ} {off : Q → Fin w}

/-- The slot of a location is at most `w`. -/
theorem cellSlot_lt (A : QSpec Q n Out) (cell : Q → ℕ) (off : Q → Fin w) (j : Fin (n + 2)) :
    A.cellSlot cell off j < w + 1 := by
  unfold cellSlot
  split
  · rename_i a b _
    have := (off a).isLt
    split_ifs <;> omega
  · omega

/-- **A circuit in cells is a circuit on a line** with every step stretched to `w + 1` steps: the
`CNOT`s within the cells one offset after the other, in all cells at once, then the `CNOT`s between
the cells. -/
theorem InCells.onLine (hA : A.InCells τ cell off h) :
    A.OnLine (stretch (w + 1) τ (A.cellSlot cell off)) (fun q => w * cell q + (off q).val)
      (w * (h + 1)) := by
  have ho := A.cellSlot_lt cell off
  have hcol : ∀ q q' : Q, w * cell q + (off q).val = w * cell q' + (off q').val →
      cell q = cell q' ∧ off q = off q' := by
    intro q q' he
    have h1 := (off q).isLt
    have h2 := (off q').isLt
    have hc : cell q = cell q' := by
      have e := congrArg (· / w) he
      simpa only [Nat.mul_add_div (by omega : w > 0), Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2,
        add_zero] using e
    refine ⟨hc, Fin.ext ?_⟩
    rw [hc] at he
    omega
  have hmono : ∀ q q' : Q, cell q < cell q' →
      w * cell q + (off q).val < w * cell q' + (off q').val := by
    intro q q' hlt
    have h1 := (off q).isLt
    have h2 : w * (cell q + 1) ≤ w * cell q' := Nat.mul_le_mul_left _ hlt
    rw [mul_add] at h2
    omega
  refine ⟨isSched_stretch hA.sched ho, fun j a b hj => ?_, fun q q' t hne hq hq' he => ?_,
    fun j j' a b a' b' hne ht hj hj' => ?_⟩
  · have hd := hA.near j a b hj
    have h1 := (off a).isLt
    have h2 := (off b).isLt
    unfold walkDist at hd ⊢
    dsimp only
    have h3 : w * cell a ≤ w * cell b + w * (cell a - cell b) := by
      rw [← mul_add]
      exact Nat.mul_le_mul_left _ (by omega)
    have h4 : w * cell b ≤ w * cell a + w * (cell b - cell a) := by
      rw [← mul_add]
      exact Nat.mul_le_mul_left _ (by omega)
    have h5 : w * (cell a - cell b) + w * (cell b - cell a) ≤ w * h := by
      rw [← mul_add]
      exact Nat.mul_le_mul_left _ hd
    rcases le_total (cell a) (cell b) with h6 | h6
    · rw [Nat.sub_eq_zero_of_le h6, mul_zero] at h3 h5
      rw [mul_add]
      omega
    · rw [Nat.sub_eq_zero_of_le h6, mul_zero] at h4 h5
      rw [mul_add]
      omega
  · obtain ⟨hc, hf⟩ := hcol q q' he
    have key : ∀ u, A.Live (stretch (w + 1) τ (A.cellSlot cell off)) u t →
        A.Live τ u (t / (w + 1)) := by
      rintro u ⟨i, j, hij, hi, hj, h1, h2, h3⟩
      refine ⟨i, j, hij, hi, hj, ?_, ?_, h3⟩
      · rw [← stretch_div (τ := τ) ho i]
        exact Nat.div_le_div_right h1
      · rw [← stretch_div (τ := τ) ho j]
        exact Nat.div_le_div_right h2
    exact hA.live q q' _ hne (key q hq) (key q' hq') hc hf
  · have hτ : τ j = τ j' := by rw [← stretch_div (τ := τ) ho j, ← stretch_div (τ := τ) ho j', ht]
    have hs : A.cellSlot cell off j = A.cellSlot cell off j' := by
      unfold stretch at ht
      rw [hτ] at ht
      omega
    have haj : a ∈ A.blk j := by simp [blk, hj, QK.supp, QK.op, QOp.supp]
    have haj' : a' ∈ A.blk j' := by simp [blk, hj', QK.supp, QK.op, QOp.supp]
    have hdis : Disjoint (A.blk j) (A.blk j') := by
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact (hA.sched j j' hlt hτ.ge).1
      · exact (hA.sched j' j hlt hτ.le).1.symm
    have hlive := hA.live a a' (τ j) (fun e => disjoint_left.1 hdis haj (e ▸ haj'))
      (live_of_mem_blk haj) (hτ ▸ live_of_mem_blk haj')
    simp only [cellSlot, hj, hj'] at hs
    have h1 := (off a).isLt
    have h2 := (off a').isLt
    have hsep : ColSep cell a b a' b' := by
      by_cases hab : cell a = cell b <;> by_cases hab' : cell a' = cell b'
      · rw [ite_eq_left hab, ite_eq_left hab'] at hs
        have hc : cell a ≠ cell a' := fun e => hlive e (Fin.ext hs)
        unfold ColSep
        omega
      · rw [ite_eq_left hab, ite_eq_right hab'] at hs
        omega
      · rw [ite_eq_right hab, ite_eq_left hab'] at hs
        omega
      · exact hA.sep j j' a b a' b' hne hτ hj hj' hab hab'
    rcases hsep with h3 | h3
    · left
      simp only [max_lt_iff, lt_min_iff] at h3 ⊢
      exact ⟨⟨hmono _ _ h3.1.1, hmono _ _ h3.1.2⟩, hmono _ _ h3.2.1, hmono _ _ h3.2.2⟩
    · right
      simp only [max_lt_iff, lt_min_iff] at h3 ⊢
      exact ⟨⟨hmono _ _ h3.1.1, hmono _ _ h3.1.2⟩, hmono _ _ h3.2.1, hmono _ _ h3.2.2⟩

end QSpec

/-! ### Other sites -/

/-- **A scheduled circuit with its sites moved along a map.** -/
def SiteSpec.mapSite {S S' Q : Type} [Fintype Q] [DecidableEq Q] {Out : Type}
    (T : SiteSpec S Q Out) (e : S → S') : SiteSpec S' Q Out where
  toTSpec := T.toTSpec
  site := e ∘ T.site

/-- **A placed circuit stays placed** when its sites move along an injective map that keeps
neighbours. -/
theorem SiteSpec.Placed.mapSite {S S' Q : Type} [Fintype Q] [DecidableEq Q] {Out : Type}
    {T : SiteSpec S Q Out} {Adj : S → S → Prop} {Adj' : S' → S' → Prop} (h : T.Placed Adj)
    {e : S → S'} (he : Function.Injective e) (hA : ∀ u v, Adj u v → Adj' (e u) (e v)) :
    (T.mapSite e).Placed Adj' :=
  ⟨fun j q q' hj => hA _ _ (h.1 j q q' hj), fun q q' t hne hq hq' hs => h.2 q q' t hne hq hq'
    (he hs)⟩

end MemTower

end HilbertMB
