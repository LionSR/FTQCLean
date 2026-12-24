/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalCP.Parallel
import FTQCLean.FT.SafeSwap.Level
import FTQCLean.FT.SafeSwap.Reuse

/-!
# A scheduled circuit on wires that are used again

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.1 and
Section 15.2.2. In a scheduled circuit let every qubit `q` have a window of steps `lo q, …, hi q`
that contains the steps of its locations and of the locations that read its record. Qubits with
windows one after the other can use the same wire (`QSpec.Windows`): the list of the locations in
the order of their steps satisfies the conditions of `QSpec.Tenants`.

If the wires lie in cells on a line such that the cells between the qubits of the `CNOT`s of one
step do not meet (`QSpec.InWindows`), the circuit on the wires can be run with safe SWAPs in
parallel, every step stretched to `w + 2` steps, `w` the width of a cell: the locations on one
qubit, then the `CNOT`s within the cells, one offset after the other, then the `CNOT`s between
cells.

## Main definitions

* `HilbertMB.MemTower.QSpec.Windows`: the windows of the qubits on wires.
* `HilbertMB.MemTower.QSpec.InWindows`: a scheduled circuit in cells of wires.
* `HilbertMB.MemTower.QSpec.wired`: the circuit on the wires.

## Main statements

* `HilbertMB.MemTower.QSpec.Windows.tenants`: windows give tenants.
* `HilbertMB.MemTower.QSpec.InWindows.isRoutable`: **the circuit on the wires can be run with safe
  SWAPs in parallel**.
* `HilbertMB.MemTower.QSpec.InWindows.sharpClose`: its bounds are those of the circuit.
-/

open Finset

namespace HilbertMB

open HilbertStrip MemEC BlockCode SafeSwap

namespace MemTower

/-! ### Reading the memory -/

section Reads

variable {Q W : Type} [Fintype Q] [DecidableEq Q]

/-- **A location that does not read any slot outside `S`** reads the memory on `S`. -/
theorem QK.readsOn_of_forall_ne {a : QK Q} {S : Set Q}
    (h : ∀ w, w ∉ S → a.ReadsOn {z | z ≠ w}) : a.ReadsOn S := by
  classical
  intro m m' hm
  suffices H : ∀ (T : Finset Q) (m : Q → F2), (∀ x, x ∉ T → m x = m' x) →
      (∀ x ∈ T, x ∉ S) → a.op.gate m = a.op.gate m' from
    H (univ.filter fun x => x ∉ S) m (fun x hx => hm x (by simpa using hx)) fun x hx => by
      simpa using hx
  intro T
  induction T using Finset.induction_on with
  | empty => exact fun m hm _ => congrArg _ (funext fun x => hm x (notMem_empty x))
  | insert w T hw ih =>
    intro m hm hT
    have h1 := h w (hT w (mem_insert_self w T)) m (Function.update m w (m' w)) fun x hx =>
      (Function.update_of_ne hx _ _).symm
    rw [h1]
    refine ih _ (fun x hx => ?_) fun x hx => hT x (mem_insert_of_mem hx)
    by_cases hxw : x = w
    · rw [hxw, Function.update_self]
    · rw [Function.update_of_ne hxw]
      exact hm x (by simp [hxw, hx])

/-- **A location that reads the memory on two sets of slots** reads it on their intersection. -/
theorem QK.ReadsOn.inter {a : QK Q} {S S' : Set Q} (h : a.ReadsOn S) (h' : a.ReadsOn S') :
    a.ReadsOn (S ∩ S') := by
  refine QK.readsOn_of_forall_ne fun w hw => ?_
  rcases Classical.not_and_iff_not_or_not.1 hw with h1 | h1
  · exact h.mono fun x hx e => h1 (e ▸ hx)
  · exact h'.mono fun x hx e => h1 (e ▸ hx)

variable [Fintype W] [DecidableEq W] {π : Q → W} {g : (W → F2) → Q → F2}

/-- **A location on the wires** reads the memory as the location does. -/
theorem QK.gate_wire_eq {a : QK Q} {m m' : W → F2} (h : a.op.gate (g m) = a.op.gate (g m')) :
    (a.wire π g).op.gate m = (a.wire π g).op.gate m' := by
  cases a with
  | pauli q f =>
    funext o
    exact congrArg (place1 (π q)) (CompiledEC.place1_injective q (congrFun h o))
  | phase q f =>
    funext o
    exact congrArg (place1 (π q)) (CompiledEC.place1_injective q (congrFun h o))
  | _ => rfl

end Reads

namespace QSpec

universe w

variable {Q W : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type}

/-! ### Windows -/

/-- **The windows of the qubits on wires**: the steps of the locations on the qubit `q`, and of
those that read its record, lie between `lo q` and `hi q`, and the windows of two qubits on one wire
come one after the other. -/
structure Windows (S : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) (π : Q → W) (lo hi : Q → ℕ) :
    Prop where
  /-- The steps of the locations on a qubit lie in its window. -/
  use : ∀ j, ∀ q ∈ S.blk j, lo q ≤ τ j ∧ τ j ≤ hi q
  /-- A location reads the records of the qubits whose window contains its step. -/
  reads : ∀ j, (S.kind j).ReadsOn {q | lo q ≤ τ j ∧ τ j ≤ hi q}
  /-- The windows of two qubits on one wire come one after the other. -/
  sep : ∀ q q', q ≠ q' → π q = π q' → hi q < lo q' ∨ hi q' < lo q

variable {S : QSpec Q n Out} {τ : Fin (n + 2) → ℕ} {π : Q → W} {lo hi : Q → ℕ}

/-- The windows do not depend on the order of the list. -/
theorem Windows.relist (h : S.Windows τ π lo hi) (σ : Equiv.Perm (Fin (n + 2))) :
    (S.relist σ).Windows (τ ∘ σ) π lo hi :=
  ⟨fun j => h.use (σ j), fun j => h.reads (σ j), h.sep⟩

/-- Two qubits in their windows at one step are on distinct wires. -/
theorem Windows.eq_of_mem (h : S.Windows τ π lo hi) {q q' : Q} {t : ℕ}
    (hq : lo q ≤ t ∧ t ≤ hi q) (hq' : lo q' ≤ t ∧ t ≤ hi q') (he : π q = π q') : q = q' := by
  by_contra hne
  rcases h.sep q q' hne he with h1 | h1 <;> omega

section Tenant

variable (hR : S.ResetFirst) (hπ : Function.Surjective π)

/-- The first location of a qubit, its reset. -/
noncomputable def firstLoc (q : Q) : Fin (n + 2) :=
  (hR q).choose

theorem firstLoc_spec (q : Q) : (S.kind (firstLoc hR q) = .prep q ∨
    S.kind (firstLoc hR q) = .inj q) ∧ ∀ i < firstLoc hR q, q ∉ S.blk i :=
  (hR q).choose_spec

theorem firstLoc_le {q : Q} {j : Fin (n + 2)} (h : q ∈ S.blk j) : firstLoc hR q ≤ j :=
  not_lt.1 fun hlt => (firstLoc_spec hR q).2 j hlt h

theorem mem_blk_firstLoc (q : Q) : q ∈ S.blk (firstLoc hR q) := by
  rcases (firstLoc_spec hR q).1 with h | h <;> simp [blk, h, QK.supp, QK.op, QOp.supp]

open Classical in
/-- **The qubit on a wire** before the location `t`: the one whose reset was the last on the
wire. -/
noncomputable def tenant : ℕ → W → Q
  | 0, w => Function.surjInv hπ w
  | t + 1, w => if h : ∃ q, π q = w ∧ (firstLoc hR q).val = t then h.choose else tenant t w

/-- **A qubit stays on its wire** until the reset of another one there. -/
theorem tenant_eq {q : Q} : ∀ {t : ℕ}, (firstLoc hR q).val < t →
    (∀ q', π q' = π q → firstLoc hR q ≤ firstLoc hR q' → (firstLoc hR q').val < t → q' = q) →
      tenant hR hπ t (π q) = q
  | 0, h, _ => absurd h (Nat.not_lt_zero _)
  | t + 1, h, h' => by
    unfold tenant
    split_ifs with hex
    · obtain ⟨h1, h2⟩ := hex.choose_spec
      exact h' _ h1 (by rw [Fin.le_def, h2]; omega) (by omega)
    · refine tenant_eq (lt_of_le_of_ne (Nat.lt_succ_iff.1 h) fun e => hex ⟨q, rfl, e⟩)
        fun q' h1 h2 h3 => h' q' h1 h2 (by omega)

/-- **Windows give tenants**: the qubits of a circuit listed in the order of its steps are on their
wires one after another. -/
theorem Windows.tenants (h : S.Windows τ π lo hi) (hτ : Monotone τ) :
    S.Tenants π (tenant hR hπ) := by
  have key : ∀ (q : Q) (j : Fin (n + 2)), firstLoc hR q ≤ j → lo q ≤ τ j ∧ τ j ≤ hi q →
      tenant hR hπ (j.val + 1) (π q) = q := by
    intro q j hj hw
    refine tenant_eq hR hπ (Nat.lt_succ_of_le hj) fun q' he h1 h2 => ?_
    have h3 := h.use _ q (mem_blk_firstLoc hR q)
    have h4 := h.use _ q' (mem_blk_firstLoc hR q')
    have h5 := hτ h1
    have h6 := hτ (Fin.le_def.2 (Nat.lt_succ_iff.1 h2) : firstLoc hR q' ≤ j)
    exact h.eq_of_mem h4 (by omega) he
  refine ⟨fun t w => ?_, fun j q hq => key q j (firstLoc_le hR hq) (h.use j q hq), fun j =>
    (h.reads j).mono fun q hq hw => ?_, fun j w hne => ?_⟩
  · induction t with
    | zero => exact Function.surjInv_eq hπ w
    | succ t ih =>
      unfold tenant
      split_ifs with hex
      · exact hex.choose_spec.1
      · exact ih
  · obtain ⟨i, hi, hiq⟩ := hw
    exact key q j ((firstLoc_le hR (QK.wr_subset_supp _ hiq)).trans hi.le) hq
  · have hex : ∃ q, π q = w ∧ (firstLoc hR q).val = j.val := by
      by_contra hex
      exact hne (by
        conv_lhs => unfold tenant
        exact dite_eq_right hex)
    have h1 : tenant hR hπ (j.val + 1) w = hex.choose := by
      conv_lhs => unfold tenant
      exact dite_eq_left hex
    have h2 : firstLoc hR hex.choose = j := Fin.ext hex.choose_spec.2
    have h3 := firstLoc_spec hR hex.choose
    rw [h2] at h3
    rwa [h1]

end Tenant

/-! ### The circuit on the wires -/

/-- The wires used by the qubits, numbered by `ω`. -/
abbrev Wires (ω : Q → ℕ) : Type :=
  {w // w ∈ univ.image ω}

/-- The wire of a qubit. -/
def toWire (ω : Q → ℕ) (q : Q) : Wires ω :=
  ⟨ω q, mem_image_of_mem ω (mem_univ q)⟩

omit [DecidableEq Q] in
theorem toWire_surjective (ω : Q → ℕ) : Function.Surjective (toWire ω) := by
  rintro ⟨w, hw⟩
  obtain ⟨q, -, rfl⟩ := mem_image.1 hw
  exact ⟨q, rfl⟩

omit [DecidableEq Q] in
theorem toWire_eq_iff {ω : Q → ℕ} {q q' : Q} : toWire ω q = toWire ω q' ↔ ω q = ω q' :=
  Subtype.ext_iff

/-- **The columns of the wires**: their ranks. -/
noncomputable def wireCol (ω : Q → ℕ) : Wires ω ≃ Fin #(univ.image ω) :=
  ((univ.image ω).orderIsoOfFin rfl).symm.toEquiv

omit [DecidableEq Q] in
theorem wireCol_lt_iff {ω : Q → ℕ} {u v : Wires ω} : wireCol ω u < wireCol ω v ↔ u.val < v.val :=
  ((univ.image ω).orderIsoOfFin rfl).symm.lt_iff_lt

omit [DecidableEq Q] in
/-- The columns of two wires are at most as far apart as their numbers. -/
theorem colDist_wireCol_le {ω : Q → ℕ} (u v : Wires ω) :
    colDist (wireCol ω u) (wireCol ω v) ≤ (u.val - v.val) + (v.val - u.val) := by
  have key : ∀ d (i j : Fin #(univ.image ω)), i.val + d = j.val →
      ((univ.image ω).orderIsoOfFin rfl i).val + d ≤ ((univ.image ω).orderIsoOfFin rfl j).val := by
    intro d
    induction d with
    | zero => exact fun i j h => (congrArg (fun x => ((univ.image ω).orderIsoOfFin rfl x).val)
        (Fin.ext h)).le
    | succ d ih =>
      intro i j h
      have hj := j.isLt
      have h1 := ih i ⟨i.val + d, by omega⟩ rfl
      have h2 : ((univ.image ω).orderIsoOfFin rfl ⟨i.val + d, by omega⟩).val <
          ((univ.image ω).orderIsoOfFin rfl j).val :=
        ((univ.image ω).orderIsoOfFin rfl).lt_iff_lt.2 (Fin.lt_def.2 (by dsimp only; omega))
      omega
  have h1 : ∀ u, (univ.image ω).orderIsoOfFin rfl (wireCol ω u) = u := fun u =>
    ((univ.image ω).orderIsoOfFin rfl).apply_symm_apply u
  unfold colDist
  rcases le_total (wireCol ω u).val (wireCol ω v).val with h | h
  · have := key _ _ _ (Nat.add_sub_cancel' h)
    rw [h1, h1] at this
    omega
  · have := key _ _ _ (Nat.add_sub_cancel' h)
    rw [h1, h1] at this
    omega

/-- **The circuit on the wires**: the locations in the order of their steps, on the wires numbered
by `ω`. -/
noncomputable def wired (S : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) (ω : Q → ℕ)
    (hv : ∀ j, (((S.relist (Tuple.sort τ)).kind j).wire (toWire ω)
      ((S.relist (Tuple.sort τ)).oldMem (toWire ω) j.val)).Valid) : QSpec (Wires ω) n Out :=
  (S.relist (Tuple.sort τ)).onWires (toWire ω) hv

variable {ω : Q → ℕ}

theorem resetFirst_relist_sort (hR : S.ResetFirst) (hS : S.IsSched τ) :
    (S.relist (Tuple.sort τ)).ResetFirst :=
  hR.relist hS (Tuple.monotone_sort τ)

/-- The qubits of the relisted circuit are on their wires one after another. -/
theorem Windows.tenants_sort (h : S.Windows τ (toWire ω) lo hi) (hR : S.ResetFirst)
    (hS : S.IsSched τ) : (S.relist (Tuple.sort τ)).Tenants (toWire ω)
      (tenant (resetFirst_relist_sort hR hS) (toWire_surjective ω)) :=
  (h.relist _).tenants _ _ (Tuple.monotone_sort τ)

/-- The kinds of the locations on the wires are valid. -/
theorem Windows.valid (h : S.Windows τ (toWire ω) lo hi) (hR : S.ResetFirst) (hS : S.IsSched τ)
    (j : Fin (n + 2)) : (((S.relist (Tuple.sort τ)).kind j).wire (toWire ω)
      ((S.relist (Tuple.sort τ)).oldMem (toWire ω) j.val)).Valid :=
  (h.tenants_sort hR hS).valid j

section Wired

variable {hv : ∀ j, (((S.relist (Tuple.sort τ)).kind j).wire (toWire ω)
      ((S.relist (Tuple.sort τ)).oldMem (toWire ω) j.val)).Valid}

theorem blk_wired (j : Fin (n + 2)) :
    (S.wired τ ω hv).blk j = (S.blk (Tuple.sort τ j)).image (toWire ω) :=
  QK.supp_wire _

theorem injKind_wired (j : Fin (n + 2)) :
    (S.wired τ ω hv).injKind j = S.injKind (Tuple.sort τ j) :=
  decide_eq_decide.2 QK.isInj_wire

/-- **The schedule of the circuit on the wires is valid.** -/
theorem isSched_wired (h : S.Windows τ (toWire ω) lo hi) (hS : S.IsSched τ) :
    (S.wired τ ω hv).IsSched (τ ∘ Tuple.sort τ) := by
  have hσ := Tuple.monotone_sort τ
  have hS' := isSched_relist hS hσ
  intro i j hij hle
  have he : τ (Tuple.sort τ i) = τ (Tuple.sort τ j) := le_antisymm (hσ hij.le) hle
  obtain ⟨h1, h2, h3⟩ := hS' i j hij hle
  have key : ∀ i j : Fin (n + 2), τ (Tuple.sort τ i) = τ (Tuple.sort τ j) →
      (S.kind (Tuple.sort τ i)).ReadsOn {x | x ∉ (S.kind (Tuple.sort τ j)).wr} →
        ((S.wired τ ω hv).kind i).ReadsOn {x | x ∉ ((S.wired τ ω hv).kind j).wr} := by
    intro i j he hr m m' hm
    refine QK.gate_wire_eq (((h.reads (Tuple.sort τ i)).inter hr) _ _ fun q hq => ?_)
    unfold oldMem
    split_ifs with hwr
    swap
    · rfl
    refine hm _ fun hw => ?_
    change toWire ω q ∈ (QK.wire _ _ _).wr at hw
    rw [QK.wr_wire] at hw
    obtain ⟨q', hq', e⟩ := mem_image.1 hw
    have h4 := h.use _ q' (QK.wr_subset_supp _ hq')
    rw [← he] at h4
    obtain rfl := h.eq_of_mem h4 hq.1 e
    exact hq.2 hq'
  refine ⟨?_, key i j he h2, key j i he.symm h3⟩
  rw [blk_wired, blk_wired, disjoint_left]
  intro w hi hj
  obtain ⟨q, hq, rfl⟩ := mem_image.1 hi
  obtain ⟨q', hq', e⟩ := mem_image.1 hj
  have h4 := h.use _ q' hq'
  rw [← he] at h4
  obtain rfl := h.eq_of_mem h4 (h.use _ q hq) e
  exact disjoint_left.1 h1 hq hq'

/-- **The circuit on the wires resets every wire before using it.** -/
theorem resetFirst_wired (hR : S.ResetFirst) (hS : S.IsSched τ) :
    (S.wired τ ω hv).ResetFirst := by
  classical
  have hR' := resetFirst_relist_sort hR hS
  intro w
  obtain ⟨q, hq, hmin⟩ := exists_min_image (univ.filter fun q => toWire ω q = w)
    (firstLoc hR') (by
      obtain ⟨q, rfl⟩ := toWire_surjective ω w
      exact ⟨q, by simp⟩)
  obtain rfl := (mem_filter.1 hq).2
  obtain ⟨h1, -⟩ := firstLoc_spec hR' q
  refine ⟨firstLoc hR' q, ?_, fun i hi hw => ?_⟩
  · change QK.wire _ _ _ = _ ∨ QK.wire _ _ _ = _
    rcases h1 with h1 | h1 <;> rw [h1]
    · exact Or.inl rfl
    · exact Or.inr rfl
  · change toWire ω q ∈ (S.wired τ ω hv).blk i at hw
    rw [blk_wired] at hw
    obtain ⟨q', hq', e⟩ := mem_image.1 hw
    exact not_lt.2 ((hmin q' (by simp [e])).trans (firstLoc_le hR' hq')) hi

/-- **The bounds of the circuit on the wires** (Definition 10.1): if the good fault paths of the
circuit leave the register `reg` in the state `φ`, in a product with anything, and its bad ones have
the amplitude `e`, then the circuit on the wires, the register qubits having their own wires,
has the outcome law `|φ|²` and the same amplitude. -/
theorem Windows.sharpClose {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : QSpec Q n (ι → F2)} (h : S.Windows τ (toWire ω) lo hi) (hR : S.ResetFirst)
    (hS : S.IsSched τ) (hin : S.input = Pi.single 0 1) {reg : ι → Q}
    (hread : ∀ m x, S.read m x = x ∘ reg) {φ : (ι → F2) → ℂ} (hφ : ∑ x, ‖φ x‖ ^ 2 = 1)
    (hreg : ∀ i q, ω q = ω (reg i) → q = reg i) (hinj : Function.Injective reg)
    {𝒢 : Set (Finset (Fin (n + 2)))} (h𝒢 : ∀ Φ ∈ 𝒢, S.RunsIn Φ fun _ => prodSub reg φ)
    {ρ : Bool → ℝ} (hρ : 0 ≤ ρ) {e : ℝ} (hA : AmpLE.{w} 𝒢 (fun j => ρ (S.injKind j)) e) :
    SharpClose.{w} (S.wired τ ω (h.valid hR hS))
      (fun j => ρ ((S.wired τ ω (h.valid hR hS)).injKind j))
      (fun x => ‖φ x‖ ^ 2) e := by
  have hσ := Tuple.monotone_sort τ
  have ht := h.tenants_sort hR hS
  have hinj' : Function.Injective (toWire ω ∘ reg) := fun i i' e =>
    hinj (hreg i' (reg i) (toWire_eq_iff.1 e))
  refine ⟨{Φ | Φ.map (Tuple.sort τ).toEmbedding ∈ 𝒢}, ⟨fun _ => prodSub (toWire ω ∘ reg) φ, ?_,
    fun Φ hΦ => RunsIn.confined ?_⟩, ?_⟩
  · refine hasLaw_prodSub _ hinj' (fun m x => ?_) hφ
    exact hread _ _
  · refine RunsIn.onWires ((h𝒢 _ hΦ).relist hS hσ) ht hin fun i => ?_
    exact tenant_eq _ _ (Fin.isLt _) fun q' e _ _ => hreg i q' (toWire_eq_iff.1 e)
  · have h1 := hA.relist (σ := Tuple.sort τ) fun j => hρ _
    simpa only [injKind_wired] using h1

end Wired

/-! ### Cells of wires -/

/-- **The slot of a location** of a circuit in cells of `w` wires: a location on one qubit in the
first slot, a `CNOT` within a cell at the offset of its control, a `CNOT` between two cells in the
last slot. -/
def wireSlot (A : QSpec Q n Out) (cell : Q → ℕ) {w : ℕ} (off : Q → Fin w) (j : Fin (n + 2)) : ℕ :=
  match A.kind j with
  | .cx a b => if cell a = cell b then (off a).val + 1 else w + 1
  | _ => 0

/-- **A scheduled circuit in cells of wires**: the qubit `q` on the wire `off q` of the cell
`cell q` in the window `lo q, …, hi q`; the qubits of a `CNOT` at most `h` cells apart; the cells
between the qubits of two `CNOT`s between cells of one step disjoint. -/
structure InWindows (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) (cell : Q → ℕ) {w : ℕ}
    (off : Q → Fin w) (h : ℕ) (lo hi : Q → ℕ) : Prop where
  /-- The schedule is valid. -/
  sched : A.IsSched τ
  /-- The windows of the qubits on one wire come one after the other. -/
  win : A.Windows τ (fun q => w * cell q + (off q).val) lo hi
  /-- The qubits of a `CNOT` are at most `h` cells apart. -/
  near : ∀ j a b, A.kind j = .cx a b → walkDist cell a b ≤ h
  /-- The cells between the qubits of two `CNOT`s of one step do not meet. -/
  sep : ∀ j j' a b a' b', j ≠ j' → τ j = τ j' → A.kind j = .cx a b → A.kind j' = .cx a' b' →
    cell a ≠ cell b → cell a' ≠ cell b' → ColSep cell a b a' b'

variable {A : QSpec Q n Out} {cell : Q → ℕ} {w h : ℕ} {off : Q → Fin w}

/-- The slot of a location is at most `w + 1`. -/
theorem wireSlot_lt (A : QSpec Q n Out) (cell : Q → ℕ) (off : Q → Fin w) (j : Fin (n + 2)) :
    A.wireSlot cell off j < w + 2 := by
  unfold wireSlot
  split
  · rename_i a b _
    have := (off a).isLt
    split_ifs <;> omega
  · omega

/-- **The schedule of a circuit in cells of wires**: every step stretched to `w + 2` steps. -/
def wireTime (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) (cell : Q → ℕ) (off : Q → Fin w) :
    Fin (n + 2) → ℕ :=
  stretch (w + 2) τ (A.wireSlot cell off)

/-- The windows of the stretched schedule. -/
theorem InWindows.windows (hA : A.InWindows τ cell off h lo hi) :
    A.Windows (A.wireTime τ cell off) (toWire fun q => w * cell q + (off q).val)
      (fun q => (w + 2) * lo q) fun q => (w + 2) * hi q + (w + 1) := by
  have ho := A.wireSlot_lt cell off
  have key : ∀ j a b, a ≤ τ j ∧ τ j ≤ b → (w + 2) * a ≤ A.wireTime τ cell off j ∧
      A.wireTime τ cell off j ≤ (w + 2) * b + (w + 1) := by
    intro j a b hj
    have h1 := Nat.mul_le_mul_left (w + 2) hj.1
    have h2 := Nat.mul_le_mul_left (w + 2) hj.2
    have := ho j
    unfold wireTime stretch
    omega
  refine ⟨fun j q hq => key j _ _ (hA.win.use j q hq), fun j => (hA.win.reads j).mono fun q hq =>
    key j _ _ hq, fun q q' hne he => ?_⟩
  have h1 : ∀ a b : ℕ, a < b → (w + 2) * a + (w + 1) < (w + 2) * b := by
    intro a b hab
    have := Nat.mul_le_mul_left (w + 2) (Nat.succ_le_of_lt hab)
    rw [Nat.mul_succ] at this
    omega
  exact (hA.win.sep q q' hne (toWire_eq_iff.1 he)).imp (h1 _ _) (h1 _ _)

/-- The stretched schedule is valid. -/
theorem InWindows.isSched (hA : A.InWindows τ cell off h lo hi) :
    A.IsSched (A.wireTime τ cell off) :=
  isSched_stretch hA.sched (A.wireSlot_lt cell off)

/-- The qubits of a location that is not a `CNOT` are one qubit. -/
theorem _root_.HilbertMB.MemTower.QK.exists_supp {Q : Type} [DecidableEq Q] (a : QK Q) :
    (∃ q, a.supp = {q} ∧ ∀ c d, a ≠ .cx c d) ∨ ∃ c d, a = .cx c d := by
  cases a with
  | cx q q' => exact Or.inr ⟨q, q', rfl⟩
  | _ q => exact Or.inl ⟨q, rfl, fun _ _ h => by cases h⟩

/-- **The columns of two locations of one step do not meet.** -/
theorem InWindows.sep_wires (hA : A.InWindows τ cell off h lo hi) {i j : Fin (n + 2)}
    (hne : i ≠ j) (ht : A.wireTime τ cell off i = A.wireTime τ cell off j) :
    (∀ a ∈ A.blk i, ∀ b ∈ A.blk j, w * cell a + (off a).val < w * cell b + (off b).val) ∨
      ∀ a ∈ A.blk i, ∀ b ∈ A.blk j, w * cell b + (off b).val < w * cell a + (off a).val := by
  have ho := A.wireSlot_lt cell off
  have hmono : ∀ q q' : Q, cell q < cell q' →
      w * cell q + (off q).val < w * cell q' + (off q').val := by
    intro q q' hlt
    have h1 := (off q).isLt
    have h2 : w * (cell q + 1) ≤ w * cell q' := Nat.mul_le_mul_left _ hlt
    rw [mul_add] at h2
    omega
  have hτ : τ i = τ j := by
    rw [← stretch_div (τ := τ) ho i, ← stretch_div (τ := τ) ho j]
    exact congrArg (· / (w + 2)) ht
  have hs : A.wireSlot cell off i = A.wireSlot cell off j := by
    unfold wireTime stretch at ht
    rw [hτ] at ht
    omega
  have hdis : Disjoint (A.blk i) (A.blk j) := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (hA.sched i j hlt hτ.ge).1
    · exact (hA.sched j i hlt hτ.le).1.symm
  have hwire : ∀ a ∈ A.blk i, ∀ b ∈ A.blk j,
      w * cell a + (off a).val ≠ w * cell b + (off b).val := by
    intro a ha b hb e
    have h1 := hA.win.use i a ha
    rw [hτ] at h1
    exact disjoint_left.1 hdis ha ((hA.win.eq_of_mem h1 (hA.win.use j b hb) e) ▸ hb)
  have hblk : ∀ j a b, A.kind j = .cx a b → A.blk j = {a, b} := fun j a b hj => by
    simp [blk, hj, QK.supp, QK.op, QOp.supp]
  rcases QK.exists_supp (A.kind i) with ⟨q, hq, hn⟩ | ⟨a, b, hi⟩ <;>
    rcases QK.exists_supp (A.kind j) with ⟨q', hq', hn'⟩ | ⟨a', b', hj⟩
  · have h1 := hwire q (by simp [blk, hq]) q' (by simp [blk, hq'])
    simp only [blk, hq, hq', mem_singleton, forall_eq]
    omega
  · have h0 : A.wireSlot cell off i = 0 := by
      unfold wireSlot
      split
      · rename_i c d hc
        exact absurd hc (hn c d)
      · rfl
    rw [h0] at hs
    simp only [wireSlot, hj] at hs
    split_ifs at hs
  · have h0 : A.wireSlot cell off j = 0 := by
      unfold wireSlot
      split
      · rename_i c d hc
        exact absurd hc (hn' c d)
      · rfl
    rw [h0] at hs
    simp only [wireSlot, hi] at hs
    split_ifs at hs
  · have h1 := hwire a (by simp [hblk i a b hi]) a' (by simp [hblk j a' b' hj])
    simp only [wireSlot, hi, hj] at hs
    have h2 := (off a).isLt
    have h3 := (off a').isLt
    have hsep : ColSep cell a b a' b' := by
      by_cases hab : cell a = cell b <;> by_cases hab' : cell a' = cell b'
      · rw [ite_eq_left hab, ite_eq_left hab'] at hs
        have hc : cell a ≠ cell a' := fun e => h1 (by rw [e]; omega)
        unfold ColSep
        omega
      · rw [ite_eq_left hab, ite_eq_right hab'] at hs
        omega
      · rw [ite_eq_right hab, ite_eq_left hab'] at hs
        omega
      · exact hA.sep i j a b a' b' hne hτ hi hj hab hab'
    rw [hblk i a b hi, hblk j a' b' hj]
    simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
    rcases hsep with h4 | h4
    · simp only [max_lt_iff, lt_min_iff] at h4
      exact Or.inl ⟨⟨hmono _ _ h4.1.1, hmono _ _ h4.2.1⟩, hmono _ _ h4.1.2, hmono _ _ h4.2.2⟩
    · simp only [max_lt_iff, lt_min_iff] at h4
      exact Or.inr ⟨⟨hmono _ _ h4.1.1, hmono _ _ h4.1.2⟩, hmono _ _ h4.2.1, hmono _ _ h4.2.2⟩

/-- **The circuit on the wires can be run with safe SWAPs in parallel** (Section 15.2.2): its
`CNOT`s act on wires less than `w (h + 1)` columns apart, and the locations of one step on disjoint
groups of neighbouring columns. -/
theorem InWindows.isRoutable (hA : A.InWindows τ cell off h lo hi) (hv) :
    (A.wired (A.wireTime τ cell off) (fun q => w * cell q + (off q).val) hv).IsRoutable
      (A.wireTime τ cell off ∘ Tuple.sort (A.wireTime τ cell off)) (wireCol _) (w * (h + 1)) := by
  refine ⟨isSched_wired hA.windows hA.isSched, fun j a ha b hb => ?_, fun i j hij he => ?_⟩
  · rw [blk_wired] at ha hb
    obtain ⟨a, ha', rfl⟩ := mem_image.1 ha
    obtain ⟨b, hb', rfl⟩ := mem_image.1 hb
    refine (colDist_wireCol_le _ _).trans_lt ?_
    change (w * cell a + (off a).val - (w * cell b + (off b).val)) +
      (w * cell b + (off b).val - (w * cell a + (off a).val)) < _
    have h1 := (off a).isLt
    have h2 := (off b).isLt
    have key : ∀ c d, walkDist cell c d ≤ h → w * cell c ≤ w * cell d + w * h ∧
        w * cell d ≤ w * cell c + w * h := by
      intro c d hcd
      unfold walkDist at hcd
      rw [← mul_add, ← mul_add]
      exact ⟨Nat.mul_le_mul_left _ (by omega), Nat.mul_le_mul_left _ (by omega)⟩
    rw [mul_add, mul_one]
    unfold blk at ha' hb'
    rcases QK.exists_supp (A.kind (Tuple.sort (A.wireTime τ cell off) j)) with
      ⟨q, hq, -⟩ | ⟨c, d, hcd⟩
    · rw [hq, mem_singleton] at ha' hb'
      subst ha' hb'
      omega
    · have h3 := key c d (hA.near _ c d hcd)
      simp only [hcd, QK.supp, QK.op, QOp.supp, mem_insert, mem_singleton] at ha' hb'
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> omega
  · have key : ∀ i j : Fin (n + 2), (∀ a ∈ A.blk (Tuple.sort (A.wireTime τ cell off) i),
        ∀ b ∈ A.blk (Tuple.sort (A.wireTime τ cell off) j),
          w * cell a + (off a).val < w * cell b + (off b).val) →
        Disjoint (colSpan (((A.wired (A.wireTime τ cell off)
          (fun q => w * cell q + (off q).val) hv).blk i).image (wireCol _)))
          (colSpan (((A.wired (A.wireTime τ cell off)
            (fun q => w * cell q + (off q).val) hv).blk j).image (wireCol _))) := by
      intro i j hlt
      rw [disjoint_left]
      intro x hx hx'
      obtain ⟨-, b, hb, hxb⟩ := mem_colSpan.1 hx
      obtain ⟨⟨a, ha, hax⟩, -⟩ := mem_colSpan.1 hx'
      rw [blk_wired, image_image] at ha hb
      obtain ⟨b, hb', rfl⟩ := mem_image.1 hb
      obtain ⟨a, ha', rfl⟩ := mem_image.1 ha
      exact not_lt.2 (hax.trans hxb) (wireCol_lt_iff.2 (hlt b hb' a ha'))
    rcases hA.sep_wires ((Tuple.sort _).injective.ne hij) he with h1 | h1
    · exact key i j h1
    · exact (key j i fun a ha b hb => h1 b hb a ha).symm

end QSpec

end MemTower

end HilbertMB
