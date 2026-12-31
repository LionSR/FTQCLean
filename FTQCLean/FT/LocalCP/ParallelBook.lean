/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalCP.ParallelTower
import FTQCLean.FT.Universal.CrFamily
import FTQCLean.FT.Universal.CrInstrumentFinal

/-!
# The threshold theorem for circuits local on a line, with the size `T polylog (T / ε)`

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Sections 15.2.2 and 15.2.3 with
Theorem 10.4. The ideal circuit is an adaptive circuit in time steps (`CRec.ACircuit`): gates chosen
by the records of the earlier measurements, and `Z` measurements at any step, as Definition 10.1
allows. Its qubits are on a line, a gate acts on qubits at most `h` places apart, and the gates of
one step on several qubits lie next to each other (`CRec.ACircuit.LineLocal`); for gates on one
qubit or two neighbouring qubits this holds with `h = 1` (`CRec.lineLocal_of_neighbours`). The
compiled word of such a circuit is local on a line of cells (`CRec.wordLocal_cword`), a cell holding
a qubit and its control qubits. So `CRec.threshold_aword_layout` gives the threshold theorem with
gates between nearest neighbours on every layout of sites that contains two lines
(`LevelLayout.HostsLines`), such as two lines (`hostsLines_laneLayout`) or the square lattice
(`hostsLines_gridLayout`), and at most `K T log (2 + T / ε) ^ A` locations: the size of
Theorem 10.4.

## Main definitions

* `CRec.ACircuit.LineLocal`: an ideal circuit local on a line.
* `CRec.cqIdx`: the place of a qubit of the compiled word in its cell.

## Main statements

* `CRec.wordLocal_cword`: the compiled word is local on a line of cells.
* `CRec.cword_size_le_polyBound`: its size on the line.
* `CRec.threshold_adaptive_layout`: the threshold theorem for circuits local on a line.
* `CRec.threshold_adaptive_general_layout`: for arbitrary ideal circuits, with the factor `n ^ 3` of
  Proposition 15.3.
-/

open Finset

namespace CRec

open HilbertMB HilbertMB.MemTower HilbertMB.MemTower.FProg HilbertStrip CSSTower MTower MInj
  DistillTower MagicRealize CDist MemEC Geometry

variable {K : Type} {κ A : K → Type} [∀ k, Fintype (κ k)] {ι R : Type} [DecidableEq ι]

/-- **An ideal adaptive circuit local on a line**, the qubit `x` at the place `pos x`: the qubits of
an instruction are at most `h` places apart, and of two instructions of one step on several qubits
each, one is to the left of the other. -/
def ACircuit.LineLocal (c : ACircuit κ A ι R) (pos : ι → ℕ) (h : ℕ) : Prop :=
  LayersLocal AInstr.foot pos h c.layers

/-- **Gates on one qubit or two neighbouring qubits are local on the line** (`h = 1`). -/
theorem lineLocal_of_neighbours (c : ACircuit κ A ι R) {pos : ι → ℕ}
    (hpos : Function.Injective pos)
    (hc : ∀ L ∈ c.layers, ∀ a ∈ L, ∃ i, ∀ x ∈ a.foot, pos x = i ∨ pos x = i + 1) :
    c.LineLocal pos 1 :=
  layersLocal_of_neighbours c.disj hpos hc

variable [∀ k, Nonempty (κ k)] [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)]

/-! ### The compiled word on the line -/

/-- **The number of qubits of a cell** of the compiled word: a qubit and its control qubits. -/
abbrev cqB (A : K → Type) [Fintype K] [∀ k, Fintype (A k)] : ℕ :=
  Fintype.card (Option (Σ k, A k))

/-- **The place of a qubit of the compiled word in its cell.** -/
noncomputable def cqIdx [Fintype K] (q : CQ A ι) : Fin (cqB A) :=
  Fintype.equivFin _ (Sum.elim (fun _ => none) (fun x => some x.2) q)

omit [∀ k, Fintype (κ k)] [∀ k, Nonempty (κ k)] [∀ k, DecidableEq (A k)] [DecidableEq ι] in
/-- The cell and the place determine the qubit of the compiled word. -/
theorem cqBase_cqIdx_injective [Fintype K] {pos : ι → ℕ} (hpos : Function.Injective pos) :
    Function.Injective fun q : CQ A ι => (pos (cqBase q), cqIdx q) := by
  rintro q q' h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have h1 := hpos h1
  have h2 := (Fintype.equivFin _).injective h2
  rcases q with j | ⟨j, s⟩ <;> rcases q' with j' | ⟨j', s'⟩ <;>
    simp_all [cqBase]

omit [∀ k, Fintype (κ k)] [DecidableEq ι] in
/-- **The letters of one instruction** at one step with a `CNOT` between cells: at most one. -/
theorem pairwise_sepOrd_iword {w : ∀ k, List (RGate (κ k ⊕ A k))} {L : ℕ}
    (hw : ∀ k, (w k).length ≤ L) (t : ℕ) (a : AInstr κ A ι R) (c : CQ A ι → ℕ) :
    ((iword w a).zip (isteps w L t a)).Pairwise
      fun p q => SepOrd c (p.1.shape, p.2) (q.1.shape, q.2) := by
  have hload : ∀ (k : K) (e : κ k ↪ ι) (f : (R → F2) → A k) (S : List ℕ),
      ∀ p ∈ (loads k e f).zip S, ∀ x y hxy, p.1.shape ≠ .cx x y hxy := by
    intro k e f S p hp x y hxy he
    obtain ⟨a, -, hx⟩ := List.mem_flatMap.mp (List.of_mem_zip hp).1
    have := (shape_of_mem_loadL hx).1
    rw [he] at this
    simp [gateQs] at this
  cases a with
  | meas q s => simp [iword, isteps]
  | gate k e f =>
    have := hw k
    simp only [iword, isteps]
    rw [List.zip_append, List.zip_append, List.pairwise_append, List.pairwise_append]
    · refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · exact List.pairwise_of_forall_mem_list fun p hp q _ x y hxy _ _ _ _ he =>
          absurd he (hload k e f _ p hp x y hxy)
      · have hP : ((((w k).map fun a => ALetter.gate (R := R) (rmap (ce k e) a)).zip
            ((List.range (w k).length).map (fun j => t + 5 + j))).map Prod.snd).Pairwise
              (· < ·) := by
          rw [List.map_snd_zip (by simp)]
          exact List.pairwise_map.mpr (List.pairwise_lt_range.imp fun h => by omega)
        exact (List.pairwise_map.mp hP).imp sepOrd_of_lt
      · exact fun p hp q _ x y hxy _ _ _ _ he => absurd he (hload k e f _ p hp x y hxy)
      · exact List.pairwise_of_forall_mem_list fun p hp q _ x y hxy _ _ _ _ he =>
          absurd he (hload k e f _ p hp x y hxy)
      · exact fun p _ q hq _ _ _ x y hxy _ _ he => absurd he (hload k e f _ q hq x y hxy)
    · simp [loads, loadL, List.length_flatMap]
    · simp [loads, loadL, List.length_flatMap]

/-- **The compiled word of a circuit local on a line is local on a line of cells.** -/
theorem wordLocal_cword [Fintype K] (c : ACircuit κ A ι R)
    (w : ∀ k, List (RGate (κ k ⊕ A k))) {pos : ι → ℕ} {h : ℕ} (hc : c.LineLocal pos h) :
    WordLocal (pos ∘ cqBase) h (sh (cword c w).get) (csched c w) := by
  have hw := length_le_Lw w
  refine wordLocal_of_pairwise (F := ALetter.shape) (length_csteps c w) (fun i a b hab hi => ?_) ?_
  · obtain ⟨t, ht, I, hI, hp⟩ := exists_of_cword c w i
    have hL : c.layers.getD t [] ∈ c.layers := by
      rw [List.getD_eq_getElem _ _ ht]
      exact List.getElem_mem ht
    have hf := (window_iword hw hp).1
    dsimp only at hf
    rw [hi] at hf
    have h1 := (hc _ hL).1 I hI _ (hf a (by simp [gateQs])) _ (hf b (by simp [gateQs]))
    have h2 := (hc _ hL).1 I hI _ (hf b (by simp [gateQs])) _ (hf a (by simp [gateQs]))
    simp only [walkDist, Function.comp_apply]
    rcases le_total (pos (cqBase a)) (pos (cqBase b)) with h3 | h3 <;> omega
  · rw [zip_cword_csteps, List.pairwise_flatMap]
    refine ⟨fun Lt hLt => ?_, ?_⟩
    · have hLc : Lt.1 ∈ c.layers := by
        rw [← List.zipIdx_map_fst 0 c.layers]
        exact List.mem_map_of_mem hLt
      rw [List.pairwise_flatMap]
      refine ⟨fun a _ => pairwise_sepOrd_iword hw _ a _, (hc _ hLc).2.imp ?_⟩
      intro I I' hII p hp q hq
      exact sepOrd_of_foot (window_iword hw hp).1 (window_iword hw hq).1 hII
    · have hP : (c.layers.zipIdx.map Prod.snd).Pairwise (· < ·) := by
        rw [List.zipIdx_map_snd]
        exact List.pairwise_lt_range'
      refine (List.pairwise_map.mp hP).imp ?_
      intro Lt Lt' hlt p hp q hq
      refine sepOrd_of_lt ?_
      obtain ⟨a, -, ha⟩ := List.mem_flatMap.mp hp
      obtain ⟨b, -, hb⟩ := List.mem_flatMap.mp hq
      have h1 := (window_iword hw ha).2.2.1
      have h2 := (window_iword hw hb).2.1
      have h3 : (Lt.2 + 1) * (Lw w + 9) ≤ Lt'.2 * (Lw w + 9) := Nat.mul_le_mul_right _ hlt
      rw [add_one_mul] at h3
      dsimp only
      omega

/-! ### The threshold theorems -/

variable [Fintype K] [DecidableEq K]

/-- **The size of the compiled word on a line of cells**: `b ^ 3 (h + 1) ^ 2 W`, for cells of `b`
qubits and `W` the size of the word, is at most the factor `(h + 1) ^ 2` times a polylogarithmic
bound for the circuit. -/
theorem cword_size_le_polyBound [Fintype ι] (c : ACircuit κ A ι R)
    (w : ∀ k, List (RGate (κ k ⊕ A k))) (h : ℕ) {K₂ : ℝ} (hK₂ : 0 ≤ K₂) {ε : ℝ} (hε : 0 < ε)
    (hsz : (awsize (cword c w).get (csched c w) : ℝ) ≤ polyBound K₂ 4 c.size ε) :
    ((cqB A ^ 3 * (h + 1) ^ 2 * awsize (cword c w).get (csched c w) : ℕ) : ℝ) ≤
      polyBound ((cqB A : ℝ) ^ 3 * K₂) 4 ((h + 1) ^ 2 * c.size) ε := by
  unfold polyBound at hsz ⊢
  have hle : (c.size : ℝ) ≤ ((h + 1) ^ 2 * c.size : ℕ) :=
    Nat.cast_le.2 (Nat.le_mul_of_pos_left _ (by positivity))
  have h0 : 0 ≤ (c.size : ℝ) / ε := by positivity
  have hlog0 : 0 ≤ Real.log (2 + c.size / ε) := Real.log_nonneg (by linarith)
  have hlog : Real.log (2 + c.size / ε) ≤ Real.log (2 + ((h + 1) ^ 2 * c.size : ℕ) / ε) := by
    refine Real.log_le_log (by linarith) ?_
    gcongr
  calc ((cqB A ^ 3 * (h + 1) ^ 2 * awsize (cword c w).get (csched c w) : ℕ) : ℝ)
      = (cqB A : ℝ) ^ 3 * (h + 1) ^ 2 * awsize (cword c w).get (csched c w) := by push_cast; rfl
    _ ≤ (cqB A : ℝ) ^ 3 * (h + 1) ^ 2 * (K₂ * c.size * Real.log (2 + c.size / ε) ^ 4) := by
        gcongr
    _ = (cqB A : ℝ) ^ 3 * K₂ * ((h + 1) ^ 2 * c.size : ℕ) * Real.log (2 + c.size / ε) ^ 4 := by
        push_cast; ring
    _ ≤ _ := by gcongr

section Threshold

variable [Fintype ι] [DecidableEq R] {S : Type} {R₁ K₁ G₁ : ℕ}

/-- **The fault-tolerant circuit of an ideal adaptive circuit on a line**, on the sites of a layout
containing two lines, with the words `w` of the controlled unitaries, `r` rounds of distillation and
the level `l`: that of its compiled word (`CRec.ftL`). -/
noncomputable abbrev ftLineC (c : ACircuit κ A ι R)
    (w : ∀ k, List (RGate (κ k ⊕ A k))) (pos : ι → ℕ) (h r : ℕ) (E : LevelLayout S R₁ K₁ G₁)
    (e : ℕ × Bool → S) (l : ℕ) :=
  ftL (cword c w).get cRd (pos ∘ cqBase) (cqIdx (A := A)) h (csched c w) r E e l

/-- **The fault-tolerant circuit of an ideal adaptive circuit on a line under noise**: block-local
CP faults seeing the selected gate at every location, wait locations and routed gates included. -/
noncomputable abbrev ftNoisyLineC [Fintype R] (c : ACircuit κ A ι R)
    (w : ∀ k, List (RGate (κ k ⊕ A k))) (pos : ι → ℕ) (h r : ℕ) (E : LevelLayout S R₁ K₁ G₁)
    (e : ℕ × Bool → S) (l : ℕ) :=
  ftNoisyL (cword c w).get cRd (pos ∘ cqBase) (cqIdx (A := A)) h (csched c w) r E e l

end Threshold

variable [∀ k, DecidableEq (κ k)]

omit [DecidableEq ι] in
/-- **The threshold theorem with nearest-neighbour gates and the size of Theorem 10.4**
(Section 15.2.2), on a layout `E` of sites that contains two lines: two lines
(`hostsLines_laneLayout`, `a = 42`) or the square lattice (`hostsLines_gridLayout`, `a = 37`). Fix a
finite set of gate kinds, the kind `k` a family of unitaries `V k a` on `κ k` qubits indexed by a
finite type `A k`. There is a constant `K` such that, for every rate `p ≤ 1 / (2 rC K₁ G₁)`, every
ideal adaptive circuit in time steps of size `T` whose qubits are on a line, with gates on qubits at
most `h` places apart and the gates of one step on several qubits next to each other
(`ACircuit.LineLocal`), and every `ε > 0`, there is a fault-tolerant circuit in time steps without
idle qubits, every `CNOT` of which acts on neighbouring sites, a site holding one qubit in use at a
time, such that adversarial noise of rate at most `p` at every location, wait locations included,
gives an outcome distribution, final measurements and records, within `ε` of the circuit's, and
which has at most `K T' log (2 + T' / ε) ^ (a + 32)` locations, `T' = (h + 1) ^ 2 T`. Gates may
depend on the outcomes of earlier measurements. For gates on one qubit or two neighbouring qubits of
the line, `h = 1` (`lineLocal_of_neighbours`).

The protocols use the concatenated Steane code with distilled magic states, a construction that
Section 15.2.2 leaves open. The faults are block-local CP maps seeing the selected gate, every qubit
of the fault-tolerant circuit, the ancillas used to move a qubit included, with its own environment;
the class contains the independent stochastic error model of Definitions 10.2 and 10.3.

The family of Theorem 10.4 is fixed before the rate, the circuit and `ε`: the words `ws n` of the
controlled unitaries come from one sequence (`CRec.exists_cword_family_polyBound`), and the member
`ftLineC c (ws n) pos h r E e l` is chosen by `n`, the number `r` of rounds of distillation and the
level `l`.

**Scope restriction** (relative to Section 15.2.2 and Definition 10.1): the ideal circuits are
adaptive circuits `CRec.ACircuit` (unitary gates chosen by the records, measurements in the `Z`
basis, a preparation after the start made by a measurement and a controlled `X`), and they are
local on a line; for an arbitrary circuit see `threshold_adaptive_general_layout`. -/
theorem threshold_adaptive_layout {S : Type} {R₁ K₁ G₁ : ℕ} (E : LevelLayout S R₁ K₁ G₁)
    {Adj : S → S → Prop} {e : ℕ × Bool → S} {a : ℕ} (hE : E.HostsLines Adj e a)
    (V : ∀ k, A k → Matrix.unitaryGroup (κ k → F2) ℂ) :
    ∃ (ws : ℕ → ∀ k, List (RGate (κ k ⊕ A k))) (Kc : ℝ), 0 ≤ Kc ∧ ∀ {p : ℝ}, 0 ≤ p →
      (rC K₁ G₁ : ℝ) * p ≤ 1 / 2 →
      ∀ {ι R : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype R] [DecidableEq R]
        (c : ACircuit κ A ι R) {pos : ι → ℕ}, Function.Injective pos → ∀ {h : ℕ},
        c.LineLocal pos h → ∀ {ε : ℝ}, 0 < ε →
          ∃ n r l : ℕ,
            (ftLineC c (ws n) pos h r E e l).spec.IsSched (ftLineC c (ws n) pos h r E e l).time ∧
            (ftLineC c (ws n) pos h r E e l).spec.IsFull (ftLineC c (ws n) pos h r E e l).time ∧
            (ftLineC c (ws n) pos h r E e l).Placed Adj ∧
            (∀ {I : Type} [Fintype I] (ν : AdvNoise (ftNoisyLineC c (ws n) pos h r E e l) I),
              (∀ L, ν.rate L ≤ p) → statDist ν.out (aLaw V c) ≤ ε) ∧
            (((ftLineC c (ws n) pos h r E e l).n + 2 : ℕ) : ℝ) ≤
              polyBound Kc (a + 32) ((h + 1) ^ 2 * c.size) ε := by
  obtain ⟨K₁, hK₁, h₁⟩ := threshold_aword_layout E hE
  obtain ⟨K₂, ws, hK₂, h₂⟩ := exists_cword_family_polyBound V
  have hB0 : (0 : ℝ) ≤ (cqB A : ℝ) ^ 3 := by positivity
  obtain ⟨Kc, hK0, hK⟩ := polyBound_comp_exp (a + 28) hK₁ (mul_nonneg hB0 hK₂)
  refine ⟨ws, Kc, hK0, fun {p} hp0 hp ι R _ _ _ _ _ c pos hpos h hc ε hε => ?_⟩
  obtain ⟨n, hsz, hw⟩ := h₂ c hε
  obtain ⟨r, l, hS, hF, hP, herr, hsize⟩ := h₁ hp0 hp (cword c (ws n)).get cRd (csched c (ws n))
    (slotsInj_cword c (ws n)) (awSched_csched c (ws n)) (pos ∘ cqBase) cqIdx
    (cqBase_cqIdx_injective hpos) (wordLocal_cword c (ws n) hc) (half_pos hε)
  have hT := c.size_pos
  refine ⟨n, r, l, hS, hF, hP, fun ν hν => ?_,
    hsize.trans (hK ((h + 1) ^ 2 * c.size) _ (by positivity) hε ?_)⟩
  · rcases le_or_gt ε 1 with hε1 | hε1
    · have h := (statDist_triangle ν.out (awLaw (cword c (ws n)).get cRd) (aLaw V c)).trans
        (add_le_add (herr ν hν) (hw hε1))
      linarith
    · exact (statDist_le_one ν.isProbDist_out (isProbDist_aLaw V c)).trans hε1.le
  · exact cword_size_le_polyBound c (ws n) h hK₂ (half_pos hε) hsz

/-! ### Arbitrary ideal circuits -/

section Serial

omit [∀ k, Nonempty (κ k)] [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] [Fintype K]
  [DecidableEq K] [∀ k, DecidableEq (κ k)]

/-- **An ideal adaptive circuit run one instruction at a time**, in the order of its steps. -/
def ACircuit.serial (c : ACircuit κ A ι R) : ACircuit κ A ι R where
  layers := c.layers.flatten.map fun a => [a]
  nodup := by rw [← List.flatMap_def, List.flatMap_singleton']; exact c.nodup
  disj := layersDisj_singletons _ _

/-- The qubits of a register on a line. -/
noncomputable def linePos (ι : Type) [Fintype ι] (x : ι) : ℕ :=
  (Fintype.equivFin ι x).val

theorem linePos_injective (ι : Type) [Fintype ι] : Function.Injective (linePos ι) :=
  Fin.val_injective.comp (Fintype.equivFin ι).injective

variable [Fintype ι]

/-- Its outcome law is that of the circuit. -/
theorem aLaw_serial [Fintype R] [DecidableEq R] [∀ k, DecidableEq (κ k)]
    (V : ∀ k, A k → Matrix.unitaryGroup (κ k → F2) ℂ) (c : ACircuit κ A ι R) :
    aLaw V c.serial = aLaw V c := by
  unfold aLaw ACircuit.serial
  rw [← List.flatMap_def, List.flatMap_singleton']

theorem ACircuit.lineLocal_serial (c : ACircuit κ A ι R) :
    c.serial.LineLocal (linePos ι) (Fintype.card ι - 1) :=
  layersLocal_singletons _ _ fun x => (Fintype.equivFin ι x).isLt

/-- **The size of the circuit run one instruction at a time, on a line** (Proposition 15.3): the
factor of its range and its size are at most `2 n ^ 3 T`, for a circuit of `T` locations on `n`
qubits. -/
theorem ACircuit.size_serial_le [Nonempty ι] [∀ k, Nonempty (κ k)] (c : ACircuit κ A ι R) :
    (Fintype.card ι - 1 + 1) ^ 2 * c.serial.size ≤ 2 * (Fintype.card ι ^ 3 * c.size) := by
  have hq := Fintype.card_pos (α := ι)
  have h1 : c.serial.size ≤ 2 * (Fintype.card ι * (c.serial.layers.length + 1)) :=
    sizeT_le c.serial.disj fun a => by
      cases a with
      | gate k e f => exact Finset.univ_nonempty.map
      | meas q s => exact Finset.singleton_nonempty q
  have h2 : c.serial.layers.length + 1 ≤ c.size := by
    unfold ACircuit.serial ACircuit.size sizeT
    rw [List.length_map]
    omega
  rw [Nat.sub_add_cancel hq]
  calc _ ≤ Fintype.card ι ^ 2 * (2 * (Fintype.card ι * c.size)) :=
        Nat.mul_le_mul_left _ (h1.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)))
    _ = _ := by ring

end Serial

/-- **The fault-tolerant circuit of an arbitrary ideal adaptive circuit**, run one instruction at a
time with its qubits on a line (`CRec.ftLineC`). -/
noncomputable abbrev ftSerial [Fintype ι] [DecidableEq R] {S : Type} {R₁ K₁ G₁ : ℕ}
    (c : ACircuit κ A ι R) (w : ∀ k, List (RGate (κ k ⊕ A k))) (r : ℕ)
    (E : LevelLayout S R₁ K₁ G₁) (e : ℕ × Bool → S) (l : ℕ) :=
  ftLineC c.serial w (linePos ι) (Fintype.card ι - 1) r E e l

/-- **The threshold theorem with nearest-neighbour gates for arbitrary ideal circuits**
(Section 15.2.2 with Proposition 15.3 and Theorem 10.4). As `threshold_adaptive_layout`, for every
ideal adaptive circuit of `T` locations on `n ≥ 1` qubits, its gates on any qubits: the
fault-tolerant circuit has at most `K T' log (2 + T' / ε) ^ (a + 32)` locations, `T' = n ^ 3 T`.

The code family and the class of noise are those of `threshold_adaptive_layout`, which assume
nothing beyond Section 15.2.2 and Definitions 10.2 and 10.3.

**Scope restriction:** that of `threshold_adaptive_layout` for the ideal circuits, which are
arbitrary adaptive circuits `CRec.ACircuit`. -/
theorem threshold_adaptive_general_layout {S : Type} {R₁ K₁ G₁ : ℕ} (E : LevelLayout S R₁ K₁ G₁)
    {Adj : S → S → Prop} {e : ℕ × Bool → S} {a : ℕ} (hE : E.HostsLines Adj e a)
    (V : ∀ k, A k → Matrix.unitaryGroup (κ k → F2) ℂ) :
    ∃ (ws : ℕ → ∀ k, List (RGate (κ k ⊕ A k))) (Kc : ℝ), 0 ≤ Kc ∧ ∀ {p : ℝ}, 0 ≤ p →
      (rC K₁ G₁ : ℝ) * p ≤ 1 / 2 →
      ∀ {ι R : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype R] [DecidableEq R]
        (c : ACircuit κ A ι R) {ε : ℝ}, 0 < ε →
          ∃ n r l : ℕ,
            (ftSerial c (ws n) r E e l).spec.IsSched (ftSerial c (ws n) r E e l).time ∧
            (ftSerial c (ws n) r E e l).spec.IsFull (ftSerial c (ws n) r E e l).time ∧
            (ftSerial c (ws n) r E e l).Placed Adj ∧
            (∀ {I : Type} [Fintype I] (ν : AdvNoise
              (ftNoisyLineC c.serial (ws n) (linePos ι) (Fintype.card ι - 1) r E e l) I),
              (∀ L, ν.rate L ≤ p) → statDist ν.out (aLaw V c) ≤ ε) ∧
            (((ftSerial c (ws n) r E e l).n + 2 : ℕ) : ℝ) ≤
              polyBound Kc (a + 32) (Fintype.card ι ^ 3 * c.size) ε := by
  obtain ⟨ws, Kc, hK0, hK⟩ := threshold_adaptive_layout E hE V
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨ws, Kc * 2 * (1 + 2 * Real.log 2) ^ (a + 32), by positivity,
    fun {p} hp0 hp ι R _ _ _ _ _ c ε hε => ?_⟩
  obtain ⟨n, r, l, hS, hF, hP, herr, hs⟩ :=
    hK hp0 hp c.serial (linePos_injective ι) c.lineLocal_serial hε
  refine ⟨n, r, l, hS, hF, hP, fun ν hν => aLaw_serial V c ▸ herr ν hν, hs.trans ?_⟩
  exact polyBound_le_of_le_mul _ hK0 (by norm_num) (by exact_mod_cast c.size_serial_le) hε

end CRec
