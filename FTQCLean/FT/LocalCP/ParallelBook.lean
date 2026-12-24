/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalCP.ParallelTower
import FTQCLean.FT.Universal.CrInstrumentFinal
import FTQCLean.FT.GridCP.Book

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
gates between nearest neighbours of two lines, or of the square lattice, and at most

`K T log (2 + T / ε) ^ A`

locations: the size of Theorem 10.4, where the conversions of `FProg.threshold_gateSet_local` and
`FProg.threshold_gateSet_grid`, which run the logical program one location at a time, give
`T ^ 4 polylog`.

## Main definitions

* `CRec.ACircuit.LineLocal`: an ideal circuit local on a line.
* `CRec.cqIdx`: the place of a qubit of the compiled word in its cell.

## Main statements

* `CRec.wordLocal_cword`: the compiled word is local on a line of cells.
* `CRec.threshold_adaptive_local`, `CRec.threshold_adaptive_grid`: the threshold theorem on two
  lines, and on the square lattice.
* `CRec.threshold_neighbours_local`, `CRec.threshold_neighbours_grid`: for gates on one qubit or two
  neighbouring qubits of a line.
* `CRec.threshold_adaptive_general_local`, `CRec.threshold_adaptive_general_grid`: for arbitrary
  ideal circuits, with the factor `n ^ 3` of Proposition 15.3.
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

/-- **The lanes of two lines in the square lattice**: the bottom line in the row `0`, the top line
in the row `1`. -/
def ladderGrid (u : ℕ × Bool) : ℕ × ℕ :=
  (u.1, if u.2 then 1 else 0)

theorem ladderGrid_injective : Function.Injective ladderGrid := by
  rintro ⟨i, s⟩ ⟨i', s'⟩ h
  cases s <;> cases s' <;> simp_all [ladderGrid]

variable [Fintype K] [DecidableEq K]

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
/-- **The threshold theorem for ideal circuits local on a line, on the sites of a layout** that
contains two lines (`CRec.threshold_aword_layout` with Section 15.1.1). -/
theorem threshold_adaptive_layout {S : Type} {R₁ K₁ G₁ : ℕ} (E : LevelLayout S R₁ K₁ G₁)
    {Adj : S → S → Prop} (hE : E.Fits Adj) {e : ℕ × Bool → S} (he : Function.Injective e)
    (hA : ∀ u v, LadderAdj u v → Adj (e u) (e v)) {a : ℕ}
    (hCJ : 149 * (105 * (rInj K₁ G₁ : ℝ)) ≤ 2 * rC K₁ G₁) (hF : (rF R₁ K₁ G₁ : ℝ) ≤ 2 ^ a)
    (V : ∀ k, A k → Matrix.unitaryGroup (κ k → F2) ℂ) :
    ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {p : ℝ}, 0 ≤ p → (rC K₁ G₁ : ℝ) * p ≤ 1 / 2 →
      ∀ {ι R : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype R] [DecidableEq R]
        (c : ACircuit κ A ι R) {pos : ι → ℕ}, Function.Injective pos → ∀ {h : ℕ},
        c.LineLocal pos h → ∀ {ε : ℝ}, 0 < ε →
          ∃ (w : ∀ k, List (RGate (κ k ⊕ A k))) (r l : ℕ),
            (ftLineC c w pos h r E e l).spec.IsSched (ftLineC c w pos h r E e l).time ∧
            (ftLineC c w pos h r E e l).spec.IsFull (ftLineC c w pos h r E e l).time ∧
            (ftLineC c w pos h r E e l).Placed Adj ∧
            (∀ {I : Type} [Fintype I] (ν : AdvNoise (ftNoisyLineC c w pos h r E e l) I),
              (∀ L, ν.rate L ≤ p) → statDist ν.out (aLaw V c) ≤ ε) ∧
            (((ftLineC c w pos h r E e l).n + 2 : ℕ) : ℝ) ≤
              polyBound Kc (a + 32) ((h + 1) ^ 2 * c.size) ε := by
  obtain ⟨K₁, hK₁, h₁⟩ := threshold_aword_layout E hE he hA hCJ hF
  obtain ⟨K₂, hK₂, h₂⟩ := exists_cword V
  have hB0 : (0 : ℝ) ≤ (cqB A : ℝ) ^ 3 := by positivity
  obtain ⟨Kc, hK0, hK⟩ := polyBound_comp_exp (a + 28) hK₁ (mul_nonneg hB0 hK₂)
  refine ⟨Kc, hK0, fun {p} hp0 hp ι R _ _ _ _ _ c pos hpos h hc ε hε => ?_⟩
  obtain ⟨w, hsz, hw⟩ := h₂ c (half_pos hε)
  obtain ⟨r, l, hS, hF, hP, herr, hsize⟩ := h₁ hp0 hp (cword c w).get cRd (csched c w)
    (slotsInj_cword c w) (awSched_csched c w) (pos ∘ cqBase) cqIdx (cqBase_cqIdx_injective hpos)
    (wordLocal_cword c w hc) (half_pos hε)
  have hT : 0 < c.size := by
    have := Fintype.card_pos (α := ι)
    unfold ACircuit.size sizeT
    omega
  refine ⟨w, r, l, hS, hF, hP, fun ν hν => ?_,
    hsize.trans (hK ((h + 1) ^ 2 * c.size) _ (by positivity) hε ?_)⟩
  · have h := (statDist_triangle ν.out (awLaw (cword c w).get cRd) (aLaw V c)).trans
      (add_le_add (herr ν hν) hw)
    linarith
  · unfold polyBound at hsz ⊢
    have hle : (c.size : ℝ) ≤ ((h + 1) ^ 2 * c.size : ℕ) :=
      Nat.cast_le.2 (Nat.le_mul_of_pos_left _ (by positivity))
    have h0 : 0 ≤ (c.size : ℝ) / (ε / 2) := by positivity
    have hlog0 : 0 ≤ Real.log (2 + c.size / (ε / 2)) := Real.log_nonneg (by linarith)
    have hlog : Real.log (2 + c.size / (ε / 2)) ≤
        Real.log (2 + ((h + 1) ^ 2 * c.size : ℕ) / (ε / 2)) := by
      refine Real.log_le_log (by linarith) ?_
      gcongr
    calc ((cqB A ^ 3 * (h + 1) ^ 2 * awsize (cword c w).get (csched c w) : ℕ) : ℝ)
        = (cqB A : ℝ) ^ 3 * (h + 1) ^ 2 * awsize (cword c w).get (csched c w) := by push_cast; rfl
      _ ≤ (cqB A : ℝ) ^ 3 * (h + 1) ^ 2 *
          (K₂ * c.size * Real.log (2 + c.size / (ε / 2)) ^ 4) := by gcongr
      _ = (cqB A : ℝ) ^ 3 * K₂ * ((h + 1) ^ 2 * c.size : ℕ) *
          Real.log (2 + c.size / (ε / 2)) ^ 4 := by push_cast; ring
      _ ≤ _ := by gcongr

/-- **The threshold theorem on two lines with nearest-neighbour gates and the size of Theorem 10.4**
(Section 15.2.2). Fix a finite set of gate kinds, the kind `k` a family of unitaries `V k a` on `κ
k` qubits indexed by a finite type `A k`. There is a constant `K` such that, for every rate `p`
below `p_T = 1 / (2 lC)`, every ideal adaptive circuit in time steps of size `T` whose qubits are on
a line, with gates on qubits at most `h` places apart and the gates of one step on several qubits
next to each other (`ACircuit.LineLocal`), and every `ε > 0`, there is a fault-tolerant circuit in
time steps without idle qubits, every `CNOT` of which acts on neighbours of two lines, a site
holding one qubit in use at a time, such that adversarial noise of rate at most `p` at every
location, wait locations included, gives an outcome distribution, final measurements and records,
within `ε` of the circuit's, and which has at most `K (h + 1) ^ 2 T log (2 + T' / ε) ^ 74`
locations, `T' = (h + 1) ^ 2 T`. Gates may depend on the outcomes of earlier measurements.

**Scope restriction** (relative to Section 15.2.2 and Definition 10.1): as `CRec.threshold_adaptive`
for the code family, the faults and the ideal circuits, with every qubit of the fault-tolerant
circuit, the ancillas used to move a qubit included, its own environment. The ideal circuit is local
on a line; for an arbitrary circuit see `threshold_adaptive_general_local`. -/
theorem threshold_adaptive_local (V : ∀ k, A k → Matrix.unitaryGroup (κ k → F2) ℂ) :
    ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {p : ℝ}, 0 ≤ p → p < lThreshold →
      ∀ {ι R : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype R] [DecidableEq R]
        (c : ACircuit κ A ι R) {pos : ι → ℕ}, Function.Injective pos → ∀ {h : ℕ},
        c.LineLocal pos h → ∀ {ε : ℝ}, 0 < ε →
          ∃ (w : ∀ k, List (RGate (κ k ⊕ A k))) (r l : ℕ),
            (ftLineC c w pos h r laneLayout id l).spec.IsSched
              (ftLineC c w pos h r laneLayout id l).time ∧
            (ftLineC c w pos h r laneLayout id l).spec.IsFull
              (ftLineC c w pos h r laneLayout id l).time ∧
            (ftLineC c w pos h r laneLayout id l).Placed LadderAdj ∧
            (∀ {I : Type} [Fintype I] (ν : AdvNoise (ftNoisyLineC c w pos h r laneLayout id l) I),
              (∀ L, ν.rate L ≤ p) → statDist ν.out (aLaw V c) ≤ ε) ∧
            (((ftLineC c w pos h r laneLayout id l).n + 2 : ℕ) : ℝ) ≤
              polyBound Kc 74 ((h + 1) ^ 2 * c.size) ε := by
  have hC : (rC 147 2754 : ℝ) = _ := lC_eq
  have hJ : (rInj 147 2754 : ℝ) = _ := congrArg Nat.cast lInj_eq
  have hF : (rF 147 147 2754 : ℝ) = _ := congrArg Nat.cast lF_eq
  obtain ⟨Kc, hK0, hK⟩ := threshold_adaptive_layout laneLayout fits_laneLayout
    Function.injective_id (fun _ _ h => h) (a := 42) (by rw [hC, hJ]; norm_num)
    (by rw [hF]; norm_num) V
  refine ⟨Kc, hK0, fun {p} hp0 hp => hK hp0 ?_⟩
  rw [lThreshold, lC_eq, lt_div_iff₀ (by norm_num)] at hp
  rw [hC]
  linarith

/-- **The threshold theorem on the square lattice with nearest-neighbour gates and the size of
Theorem 10.4** (Section 15.2.2). As `threshold_adaptive_local`, for the rates below
`p_T = 1 / (2 gC)`, the qubits of the fault-tolerant circuit on the square lattice and every `CNOT`
on neighbours there, with at most `K (h + 1) ^ 2 T log (2 + T' / ε) ^ 69` locations.

**Scope restriction:** as `threshold_adaptive_local`; the ideal circuit is local on a line of the
lattice. -/
theorem threshold_adaptive_grid (V : ∀ k, A k → Matrix.unitaryGroup (κ k → F2) ℂ) :
    ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {p : ℝ}, 0 ≤ p → p < gThreshold →
      ∀ {ι R : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype R] [DecidableEq R]
        (c : ACircuit κ A ι R) {pos : ι → ℕ}, Function.Injective pos → ∀ {h : ℕ},
        c.LineLocal pos h → ∀ {ε : ℝ}, 0 < ε →
          ∃ (w : ∀ k, List (RGate (κ k ⊕ A k))) (r l : ℕ),
            (ftLineC c w pos h r gridLayout ladderGrid l).spec.IsSched
              (ftLineC c w pos h r gridLayout ladderGrid l).time ∧
            (ftLineC c w pos h r gridLayout ladderGrid l).spec.IsFull
              (ftLineC c w pos h r gridLayout ladderGrid l).time ∧
            (ftLineC c w pos h r gridLayout ladderGrid l).Placed GridAdj ∧
            (∀ {I : Type} [Fintype I]
              (ν : AdvNoise (ftNoisyLineC c w pos h r gridLayout ladderGrid l) I),
              (∀ L, ν.rate L ≤ p) → statDist ν.out (aLaw V c) ≤ ε) ∧
            (((ftLineC c w pos h r gridLayout ladderGrid l).n + 2 : ℕ) : ℝ) ≤
              polyBound Kc 69 ((h + 1) ^ 2 * c.size) ε := by
  have hC : (rC 41 916 : ℝ) = _ := gC_eq
  have hJ : (rInj 41 916 : ℝ) = _ := congrArg Nat.cast gInj_eq
  have hF : (rF 882 41 916 : ℝ) = _ := congrArg Nat.cast gF_eq
  obtain ⟨Kc, hK0, hK⟩ := threshold_adaptive_layout gridLayout fits_gridLayout
    ladderGrid_injective (fun _ _ h => h.gridAdj) (a := 37) (by rw [hC, hJ]; norm_num)
    (by rw [hF]; norm_num) V
  refine ⟨Kc, hK0, fun {p} hp0 hp => hK hp0 ?_⟩
  rw [gThreshold, gC_eq, lt_div_iff₀ (by norm_num)] at hp
  rw [hC]
  linarith

/-- The size bound of a circuit of nearest-neighbour gates. -/
theorem polyBound_four_mul {Kc : ℝ} (hK : 0 ≤ Kc) (n T : ℕ) {ε : ℝ} (hε : 0 < ε) :
    polyBound Kc n ((1 + 1) ^ 2 * T) ε ≤
      polyBound (Kc * 4 * (1 + 2 * Real.log 4) ^ n) n T ε :=
  polyBound_le_of_le_mul n hK (by norm_num) (by push_cast; norm_num) hε

/-- **The threshold theorem on two lines for circuits of nearest-neighbour gates, with the size
`T polylog (T / ε)`** (Section 15.2.2 with Theorem 10.4): as `threshold_adaptive_local`, for every
ideal adaptive circuit in time steps whose instructions act on one qubit or on two neighbouring
qubits of a line, with at most `K T log (2 + T / ε) ^ 74` locations.

**Scope restriction:** as `threshold_adaptive_local`. -/
theorem threshold_neighbours_local (V : ∀ k, A k → Matrix.unitaryGroup (κ k → F2) ℂ) :
    ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {p : ℝ}, 0 ≤ p → p < lThreshold →
      ∀ {ι R : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype R] [DecidableEq R]
        (c : ACircuit κ A ι R) {pos : ι → ℕ}, Function.Injective pos →
        (∀ L ∈ c.layers, ∀ a ∈ L, ∃ i, ∀ x ∈ a.foot, pos x = i ∨ pos x = i + 1) →
        ∀ {ε : ℝ}, 0 < ε → ∃ (w : ∀ k, List (RGate (κ k ⊕ A k))) (r l : ℕ),
          (ftLineC c w pos 1 r laneLayout id l).spec.IsSched
            (ftLineC c w pos 1 r laneLayout id l).time ∧
          (ftLineC c w pos 1 r laneLayout id l).spec.IsFull
            (ftLineC c w pos 1 r laneLayout id l).time ∧
          (ftLineC c w pos 1 r laneLayout id l).Placed LadderAdj ∧
          (∀ {I : Type} [Fintype I] (ν : AdvNoise (ftNoisyLineC c w pos 1 r laneLayout id l) I),
            (∀ L, ν.rate L ≤ p) → statDist ν.out (aLaw V c) ≤ ε) ∧
          (((ftLineC c w pos 1 r laneLayout id l).n + 2 : ℕ) : ℝ) ≤ polyBound Kc 74 c.size ε := by
  obtain ⟨Kc, hK0, hK⟩ := threshold_adaptive_local V
  have hlog : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  refine ⟨Kc * 4 * (1 + 2 * Real.log 4) ^ 74, by positivity,
    fun {p} hp0 hp ι R _ _ _ _ _ c pos hpos hc ε hε => ?_⟩
  obtain ⟨w, r, l, hS, hF, hP, herr, hs⟩ :=
    hK hp0 hp c hpos (lineLocal_of_neighbours c hpos hc) hε
  exact ⟨w, r, l, hS, hF, hP, herr, hs.trans (polyBound_four_mul hK0 74 c.size hε)⟩

/-- **The threshold theorem on the square lattice for circuits of nearest-neighbour gates on a line,
with the size `T polylog (T / ε)`** (Section 15.2.2 with Theorem 10.4): as
`threshold_neighbours_local`, for the rates below `gThreshold`, with every `CNOT` on neighbours of
the square lattice and at most `K T log (2 + T / ε) ^ 69` locations.

**Scope restriction:** as `threshold_adaptive_grid`. -/
theorem threshold_neighbours_grid (V : ∀ k, A k → Matrix.unitaryGroup (κ k → F2) ℂ) :
    ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {p : ℝ}, 0 ≤ p → p < gThreshold →
      ∀ {ι R : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype R] [DecidableEq R]
        (c : ACircuit κ A ι R) {pos : ι → ℕ}, Function.Injective pos →
        (∀ L ∈ c.layers, ∀ a ∈ L, ∃ i, ∀ x ∈ a.foot, pos x = i ∨ pos x = i + 1) →
        ∀ {ε : ℝ}, 0 < ε → ∃ (w : ∀ k, List (RGate (κ k ⊕ A k))) (r l : ℕ),
          (ftLineC c w pos 1 r gridLayout ladderGrid l).spec.IsSched
            (ftLineC c w pos 1 r gridLayout ladderGrid l).time ∧
          (ftLineC c w pos 1 r gridLayout ladderGrid l).spec.IsFull
            (ftLineC c w pos 1 r gridLayout ladderGrid l).time ∧
          (ftLineC c w pos 1 r gridLayout ladderGrid l).Placed GridAdj ∧
          (∀ {I : Type} [Fintype I]
            (ν : AdvNoise (ftNoisyLineC c w pos 1 r gridLayout ladderGrid l) I),
            (∀ L, ν.rate L ≤ p) → statDist ν.out (aLaw V c) ≤ ε) ∧
          (((ftLineC c w pos 1 r gridLayout ladderGrid l).n + 2 : ℕ) : ℝ) ≤
            polyBound Kc 69 c.size ε := by
  obtain ⟨Kc, hK0, hK⟩ := threshold_adaptive_grid V
  have hlog : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  refine ⟨Kc * 4 * (1 + 2 * Real.log 4) ^ 69, by positivity,
    fun {p} hp0 hp ι R _ _ _ _ _ c pos hpos hc ε hε => ?_⟩
  obtain ⟨w, r, l, hS, hF, hP, herr, hs⟩ :=
    hK hp0 hp c hpos (lineLocal_of_neighbours c hpos hc) hε
  exact ⟨w, r, l, hS, hF, hP, herr, hs.trans (polyBound_four_mul hK0 69 c.size hε)⟩

/-! ### Arbitrary ideal circuits -/

section Serial

omit [∀ k, Nonempty (κ k)] [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] [Fintype K]
  [DecidableEq K] [∀ k, DecidableEq (κ k)]

/-- **An ideal adaptive circuit run one instruction at a time**, in the order of its steps. -/
def ACircuit.serial (c : ACircuit κ A ι R) : ACircuit κ A ι R where
  layers := c.layers.flatten.map fun a => [a]
  nodup := by rw [flatten_singletons]; exact c.nodup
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
  rw [flatten_singletons]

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

/-- **The threshold theorem on two lines for arbitrary ideal circuits** (Section 15.2.2 with
Proposition 15.3 and Theorem 10.4). As `threshold_adaptive_local`, for every ideal adaptive circuit
of `T` locations on `n ≥ 1` qubits, its gates on any qubits: the fault-tolerant circuit has at most
`K n ^ 3 T log (2 + n ^ 3 T / ε) ^ 74` locations.

**Scope restriction:** as `threshold_adaptive_local` for the code family and the faults. -/
theorem threshold_adaptive_general_local (V : ∀ k, A k → Matrix.unitaryGroup (κ k → F2) ℂ) :
    ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {p : ℝ}, 0 ≤ p → p < lThreshold →
      ∀ {ι R : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype R] [DecidableEq R]
        (c : ACircuit κ A ι R) {ε : ℝ}, 0 < ε →
          ∃ (w : ∀ k, List (RGate (κ k ⊕ A k))) (r l : ℕ),
            (ftSerial c w r laneLayout id l).spec.IsSched
              (ftSerial c w r laneLayout id l).time ∧
            (ftSerial c w r laneLayout id l).spec.IsFull
              (ftSerial c w r laneLayout id l).time ∧
            (ftSerial c w r laneLayout id l).Placed LadderAdj ∧
            (∀ {I : Type} [Fintype I]
              (ν : AdvNoise (ftNoisyLineC c.serial w (linePos ι) (Fintype.card ι - 1) r laneLayout
                id l) I), (∀ L, ν.rate L ≤ p) → statDist ν.out (aLaw V c) ≤ ε) ∧
            (((ftSerial c w r laneLayout id l).n + 2 : ℕ) : ℝ) ≤
              polyBound Kc 74 (Fintype.card ι ^ 3 * c.size) ε := by
  obtain ⟨Kc, hK0, hK⟩ := threshold_adaptive_local V
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨Kc * 2 * (1 + 2 * Real.log 2) ^ 74, by positivity,
    fun {p} hp0 hp ι R _ _ _ _ _ c ε hε => ?_⟩
  obtain ⟨w, r, l, hS, hF, hP, herr, hs⟩ :=
    hK hp0 hp c.serial (linePos_injective ι) c.lineLocal_serial hε
  refine ⟨w, r, l, hS, hF, hP, fun ν hν => aLaw_serial V c ▸ herr ν hν, hs.trans ?_⟩
  exact polyBound_le_of_le_mul 74 hK0 (by norm_num) (by exact_mod_cast c.size_serial_le) hε

/-- **The threshold theorem on the square lattice for arbitrary ideal circuits** (Section 15.2.2
with Proposition 15.3 and Theorem 10.4). As `threshold_adaptive_general_local`, for the rates below
`gThreshold`, with every `CNOT` on neighbours of the square lattice and at most `K n ^ 3 T log (2 +
n ^ 3 T / ε) ^ 69` locations.

**Scope restriction:** as `threshold_adaptive_general_local`. -/
theorem threshold_adaptive_general_grid (V : ∀ k, A k → Matrix.unitaryGroup (κ k → F2) ℂ) :
    ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {p : ℝ}, 0 ≤ p → p < gThreshold →
      ∀ {ι R : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype R] [DecidableEq R]
        (c : ACircuit κ A ι R) {ε : ℝ}, 0 < ε →
          ∃ (w : ∀ k, List (RGate (κ k ⊕ A k))) (r l : ℕ),
            (ftSerial c w r gridLayout ladderGrid l).spec.IsSched
              (ftSerial c w r gridLayout ladderGrid l).time ∧
            (ftSerial c w r gridLayout ladderGrid l).spec.IsFull
              (ftSerial c w r gridLayout ladderGrid l).time ∧
            (ftSerial c w r gridLayout ladderGrid l).Placed GridAdj ∧
            (∀ {I : Type} [Fintype I]
              (ν : AdvNoise (ftNoisyLineC c.serial w (linePos ι) (Fintype.card ι - 1) r gridLayout
                ladderGrid l) I), (∀ L, ν.rate L ≤ p) → statDist ν.out (aLaw V c) ≤ ε) ∧
            (((ftSerial c w r gridLayout ladderGrid l).n + 2 : ℕ) : ℝ) ≤
              polyBound Kc 69 (Fintype.card ι ^ 3 * c.size) ε := by
  obtain ⟨Kc, hK0, hK⟩ := threshold_adaptive_grid V
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨Kc * 2 * (1 + 2 * Real.log 2) ^ 69, by positivity,
    fun {p} hp0 hp ι R _ _ _ _ _ c ε hε => ?_⟩
  obtain ⟨w, r, l, hS, hF, hP, herr, hs⟩ :=
    hK hp0 hp c.serial (linePos_injective ι) c.lineLocal_serial hε
  refine ⟨w, r, l, hS, hF, hP, fun ν hν => aLaw_serial V c ▸ herr ν hν, hs.trans ?_⟩
  exact polyBound_le_of_le_mul 69 hK0 (by norm_num) (by exact_mod_cast c.size_serial_le) hε

end CRec
