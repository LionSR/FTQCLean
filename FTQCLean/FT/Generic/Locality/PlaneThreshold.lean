/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Locality.PlaneBase
import FTQCLean.FT.Generic.Scheduling.SourceSched
import FTQCLean.FT.Generic.Stabilizer.KitStab
import FTQCLean.FT.Generic.Stabilizer.Univ
import FTQCLean.FT.Generic.Kit.Top
import FTQCLean.FT.Universal.Bridge
import FTQCLean.FT.Universal.Program.ResetState

/-!
# A threshold with gates between neighbours for any code with one logical qubit (Section 15.2)

A fault-tolerant protocol for one level of a code gives a threshold for circuits with gates between
neighbours on the square grid. The circuit is first converted to such a circuit with gates on the
bare qubits (Proposition 15.3), then every level of the concatenation replaces a qubit by a
rectangle that holds a block and a gate between two neighbours by a gadget with gates between
neighbours. The protocol is self-similar, so all levels have the same number of locations in a
gadget, and the threshold of the kit is a positive number that does not depend on the circuit. Every
idle qubit has a wait location in every time step.

The statement is proved for every kit with measurements, so for every stabilizer code with one
logical qubit and distance at least three.

## Main definitions

* `Kit.planeWord`: a Clifford + `T` word with gates between neighbours.
* `Kit.planeProtocol`: its simulation at a level of the concatenation.

## Main statements

* `Kit.planeProtocol_onGrid`, `Kit.planeProtocol_inTimeSteps`: all locations act on neighbours on
  the square grid and run in time steps.
* `Kit.plane_threshold_cliffordT`, `Kit.plane_threshold_gateSet`: **the threshold theorem with gates
  between neighbours in two dimensions** for a kit with measurements.
* `StabKit.exists_plane_threshold`: the theorem for the stabilizer codes.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.2: Proposition 15.3, Section 15.2.2, Figure 15.2, Section 15.2.3;
Theorem 14.7, Sections 13.3–13.5.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip KitMeas KitWait MemEC MemTower FProg SteaneKit MagicRealize

/-! ### The program of a word -/

namespace StabKit

open Kit

variable {κ : Type} [Fintype κ] [DecidableEq κ] (gl : List (RGate κ)) (r : ℕ)

/-- The first locations of the program of a word reset the qubits. -/
theorem kind_uProg {i : Fin ((wordSpec gl r).n + 2)} (hi : i.val < Fintype.card (WQ gl r)) :
    ∃ (J : Finset (WQ gl r)) (q : WQ gl r), (uProg gl r).kind i = resetK J q ∧
      i.val = resetLoc q := by
  have h : i.val < (univ : Finset (WQ gl r)).toList.length := by simpa using hi
  exact ⟨_, _, kindOfList_resetKs _ _ _ h, (resetLoc_getElem h).symm⟩

/-- The first locations act on one qubit. -/
theorem ar_wordSpec {i : Fin ((wordSpec gl r).n + 2)} (hi : i.val < Fintype.card (WQ gl r)) :
    (alph True fun _ => ()).ar ((wordSpec gl r).circ.prog.sh i) = 1 := by
  obtain ⟨J, q, h, -⟩ := kind_uProg gl r hi
  have key : ∀ a : QK (WQ gl r), a = resetK J q → SSh.ar (shOf a.op (injOK_true _)) = 1 := by
    rintro _ rfl
    obtain ⟨q', h' | h'⟩ := resetK_eq J q <;> rw [h'] <;> rfl
  exact key _ h

/-- The preparations of the raw magic states are among the first locations. -/
theorem lt_of_isInj_wordSpec {i : Fin ((wordSpec gl r).n + 2)}
    (h : isInj ((wordSpec gl r).circ.prog.sh i) = true) : i.val < Fintype.card (WQ gl r) := by
  have h1 : ((uProg gl r).kind i).IsInj := (op_eq_inj_iff _).1 ((isInj_shOf_iff _ _).1 h)
  obtain ⟨q, -, h2⟩ := (isInj_kindOfList_progKs_iff _ _ _).1 h1
  exact h2.trans_lt (resetLoc_lt (Q := WQ gl r) _)

/-- **The first locations act on different qubits and do not depend on each other.** -/
theorem indep_wordSpec {i j : Fin ((wordSpec gl r).n + 2)} (hij : i < j)
    (hj : j.val < Fintype.card (WQ gl r)) :
    Disjoint ((wordSpec gl r).circ.prog.blk i) ((wordSpec gl r).circ.prog.blk j) ∧
      (∀ m v, (wordSpec gl r).circ.prog.sel j ((wordSpec gl r).circ.prog.upd i m v) =
        (wordSpec gl r).circ.prog.sel j m) ∧
      (∀ m w, (wordSpec gl r).circ.prog.sel i ((wordSpec gl r).circ.prog.upd j m w) =
        (wordSpec gl r).circ.prog.sel i m) ∧
      ∀ m v w, (wordSpec gl r).circ.prog.upd j ((wordSpec gl r).circ.prog.upd i m v) w =
        (wordSpec gl r).circ.prog.upd i ((wordSpec gl r).circ.prog.upd j m w) v := by
  have hb : ∀ i, (wordSpec gl r).circ.prog.blk i = (uProg gl r).blk i :=
    fun i => congrFun (blk_ofQSpec (uProg gl r)) i
  obtain ⟨J, q, h1, h2⟩ := kind_uProg gl r (i := i) (lt_trans hij hj)
  obtain ⟨J', q', h1', h2'⟩ := kind_uProg gl r hj
  have hr : ∀ (J : Finset (WQ gl r)) (q : WQ gl r) (S : Set (WQ gl r)),
      (resetK J q).ReadsOn S := fun J q S => by
    obtain ⟨q', h' | h'⟩ := resetK_eq J q
    · exact h' ▸ QK.readsOn_prep _ _
    · exact h' ▸ QK.readsOn_inj _ _
  have hd : Disjoint ((uProg gl r).kind i).supp ((uProg gl r).kind j).supp := by
    rw [h1, h1', MemTower.supp_resetK, MemTower.supp_resetK, disjoint_singleton]
    rintro rfl
    exact absurd (h2.trans h2'.symm) (ne_of_lt hij)
  refine ⟨by rw [hb, hb]; exact hd, fun m v => ?_, fun m w => ?_, fun m v w => ?_⟩
  · exact selOf_eq_of_readsOn (S := {x | x ∉ ((uProg gl r).kind i).wr}) _ (h1' ▸ hr J' q' _)
      fun x hx => updOf_apply_of_notMem _ _ _ _ hx
  · exact selOf_eq_of_readsOn (S := {x | x ∉ ((uProg gl r).kind j).wr}) _ (h1 ▸ hr J q _)
      fun x hx => updOf_apply_of_notMem _ _ _ _ hx
  · exact updOf_comm _ _ _ _ (hd.mono (QK.wr_subset_supp _) (QK.wr_subset_supp _)) m v w

end StabKit

/-! ### The protocol -/

namespace Kit

open StabKit

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- **A Clifford + `T` word with gates between neighbours** (Gottesman, Proposition 15.3): the
program of the word with `r` rounds of distillation on a row of cells of four qubits. The first
step prepares all qubits, and every other location is run by gates between neighbours while the
other qubits wait. The labels of the locations are the directions. -/
noncomputable def planeWord (gl : List (RGate κ)) (r : ℕ) :
    KSpec ((alph True fun _ => ()).tag (Fin 4)) (κ → F2) :=
  (rowKit True (fun _ => ()) (Fintype.card (wordSpec gl r).B)).ftSpec
    ((wordSpec gl r).row (Fintype.card (WQ gl r)))

/-- The word with gates between neighbours is placed on the grid. -/
theorem exists_placed_planeWord (gl : List (RGate κ)) (r : ℕ) :
    ∃ site, (planeWord gl r).Placed (dirBs (alph True fun _ => ())) site :=
  ⟨_, KSpec.placed_row.ftSpec (rowKit_placed True (fun _ => ()) _)⟩

/-- The word with gates between neighbours runs in time steps with a wait location on every idle
qubit. -/
theorem planeWord_inTimeSteps (gl : List (RGate κ)) (r : ℕ) : (planeWord gl r).InTimeSteps :=
  (rowKit_inTimeSteps True (fun _ => ()) Fintype.card_pos).ftSpec
    (KSpec.inTimeSteps_row (fun _ hi => ar_wordSpec gl r hi) fun _ _ hij hj =>
      indep_wordSpec gl r hij hj)

/-- **The word with gates between neighbours tolerates faults of the preparations of the raw magic
states** (Gottesman, Sections 13.3–13.5, Proposition 15.3), if there are enough rounds of
distillation. -/
theorem exists_fragTol_planeWord (gl : List (RGate κ)) {x : ℝ} (hx0 : 0 ≤ x) (hx : 105 * x < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r, (planeWord gl r).FragTol (fun σ => isInj σ.1) x ε (wordLaw gl) := by
  obtain ⟨r, hr⟩ := exists_sharedTol_wordSpec gl hx hε
  exact ⟨r, (hr.row fun i hi => ⟨lt_of_isInj_wordSpec gl r hi,
    ar_wordSpec gl r (lt_of_isInj_wordSpec gl r hi)⟩).ftSpec_zero
      (rowKit_isFTF True (fun _ => ()) Fintype.card_pos _) (rowKit_fragLocal True fun _ => ()) hx0⟩

variable {t : ℕ} (K : MeasKit t) [Nonempty K.A]

/-- The routed kit over the qubit alphabet that shows nothing in the final readout. -/
noncomputable abbrev planeKitU : Kit ((alph True fun _ => ()).tag (Fin 4))
    ((alph True fun _ => ()).tag (Fin 4)) (K.A ⊕ K.A × Fin 3)
      (Fin (2 * waitLen (planeD K.A 2 * (2 * K.L)) (Fintype.card (K.A ⊕ K.A × Fin 3))) → F2)
        (K.Rq × (K.A × Fin 3 → F2)) :=
  planeKit K True (fun _ => ()) (fun _ => ()) fun _ _ _ _ => rfl

/-- **The simulation of a Clifford + `T` word at the level `l`** (Gottesman, Section 15.2.2,
Figure 15.2) by the kit `K`, with gates between neighbours on the square grid. -/
noncomputable def planeProtocol (gl : List (RGate κ)) (r l : ℕ) :
    KSpec (alph True fun _ => ()) (κ → F2) :=
  ((planeKitU K).towerF (planeWord gl r) l).untag

/-- **Every location of the simulation acts on one qubit or on two neighbours of the square grid**
(Gottesman, Section 15.2.2). -/
theorem planeProtocol_onGrid (gl : List (RGate κ)) (r l : ℕ) : (planeProtocol K gl r l).OnGrid := by
  obtain ⟨_, h⟩ := exists_placed_planeWord gl r
  obtain ⟨_, h'⟩ := h.towerF (planeKit_placed K True (fun _ => ()) (fun _ => ()) _) l
  exact h'.onGrid ar_le_two

/-- **The simulation runs in time steps with a wait location on every idle qubit** (Gottesman,
Definition 10.1). -/
theorem planeProtocol_inTimeSteps (gl : List (RGate κ)) (r l : ℕ) :
    (planeProtocol K gl r l).InTimeSteps :=
  KSpec.InTimeSteps.untag
    ((planeKit_inTimeSteps K True (fun _ => ()) (fun _ => ()) _).towerF
      (planeWord_inTimeSteps gl r) l)

/-- **The threshold theorem with gates between neighbours in two dimensions, Clifford + `T` words**
(Gottesman, Sections 15.2.2 and 15.2.3, Theorem 14.7 with Sections 13.3–13.5): for a kit tolerating
`t ≥ 1` faults and every rate `p` below the threshold of its routed table, for every word over `H`,
`T`, `T†` and `CNOT` and every `ε > 0` there are a number `r` of rounds of distillation and a level
from which on the simulation has an outcome distribution within `ε` of the measurement distribution
of the word on `|0…0⟩`. The noise is block-local CP noise on all locations, the wait locations
included. -/
theorem plane_threshold_cliffordT (ht : 1 ≤ t) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < (planeKitU K).univThreshold t (1 / 105)) (gl : List (RGate κ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r l₀ : ℕ, ∀ l, l₀ ≤ l → ∀ (I : Type) [Fintype I]
      (ν : AdvNoise (planeProtocol K gl r l).noisy I),
        (∀ L, ν.rate L ≤ p) → statDist ν.out (wordLaw gl) ≤ ε := by
  obtain ⟨h1, h2⟩ := (planeKitU K).lt_univThreshold ht hp0 hp
  obtain ⟨r, hr⟩ := exists_fragTol_planeWord gl ((planeKitU K).injRate_nonneg ht hp0 h1)
    (by linarith) (half_pos hε)
  obtain ⟨l₀, h⟩ := (planeKitU K).exists_level_statDist_le (planeKit_isFTF K True _ _ _)
    (planeKit_fragLocal K True _ _ _) ht hp0 h1 hr (half_pos hε)
  exact ⟨r, l₀, fun l hl I _ ν hν => (h l hl I ν hν).trans (add_halves ε).le⟩

/-- **The threshold theorem with gates between neighbours in two dimensions, circuits over a finite
gate set** (Gottesman, Theorems 10.4 and 14.7, Sections 15.1.1, 15.2.2 and 15.2.3): the statement of
`Kit.plane_threshold_cliffordT` for every finite family of unitary gates and every circuit `c` of
gates of the family.

**Scope restriction:** ideal circuits without intermediate measurements. With intermediate
measurements and classically controlled gates, for every stabilizer code with one logical qubit, the
statement is `StabKit.threshold_adversarial_twoLines_size_adaptive`. -/
theorem plane_threshold_gateSet (ht : 1 ≤ t) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < (planeKitU K).univThreshold t (1 / 105)) {G : Type} [Finite G] {η : G → Type}
    [∀ g, Fintype (η g)] [∀ g, DecidableEq (η g)] [∀ g, Nonempty (η g)]
    (U : ∀ g, Matrix.unitaryGroup (η g → F2) ℂ) (c : List (Σ g, η g ↪ κ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (gl : List (RGate κ)) (r l₀ : ℕ), ∀ l, l₀ ≤ l → ∀ (I : Type) [Fintype I]
      (ν : AdvNoise (planeProtocol K gl r l).noisy I),
        (∀ L, ν.rate L ≤ p) → statDist ν.out (gateSetLaw U c) ≤ ε := by
  obtain ⟨gl, hgl⟩ := exists_word_statDist_le U c hε
  obtain ⟨r, l₀, h⟩ := plane_threshold_cliffordT K ht hp0 hp gl (half_pos hε)
  exact ⟨gl, r, l₀, fun l hl I _ ν hν => hgl _ (h l hl I ν hν)⟩

end Kit

namespace StabKit

open Kit

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : StabCode ι} {t : ℕ}

/-- **A threshold with gates between neighbours in two dimensions for every stabilizer code with one
logical qubit** and distance at least `2 t + 1`, `t ≥ 1` (Gottesman, Sections 15.2.2 and 15.2.3,
Theorem 14.7): there is a rate `p₀ > 0` such that for all rates `p < p₀`, every finite family of
unitary gates, every circuit `c` of its gates and every `ε > 0` there are circuits which

* act on one qubit or on two neighbours of the square grid in every location,
* run in time steps with a wait location on every idle qubit, and
* have, under block-local CP noise of rate `p` on all locations, an outcome distribution within `ε`
  of the measurement distribution of `c` on `|0…0⟩`:

the simulations of a word, with enough rounds of distillation, at all high levels of the
concatenation of the code.

**Scope restriction:** ideal circuits without intermediate measurements; the grid has two
dimensions. The theorem on two parallel lines (Figure 15.3) is `StabKit.threshold_twoLines_gateSet`
of `FTQCLean.FT.Generic.Locality.TwoLines`; the protocol on one line is proved for the code
`[[25, 1, 5]]`. With intermediate measurements and classically controlled gates, on two lines and on
the square grid, the statement is `StabKit.threshold_adversarial_twoLines_size_adaptive`. -/
theorem exists_plane_threshold (hk : S.numLogical = 1) (hd : S.DistGE (2 * t + 1)) (ht : 1 ≤ t) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ p, 0 ≤ p → p < p₀ → ∀ {κ : Type} [Fintype κ] [DecidableEq κ] {G : Type}
      [Finite G] {η : G → Type} [∀ g, Fintype (η g)] [∀ g, DecidableEq (η g)]
      [∀ g, Nonempty (η g)] (U : ∀ g, Matrix.unitaryGroup (η g → F2) ℂ)
      (c : List (Σ g, η g ↪ κ)) {ε : ℝ}, 0 < ε → ∃ (gl : List (RGate κ)) (r l₀ : ℕ), ∀ l, l₀ ≤ l →
        (planeProtocol (stabKit hk hd) gl r l).OnGrid ∧
        (planeProtocol (stabKit hk hd) gl r l).InTimeSteps ∧
        ∀ (I : Type) [Fintype I] (ν : AdvNoise (planeProtocol (stabKit hk hd) gl r l).noisy I),
          (∀ L, ν.rate L ≤ p) → statDist ν.out (gateSetLaw U c) ≤ ε := by
  refine ⟨_, (planeKitU (stabKit hk hd)).univThreshold_pos ht (xD := 1 / 105) (by norm_num),
    fun p hp0 hp κ _ _ G _ η _ _ _ U c ε hε => ?_⟩
  obtain ⟨gl, r, l₀, h⟩ := plane_threshold_gateSet (stabKit hk hd) ht hp0 hp U c hε
  exact ⟨gl, r, l₀, fun l hl => ⟨planeProtocol_onGrid _ gl r l, planeProtocol_inTimeSteps _ gl r l,
    fun I _ ν hν => h l hl I ν hν⟩⟩

end StabKit

end HilbertMB
