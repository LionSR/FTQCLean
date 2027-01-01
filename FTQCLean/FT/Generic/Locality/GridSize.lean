/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Locality.PlaneThreshold
import FTQCLean.FT.Generic.Locality.Reuse
import FTQCLean.FT.NearestNeighbor.TwoLines.ParallelBook

/-!
# Local fault tolerance on the square grid with any stabilizer code: the size bound

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Section 15.2.2 with Proposition 15.3 and Theorem 10.4. The ideal circuit is first converted to
gates between neighbours, with ancillas that are used again for every gate (`CRec.cellBase`), and
this circuit is encoded in the levels of the concatenation of a code whose gadgets act on
neighbours of the square grid (`Kit.planeKitU`). The size of the gadgets does not depend on the
circuit, so the number of locations is `O(T' polylog (T' / ε))`, where `T'` is the number of
locations of the circuit on a line: `(h + 1) ^ 2 T` for a circuit of `T` locations with gates at
distance at most `h`, and `n ^ 3 T` for an arbitrary circuit on `n` qubits, the factor `n ^ 3` of
Proposition 15.3. The ideal circuits are the adaptive circuits in time steps of `CRec.ACircuit`:
unitary gates chosen by the records of the earlier measurements, and `Z` measurements at any step.

A site of the grid holds one system in use at a time (`Kit.KSpec.OnGridInTime`). In
`StabKit.exists_plane_threshold` every system has a site of its own for the whole circuit, and the
number of locations is not bounded there.

## Main definitions

* `Kit.gridWord`: the program of a local adaptive word on two rows of the grid, with a new system
  for every use of a qubit.
* `Kit.gridProtocol`: the level `l` of its simulation by a kit on the grid.
* `Kit.gridCircuit`: the simulation of an ideal adaptive circuit local on a line.

## Main statements

* `Kit.gridProtocol_onGridInTime`: the simulation acts on neighbours of the square grid and runs in
  time steps.
* `Kit.threshold_grid_aword`: the threshold theorem with the size bound for local adaptive words.
* `StabKit.threshold_grid_adaptive`: **the threshold theorem on the square grid with the size bound
  for every stabilizer code**, for circuits local on a line.
* `StabKit.threshold_grid_adaptive_general`: **the same for arbitrary ideal circuits**, with the
  factor `n ^ 3` of Proposition 15.3.
-/

open Finset

namespace HilbertMB

open HilbertStrip KitMeas MemEC MemTower FProg CSSTower MTower MInj DistillTower MagicRealize CDist
  CRec SteaneKit

/-! ### The program of a word -/

namespace MemTower

/-- The input `|0…0⟩` with the lane qubits in `|0⟩` is `|0…0⟩`. -/
theorem lInput_single {Q : Type} [Fintype Q] {R : ℕ} :
    lInput (R := R) (Pi.single (0 : Q → F2) (1 : ℂ)) = Pi.single (0 : LQ Q R → F2) (1 : ℂ) := by
  funext x
  unfold lInput
  by_cases hx : x = 0
  · subst hx
    rw [Pi.single_eq_same]
    exact (ite_eq_left fun _ _ => rfl).trans (Pi.single_eq_same (M := fun _ : Q → F2 => ℂ) 0 1)
  · rw [Pi.single_eq_of_ne hx]
    split_ifs with h
    · refine Pi.single_eq_of_ne (fun h0 => hx (funext fun y => ?_)) _
      obtain ⟨q, _ | l⟩ := y
      · exact congrFun h0 q
      · exact h q l
    · rfl

/-- **The magic states of a program are prepared before any other location on their qubits.** -/
theorem FProg.injFirst_prog {Out : Type} (B : FCircuit Out) (J : Finset B.C.Q) :
    (prog B J).InjFirst := by
  intro i j q hij hi hj hI
  obtain ⟨q', -, h⟩ := (isInj_kindOfList_progKs_iff B J j).1 hI
  have hq : q = Sum.inl q' := mem_singleton.1 ((blk_prog_resetLoc B J h).le hj)
  have hl : i.val < (univ : Finset (UQ B)).toList.length := by
    rw [Finset.length_toList, Finset.card_univ]
    exact (show i.val < j.val from hij).trans (h ▸ resetLoc_lt _)
  have hi2 := (resetLoc_getElem hl).symm
  have hq' := mem_singleton.1 ((blk_prog_resetLoc B J hi2).le hi)
  rw [← hq', hq, ← h] at hi2
  exact absurd hi2 (ne_of_lt hij)

end MemTower

namespace Kit

section Word

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [DecidableEq R] {k b : ℕ}
  (g : Fin k → ALetter ι R) {Out : Type} (rd : (ι → F2) → (R → F2) → Out)
  (c : ι → ℕ) (idx : ι → Fin b) (h : ℕ) (σ : Fin k → ℕ) (r : ℕ)

/-- **The program of a local adaptive word on two rows of the grid** (Gottesman, Section 15.2.2),
with `r` rounds of distillation: the circuit `CRec.cellBase` over the qubit alphabet, with a new
system for every use of a qubit and with directions as labels. -/
noncomputable def gridWord : KSpec ((alph True fun _ => ()).tag (Fin 4)) Out :=
  reuse (cellBase g rd c idx h σ r)

variable {g c idx h σ}

/-- **The program is placed in time**: a site holds one system in use at a time. -/
theorem gridWord_placedInTime (hσ : AWSched g σ) (hc : Function.Injective fun j => (c j, idx j))
    (hloc : WordLocal c h (sh g) σ) :
    ∃ site, (gridWord g rd c idx h σ r).PlacedInTime (dirBs (alph True fun _ => ())) site :=
  reuse_placedInTime (QSpec.isSched_lineBase (isSched_lineTime rd r hσ) _ _)
    (QSpec.isFull_lineBase (isSched_lineTime rd r hσ) _ _)
    ((injFirst_prog _ _ : (auProg g rd r).InjFirst).lineBase _ _ _)
    (onLine_auProg rd r hσ hc hloc).placed_lineBase

/-- **The size of the program** is linear in the size of the word. -/
theorem gridWord_card_le [Nonempty ι] (hσ : AWSched g σ) (hb : 0 < b) :
    (gridWord g rd c idx h σ r).n + 2 ≤ lineB * (15 ^ r) ^ 7 * lineV g σ b h := by
  have hS := isSched_lineTime (c := c) (idx := idx) rd r hσ
  have h2 := QSpec.lineBase_card_le hS (lineCol g rd c idx σ r) (laneH b h r)
    (wn_lineTime_le rd r hσ) ((card_AWQ_le g rd r).trans
      ((Nat.le_add_right _ 2).trans ((Nat.le_add_right _ _).trans
        (add_span_lineTime_le (c := c) (idx := idx) rd r hσ))))
  exact (Nat.le_of_add_right_le h2).trans (lineBase_le g σ hb h r)

variable [Fintype Out] [DecidableEq Out] [Fintype R]

/-- **The program tolerates faults of the preparations of the raw magic states** (Gottesman,
Sections 13.3–13.5) up to the error of the distillation. -/
theorem gridWord_fragTol [Nonempty ι] (hg : SlotsInj g) (hσ : AWSched g σ) {x : ℝ} (hx : 0 ≤ x) :
    (gridWord g rd c idx h σ r).FragTol (fun σ => isInj σ.1) x (distErr k x r) (awLaw g rd) := by
  have hS := isSched_lineTime (c := c) (idx := idx) rd r hσ
  refine reuse_fragTol lInput_single (fun _ _ => rfl) fun I _ ν hν => ?_
  refine (statDist_prog_of_profileReduces (accirc g rd) (amag g rd) r (plain_awCirc g rd r)
    (adaptLaw_accirc g hg rd) (card_TIdx_le (sh g))
    (fun hx => QSpec.profileReduces_lineBase hS (lineCol g rd c idx σ r) (laneH b h r)
      (wlen_lineTime_le rd r hσ) I hx) le_rfl hx le_rfl ν hν).trans_eq ?_
  rw [mul_zero, zero_add]
  rfl

end Word

/-! ### The simulation by a kit on the grid -/

section Protocol

variable {t : ℕ} (K : MeasKit t) [Nonempty K.A] {ι R : Type} [Fintype ι] [DecidableEq ι]
  [DecidableEq R] {k b : ℕ} (g : Fin k → ALetter ι R) {Out : Type}
  (rd : (ι → F2) → (R → F2) → Out) (c : ι → ℕ) (idx : ι → Fin b) (h : ℕ) (σ : Fin k → ℕ)

/-- **The simulation of a local adaptive word at the level `l`** (Gottesman, Section 15.2.2,
Figure 15.2) by the kit `K`, with gates between neighbours on the square grid and `r` rounds of
distillation. -/
noncomputable def gridProtocol (r l : ℕ) : KSpec (alph True fun _ => ()) Out :=
  ((planeKitU K).towerF (gridWord g rd c idx h σ r) l).untag

variable {g c idx h σ}

/-- **The simulation acts on neighbours of the square grid and runs in time steps** (Gottesman,
Definition 10.1, Section 15.2.2): a site holds one system in use at a time, and every idle system in
use has a wait location. -/
theorem gridProtocol_onGridInTime (hσ : AWSched g σ)
    (hc : Function.Injective fun j => (c j, idx j)) (hloc : WordLocal c h (sh g) σ) (r l : ℕ) :
    (gridProtocol K g rd c idx h σ r l).OnGridInTime := by
  obtain ⟨_, h1⟩ := gridWord_placedInTime rd r hσ hc hloc
  obtain ⟨_, h2⟩ := h1.towerF (planeKit_placed K True (fun _ => ()) (fun _ => ()) _)
    (planeKit_inTimeSteps K True (fun _ => ()) (fun _ => ()) _) l
  exact h2.onGridInTime ar_le_two

end Protocol

/-- **The threshold theorem on the square grid with the size `V polylog (V / ε)`, adaptive words**
(Gottesman, Section 15.2.2 with Theorems 10.4 and 14.7): for a kit tolerating `t ≥ 1` faults and a
rate `p` below the threshold of its routed table there are a constant `B` and an exponent `a` such
that every adaptive word `g` in time steps `σ` whose qubits sit in cells of at most `b` qubits on a
line, whose `CNOT`s span at most `h` cells and, in one step, do not cross (`CRec.WordLocal`), and
every `ε > 0` have a simulation with gates between neighbours whose outcome distribution is within
`ε` of the outcome law of the word and which has at most `B V log (2 + V / ε) ^ a` locations,
`V = b ^ 3 (h + 1) ^ 2 W`, `W` the number of locations of the word. -/
theorem threshold_grid_aword {t : ℕ} (K : MeasKit t) [Nonempty K.A] (ht : 1 ≤ t) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p < (planeKitU K).univThreshold t (1 / 105)) :
    ∃ (B : ℝ) (a : ℕ), 0 ≤ B ∧ ∀ {ι R Out : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
      [Fintype R] [DecidableEq R] [Fintype Out] [DecidableEq Out] {k : ℕ} (g : Fin k → ALetter ι R)
      (rd : (ι → F2) → (R → F2) → Out) (σ : Fin k → ℕ), SlotsInj g → AWSched g σ →
      ∀ {b h : ℕ} (c : ι → ℕ) (idx : ι → Fin b), (Function.Injective fun j => (c j, idx j)) →
      WordLocal c h (sh g) σ → ∀ {ε : ℝ}, 0 < ε → ∃ r l : ℕ,
        (gridProtocol K g rd c idx h σ r l).OnGridInTime ∧
        (∀ (I : Type) [Fintype I] (ν : AdvNoise (gridProtocol K g rd c idx h σ r l).noisy I),
          (∀ L, ν.rate L ≤ p) → statDist ν.out (awLaw g rd) ≤ ε) ∧
        (((gridProtocol K g rd c idx h σ r l).n + 2 : ℕ) : ℝ) ≤
          polyBound B a (b ^ 3 * (h + 1) ^ 2 * awsize g σ) ε := by
  obtain ⟨h1, h2⟩ := (planeKitU K).lt_univThreshold ht hp0 hp
  have hx0 := (planeKitU K).injRate_nonneg ht hp0 h1
  obtain ⟨B₁, hB₁, hr⟩ := exists_rounds_distErr_le hx0 (by linarith)
  obtain ⟨B₂, a₂, hB₂, hl⟩ := (planeKitU K).exists_level_statDist_le_and_card_le_polyBound
    (planeKit_isFTF K True _ _ _) (planeKit_fragLocal K True _ _ _) ht hp0 h1
  have hB₃ : (0 : ℝ) ≤ lineB * B₁ ^ 7 := by positivity
  obtain ⟨B, hB, hcomp⟩ := polyBound_comp_pow a₂ 28 hB₂ hB₃
  refine ⟨B, a₂ + 28, hB, ?_⟩
  intro ι R Out _ _ _ _ _ _ _ k g rd σ hg hσ b h c idx hc hloc ε hε
  have hb : 0 < b := (Nat.zero_le _).trans_lt (idx (Classical.arbitrary ι)).isLt
  have hm := Fintype.card_pos (α := ι)
  have hW : k + 1 ≤ lineV g σ b h := by
    have h1 : k + 1 ≤ awsize g σ := by unfold awsize; omega
    exact h1.trans (Nat.le_mul_of_pos_left _ (by positivity))
  obtain ⟨r, hr1, hr2⟩ := hr ((Nat.le_succ k).trans hW) ((Nat.succ_pos k).trans_le hW)
    (half_pos hε)
  obtain ⟨l, hl1, hl2⟩ := hl (gridWord g rd c idx h σ r) (gridWord_fragTol rd r hg hσ hx0)
    (half_pos hε)
  refine ⟨r, l, gridProtocol_onGridInTime K rd hσ hc hloc r l, fun I _ ν hν => ?_,
    hl2.trans (hcomp (lineV g σ b h) _ hε ?_)⟩
  · rcases le_total ε 1 with hε1 | hε1
    · exact (hl1 I ν hν).trans ((add_le_add le_rfl (hr1 (by linarith))).trans (add_halves ε).le)
    · exact (statDist_le_one ν.isProbDist_out (isProbDist_awLaw g rd hg)).trans hε1
  · unfold polyBound
    calc (((gridWord g rd c idx h σ r).n + 2 : ℕ) : ℝ)
        ≤ ((lineB * (15 ^ r) ^ 7 * lineV g σ b h : ℕ) : ℝ) :=
          Nat.cast_le.2 (gridWord_card_le rd r hσ hb)
      _ = lineB * ((15 : ℝ) ^ r) ^ 7 * lineV g σ b h := by push_cast; ring
      _ ≤ lineB * (B₁ * Real.log (2 + lineV g σ b h / (ε / 2)) ^ 4) ^ 7 * lineV g σ b h := by
          gcongr
      _ = _ := by ring

/-! ### Ideal circuits -/

section Circuit

variable {Kd : Type} [Fintype Kd] [DecidableEq Kd] {κ A : Kd → Type} [∀ k, Fintype (κ k)]
  [∀ k, Nonempty (κ k)] [∀ k, DecidableEq (κ k)] [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)]

/-- **The simulation of an ideal adaptive circuit on a line** (Gottesman, Section 15.2.2), its
qubits at the places `pos`, with gates between neighbours of the square grid: that of its compiled
word, `w` the words of the controlled unitaries, `r` the number of rounds of distillation and `l`
the level. -/
noncomputable abbrev gridCircuit {t : ℕ} (K : MeasKit t) [Nonempty K.A] {ι R : Type} [Fintype ι]
    [DecidableEq ι] [DecidableEq R] (c : CRec.ACircuit κ A ι R)
    (w : ∀ k, List (RGate (κ k ⊕ A k))) (pos : ι → ℕ) (h r l : ℕ) :
    KSpec (alph True fun _ => ()) (ι ⊕ R → F2) :=
  gridProtocol K (cword c w).get cRd (pos ∘ cqBase) (cqIdx (A := A)) h (csched c w) r l

/-- **The threshold theorem on the square grid with the size bound for circuits local on a line**
(Gottesman, Section 15.2.2 with Theorems 10.4 and 14.7), for a kit tolerating `t ≥ 1` faults. See
`StabKit.threshold_grid_adaptive`. -/
theorem threshold_grid_adaptive {t : ℕ} (K : MeasKit t) [Nonempty K.A] (ht : 1 ≤ t)
    (V : ∀ k, A k → Matrix.unitaryGroup (κ k → F2) ℂ) :
    ∃ ws : ℕ → ∀ k, List (RGate (κ k ⊕ A k)), ∀ {p : ℝ}, 0 ≤ p →
      p < (planeKitU K).univThreshold t (1 / 105) →
    ∃ (B : ℝ) (a : ℕ), 0 ≤ B ∧ ∀ {ι R : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype R]
      [DecidableEq R] (c : CRec.ACircuit κ A ι R) {pos : ι → ℕ}, Function.Injective pos →
      ∀ {h : ℕ}, c.LineLocal pos h → ∀ {ε : ℝ}, 0 < ε →
        ∃ n r l : ℕ,
          (gridCircuit K c (ws n) pos h r l).OnGridInTime ∧
          (∀ (I : Type) [Fintype I] (ν : AdvNoise (gridCircuit K c (ws n) pos h r l).noisy I),
            (∀ L, ν.rate L ≤ p) → statDist ν.out (aLaw V c) ≤ ε) ∧
          (((gridCircuit K c (ws n) pos h r l).n + 2 : ℕ) : ℝ) ≤
            polyBound B a ((h + 1) ^ 2 * c.size) ε := by
  obtain ⟨B₂, ws, hB₂, h₂⟩ := exists_cword_family_polyBound V
  refine ⟨ws, fun {p} hp0 hp => ?_⟩
  obtain ⟨B₁, a₁, hB₁, h₁⟩ := threshold_grid_aword K ht hp0 hp
  have hB₃ : (0 : ℝ) ≤ (cqB A : ℝ) ^ 3 * B₂ := by positivity
  obtain ⟨B, hB, hcomp⟩ := polyBound_comp_pow a₁ 4 hB₁ hB₃
  refine ⟨B, a₁ + 4, hB, fun {ι R} _ _ _ _ _ c pos hpos h hc ε hε => ?_⟩
  obtain ⟨n, hsz, hw⟩ := h₂ c hε
  obtain ⟨r, l, hG, herr, hsize⟩ := h₁ (cword c (ws n)).get cRd (csched c (ws n))
    (slotsInj_cword c (ws n)) (awSched_csched c (ws n)) (pos ∘ cqBase) cqIdx
    (cqBase_cqIdx_injective hpos) (wordLocal_cword c (ws n) hc) (half_pos hε)
  refine ⟨n, r, l, hG, fun I _ ν hν => ?_, hsize.trans (hcomp ((h + 1) ^ 2 * c.size) _ hε
    (cword_size_le_polyBound c (ws n) h hB₂ (half_pos hε) hsz))⟩
  rcases le_or_gt ε 1 with hε1 | hε1
  · exact (statDist_triangle ν.out (awLaw (cword c (ws n)).get cRd) (aLaw V c)).trans
      ((add_le_add (herr I ν hν) (hw hε1)).trans (add_halves ε).le)
  · exact (statDist_le_one ν.isProbDist_out (isProbDist_aLaw V c)).trans hε1.le

end Circuit

end Kit

namespace StabKit

open Kit

variable {ι₀ : Type} [Fintype ι₀] [DecidableEq ι₀] {S : StabCode ι₀} {t : ℕ}

/-- **The threshold theorem on the square grid with the size bound, for every stabilizer code with
one logical qubit** and distance at least `2 t + 1`, `t ≥ 1`, and circuits local on a line
(Gottesman, Section 15.2.2 with Theorems 10.4 and 14.7): there is a rate `p₀ > 0`, which depends on
the code only, with the following property. Fix a finite set of gate kinds, the kind `k` a family of
unitaries `V k a` on `κ k` qubits indexed by a finite type `A k`. For every rate `p < p₀` there are
a constant `B` and an exponent `a` such that for every ideal adaptive circuit `c` in time steps of
`T` locations whose qubits are on a line, with gates on qubits at most `h` places apart and the
gates of one step on several qubits next to each other (`CRec.ACircuit.LineLocal`), and every
`ε > 0` there is a circuit, a level of the concatenation of the code on a circuit with gates between
neighbours, which

* acts on one qubit or on two neighbours of the square grid in every location, and runs in time
  steps, a site holding one physical qubit in use at a time and every qubit in use having a wait
  location in every step without another location (`Kit.KSpec.OnGridInTime`);
* has, under block-local CP noise of rate at most `p` at every location, wait locations included, an
  outcome distribution, final measurements and records, within `ε` of the circuit's;
* has at most `B T' log (2 + T' / ε) ^ a` locations, `T' = (h + 1) ^ 2 T`.

The gadgets are those of `Kit.planeKitU`, whose size depends on the code only: the size of the
fault-tolerant circuit does not blow up because the circuit is converted to gates between neighbours
before it is encoded. Gates may depend on the outcomes of earlier measurements.

The words `ws n` of the controlled unitaries are fixed with the code and the gate kinds, before the
rate, the circuit and `ε` (`CRec.exists_cword_family_polyBound`).

**Scope restriction** (relative to Section 15.2.2 and Definition 10.1): the ideal circuits are those
of `CRec.threshold_adaptive_layout`. A system of the fault-tolerant circuit is a physical qubit in
one use, from the preparation of a block of the code to its last location; every such use starts
free of errors, in the encoded state `|0⟩`, until the first location on it, as the blocks of
`StabKit.threshold_stabCode_instrument` do, also when it is at a site that another block has used
before. Theorem 10.4 on the square grid without this restriction, with no qubit supplied without
errors, is `StabKit.threshold_adversarial_twoLines_size_adaptive`. -/
theorem threshold_grid_adaptive (hk : S.numLogical = 1) (hd : S.DistGE (2 * t + 1)) (ht : 1 ≤ t) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ {Kd : Type} [Fintype Kd] [DecidableEq Kd]
      {κ A : Kd → Type} [∀ k, Fintype (κ k)] [∀ k, Nonempty (κ k)] [∀ k, DecidableEq (κ k)]
      [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)]
      (V : ∀ k, A k → Matrix.unitaryGroup (κ k → F2) ℂ),
      ∃ ws : ℕ → ∀ k, List (RGate (κ k ⊕ A k)), ∀ {p : ℝ}, 0 ≤ p → p < p₀ →
      ∃ (B : ℝ) (a : ℕ), 0 ≤ B ∧ ∀ {ι R : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
        [Fintype R] [DecidableEq R] (c : CRec.ACircuit κ A ι R) {pos : ι → ℕ},
        Function.Injective pos → ∀ {h : ℕ}, c.LineLocal pos h → ∀ {ε : ℝ}, 0 < ε →
          ∃ n r l : ℕ,
            (gridCircuit (stabKit hk hd) c (ws n) pos h r l).OnGridInTime ∧
            (∀ (I : Type) [Fintype I]
              (ν : AdvNoise (gridCircuit (stabKit hk hd) c (ws n) pos h r l).noisy I),
              (∀ L, ν.rate L ≤ p) → statDist ν.out (aLaw V c) ≤ ε) ∧
            (((gridCircuit (stabKit hk hd) c (ws n) pos h r l).n + 2 : ℕ) : ℝ) ≤
              polyBound B a ((h + 1) ^ 2 * c.size) ε :=
  ⟨_, (planeKitU (stabKit hk hd)).univThreshold_pos ht (xD := 1 / 105) (by norm_num),
    fun V => Kit.threshold_grid_adaptive (stabKit hk hd) ht V⟩

/-- **The threshold theorem on the square grid with the size bound, for every stabilizer code with
one logical qubit and arbitrary ideal circuits** (Gottesman, Section 15.2.2 with Proposition 15.3
and Theorem 10.4): as `StabKit.threshold_grid_adaptive`, for every ideal adaptive circuit of `T`
locations on `n ≥ 1` qubits, its gates on any qubits, run one instruction at a time. The
fault-tolerant circuit has at most `B T' log (2 + T' / ε) ^ a` locations, `T' = n ^ 3 T`: the size
`O(n ^ 3 T)` of Proposition 15.3 with the overhead of Theorem 10.4.

A stabilizer code with several logical qubits contains one with one logical qubit and at least the
same distance (`StabKit.exists_subcode_one`).

**Scope restriction:** that of `StabKit.threshold_grid_adaptive`. -/
theorem threshold_grid_adaptive_general (hk : S.numLogical = 1) (hd : S.DistGE (2 * t + 1))
    (ht : 1 ≤ t) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ {Kd : Type} [Fintype Kd] [DecidableEq Kd]
      {κ A : Kd → Type} [∀ k, Fintype (κ k)] [∀ k, Nonempty (κ k)] [∀ k, DecidableEq (κ k)]
      [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)]
      (V : ∀ k, A k → Matrix.unitaryGroup (κ k → F2) ℂ),
      ∃ ws : ℕ → ∀ k, List (RGate (κ k ⊕ A k)), ∀ {p : ℝ}, 0 ≤ p → p < p₀ →
      ∃ (B : ℝ) (a : ℕ), 0 ≤ B ∧ ∀ {ι R : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
        [Fintype R] [DecidableEq R] (c : CRec.ACircuit κ A ι R) {ε : ℝ}, 0 < ε →
          ∃ n r l : ℕ,
            (gridCircuit (stabKit hk hd) c.serial (ws n) (Fintype.index (α := ι))
                (Fintype.card ι - 1) r
              l).OnGridInTime ∧
            (∀ (I : Type) [Fintype I] (ν : AdvNoise (gridCircuit (stabKit hk hd) c.serial (ws n)
                (Fintype.index (α := ι)) (Fintype.card ι - 1) r l).noisy I),
              (∀ L, ν.rate L ≤ p) → statDist ν.out (aLaw V c) ≤ ε) ∧
            (((gridCircuit (stabKit hk hd) c.serial (ws n) (Fintype.index (α := ι))
                (Fintype.card ι - 1) r
                l).n + 2 : ℕ) : ℝ) ≤ polyBound B a (Fintype.card ι ^ 3 * c.size) ε := by
  obtain ⟨p₀, hp₀, H⟩ := threshold_grid_adaptive hk hd ht
  refine ⟨p₀, hp₀, fun V => ?_⟩
  obtain ⟨ws, H⟩ := H V
  refine ⟨ws, fun {p} hp0 hp => ?_⟩
  obtain ⟨B, a, hB, h⟩ := H hp0 hp
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨B * 2 * (1 + 2 * Real.log 2) ^ a, a, by positivity, fun {ι R} _ _ _ _ _ c ε hε => ?_⟩
  obtain ⟨n, r, l, hG, herr, hs⟩ := h c.serial (Fintype.index_injective) c.lineLocal_serial hε
  refine ⟨n, r, l, hG, fun I _ ν hν => aLaw_serial V c ▸ herr I ν hν, hs.trans ?_⟩
  exact polyBound_le_of_le_mul _ hB (by norm_num) (by exact_mod_cast c.size_serial_le) hε

end StabKit

end HilbertMB
