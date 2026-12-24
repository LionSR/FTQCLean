/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.ParMeasure
import FTQCLean.FT.Universal.LinWord

/-!
# The threshold theorem with the size of the book

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 10.4 (threshold
theorem for the basic model of fault tolerance: an ideal circuit `C` of `T` locations, wait
locations included, is simulated to accuracy `ε` by `F^T_l(C)` with `O(T polylog (T / ε))`
locations), in the circuit model of Definition 10.1 (time steps, a wait location on every idle
qubit, measurements at any time, free and flawless classical computation controlling later
gates) with the noise of Definition 10.3; the proof of Section 14.7.2 with Section 15.5.1 for
the wait locations and Section 15.1.1 for other gates.

An ideal circuit in time steps over a finite family of classically controlled gates
(`LCircuit`) is deferred instruction by instruction (`ParMeasure`): every record slot becomes a
qubit, a measurement a `CNOT` into it, a controlled gate a gate controlled by those qubits. The
deferred circuit is a circuit in time steps over a finite gate set with the same steps and the
same footprints, so with the same number of locations; it is compiled into a Clifford + `T` word
in time steps (`LinWord`), whose fault-tolerant circuit (`LinBook`) has the size of the book.

## Main definitions

* `FProg.MInstr.foot`: the qubits and record slots of an instruction.
* `FProg.LCircuit`: an ideal circuit in time steps with measurements and controlled gates.
* `FProg.LCircuit.size`: its number of locations.

## Main statements

* `FProg.threshold_gateSet_lin`: Theorem 10.4 for circuits in time steps over a gate set.
* `FProg.threshold_lin`: Theorem 10.4 with the size of the book.
-/

open Finset

namespace HilbertMB

namespace MemTower

namespace FProg

open MagicRealize

/-! ### Composition of the size bounds -/

/-- **The size bound of a compiled circuit in time steps**: if a circuit of `T ≥ 1` locations is
replaced by a word in time steps of size `T' ≤ K₂ T log (2 + T / (ε / 2)) ^ 4`, a bound
`K₁ T' log (2 + T' / (ε / 2)) ^ a` is a bound `K T log (2 + T / ε) ^ (a + 4)`. -/
theorem polyBound_comp_exp (a : ℕ) {K₁ K₂ : ℝ} (h₁ : 0 ≤ K₁) (h₂ : 0 ≤ K₂) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (T T' : ℕ) {ε : ℝ}, 0 < T → 0 < ε →
      (T' : ℝ) ≤ polyBound K₂ 4 T (ε / 2) →
      polyBound K₁ a T' (ε / 2) ≤ polyBound K (a + 4) T ε := by
  set c : ℝ := 5 + 2 * Real.log (32 * (K₂ + 1)) with hc
  have hlc : 0 ≤ Real.log (32 * (K₂ + 1)) := Real.log_nonneg (by linarith)
  have hc0 : 0 ≤ c := by positivity
  refine ⟨K₁ * (16 * (K₂ + 1)) * c ^ a, by positivity, ?_⟩
  intro T T' ε hT hε hN
  unfold polyBound at hN ⊢
  have hn : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  set Λ := Real.log (2 + T / ε) with hΛ
  have hTε : 0 ≤ (T : ℝ) / ε := by positivity
  have hΛ2 : Real.log 2 ≤ Λ := Real.log_le_log (by norm_num) (by linarith)
  have hl2 := Real.log_two_gt_d9
  have hΛh : 1 / 2 ≤ Λ := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have hΛ4 : 1 ≤ 16 * Λ ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num) hΛh 4
    norm_num at this
    linarith
  have h1 : Real.log (2 + T / (ε / 2)) ≤ 2 * Λ := by
    have hle : 2 + T / (ε / 2) ≤ 2 * (2 + T / ε) := by
      have : (T : ℝ) / (ε / 2) = 2 * (T / ε) := by field_simp
      linarith
    calc _ ≤ Real.log (2 * (2 + T / ε)) := Real.log_le_log (by positivity) hle
      _ = Real.log 2 + Λ := Real.log_mul (by norm_num) (by positivity)
      _ ≤ 2 * Λ := by linarith
  have h1' : Real.log (2 + T / (ε / 2)) ^ 4 ≤ (2 * Λ) ^ 4 :=
    pow_le_pow_left₀ (Real.log_nonneg (by linarith [show 0 ≤ (T : ℝ) / (ε / 2) by positivity]))
      h1 4
  have hN' : (T' : ℝ) ≤ 16 * (K₂ + 1) * T * Λ ^ 4 := by
    have := mul_le_mul_of_nonneg_left h1' (show 0 ≤ K₂ * T by positivity)
    nlinarith [mul_nonneg hn (pow_pos hΛ0 4).le]
  have hB : 1 ≤ 16 * (K₂ + 1) * Λ ^ 4 := by nlinarith
  have h2 : 2 + T' / (ε / 2) ≤ 32 * (K₂ + 1) * Λ ^ 4 * (2 + T / ε) := by
    have e1 : (T' : ℝ) / (ε / 2) = 2 * (T' / ε) := by field_simp
    have e2 : (T' : ℝ) / ε ≤ 16 * (K₂ + 1) * Λ ^ 4 * (T / ε) := by
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right (by linarith) hε.le
    nlinarith
  have hpos : 0 < 2 + (T' : ℝ) / (ε / 2) := by positivity
  have h3 : Real.log (2 + T' / (ε / 2)) ≤ c * Λ := by
    have hlΛ := Real.log_le_sub_one_of_pos hΛ0
    calc _ ≤ Real.log (32 * (K₂ + 1) * Λ ^ 4 * (2 + T / ε)) := Real.log_le_log hpos h2
      _ = Real.log (32 * (K₂ + 1)) + 4 * Real.log Λ + Λ := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
          (by positivity), Real.log_pow]
        push_cast
        ring
      _ ≤ c * Λ := by nlinarith
  have hL0 : 0 ≤ Real.log (2 + T' / (ε / 2)) :=
    Real.log_nonneg (by linarith [show 0 ≤ (T' : ℝ) / (ε / 2) by positivity])
  have h4 : Real.log (2 + T' / (ε / 2)) ^ a ≤ (c * Λ) ^ a := pow_le_pow_left₀ hL0 h3 a
  calc K₁ * T' * Real.log (2 + T' / (ε / 2)) ^ a
      ≤ K₁ * (16 * (K₂ + 1) * T * Λ ^ 4) * (c * Λ) ^ a :=
        mul_le_mul (mul_le_mul_of_nonneg_left hN' h₁) h4 (pow_nonneg hL0 a) (by positivity)
    _ = _ := by rw [mul_pow, pow_add]; ring

/-- `FProg.polyBound_comp_exp` for the exponent `24` of the Steane tower with wait locations. -/
theorem polyBound_comp_lin {K₁ K₂ : ℝ} (h₁ : 0 ≤ K₁) (h₂ : 0 ≤ K₂) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (T T' : ℕ) {ε : ℝ}, 0 < T → 0 < ε →
      (T' : ℝ) ≤ polyBound K₂ 4 T (ε / 2) →
      polyBound K₁ 24 T' (ε / 2) ≤ polyBound K 28 T ε :=
  polyBound_comp_exp 24 h₁ h₂

/-! ### Circuits in time steps over a gate set -/

/-- **The threshold theorem with the size of the book for circuits in time steps over a finite
gate set** (Theorem 10.4 in the model of Definition 10.1, with Section 15.1.1). As
`threshold_cliffordT_lin`, for every circuit in time steps `c` of gates of a finite family
applied to `|0…0⟩` and followed by the measurement of every qubit, with at most
`K T log (2 + T / ε) ^ 28` locations, `T = sizeT gFoot c` the number of locations of `c`,
wait locations included.

**Scope restriction:** as `threshold_cliffordT_lin`, and ideal circuits without intermediate
measurements. -/
theorem threshold_gateSet_lin {G : Type} [Finite G] {κ : G → Type} [∀ g, Fintype (κ g)]
    [∀ g, DecidableEq (κ g)] [∀ g, Nonempty (κ g)]
    (U : ∀ g, Matrix.unitaryGroup (κ g → F2) ℂ) :
    ∃ K : ℝ, ∀ {p : ℝ}, 0 ≤ p → p < wThreshold →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (c : List (List (Σ g, κ g ↪ ι))),
        LayersDisj gFoot c → ∀ {ε : ℝ}, 0 < ε →
          ∃ (gl : List (RGate ι)) (σ : Fin gl.length → ℕ) (r l : ℕ),
            (ftL gl σ r l).spec.IsSched (ftL gl σ r l).time ∧
            (ftL gl σ r l).spec.IsFull (ftL gl σ r l).time ∧
            (∀ {I : Type} [Fintype I] (ν : AdvNoise (ftNoisyL gl σ r l) I),
              (∀ L, ν.rate L ≤ p) → statDist ν.out (gateSetLaw U c.flatten) ≤ ε) ∧
            (ftSizeL gl σ r l : ℝ) ≤ polyBound K 28 (sizeT gFoot c) ε := by
  obtain ⟨K₁, hK₁, h₁⟩ := threshold_cliffordT_lin
  obtain ⟨K₂, hK₂, h₂⟩ := exists_word_sched U
  obtain ⟨K, -, hK⟩ := polyBound_comp_lin hK₁ hK₂
  refine ⟨K, fun {p} hp0 hp ι _ _ _ c hc ε hε => ?_⟩
  obtain ⟨gl, σ, hσ, hlen, hgl⟩ := h₂ c hc (half_pos hε)
  obtain ⟨r, l, hS, hF, herr, hsize⟩ := h₁ hp0 hp gl σ hσ (half_pos hε)
  have hT : 0 < sizeT gFoot c := by
    have := Fintype.card_pos (α := ι)
    unfold sizeT
    omega
  refine ⟨gl, σ, r, l, hS, hF, fun ν hν => ?_, hsize.trans (hK _ _ hT hε hlen)⟩
  have h := (statDist_triangle ν.out (wordLaw gl) (gateSetLaw U c.flatten)).trans
    (add_le_add (herr ν hν) hgl)
  linarith

/-! ### Circuits in time steps with measurements and controlled gates -/

section Meas

variable {G : Type} {κ lam : G → Type} [∀ g, Fintype (κ g)] [∀ g, Fintype (lam g)]
  {ι R : Type} [DecidableEq ι] [DecidableEq R]

/-- **The qubits and record slots of an instruction**: those of a gate and of its controls; the
measured qubit and the written slot. -/
def MInstr.foot : MInstr κ lam ι R → Finset (ι ⊕ R)
  | .gate _ e s => (univ.map e).disjSum (univ.map s)
  | .meas q s => {.inl q, .inr s}

/-- **An ideal circuit in time steps with intermediate measurements and classically controlled
gates** (Definition 10.1, items 1 to 5): the instructions of every step; the instructions of one
step act on disjoint qubits and record slots, and every record slot is written at most once. -/
structure LCircuit (κ lam : G → Type) [∀ g, Fintype (κ g)] [∀ g, Fintype (lam g)] (ι R : Type)
    [DecidableEq ι] [DecidableEq R] where
  /-- The instructions of every step. -/
  layers : List (List (MInstr κ lam ι R))
  /-- Every record slot is written at most once. -/
  nodup : (layers.flatten.filterMap MInstr.slot).Nodup
  /-- The instructions of one step act on disjoint qubits and record slots. -/
  disj : LayersDisj MInstr.foot layers

/-- The instructions of a circuit in time steps, one after the other. -/
def LCircuit.toM (c : LCircuit κ lam ι R) : MCircuit κ lam ι R :=
  ⟨c.layers.flatten, c.nodup⟩

/-- **The number of locations of an ideal circuit in time steps**: its instructions, the
preparation and the final measurement of every qubit and record slot, and the wait locations of
every qubit and record slot between two steps using it. -/
def LCircuit.size [Fintype ι] [Fintype R] (c : LCircuit κ lam ι R) : ℕ :=
  sizeT MInstr.foot c.layers

/-- **The deferred instruction acts on the footprint of the instruction.** -/
theorem gFoot_defer (a : MInstr κ lam ι R) : gFoot (defer a) = a.foot := by
  cases a with
  | gate g e s =>
    change (univ : Finset (κ g ⊕ lam g)).map (e.sumMap s) = _
    ext (i | r) <;> simp [MInstr.foot]
  | meas q s =>
    change (univ : Finset (Unit ⊕ Unit)).map ((unitEmb q).sumMap (unitEmb s)) = _
    ext (i | r) <;> simp [MInstr.foot, eq_comm]

/-- **Relabelling the instructions keeps the number of locations.** -/
theorem sizeT_map {α β V : Type} [Fintype V] [DecidableEq V] (f : α → β) (foot : β → Finset V)
    (c : List (List α)) : sizeT foot (c.map (List.map f)) = sizeT (foot ∘ f) c := by
  have hs : ∀ q, stepsOn foot (c.map (List.map f)) q = stepsOn (foot ∘ f) c q := fun q => by
    ext t
    have hg : (c.map (List.map f)).getD t [] = (c.getD t []).map f := by
      rw [← List.getD_map c [] (List.map f), List.map_nil]
    simp only [stepsOn, Finset.mem_filter, Finset.mem_range, List.length_map, hg]
    simp
  simp only [sizeT, waitsOn, hs, List.length_map, ← List.map_flatten]

/-- **Relabelling the instructions keeps the steps disjoint.** -/
theorem layersDisj_map {α β V : Type} (f : α → β) (foot : β → Finset V) (c : List (List α)) :
    LayersDisj foot (c.map (List.map f)) ↔ LayersDisj (foot ∘ f) c := by
  simp [LayersDisj, List.pairwise_map]

end Meas

/-- **The threshold theorem for the basic model of fault tolerance, with the size of the book**
(Gottesman, Theorem 10.4), in the circuit model of Definition 10.1: time steps, a noisy wait
location on every idle qubit, measurements at any time, free and flawless classical
computation controlling later gates, and one error rate for preparations, gates, wait locations
and measurements (Definition 10.3).

For a finite family of gates `V g b`, the gate `g` acting on at least one qubit and chosen by
the bits `b` of finitely many records, there is a constant `K` such that for every rate `p`
below the threshold `p_T = 1 / (2 C(1363, 2) · 1836 ^ 2)`, every ideal circuit in time steps `c`
of the family on a nonempty register `ι` with record slots `R` (gates controlled by records,
measurements of qubits into records, started on `|0…0⟩`, every qubit measured at the end) and
every `ε > 0`, there are a Clifford + `T` word `gl` on `ι ⊕ R` with time steps `σ`, a number `r`
of distillation rounds and a level `l` such that the fault-tolerant circuit `ftL gl σ r l`

* is a circuit in time steps in which every qubit carries a location at every step between
  two of its locations, a wait location when nothing else acts on it;
* under every adversarial noise of rate at most `p` at every location, wait locations
  included, with block-local CP faults, started in an arbitrary state of its qubits, gives an
  outcome distribution within `ε` of the outcome law of `c` (final measurement and records);
* has at most `K T log (2 + T / ε) ^ 28` locations, wait locations included, where
  `T = c.size` is the number of locations of `c`, wait locations included.

**Scope restriction:**

* the protocols are those of the concatenated Steane code with `t = 1` and distilled magic
  states, indexed by the two numbers `r` and `l` (the book indexes its family by one);
* the faults are block-local CP maps that see the gate selected by the controller; the
  classical memory and control are noiseless, as in Definition 10.1 (item 5);
* the records are deferred: a record slot counts in `T` as a qubit, from the step that writes
  it to the last step that reads it, with wait locations in between, and the instructions of
  one step use distinct record slots; in the book classical records are free;
* a qubit carries no wait location before its first location or after its last one;
* the classical control of a gate reads a bounded number of records through the finite
  family `V`, and every record slot is written at most once. -/
theorem threshold_lin {G : Type} [Finite G] {κ lam : G → Type} [∀ g, Fintype (κ g)]
    [∀ g, DecidableEq (κ g)] [∀ g, Nonempty (κ g)] [∀ g, Fintype (lam g)]
    (V : ∀ g, (lam g → F2) → Matrix.unitaryGroup (κ g → F2) ℂ) :
    ∃ K : ℝ, ∀ {p : ℝ}, 0 ≤ p → p < wThreshold →
      ∀ {ι R : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype R] [DecidableEq R]
        (c : LCircuit κ lam ι R) {ε : ℝ}, 0 < ε →
          ∃ (gl : List (RGate (ι ⊕ R))) (σ : Fin gl.length → ℕ) (r l : ℕ),
            (ftL gl σ r l).spec.IsSched (ftL gl σ r l).time ∧
            (ftL gl σ r l).spec.IsFull (ftL gl σ r l).time ∧
            (∀ {I : Type} [Fintype I] (ν : AdvNoise (ftNoisyL gl σ r l) I),
              (∀ L, ν.rate L ≤ p) → statDist ν.out (mLaw V c.toM.instrs) ≤ ε) ∧
            (ftSizeL gl σ r l : ℝ) ≤ polyBound K 28 c.size ε := by
  classical
  obtain ⟨K, hK⟩ := threshold_gateSet_lin (deferU V)
  refine ⟨K, fun {p} hp0 hp ι R _ _ _ _ _ c ε hε => ?_⟩
  have hf : (MInstr.foot : MInstr κ lam ι R → Finset (ι ⊕ R)) = gFoot ∘ defer :=
    funext fun a => (gFoot_defer a).symm
  have hc : LayersDisj gFoot (c.layers.map (List.map defer)) :=
    (layersDisj_map defer gFoot c.layers).mpr (hf ▸ c.disj)
  obtain ⟨gl, σ, r, l, hS, hF, herr, hsize⟩ := hK hp0 hp _ hc hε
  refine ⟨gl, σ, r, l, hS, hF, fun ν hν => ?_, ?_⟩
  · rw [mLaw_eq_gateSetLaw, LCircuit.toM, List.map_flatten]
    exact herr ν hν
  · rwa [sizeT_map, ← hf] at hsize

end FProg

end MemTower

end HilbertMB
