/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.NearestNeighbor.Routed.Hamiltonian
import FTQCLean.FT.NearestNeighbor.SafeSwap.ParallelTower
import FTQCLean.FT.Universal.JointInput
import FTQCLean.FT.Universal.Schedule.LinMeas

/-!
# The threshold theorem with safe SWAPs at every level

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026), Section 15.2 with
Theorems 10.4 and 15.5: a fault-tolerant quantum computer on two lines of qubits with
nearest-neighbour gates, for CP faults with an environment (Definitions 10.2 and 10.3) and for
Hamiltonian noise (Definition 15.2). The data sit on the bottom line, one ancilla at every column of
the top line. At every level a qubit is moved as in the book: it changes its place with its
neighbour on the bottom line by a safe SWAP through the top line, so that no fault of one gate
damages both. The theorems are stated for a rule of exchange (`IsSwapRule`); the two of the book are

* the lines offset by half a site of Figure 15.1a: `isSwapRule_triangle` with `safeF_three_le`, the
  threshold rate `safeThreshold_three`;
* two rows of the square lattice of Figure 15.1b: `isSwapRule_square` with `safeF_four_le`, the
  threshold rate `safeThreshold_four`.

Section 15.2.2 makes the gadgets of a protocol local with an overhead that is a constant at every
level, so the size of Theorem 10.4, `O (T polylog (T / ε))`, remains for an ideal circuit of
nearest-neighbour gates. The ideal circuit `c` is a circuit in time steps over a finite gate set
(Definition 10.1), its qubits on a line at the places `pos`. It is local on the line
(`CRec.LayersLocal`): the qubits of a gate are at most `h` places apart, and of two gates of one
step on several qubits each, one is to the left of the other. Gates on one qubit or two neighbouring
qubits are the case `h = 1` (`CRec.layersLocal_of_neighbours`). All gates of a step run at the same
time, and the circuit has at most

`C T log (2 + T / ε) ^ 61`, `T = (h + 1) q (D + 1)`,

locations, `q` the number of qubits and `D` the number of steps of `c`: every qubit has a location,
a gate or a wait, at each step. An arbitrary circuit of `N` gates, for instance a Clifford + `T`
word, runs one gate per step (`CRec.layersDisj_singletons`, `← List.flatMap_def,
  List.flatMap_singleton'`) with
`h + 1 = q` (`CRec.layersLocal_singletons`), so that `T = q ^ 2 (N + 1)`.

## Main definitions

* `FProg.LineWord.noisy`: the fault-tolerant circuit under noise.

## Main statements

* `FProg.exists_sharpClose_layers`: the choice of the words, the rounds and the level.
* `FProg.threshold_layers_safeSwap`, `FProg.threshold_hamiltonian_layers_safeSwap`: **the threshold
  theorems**, for CP faults and for Hamiltonian noise.

**Scope restriction** (the statements of this module): the ideal circuit has no intermediate
measurements, while Definition 10.1 allows a measurement at any step and Theorems 10.4 and 15.5
cover any circuit. The bound of the bad fault paths by their amplitudes needs one outcome law at
every record (`QSpec.HasLaw`). With intermediate measurements and classically controlled gates,
Theorem 10.4 with gates between neighbours, the family fixed before the rate, the circuit and `ε`,
is `CRec.threshold_adaptive_layout` and `CRec.threshold_adaptive_general_layout` for CP faults on
the same layouts, with ancilla lanes in place of safe SWAPs, and
`StabKit.threshold_adversarial_twoLines_size_adaptive` on two lines and on the square grid for
every stabilizer code with one logical qubit. Theorem 15.5 for Hamiltonian noise, without
locality, is `StabKit.threshold_hamiltonian_instrument`; the book states no result for Hamiltonian
noise with gates between neighbours.

The noise and the protocols are those of the book. The faults are block-local CP maps that see the
gate selected by the controller, every wire with its own environment; this class contains the
independent stochastic error model of Definitions 10.2 and 10.3, every location a separate channel
on its qubits (`AdvNoise.ofIndependent`). The Hamiltonian models are those of Definition 15.2
(`SiteSpec.HamClose`; for any dynamics of the bath, `SiteSpec.HamClose.statDist_bathEvolution_le`).
The protocols use the concatenated Steane code with distilled magic states, a family of the kind
whose existence Theorem 10.4 asserts.
-/

open Finset

namespace HilbertMB

namespace MemTower

universe w

namespace FProg

open HilbertStrip SteaneCh Kit SteaneKit CSSTower MTower MInj DistillTower MagicRealize CDist MemEC
  SafeSwap
  CRec

variable {Adj : ℕ × Bool → ℕ × Bool → Prop} {s : SwapRule} {K : ℕ}

/-- **The fault-tolerant circuit of a word local on a line under noise**: block-local CP faults
seeing the selected gate at every location, wait locations and SWAPs included, its qubits, the
environments and a reference starting in an arbitrary joint state. -/
noncomputable def LineWord.noisy {ι : Type} [Fintype ι] [DecidableEq ι] {pos : ι → ℕ} {h D : ℕ}
    {gl : List (RGate ι)} {σ : Fin gl.length → ℕ} (hg : LineWord pos h D gl σ)
    (hs : IsSwapRule Adj s K) (r l : ℕ) :
    NoisyCircuit.{0, 0, 1} (Fin ((hg.ft hs r l).n + 2)) (ι → F2) :=
  (hg.ft hs r l).spec.noisyJoint (hg.isLines_ft hs r l).2.1

section GateSet

variable {G : Type} {κ : G → Type} [∀ g, Fintype (κ g)]

/-- **The compiled word of a circuit in time steps local on a line** is a word in time steps local
on the line. -/
theorem lineWord_layerWord {ι : Type} {w : ∀ g, List (RGate (κ g))} {L : ℕ}
    (hw : ∀ g, (w g).length ≤ L) {c : List (List (Σ g, κ g ↪ ι))} (hd : LayersDisj gFoot c)
    {pos : ι → ℕ} (hpos : Function.Injective pos) {h : ℕ} (hc : LayersLocal gFoot pos h c) :
    LineWord pos h (L * c.length) (layerWord w c) (layerSched w L c) where
  sched := wSched_layerSched hd hw
  lt i := by
    obtain ⟨t, ht, x, -, j, hj, a, hs, -⟩ := exists_of_layerWord w L c i
    have h1 := hj.trans_le (hw x.1)
    have h2 : (t + 1) * L ≤ c.length * L := Nat.mul_le_mul_right L ht
    rw [Nat.add_mul, one_mul] at h2
    rw [mul_comm L]
    omega
  inj := hpos
  loc := wordLocal_layerWord hw hc

variable [Finite G] [∀ g, DecidableEq (κ g)] [∀ g, Nonempty (κ g)]

/-- **The choice of the words, the rounds and the level** (Theorem 10.4 with Sections 13.4, 15.1.1
and 15.2.2) for circuits over a finite gate set, local on a line. The outcome law of the word is
within `ε / 2` of that of the circuit; when `ε < 10`, the good fault paths of the fault-tolerant
circuit have the outcome law of the word and its bad ones the total amplitude `ε / 10` at the rate
`safeThreshold K` of every location. -/
theorem exists_sharpClose_layers (hs : IsSwapRule Adj s K) (ha : safeF K ≤ 2 ^ 29)
    (U : ∀ g, Matrix.unitaryGroup (κ g → F2) ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
      {c : List (List (Σ g, κ g ↪ ι))}, LayersDisj gFoot c → ∀ {pos : ι → ℕ},
        Function.Injective pos → ∀ {h : ℕ}, LayersLocal gFoot pos h c → ∀ {ε : ℝ}, 0 < ε →
          ∃ (w : ∀ g, List (RGate (κ g))) (L : ℕ)
            (hg : LineWord pos h (L * c.length) (layerWord w c) (layerSched w L c)) (r l : ℕ),
            (ε < 10 → QSpec.SharpClose.{w} (hg.ft hs r l).spec (fun _ => safeThreshold K)
              (wordLaw (layerWord w c)) (ε / 10)) ∧
            statDist (wordLaw (layerWord w c)) (gateSetLaw U c.flatten) ≤ ε / 2 ∧
            (((hg.ft hs r l).n + 2 : ℕ) : ℝ) ≤
              polyBound C 61 ((h + 1) * (Fintype.card ι * (c.length + 1))) ε := by
  obtain ⟨C₀, hC₀, h₀⟩ := exists_sharpClose_lineWord.{w} hs ha
  clear ha
  obtain ⟨C₁, hC₁, h₁⟩ := exists_polyBound_div hC₀ (by norm_num : (1 : ℝ) ≤ 5) 57
  obtain ⟨C₂, hC₂, h₂⟩ := exists_layerWord_approx U
  obtain ⟨C, hC0, hC⟩ := polyBound_comp_exp 57 hC₁ (show 0 ≤ C₂ * 2 ^ 4 by positivity)
  refine ⟨C, hC0, fun {ι} _ _ _ {c} hd {pos} hpos {h} hc {ε} hε => ?_⟩
  obtain ⟨w, L, hw, hL, herr⟩ := h₂ c (half_pos hε)
  have hg := lineWord_layerWord hw hd hpos hc
  obtain ⟨r, l, h3, h4⟩ := h₀ hg (show 0 < ε / 2 / 5 by positivity)
  have hq := Fintype.card_pos (α := ι)
  refine ⟨w, L, hg, r, l, fun h5 => ?_, herr, (h4.trans (h₁ _ (half_pos hε))).trans
    (hC _ _ (by positivity) hε ?_)⟩
  · rw [show ε / 10 = ε / 2 / 5 by ring]
    exact h3 (by linarith)
  · set T := (h + 1) * (Fintype.card ι * (c.length + 1)) with hT
    have hsz : sizeT gFoot c ≤ 2 * T := (sizeT_le hd fun x => univ_nonempty.map).trans
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity)))
    have hV : (h + 1) * (Fintype.card ι * (L * c.length + 1)) ≤ T * (L + 1) := by
      calc _ ≤ (h + 1) * (Fintype.card ι * ((c.length + 1) * (L + 1))) := by
            have : (c.length + 1) * (L + 1) = L * c.length + c.length + L + 1 := by ring
            exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
        _ = _ := by rw [hT]; ring
    have hx : 0 ≤ (T : ℝ) / (ε / 2) := by positivity
    have h0 : 0 ≤ (sizeT gFoot c : ℝ) / (ε / 2) := by positivity
    have hlog : Real.log (2 + sizeT gFoot c / (ε / 2)) ≤ 2 * Real.log (2 + T / (ε / 2)) := by
      rw [← Nat.cast_ofNat, ← Real.log_pow]
      refine Real.log_le_log (by linarith) ?_
      have h6 : (sizeT gFoot c : ℝ) / (ε / 2) ≤ 2 * (T / (ε / 2)) := by
        rw [← mul_div_assoc]
        gcongr
        exact_mod_cast hsz
      push_cast
      nlinarith
    have hlog0 : 0 ≤ Real.log (2 + sizeT gFoot c / (ε / 2)) := Real.log_nonneg (by linarith)
    unfold polyBound
    calc _ ≤ ((T * (L + 1) : ℕ) : ℝ) := Nat.cast_le.2 hV
      _ = T * (L + 1) := by push_cast; rfl
      _ ≤ T * (C₂ * (2 * Real.log (2 + T / (ε / 2))) ^ 4) := by
          gcongr
          exact hL.trans (by gcongr)
      _ = _ := by ring

/-! ### The threshold theorems -/

/-- **The threshold theorem with safe SWAPs at every level and the size `T polylog (T / ε)`**
(Section 15.2.2 with Theorem 10.4), for a rule `s` that exchanges neighbouring columns of the bottom
line of two lines by `K` safe SWAPs between neighbours for `Adj`: `isSwapRule_triangle` with
`safeF_three_le` on two offset lines, `isSwapRule_square` with `safeF_four_le` on two rows of the
square lattice. Fix a finite family of unitaries `U g`. There is a constant `C` such that, for every
rate `p` below `safeThreshold K`, every circuit in time steps `c` over the gates `U` on `q ≥ 1`
qubits, local on a line with range `h`, and every `ε > 0`, there is a fault-tolerant circuit in time
steps without idle qubits, every `CNOT` on neighbours, every site holding one qubit, such that
adversarial noise of rate at most `p` at every location, wait locations included, gives an outcome
distribution within `ε` of the measurement distribution of `c` on `|0…0⟩`, and which has at most
`C T log (2 + T / ε) ^ 61` locations, `T = (h + 1) q (D + 1)`, `D` the number of steps of `c`. -/
theorem threshold_layers_safeSwap (hs : IsSwapRule Adj s K) (ha : safeF K ≤ 2 ^ 29)
    (U : ∀ g, Matrix.unitaryGroup (κ g → F2) ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ}, p < safeThreshold K →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {c : List (List (Σ g, κ g ↪ ι))},
        LayersDisj gFoot c → ∀ {pos : ι → ℕ}, Function.Injective pos → ∀ {h : ℕ},
          LayersLocal gFoot pos h c → ∀ {ε : ℝ}, 0 < ε →
            ∃ (w : ∀ g, List (RGate (κ g))) (L : ℕ)
              (hg : LineWord pos h (L * c.length) (layerWord w c) (layerSched w L c)) (r l : ℕ),
              (hg.ft hs r l).spec.IsSched (hg.ft hs r l).time ∧
              (hg.ft hs r l).spec.IsFull (hg.ft hs r l).time ∧
              (hg.ft hs r l).Placed Adj ∧
              (∀ {I : Type} [Fintype I] (ν : AdvNoise (hg.noisy hs r l) I),
                (∀ L, ν.rate L ≤ p) → statDist ν.out (gateSetLaw U c.flatten) ≤ ε) ∧
              (((hg.ft hs r l).n + 2 : ℕ) : ℝ) ≤
                polyBound C 61 ((h + 1) * (Fintype.card ι * (c.length + 1))) ε := by
  obtain ⟨C, hC0, h₁⟩ := exists_sharpClose_layers.{0} hs ha U
  refine ⟨C, hC0, fun {p} hp {ι} _ _ _ {c} hd {pos} hpos {h} hc {ε} hε => ?_⟩
  obtain ⟨w, L, hg, r, l, h2, h3, h4⟩ := h₁ hd hpos hc hε
  have hL := hg.isLines_ft hs r l
  refine ⟨w, L, hg, r, l, hL.1, hL.isFull, hL.2.2.1.2, fun {I} _ ν hν => ?_, h4⟩
  rcases lt_or_ge ε 1 with hε1 | hε1
  · obtain ⟨ν', ho, hρ⟩ := QSpec.exists_advNoise_joint hL.2.1 ν
    have h5 : statDist ν.out (wordLaw (layerWord w c)) ≤ ε / 10 :=
      le_of_eq_of_le (congrArg (statDist · (wordLaw (layerWord w c))) ho.symm)
        ((h2 (by linarith)).statDist_advNoise_le (isProbDist_wordLaw _) ν' fun L =>
          ((congrFun hρ L).le.trans (hν L)).trans hp.le)
    linarith [statDist_triangle ν.out (wordLaw (layerWord w c)) (gateSetLaw U c.flatten)]
  · exact (statDist_le_one ν.isProbDist_out (isProbDist_gateSetLaw U _)).trans hε1

/-- **The threshold theorem for Hamiltonian noise with safe SWAPs at every level and the size
`T polylog (T / ε)`** (Theorem 15.5 with Section 15.2.2). As `threshold_layers_safeSwap`, for every
Hamiltonian model of the fault-tolerant circuit, listed in the order of its time steps, with
coupling terms of norm at most `η` and at most `m` of them at each location, wait locations and
SWAPs included, `m η ≤ safeThreshold K`, every mixed state of the bath and `ε ≤ 1`. -/
theorem threshold_hamiltonian_layers_safeSwap (hs : IsSwapRule Adj s K) (ha : safeF K ≤ 2 ^ 29)
    (U : ∀ g, Matrix.unitaryGroup (κ g → F2) ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {η : ℝ}, 0 ≤ η → ∀ {m : ℕ}, m * η ≤ safeThreshold K →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {c : List (List (Σ g, κ g ↪ ι))},
        LayersDisj gFoot c → ∀ {pos : ι → ℕ}, Function.Injective pos → ∀ {h : ℕ},
          LayersLocal gFoot pos h c → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
            ∃ (w : ∀ g, List (RGate (κ g))) (L : ℕ)
              (hg : LineWord pos h (L * c.length) (layerWord w c) (layerSched w L c)) (r l : ℕ),
              Monotone (hg.ft hs r l).listed.time ∧
              (hg.ft hs r l).listed.spec.IsSched (hg.ft hs r l).listed.time ∧
              (hg.ft hs r l).listed.spec.IsFull (hg.ft hs r l).listed.time ∧
              (hg.ft hs r l).listed.Placed Adj ∧
              SiteSpec.HamClose.{w} (u := True) (hg.ft hs r l).listed (fun _ => injOK_true _) η m
                (gateSetLaw U c.flatten) ε ∧
              (((hg.ft hs r l).listed.n + 2 : ℕ) : ℝ) ≤
                polyBound C 61 ((h + 1) * (Fintype.card ι * (c.length + 1))) ε := by
  obtain ⟨C, hC0, h₁⟩ := exists_sharpClose_layers.{w} hs ha U
  refine ⟨C, hC0, fun {η} hη {m} hlt {ι} _ _ _ {c} hd {pos} hpos {h} hc {ε} hε hε1 => ?_⟩
  obtain ⟨w, L, hg, r, l, h2, h3, h4⟩ := h₁ hd hpos hc hε
  have hL := hg.isLines_ft hs r l
  have hp : (0 : ℝ) ≤ m * η := mul_nonneg m.cast_nonneg hη
  refine ⟨w, L, hg, r, l, SiteSpec.monotone_listed _, SiteSpec.isSched_listed hL.1,
    SiteSpec.isFull_listed hL.1 hL.isFull, SiteSpec.placed_listed hL.1 hL.2.2.1.2, ?_, h4⟩
  have h5 := cohClose_relist hL.1 (Tuple.monotone_sort (hg.ft hs r l).time)
    (fun _ => injOK_true _) (fun _ => injOK_true _) hp (QSpec.SharpClose.cohClose
      (fun _ => injOK_true _) ((h2 (by linarith)).anti (fun _ => hp) fun _ => hlt)
        (isProbDist_wordLaw _))
  have h6 : SiteSpec.HamClose.{w} (u := True) (hg.ft hs r l).listed (fun _ => injOK_true _) η m
      (wordLaw (layerWord w c)) (ε / 2) := by
    refine fun H _ _ _ _ _ _ hM hη hm _ ρ => (h5.statDist_of_isRegular hM hη hm ρ).trans ?_
    have h7 : ε * ε ≤ ε := mul_le_of_le_one_left hε.le hε1
    calc ε / 10 * (2 + 3 * (ε / 10)) = 1 / 5 * ε + 3 / 100 * (ε * ε) := by ring
      _ ≤ ε / 2 := by linarith
  exact add_halves ε ▸ h6.trans h3

end GateSet

end FProg

end MemTower

end HilbertMB
