/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.GridCP.Levels
import FTQCLean.FT.LocalCP.Book

/-!
# The threshold theorem on a square grid with nearest-neighbour gates and CP faults

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2 (L14262–14355), Figures 15.2 and 15.3, and Section 15.2.3 (thresholds exist when
only local gates are allowed): a fault-tolerant quantum computer on a square grid of qubits with
nearest-neighbour gates, for the noise of Definitions 10.2, 10.3 (CP faults with an environment,
one rate for every location, wait locations included) and the circuit model of Definition 10.1
(time steps, parallel locations, a wait location on every idle qubit). No property of the levels is
assumed: the gadgets are those of the Steane code, and their level reduction is proved.

The fault-tolerant circuit `FProg.gftW gl r l` of a Clifford + `T` word is the level `l` of the
tower on the grid (`gtower`) over the program `uProg gl r` of the word, its qubits at the positions
of a square of side `√W + 1` (`posW`), `W` the size of the register. Every level is a circuit in
time steps without idle qubits, placed on the grid (`GSpec.Placed`): every `CNOT` acts on
neighbouring sites, and a site holds one qubit in use at a time.

## Main definitions

* `FProg.sideW`, `FProg.posW`, `FProg.gftW`, `FProg.gftNoisyW`, `FProg.gftSizeW`: the fault-tolerant
  circuit on the grid, under noise, and its number of locations.
* `FProg.gThreshold`, `FProg.gBound`: the threshold rate `1 / (2 gC)`, and the size bound
  `K T ^ 3 log (2 + T / ε) ^ a`.

## Main statements

* `FProg.placed_gftW`: every level is placed on the grid.
* `FProg.gThreshold_eq`: the value of the threshold rate; `FProg.lThreshold_lt_gThreshold`: it is
  above the rate of the two lines.
* `FProg.threshold_cliffordT_grid`, `FProg.threshold_gateSet_grid`: the threshold theorem on the
  square grid with nearest-neighbour gates, for Clifford + `T` words and for circuits over a finite
  gate set.

**Scope restriction** (the statements of `threshold_gateSet_grid`):

* the faults are block-local CP maps seeing the gate selected by the controller, every qubit
  with its own environment, the ancillas used to move a qubit its own
  (`FTQCLean.FT.RoutedCP.Realize`); an environment attached to a site and passed from one qubit
  to the next one placed there is not covered;
* the size is `K T ^ 3 log (2 + T / ε) ^ 61`, not `T polylog`: the logical program runs one
  location at a time, its `CNOT`s on qubits up to the side of the register apart;
* the protocols and the ideal circuits are those of `FProg.threshold_gateSet_wait` (concatenated
  Steane code with distilled magic states, two parameters `r` and `l`; no intermediate
  measurements in the ideal circuit).
-/

namespace HilbertMB

namespace MemTower

namespace FProg

open HilbertStrip CSSTower MTower MInj DistillTower MagicRealize CDist MemEC

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The side of the square of the qubits of the program**: `√W + 1` for `W` qubits. -/
noncomputable def sideW (gl : List (RGate ι)) (r : ℕ) : ℕ :=
  Nat.sqrt (Fintype.card (WQ gl r)) + 1

/-- **The positions of the qubits of the program**: an enumeration of its qubits, read row by row
in the square of side `sideW`. -/
noncomputable def posW (gl : List (RGate ι)) (r : ℕ) (q : WQ gl r) : ℕ × ℕ :=
  ((Fintype.equivFin (WQ gl r) q).val / sideW gl r, (Fintype.equivFin (WQ gl r) q).val % sideW gl r)

/-- The square holds the qubits of the program. -/
theorem card_WQ_lt_sideW (gl : List (RGate ι)) (r : ℕ) :
    Fintype.card (WQ gl r) < sideW gl r * sideW gl r :=
  Nat.lt_succ_sqrt _

/-- The qubits of the program are at positions of the square. -/
theorem posW_lt (gl : List (RGate ι)) (r : ℕ) (q : WQ gl r) :
    (posW gl r q).1 < sideW gl r ∧ (posW gl r q).2 < sideW gl r :=
  ⟨Nat.div_lt_of_lt_mul ((Fintype.equivFin (WQ gl r) q).isLt.trans (card_WQ_lt_sideW gl r)),
    Nat.mod_lt _ (Nat.succ_pos _)⟩

/-- Distinct qubits of the program are at distinct positions. -/
theorem posW_injective (gl : List (RGate ι)) (r : ℕ) : Function.Injective (posW gl r) := by
  intro q q' h
  have h1 := (Prod.mk.inj h).1
  have h2 := (Prod.mk.inj h).2
  refine (Fintype.equivFin (WQ gl r)).injective (Fin.ext ?_)
  rw [← Nat.div_add_mod (Fintype.equivFin (WQ gl r) q).val (sideW gl r), h1, h2,
    Nat.div_add_mod]

/-- **The fault-tolerant circuit on the grid**: the level `l` of the tower on the grid over the
program of the word with `r` rounds of distillation, run one location at a time, its qubits at the
positions `posW`. -/
noncomputable def gftW (gl : List (RGate ι)) (r l : ℕ) :
    GSpec (gtowerQ (LQ (WQ gl r) (2 * sideW gl r * sideW gl r)) l) (ι → F2) :=
  gtower (gbase (uProg gl r) (posW gl r) (sideW gl r)) l

/-- **The fault-tolerant circuit on the grid is a circuit in time steps** (Definition 10.1). -/
theorem isSched_gftW (gl : List (RGate ι)) (r l : ℕ) :
    (gftW gl r l).spec.IsSched (gftW gl r l).time :=
  isSched_routedW gridLayout gl r _ _ l

/-- **No qubit of the fault-tolerant circuit on the grid is idle** (Definition 10.1, item 3). -/
theorem isFull_gftW (gl : List (RGate ι)) (r l : ℕ) :
    (gftW gl r l).spec.IsFull (gftW gl r l).time :=
  isFull_routedW gridLayout gl r _ _ l

/-- **The fault-tolerant circuit on the grid is placed on the grid** (Section 15.2.2): every
`CNOT` acts on neighbouring sites, and a site holds one qubit in use at a time. -/
theorem placed_gftW (gl : List (RGate ι)) (r l : ℕ) : (gftW gl r l).Placed :=
  LevelLayout.placed_tower fits_gridLayout (QSpec.isSched_routed (uProg gl r).isSched_val _ _)
    (placed_gbase _ (posW_injective gl r) (posW_lt gl r)) l

/-- **The fault-tolerant circuit on the grid under noise**: block-local CP faults seeing the
selected gate at every location, wait locations and routed gates included, its qubits, the
environments and a reference starting in an arbitrary joint state. -/
noncomputable def gftNoisyW (gl : List (RGate ι)) (r l : ℕ) :
    NoisyCircuit.{0, 0, 1} (Fin ((gftW gl r l).n + 2)) (ι → F2) :=
  routedNoisyW gridLayout gl r (baseRoutes (posW gl r) (sideW gl r))
    (gsite (posW gl r) (fun _ => (0, 0)) (2 * sideW gl r)) l

/-- **The number of locations of the fault-tolerant circuit on the grid**, wait locations and
routed gates included. -/
noncomputable def gftSizeW (gl : List (RGate ι)) (r l : ℕ) : ℕ :=
  (gftW gl r l).n + 2

/-- **The threshold rate on the grid**: `p_T = 1 / (2 gC)`. -/
noncomputable def gThreshold : ℝ := 1 / (2 * (gC : ℝ))

/-- **The threshold rate on the grid** is `1 / 43051660898262525794304`, about `2.3 · 10⁻²³`. -/
theorem gThreshold_eq : gThreshold = 1 / 43051660898262525794304 := by
  unfold gThreshold
  rw [gC_eq]
  norm_num

/-- **The threshold rate on the grid is above that on two lines**, by a factor of more than
`1000`: the segments of one step need no phases, and the routed gates are shorter. -/
theorem lThreshold_lt_gThreshold : 1000 * lThreshold < gThreshold := by
  unfold gThreshold lThreshold
  rw [gC_eq, lC_eq]
  norm_num

/-- **The size bound on the grid**: `K T ^ 3 log (2 + T / ε) ^ a`. -/
noncomputable def gBound (K : ℝ) (a T : ℕ) (ε : ℝ) : ℝ :=
  routedBound K 3 a T ε

/-- The square of the side is at most `2 U`, `U = locU r k m` the bound on the locations of the
program. -/
theorem sideW_mul_le (gl : List (RGate ι)) (r : ℕ) :
    sideW gl r * sideW gl r ≤ 2 * locU r gl.length (Fintype.card ι) := by
  have hWU := card_WQ_add_two_le gl r
  have h := Nat.sqrt_le (Fintype.card (WQ gl r))
  unfold sideW
  set w := Nat.sqrt (Fintype.card (WQ gl r))
  have : 2 * w ≤ w * w + 1 := by nlinarith [Nat.le_or_le w 1, sq_nonneg ((w : ℤ) - 1)]
  nlinarith

/-- The program has at least three locations. -/
theorem three_le_locU (r k m : ℕ) : 3 ≤ locU r k m :=
  Nat.le_add_left _ _

/-- **The locations of the level `0` a location of the program stands for**: at most `4600 U ^ 2`,
the routed gate times the waits. -/
theorem routed_mul_wait_le {s N U : ℕ} (hs1 : 1 ≤ s) (hs : s * s ≤ 2 * U) (hN : N + 2 ≤ U)
    (h5 : 3 ≤ U) :
    (7 * (4 * s) + 1) * (2 * (7 * (4 * s) + 1) * (N + 1 + 2) + 1) ≤ 4600 * U ^ 2 := by
  have h1 : (7 * (4 * s) + 1) * (7 * (4 * s) + 1) ≤ 1682 * U := by nlinarith
  have h2 : 7 * (4 * s) + 1 ≤ 58 * U := by nlinarith
  have h3 : (7 * (4 * s) + 1) * (7 * (4 * s) + 1) * (N + 1 + 2) ≤ 1682 * U * (U + 1) :=
    Nat.mul_le_mul h1 (by omega)
  have h4 : (7 * (4 * s) + 1) * (2 * (7 * (4 * s) + 1) * (N + 1 + 2) + 1) =
      2 * ((7 * (4 * s) + 1) * (7 * (4 * s) + 1) * (N + 1 + 2)) + (7 * (4 * s) + 1) := by ring
  rw [h4]
  nlinarith

/-- **The size of the level `0` on the grid**: at most `5000 U ^ 3` locations and qubits for the
`U = locU r k m` locations of the program. -/
theorem gftW_coef_le (gl : List (RGate ι)) (r : ℕ) :
    (4 * (2 * sideW gl r * sideW gl r) + 1) * Fintype.card (WQ gl r) +
      (lenW gl r + 2) * ((7 * (4 * sideW gl r) + 1) * rD (4 * sideW gl r) (lenW gl r + 1)) ≤
        5000 * locU r gl.length (Fintype.card ι) ^ 3 := by
  have hn : lenW gl r + 2 ≤ _ := length_uProg_le gl r
  have hW := card_WQ_add_two_le gl r
  have hs := sideW_mul_le gl r
  have h3 := three_le_locU r gl.length (Fintype.card ι)
  have hs1 : 1 ≤ sideW gl r := Nat.succ_pos _
  have hm := Nat.mul_le_mul hn (routed_mul_wait_le hs1 hs hn h3)
  unfold rD
  generalize lenW gl r = N at *
  generalize locU r gl.length (Fintype.card ι) = U at *
  generalize Fintype.card (WQ gl r) = W at *
  generalize sideW gl r = s at *
  have hq : (4 * (2 * s * s) + 1) * W ≤ 17 * U ^ 2 := by nlinarith
  have hU2 : 3 * U ^ 2 ≤ U ^ 3 := by nlinarith [sq_nonneg U]
  have he : U * (4600 * U ^ 2) = 4600 * U ^ 3 := by ring
  rw [he] at hm
  omega

/-- **The threshold theorem on the square grid for Clifford + `T` words** (Section 15.2.2 with
Theorem 10.4). There is a constant `K` such that, for every rate `p` below `p_T = 1 / (2 gC)`, every
word over `H`, `T`, `T†`, `CNOT` on a nonempty register and every `ε > 0`, there are `r` and `l`
such that the fault-tolerant circuit `gftW gl r l` is a circuit in time steps without idle qubits,
placed on the square grid with nearest-neighbour `CNOT`s, gives under every adversarial noise of
rate at most `p` at every location, wait locations included, an outcome distribution within `ε` of
the measurement distribution of the word on `|0…0⟩`, and has at most
`K T ^ 3 log (2 + T / ε) ^ 49` locations, `T = k + 2 m`.

**Scope restriction:** as the module docstring. -/
theorem threshold_cliffordT_grid :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {p : ℝ}, 0 ≤ p → p < gThreshold →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (gl : List (RGate ι)) {ε : ℝ},
        0 < ε → ∃ r l : ℕ,
          (gftW gl r l).spec.IsSched (gftW gl r l).time ∧
          (gftW gl r l).spec.IsFull (gftW gl r l).time ∧
          (gftW gl r l).Placed ∧
          (∀ {I : Type} [Fintype I] (ν : AdvNoise (gftNoisyW gl r l) I),
            (∀ L, ν.rate L ≤ p) → statDist ν.out (wordLaw gl) ≤ ε) ∧
          (gftSizeW gl r l : ℝ) ≤ gBound K 49 (gl.length + 2 * Fintype.card ι) ε := by
  have hC : (rC 41 916 : ℝ) = _ := gC_eq
  have hJ : (rInj 41 916 : ℝ) = _ := congrArg Nat.cast gInj_eq
  have hF : (rF 882 41 916 : ℝ) = _ := congrArg Nat.cast gF_eq
  obtain ⟨K, hK0, hK⟩ := exists_rl_routedW gridLayout (B := 5000) (d := 3) (a := 37) (A := 49)
    (by norm_num) (by norm_num) (by rw [hC, hJ]; norm_num) (by rw [hC]; norm_num)
    (by rw [hF]; norm_num) (by norm_num)
  refine ⟨K, hK0, fun {p} hp0 hp ι _ _ _ gl ε hε => ?_⟩
  obtain ⟨r, l, h⟩ := hK hp0 (p := p) (by
    rw [gThreshold, gC_eq, lt_div_iff₀ (by norm_num)] at hp
    rw [hC]
    linarith) gl hε
  exact ⟨r, l, isSched_gftW gl r l, isFull_gftW gl r l, placed_gftW gl r l,
    h _ _ (gftW_coef_le gl r)⟩

/-- **The threshold theorem on the square grid with nearest-neighbour gates and CP faults**
(Sections 15.2.2 and 15.2.3 with Theorem 10.4 and Section 15.1.1). As `threshold_cliffordT_grid`,
for every circuit `c` of gates of a finite family applied to `|0…0⟩` and followed by the
measurement of every qubit, with at most `K T ^ 3 log (2 + T / ε) ^ 61` locations,
`T = n + 2 m`: the fault-tolerant circuit is a circuit in time steps without idle qubits, every
`CNOT` acts on neighbouring sites of the square grid (`Geometry.GridAdj`), a site holds one qubit
in use at a time, and adversarial noise of rate at most `p` at every location, wait locations
included, gives an outcome distribution within `ε` of the outcome law of `c`.

**Scope restriction:** as the module docstring: block-local CP faults with one environment per
qubit; size cubic in `T` up to logarithms; the protocols and ideal circuits of
`threshold_gateSet_wait`. -/
theorem threshold_gateSet_grid {G : Type} [Finite G] {κ : G → Type} [∀ g, Fintype (κ g)]
    [∀ g, DecidableEq (κ g)] [∀ g, Nonempty (κ g)]
    (U : ∀ g, Matrix.unitaryGroup (κ g → F2) ℂ) :
    ∃ K : ℝ, ∀ {p : ℝ}, 0 ≤ p → p < gThreshold →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (c : List (Σ g, κ g ↪ ι)) {ε : ℝ},
        0 < ε → ∃ (gl : List (RGate ι)) (r l : ℕ),
          (gftW gl r l).spec.IsSched (gftW gl r l).time ∧
          (gftW gl r l).spec.IsFull (gftW gl r l).time ∧
          (gftW gl r l).Placed ∧
          (∀ {I : Type} [Fintype I] (ν : AdvNoise (gftNoisyW gl r l) I),
            (∀ L, ν.rate L ≤ p) → statDist ν.out (gateSetLaw U c) ≤ ε) ∧
          (gftSizeW gl r l : ℝ) ≤ gBound K 61 (c.length + 2 * Fintype.card ι) ε := by
  obtain ⟨K₁, hK₁, h₁⟩ := threshold_cliffordT_grid
  obtain ⟨K₂, hK₂, h₂⟩ := exists_word_approx U
  obtain ⟨K, -, hK⟩ := routedBound_comp hK₁ hK₂ 3 49
  refine ⟨K, fun {p} hp0 hp ι _ _ _ c ε hε => ?_⟩
  obtain ⟨gl, hlen, hgl⟩ := h₂ c (half_pos hε)
  obtain ⟨r, l, hS, hF, hP, herr, hsize⟩ := h₁ hp0 hp gl (half_pos hε)
  refine ⟨gl, r, l, hS, hF, hP, fun ν hν => ?_,
    hsize.trans (hK c.length gl.length (Fintype.card ι) Fintype.card_pos hε hlen)⟩
  have h := (statDist_triangle ν.out (wordLaw gl) (gateSetLaw U c)).trans
    (add_le_add (herr ν hν) hgl)
  linarith

end FProg

end MemTower

end HilbertMB
