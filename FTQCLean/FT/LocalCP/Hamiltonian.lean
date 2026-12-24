/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalCP.Tower
import FTQCLean.FT.RoutedCP.SharpThreshold

/-!
# The threshold theorem for Hamiltonian noise on two lines

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026), Theorem 15.5
(Section 15.8.3) for the fault-tolerant circuits of Section 15.2.2 on two lines of qubits with
nearest-neighbour gates: the tower `ltower` over any circuit without injections and with one
noiseless run, its qubits at distinct columns of the bottom line. The noise is given by a
Hamiltonian that couples the computer to one bath (`HamNoise.HamModel`), wait locations and moves
of the qubits included.

## Main statements

* `threshold_hamiltonian_local`: the threshold theorem.
* `threshold_hamiltonian_local_adaptive`: the same for circuits whose final readout has one law
  after every record of the outcomes, with a bound on the number of locations.
* `lHThreshold_eq`: the value of the threshold rate.
* `FProg.threshold_hamiltonian_cliffordT_local`, `FProg.threshold_hamiltonian_gateSet_local`: the
  threshold theorem for Clifford + `T` words, with injection and distillation of magic states on the
  two lines, and for circuits over a finite gate set, with a bound on the number of locations.

**Scope restriction:** that of `FTQCLean.FT.RoutedCP.Hamiltonian` and of
`FTQCLean.FT.RoutedCP.SharpThreshold`.
-/

namespace HilbertMB

open HilbertStrip SteaneCh Kit MemEC SteaneKit

universe w

namespace MemTower

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} [Fintype Out] [DecidableEq Out]

/-- **The threshold for Hamiltonian noise on two lines**, for the number of coupling terms at a
location times their norm. -/
noncomputable def lHThreshold : ℝ := 1 / rH 147 2754

/-- The threshold on two lines is `1 / 13381698294634030779840384000`,
about `7 · 10⁻²⁹`. -/
theorem lHThreshold_eq : lHThreshold = 1 / 13381698294634030779840384000 := by
  unfold lHThreshold rH rD
  norm_num

/-- **The threshold theorem for Hamiltonian noise on two lines with nearest-neighbour gates**
(Gottesman, Theorem 15.5 with Section 15.2.2). Let the circuit `A` have no injections and one
noiseless run, its qubits at the distinct columns `col`, with lanes of `r₀` ancillas long enough for
its `CNOT`s, and let `m η < lHThreshold`. For every `ε > 0`, from some level on, the fault-tolerant
circuit on two lines, listed in the order of its time steps, is a circuit in time steps without idle
qubits, placed on two lines with nearest-neighbour `CNOT`s, and for every Hamiltonian model of it
with coupling terms of norm at most `η` and at most `m` of them at each location, wait locations
included, and every mixed state of the bath, the outcome distribution is within `ε` of the ideal
one of `A`.

**Scope restriction:** that of `FTQCLean.FT.RoutedCP.Hamiltonian`. -/
theorem threshold_hamiltonian_local {A : QSpec Q n Out} (hA : A.NoInj)
    (hP : (circOf (u := False) A (injOK_of_noInj hA)).IsPure) {col : Q → ℕ}
    (hcol : Function.Injective col) {r₀ : ℕ}
    (hr : ∀ j a b, A.kind j = .cx a b → walkDist col a b + 1 ≤ r₀) {η : ℝ} (hη : 0 ≤ η) {m : ℕ}
    (hlt : m * η < lHThreshold) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ l ≥ L₀, ∃ hT : (ltower (lbase A col r₀) l).listed.spec.NoInj,
      Monotone (ltower (lbase A col r₀) l).listed.time ∧
      (ltower (lbase A col r₀) l).listed.spec.IsSched (ltower (lbase A col r₀) l).listed.time ∧
      (ltower (lbase A col r₀) l).listed.spec.IsFull (ltower (lbase A col r₀) l).listed.time ∧
      LSpec.Placed (ltower (lbase A col r₀) l).listed ∧
      SiteSpec.HamClose.{w} (u := False) (ltower (lbase A col r₀) l).listed (injOK_of_noInj hT) η m
        A.circuit.ideal ε :=
  threshold_hamiltonian_tower laneLayout fits_laneLayout hA hP A.isSched_val _ _
    (placed_lbase A col hcol r₀ hr) hη hlt hε

/-- **The size of the level `0` on two lines**: at most `300 T ^ 4` locations and qubits, for `T`
the number of locations and qubits of the circuit and of ancillas of a lane. -/
theorem lbase_coef_le (c n r₀ : ℕ) :
    (4 * r₀ + 1) * c + (n + 2) * ((7 * r₀ + 1) * rD r₀ (n + 1)) ≤ 300 * (n + 2 + c + r₀) ^ 4 := by
  obtain ⟨V, hV⟩ : ∃ V, n + 2 + c + r₀ = V + 2 := ⟨n + c + r₀, by omega⟩
  rw [hV]
  have hc : c ≤ V := by omega
  have hn : n ≤ V := by omega
  have hr : r₀ ≤ V := by omega
  unfold rD
  calc _ ≤ (4 * V + 1) * V + (V + 2) * ((7 * V + 1) * (2 * (7 * V + 1) * (V + 1 + 2) + 1)) := by
        gcongr
    _ ≤ 300 * (V + 2) ^ 4 := by
        ring_nf
        gcongr <;> norm_num

/-- **The threshold theorem for Hamiltonian noise on two lines with nearest-neighbour gates, for
adaptive circuits, with the size** (Gottesman, Theorem 15.5 with Section 15.2.2). There is a
constant `C` with the following property. Let the circuit `A` have no injections and the outcome law
`ν` after every record of its outcomes (`Kit.ACircuit.HasOneLaw`), its qubits at the distinct
columns `col`, with lanes of `r₀` ancillas long enough for its `CNOT`s, and let
`m η ≤ lHThreshold / 2` and `0 < ε ≤ 1`. Then there is a level `L` whose circuit has at most
`C T ^ 4 log (2 + T / ε) ^ 42` locations, `T` the number of locations and qubits of `A` and of
ancillas of a lane, such that the circuit of every level `l ≥ L`, listed in the order of its time
steps, is a circuit in time steps without idle qubits, placed on two lines with nearest-neighbour
`CNOT`s, and for every Hamiltonian model of it with coupling terms of norm at most `η` and at most
`m` of them at each location, wait locations included, and every mixed state of the bath, the
outcome distribution is within `ε` of `ν`.

**Scope restriction:** that of `FTQCLean.FT.RoutedCP.Hamiltonian`. -/
theorem threshold_hamiltonian_local_adaptive : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} [Fintype Out] [DecidableEq Out]
      {A : QSpec Q n Out} (hA : A.NoInj) {ν : Out → ℝ},
      (circOf (u := False) A (injOK_of_noInj hA)).HasOneLaw ν → IsProbDist ν →
      ∀ {col : Q → ℕ}, Function.Injective col → ∀ {r₀ : ℕ},
      (∀ j a b, A.kind j = .cx a b → walkDist col a b + 1 ≤ r₀) →
      ∀ {η : ℝ}, 0 ≤ η → ∀ {m : ℕ}, m * η ≤ lHThreshold / 2 → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∃ L, (((ltower (lbase A col r₀) L).listed.n + 2 : ℕ) : ℝ) ≤
          FProg.routedBound C 4 42 (n + 2 + Fintype.card Q + r₀) ε ∧
        ∀ l ≥ L, ∃ hT : (ltower (lbase A col r₀) l).listed.spec.NoInj,
          Monotone (ltower (lbase A col r₀) l).listed.time ∧
          (ltower (lbase A col r₀) l).listed.spec.IsSched (ltower (lbase A col r₀) l).listed.time ∧
          (ltower (lbase A col r₀) l).listed.spec.IsFull (ltower (lbase A col r₀) l).listed.time ∧
          LSpec.Placed (ltower (lbase A col r₀) l).listed ∧
          SiteSpec.HamClose.{w} (u := False) (ltower (lbase A col r₀) l).listed
            (injOK_of_noInj hT) η m ν ε := by
  obtain ⟨C, hC0, hC⟩ := threshold_hamiltonian_tower_adaptive.{w} laneLayout fits_laneLayout
    (a := 42) (d := 4) (by norm_num [rF, rD]) (by norm_num) (B := 300) (by norm_num)
  refine ⟨C, hC0, fun {Q} _ _ {n Out} _ _ {A} hA {ν} hP hν {col} hcol {r₀} hr {η} hη {m} hlt {ε} hε
    hε1 => ?_⟩
  refine hC hA hP hν A.isSched_val (G₀ := n + 1)
    (fun j q _ => (A.gap_le _ j q).trans (Nat.lt_succ_iff.1 j.isLt)) _ _
    (placed_lbase A col hcol r₀ hr) (by omega) ?_ hη ?_ hε hε1
  · exact_mod_cast lbase_coef_le (Fintype.card Q) n r₀
  · unfold lHThreshold at hlt
    have h := rH_pos 147 2754
    rw [div_div, le_div_iff₀ (by positivity)] at hlt
    linarith

namespace FProg

open MagicRealize

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The fault-tolerant circuit on two lines** of a Clifford + `T` word whose register is read at
the end: the level `l` of the tower on two lines over the program of the word with `r` rounds of
distillation, run one location at a time, its qubits at the columns `0, 1, …`, with lanes as long as
the register. -/
noncomputable def lftG (gl : List (RGate ι)) (r l : ℕ) :
    LSpec (ltowerQ (LQ (GQ gl r) (Fintype.card (GQ gl r))) l) (ι → F2) :=
  ltower (lbase (wordProg gl r) (colQ (GQ gl r)) (Fintype.card (GQ gl r))) l

/-- **The threshold for Hamiltonian noise on two lines with magic states**, for the number of
coupling terms at a location times their norm. -/
noncomputable def lMThreshold : ℝ := 1 / (2 * sC 147 2754)

/-- The threshold on two lines with magic states is
`1 / 8125505763098575704429235200`, about `1 · 10⁻²⁸`. -/
theorem lMThreshold_eq : lMThreshold = 1 / 8125505763098575704429235200 := by
  unfold lMThreshold sC rD
  norm_num

/-- **The threshold theorem for Hamiltonian noise on two lines with nearest-neighbour gates, for
Clifford + `T` words** (Gottesman, Theorem 15.5 with Sections 13.4 and 15.2.2). There is a constant
`K` such that, for `m η ≤ lMThreshold`, every word of `k` gates over `H`, `T`, `T†`, `CNOT` on
`q ≥ 1` qubits and `0 < ε ≤ 1`, there are `r` and `l` such that the circuit `lftG gl r l`, listed in
the order of its time steps, is a circuit in time steps without idle qubits, placed on two lines
with nearest-neighbour `CNOT`s, for every Hamiltonian model of it with coupling terms of norm at
most `η` and at most `m` of them at each location, wait locations and injections of raw magic states
included, and every mixed state of the bath, the outcome distribution is within `ε` of the
measurement distribution of the word on `|0…0⟩`, and it has at most `K T ^ 4 log (2 + T / ε) ^ 58`
locations, `T = k + 2 q`.

**Scope restriction:** that of `FTQCLean.FT.RoutedCP.SharpThreshold`. -/
theorem threshold_hamiltonian_cliffordT_local : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {η : ℝ}, 0 ≤ η → ∀ {m : ℕ}, m * η ≤ lMThreshold →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (gl : List (RGate ι)) {ε : ℝ},
      0 < ε → ε ≤ 1 → ∃ r l : ℕ,
        Monotone (lftG gl r l).listed.time ∧
        (lftG gl r l).listed.spec.IsSched (lftG gl r l).listed.time ∧
        (lftG gl r l).listed.spec.IsFull (lftG gl r l).listed.time ∧
        LSpec.Placed (lftG gl r l).listed ∧
        SiteSpec.HamClose.{w} (u := True) (lftG gl r l).listed (fun _ => injOK_true _) η m
          (wordLaw gl) ε ∧
        (((lftG gl r l).listed.n + 2 : ℕ) : ℝ) ≤
          routedBound K 4 58 (gl.length + 2 * Fintype.card ι) ε := by
  obtain ⟨K, hK0, hK⟩ := threshold_hamiltonian_tower_word.{w} laneLayout fits_laneLayout
    (a := 42) (d := 4) (A := 58) (by norm_num [rF, rD]) (by norm_num) (by norm_num) (B := 24300)
    (by norm_num) (by norm_num [sC, rD])
  refine ⟨K, hK0, fun {η} hη {m} hlt ι _ _ _ gl ε hε hε1 => ?_⟩
  obtain ⟨r, l, h⟩ := hK hη (m := m) (by
    rw [lMThreshold, le_div_iff₀ (by have := sC_pos 147 2754; positivity)] at hlt
    linarith) gl hε hε1
  refine ⟨r, l, h _ _ (placed_lbase _ _ colQ_injective _ fun _ _ _ _ => walkDist_colQ_lt _ _) ?_⟩
  have h1 := lenG_add_two_le gl r
  have h2 := card_GQ_le gl r
  refine (lbase_coef_le (Fintype.card (GQ gl r)) (lenG gl r) (Fintype.card (GQ gl r))).trans ?_
  calc _ ≤ 300 * (3 * locU r gl.length (Fintype.card ι)) ^ 4 := by gcongr; omega
    _ = _ := by ring

/-- **The threshold theorem for Hamiltonian noise on two lines with nearest-neighbour gates**, for
circuits over a finite gate set (Gottesman, Theorem 15.5 with Sections 13.4 and 15.2.2). As
`threshold_hamiltonian_cliffordT_local`, for every circuit `c` of `n` gates of a finite family
applied to `|0…0⟩` and followed by the measurement of every qubit, with at most
`K T ^ 4 log (2 + T / ε) ^ 74` locations, `T = n + 2 q`.

**Scope restriction:** that of `FTQCLean.FT.RoutedCP.SharpThreshold`. -/
theorem threshold_hamiltonian_gateSet_local {G : Type} [Finite G] {κ : G → Type}
    [∀ g, Fintype (κ g)] [∀ g, DecidableEq (κ g)] [∀ g, Nonempty (κ g)]
    (U : ∀ g, Matrix.unitaryGroup (κ g → F2) ℂ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {η : ℝ}, 0 ≤ η → ∀ {m : ℕ}, m * η ≤ lMThreshold →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (c : List (Σ g, κ g ↪ ι)) {ε : ℝ},
      0 < ε → ε ≤ 1 → ∃ (gl : List (RGate ι)) (r l : ℕ),
        Monotone (lftG gl r l).listed.time ∧
        (lftG gl r l).listed.spec.IsSched (lftG gl r l).listed.time ∧
        (lftG gl r l).listed.spec.IsFull (lftG gl r l).listed.time ∧
        LSpec.Placed (lftG gl r l).listed ∧
        SiteSpec.HamClose.{w} (u := True) (lftG gl r l).listed (fun _ => injOK_true _) η m
          (gateSetLaw U c) ε ∧
        (((lftG gl r l).listed.n + 2 : ℕ) : ℝ) ≤
          routedBound K 4 74 (c.length + 2 * Fintype.card ι) ε := by
  obtain ⟨K₁, hK₁, h₁⟩ := threshold_hamiltonian_cliffordT_local.{w}
  obtain ⟨K₂, hK₂, h₂⟩ := exists_word_approx U
  obtain ⟨K, hK0, hK⟩ := routedBound_comp hK₁ hK₂ 4 58
  refine ⟨K, hK0, fun {η} hη {m} hlt ι _ _ _ c ε hε hε1 => ?_⟩
  obtain ⟨gl, hlen, hgl⟩ := h₂ c (half_pos hε)
  obtain ⟨r, l, hM, hS, hF, hP, herr, hsize⟩ := h₁ hη hlt gl (half_pos hε) (by linarith)
  refine ⟨gl, r, l, hM, hS, hF, hP, ?_,
    hsize.trans (hK c.length gl.length (Fintype.card ι) Fintype.card_pos hε hlen)⟩
  exact add_halves ε ▸ herr.trans hgl

end FProg

end MemTower

end HilbertMB
