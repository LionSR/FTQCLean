/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.GridCP.Levels
import FTQCLean.FT.RoutedCP.SharpThreshold

/-!
# The threshold theorem for Hamiltonian noise on a square grid

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026), Theorem 15.5
(Section 15.8.3) for the fault-tolerant circuits of Section 15.2.2, Figures 15.2 and 15.3, on a
square grid of qubits with nearest-neighbour gates: the tower `gtower` over any circuit without
injections and with one noiseless run, its qubits at distinct positions of a square. The noise is
given by a Hamiltonian that couples the computer to one bath (`HamNoise.HamModel`), wait locations
and routed gates included.

## Main statements

* `threshold_hamiltonian_grid`: the threshold theorem.
* `threshold_hamiltonian_grid_adaptive`: the same for circuits whose final readout has one law
  after every record of the outcomes, with a bound on the number of locations.
* `gHThreshold_eq`: the value of the threshold rate.
* `FProg.threshold_hamiltonian_cliffordT_grid`, `FProg.threshold_hamiltonian_gateSet_grid`: the
  threshold theorem for Clifford + `T` words, with injection and distillation of magic states on the
  grid, and for circuits over a finite gate set, with a bound on the number of locations.

**Scope restriction:** that of `FTQCLean.FT.RoutedCP.Hamiltonian` and of
`FTQCLean.FT.RoutedCP.SharpThreshold`.
-/

namespace HilbertMB

open HilbertStrip SteaneCh Kit MemEC SteaneKit

universe w

namespace MemTower

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} [Fintype Out] [DecidableEq Out]

/-- **The threshold for Hamiltonian noise on the grid**, for the number of coupling terms at a
location times their norm. -/
noncomputable def gHThreshold : ℝ := 1 / rH 41 916

/-- The threshold on the grid is `1 / 9075294180393285329879040`, about `1 · 10⁻²⁵`. -/
theorem gHThreshold_eq : gHThreshold = 1 / 9075294180393285329879040 := by
  unfold gHThreshold rH rD
  norm_num

/-- **The threshold theorem for Hamiltonian noise on a square grid with nearest-neighbour gates**
(Gottesman, Theorem 15.5 with Section 15.2.2). Let the circuit `A` have no injections and one
noiseless run, its qubits at the distinct positions `pos` of a square of side `s`, and let
`m η < gHThreshold`. For every `ε > 0`, from some level on, the fault-tolerant circuit on the grid,
listed in the order of its time steps, is a circuit in time steps without idle qubits, placed on the
grid with nearest-neighbour `CNOT`s, and for every Hamiltonian model of it with coupling terms of
norm at most `η` and at most `m` of them at each location, wait locations included, and every mixed
state of the bath, the outcome distribution is within `ε` of the ideal one of `A`.

**Scope restriction:** that of `FTQCLean.FT.RoutedCP.Hamiltonian`. -/
theorem threshold_hamiltonian_grid {A : QSpec Q n Out} (hA : A.NoInj)
    (hP : (circOf (u := False) A (injOK_of_noInj hA)).IsPure) {pos : Q → ℕ × ℕ}
    (hpos : Function.Injective pos) {s : ℕ} (hs : ∀ q, (pos q).1 < s ∧ (pos q).2 < s) {η : ℝ}
    (hη : 0 ≤ η) {m : ℕ} (hlt : m * η < gHThreshold) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ l ≥ L₀, ∃ hT : (gtower (gbase A pos s) l).listed.spec.NoInj,
      Monotone (gtower (gbase A pos s) l).listed.time ∧
      (gtower (gbase A pos s) l).listed.spec.IsSched (gtower (gbase A pos s) l).listed.time ∧
      (gtower (gbase A pos s) l).listed.spec.IsFull (gtower (gbase A pos s) l).listed.time ∧
      GSpec.Placed (gtower (gbase A pos s) l).listed ∧
      SiteSpec.HamClose.{w} (u := False) (gtower (gbase A pos s) l).listed (injOK_of_noInj hT) η m
        A.circuit.ideal ε :=
  threshold_hamiltonian_tower gridLayout fits_gridLayout hA hP A.isSched_val _ _
    (placed_gbase A hpos hs) hη hlt hε

/-- **The size of the level `0` on the grid**: at most `5000 T ^ 3` locations and qubits, for `T`
the number of locations of the circuit and of sites of the square that holds its qubits. -/
theorem gbase_coef_le {c s : ℕ} (hc : c ≤ s ^ 2) (n : ℕ) :
    (4 * (2 * s * s) + 1) * c + (n + 2) * ((7 * (4 * s) + 1) * rD (4 * s) (n + 1)) ≤
      5000 * (n + 2 + s ^ 2) ^ 3 := by
  obtain ⟨T, hT⟩ : ∃ T, T = n + 2 + s ^ 2 := ⟨_, rfl⟩
  rw [← hT]
  have hT2 : 2 ≤ T := by omega
  have hs2 : s * s ≤ T := by nlinarith
  have hs1 : s ≤ T := (Nat.le_mul_self s).trans hs2
  have h1 : (4 * (2 * s * s) + 1) * c ≤ (8 * T + 1) * T := by
    refine Nat.mul_le_mul ?_ (by omega)
    nlinarith
  have h2 : (7 * (4 * s) + 1) * (7 * (4 * s) + 1) ≤ 841 * T := by nlinarith
  have h3 : (7 * (4 * s) + 1) * (2 * (7 * (4 * s) + 1) * (n + 1 + 2) + 1) ≤
      2 * (841 * T * (T + 1)) + 29 * T := by
    have h4 : (7 * (4 * s) + 1) * (2 * (7 * (4 * s) + 1) * (n + 1 + 2) + 1) =
        2 * ((7 * (4 * s) + 1) * (7 * (4 * s) + 1) * (n + 1 + 2)) + (7 * (4 * s) + 1) := by ring
    rw [h4]
    have h5 := Nat.mul_le_mul h2 (show n + 1 + 2 ≤ T + 1 by omega)
    omega
  have h6 := Nat.mul_le_mul (show n + 2 ≤ T by omega) h3
  unfold rD
  refine (Nat.add_le_add h1 h6).trans ?_
  obtain ⟨V, rfl⟩ : ∃ V, T = V + 2 := ⟨T - 2, by omega⟩
  ring_nf
  gcongr <;> norm_num

omit [DecidableEq Q] in
/-- The qubits at distinct positions of a square of side `s` are at most `s ^ 2`. -/
theorem card_le_of_pos {pos : Q → ℕ × ℕ} (hpos : Function.Injective pos) {s : ℕ}
    (hs : ∀ q, (pos q).1 < s ∧ (pos q).2 < s) : Fintype.card Q ≤ s ^ 2 := by
  have h := Fintype.card_le_of_injective
    (fun q => ((⟨(pos q).1, (hs q).1⟩, ⟨(pos q).2, (hs q).2⟩) : Fin s × Fin s)) fun q q' h =>
      hpos (Prod.ext (congrArg (fun x => (x.1 : ℕ)) h) (congrArg (fun x => (x.2 : ℕ)) h))
  rwa [Fintype.card_prod, Fintype.card_fin, ← sq] at h

/-- **The threshold theorem for Hamiltonian noise on a square grid with nearest-neighbour gates, for
adaptive circuits, with the size** (Gottesman, Theorem 15.5 with Section 15.2.2). There is a
constant `C` with the following property. Let the circuit `A` have no injections and the outcome law
`ν` after every record of its outcomes (`Kit.ACircuit.HasOneLaw`), its qubits at the distinct
positions `pos` of a square of side `s`, and let `m η ≤ gHThreshold / 2` and `0 < ε ≤ 1`. Then there
is a level `L` whose circuit has at most `C T ^ 3 log (2 + T / ε) ^ 37` locations, `T` the number of
locations of `A` and of sites of the square, such that the circuit of every level `l ≥ L`, listed in
the order of its time steps, is a circuit in time steps without idle qubits, placed on the grid with
nearest-neighbour `CNOT`s, and for every Hamiltonian model of it with coupling terms of norm at most
`η` and at most `m` of them at each location, wait locations included, and every mixed state of the
bath, the outcome distribution is within `ε` of `ν`.

**Scope restriction:** that of `FTQCLean.FT.RoutedCP.Hamiltonian`. -/
theorem threshold_hamiltonian_grid_adaptive : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} [Fintype Out] [DecidableEq Out]
      {A : QSpec Q n Out} (hA : A.NoInj) {ν : Out → ℝ},
      (circOf (u := False) A (injOK_of_noInj hA)).HasOneLaw ν → IsProbDist ν →
      ∀ {pos : Q → ℕ × ℕ}, Function.Injective pos → ∀ {s : ℕ},
      (∀ q, (pos q).1 < s ∧ (pos q).2 < s) →
      ∀ {η : ℝ}, 0 ≤ η → ∀ {m : ℕ}, m * η ≤ gHThreshold / 2 → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∃ L, (((gtower (gbase A pos s) L).listed.n + 2 : ℕ) : ℝ) ≤
          FProg.routedBound C 3 37 (n + 2 + s ^ 2) ε ∧
        ∀ l ≥ L, ∃ hT : (gtower (gbase A pos s) l).listed.spec.NoInj,
          Monotone (gtower (gbase A pos s) l).listed.time ∧
          (gtower (gbase A pos s) l).listed.spec.IsSched (gtower (gbase A pos s) l).listed.time ∧
          (gtower (gbase A pos s) l).listed.spec.IsFull (gtower (gbase A pos s) l).listed.time ∧
          GSpec.Placed (gtower (gbase A pos s) l).listed ∧
          SiteSpec.HamClose.{w} (u := False) (gtower (gbase A pos s) l).listed
            (injOK_of_noInj hT) η m ν ε := by
  obtain ⟨C, hC0, hC⟩ := threshold_hamiltonian_tower_adaptive.{w} gridLayout fits_gridLayout
    (a := 37) (d := 3) (by norm_num [rF, rD]) (by norm_num) (B := 5000) (by norm_num)
  refine ⟨C, hC0, fun {Q} _ _ {n Out} _ _ {A} hA {ν} hP hν {pos} hpos {s} hs {η} hη {m} hlt {ε} hε
    hε1 => ?_⟩
  refine hC hA hP hν A.isSched_val (G₀ := n + 1)
    (fun j q _ => (A.gap_le _ j q).trans (Nat.lt_succ_iff.1 j.isLt)) _ _
    (placed_gbase A hpos hs) (by omega) ?_ hη ?_ hε hε1
  · exact_mod_cast gbase_coef_le (card_le_of_pos hpos hs) n
  · unfold gHThreshold at hlt
    have h := rH_pos 41 916
    rw [div_div, le_div_iff₀ (by positivity)] at hlt
    linarith

namespace FProg

open MagicRealize

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The fault-tolerant circuit on the grid** of a Clifford + `T` word whose register is read at
the end: the level `l` of the tower on the grid over the program of the word with `r` rounds of
distillation, run one location at a time, its qubits at the positions `posQ` of a square. -/
noncomputable def gftG (gl : List (RGate ι)) (r l : ℕ) :
    GSpec (gtowerQ (LQ (GQ gl r) (2 * sideQ (GQ gl r) * sideQ (GQ gl r))) l) (ι → F2) :=
  gtower (gbase (wordProg gl r) (posQ (GQ gl r)) (sideQ (GQ gl r))) l

/-- **The threshold for Hamiltonian noise on the grid with magic states**, for the number of
coupling terms at a location times their norm. -/
noncomputable def gMThreshold : ℝ := 1 / (2 * sC 41 916)

/-- The threshold on the grid with magic states is
`1 / 5510612594977603301670912`, about `2 · 10⁻²⁵`. -/
theorem gMThreshold_eq : gMThreshold = 1 / 5510612594977603301670912 := by
  unfold gMThreshold sC rD
  norm_num

/-- **The threshold theorem for Hamiltonian noise on a square grid with nearest-neighbour gates, for
Clifford + `T` words** (Gottesman, Theorem 15.5 with Sections 13.4 and 15.2.2). There is a constant
`K` such that, for `m η ≤ gMThreshold`, every word of `k` gates over `H`, `T`, `T†`, `CNOT` on
`q ≥ 1` qubits and `0 < ε ≤ 1`, there are `r` and `l` such that the circuit `gftG gl r l`, listed in
the order of its time steps, is a circuit in time steps without idle qubits, placed on the grid
with nearest-neighbour `CNOT`s, for every Hamiltonian model of it with coupling terms of norm at
most `η` and at most `m` of them at each location, wait locations and injections of raw magic states
included, and every mixed state of the bath, the outcome distribution is within `ε` of the
measurement distribution of the word on `|0…0⟩`, and it has at most `K T ^ 3 log (2 + T / ε) ^ 49`
locations, `T = k + 2 q`.

**Scope restriction:** that of `FTQCLean.FT.RoutedCP.SharpThreshold`. -/
theorem threshold_hamiltonian_cliffordT_grid : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {η : ℝ}, 0 ≤ η → ∀ {m : ℕ}, m * η ≤ gMThreshold →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (gl : List (RGate ι)) {ε : ℝ},
      0 < ε → ε ≤ 1 → ∃ r l : ℕ,
        Monotone (gftG gl r l).listed.time ∧
        (gftG gl r l).listed.spec.IsSched (gftG gl r l).listed.time ∧
        (gftG gl r l).listed.spec.IsFull (gftG gl r l).listed.time ∧
        GSpec.Placed (gftG gl r l).listed ∧
        SiteSpec.HamClose.{w} (u := True) (gftG gl r l).listed (fun _ => injOK_true _) η m
          (wordLaw gl) ε ∧
        (((gftG gl r l).listed.n + 2 : ℕ) : ℝ) ≤
          routedBound K 3 49 (gl.length + 2 * Fintype.card ι) ε := by
  obtain ⟨K, hK0, hK⟩ := threshold_hamiltonian_tower_word.{w} gridLayout fits_gridLayout
    (a := 37) (d := 3) (A := 49) (by norm_num [rF, rD]) (by norm_num) (by norm_num) (B := 135000)
    (by norm_num) (by norm_num [sC, rD])
  refine ⟨K, hK0, fun {η} hη {m} hlt ι _ _ _ gl ε hε hε1 => ?_⟩
  obtain ⟨r, l, h⟩ := hK hη (m := m) (by
    rw [gMThreshold, le_div_iff₀ (by have := sC_pos 41 916; positivity)] at hlt
    linarith) gl hε hε1
  refine ⟨r, l, h _ _ (placed_gbase _ posQ_injective posQ_lt) ?_⟩
  have h1 := lenG_add_two_le gl r
  have h2 : Fintype.card (GQ gl r) + 2 ≤ locU r gl.length (Fintype.card ι) :=
    (Nat.add_le_add_right (card_GQ_le gl r) 2).trans h1
  have h3 := sideQ_mul_le h2
  refine (gbase_coef_le (s := sideQ (GQ gl r)) (by rw [sq]; exact card_lt_sideQ.le)
    (lenG gl r)).trans ?_
  calc _ ≤ 5000 * (3 * locU r gl.length (Fintype.card ι)) ^ 3 := by
        gcongr
        rw [sq]
        omega
    _ = _ := by ring

/-- **The threshold theorem for Hamiltonian noise on a square grid with nearest-neighbour gates**,
for circuits over a finite gate set (Gottesman, Theorem 15.5 with Sections 13.4 and 15.2.2). As
`threshold_hamiltonian_cliffordT_grid`, for every circuit `c` of `n` gates of a finite family
applied to `|0…0⟩` and followed by the measurement of every qubit, with at most
`K T ^ 3 log (2 + T / ε) ^ 61` locations, `T = n + 2 q`.

**Scope restriction:** that of `FTQCLean.FT.RoutedCP.SharpThreshold`. -/
theorem threshold_hamiltonian_gateSet_grid {G : Type} [Finite G] {κ : G → Type}
    [∀ g, Fintype (κ g)] [∀ g, DecidableEq (κ g)] [∀ g, Nonempty (κ g)]
    (U : ∀ g, Matrix.unitaryGroup (κ g → F2) ℂ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {η : ℝ}, 0 ≤ η → ∀ {m : ℕ}, m * η ≤ gMThreshold →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (c : List (Σ g, κ g ↪ ι)) {ε : ℝ},
      0 < ε → ε ≤ 1 → ∃ (gl : List (RGate ι)) (r l : ℕ),
        Monotone (gftG gl r l).listed.time ∧
        (gftG gl r l).listed.spec.IsSched (gftG gl r l).listed.time ∧
        (gftG gl r l).listed.spec.IsFull (gftG gl r l).listed.time ∧
        GSpec.Placed (gftG gl r l).listed ∧
        SiteSpec.HamClose.{w} (u := True) (gftG gl r l).listed (fun _ => injOK_true _) η m
          (gateSetLaw U c) ε ∧
        (((gftG gl r l).listed.n + 2 : ℕ) : ℝ) ≤
          routedBound K 3 61 (c.length + 2 * Fintype.card ι) ε := by
  obtain ⟨K₁, hK₁, h₁⟩ := threshold_hamiltonian_cliffordT_grid.{w}
  obtain ⟨K₂, hK₂, h₂⟩ := exists_word_approx U
  obtain ⟨K, hK0, hK⟩ := routedBound_comp hK₁ hK₂ 3 49
  refine ⟨K, hK0, fun {η} hη {m} hlt ι _ _ _ c ε hε hε1 => ?_⟩
  obtain ⟨gl, hlen, hgl⟩ := h₂ c (half_pos hε)
  obtain ⟨r, l, hM, hS, hF, hP, herr, hsize⟩ := h₁ hη hlt gl (half_pos hε) (by linarith)
  refine ⟨gl, r, l, hM, hS, hF, hP, ?_,
    hsize.trans (hK c.length gl.length (Fintype.card ι) Fintype.card_pos hε hlen)⟩
  exact add_halves ε ▸ herr.trans hgl

end FProg

end MemTower

end HilbertMB
