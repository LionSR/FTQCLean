/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.NearestNeighbor.TwoLines.Parallel
import FTQCLean.FT.NearestNeighbor.Routed.Hamiltonian
import FTQCLean.FT.NearestNeighbor.Routed.Rates

/-!
# The threshold theorem for Hamiltonian noise with nearest-neighbour gates

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026), Theorem 15.5
(Section 15.8.3) for the fault-tolerant circuits of Section 15.2.2. The ideal circuit is on a line
(`QSpec.OnLine`), at its own time steps; the fault-tolerant circuit is a level of the tower over it
on a layout of sites that contains two lines (`LevelLayout.HostsLines`): two lines
(`hostsLines_laneLayout`) or the square lattice (`hostsLines_gridLayout`). The noise is given by a
Hamiltonian that couples the computer to one bath (`SiteSpec.HamClose`), wait locations and moves of
the qubits included.

The proof is that of Theorem 15.5 for a kit: the fault-path operators of the model are a coherent
family, Lemma 15.7 is applied level by level (`SteaneKit.cohClose_tower`), and the level `0` has one
outcome law.

## Main definitions

* `QSpec.ftLine`: the fault-tolerant circuit, listed in the order of its time steps.

## Main statements

* `SteaneKit.threshold_hamiltonian_layout`: the threshold theorem, with the size.

**Scope restriction** (as for `Kit.exists_level_statDist_of_hamModel`): the circuits have no
injection of magic states, and the readout has one law after every record of the outcomes
(`Kit.ACircuit.HasOneLaw`), as for unitary Clifford gates followed by the readout
(`hasOneLaw_of_subsingleton_op`); a circuit whose outcome is itself, in part, a random outcome
recorded before the end is not covered. Theorem 15.5 covers any circuit, with the measurements and
the classical control of Definition 10.1. A universal gate set on two lines, with injection and
distillation, is in `FTQCLean.FT.NearestNeighbor.SafeSwap.ParallelBook`, without intermediate
measurements.

The threshold rate is not optimized; Theorem 15.5 asserts only that a threshold exists. The
Hamiltonian models are those of Definition 15.2; for any dynamics of the bath the conclusion
extends by `SiteSpec.HamClose.statDist_bathEvolution_le`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definition 10.1; Sections 15.2.2, 15.2.3; Section 15.8.3, Definition 15.2, Lemma 15.7 and
Theorem 15.5.
-/

namespace HilbertMB

open HilbertStrip SteaneCh Kit MemEC

universe w

namespace MemTower

/-- **The fault-tolerant circuit of a circuit on a line**: the level `l` of the tower over `A`, its
qubits at the columns `col` of the bottom one of two lines, its `CNOT`s routed along lanes of
`H + 1` ancillas at its own steps `τ`, the two lines embedded by `e`; its locations are listed in
the order of their time steps. -/
noncomputable abbrev QSpec.ftLine {S Q Out : Type} [Fintype Q] [DecidableEq Q] {n R K G : ℕ}
    (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) (col : Q → ℕ) (H : ℕ) (E : LevelLayout S R K G)
    (e : ℕ × Bool → S) (l : ℕ) : SiteSpec S (rtowerQ R (LQ Q (H + 1)) l) Out :=
  (E.tower (A.routed (Routes.lane Q col (H + 1)) τ (e ∘ lsite col)) l).listed

/-- **The size of the level `0`**: at most `264 (H + 1) ^ 2 (D + 1) (n + q)` for `n` locations on
`q` qubits that wait for at most `D` steps. -/
theorem routed_lane_coef_le (H D n q : ℕ) :
    (4 * (H + 1) + 1) * q + n * ((7 * (H + 1) + 1) * rD (H + 1) D) ≤
      264 * ((H + 1) ^ 2 * (D + 1) * (n + q)) := by
  have h1 : (7 * (H + 1) + 1) * rD (H + 1) D ≤ 264 * ((H + 1) ^ 2 * (D + 1)) := by
    unfold rD
    nlinarith [Nat.zero_le (H * D), Nat.zero_le (H ^ 2 * D), Nat.zero_le (H ^ 2)]
  have h2 : 4 * (H + 1) + 1 ≤ 264 * ((H + 1) ^ 2 * (D + 1)) := by
    nlinarith [Nat.zero_le (H * D), Nat.zero_le (H ^ 2 * D), Nat.zero_le (H ^ 2)]
  calc _ ≤ 264 * ((H + 1) ^ 2 * (D + 1)) * q + n * (264 * ((H + 1) ^ 2 * (D + 1))) := by gcongr
    _ = _ := by ring

end MemTower

namespace SteaneKit

open MemTower ACircuit FProg

/-- **The threshold theorem for Hamiltonian noise with nearest-neighbour gates** (Gottesman,
Theorem 15.5 with Sections 15.2.2, 15.2.3), on a layout `E` of sites that contains two lines. There
is a constant `C` with the following property. Let the circuit `A` have no injections and the
outcome law `ν` after every record of its outcomes (`Kit.ACircuit.HasOneLaw`), and let it be on a
line at the steps `τ`: the qubits of a `CNOT` at most `H` columns apart, the `CNOT`s of one step
next to each other (`QSpec.OnLine`), no qubit waiting for more than `D` steps. Let
`rH K G m η ≤ 1 / 2` and `0 < ε ≤ 1`. Then there is a level `L` whose circuit has at most
`C V log (2 + V / ε) ^ a` locations, `V = (H + 1) ^ 2 (D + 1) N` for `N` locations and qubits of
`A`, such that the circuit of every level `l ≥ L`, listed in the order of its time steps, is a
circuit in time steps without idle qubits, every `CNOT` acts on neighbouring sites, a site holds one
qubit in use at a time, and for every Hamiltonian model of the circuit with coupling terms of norm
at most `η` and at most `m` of them at each location, wait locations included, and every mixed state
of the bath, the outcome distribution is within `ε` of `ν`. On two lines the threshold
`1 / (2 rH K G)` is about `3.7 · 10⁻²⁹`.

A circuit whose `CNOT`s join arbitrary qubits is on a line when it runs one location at a time,
`τ j = j`, with its qubits at distinct columns. -/
theorem threshold_hamiltonian_layout {S : Type} {R K G : ℕ} (E : LevelLayout S R K G)
    {Adj : S → S → Prop} {e : ℕ × Bool → S} {a : ℕ} (hE : E.HostsLines Adj e a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} [Fintype Out]
      [DecidableEq Out] {A : QSpec Q n Out} (hA : A.NoInj) {ν : Out → ℝ},
      (circOf (u := False) A (injOK_of_noInj hA)).HasOneLaw ν → IsProbDist ν →
      ∀ {τ : Fin (n + 2) → ℕ} {col : Q → ℕ} {H : ℕ}, A.OnLine τ col H → ∀ {D : ℕ},
      (∀ j q, q ∈ A.blk j → A.gap τ j q ≤ D) →
      ∀ {η : ℝ}, 0 ≤ η → ∀ {m : ℕ}, rH K G * (m * η) ≤ 1 / 2 → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∃ L, (((A.ftLine τ col H E e L).n + 2 : ℕ) : ℝ) ≤
          polyBound C a ((H + 1) ^ 2 * (D + 1) * (n + 2 + Fintype.card Q)) ε ∧
        ∀ l ≥ L, ∃ hT : (A.ftLine τ col H E e l).spec.NoInj,
          Monotone (A.ftLine τ col H E e l).time ∧
          (A.ftLine τ col H E e l).spec.IsSched (A.ftLine τ col H E e l).time ∧
          (A.ftLine τ col H E e l).spec.IsFull (A.ftLine τ col H E e l).time ∧
          (A.ftLine τ col H E e l).Placed Adj ∧
          SiteSpec.HamClose.{w} (u := False) (A.ftLine τ col H E e l) (injOK_of_noInj hT) η m
            ν ε := by
  have hC1 : (1 : ℝ) ≤ rH K G := Nat.one_le_cast.2 (Nat.cast_pos.1 (rH_pos K G))
  obtain ⟨C, hC0, hC⟩ := exists_level_polyBound hC1 (B := 2640) (by norm_num) (one_le_rF R K G)
    hE.size_le
  refine ⟨C, hC0, fun {Q} _ _ {n Out} _ _ {A} hA {ν} hP hν {τ col H} hL {D} hD {η} hη {m} hlt {ε}
    hε hε1 => ?_⟩
  have hp : (0 : ℝ) ≤ m * η := mul_nonneg m.cast_nonneg hη
  have hPl : (A.routed (Routes.lane Q col (H + 1)) τ (e ∘ lsite col)).Placed Adj :=
    SiteSpec.Placed.mapSite hL.placed_routed hE.inj hE.adj
  unfold QSpec.ftLine
  generalize Routes.lane Q col (H + 1) = rt at hPl ⊢
  generalize e ∘ lsite col = site at hPl ⊢
  set X := (4 * (H + 1) + 1) * Fintype.card Q + (n + 2) * ((7 * (H + 1) + 1) * rD (H + 1) D)
    with hX
  have hX' : (X : ℝ) ≤ 264 * ((H + 1) ^ 2 * (D + 1) * (n + 2 + Fintype.card Q) : ℕ) := by
    exact_mod_cast routed_lane_coef_le H D (n + 2) (Fintype.card Q)
  obtain ⟨L, hL', hs⟩ := hC hp hlt (V := (H + 1) ^ 2 * (D + 1) * (n + 2 + Fintype.card Q))
    (Nat.mul_pos (by positivity) (by omega)) (X := 10 * X) (by positivity) (by linarith) hε hε1
  have hS₀ := QSpec.isSched_routed hL.sched rt site
  have hF₀ := QSpec.isFull_routed hL.sched rt site
  have hSl := E.isSched_tower hS₀
  refine ⟨L, ?_, fun l hl => ⟨SiteSpec.noInj_listed (E.noInj_tower (noInj_routed hA rt τ site) l),
    SiteSpec.monotone_listed _, SiteSpec.isSched_listed (hSl l),
    SiteSpec.isFull_listed (hSl l) (E.isFull_tower hS₀ hF₀ l),
    SiteSpec.placed_listed (hSl l) (LevelLayout.placed_tower hE.fits hS₀ hPl l), ?_⟩⟩
  · refine le_trans ?_ hs
    have h1 := (Nat.le_add_right _ _).trans ((E.tower_card_le hS₀ hF₀ L).trans
      (Nat.mul_le_mul_left _ (QSpec.routed_card_le hL.sched hD rt site)))
    refine (Nat.cast_le.2 h1).trans ?_
    rw [Nat.cast_mul, Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num))
      (by positivity)
  · refine fun H _ _ _ _ _ _ hM hη hm _ ρ => (cohClose_tower_of_hasOneLaw E hA hP hν hL.sched hD rt
      site hp (by linarith) hε1 ?_).statDist_of_isRegular hM hη hm ρ
    have h1 := hL' l hl
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.le_add_left _ _)) ?_).trans
      ((le_div_iff₀ (by norm_num)).2 ((le_of_eq (by ring)).trans h1))
    exact mul_nonneg (by positivity) (pow_nonneg (mul_nonneg (rH_pos K G).le hp) _)

end SteaneKit

end HilbertMB
