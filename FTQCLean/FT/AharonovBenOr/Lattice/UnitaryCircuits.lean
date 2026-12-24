/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Lattice.Main
import FTQCLean.FT.AharonovBenOr.Lattice.UnitaryLayers
import QICLean.Circuit.Geometry.Graph

/-!
# Theorem 15 for unitary circuits on a lattice

Theorem 15 of Aharonov and Ben-Or, for the unitary circuits of `QICLean`: layers of arbitrary
unitary gates on disjoint cells, where the qudits are sites of a lattice and every cell is a set of
consecutive sites on a line. One layer is one time step.
-/

open Matrix Finset QuantumCircuit ManyBody

namespace FTQCLean.AharonovBenOr.Network

noncomputable section

open ComputationCode Target Entrance

namespace Lattice

variable {X T : Ports} {d w : ℕ}

/-- All unitary gates on at most `w + 1` wires, each with a direction of the lattice. -/
def segments (X : Ports) (d w : ℕ) : Alphabet X where
  Symbol := Σ k : Fin (w + 1), Fin (d + 1) ×
    Matrix.unitaryGroup (Wire (Ports.of (Fin (k.val + 1))) X) ℂ
  input g := Ports.of (Fin (g.1.val + 1))
  output g := Ports.of (Fin (g.1.val + 1))
  gate g := KrausFamily.single g.2.2.val
  complete g := by
    rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single]
    exact mem_unitaryGroup_iff'.mp g.2.2.property

/-- A gate acts on consecutive sites in its direction. -/
def segmentLines (X : Ports) (d w : ℕ) : Lines (segments X d w) d where
  dir g := g.2.1
  len g := g.1.val + 1
  source _ := Function.Embedding.refl _
  target _ := Function.Embedding.refl _
  cover _ i := .inl ⟨i, rfl⟩

/-- The sites `x, x + 1, …, x + k` in the direction `μ`. -/
def segment (x : Lattice d) (μ : Fin (d + 1)) (k : ℕ) : Set (Lattice d) :=
  Set.range fun i : Fin (k + 1) => x.shift μ (i.val : ℕ)

theorem shift_injective (x : Lattice d) (μ : Fin (d + 1)) (k : ℕ) :
    Function.Injective fun i : Fin k => x.shift μ (i.val : ℕ) := by
  intro i j h
  have h := congrFun h μ
  simp only [shift, Function.update_self, add_right_inj, Nat.cast_inj] at h
  exact Fin.ext h

/-- A unitary gate on a segment of the lattice takes one time step. -/
theorem computes_segment {A : Ports} {p : A → Lattice d} (hp : p.Injective) {x : Lattice d}
    {μ : Fin (d + 1)} {k : ℕ} (hk : k ≤ w) (h : Set.range p = segment x μ k)
    (U : Matrix.unitaryGroup (Wire A X) ℂ) :
    Computes (segmentLines X d w).shape p 1 U.val := by
  let e : A ≃ Ports.of (Fin (k + 1)) := (Equiv.ofInjective p hp).trans
    ((Set.equivOfEq h).trans (Equiv.ofInjective _ (shift_injective x μ (k + 1))).symm)
  have he : ∀ i, (p ∘ e.symm) i = x.shift μ (i.val : ℕ) := fun i =>
    (Equiv.apply_ofInjective_symm hp _).trans rfl
  let f : Wire (Ports.of (Fin (k + 1))) X ≃ Wire A X := move X e.symm
  let g : (segments X d w).Symbol := ⟨⟨k, by omega⟩, μ, GateDensity.relabel f U⟩
  let u : Script (segments X d w) (Ports.of (Fin (k + 1))) (Ports.of (Fin (k + 1))) :=
    Net.gate (G := segments X d w) () g
  have hq := hp.comp e.symm.injective
  have hu : Computes (segmentLines X d w).shape (p ∘ e.symm) 1 (GateDensity.relabel f U).val := by
    refine ⟨u, trivial, (max_self _).le, rfl, ?_,
      ⟨⟨x, he, he⟩, hq, hq, Set.mem_range_self, Set.mem_range_self⟩, fun M hM => ?_⟩
    · change 1 ≤ Fintype.card (Fin (k + 1)) * 1
      simp
    rcases hM with ⟨_, _, rfl⟩ | h
    · rfl
    cases h
  refine (hu.wires e).of_eq ?_
  rw [GateDensity.relabel_apply]
  ext y z
  exact congrArg₂ U.val (f.apply_symm_apply y).symm (f.apply_symm_apply z).symm

/-- The qudits `V` are at different sites of the lattice, and every cell is a set of at most
`w + 1` consecutive sites on a line. -/
structure OnLines {V : Type} (Γ : Geometry V) (pos : V → Lattice d) (w : ℕ) : Prop where
  injective : pos.Injective
  cells : ∀ b, ∃ x μ, ∃ k ≤ w, pos '' (Γ.cell b) = segment x μ k

/-- The windows of `m ≤ w + 1` consecutive qudits of an open chain are segments of the line. -/
theorem onLines_window (n : ℕ) {m : ℕ} (h₀ : 0 < m) (hm : m ≤ w + 1) :
    OnLines (d := 0) (Geometry.window n m) (fun i _ => (i.val : ℤ)) w where
  injective i j h := Fin.ext (Int.ofNat_inj.mp (congrFun h 0))
  cells a := by
    have ha := a.isLt
    refine ⟨fun _ => (a.val : ℤ), 0, min m (n - a.val) - 1, by omega, ?_⟩
    ext y
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨h₁, h₂⟩ := Geometry.mem_window_cell.mp (Finset.mem_coe.mp hi)
      refine ⟨⟨i.val - a.val, by omega⟩, funext fun j => ?_⟩
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) j 0
      simp only [shift, Function.update_self]
      omega
    · rintro ⟨i, rfl⟩
      have hi := i.isLt
      refine ⟨⟨a.val + i.val, by omega⟩, Finset.mem_coe.mpr (Geometry.mem_window_cell.mpr
        ⟨Nat.le_add_right _ _, by change a.val + i.val < _; omega⟩), funext fun j => ?_⟩
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) j 0
      simp only [shift, Function.update_self]
      push_cast
      rfl

variable {V : Type} [Fintype V] [DecidableEq V] {Γ : Geometry V} {pos : V → Lattice d}

theorem computes_site (x : Lattice d) (U : Matrix.unitaryGroup (Wire one X) ℂ) :
    Computes (segmentLines X d w).shape (fun _ : one => x) 1 U.val := by
  refine computes_segment (fun _ _ _ => rfl) (x := x) (μ := 0) (Nat.zero_le w) ?_ U
  have hx : x.shift 0 ((0 : ℕ) : ℤ) = x := by simp [shift]
  ext y
  constructor
  · rintro ⟨_, rfl⟩
    exact ⟨0, hx⟩
  · rintro ⟨i, rfl⟩
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
    exact ⟨(), hx.symm⟩

/-- A circuit of `L` layers of unitary gates takes `L + 1` time steps on the lattice. -/
theorem computes_layers [Nonempty V] (h : OnLines Γ pos w)
    (Ls : List (Layer Γ KrausGate (fun _ => (X : Type)) fun _ => (X : Type)))
    (hL : ∀ L ∈ Ls, L.Forall KrausGate.ev KrausFamily.IsUnitary) (i : (Circuit.seq Ls).Index) :
    Computes (A := Ports.of V) (segmentLines X d w).shape pos (1 * Ls.length + 1)
      ((Circuit.seq Ls).kraus KrausGate.ev i) := by
  have : Nonempty (Ports.of V) := ‹Nonempty V›
  refine Computes.layers (Computes.idle h.injective fun v => computes_site (pos v) 1)
    (fun L hL i => ?_) Ls hL i
  have : Nonempty (L.cells ⊕ L.Free) :=
    ((LayerBlocks.equiv L).nonempty_congr.mp this).map Sigma.fst
  refine (Computes.wires (LayerBlocks.equiv L) (Computes.blocks (LayerBlocks.ports L) _
    (h.injective.comp (LayerBlocks.equiv L).symm.injective) _ ?_)).of_eq
    (LayerBlocks.kraus_eq hL i)
  rintro (b | s)
  · obtain ⟨x, μ, k, hk, hb⟩ := h.cells b
    refine computes_segment (x := x) (μ := μ) (h.injective.comp Subtype.val_injective) hk ?_ _
    exact (Set.range_comp pos (Subtype.val : Γ.cell b → V)).trans
      ((congrArg (pos '' ·) Subtype.range_coe).trans hb)
  exact computes_site (pos s) _

/-- **Theorem 15 of Aharonov and Ben-Or for the unitary circuits of `QICLean`**, on lattices of
dimension `d + 1`. The qudits of the circuit `c` are at the sites `pos` of the lattice, and its
gates are arbitrary unitaries on at most `w + 1` consecutive sites of a line. For every `ε > 0`
there is a fault-tolerant circuit of gates from `Y`, SWAPs, waits, discards and fresh blanks on
consecutive sites, on the sites of `c` stretched by a polylogarithmic factor `N` in the direction
`0`, with polylogarithmic overhead over `n` qudits, `L + 1` time steps and `n * (L + 1)`
locations, where `L` is the number of layers of `c`. On every input word `x`, under every
adversarial local stochastic noise with rates at most `η`, its output law is within `ε` in
statistical distance of the distribution `y ↦ ‖⟨y| c |x⟩‖ ^ 2`. The threshold `η` depends on `Y`
and `d` only. -/
theorem theorem15_unitaryCircuit (Y : SetUp T) (hY : Y.Valid) (d : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ (X : Ports) [Nonempty X], ∃ O : VotingRule T X, ∀ w : ℕ,
      ∃ (C : Budget) (σ : Polylog),
      ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (Γ : Geometry V) (pos : V → Lattice d),
      OnLines Γ pos w → ∀ (c : UnitaryCircuit Γ fun _ => (X : Type)) (ε : ℝ), 0 < ε →
      let n := Fintype.card V
      let t := c.layers.length + 1
      ∃ (N : ℕ) (I A' B' : Ports) (z : Rows (latticeAlphabet Y d) I A' B') (p' : A' → Lattice d)
        (q' : B' → Lattice d) (load : (V → X) → Wire A' T) (read : Wire B' T → V → X),
        z.net.events.Nodup ∧ z.net.Timed ∧
        LaidOut (lines Y d).shape z.net (⋃ v, tile N (pos v)) p' q' ∧
        (DependsOn (A := Ports.of V) load fun v i => p' i ∈ tile N (pos v)) ∧
        (DependsOn (B := Ports.of V) read fun i v => q' i ∈ tile N (pos v)) ∧
        (∃ r, O.Reads (B := Ports.of V) r read) ∧
        0 < N ∧ (N : ℝ) ≤ σ.cost (n * t) ε ∧
        (z.net.space : ℝ) ≤ n * C.space.cost (n * t) ε ∧
        (z.net.ticks : ℝ) ≤ t * C.time.cost (n * t) ε ∧
        (z.net.events.length : ℝ) ≤ (n * t : ℕ) * C.size.cost (n * t) ε ∧
        ∀ (x : V → X) (Ω : Type) [Fintype Ω] (ν : AdvNoise (z.noisyCircuit (load x) read) Ω),
          (∀ l, ν.rate l ≤ η) → statDist ν.out (fun y => ‖c.op y x‖ ^ 2) ≤ ε := by
  obtain ⟨η, hη, h⟩ := theorem15 Y hY d
  refine ⟨η, hη, fun X _ => ?_⟩
  obtain ⟨O, h⟩ := h X
  refine ⟨O, fun w => ?_⟩
  obtain ⟨C, σ, h⟩ := h (w + 1)
  refine ⟨C, σ, fun V _ _ _ Γ pos hp c ε hε => ?_⟩
  intro n t
  let i : c.toCircuit.Index := default
  obtain ⟨u, ht, hs, hk, hv, hl, hb⟩ := computes_layers (X := X) hp c.layers c.isUnitary i
  have : Nonempty (Ports.of V) := ‹Nonempty V›
  obtain ⟨N, I, A', B', z, p', q', load, read, hz, hO, hN, hσ, hC⟩ :=
    h (segments X d w) (segmentLines X d w) (fun g => ⟨Nat.succ_pos _, g.1.isLt⟩) Unit _ _ u ht
      _ _ _ hl ε hε
  rw [one_mul] at hk hv
  have hm (P : Polylog) : P.cost u.events.length ε ≤ P.cost (n * t) ε :=
    P.cost_mono u.events_pos hv hε
  have h₀ (P : Polylog) : 0 ≤ P.cost u.events.length ε := P.cost_nonneg u.events_pos hε
  have hs : (u.space : ℝ) ≤ n := by exact_mod_cast hs
  have hv : (u.events.length : ℝ) ≤ (n * t : ℕ) := by exact_mod_cast hv
  refine ⟨N, I, A', B', z, p', q', load, read, hz.once, hz.timed, ?_, hz.input, hz.output, hO,
    hN, hσ.trans (hm _), hC.space.trans (mul_le_mul hs (hm _) (h₀ _) (Nat.cast_nonneg _)), ?_,
    hC.size.trans (mul_le_mul hv (hm _) (h₀ _) (Nat.cast_nonneg _)), fun x Ω _ ν hν => ?_⟩
  · have hr : (⋃ x ∈ Set.range pos, tile N x) = ⋃ v, tile N (pos v) := Set.biUnion_range
    exact hr ▸ hz.laid
  · have hh := hC.time
    rw [hk] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (hm _) (Nat.cast_nonneg _))
  have hh := hz.statDist_advNoise x id ν hν
  exact (congrArg (statDist ν.out) (expected_unitaryCircuit c i hb x)).symm.trans_le
    (hh.trans (half_le_self hε.le))

end Lattice

end

end FTQCLean.AharonovBenOr.Network
