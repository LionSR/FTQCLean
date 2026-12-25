/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.PhysicalNoise
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.SharedNoise
import FTQCLean.FT.AharonovBenOr.Computation.Layout.Layers

/-!
# Theorem 14 for layered circuits of arbitrary gates

Theorem 14 of Aharonov and Ben-Or for source circuits of any alphabet of gates on a bounded
number of qudits, and for the circuits of `QICLean`: layers of arbitrary trace-preserving gates on
disjoint cells of at most `w + 1` qudits, for example unitaries, measurements, resets and noise.
One layer is one time step. The gates of a layer do not depend on earlier measurement outcomes,
except through the qudits. Unitary circuits are the special case `theorem14_unitaryCircuit`.
-/

open Matrix Finset QuantumCircuit ManyBody

namespace FTQCLean.AharonovBenOr.Network

noncomputable section

open ComputationCode Target Entrance SupportedChannel

attribute [local instance] TwoBlockSumBoundary.PolynomialFrame.Thirteen.prime

variable {T : Ports}

/-- **Theorem 14 of Aharonov and Ben-Or for every bounded source alphabet.** Every universal gate
set `Y` has a threshold `μ > 0` and a reading rule `V` such that, for every bound `b`, the circuits
of any alphabet `K` of gates on `1` to `b` qudits have simulations over `Y` with
polylogarithmic overhead, whose output is within `ε` of the ideal one for noise of strength at most
`μ`. The space is counted against the space of the source circuit. -/
theorem theorem14_bounded {Y : SetUp T} (hw : Y.Valid) :
    ∃ (μ : ℝ) (V : VotingRule T T), 0 < μ ∧ ∀ b : ℕ, ∃ C : Launch.Cost,
      ∀ K : Alphabet T, K.Bounded b →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B), u.Timed →
      ∀ ε : ℝ, 0 < ε →
        ∃ z : Seam.Panel (alphabet Y) A B,
          (∃ r, V.Reads r z.read) ∧ C.Holds u z ε ∧ Launch.Physical z u μ ε := by
  obtain ⟨_, _, _, h, _⟩ := PolynomialBase.Thirteen.exists_code two_pos
  let _ := h.sites
  let _ := hw.alphabet_size
  obtain ⟨Z, _, hz⟩ := h.theorem14_selected_hardware PolynomialBase.letters_finite le_rfl
  obtain ⟨g, a, D, hp, hall⟩ := hz T _ (Alphabet.universal_target hw)
  refine ⟨D.threshold, Transit.rule Z g a, hp, fun b => ?_⟩
  obtain ⟨w, d, C, ha⟩ := hall b
  refine ⟨C, fun K hK J A B _ _ u ht ε he => ?_⟩
  obtain ⟨⟨z, hb⟩, hh⟩ := ha K hK J A B u ht ε he
  obtain ⟨hc, hm⟩ := hh z hb
  exact ⟨z, hb.reads, hc, hm⟩

/-- **Theorem 14 of Aharonov and Ben-Or for source qudits of any dimension.** Every universal gate
set `Y` on the letters `T` has a threshold `μ > 0` and a reading rule `R` such that, for every
alphabet `X` of the source qudits, one encoding `a` of a letter of `X` by `|X|` letters of `T`
serves all circuits: for every bound `b`, the circuits of any alphabet `K` of gates on `1` to
`b` qudits of `X` have simulations `z` over `Y`, with polylogarithmic overhead counted against
the encoded circuit `a.expand u`, which has the events and the time steps of `u`. The input `x`
is loaded as `a.load x`, the output is read by `R` and decoded letter by letter by `a.read`, and
the result is within `ε` of the ideal output of `u` under noise of strength at most `μ`. -/
theorem theorem14_dimensions {Y : SetUp T} (hw : Y.Valid) :
    ∃ (μ : ℝ) (R : VotingRule T T), 0 < μ ∧ ∀ (X : Ports) [Nonempty X],
      ∃ a : Adapter X (words X T), ∀ b : ℕ, ∃ C : Launch.Cost,
      ∀ K : Alphabet X, K.Bounded b →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B), u.Timed →
      ∀ ε : ℝ, 0 < ε →
        ∃ z : Seam.Panel (alphabet Y) (grid A X) (grid B X),
          (∃ r, R.Reads r z.read) ∧ C.Holds (a.expand u) z ε ∧
          (a.expand u).events = u.events ∧ (a.expand u).ticks = u.ticks ∧
          ∀ (x : Wire A X) (O : Type) [Fintype O] [DecidableEq O] (f : Wire B X → O),
            (∀ (Ω : Type) [Fintype Ω] (p : FaultRecordLaw z.rows.net.Live Ω),
              (∀ i, p.rates i ≤ μ) → ∀ d : ∀ F, Ω → z.rows.Strategy F,
              let out := z.rows.law (a.load x ∘ z.source) (f ∘ a.read ∘ z.read) p d
              IsProbDist out ∧ variation out (expected u x f) ≤ ε) ∧
            (∀ η : ℝ, 0 ≤ η → η < μ →
              ∀ d : PostGate (alphabet Y) z.names, d.Within η →
              let out := z.rows.net.noisy d.after (density (a.load x ∘ z.source))
                (f ∘ a.read ∘ z.read)
              IsProbDist out ∧ variation out (expected u x f) ≤ ε) := by
  obtain ⟨μ, R, hμ, h⟩ := theorem14_bounded hw
  have ht : Nontrivial T := (Alphabet.universal_target hw).dimension
  refine ⟨μ, R, hμ, fun X _ => ?_⟩
  obtain ⟨a⟩ := TwoBlockSumBoundary.PolynomialFrame.Thirteen.indicator_adapter X T ht
  refine ⟨a, fun b => ?_⟩
  obtain ⟨C, hC⟩ := h (b * Fintype.card X)
  refine ⟨C, fun K hK J A B _ _ u hu ε hε => ?_⟩
  obtain ⟨z, hr, hc, hp⟩ :=
    hC _ (a.bounded hK) J (grid A X) (grid B X) (a.expand u) ((a.timed u).mpr hu) ε hε
  refine ⟨z, hr, hc, a.events u, a.ticks u, fun x O _ _ f => ?_⟩
  obtain ⟨h₁, h₂⟩ := hp (a.load x) O (f ∘ a.read)
  rw [a.expected u x f] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- All trace-preserving gates on at most `w + 1` wires. -/
def cells (X : Ports) (w : ℕ) : Alphabet X where
  Symbol := Σ k : Fin (w + 1),
    Σ r : ℕ, { K : Fin r → Act X (Ports.of (Fin (k.val + 1))) (Ports.of (Fin (k.val + 1))) //
      Kraus.IsTP K }
  input g := Ports.of (Fin (g.1.val + 1))
  output g := Ports.of (Fin (g.1.val + 1))
  gate g := ⟨Fin g.2.1, g.2.2.val⟩
  complete g := g.2.2.property

theorem cells_bounded (X : Ports) (w : ℕ) : (cells X w).Bounded (w + 1) := fun g => by
  change 0 < arity (Ports.of (Fin (g.1.val + 1))) (Ports.of (Fin (g.1.val + 1))) ∧
    arity (Ports.of (Fin (g.1.val + 1))) (Ports.of (Fin (g.1.val + 1))) ≤ w + 1
  rw [arity, max_self]
  change 0 < Fintype.card (Fin (g.1.val + 1)) ∧ Fintype.card (Fin (g.1.val + 1)) ≤ w + 1
  rw [Fintype.card_fin]
  have := g.1.isLt
  omega

/-- Gates of `cells` at any sites. -/
abbrev Cells.anywhere (X : Ports) (w : ℕ) (Z : Type) : Shape (cells X w) Z := fun _ _ _ => True

/-- A trace-preserving gate on at most `w + 1` wires takes one time step. -/
theorem computes_cell {X A : Ports} {w : ℕ} {Z : Type} {p : A → Z} (hp : p.Injective)
    (hA : 0 < Fintype.card A) (hw : Fintype.card A ≤ w + 1) {K : Device X A A} (hK : K.IsTP) :
    Computes (Cells.anywhere X w Z) p 1 K := by
  set k := Fintype.card A - 1
  let e : A ≃ Ports.of (Fin (k + 1)) := Fintype.equivFinOfCardEq (by omega)
  let f : Wire (Ports.of (Fin (k + 1))) X ≃ Wire A X := move X e.symm
  let a := Fintype.equivFin K.Index
  let g : (cells X w).Symbol := ⟨⟨k, by omega⟩, Fintype.card K.Index,
    fun i => (K.reindex f f).op (a.symm i),
    (Equiv.sum_comp a.symm fun i => ((K.reindex f f).op i)ᴴ * (K.reindex f f).op i).trans
      (hK.reindex f f)⟩
  let u : Script (cells X w) (Ports.of (Fin (k + 1))) (Ports.of (Fin (k + 1))) :=
    Net.gate (G := cells X w) () g
  have hq := hp.comp e.symm.injective
  have hu : Computes (Cells.anywhere X w Z) (p ∘ e.symm) 1 (K.reindex f f) := by
    refine ⟨u, trivial, (max_self _).le, rfl, ?_,
      ⟨trivial, hq, hq, Set.mem_range_self, Set.mem_range_self⟩, a,
      fun i => congrArg (K.reindex f f).op (a.symm_apply_apply i)⟩
    change 1 ≤ Fintype.card (Fin (k + 1)) * 1
    simp
  refine (hu.wires e).of_same ⟨Equiv.refl _, fun i => ?_⟩
  ext y z
  exact congrArg₂ (K.op i) (f.apply_symm_apply y) (f.apply_symm_apply z)

/-- **Theorem 14 of Aharonov and Ben-Or for the layered circuits of `QICLean`.** Every universal
gate set `Y` has a threshold `μ > 0` such that a circuit of `L` layers `Ls` of arbitrary
trace-preserving gates, each on a cell of `1` to `w + 1` qudits, has, for every `ε > 0`, a
fault-tolerant circuit over `Y` with polylogarithmic overhead over `n` qudits, `t = L + 1` time
steps and `n t` locations. On every input word `x`, under every adversarial local stochastic
noise with rates at most `μ`, its output law is within `ε` in statistical distance of the
distribution `y ↦ ⟨y| E(|x⟩⟨x|) |y⟩`, where `E` is the channel of the circuit; under noise with
exponentially decaying correlations of constant `c` and rates at most `μ`, within `(2 c + 1) ε`;
and in variation distance within `ε` when after every gate a channel at diamond distance at most
`δ` from the identity acts on every output wire, with `maxPorts Y * δ < μ`
(`theorem14_onWires`). -/
theorem theorem14_layeredCircuit {Y : SetUp T} (hw : Y.Valid) :
    ∃ (μ : ℝ) (R : VotingRule T T), 0 < μ ∧ ∀ w : ℕ, ∃ C : Launch.Cost,
      ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (Γ : Geometry V)
        (Ls : List (Layer Γ KrausGate (fun _ => (T : Type)) fun _ => (T : Type))),
      (∀ L ∈ Ls, L.Forall KrausGate.ev KrausFamily.IsTP) →
      (∀ L ∈ Ls, ∀ b ∈ L.cells, 0 < (Γ.cell b).card ∧ (Γ.cell b).card ≤ w + 1) →
      ∀ ε : ℝ, 0 < ε →
        let n := Fintype.card V
        let t := Ls.length + 1
        ∃ z : Seam.Panel (alphabet Y) (Ports.of V) (Ports.of V),
          z.rows.net.events.Nodup ∧ z.rows.net.Timed ∧
          (z.rows.net.space : ℝ) ≤ n * C.program.space.cost (n * t) ε ∧
          (z.rows.net.ticks : ℝ) ≤ t * C.program.time.cost (n * t) ε ∧
          (z.rows.net.events.length : ℝ) ≤ (n * t : ℕ) * C.program.size.cost (n * t) ε ∧
          (Fintype.card z.pins : ℝ) ≤ n * C.input.cost (n * t) ε ∧
          (Fintype.card z.outputs : ℝ) ≤ n * C.output.cost (n * t) ε ∧
          (∃ r, R.Reads r z.read) ∧
          ∀ x : V → T, let law := fun y =>
            (((Circuit.seq Ls).krausFamily KrausGate.ev).map (single x x 1) y y).re
          (∀ (I : Type) [Fintype I] (ν : AdvNoise (z.rows.noisyCircuit (x ∘ z.source) z.read) I),
            (∀ l, ν.rate l ≤ μ) → totalVariationDistance ν.out law ≤ ε) ∧
          (∀ (I : Type) [Fintype I] (c : ℝ) (p : z.rows.net.Live → ℝ)
            (ν : CorrelatedNoise (z.rows.noisyCircuit (x ∘ z.source) z.read) I c p),
            (∀ l, 0 ≤ p l) → (∀ l, p l ≤ 1) → (∀ l, p l ≤ μ) →
            totalVariationDistance ν.out law ≤ (2 * c + 1) * ε) ∧
          ∀ (K : z.names → ∀ g : (alphabet Y).Symbol, (alphabet Y).output g → KrausFamily T T)
            (hK : ∀ j g b, (K j g b).IsTP) (δ : ℝ), 0 ≤ δ → maxPorts Y * δ < μ →
            (∀ j g b, IndependentNoise.diamondNorm ((K j g b).map - LinearMap.id) ≤ δ) →
            let out := z.rows.net.noisy (PostGate.onWires K hK).after (density (x ∘ z.source))
              z.read
            IsProbDist out ∧ variation out law ≤ ε := by
  obtain ⟨μ, R, hμ, h⟩ := theorem14_bounded hw
  refine ⟨μ, R, hμ, fun w => ?_⟩
  obtain ⟨C, hC⟩ := h (w + 1)
  refine ⟨C, fun V _ _ _ Γ Ls hL hΓ ε hε => ?_⟩
  intro n t
  have : Nonempty (Ports.of V) := ‹Nonempty V›
  obtain ⟨u, ht, hs, hk, hv, -, hb⟩ := Computes.circuit (σ := Cells.anywhere T w V)
    Function.injective_id (fun v K hK => computes_cell (fun _ _ _ => rfl) Fintype.card_pos (by
      change Fintype.card Unit ≤ w + 1
      simp) hK) Ls hL fun L hL b hb K hK => computes_cell Subtype.val_injective
      ((Fintype.card_coe (Γ.cell b)).symm ▸ (hΓ L hL b hb).1)
      ((Fintype.card_coe (Γ.cell b)).symm ▸ (hΓ L hL b hb).2) hK
  rw [one_mul] at hk hv
  obtain ⟨z, h₈, hc, hz⟩ := hC (cells T w) (cells_bounded T w) Unit _ _ u ht ε hε
  have hm (P : Entrance.Polylog) : P.cost u.events.length ε ≤ P.cost (n * t) ε :=
    P.cost_mono u.events_pos hv hε
  have h₀ (P : Entrance.Polylog) : 0 ≤ P.cost u.events.length ε := P.cost_nonneg u.events_pos hε
  have hs : (u.space : ℝ) ≤ n := by exact_mod_cast hs
  have hv : (u.events.length : ℝ) ≤ (n * t : ℕ) := by exact_mod_cast hv
  refine ⟨z, hc.once, hc.timed,
    hc.work.space.trans (mul_le_mul hs (hm _) (h₀ _) (Nat.cast_nonneg _)), ?_,
    hc.work.size.trans (mul_le_mul hv (hm _) (h₀ _) (Nat.cast_nonneg _)),
    hc.pins.trans (mul_le_mul_of_nonneg_left (hm _) (Nat.cast_nonneg _)),
    hc.endPins.trans (mul_le_mul_of_nonneg_left (hm _) (Nat.cast_nonneg _)), h₈,
    fun x => ⟨fun I _ ν hν => ?_, fun I _ c p ν hp₀ hp₁ hp => ?_,
      fun K hK δ hδ hδμ hd => ?_⟩⟩
  · have hh := hc.work.time
    rw [hk] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (hm _) (Nat.cast_nonneg _))
  all_goals have hl := (hb.expected x).trans (law_eq_map _ x)
  · exact (congrArg (totalVariationDistance ν.out) hl).symm.trans_le (hz.statDist_advNoise x id ν
      hν)
  · exact (congrArg (totalVariationDistance ν.out) hl).symm.trans_le
      (hz.statDist_correlatedNoise x id ν hp₀ hp₁ hp)
  have hh := (hz x (V → T) id).2 (maxPorts Y * δ) (by positivity) hδμ _
    (PostGate.onWires_within hK hδ hd (output_card_le Y))
  obtain ⟨h₁, h₂⟩ := hh
  exact ⟨h₁, hl ▸ h₂⟩

/-- **Theorem 14 of Aharonov and Ben-Or for the unitary circuits of `QICLean`.** Every universal
gate set `Y` has a threshold `μ > 0` such that a circuit `c` of `L` layers of arbitrary
unitaries, each on a cell of `1` to `w + 1` qudits, has, for every `ε > 0`, a fault-tolerant
circuit over `Y` with polylogarithmic overhead over `n` qudits, `t = L + 1` time steps and `n t`
locations. On every input word `x`, under every adversarial local stochastic noise with rates at
most `μ`, its output law is within `ε` in statistical distance of the distribution `y ↦ ‖⟨y| c
|x⟩‖ ^ 2`; under noise with exponentially decaying correlations of constant `c` and rates at
most `μ`, within `(2 c + 1) ε`; and in variation distance within `ε` under noise on every wire,
as in `theorem14_layeredCircuit`. -/
theorem theorem14_unitaryCircuit {Y : SetUp T} (hw : Y.Valid) :
    ∃ (μ : ℝ) (R : VotingRule T T), 0 < μ ∧ ∀ w : ℕ, ∃ C : Launch.Cost,
      ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (Γ : Geometry V)
        (c : UnitaryCircuit Γ fun _ => (T : Type)),
      (∀ L ∈ c.layers, ∀ b ∈ L.cells, 0 < (Γ.cell b).card ∧ (Γ.cell b).card ≤ w + 1) →
      ∀ ε : ℝ, 0 < ε →
        let n := Fintype.card V
        let t := c.layers.length + 1
        ∃ z : Seam.Panel (alphabet Y) (Ports.of V) (Ports.of V),
          z.rows.net.events.Nodup ∧ z.rows.net.Timed ∧
          (z.rows.net.space : ℝ) ≤ n * C.program.space.cost (n * t) ε ∧
          (z.rows.net.ticks : ℝ) ≤ t * C.program.time.cost (n * t) ε ∧
          (z.rows.net.events.length : ℝ) ≤ (n * t : ℕ) * C.program.size.cost (n * t) ε ∧
          (Fintype.card z.pins : ℝ) ≤ n * C.input.cost (n * t) ε ∧
          (Fintype.card z.outputs : ℝ) ≤ n * C.output.cost (n * t) ε ∧
          (∃ r, R.Reads r z.read) ∧
          ∀ x : V → T,
          (∀ (I : Type) [Fintype I] (ν : AdvNoise (z.rows.noisyCircuit (x ∘ z.source) z.read) I),
            (∀ l, ν.rate l ≤ μ) → totalVariationDistance ν.out (fun y => ‖c.op y x‖ ^ 2) ≤ ε) ∧
          (∀ (I : Type) [Fintype I] (κ : ℝ) (p : z.rows.net.Live → ℝ)
            (ν : CorrelatedNoise (z.rows.noisyCircuit (x ∘ z.source) z.read) I κ p),
            (∀ l, 0 ≤ p l) → (∀ l, p l ≤ 1) → (∀ l, p l ≤ μ) →
            totalVariationDistance ν.out (fun y => ‖c.op y x‖ ^ 2) ≤ (2 * κ + 1) * ε) ∧
          ∀ (K : z.names → ∀ g : (alphabet Y).Symbol, (alphabet Y).output g → KrausFamily T T)
            (hK : ∀ j g b, (K j g b).IsTP) (δ : ℝ), 0 ≤ δ → maxPorts Y * δ < μ →
            (∀ j g b, IndependentNoise.diamondNorm ((K j g b).map - LinearMap.id) ≤ δ) →
            let out := z.rows.net.noisy (PostGate.onWires K hK).after (density (x ∘ z.source))
              z.read
            IsProbDist out ∧ variation out (fun y => ‖c.op y x‖ ^ 2) ≤ ε := by
  obtain ⟨μ, R, hμ, h⟩ := theorem14_layeredCircuit hw
  refine ⟨μ, R, hμ, fun w => ?_⟩
  obtain ⟨C, h⟩ := h w
  refine ⟨C, fun V _ _ _ Γ c hΓ ε hε => ?_⟩
  obtain ⟨z, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ :=
    h V Γ c.layers (fun L hL => (c.isUnitary L hL).mono fun _ hK => hK.isTP) hΓ ε hε
  refine ⟨z, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, fun x => ?_⟩
  have hl := ((law_eq_map _ x).symm).trans (funext fun y => law_unitaryCircuit c y x)
  refine ⟨fun I _ ν hν => (congrArg (totalVariationDistance ν.out) hl).symm.trans_le ((h₉ x).1 I ν
      hν),
    fun I _ κ p ν hp₀ hp₁ hp => (congrArg (totalVariationDistance ν.out) hl).symm.trans_le
      ((h₉ x).2.1 I κ p ν hp₀ hp₁ hp), fun K hK δ hδ hδμ hd => ?_⟩
  have hh := (h₉ x).2.2 K hK δ hδ hδμ hd
  obtain ⟨h₁, h₂⟩ := hh
  exact ⟨h₁, hl ▸ h₂⟩

/-- **Theorem 14 of Aharonov and Ben-Or for the layered circuits of `QICLean` on qudits of any
dimension.** As `theorem14_layeredCircuit`, for circuits on qudits with the letters `X`: every
universal gate set `Y` on the letters `T` has a threshold `μ > 0` and a reading rule `R`, and for
every `X` one encoding `a` of a letter of `X` by `|X|` letters of `T` serves all circuits. The input
word `x` is loaded as `a.load x`, and the output read by `R` is decoded letter by letter by
`a.read`. The bounds on space, input and output carry the factor `m = |X|`. -/
theorem theorem14_layeredCircuit_dimensions {Y : SetUp T} (hw : Y.Valid) :
    ∃ (μ : ℝ) (R : VotingRule T T), 0 < μ ∧ ∀ (X : Ports) [Nonempty X],
      ∃ a : Adapter X (words X T), ∀ w : ℕ, ∃ C : Launch.Cost,
      ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (Γ : Geometry V)
        (Ls : List (Layer Γ KrausGate (fun _ => (X : Type)) fun _ => (X : Type))),
      (∀ L ∈ Ls, L.Forall KrausGate.ev KrausFamily.IsTP) →
      (∀ L ∈ Ls, ∀ b ∈ L.cells, 0 < (Γ.cell b).card ∧ (Γ.cell b).card ≤ w + 1) →
      ∀ ε : ℝ, 0 < ε →
        let n := Fintype.card V
        let m := Fintype.card X
        let t := Ls.length + 1
        ∃ z : Seam.Panel (alphabet Y) (grid (Ports.of V) X) (grid (Ports.of V) X),
          z.rows.net.events.Nodup ∧ z.rows.net.Timed ∧
          (z.rows.net.space : ℝ) ≤ (n * m : ℕ) * C.program.space.cost (n * t) ε ∧
          (z.rows.net.ticks : ℝ) ≤ t * C.program.time.cost (n * t) ε ∧
          (z.rows.net.events.length : ℝ) ≤ (n * t : ℕ) * C.program.size.cost (n * t) ε ∧
          (Fintype.card z.pins : ℝ) ≤ (n * m : ℕ) * C.input.cost (n * t) ε ∧
          (Fintype.card z.outputs : ℝ) ≤ (n * m : ℕ) * C.output.cost (n * t) ε ∧
          (∃ r, R.Reads r z.read) ∧
          ∀ x : V → X, let law := fun y =>
            (((Circuit.seq Ls).krausFamily KrausGate.ev).map (single x x 1) y y).re
          (∀ (I : Type) [Fintype I]
            (ν : AdvNoise (z.rows.noisyCircuit (a.load x ∘ z.source) (a.read ∘ z.read)) I),
            (∀ l, ν.rate l ≤ μ) → totalVariationDistance ν.out law ≤ ε) ∧
          (∀ (I : Type) [Fintype I] (c : ℝ) (p : z.rows.net.Live → ℝ)
            (ν : CorrelatedNoise (z.rows.noisyCircuit (a.load x ∘ z.source) (a.read ∘ z.read))
              I c p),
            (∀ l, 0 ≤ p l) → (∀ l, p l ≤ 1) → (∀ l, p l ≤ μ) →
            totalVariationDistance ν.out law ≤ (2 * c + 1) * ε) ∧
          ∀ (K : z.names → ∀ g : (alphabet Y).Symbol, (alphabet Y).output g → KrausFamily T T)
            (hK : ∀ j g b, (K j g b).IsTP) (δ : ℝ), 0 ≤ δ → maxPorts Y * δ < μ →
            (∀ j g b, IndependentNoise.diamondNorm ((K j g b).map - LinearMap.id) ≤ δ) →
            let out := z.rows.net.noisy (PostGate.onWires K hK).after
              (density (a.load x ∘ z.source)) (a.read ∘ z.read)
            IsProbDist out ∧ variation out law ≤ ε := by
  obtain ⟨μ, R, hμ, h⟩ := theorem14_bounded hw
  have hT : Nontrivial T := (Alphabet.universal_target hw).dimension
  refine ⟨μ, R, hμ, fun X _ => ?_⟩
  obtain ⟨a⟩ := TwoBlockSumBoundary.PolynomialFrame.Thirteen.indicator_adapter X T hT
  refine ⟨a, fun w => ?_⟩
  obtain ⟨C, hC⟩ := h ((w + 1) * Fintype.card X)
  refine ⟨C, fun V _ _ _ Γ Ls hL hΓ ε hε => ?_⟩
  intro n m t
  have : Nonempty (Ports.of V) := ‹Nonempty V›
  obtain ⟨u, ht, hs, hk, hv, -, hb⟩ := Computes.circuit (σ := Cells.anywhere X w V)
    Function.injective_id (fun v K hK => computes_cell (fun _ _ _ => rfl) Fintype.card_pos (by
      change Fintype.card Unit ≤ w + 1
      simp) hK) Ls hL fun L hL b hb K hK => computes_cell Subtype.val_injective
      ((Fintype.card_coe (Γ.cell b)).symm ▸ (hΓ L hL b hb).1)
      ((Fintype.card_coe (Γ.cell b)).symm ▸ (hΓ L hL b hb).2) hK
  rw [one_mul] at hk hv
  obtain ⟨z, h₈, hc, hz⟩ := hC _ (a.bounded (cells_bounded X w)) Unit _ _ (a.expand u)
    ((a.timed u).mpr ht) ε hε
  have hev : (a.expand u).events.length = u.events.length := by rw [a.events]
  have hm (P : Entrance.Polylog) : P.cost (a.expand u).events.length ε ≤ P.cost (n * t) ε :=
    hev ▸ P.cost_mono u.events_pos hv hε
  have h₀ (P : Entrance.Polylog) : 0 ≤ P.cost (a.expand u).events.length ε :=
    hev ▸ P.cost_nonneg u.events_pos hε
  have hgrid : Fintype.card (grid (Ports.of V) X) = n * m := Fintype.card_prod _ _
  have hs : ((a.expand u).space : ℝ) ≤ (n * m : ℕ) := by
    rw [a.space]
    exact_mod_cast Nat.mul_le_mul_right _ hs
  have hv' : ((a.expand u).events.length : ℝ) ≤ (n * t : ℕ) := by
    rw [hev]
    exact_mod_cast hv
  refine ⟨z, hc.once, hc.timed,
    hc.work.space.trans (mul_le_mul hs (hm _) (h₀ _) (Nat.cast_nonneg _)), ?_,
    hc.work.size.trans (mul_le_mul hv' (hm _) (h₀ _) (Nat.cast_nonneg _)), ?_, ?_, h₈,
    fun x => ⟨fun I _ ν hν => ?_, fun I _ c p ν hp₀ hp₁ hp => ?_,
      fun K hK δ hδ hδμ hd => ?_⟩⟩
  · have hh := hc.work.time
    rw [a.ticks, hk] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (hm _) (Nat.cast_nonneg _))
  · have hh := hc.pins
    rw [hgrid] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (hm _) (Nat.cast_nonneg _))
  · have hh := hc.endPins
    rw [hgrid] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (hm _) (Nat.cast_nonneg _))
  all_goals have hl := ((a.expected u x id).trans (hb.expected x)).trans (law_eq_map _ x)
  · exact (congrArg (totalVariationDistance ν.out) hl).symm.trans_le (hz.statDist_advNoise (a.load
      x) a.read ν hν)
  · exact (congrArg (totalVariationDistance ν.out) hl).symm.trans_le
      (hz.statDist_correlatedNoise (a.load x) a.read ν hp₀ hp₁ hp)
  have hh := (hz (a.load x) (V → X) a.read).2 (maxPorts Y * δ) (by positivity) hδμ _
    (PostGate.onWires_within hK hδ hd (output_card_le Y))
  obtain ⟨h₁, h₂⟩ := hh
  exact ⟨h₁, hl ▸ h₂⟩

/-- **Theorem 14 of Aharonov and Ben-Or for the unitary circuits of `QICLean` on qudits of any
dimension.** As `theorem14_unitaryCircuit`, for circuits on qudits with the letters `X`, loaded and
read through one encoding `a` as in `theorem14_layeredCircuit_dimensions`; the ideal output law is
`y ↦ ‖⟨y| c |x⟩‖ ^ 2`. -/
theorem theorem14_unitaryCircuit_dimensions {Y : SetUp T} (hw : Y.Valid) :
    ∃ (μ : ℝ) (R : VotingRule T T), 0 < μ ∧ ∀ (X : Ports) [Nonempty X],
      ∃ a : Adapter X (words X T), ∀ w : ℕ, ∃ C : Launch.Cost,
      ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (Γ : Geometry V)
        (c : UnitaryCircuit Γ fun _ => (X : Type)),
      (∀ L ∈ c.layers, ∀ b ∈ L.cells, 0 < (Γ.cell b).card ∧ (Γ.cell b).card ≤ w + 1) →
      ∀ ε : ℝ, 0 < ε →
        let n := Fintype.card V
        let m := Fintype.card X
        let t := c.layers.length + 1
        ∃ z : Seam.Panel (alphabet Y) (grid (Ports.of V) X) (grid (Ports.of V) X),
          z.rows.net.events.Nodup ∧ z.rows.net.Timed ∧
          (z.rows.net.space : ℝ) ≤ (n * m : ℕ) * C.program.space.cost (n * t) ε ∧
          (z.rows.net.ticks : ℝ) ≤ t * C.program.time.cost (n * t) ε ∧
          (z.rows.net.events.length : ℝ) ≤ (n * t : ℕ) * C.program.size.cost (n * t) ε ∧
          (Fintype.card z.pins : ℝ) ≤ (n * m : ℕ) * C.input.cost (n * t) ε ∧
          (Fintype.card z.outputs : ℝ) ≤ (n * m : ℕ) * C.output.cost (n * t) ε ∧
          (∃ r, R.Reads r z.read) ∧
          ∀ x : V → X,
          (∀ (I : Type) [Fintype I]
            (ν : AdvNoise (z.rows.noisyCircuit (a.load x ∘ z.source) (a.read ∘ z.read)) I),
            (∀ l, ν.rate l ≤ μ) → totalVariationDistance ν.out (fun y => ‖c.op y x‖ ^ 2) ≤ ε) ∧
          (∀ (I : Type) [Fintype I] (κ : ℝ) (p : z.rows.net.Live → ℝ)
            (ν : CorrelatedNoise (z.rows.noisyCircuit (a.load x ∘ z.source) (a.read ∘ z.read))
              I κ p),
            (∀ l, 0 ≤ p l) → (∀ l, p l ≤ 1) → (∀ l, p l ≤ μ) →
            totalVariationDistance ν.out (fun y => ‖c.op y x‖ ^ 2) ≤ (2 * κ + 1) * ε) ∧
          ∀ (K : z.names → ∀ g : (alphabet Y).Symbol, (alphabet Y).output g → KrausFamily T T)
            (hK : ∀ j g b, (K j g b).IsTP) (δ : ℝ), 0 ≤ δ → maxPorts Y * δ < μ →
            (∀ j g b, IndependentNoise.diamondNorm ((K j g b).map - LinearMap.id) ≤ δ) →
            let out := z.rows.net.noisy (PostGate.onWires K hK).after
              (density (a.load x ∘ z.source)) (a.read ∘ z.read)
            IsProbDist out ∧ variation out (fun y => ‖c.op y x‖ ^ 2) ≤ ε := by
  obtain ⟨μ, R, hμ, h⟩ := theorem14_layeredCircuit_dimensions hw
  refine ⟨μ, R, hμ, fun X _ => ?_⟩
  obtain ⟨a, h⟩ := h X
  refine ⟨a, fun w => ?_⟩
  obtain ⟨C, h⟩ := h w
  refine ⟨C, fun V _ _ _ Γ c hΓ ε hε => ?_⟩
  obtain ⟨z, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ :=
    h V Γ c.layers (fun L hL => (c.isUnitary L hL).mono fun _ hK => hK.isTP) hΓ ε hε
  refine ⟨z, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, fun x => ?_⟩
  have hl := ((law_eq_map _ x).symm).trans (funext fun y => law_unitaryCircuit c y x)
  refine ⟨fun I _ ν hν => (congrArg (totalVariationDistance ν.out) hl).symm.trans_le ((h₉ x).1 I ν
      hν),
    fun I _ κ p ν hp₀ hp₁ hp => (congrArg (totalVariationDistance ν.out) hl).symm.trans_le
      ((h₉ x).2.1 I κ p ν hp₀ hp₁ hp), fun K hK δ hδ hδμ hd => ?_⟩
  obtain ⟨h₁, h₂⟩ := (h₉ x).2.2 K hK δ hδ hδμ hd
  exact ⟨h₁, hl ▸ h₂⟩

end

end FTQCLean.AharonovBenOr.Network
