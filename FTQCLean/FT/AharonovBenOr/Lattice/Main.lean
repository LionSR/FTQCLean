/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.ManyFaultsLibrary
import FTQCLean.FT.AharonovBenOr.Lattice.Cell
import FTQCLean.FT.AharonovBenOr.Lattice.Routing
import FTQCLean.FT.AharonovBenOr.Lattice.Threshold

/-!
# The threshold theorem for circuits on a lattice

Theorem 15 of Aharonov and Ben-Or, for every dimension at least one and without a code or a routing
statement among the hypotheses. The simulating circuit uses any universal gate set, and SWAP.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.Network

noncomputable section

namespace Lattice

open Target Program Entrance ComputationCode

variable {Q T : Ports} {W : SetUp Q} {d n M : ℕ}

/-- Every circuit that fits in the cell of a gate can be routed in it. -/
theorem cell_routing (hW : W.Valid) (hM : spread W ≤ M) (hn : 0 < n) (μ : Fin (d + 1)) :
    CellRouting W d n M μ := by
  let : Nonempty Q := ⟨W.blank⟩
  let : Nonempty W.arity := hW.fan_in.to_nonempty
  have hV : Fintype.card (Cell n M) = n * M := by
    change Fintype.card (Fin n × Fin M) = _
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hM₀ : 0 < M := two_pos.trans_le ((le_max_right (Fintype.card W.arity) 2).trans hM)
  let site : Cell n M ↪ Lattice d := ⟨cellSite 0 μ, cellSite_injective 0 μ⟩
  have one (v : Cell n M) := shape_one (W := W) (site v) 0
  obtain ⟨C, hC⟩ := exists_routed (Cell n M)
  refine ⟨C, fun u hu p q T hT => ?_⟩
  obtain ⟨z, ht, hk, hs, he, hl, hi, hf, hw⟩ := hC (lines W d).shape site
    (fun v => ⟨0, (one v).1⟩)
    (fun v => ⟨0, Eq.subst (motive := fun f => (lines W d).shape _ f _)
      (funext fun i => Empty.elim i) (one v).2.1⟩)
    (fun v => ⟨0, Eq.subst (motive := fun f => (lines W d).shape _ _ f)
      (funext fun i => Empty.elim i) (one v).2.2⟩)
    ⟨0, shape_line 0 μ hn ((le_max_left _ _).trans hM)⟩
    (fun v w => (connected 0 μ hM₀ v w).mono fun _ _ h => h.shape)
    u (hu.trans_eq hV.symm) p q T hT
  rw [hV] at hs he
  exact ⟨z, ht, hk, hs, he, hl, hi, hf, hw⟩

/-- The simulations of Theorem 15 tolerate every noise of the library's model: adversarial local
stochastic noise with a hidden variable and an environment that persists. -/
theorem Simulates.statDist_advNoise {X A B A' B' : Ports} {J I : Type} [DecidableEq I]
    {K : Alphabet X} {u : Net K J A B} {R : Set (Lattice d)} {p : A → Lattice d}
    {q : B → Lattice d} {V : SetUp T} {z : Rows (latticeAlphabet V d) I A' B'} {N : ℕ}
    {p' : A' → Lattice d} {q' : B' → Lattice d} {load : Wire A X → Wire A' T}
    {read : Wire B' T → Wire B X} {η ε : ℝ}
    (h : Simulates u R p q z N p' q' load read η ε) (x : Wire A X) {O : Type} [Fintype O]
    [DecidableEq O] (f : Wire B X → O) {Ω : Type} [Fintype Ω]
    (ν : AdvNoise (z.noisyCircuit (load x) (f ∘ read)) Ω) (hν : ∀ l, ν.rate l ≤ η) :
    totalVariationDistance ν.out (expected u x f) ≤ ε :=
  (h.robust x O f).1.statDist_advNoise ν hν

/-- The simulations of Theorem 15 tolerate exponentially decaying correlations: a fault path has
probability at most `c` times its probability under independent faults with rates `r l ≤ η`. The
error grows by the factor `2 * c + 1`. -/
theorem Simulates.statDist_correlatedNoise {X A B A' B' : Ports} {J I : Type} [DecidableEq I]
    {K : Alphabet X} {u : Net K J A B} {R : Set (Lattice d)} {p : A → Lattice d}
    {q : B → Lattice d} {V : SetUp T} {z : Rows (latticeAlphabet V d) I A' B'} {N : ℕ}
    {p' : A' → Lattice d} {q' : B' → Lattice d} {load : Wire A X → Wire A' T}
    {read : Wire B' T → Wire B X} {η ε c : ℝ}
    (h : Simulates u R p q z N p' q' load read η ε) (x : Wire A X) {O : Type} [Fintype O]
    [DecidableEq O] (f : Wire B X → O) {Ω : Type} [Fintype Ω] {r : z.net.Live → ℝ}
    (ν : CorrelatedNoise (z.noisyCircuit (load x) (f ∘ read)) Ω c r) (h₀ : ∀ l, 0 ≤ r l)
    (h₁ : ∀ l, r l ≤ 1) (hr : ∀ l, r l ≤ η) :
    totalVariationDistance ν.out (expected u x f) ≤ (2 * c + 1) * ε :=
  (h.robust x O f).1.statDist_correlatedNoise (expected_dist u x f) ν h₀ h₁ hr

/-- The gates of the lattice have at most `spread V` output sites. -/
theorem output_card_le_spread (V : SetUp T) (d : ℕ) (g : (latticeAlphabet V d).Symbol) :
    Fintype.card ((latticeAlphabet V d).output g) ≤ spread V := by
  have h₁ : Fintype.card one ≤ spread V := one_le_two.trans (le_max_right _ _)
  have h₀ : Fintype.card start ≤ spread V := Nat.zero_le _
  rcases g with ⟨(_ | _ | _ | _ | _) | _, _⟩
  · exact h₁
  · exact le_max_left _ _
  · exact h₁
  · exact h₁
  · exact h₀
  · exact le_max_right _ _

/-- The simulations of Theorem 15 tolerate independent noise on the sites: after every gate, SWAP
and wait an arbitrary channel acts on every output site, and all these channels are at diamond
distance at most `δ` from the identity, with `spread V * δ < η`. The distance for the usual channels
is in `FTQCLean/Quantum/Channel/NearIdentity.lean`. -/
theorem Simulates.statDist_onWires {X A B A' B' : Ports} {J I : Type} [DecidableEq I]
    {K : Alphabet X} {u : Net K J A B} {R : Set (Lattice d)} {p : A → Lattice d}
    {q : B → Lattice d} {V : SetUp T} {z : Rows (latticeAlphabet V d) I A' B'} {N : ℕ}
    {p' : A' → Lattice d} {q' : B' → Lattice d} {load : Wire A X → Wire A' T}
    {read : Wire B' T → Wire B X} {η ε : ℝ}
    (h : Simulates u R p q z N p' q' load read η ε) (x : Wire A X) {O : Type} [Fintype O]
    [DecidableEq O] (f : Wire B X → O)
    {E : I → ∀ g : (latticeAlphabet V d).Symbol, (latticeAlphabet V d).output g → KrausFamily T T}
    (hE : ∀ j g b, (E j g b).IsTP) {δ : ℝ} (h₀ : 0 ≤ δ) (hδ : spread V * δ < η)
    (hd : ∀ j g b, IndependentNoise.diamondNorm ((E j g b).map - LinearMap.id) ≤ δ) :
    let out := z.net.noisy (PostGate.onWires E hE).after (density (load x)) (f ∘ read)
    IsProbDist out ∧ totalVariationDistance out (expected u x f) ≤ ε :=
  (h.robust x O f).2 _ (by positivity) hδ _
    ((PostGate.onWires_within hE h₀ hd (output_card_le_spread V d)).close (by positivity))

/-- **Theorem 15 of Aharonov and Ben-Or**, on lattices of dimension `d + 1`. The threshold depends
on the gate set `V` of the hardware and on `d` only. The circuit `u` has gates from any alphabet
`K`, each on at most `b` consecutive sites of a line. The simulating circuit has gates from `V` and
SWAP on consecutive sites of a line, waits, discards and fresh blanks; it runs on the sites of `u`
stretched by a polylogarithmic factor `N` in the direction `0`. Its output is read by the recursive
vote `O`, which depends on `V` and on the letters `X` only. The model is discussed in
`docs/paper-gaps/abo08_lattice_theorem.tex`. -/
theorem theorem15 (V : SetUp T) (hV : V.Valid) (d : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ (X : Ports) [Nonempty X], ∃ O : VotingRule T X, ∀ b : ℕ,
      ∃ (C : Budget) (σ : Polylog),
      ∀ (K : Alphabet X) (ℓ : Lines K d), (∀ g, 0 < ℓ.len g ∧ ℓ.len g ≤ b) →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B), u.Timed →
      ∀ (R : Set (Lattice d)) p q, LaidOut ℓ.shape u R p q → ∀ ε : ℝ, 0 < ε →
      ∃ (N : ℕ) (I A' B' : Ports) (z : Rows (latticeAlphabet V d) I A' B') (p' : A' → Lattice d)
        (q' : B' → Lattice d) (load : Wire A X → Wire A' T) (read : Wire B' T → Wire B X),
        Simulates u R p q z N p' q' load read η (ε / 2) ∧ (∃ r, O.Reads r read) ∧
        0 < N ∧ (N : ℝ) ≤ σ.cost u.events.length ε ∧ C.Holds u z.net u.space ε := by
  let _ := TwoBlockSumBoundary.PolynomialFrame.Thirteen.prime
  have hW := PolynomialBase.primeSetUp_valid (p := 17) (by norm_num)
  obtain ⟨S, c, hc⟩ :=
    PolynomialBase.Thirteen.exists_library (spread (PolynomialBase.primeSetUp 17))
  exact threshold_of_code hW PolynomialBase.letters_finite hV
    (fun _ hM _ hn μ => cell_routing hW hM hn μ) (fun _ hM _ hn μ => cell_routing hV hM hn μ) hc

end Lattice

end

end FTQCLean.AharonovBenOr.Network
