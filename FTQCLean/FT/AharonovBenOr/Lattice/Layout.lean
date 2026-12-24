/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Book.Schedule

/-!
# Circuits laid out on a set of sites

A circuit is laid out on a set `R` of sites when every wire is placed at a site, wires that are
present at the same time are at different sites, and every gate acts on wires at an allowed
placement. A wire keeps its site until the next gate acts on it, and that gate leaves its
outputs at the sites its placement prescribes: a qudit moves only by gates.

The allowed placements of a gate are a parameter, `Shape`. On the lattice `ℤ^(d+1)` the symbols
carry a direction, and a gate of arity `b` acts on `b` consecutive sites in that direction
(D. Aharonov and M. Ben-Or, SIAM J. Comput. 38 (2008), Section 8, "Fault tolerance in
`d`-dimensional quantum computers").
-/

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D S : Ports} {G H : Alphabet Q} {J K : Type} {X Y : Type}

/-- The placements allowed for each symbol: the sites of its inputs and of its outputs. -/
abbrev Shape (G : Alphabet Q) (X : Type) : Type :=
  ∀ g : G.Symbol, (G.input g → X) → (G.output g → X) → Prop

/-- The circuit `u` runs on the sites `R`, with its inputs at `p` and its outputs at `q`. -/
def LaidOut (σ : Shape G X) : {A B : Ports} → Net G J A B → Set X → (A → X) → (B → X) → Prop
  | _, _, .gate _ g, R, p, q => σ g p q ∧ p.Injective ∧ q.Injective ∧
      (∀ i, p i ∈ R) ∧ ∀ i, q i ∈ R
  | _, _, .thenDo (B := B) u v, R, p, q => ∃ m : B → X, LaidOut σ u R p m ∧ LaidOut σ v R m q
  | _, _, .both (A := A) (B := B) (C := C) (D := D) u v, R, p, q => ∃ R₁ R₂ : Set X,
      Disjoint R₁ R₂ ∧ R₁ ⊆ R ∧ R₂ ⊆ R ∧
      LaidOut σ u R₁ (fun i : A => p (.inl i)) (fun i : B => q (.inl i)) ∧
      LaidOut σ v R₂ (fun i : C => p (.inr i)) (fun i : D => q (.inr i))
  | _, _, .wires u i o, R, p, q => LaidOut σ u R (p ∘ i.symm) (q ∘ o.symm)

/-- The alphabet in which every symbol also carries a direction. The operation is unchanged. -/
def Alphabet.facing (G : Alphabet Q) (D : Type) : Alphabet Q where
  Symbol := G.Symbol × D
  input g := G.input g.1
  output g := G.output g.1
  gate g := G.gate g.1
  complete g := G.complete g.1

/-- The points of the lattice in dimension `d + 1`. -/
abbrev Lattice (d : ℕ) : Type := Fin (d + 1) → ℤ

/-- The point `n` steps from `x` in the direction `μ`. -/
def Lattice.shift {d : ℕ} (x : Lattice d) (μ : Fin (d + 1)) (n : ℤ) : Lattice d :=
  Function.update x μ (x μ + n)

namespace Target

/-- The operator that permutes the ports by `π`. -/
def permute (Q A : Ports) (π : Equiv.Perm A) : Matrix.unitaryGroup (Wire A Q) ℂ :=
  ⟨rename π (Equiv.refl A) (1 : Act Q A A), by
    have h : star (rename π (Equiv.refl A) (1 : Act Q A A)) =
        rename (Equiv.refl A) π (1 : Act Q A A) :=
      congrArg (rename (Equiv.refl A) π) (Matrix.conjTranspose_one (n := Wire A Q) (α := ℂ))
    rw [Matrix.mem_unitaryGroup_iff', h, rename_mul, Matrix.one_mul]
    rfl⟩

/-- The set-up with the permutations of the ports of a gate as additional gates. For arity two
the only new gate is SWAP. -/
def SetUp.swapping (W : SetUp Q) : SetUp Q where
  blank := W.blank
  arity := W.arity
  letters := W.letters ∪ Set.range (permute Q W.arity)

/-- The ports of a gate in a fixed order. -/
def SetUp.place (W : SetUp Q) : W.arity ≃ Fin (Fintype.card W.arity) :=
  Fintype.equivFin W.arity

/-- The position of a port in the line of a gate. -/
def Instruction.offset {W : SetUp Q} : (g : Instruction W) → g.input ⊕ g.output → ℤ
  | .apply _, i => (W.place (i.elim id id) : ℕ)
  | _, _ => 0

/-- The placements of the instructions on the lattice: the ports of a gate are at consecutive
sites in the direction of the symbol, and every other instruction acts at one site. -/
def lineShape (W : SetUp Q) (d : ℕ) : Shape ((alphabet W).facing (Fin (d + 1))) (Lattice d) :=
  fun g p q => ∃ x : Lattice d,
    (∀ i, p i = x.shift g.2 (Instruction.offset g.1 (.inl i))) ∧
    ∀ i, q i = x.shift g.2 (Instruction.offset g.1 (.inr i))

/-- The same placements with the additional wait of the clocked alphabet. -/
def clockedShape (W : SetUp Q) (d : ℕ) :
    Shape ((alphabet W).clocked.facing (Fin (d + 1))) (Lattice d)
  | (none, _), p, q => ∃ x : Lattice d, (∀ i, p i = x) ∧ ∀ i, q i = x
  | (some g, μ), p, q => lineShape W d (g, μ) p q

end Target

end

end FTQCLean.AharonovBenOr.LevelReduction
