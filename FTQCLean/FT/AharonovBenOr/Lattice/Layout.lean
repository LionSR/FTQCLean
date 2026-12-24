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

/-- The operator SWAP on two wires. -/
def swapOperator (Q : Ports) : Act Q two two :=
  rename (Equiv.swap none (some ())) (Equiv.refl two) 1

theorem swapOperator_tp (Q : Ports) : (KrausFamily.single (swapOperator Q)).IsTP := by
  have h : (swapOperator Q).conjTranspose =
      rename (Equiv.refl two) (Equiv.swap none (some ())) (1 : Act Q two two) := by
    unfold swapOperator
    exact congrArg (rename (Equiv.refl two) (Equiv.swap none (some ())))
      (Matrix.conjTranspose_one (n := Wire two Q) (α := ℂ))
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single, h, swapOperator, rename_mul,
    Matrix.one_mul]
  rfl

/-- The alphabet with SWAP on two wires as an additional symbol, `Sum.inr ()`. -/
def Alphabet.withSwap (G : Alphabet Q) : Alphabet Q where
  Symbol := G.Symbol ⊕ Unit
  input := Sum.elim G.input fun _ => two
  output := Sum.elim G.output fun _ => two
  gate
    | .inl g => G.gate g
    | .inr _ => KrausFamily.single (swapOperator Q)
  complete
    | .inl g => G.complete g
    | .inr _ => swapOperator_tp Q

/-- The points of the lattice in dimension `d + 1`. -/
abbrev Lattice (d : ℕ) : Type := Fin (d + 1) → ℤ

/-- The point `n` steps from `x` in the direction `μ`. -/
def Lattice.shift {d : ℕ} (x : Lattice d) (μ : Fin (d + 1)) (n : ℤ) : Lattice d :=
  Function.update x μ (x μ + n)

/-- Placements on lines: the symbol `g` acts on `len g` consecutive sites in the direction
`dir g`. Every one of these sites is an input or an output. -/
structure Lines (G : Alphabet Q) (d : ℕ) where
  dir : G.Symbol → Fin (d + 1)
  len : G.Symbol → ℕ
  source : ∀ g, G.input g ↪ Fin (len g)
  target : ∀ g, G.output g ↪ Fin (len g)
  cover : ∀ g i, (∃ a, source g a = i) ∨ ∃ a, target g a = i

/-- The set of placements described by `Lines`. -/
def Lines.shape {d : ℕ} (ℓ : Lines G d) : Shape G (Lattice d) := fun g p q => ∃ x : Lattice d,
  (∀ i, p i = x.shift (ℓ.dir g) (ℓ.source g i : ℕ)) ∧
  ∀ i, q i = x.shift (ℓ.dir g) (ℓ.target g i : ℕ)

namespace Target

/-- The gates that run on the lattice: the instructions of the set-up, waits and SWAP, each with a
direction. -/
abbrev latticeAlphabet (W : SetUp Q) (d : ℕ) : Alphabet Q :=
  (alphabet W).clocked.withSwap.facing (Fin (d + 1))

/-- The placement of a single wire. -/
def single : one ↪ Fin 1 := ⟨fun _ => 0, fun _ _ _ => rfl⟩

/-- The placement of two neighbouring wires. -/
def double : two ↪ Fin 2 := ⟨fun x => x.elim 0 fun _ => 1, by decide⟩

theorem double_surjective : Function.Surjective double := by decide

/-- A gate acts on consecutive sites, SWAP on two neighbours, and every other instruction acts
at one site. -/
def lines (W : SetUp Q) (d : ℕ) : Lines (latticeAlphabet W d) d where
  dir g := g.2
  len
    | (.inl (some (.apply _)), _) => Fintype.card W.arity
    | (.inr _, _) => 2
    | _ => 1
  source
    | (.inl none, _) => single
    | (.inl (some (.apply _)), _) => (Fintype.equivFin W.arity).toEmbedding
    | (.inl (some .wait), _) => single
    | (.inl (some .fresh), _) => ⟨fun x => Empty.elim x, fun x => Empty.elim x⟩
    | (.inl (some .discard), _) => single
    | (.inr _, _) => double
  target
    | (.inl none, _) => single
    | (.inl (some (.apply _)), _) => (Fintype.equivFin W.arity).toEmbedding
    | (.inl (some .wait), _) => single
    | (.inl (some .fresh), _) => single
    | (.inl (some .discard), _) => ⟨fun x => Empty.elim x, fun x => Empty.elim x⟩
    | (.inr _, _) => double
  cover
    | (.inl none, _) => fun i => .inl ⟨(), Subsingleton.elim (α := Fin 1) _ i⟩
    | (.inl (some (.apply _)), _) => fun i => .inl ((Fintype.equivFin W.arity).surjective i)
    | (.inl (some .wait), _) => fun i => .inl ⟨(), Subsingleton.elim (α := Fin 1) _ i⟩
    | (.inl (some .fresh), _) => fun i => .inr ⟨(), Subsingleton.elim (α := Fin 1) _ i⟩
    | (.inl (some .discard), _) => fun i => .inl ⟨(), Subsingleton.elim (α := Fin 1) _ i⟩
    | (.inr _, _) => fun i => .inl (double_surjective i)

end Target

end

end FTQCLean.AharonovBenOr.LevelReduction
