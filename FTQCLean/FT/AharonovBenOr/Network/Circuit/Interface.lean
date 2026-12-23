/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Circuit.Wires

/-!
# Which side of a cut pays for a broken wire?

At a good junction the two wire factors multiply to a scalar identity.
At a junction incident to one or two bad rectangles the whole matrix
is absorbed by an already bad side. In particular two adjacent bad
vertices do not require a third vertex or a fresh random event.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

structure Boundary (Q X : Ports) where
  read : Mat Q X → Prop
  write : Mat X Q → Prop
  pair : ∀ {L T}, read L → write T → ∃ a : ℂ, L * T = a • (1 : Mat Q Q)

/-- The exceptional positions are actual endpoint wires of bad vertices. -/
def Allows {M : Type} (P : M → Prop) (α : A → Bool) (L : A → M) : Prop :=
  ∀ i, α i = false → P (L i)

def Scalar (T : Mat Q Q) : Prop := ∃ c : ℂ, T = c • (1 : Mat Q Q)

def Clean (A : Ports) : A → Bool := fun _ => false
def Broken (A : Ports) : A → Bool := fun _ => true

theorem Allows.clean {M : Type} {P : M → Prop} {L : A → M}
    (h : ∀ i, P (L i)) : Allows P (Clean A) L := fun i _ => h i

theorem Allows.broken {M : Type} (P : M → Prop) (L : A → M) : Allows P (Broken A) L :=
  fun _ h => by cases h

theorem Allows.side {M : Type} {P : M → Prop} {L : A → M} {R : B → M}
    {α : A → Bool} {β : B → Bool} (h : Allows P α L) (k : Allows P β R) :
    Allows (A := side A B) P (Sum.elim α β) (Sum.elim L R) := by
  rintro (i | j)
  · exact h i
  · exact k j

theorem Allows.relabel {M : Type} {P : M → Prop} {L : A → M}
    {α : A → Bool} (h : Allows P α L) (e : B ≃ A) : Allows P (α ∘ e) (L ∘ e) :=
  fun i => h (e i)

theorem scalar_bank {L : A → Mat Q Q} (h : Allows Scalar (Clean A) L) :
    ∃ c : ℂ, bank L = c • (1 : Act Q A A) := by
  choose c hc using fun i => h i rfl
  rw [show L = _ from funext hc, bank_scalar]
  exact ⟨_, rfl⟩

theorem Boundary.split_wire (b : Boundary Q X) {L : Mat Q X} {T : Mat X Q} {u v : Bool}
    (hl : u = false → b.read L) (ht : v = false → b.write T) :
    ∃ M N : Mat Q Q, (u = false → Scalar M) ∧ (v = false → Scalar N) ∧ L * T = M * N := by
  have ho : Scalar (1 : Mat Q Q) := ⟨1, (one_smul _ _).symm⟩
  cases u with
  | true => exact ⟨_, 1, (fun h => by cases h), fun _ => ho, (Matrix.mul_one _).symm⟩
  | false =>
    cases v with
    | true => exact ⟨1, _, fun _ => ho, (fun h => by cases h), (Matrix.one_mul _).symm⟩
    | false =>
      exact ⟨_, 1, fun _ => b.pair (hl rfl) (ht rfl), fun _ => ho, (Matrix.mul_one _).symm⟩

theorem Boundary.splice (b : Boundary Q X) {L : A → Mat Q X} {T : A → Mat X Q}
    {α β : A → Bool} (hl : Allows b.read α L) (ht : Allows b.write β T) :
    ∃ M N : A → Mat Q Q, Allows Scalar α M ∧ Allows Scalar β N ∧
      bank L * bank T = bank M * bank N := by
  choose M N hm hn he using fun i => b.split_wire (hl i) (ht i)
  refine ⟨M, N, hm, hn, ?_⟩
  rw [bank_mul, bank_mul, funext he]

def LeftClosed (U : Space Q B A) (β : B → Bool) : Prop :=
  ∀ {T : Act Q B A}, T ∈ U → ∀ {L : B → Mat Q Q}, Allows Scalar β L → bank L * T ∈ U

def RightClosed (U : Space Q B A) (α : A → Bool) : Prop :=
  ∀ {T : Act Q B A}, T ∈ U → ∀ {L : A → Mat Q Q}, Allows Scalar α L → T * bank L ∈ U

theorem left_clean (U : Space Q B A) : LeftClosed U (Clean B) := by
  intro T ht L hl
  obtain ⟨c, hc⟩ := scalar_bank hl
  rw [hc, Matrix.smul_mul, Matrix.one_mul]
  exact U.smul_mem _ ht

theorem right_clean (U : Space Q B A) : RightClosed U (Clean A) := by
  intro T ht L hl
  obtain ⟨c, hc⟩ := scalar_bank hl
  rw [hc, Matrix.mul_smul, Matrix.mul_one]
  exact U.smul_mem _ ht

/-- The span permits entanglement between residual errors on different
output wires and coherence between environment histories. -/
def Boundary.through (b : Boundary Q X) (α : A → Bool) (β : B → Bool)
    (U : Space Q B A) : Space X B A :=
  Submodule.span ℂ {T | ∃ (L : A → Mat Q X) (R : B → Mat X Q) (G : Act Q B A),
    Allows b.read α L ∧ Allows b.write β R ∧ G ∈ U ∧ T = bank R * G * bank L}

theorem Boundary.factor (b : Boundary Q X) {α : A → Bool} {β : B → Bool}
    {U : Space Q B A} {L : A → Mat Q X} {R : B → Mat X Q} {G : Act Q B A}
    (hl : Allows b.read α L) (hr : Allows b.write β R) (hg : G ∈ U) :
    bank R * G * bank L ∈ b.through α β U :=
  Submodule.subset_span ⟨_, _, _, hl, hr, hg, rfl⟩

/-- A local induction invariant. The two masks are internal to the
proof and need not be guessed by the circuit user. -/
structure Fits (b : Boundary Q X) (U : Space Q B A) (V : Space X B A) where
  input : A → Bool
  output : B → Bool
  before : RightClosed U input
  after : LeftClosed U output
  inside : V ≤ b.through input output U

end

end FTQCLean.AharonovBenOr.LevelReduction
