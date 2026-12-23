/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.Range
import FTQCLean.FT.AharonovBenOr.Network.Induction.ColumnSupport
import FTQCLean.FT.AharonovBenOr.Network.Read.Parallel
import FTQCLean.FT.AharonovBenOr.Network.Induction.Tagging

/-!
# Matrix units and code words in Definitions 9 and 20

A code contains one logical qudit. Recovery handles every channel
supported on the indicated sites and every matrix unit including
off-diagonal ones. The clean range test is separate.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}
variable {T X Y Z : Ports}

open scoped ComplexOrder

namespace ComputationCode

structure Code (Q S : Ports) where
  longer : 1 < Fintype.card S
  embed : Act Q S one
  gram : embedᴴ * embed = 1

variable (c : Code Q S)

/-- Definition 9 on the logical matrix units. -/
def Corrects (q : ℕ) (R : Script G S S) :=
  ∀ s : Finset S, s.card ≤ q → ∀ N : Device Q S S, N.IsTP →
    (∀ i, Matrix.IsSupportedOn (X := fun _ : S => Q) (N.op i) s) →
    ∀ i j : Wire one Q,
      let M := c.embed * Matrix.single i j (1 : ℂ) * c.embedᴴ
      R.ideal.map (N.map M) = M

/-- A word is a density operator supported on the encoding range. -/
def Word (X : Act Q S S) :=
  ∃ ρ : Act Q one one, ρ.PosSemidef ∧ ρ.trace = 1 ∧ X = c.embed * ρ * c.embedᴴ

def RecoveryRange (R : Script G S S) :=
  ∀ ρ : Act Q S S, ρ.PosSemidef → ρ.trace = 1 → Word c (R.ideal.map ρ)

def witness (R : Script G S S) (h : RecoveryRange c R) : RangeWitness G where
  sites := S
  longer := c.longer
  encode := c.embed
  gram := c.gram
  correction := R
  range ρ hp ht := by
    obtain ⟨σ, _, _, hs⟩ := h ρ hp ht
    exact ⟨σ, hs⟩

def Code.columns (A : Ports) : Act Q (grid A S) A :=
  let E : Mat (words S Q) Q := c.embed.submatrix id (oneBasis Q).symm
  (bank (fun _ : A => E)).submatrix (collect A S Q) id

def Code.repeat (Q S : Ports) : Act Q S one :=
  Matrix.of fun i y => if i = fun _ => oneBasis Q y then 1 else 0

/-- Equality of channels on all encoded matrix units permits the
irrelevant global phase in Definition 19. -/
def Performs (u : Script G A B) (E : Act Q A X) (V : Act Q B X) :=
  ∀ M : Act Q X X, u.ideal.map (E * M * Eᴴ) = V * M * Vᴴ

def parallelRecovery (R : Script G S S) (A : Ports) [Nonempty A] :
    Script G (grid A S) (grid A S) :=
  (Panel.assemble (Script.place R le_rfl) (B := A) (fun _ _ => ())).net

end ComputationCode

end

end FTQCLean.AharonovBenOr.LevelReduction
