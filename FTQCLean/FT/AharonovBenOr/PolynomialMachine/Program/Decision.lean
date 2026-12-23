/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Records

/-!
# Private decisions and their physical spread

Each undamaged output sees its own possibly different raw word.
The scalar of a clean local branch can depend on that record. It
cannot depend on the logical input.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PolynomialMachine

open LevelReduction ReversibleArithmetic TwoBlockSumBoundary.PolynomialFrame

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I J X Y Z : Type}

local notation "κ" => ZMod p
local notation "Σp" => fieldPorts p
local notation "G₁" => polynomialAlphabet p
local notation "C₁" => cell p
local notation "∅ₚ" => vacuum p
local notation "Wₚ" => registers p

abbrev Decision (I X Y : Type) := I → (I → Y) → Equiv.Perm X

variable [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

def response (s : Finset I) (f : Decision I X Y) (v : I → Y) :
    Submodule ℂ (Matrix (I → X) (I → X) ℂ) :=
  Submodule.span ℂ {V | ∃ B : I → Matrix X X ℂ,
    (∀ i ∉ s, ∃ w, Agrees s v w ∧ B i = forwardMatrix (f i w)) ∧ V = Matrix.piKron B}

def LocalDecisions (s : Finset I) (f : Decision I X Y)
    (V : Matrix (I → X) (I → X × Y) ℂ) : Prop := ∀ v, cols V v ∈ response s f v

def decided (f : Decision I X Y) (r : I → Y) : Matrix (I → X) (I → X) ℂ :=
  Matrix.piKron fun i => forwardMatrix (f i r)

def Reliable (s : Finset I) (f : Decision I X Y) (r : I → Y) : Prop :=
  ∀ i ∉ s, ∀ w, Agrees s r w → f i w = f i r

variable {s t : Finset I} {f : Decision I X Y} {v r : I → Y}

omit [DecidableEq I] [Fintype X] in
theorem response_scaled {B : I → Matrix X X ℂ}
    (h : ∀ i ∉ s, ∃ w, Agrees s v w ∧ ∃ c : ℂ, B i = c • forwardMatrix (f i w)) :
    Matrix.piKron B ∈ response s f v := by
  classical
  have hn (i : I) : ∃ (M : Matrix X X ℂ) (z : ℂ), B i = z • M ∧
      (i ∉ s → ∃ w, Agrees s v w ∧ M = forwardMatrix (f i w)) := by
    by_cases hi : i ∈ s
    · exact ⟨B i, 1, (one_smul _ _).symm, fun he => (he hi).elim⟩
    obtain ⟨w, hw, c, hc⟩ := h i hi
    exact ⟨_, c, hc, fun _ => ⟨w, hw, rfl⟩⟩
  choose M z hz using hn
  rw [show B = fun i => z i • M i from funext fun i => (hz i).1, Program.tensor_scale]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, fun i => (hz i).2, rfl⟩)

theorem response_reliable {V : Matrix (I → X) (I → X) ℂ}
    (hv : V ∈ response s f v) (hr : Reliable (s ∪ t) f r)
    (ha : Agrees t v r) {E : I → Matrix X X ℂ} (he : ∀ i ∉ t, E i = 1)
    (T : Matrix (I → X) J ℂ) :
    V * (Matrix.piKron E * T) ∈ Window (s ∪ t) (decided f r * T) := by
  let W := Window (s ∪ t) (decided f r * T)
  refine Submodule.span_induction (p := fun M _ => M * (Matrix.piKron E * T) ∈ W)
    ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨B, hb, rfl⟩
    rw [← Matrix.mul_assoc, Matrix.piKron_mul]
    apply window_perm (fun i => f i r)
    intro i hi
    obtain ⟨w, hw, heq⟩ := hb i (fun hi' => hi (mem_union_left _ hi'))
    rw [he i (fun hi' => hi (mem_union_right _ hi')), Matrix.mul_one, heq, hr i hi w]
    exact fun j hj => (ha j (fun h => hj (mem_union_right _ h))).symm.trans
      (hw j (fun h => hj (mem_union_left _ h)))
  · simp
  · intro C D _ _ hc hd
    rw [Matrix.add_mul]
    exact W.add_mem hc hd
  · intro c M _ hm
    rw [Matrix.smul_mul]
    exact W.smul_mem _ hm

end

end FTQCLean.AharonovBenOr.PolynomialMachine
