/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Seam.Schedule

/-!
# Different radii at different wires of a single cut
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

variable {c : Code Q S} {a : A → ℕ} {b : B → ℕ} {d : C → ℕ} {f : F → ℕ}

def Input (c : Code Q S) (a : A → ℕ) (α : A → Bool) (L : A → Mat Q (words S Q)) :=
  ∀ i, α i = false → (cut c (a i)).read (L i)

def Output (c : Code Q S) (b : B → ℕ) (β : B → Bool) (R : B → Mat (words S Q) Q) :=
  ∀ i, β i = false → (cut c (b i)).write (R i)

def across (c : Code Q S) (a : A → ℕ) (b : B → ℕ) (α : A → Bool) (β : B → Bool)
    (U : Space Q B A) : Space (words S Q) B A :=
  Submodule.span ℂ {T | ∃ (L : A → Mat Q (words S Q)) (R : B → Mat (words S Q) Q)
    (G : Act Q B A), Input c a α L ∧ Output c b β R ∧ G ∈ U ∧ T = bank R * G * bank L}

theorem factor {α : A → Bool} {β : B → Bool}
    {U : Space Q B A} {L : A → Mat Q (words S Q)} {R : B → Mat (words S Q) Q}
    {G : Act Q B A} (hl : Input c a α L) (hr : Output c b β R) (hg : G ∈ U) :
    bank R * G * bank L ∈ across c a b α β U :=
  Submodule.subset_span ⟨_, _, _, hl, hr, hg, rfl⟩

theorem splice {L : A → Mat Q (words S Q)} {T : A → Mat (words S Q) Q}
    {α β : A → Bool} (hl : Input c a α L) (ht : Output c a β T) :
    ∃ M N : A → Mat Q Q, Allows Scalar α M ∧ Allows Scalar β N ∧
      bank L * bank T = bank M * bank N := by
  choose M N hm hn he using fun i => (cut c (a i)).split_wire (hl i) (ht i)
  refine ⟨M, N, hm, hn, ?_⟩
  rw [bank_mul, bank_mul, funext he]

structure Fit (c : Code Q S) (a : A → ℕ) (b : B → ℕ)
    (U : Space Q B A) (V : Space (words S Q) B A) where
  input : A → Bool
  output : B → Bool
  before : RightClosed U input
  after : LeftClosed U output
  inside : V ≤ across c a b input output U

def Fit.restrict {U : Space Q B A} {V W : Space (words S Q) B A}
    (h : Fit c a b U V) (hw : W ≤ V) : Fit c a b U W :=
  ⟨_, _, h.before, h.after, hw.trans h.inside⟩

def Fit.bad (c : Code Q S) (a : A → ℕ) (b : B → ℕ)
    (x : Q) (V : Space (words S Q) B A) : Fit c a b ⊤ V where
  input := Broken A
  output := Broken B
  before := by intro _ _ _ _; exact Submodule.mem_top
  after := by intro _ _ _ _; exact Submodule.mem_top
  inside := by
    refine le_trans ((cut c 0).broken x V) (Submodule.span_mono ?_)
    rintro _ ⟨L, T, F, _, _, hF, rfl⟩
    exact ⟨L, T, F, (fun _ e => by cases e), (fun _ e => by cases e), hF, rfl⟩

def Fit.good {U : Space Q B A} {V : Space (words S Q) B A} (ha : ∀ i, a i ≤ k)
    (h : V ≤ lanes c k b U) : Fit c a b U V where
  input := Clean A
  output := Clean B
  before := right_clean U
  after := left_clean U
  inside := by
    refine h.trans (Submodule.span_mono ?_)
    rintro _ ⟨L, T, F, hl, ht, hf, rfl⟩
    exact ⟨_, _, _, fun i _ => ⟨L i, fun R hr => hl i R (sector_mono c (ha i) hr), rfl⟩,
      fun i _ => ⟨T i, ht i, rfl⟩, hf, rfl⟩

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
