/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Register.Measurement

/-!
# Finite private records and trace-preserving composition

The next operation can depend on a public result. The hidden record
is a dependent pair, so both outcomes and all internal measurements
remain in the norm sum. This also covers fixed-dimensional inputs
with a smaller quantum output after discarding ancillary patches.
-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical


/-- A finite instrument with a visible value and a finer record. -/
structure Process (X Y A : Type) [Fintype X] [Fintype Y] [DecidableEq X] where
  Tape : Type
  [finite : Fintype Tape]
  value : Tape → A
  op : Tape → Matrix Y X ℂ
  tp : Kraus.IsTP op

attribute [instance] Process.finite

namespace Process

variable {X Y Z A B : Type} [Fintype X] [Fintype Y] [Fintype Z]
  [DecidableEq X] [DecidableEq Y]

noncomputable def ret (X : Type) [Fintype X] [DecidableEq X] (a : A) : Process X X A :=
  ⟨Unit, fun _ => a, fun _ => 1, by simp [Kraus.IsTP]⟩

noncomputable def bind (K : Process X Y A) (L : A → Process Y Z B) : Process X Z B where
  Tape := Σ r : K.Tape, (L (K.value r)).Tape
  value r := (L (K.value r.1)).value r.2
  op r := (L (K.value r.1)).op r.2 * K.op r.1
  tp := by
    unfold Kraus.IsTP
    rw [Fintype.sum_sigma]
    exact (sum_congr rfl fun r _ => effect_after (L (K.value r)).tp (K.op r)).trans K.tp

noncomputable def thenDo (K : Process X Y A) (L : Process Y Z B) : Process X Z B :=
  K.bind (fun _ => L)

noncomputable def run (K : Process X Y A) (ψ : X → ℂ) (r : K.Tape) := K.op r *ᵥ ψ

omit [DecidableEq Y] in
theorem run_smul (K : Process X Y A) (c : ℂ) (ψ : X → ℂ) (r : K.Tape) :
    K.run (c • ψ) r = c • K.run ψ r := Matrix.mulVec_smul ..

theorem run_bind (K : Process X Y A) (L : A → Process Y Z B) (ψ : X → ℂ)
    (r : (K.bind L).Tape) :
    (K.bind L).run ψ r = (L (K.value r.1)).run (K.run ψ r.1) r.2 :=
  (Matrix.mulVec_mulVec ..).symm

omit [DecidableEq Y] in
theorem total (K : Process X Y A) (ψ : X → ℂ) : ∑ r, mass (K.run ψ r) = mass ψ := by
  have tp := K.tp
  apply Complex.ofReal_injective
  unfold Kraus.IsTP at tp
  simp only [run, Complex.ofReal_sum, mass_complex, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, ← dotProduct_sum, ← Matrix.sum_mulVec, tp, Matrix.one_mulVec]

/-- A deterministic quantum result up to a scalar for every detailed branch. -/
def Lands (K : Process X Y A) (ψ : X → ℂ) (φ : Y → ℂ) : Prop :=
  ∀ r, ∃ c : ℂ, K.run ψ r = c • φ

variable {K : Process X Y A} {L : Process Y Z B} {ψ : X → ℂ} {φ : Y → ℂ} {χ : Z → ℂ}

theorem lands_ret (a : A) (ψ : X → ℂ) : (ret X a).Lands ψ ψ := by
  intro r
  exact ⟨1, (Matrix.one_mulVec ψ).trans (one_smul ..).symm⟩

theorem Lands.comp (h : K.Lands ψ φ) (g : L.Lands φ χ) : (K.thenDo L).Lands ψ χ := by
  unfold thenDo
  intro r
  obtain ⟨a, ha⟩ := h r.1
  obtain ⟨b, hb⟩ := g r.2
  refine ⟨a * b, ?_⟩
  rw [run_bind, ha, run_smul, hb, mul_smul]

omit [DecidableEq Y] in
theorem Lands.smul (h : K.Lands ψ φ) (c : ℂ) : K.Lands (c • ψ) φ := by
  intro r
  obtain ⟨a, ha⟩ := h r
  exact ⟨c * a, by rw [run_smul, ha, mul_smul]⟩

/-- On each detailed branch, some member of a specified family is realized. -/
def Tracks (K : Process X Y A) (ψ : X → ℂ) (Q : A → (Y → ℂ) → Prop) : Prop :=
  ∀ r, ∃ (v : Y → ℂ) (c : ℂ), Q (K.value r) v ∧ K.run ψ r = c • v

omit [DecidableEq Y] in
theorem Lands.tracks {Q : A → (Y → ℂ) → Prop} (h : K.Lands ψ φ) (q : ∀ a, Q a φ) :
    K.Tracks ψ Q := by
  intro r
  obtain ⟨a, ha⟩ := h r
  exact ⟨φ, a, q _, ha⟩

theorem Tracks.bind {P : A → (Y → ℂ) → Prop} {Q : B → (Z → ℂ) → Prop}
    {N : A → Process Y Z B} (h : K.Tracks ψ P)
    (g : ∀ a v, P a v → (N a).Tracks v Q) : (K.bind N).Tracks ψ Q := by
  intro r
  obtain ⟨v, a, hv, ha⟩ := h r.1
  obtain ⟨w, b, hw, hb⟩ := g _ _ hv r.2
  exact ⟨w, a * b, hw, by rw [run_bind, ha, run_smul, hb, mul_smul]⟩

theorem Lands.then_tracks {Q : B → (Z → ℂ) → Prop} (h : K.Lands ψ φ)
    (g : L.Tracks φ Q) : (K.thenDo L).Tracks ψ Q :=
  (h.tracks (Q := fun _ v => v = φ) fun _ => rfl).bind (fun _ _ e => e.symm ▸ g)

end Process

variable {n m : ℕ}

abbrev Run (n m : ℕ) (A : Type) := Process (SurfReg n m) (SurfReg n m) A

noncomputable def liftInstrument (I : Instrument n m) : Run n m F2 :=
  ⟨I.Record, I.bit, I.op, I.tp⟩

end LatticeSurgery.Seam.Parallel.Register.Factory
