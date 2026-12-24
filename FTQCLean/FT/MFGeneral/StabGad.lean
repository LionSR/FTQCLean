/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MFGeneral.StabRot
/-!
# Clifford gates, measurements and preparations of logical qubits (Sections 12.4 and 13.3)

Gottesman, Sections 12.2.3, 12.4, 13.3. The gadgets of the Clifford gates are sequences of
rotations of the logical data followed by a Pauli operator; the gadget of the measurement of a
logical qubit measures the logical operator `Z`; the gadget of the preparation of `|0⟩` measures
`Z` and applies `X` if the outcome is `1`.

## Main statements

* `cg`, `cg_DS`: a sequence of rotations and a Pauli operator.
* `mz`, `mz_DS`; `pz`, `pz_DS`: the measurement of `Z` and the preparation of `|0⟩`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 12.2.3, 12.4, 13.3.
-/

open Finset Matrix

namespace HilbertMB

namespace StabKit

open Pauli HilbertStrip SteaneCh Wire
open PauliFrame.ECCircuit (sgn sgn_add sgn_zero sgn_mul_self)

section Program

variable {ι κ N lam Bc V J : Type} [Fintype ι] [DecidableEq ι] [Fintype N] [DecidableEq N]
  [Fintype lam] [DecidableEq lam] {S : StabCode ι} {Cl : Type} [DecidableEq Cl] {cl : ι → Cl}
  (F : S.Frame lam κ) (z₀ : F.toLogicalFrame.ZeroState)
  [Fintype κ] [DecidableEq κ] (w : ((Fin 2 × N) × ι) ⊕ ((Fin 2 × N) × ι) ⊕ Unit ↪ V) (t : ℕ)
  (x₀ : (Fin 2 × N) × ι) (n : N × lam)

/-- **A sequence of rotations followed by a Pauli operator** on the data (Gottesman,
Section 13.3). -/
noncomputable def cg (Pls : List (List (Option Bc × Pauli (N × lam))))
    (C : (ℕ → F2) → (Bc → F2) → Pauli (N × lam)) : List (MLoc V Bc) :=
  forE (rot F w t x₀ n) Pls 0 ++
    pau (dW w) fun r θ => lop F (Fin 2 × N) (eb 0 (C r θ))

/-- The product of rotations, the first one applied first. -/
noncomputable def rotV {Λ : Type} [Fintype Λ] [DecidableEq Λ] (θ : Bc → F2) :
    List (List (Option Bc × Pauli Λ)) → Matrix (Λ → F2) (Λ → F2) ℂ
  | [] => 1
  | Pl :: Pls => rotV θ Pls * (1 + Complex.I • toMatrix (enV θ Pl))

/-- **The measurement of `Z`** on the datum `n`. -/
noncomputable def mz (l : ℕ) : List (MLoc V Bc) :=
  lm F w t x₀ (one Bc (eb 0 (aZ n))) l

/-- **The logical outcome** of the measurement of `Z`. -/
noncomputable def mzV (Bc : Type) (l : ℕ) (r : ℕ → F2) : F2 :=
  lB F w t x₀ (one Bc (eb 0 (aZ n))) l (eb 0 (aZ n)) r

/-- **The preparation of `|0⟩`** on the datum `n` (Gottesman, Section 13.1). -/
noncomputable def pz (l : ℕ) : List (MLoc V Bc) :=
  mz F w t x₀ n l ++ pau (dW w) fun r _ => lop F (Fin 2 × N)
    (eb 0 (pw (aX n) (mzV F w t x₀ n Bc l r)))

variable {F z₀ w t x₀ n} [DecidableEq V] [Fintype V] {θ : Bc → F2} {s R l : ℕ} {r r' : ℕ → F2}
  {M : Matrix (V → F2) (V → F2) ℂ} {T : Matrix (V → F2) J ℂ} {𝓛 : Set (Matrix (N × lam → F2) J ℂ)}
  {C₀ : Type} [DecidableEq C₀] {p : V → C₀}

omit [Fintype κ] [DecidableEq κ] in
/-- A logical Pauli operator on the data. -/
theorem pau_DS (hw : Spaced p (Prod.map id cl) w) {C : (ℕ → F2) → (Bc → F2) → Pauli (N × lam)}
    (h : MRun p θ l (pau (dW w) fun r θ => lop F (Fin 2 × N) (eb 0 (C r θ)))
      s r r' M) (hT : T ∈ DS cl F z₀ (dW w) R 𝓛) :
    M * T ∈ DS cl F z₀ (dW w) (R + s) ((fun L => toMatrix (C r θ) * L) '' 𝓛) := by
  refine ES_mono le_rfl ?_ (pau_ES hw h hT)
  rintro _ ⟨_, ⟨x, L, hL, rfl⟩, rfl⟩
  refine Submodule.subset_span ⟨x, _, ⟨L, hL, rfl⟩, ?_⟩
  change toMatrix (eb 0 (C r θ)) * (iot x * L) = _
  rw [← Matrix.mul_assoc, data_mul_iot, Matrix.mul_assoc]

/-- **A sequence of rotations and a Pauli operator** with `s` faults adds at most `s` errors
(Gottesman, Section 13.3). -/
theorem cg_DS (hw : Spaced p (Prod.map id cl) w) (hF : F.IsMinCol cl)
    (hd : S.ColDistGE cl (2 * t + 1))
    {Pls : List (List (Option Bc × Pauli (N × lam)))} {C : (ℕ → F2) → (Bc → F2) → Pauli (N × lam)}
    (hP : ∀ Pl ∈ Pls, enV θ Pl * enV θ Pl = 1) {C₀ : Pauli (N × lam)}
    (hC : ∀ r₁, (Pls = [] → r₁ = r) → C r₁ θ = C₀)
    (h : MRun p θ 0 (cg F w t x₀ n Pls C) s r r' M) (hR : R + s ≤ t)
    (hT : T ∈ DS cl F z₀ (dW w) R 𝓛) :
    M * T ∈ DS cl F z₀ (dW w) (R + s) ((fun L => toMatrix C₀ * (rotV θ Pls * L)) '' 𝓛) := by
  have key : ∀ (Pls : List (List (Option Bc × Pauli (N × lam)))),
      (∀ Pl ∈ Pls, enV θ Pl * enV θ Pl = 1) → ∀ {l s R : ℕ} {r r' : ℕ → F2}
      {M : Matrix (V → F2) (V → F2) ℂ} {T : Matrix (V → F2) J ℂ}
      {𝓛 : Set (Matrix (N × lam → F2) J ℂ)}, MRun p θ l (forE (rot F w t x₀ n) Pls l) s r r' M →
      R + s ≤ t → T ∈ DS cl F z₀ (dW w) R 𝓛 → (Pls = [] → r' = r) ∧
        M * T ∈ DS cl F z₀ (dW w) (R + s) ((fun L => rotV θ Pls * L) '' 𝓛) := by
    intro Pls
    induction Pls with
    | nil =>
      intro _ l s R r r' M T 𝓛 h _ hT
      cases h
      refine ⟨fun _ => rfl, ?_⟩
      rw [Matrix.one_mul]
      refine ES_mono le_rfl ?_ hT
      rintro _ ⟨x, L, hL, rfl⟩
      exact Submodule.subset_span ⟨x, _, ⟨L, hL, Matrix.one_mul L⟩, rfl⟩
    | cons Pl Pls ih =>
      intro hP l s R r r' M T 𝓛 h hR hT
      obtain ⟨s₁, s₂, r₁, M₁, M₂, h1, h2, rfl, rfl⟩ := MRun.append_inv h
      refine ⟨fun h => absurd h (List.cons_ne_nil _ _), ?_⟩
      have e1 := rot_DS hw hF hd (hP Pl List.mem_cons_self) h1 (by omega) hT
      have e2 := (ih (fun Pl h => hP Pl (List.mem_cons_of_mem _ h)) h2 (by omega) e1).2
      rw [Matrix.mul_assoc]
      refine ES_mono (by omega) ?_ e2
      rintro _ ⟨x, _, ⟨_, ⟨L, hL, rfl⟩, rfl⟩, rfl⟩
      refine Submodule.subset_span ⟨x, _, ⟨L, hL, rfl⟩, ?_⟩
      simp only [rotV, Matrix.mul_assoc]
  obtain ⟨s₁, s₂, r₁, M₁, M₂, h1, h2, rfl, rfl⟩ := MRun.append_inv h
  obtain ⟨h3, h4⟩ := key Pls hP h1 (by omega) hT
  have h5 := pau_DS hw h2 h4
  rw [hC r₁ h3] at h5
  rw [Matrix.mul_assoc]
  refine ES_mono (by omega) ?_ h5
  rintro _ ⟨x, _, ⟨_, ⟨L, hL, rfl⟩, rfl⟩, rfl⟩
  exact Submodule.subset_span ⟨x, _, ⟨L, hL, rfl⟩, rfl⟩

/-- **The measurement of a logical `Z`** with `s` faults (Gottesman, Section 12.4). -/
theorem mz_DS (hw : Spaced p (Prod.map id cl) w) (hF : F.IsMinCol cl)
    (hd : S.ColDistGE cl (2 * t + 1))
    (h : MRun p θ l (mz F w t x₀ n l) s r r' M) (hR : R + s ≤ t) (hT : T ∈ DS cl F z₀ (dW w) R 𝓛) :
    M * T ∈ DS cl F z₀ (dW w) (R + s)
      ((fun L => (1 + sgn (mzV F w t x₀ n Bc l r') • toMatrix (aZ n)) * L) '' 𝓛) := by
  have e1 := lm_ES (z₀ := z₀) hw hF hd (enV_one θ _) (by rw [← map_mul, aZ_sq, map_one]) h hR hT
  refine ES_mono le_rfl ?_ e1
  rintro _ ⟨_, ⟨x, L, hL, rfl⟩, rfl⟩
  refine Submodule.subset_span ⟨x, _, ⟨L, hL, rfl⟩, ?_⟩
  change (1 + _ • toMatrix (eb 0 (aZ n))) * (iot x * L) = _
  rw [← Matrix.mul_assoc, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, data_mul_iot,
    ← Matrix.mul_assoc, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
  rfl

/-- **The preparation of a logical `|0⟩`** with `s` faults (Gottesman, Section 13.1). -/
theorem pz_DS (hw : Spaced p (Prod.map id cl) w) (hF : F.IsMinCol cl)
    (hd : S.ColDistGE cl (2 * t + 1))
    (h : MRun p θ l (pz F w t x₀ n l) s r r' M) (hR : R + s ≤ t) (hT : T ∈ DS cl F z₀ (dW w) R 𝓛) :
    ∃ b : F2, M * T ∈ DS cl F z₀ (dW w) (R + s)
      ((fun L => toMatrix (pw (aX n) b) * ((1 + sgn b • toMatrix (aZ n)) * L)) '' 𝓛) := by
  obtain ⟨s₁, s₂, r₁, M₁, M₂, h1, h2, rfl, rfl⟩ := MRun.append_inv h
  refine ⟨mzV F w t x₀ n Bc l r₁, ?_⟩
  have h3 := pau_DS hw (C := fun r _ => pw (aX n) (mzV F w t x₀ n Bc l r)) h2
    (mz_DS hw hF hd h1 (by omega) hT)
  rw [Matrix.mul_assoc]
  refine ES_mono (by omega) ?_ h3
  rintro _ ⟨x, _, ⟨_, ⟨L, hL, rfl⟩, rfl⟩, rfl⟩
  exact Submodule.subset_span ⟨x, _, ⟨L, hL, rfl⟩, rfl⟩

end Program

end StabKit

end HilbertMB
