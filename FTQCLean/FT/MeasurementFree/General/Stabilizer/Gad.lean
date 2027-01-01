/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.General.Stabilizer.Rot
/-!
# Clifford gates, measurements and preparations of logical qubits (Sections 12.4 and 13.3)

Gottesman, Sections 12.2.3, 12.4, 13.3. The gadgets of the Clifford gates are sequences of
rotations of the logical data followed by a Pauli operator; the gadget of the measurement of a
logical qubit measures the logical operator `Z`; the gadget of the preparation of `|0⟩` measures
`Z` and applies `X` if the outcome is `1`.

## Main statements

* `cg`, `cg_DS`: a sequence of rotations and a Pauli operator.
* `anT`, `off_ES`: the locations on the ancillas alone that apply the identity.
* `mz`, `mz_DS`; `pz`, `pz_DS`: the measurement of `Z` and the preparation of `|0⟩`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 12.2.3, 12.4, 13.3.
-/

open Finset Matrix

namespace HilbertMB

namespace StabKit

open Pauli HilbertStrip SteaneCh Wire
open PauliFrame.ECCircuit (sgn sgn_add sgn_zero sgn_mul_self)

section Anc

variable {D V Bc : Type} [Fintype D] (w : D ⊕ D ⊕ Unit ↪ V)

/-- **The identity on the ancillas** of a gadget, one Pauli location on each of them. -/
noncomputable def anT : List (MLoc V Bc) :=
  .pauli (qW w) (fun _ _ => 0) (fun _ _ => 0) :: pau (cW w) fun _ _ => 1

/-- The locations of the identity on the ancillas. -/
theorem mem_anT {k : MLoc V Bc} : k ∈ anT w ↔
    k = .pauli (qW w) (fun _ _ => 0) (fun _ _ => 0) ∨
      ∃ x, k = .pauli (cW w x) (fun _ _ => 0) fun _ _ => 0 := by
  rw [anT, List.mem_cons, pau, List.mem_map]
  exact or_congr Iff.rfl ⟨fun ⟨x, _, h⟩ => ⟨x, h.symm⟩, fun ⟨x, h⟩ => ⟨x, Fintype.mem_univList x,
      h.symm⟩⟩

/-- The number of locations of the identity on the ancillas. -/
theorem length_anT : (anT (Bc := Bc) w).length = Fintype.card D + 1 := by
  rw [anT, List.length_cons, pau, List.length_map, length_sites]

end Anc

section Off

variable {ι κ Λ lam Bc V J : Type} [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]
  [Fintype lam] [DecidableEq lam] {S : StabCode ι} {Cl : Type} [DecidableEq Cl] {cl : ι → Cl}
  {F : S.Frame lam κ} {z₀ : F.toLogicalFrame.ZeroState} {d : Λ × ι ↪ V} {R : ℕ}
  {𝓚 : Set (Matrix (Λ × lam → F2) J ℂ)} [DecidableEq V] [Fintype V] {θ : Bc → F2}
  {C₀ : Type} [DecidableEq C₀] {p : V → C₀}

/-- **An operator away from the data** changes no error of an encoded state. -/
theorem supp_mul_ES {B : Matrix (V → F2) (V → F2) ℂ} {s : Finset V}
    (hB : Matrix.IsSupportedOn (X := fun _ : V => F2) B s) (hs : ∀ y, d y ∉ s)
    {T : Matrix (V → F2) J ℂ} (hT : T ∈ ES cl F z₀ d R 𝓚) : B * T ∈ ES cl F z₀ d R 𝓚 := by
  refine mul_mem_of_span ?_ hT
  rintro _ ⟨y, E, L, hE, hL, rfl⟩
  refine Submodule.span_le.2 ?_ (mul_ket_mem_span hB y (toMatrix E * (encP F z₀ 0 * L)))
  rintro _ ⟨z', E', -, hE', rfl⟩
  obtain ⟨c, hc⟩ := exists_toMatrix_eq_smul (P := E') (Q := 1)
    (funext fun x => (hE' x (hs x)).1) (funext fun x => (hE' x (hs x)).2)
  rw [hc, map_one, Matrix.smul_mul, Matrix.one_mul, ket_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨z', E, L, hE, hL, rfl⟩)

/-- **Pauli locations away from the data**, faulty or not, change no error of an encoded state. -/
theorem off_ES {P : List (MLoc V Bc)}
    (hP : ∀ k ∈ P, ∃ v f g, k = .pauli v f g ∧ ∀ y, p v ≠ p (d y)) {l s : ℕ} {r r' : ℕ → F2}
    {M : Matrix (V → F2) (V → F2) ℂ} (h : MRun p θ l P s r r' M) {T : Matrix (V → F2) J ℂ}
    (hT : T ∈ ES cl F z₀ d R 𝓚) : M * T ∈ ES cl F z₀ d R 𝓚 := by
  induction P generalizing l s r r' M T with
  | nil =>
    cases h
    rwa [Matrix.one_mul]
  | cons k P ih =>
    obtain ⟨s₁, s₂, r₁, M₁, M₂, h1, h2, rfl, rfl⟩ := h.cons_inv
    obtain ⟨v, f, g, rfl, hv⟩ := hP k List.mem_cons_self
    rw [Matrix.mul_assoc]
    refine ih (fun k hk => hP k (List.mem_cons_of_mem _ hk)) h2 (supp_mul_ES (s := spread p {v})
      ?_ (fun y hy => ?_) hT)
    · cases h1 with
      | ok h1 =>
        obtain ⟨-, rfl⟩ := h1
        exact (MFGad.isSupportedOn_on1 v _).mono (subset_spread p _)
      | fault hB _ => exact hB
    · obtain ⟨a, ha, h⟩ := mem_spread.1 hy
      rw [mem_singleton.1 ha] at h
      exact hv y h

/-- **The identity on the ancillas**, faulty or not, changes no error of an encoded state. -/
theorem anT_ES {w : (Λ × ι) ⊕ (Λ × ι) ⊕ Unit ↪ V} (hw : Spaced p (Prod.map id cl) w) {l s : ℕ}
    {r r' : ℕ → F2} {M : Matrix (V → F2) (V → F2) ℂ} (h : MRun p θ l (anT w) s r r' M)
    {T : Matrix (V → F2) J ℂ} (hT : T ∈ ES cl F z₀ (dW w) R 𝓚) :
    M * T ∈ ES cl F z₀ (dW w) R 𝓚 :=
  off_ES (fun _ hk => ((mem_anT w).1 hk).elim (fun h => ⟨_, _, _, h, hw.anc_ne_dat⟩)
    fun ⟨x, h⟩ => ⟨_, _, _, h, hw.cat_ne_dat x⟩) h hT

end Off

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
