/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Gadgets.Noiseless.EncNorm

/-!
# Encoded states of a register with discarded qubits

During a noiseless simulation, the state of the register of blocks `Q × B ⊕ Anc` is the encoder
of the register applied to the simulated state, followed by an operator `J` that records the
qubits already discarded (the ancillas of finished gadgets and the blocks already measured), the
set `D`. The operator `J` commutes with every operator acting off `D`, and multiplies squared
norms by the weight `c` on states vanishing off `D` (`Noiseless.EncState`).

A gadget identity on a local register disjoint from `D` (`Noiseless.LocReg.placeAlong_mul_enc`)
transforms an encoded state into an encoded state (`Noiseless.EncState.lift`), with the local
discarded qubits added to `D` and their squared norm to the weight. At the end the squared norm
of the state is the weight times the squared norm of the simulated state
(`Noiseless.EncState.vecNormSq_eq`).

Source: Aliferis–Gottesman–Preskill, quant-ph/0504218, §3; Gottesman, *Surviving as a Quantum
Computer in a Classical World*, Section 10.1.3.

## Main definitions

* `FTQCLean.Tower.Noiseless.EncState`: an encoded state with discarded qubits.

## Main statements

* `FTQCLean.Tower.Noiseless.EncState.lift`, `FTQCLean.Tower.Noiseless.EncState.vecNormSq_eq`.
-/

open Finset Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace FTQCLean.Tower.Noiseless

section Junk

variable {T J : Type} [Fintype T] [DecidableEq T] [Fintype J] [DecidableEq J]

theorem junkMat_one_mulVec (a : J ↪ T) (χ : (J → F2) → ℂ) (v : (T → F2) → ℂ) :
    junkMat a χ 1 *ᵥ v = junk a χ v := by
  rw [junkMat_mulVec, one_mulVec]

theorem vanishOff_junk {D : Finset T} (a : J ↪ T) (hD : ∀ j, a j ∉ D) (χ : (J → F2) → ℂ)
    {v : (T → F2) → ℂ} (hv : VanishOff (D ∪ univ.map a) v) : VanishOff D (junk a χ v) := by
  intro y hy t ht
  have h1 : v (Finset.piecewise (univ.map a) 0 y) ≠ 0 := right_ne_zero_of_mul hy
  have h2 := hv _ h1 t (mem_union_left _ ht)
  have hta : t ∉ univ.map a := by
    simp only [mem_map, mem_univ, true_and, not_exists]
    exact fun j hj => hD j (hj ▸ ht)
  simpa [Finset.piecewise, hta] using h2

theorem vanishOff_mono {D D' : Finset T} (h : D' ⊆ D) {v : (T → F2) → ℂ} (hv : VanishOff D v) :
    VanishOff D' v :=
  fun y hy t ht => hv y hy t (h ht)

end Junk

variable {Q B Anc : Type} [Fintype Q] [DecidableEq Q] [Fintype B] [DecidableEq B] [Fintype Anc]
  [DecidableEq Anc]

/-- **An encoded state with discarded qubits `D`**: `Φ = J (enc ω ψ)` for an operator `J` that
commutes with every operator placed off `D` and multiplies squared norms by `c` on states vanishing
off `D`. -/
def EncState (D : Finset (Q × B ⊕ Anc)) (ω : Q → Matrix (B → F2) F2 ℂ) (c : ℝ)
    (Φ : (Q × B ⊕ Anc → F2) → ℂ) (ψ : (Q → F2) → ℂ) : Prop :=
  ∃ Jm : Matrix (Q × B ⊕ Anc → F2) (Q × B ⊕ Anc → F2) ℂ, Φ = Jm *ᵥ (enc ω *ᵥ ψ) ∧
    (∀ (S : Type) [Fintype S] [DecidableEq S] (e : S ↪ Q × B ⊕ Anc)
      (K : Matrix (S → F2) (S → F2) ℂ), (∀ s, e s ∉ D) →
        Commute Jm (ManyBody.placeAlong (X := fun _ : Q × B ⊕ Anc => F2) e K)) ∧
    ∀ v, VanishOff D v → vecNormSq (Jm *ᵥ v) = c * vecNormSq v

namespace EncState

theorem init (ω : Q → Matrix (B → F2) F2 ℂ) (ψ : (Q → F2) → ℂ) :
    EncState (Anc := Anc) ∅ ω 1 (enc ω *ᵥ ψ) ψ :=
  ⟨1, (one_mulVec _).symm, fun _ _ _ _ _ _ => Commute.one_left _, fun v _ => by
    rw [one_mulVec, one_mul]⟩

/-- **A gadget identity transforms encoded states.** -/
theorem lift {P S A J : Type} [Fintype P] [DecidableEq P] [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq J]
    {D : Finset (Q × B ⊕ Anc)} {ω : Q → Matrix (B → F2) F2 ℂ} {c : ℝ}
    {Φ : (Q × B ⊕ Anc → F2) → ℂ} {ψ : (Q → F2) → ℂ} (h : EncState D ω c Φ ψ)
    (r : LocReg Q B Anc P S A) (hD : ∀ s, r.e s ∉ D) (ω' : P → Matrix (B → F2) F2 ℂ)
    (K : Matrix (S → F2) (S → F2) ℂ) (a : J ↪ S) (χ : (J → F2) → ℂ)
    (U : Matrix (P → F2) (P → F2) ℂ)
    (hK : K * encLoc r.blkL r.ancL (fun p => ω (r.ι p)) =
      junkMat a χ (encLoc r.blkL r.ancL ω') * U) :
    EncState (D ∪ univ.map (a.trans r.e)) (Function.extend r.ι ω' ω) (c * vecNormSq χ)
      (ManyBody.placeAlong (X := fun _ : Q × B ⊕ Anc => F2) r.e K *ᵥ Φ)
      (ManyBody.placeAlong (X := fun _ : Q => F2) r.ι U *ᵥ ψ) := by
  obtain ⟨Jm, rfl, hcomm, hnsq⟩ := h
  refine ⟨Jm * junkMat (a.trans r.e) χ 1, ?_, ?_, ?_⟩
  · have h1 := r.placeAlong_mul_enc ω ω' K a χ U hK
    rw [junkMat_eq_mul] at h1
    calc ManyBody.placeAlong (X := fun _ : Q × B ⊕ Anc => F2) r.e K *ᵥ (Jm *ᵥ (enc ω *ᵥ ψ))
        = ((ManyBody.placeAlong (X := fun _ : Q × B ⊕ Anc => F2) r.e K * Jm) * enc ω) *ᵥ ψ := by
          simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = (Jm * (ManyBody.placeAlong (X := fun _ : Q × B ⊕ Anc => F2) r.e K * enc ω)) *ᵥ ψ := by
          rw [← (hcomm S r.e K hD).eq, Matrix.mul_assoc]
      _ = _ := by
          rw [h1]
          simp only [mulVec_mulVec, Matrix.mul_assoc]
  · intro S' _ _ e K' he
    exact (hcomm S' e K' fun s hs => he s (mem_union_left _ hs)).mul_left
      (commute_junkMat_placeAlong _ χ e (fun j s hjs => he s (by
        rw [← hjs]
        exact mem_union_right _ (mem_map_of_mem _ (mem_univ j)))) K')
  · intro v hv
    have hD' : ∀ j, (a.trans r.e) j ∉ D := fun j => hD (a j)
    rw [← mulVec_mulVec, junkMat_one_mulVec, hnsq _ (vanishOff_junk _ hD' χ hv),
      vecNormSq_junk _ χ v (vanishOff_mono subset_union_right hv), mul_assoc]

/-- **At the end, the squared norm is the weight times the simulated squared norm.** -/
theorem vecNormSq_eq {D : Finset (Q × B ⊕ Anc)} {ω : Q → Matrix (B → F2) F2 ℂ} {c : ℝ}
    {Φ : (Q × B ⊕ Anc → F2) → ℂ} {ψ : (Q → F2) → ℂ} (h : EncState D ω c Φ ψ)
    (hv : VanishOff D (enc ω *ᵥ ψ))
    (hω : ∀ q, ManyBody.placeAt (X := fun _ : Q => F2) q ((ω q)ᴴ * ω q) *ᵥ ψ = ψ) :
    vecNormSq Φ = c * vecNormSq ψ := by
  obtain ⟨Jm, rfl, -, hnsq⟩ := h
  rw [hnsq _ hv, vecNormSq_enc ω ψ hω]

end EncState

/-- The encoded state vanishes off the ancillas and the blocks whose encoders vanish off the
zero configuration. -/
theorem vanishOff_enc (ω : Q → Matrix (B → F2) F2 ℂ) (ψ : (Q → F2) → ℂ)
    (D : Finset (Q × B ⊕ Anc))
    (hD : ∀ q b, (.inl (q, b) : Q × B ⊕ Anc) ∈ D → ∀ z w, ω q z w ≠ 0 → z = 0) :
    VanishOff D (enc ω *ᵥ ψ) := by
  intro y hy t ht
  obtain ⟨x, hx⟩ : ∃ x, enc ω y x ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hy (by simp [mulVec, dotProduct, hc])
  simp only [enc] at hx
  have hanc : ∀ a, y (.inr a) = 0 := by
    by_contra hc
    exact hx (by rw [ite_eq_right hc, zero_mul])
  have hprod := right_ne_zero_of_mul hx
  rcases t with ⟨q, b⟩ | a
  · exact congrFun (hD q b ht _ _ (prod_ne_zero_iff.1 hprod q (mem_univ q))) b
  · exact hanc a

end FTQCLean.Tower.Noiseless
