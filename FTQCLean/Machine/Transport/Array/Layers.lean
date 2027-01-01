/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Array.CNOT

/-!
# Compiling CSS extraction layers

A proper common clock suffices to implement all the prescribed gates without contention.
The stronger measuring condition is used separately to identify the resulting operator.
-/

open Finset Matrix ConstantOverheadCSS ExtractionSchedule

namespace AtomArray.Transport

variable {Q X Z : Type} {S : ℕ} {HX : Matrix X Q F2} {HZ : Matrix Z Q F2}
  {τX : X → Q → Fin S} {τZ : Z → Q → Fin S} {k : ℕ}

private theorem gate_cases {g : Wire Q X Z × Wire Q X Z} (hg : IsGateAt HX τX HZ τZ k g) :
    (∃ i q, g = (.inr (.inl i), .inl q) ∧ HX i q ≠ 0 ∧ (τX i q).val = k) ∨
    (∃ j q, g = (.inl q, .inr (.inr j)) ∧ HZ j q ≠ 0 ∧ (τZ j q).val = k) := by
  rcases g with ⟨(_ | _ | _), (_ | _ | _)⟩ <;> simp only [IsGateAt] at hg
  · exact Or.inr ⟨_, _, rfl, hg⟩
  · exact Or.inl ⟨_, _, rfl, hg⟩

private theorem layer_matching (h : IsProperCSS HX HZ τX τZ)
    {l : List (Wire Q X Z × Wire Q X Z)} (hl : l.Nodup)
    (hg : ∀ g ∈ l, IsGateAt HX τX HZ τZ k g) :
    (l.flatMap fun e ↦ [e.1, e.2]).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro g hmem
    rcases gate_cases (hg g hmem) with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> simp
  · refine hl.imp_of_mem fun {g f} ha hb hne ↦ ?_
    rcases gate_cases (hg g ha) with ⟨i, q, rfl, hi, hτ⟩ | ⟨i, q, rfl, hi, hτ⟩ <;>
      rcases gate_cases (hg f hb) with ⟨j, r, rfl, hj, hσ⟩ | ⟨j, r, rfl, hj, hσ⟩
    · have hq : q ≠ r := by
        rintro rfl
        exact hne (by rw [h.1.2 q i j hi hj (Fin.ext (hτ.trans hσ.symm))])
      have hi' : i ≠ j := by
        rintro rfl
        exact hq (h.1.1 i q r hi hj (Fin.ext (hτ.trans hσ.symm)))
      simp [Function.onFun, hq.symm, hi'.symm]
    · have hq : q ≠ r := by
        rintro rfl
        exact h.2.2 q i j hi hj (Fin.ext (hτ.trans hσ.symm))
      simp [Function.onFun, hq.symm]
    · have hq : q ≠ r := by
        rintro rfl
        exact h.2.2 q j i hj hi (Fin.ext (hσ.trans hτ.symm))
      simp [Function.onFun, hq.symm]
    · have hq : q ≠ r := by
        rintro rfl
        exact hne (by rw [h.2.1.2 q i j hi hj (Fin.ext (hτ.trans hσ.symm))])
      have hi' : i ≠ j := by
        rintro rfl
        exact hq (h.2.1.1 i q r hi hj (Fin.ext (hτ.trans hσ.symm)))
      simp [Function.onFun, hq.symm, hi'.symm]

variable [Fintype Q] [Fintype X] [Fintype Z] [DecidableEq Q] [DecidableEq X] [DecidableEq Z]
  {t u : ℕ} {F ticks : ℕ → ℕ} {params : Params}

/-- Implement any number of layers of a proper CSS clock, with the exact basis-state
pullback of the existing extraction circuit. Includes the return trip for every layer. -/
theorem GridSpec.layers (h : GridSpec params t u F ticks) {W : Finset Point}
    (hW : square 0 (3 * 2 ^ (t + 1)) ⊆ W)
    (p : Wire Q X Z ↪ Slot (t + 1)) (hN : Fintype.card (Wire Q X Z) ≤ 4 ^ t)
    (hp : IsProperCSS HX HZ τX τZ) (n : ℕ) :
    ∃ m : FlatCircuit (Wire Q X Z),
      Implements params u F W (centre p) (centre p) m
        (n * (48 * (t + 1) + 5)) (n * layerTime params t ticks) ∧
      m.numMeas = 0 ∧ ∀ (ψ : (Wire Q X Z → F2) → ℂ) (s : Wire Q X Z → F2),
        (zeroOp m *ᵥ ψ) s = ψ (layersMap HX τX HZ τZ n s) := by
  classical
  induction n with
  | zero =>
    simp only [zero_mul]
    exact ⟨[], Implements.nil (fun i ↦ hW (centre_mem p i)),
      rfl, fun ψ s ↦ congrFun (Matrix.one_mulVec ψ) s⟩
  | succ n ih =>
    obtain ⟨m, hm, h0, hop⟩ := ih
    let l := (univ.filter (IsGateAt HX τX HZ τZ n)).toList
    have hl : l.Nodup := nodup_toList _
    have hg : ∀ g, g ∈ l ↔ IsGateAt HX τX HZ τZ n g := by simp [l]
    have hd := layer_matching hp hl fun g hmem ↦ (hg g).mp hmem
    rw [Nat.succ_mul n, Nat.succ_mul n]
    refine ⟨m ++ Transport.controlled l, hm.append (h.controlled hW p hN hd), ?_, fun ψ s ↦ ?_⟩
    · simp [FlatCircuit.numMeas_append, h0, numMeas_controlled]
    · rw [zeroOp_append, ← mulVec_mulVec, zeroOp_controlled hd, hop,
        layerMap_eq_foldr hp n l hl hg, layersMap]

end AtomArray.Transport
