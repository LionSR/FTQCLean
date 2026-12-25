/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CliffordAncilla
import FTQCLean.FT.Tower.FactoryNoise
import FTQCLean.FT.ConstantOverheadExtractionRegister

/-!
# Constant overhead for Clifford gates, with circuits for the factories

`constant_overhead_circuit_output` has the factories as a hypothesis. Here they are circuits: the
Steane towers over the preparation circuits of the ancillas.

## Main statements

* `ConstantOverheadProtocol.exists_adversary`: an adversary that sees all faults can be replaced by
  one that sees only the places with an error.
* `ConstantOverheadProtocol.constant_overhead_clifford_output` (**constant overhead for Clifford
  gates**): the theorem with factories that are circuits, under one noise on all locations.

## Restrictions

The gates are Clifford gates; a universal set needs factories of magic states. The block sizes are
`n ≤ γ W ^ α` with `α < 1/2`. The faults of a factory do not depend on its measurement outcomes,
and the classical computation has no faults and takes no time. **Idle qubits inside the factories
have no faults**: only the locations listed in the programs have them, and the preparation circuit
and the gadgets of the simulation do not list the waits of the qubits that a gate does not touch.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Main Theorem and Sections 3–7.
-/

open Finset Matrix PauliFrame PauliFrame.ECCircuit ConstantOverhead ConstantOverheadCircuit
  ConstantOverheadCSS ConstantOverheadTeleport ConstantOverheadMemory ExtractionSchedule STower
  STower.OutCircuit

namespace ConstantOverheadProtocol

/-! ### Averaging the adversary over the faults of the factories -/

/-- **The adversary on the places.** An adversary that sees all faults `x` is, for an event that
depends only on `f x` and its answer `e`, as good as one that sees only `f x`. -/
theorem exists_adversary {X Y L : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Fintype L]
    [DecidableEq L] (f : X → Finset L) {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) {κ : X → Y → ℝ}
    (hκ0 : ∀ x y, 0 ≤ κ x y) (hκ1 : ∀ x, ∑ y, κ x y = 1) :
    ∃ adv : Finset L → Y → ℝ, (∀ ω y, 0 ≤ adv ω y) ∧ (∀ ω, ∑ y, adv ω y = 1) ∧
      ∀ (E : Finset L → Y → Prop) [∀ ω y, Decidable (E ω y)],
        ∑ x, ∑ y, (if E (f x) y then w x * κ x y else 0) =
          ∑ ω, ∑ y, if E ω y then mapLaw f w ω * adv ω y else 0 := by
  let g : Finset L → Y → ℝ := fun ω y => ∑ x, if f x = ω then w x * κ x y else 0
  have hg0 : ∀ ω y, 0 ≤ g ω y := fun ω y => sum_nonneg fun x _ => by
    split_ifs
    · exact mul_nonneg (hw x) (hκ0 x y)
    · exact le_rfl
  have hg1 : ∀ ω, ∑ y, g ω y = mapLaw f w ω := fun ω => by
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    split_ifs
    · rw [← mul_sum, hκ1, mul_one]
    · exact sum_const_zero
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine ⟨fun ω y => if mapLaw f w ω = 0 then κ x₀ y else g ω y / mapLaw f w ω,
    fun ω y => ?_, fun ω => ?_, fun E _ => ?_⟩
  · beta_reduce
    split_ifs
    · exact hκ0 _ _
    · exact div_nonneg (hg0 ω y) (mapLaw_nonneg hw ω)
  · beta_reduce
    split_ifs with h
    · exact hκ1 _
    · rw [← sum_div, hg1, div_self h]
  · have h1 : ∀ ω y, mapLaw f w ω *
        (if mapLaw f w ω = 0 then κ x₀ y else g ω y / mapLaw f w ω) = g ω y := fun ω y => by
      split_ifs with h
      · rw [h, zero_mul]
        exact ((sum_eq_zero_iff_of_nonneg fun y _ => hg0 ω y).1 ((hg1 ω).trans h) y
          (mem_univ y)).symm
      · exact mul_div_cancel₀ _ h
    simp only [h1]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    simp only [g, ← sum_filter]
    rw [sum_filter, sum_filter]
    simp only [sum_filter]
    have h2 : ∀ ω, (if E ω y then ∑ x, (if f x = ω then w x * κ x y else 0) else 0) =
        ∑ x, if f x = ω then (if E (f x) y then w x * κ x y else 0) else 0 := fun ω => by
      split_ifs with h
      · refine sum_congr rfl fun x _ => ?_
        split_ifs with h3 h4
        · rfl
        · exact absurd (h3 ▸ h) h4
        · rfl
      · refine (sum_eq_zero fun x _ => ?_).symm
        split_ifs with h3 h4
        · exact absurd (h3 ▸ h4) h
        · rfl
        · rfl
    simp only [h2]
    rw [sum_comm]
    simp

/-! ### The theorem -/

section Clifford

variable {β Q Cp Cb : Type} {S D : ℕ}

/-- The qubits of the active blocks of a step. -/
abbrev ActReg (act : ℕ → β → Prop) (Q : Type) (t : ℕ) : Type := {b // act t b} × Q

/-- The place of the qubit of an ancilla: the block `1` of the ancilla of step `t` is delivered as
the new block, and the block `0` is measured with the old block. -/
def ancPlace (act : ℕ → β → Prop) :
    (Σ t : Fin D, Fin 2 × ActReg act Q t) → RegLoc β Q Cp Cb S D :=
  fun j => if j.2.1 = 1 then .inr (.inl (j.2.2.1, j.1, j.2.2.2))
    else .inr (.inr (j.2.2.1, j.1, j.2.2.2))

theorem ancPlace_injective (act : ℕ → β → Prop) :
    Function.Injective (ancPlace (Q := Q) (Cp := Cp) (Cb := Cb) (S := S) (D := D) act) := by
  rintro ⟨t, s, ⟨b, hb⟩, q⟩ ⟨t', s', ⟨b', hb'⟩, q'⟩ h
  have hs : ∀ s : Fin 2, s = 0 ∨ s = 1 := by decide
  rcases hs s with rfl | rfl <;> rcases hs s' with rfl | rfl <;> cases h <;> rfl

variable (F : CSSLDPCFamily)

open scoped Classical in
/-- **Gottesman's constant-overhead theorem for Clifford gates, with factories that are circuits**
(Gottesman `1310.2984v3`, Main Theorem, Sections 3–7, for Clifford gates). As
`constant_overhead_circuit_output`, and the factories are no hypothesis. In step `t` the gate is a
Clifford circuit `G t` on the active blocks and the ancilla is `vecState (U Π)`, `U` the matrix of
`G t` and `Π` the projector on a stabilizer code `Sg t`. It is the output of the Steane tower with
`k` levels over `prepareC (V t)` (`STower.exists_factory_ancilla`), and two factories fit in the
space bound.

All listed locations, those of the factories and the others `X`, are faulty under one local
stochastic law of rate `p`, and an adversary that sees all faults chooses the Pauli errors at the
places `errPlaces` that can have one (all places, if a factory fails). That the errors of the
factories sit there is `STower.exists_factory_ancilla`. The map `d` charges a location outside the
factories to the place of the register where its fault acts, at most `c` to one place: an
extraction location to itself, and the gates and measurements of a teleportation to the qubit they
act on. The exponent satisfies `α < 1/2`, because a factory has about `n ^ 2` qubits.

Restrictions: the gates are Clifford gates, the block sizes are `n ≤ γ W ^ α` with `α < 1/2`, and
the classical computation has no faults and takes no time. The faults of a factory do not depend on
its measurement outcomes, and qubits that wait inside a factory while others act have no faults,
unless the wait is in the program. -/
theorem constant_overhead_clifford_output {C : ∀ m, CSSCode (F.Q m)}
    (hC : ∀ m, IsCodeOf (C m) (F.Pp m) (F.Pb m)) (S κ c : ℕ) {α β A ε η p : ℝ}
    (hα0 : 0 < α) (hα : α * 2 < 1) (hβ : 0 ≤ β) (hA : 0 ≤ A)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 < η) (hp0 : 0 ≤ p) (hp1 : 2 * (327645 * p) ≤ 1)
    (hp : (c + 1644) * p < histThreshold F S) :
    ∃ W₀ : ℕ, ∀ W D : ℕ, W₀ ≤ W → (D : ℝ) ≤ A * (W : ℝ) ^ β →
      ∃ m k : ℕ, F.k m ≤ W ∧ (W : ℝ) ^ α < F.n m ∧ (F.n m : ℝ) ≤ F.γ * (W : ℝ) ^ α ∧
        ((F.spacetimeFamily 0).physQubits κ m W : ℝ) +
            2 * facQubits (facConst 484) 2 facExp (F.n m) (ancTarget ε (2 * (D + 1) ^ 2)) ≤
          (κ / F.R + η) * W ∧
        ∀ (τp : F.Cp m → F.Q m → Fin S) (τb : F.Cb m → F.Q m → Fin S)
          (decP : ∀ T, Decoder (spacetime (F.Pp m) T))
          (decB : ∀ T, Decoder (spacetime (F.Pb m) T)),
          IsMeasuringCSS (F.Pp m).H (F.Pb m).H τp τb →
          (∀ T, (decP T).IsClusterHalving) → (∀ T, (decB T).IsClusterHalving) →
        ∀ act : ℕ → Fin ((F.spacetimeFamily 0).numBlocks m W) → Prop,
          (∀ t, #(univ.filter (act t)) ≤ 2) → 0 < D → (∀ b, ¬ act (D - 1) b) →
        ∀ (Sg : ∀ t : Fin D, StabCode (ActReg act (F.Q m) t))
          (G : ∀ t : Fin D, List (Gate (ActReg act (F.Q m) t))),
        ∃ V : ∀ t : Fin D, List (Gate (Fin 2 × ActReg act (F.Q m) t)),
          (∀ t, ∃ a : ℂ, a ≠ 0 ∧ gatesMat (V t) *ᵥ Pi.single 0 1 =
            a • vecState (gatesMat (G t) * (Sg t).projector)) ∧
          (∀ t, (#((prepareOut (V t)).tower k).C.used : ℝ) ≤
            facQubits (facConst 484) 2 facExp (F.n m) (ancTarget ε (2 * (D + 1) ^ 2))) ∧
          ∀ {X : Type} [Fintype X] [DecidableEq X]
            (d : X → RegLoc (Fin ((F.spacetimeFamily 0).numBlocks m W)) (F.Q m) (F.Cp m)
              (F.Cb m) S D), (∀ r, #{x | d x = r} ≤ c) →
          ∀ {w : Finset (FacLoc (fun t => prepareOut (V t)) k X) → ℝ},
            IsLocalStochastic w (fun _ => p) →
          ∀ {adv : Finset (FacLoc (fun t => prepareOut (V t)) k X) →
              (RegLoc (Fin ((F.spacetimeFamily 0).numBlocks m W)) (F.Q m) (F.Cp m)
                (F.Cb m) S D → Pauli2) → ℝ},
            (∀ Φ e, 0 ≤ adv Φ e) → (∀ Φ, ∑ e, adv Φ e = 1) →
            ∑ Φ, ∑ e, (if ¬ CircuitExactOutput (F.Pp m) τp (F.Pb m) τb (C m) decP decB act
              (regRealize (errPlaces (fun t => prepareOut (V t)) k d (ancPlace act) Φ) e)
              then w Φ * adv Φ e else 0) ≤ ε := by
  obtain ⟨W₀, hW₀⟩ := constant_overhead_circuit_output F hC S κ (Cf := facConst 484) (b := 2)
    (a := facExp) hα0 (by linarith) hβ hA (facConst_nonneg (by norm_num)) (by norm_num) hα
    facExp_nonneg hε0 hε1 hη (by positivity) hp
  refine ⟨W₀, fun W D hW hD => ?_⟩
  obtain ⟨m, hk, hn1, hn2, hspace, h⟩ := hW₀ W D hW hD
  have hn : 1 ≤ F.n m := (F.hk_pos m).trans_le (F.hk_le_n m)
  set ε₀ := ancTarget ε (2 * (D + 1) ^ 2) with hε₀
  have hD0 : (0 : ℝ) ≤ (2 * (D + 1) ^ 2 : ℕ) := Nat.cast_nonneg _
  have hε₀0 : 0 < ε₀ := by rw [hε₀, ancTarget]; positivity
  have hε₀1 : ε₀ ≤ 1 / 2 := by
    rw [hε₀, ancTarget, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨k, hk1, hk2⟩ := exists_levels (K := 484) (by norm_num) hn hε₀0 hε₀1
  refine ⟨m, k, hk, hn1, hn2, hspace,
    fun τp τb decP decB hτ hdP hdB act hact hDpos hlast Sg G => ?_⟩
  have hcard : ∀ t, Fintype.card (ActReg act (F.Q m) t) ≤ 2 * F.n m := fun t => by
    rw [Fintype.card_prod, Fintype.card_subtype]
    exact Nat.mul_le_mul (hact t) (F.card_Q m)
  choose V a ha hl hV using fun t => exists_prepare_ancilla (Sg t) (G t)
  have hL : ∀ t, Fintype.card (prepareOut (V t)).C.L ≤ 484 * F.n m ^ 2 := fun t => by
    have h1 := card_prepareC (V t)
    have h2 := hl t
    have h3 := hcard t
    have h4 : Fintype.card (ActReg act (F.Q m) t) ^ 2 ≤ (2 * F.n m) ^ 2 := Nat.pow_le_pow_left h3 2
    have h5 : F.n m ≤ F.n m ^ 2 := Nat.le_self_pow (by norm_num) _
    rw [Fintype.card_prod, Fintype.card_fin] at h1
    rw [mul_pow] at h4
    refine h1.le.trans ?_
    omega
  have hLr : ∀ t, (Fintype.card (prepareOut (V t)).C.L : ℝ) ≤ ((484 * F.n m ^ 2 : ℕ) : ℝ) :=
    fun t => Nat.cast_le.2 (hL t)
  refine ⟨V, fun t => ⟨a t, ha t, hV t⟩, fun t => le_trans ?_ hk2, ?_⟩
  · have h1 : #((prepareOut (V t)).tower k).C.used ≤ 2 * (462 ^ k * (484 * F.n m ^ 2)) :=
      (Circuit.card_used_le _).trans (Nat.mul_le_mul_left _
        (((prepareOut (V t)).card_tower_le k).trans (Nat.mul_le_mul_left _ (hL t))))
    exact_mod_cast h1
  · intro X _ _ d hd w hw adv ha0 ha1
    obtain ⟨adv', h0, h1, h2⟩ := exists_adversary
      (errPlaces (fun t => prepareOut (V t)) k d (ancPlace act)) hw.nonneg ha0 ha1
    rw [h2 fun ω e => ¬ CircuitExactOutput (F.Pp m) τp (F.Pb m) τb (C m) decP decB act
      (regRealize ω e)]
    refine h τp τb decP decB hτ hdP hdB act hact hDpos hlast
      (isNearLS_errPlaces _ k hw hp0 hp1 d hd (ancPlace_injective act)) ?_ h0 h1
    refine (sum_le_card_nsmul _ _ ε₀ fun t _ =>
      (mul_le_mul_of_nonneg_right (hLr t) (by positivity)).trans (hk1 p hp0 hp1)).trans ?_
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) D) hε₀0.le]

end Clifford

end ConstantOverheadProtocol
