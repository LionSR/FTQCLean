/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.BiasedNoise.DiagonalCircuit.MeasX

/-!
# Diagonal circuits with a bath: coherent faults diagonal on the qubits

A state of the qubits `Q` and of a bath `H` (any complex vector space) is a map
`Ψ : (Q → Bool) → H`. A fault diagonal on the qubits (block diagonal in the computational basis of
the qubits, `BiasedHam.IsBlockDiag`) acts as `Ψ ↦ fun x => F x (Ψ x)` with `F x` a linear map of
the bath. This file shows that such faults expand into `Z` faults on the qubits tensored with bath
operators (`exists_zfault`): if the run with the faults `F k` does not vanish, then for some
pattern of `Z` faults `ζ`, with `ζ k` among the `Z` strings of the expansion of `F k`, and some
linear functional `h` of the bath, the run of the scalar diagonal circuit with the `Z` faults `ζ`
on the input `h ∘ Ψ` does not vanish (`exists_prob_ne_zero`). The record theorems of the scalar
circuits then apply.

## Main statements

* `DiagCirc.evolveH`: the run with faults diagonal on the qubits.
* `DiagCirc.evolveH_complex`: with `Z` faults and the trivial bath it is `DiagCirc.evolve`.
* `DiagCirc.exists_prob_ne_zero`: the reduction to `Z` faults.
* `DiagCirc.expand₁`, `DiagCirc.expand₂`: a fault diagonal on one or two qubits expands into
  `Z` strings on them.
-/

open Finset

namespace DiagCirc

variable {Q : Type*} {H H' : Type*} [AddCommGroup H] [Module ℂ H] [AddCommGroup H']
  [Module ℂ H']

/-- A state of the qubits `Q` and the bath `H`. -/
abbrev HVec (Q H : Type*) : Type _ := (Q → Bool) → H

/-- A step on a state with a bath: it acts on the qubits only. -/
noncomputable def stepOpH [DecidableEq Q] : Step Q → Bool → HVec Q H → HVec Q H
  | .cz a c, _, Ψ => fun x => F2.boolSign ℂ (x a && x c) • Ψ x
  | .measX q, b, Ψ => fun x => (1 / 2 : ℂ) • (Ψ x + F2.boolSign ℂ b • Ψ (flipAt q x))

/-- **The run with faults diagonal on the qubits**: the fault `F k`, at the configuration `x` of
the qubits a linear map of the bath, before step `k`. -/
noncomputable def evolveH [DecidableEq Q] : List (Step Q) → (ℕ → (Q → Bool) → H →ₗ[ℂ] H) →
    (ℕ → Bool) → HVec Q H → HVec Q H
  | [], _, _, Ψ => Ψ
  | s :: ss, F, m, Ψ => evolveH ss (fun k => F (k + 1)) (fun k => m (k + 1))
      (stepOpH s (m 0) fun x => F 0 x (Ψ x))

variable [Fintype Q]

/-- The sign of the `Z` string `z` at the configuration `x`. -/
def chi (z x : Q → Bool) : ℂ := ∏ q, F2.boolSign ℂ (z q && x q)

/-- `Z` faults, with the trivial bath operator. -/
noncomputable def zF (ζ : ℕ → Q → Bool) : ℕ → (Q → Bool) → H →ₗ[ℂ] H :=
  fun k x => chi (ζ k) x • LinearMap.id

variable [DecidableEq Q]

omit [Fintype Q] in
theorem stepOpH_map (L : H →ₗ[ℂ] H') (s : Step Q) (b : Bool) (Ψ : HVec Q H) :
    stepOpH s b (fun x => L (Ψ x)) = fun x => L (stepOpH s b Ψ x) := by
  funext x
  cases s <;> simp [stepOpH, map_add, map_smul]

omit [Fintype Q] in
theorem stepOpH_sum {ι : Type*} (I : Finset ι) (s : Step Q) (b : Bool) (Ψ : ι → HVec Q H) :
    stepOpH s b (fun x => ∑ i ∈ I, Ψ i x) = fun x => ∑ i ∈ I, stepOpH s b (Ψ i) x := by
  funext x
  cases s <;> simp [stepOpH, smul_sum, sum_add_distrib]

/-- `Z` faults commute with the bath operators. -/
theorem evolveH_zF_map (L : H →ₗ[ℂ] H') :
    ∀ (ss : List (Step Q)) (ζ : ℕ → Q → Bool) (m : ℕ → Bool) (Ψ : HVec Q H),
      evolveH ss (zF ζ) m (fun x => L (Ψ x)) = fun x => L (evolveH ss (zF ζ) m Ψ x)
  | [], _, _, _ => rfl
  | s :: ss, ζ, m, Ψ => by
    have h : (fun x => (zF ζ 0 x : H' →ₗ[ℂ] H') (L (Ψ x))) =
        fun x => L ((zF ζ 0 x : H →ₗ[ℂ] H) (Ψ x)) := by
      funext x; simp [zF]
    simp only [evolveH]
    rw [h, stepOpH_map]
    exact evolveH_zF_map L ss (fun k => ζ (k + 1)) _ _

/-- **With `Z` faults and the trivial bath, the run is that of `DiagCirc.evolve`.** -/
theorem evolveH_complex : ∀ (ss : List (Step Q)) (ζ : ℕ → Q → Bool) (m : ℕ → Bool) (ψ : Vec Q),
    evolveH ss (zF ζ) m ψ = evolve ss ζ m ψ
  | [], _, _, _ => rfl
  | s :: ss, ζ, m, ψ => by
    simp only [evolveH, evolve]
    have h : stepOpH s (m 0) (fun x => (zF ζ 0 x : ℂ →ₗ[ℂ] ℂ) (ψ x)) =
        stepOp s (m 0) (zpat (ζ 0) ψ) := by
      funext x
      cases s <;> simp [stepOpH, stepOp, zF, chi, zpat, projX, flipAt]
      ring
    rw [h]
    exact evolveH_complex ss (fun k => ζ (k + 1)) _ _

omit [Fintype Q] in
theorem evolveH_sum {ι : Type*} (I : Finset ι) : ∀ (ss : List (Step Q))
    (F : ℕ → (Q → Bool) → H →ₗ[ℂ] H) (m : ℕ → Bool) (Ψ : ι → HVec Q H),
    evolveH ss F m (fun x => ∑ i ∈ I, Ψ i x) = fun x => ∑ i ∈ I, evolveH ss F m (Ψ i) x
  | [], _, _, _ => rfl
  | s :: ss, F, m, Ψ => by
    simp only [evolveH, map_sum]
    rw [stepOpH_sum]
    exact evolveH_sum I ss _ _ _

/-- **Faults diagonal on the qubits expand into `Z` faults.** Let each fault be a combination
`F k x = ∑_{i ∈ I k} chi (Z k i) x • B k i` of `Z` strings `Z k i` with bath operators `B k i`. If
the run does not vanish, then for some choice `sel k ∈ I k` and some bath operator `L`, the run
with the `Z` faults `Z k (sel k)` followed by `L` does not vanish. -/
theorem exists_zfault {ι : Type*} [Nonempty ι] : ∀ (ss : List (Step Q)) (I : ℕ → Finset ι)
    (Z : ℕ → ι → Q → Bool) (B : ℕ → ι → H →ₗ[ℂ] H) (F : ℕ → (Q → Bool) → H →ₗ[ℂ] H),
    (∀ k x, F k x = ∑ i ∈ I k, chi (Z k i) x • B k i) → ∀ (m : ℕ → Bool) (Ψ : HVec Q H),
    evolveH ss F m Ψ ≠ 0 → ∃ sel : ℕ → ι, (∀ k < ss.length, sel k ∈ I k) ∧
      ∃ L : H →ₗ[ℂ] H, (fun x => L (evolveH ss (zF fun k => Z k (sel k)) m Ψ x)) ≠ 0
  | [], _, _, _, _, _, _, Ψ, hne =>
    ⟨fun _ => Classical.arbitrary ι, by simp, LinearMap.id, by simpa [evolveH] using hne⟩
  | s :: ss, I, Z, B, F, hF, m, Ψ, hne => by
    simp only [evolveH] at hne
    have hexp : (fun x => F 0 x (Ψ x)) =
        fun x => ∑ i ∈ I 0, B 0 i ((zF (fun _ => Z 0 i) 0 x : H →ₗ[ℂ] H) (Ψ x)) := by
      funext x
      simp [hF, zF, LinearMap.sum_apply]
    rw [hexp, stepOpH_sum, evolveH_sum] at hne
    obtain ⟨i, hi, hine⟩ : ∃ i ∈ I 0, evolveH ss (fun k => F (k + 1)) (fun k => m (k + 1))
        (stepOpH s (m 0) fun x => B 0 i ((zF (fun _ => Z 0 i) 0 x : H →ₗ[ℂ] H) (Ψ x))) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (funext fun x => sum_eq_zero fun i hi => by rw [hall i hi]; rfl)
    obtain ⟨sel', hsel', L', hL'⟩ := exists_zfault ss (fun k => I (k + 1)) (fun k => Z (k + 1))
      (fun k => B (k + 1)) (fun k => F (k + 1)) (fun k x => hF (k + 1) x) _ _ hine
    refine ⟨fun k => Nat.casesOn k i sel', fun k hk => ?_, L'.comp (B 0 i), ?_⟩
    · cases k with
      | zero => exact hi
      | succ k => exact hsel' k (by simpa using hk)
    · rw [stepOpH_map, evolveH_zF_map] at hL'
      exact hL'

/-- **The reduction to `Z` faults**: if the run with faults diagonal on the qubits does not
vanish, then for some choice `sel k ∈ I k` of the terms of the expansions and some linear
functional `h` of the bath, the scalar diagonal circuit with the `Z` faults `Z k (sel k)` on the
input `h ∘ Ψ` has positive probability of the same record. -/
theorem exists_prob_ne_zero {ι : Type*} [Nonempty ι] (ss : List (Step Q)) (I : ℕ → Finset ι)
    (Z : ℕ → ι → Q → Bool) (B : ℕ → ι → H →ₗ[ℂ] H) (F : ℕ → (Q → Bool) → H →ₗ[ℂ] H)
    (hF : ∀ k x, F k x = ∑ i ∈ I k, chi (Z k i) x • B k i) (m : ℕ → Bool) (Ψ : HVec Q H)
    (hne : evolveH ss F m Ψ ≠ 0) : ∃ sel : ℕ → ι, (∀ k < ss.length, sel k ∈ I k) ∧
      ∃ h : H →ₗ[ℂ] ℂ, prob ss (fun k => Z k (sel k)) m (fun x => h (Ψ x)) ≠ 0 := by
  obtain ⟨sel, hsel, L, hL⟩ := exists_zfault ss I Z B F hF m Ψ hne
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hL
  have hx' : evolveH ss (zF fun k => Z k (sel k)) m Ψ x ≠ 0 := fun h0 => hx (by simp [h0])
  obtain ⟨h, hh⟩ := Module.Projective.exists_dual_ne_zero ℂ hx'
  refine ⟨sel, hsel, h, fun hp => hh ?_⟩
  have he : evolve ss (fun k => Z k (sel k)) m (fun x => h (Ψ x)) x =
      h (evolveH ss (zF fun k => Z k (sel k)) m Ψ x) := by
    rw [← evolveH_complex, evolveH_zF_map]
  rw [← he]
  have h0 := (sum_eq_zero_iff_of_nonneg fun x _ => Complex.normSq_nonneg _).mp hp x (mem_univ _)
  exact Complex.normSq_eq_zero.mp h0

/-! ### Faults on one and two qubits -/

open PhaseCodeThreshold in
/-- The `Z` string of a phase pattern on the qubits `q₁`, `q₂`. -/
def zstr (q₁ q₂ : Q) (p : Pat) : Q → Bool :=
  fun q => decide (q = q₁ ∧ p.1 = 1) || decide (q = q₂ ∧ p.2 = 1)

open PhaseCodeThreshold in
theorem chi_zstr {q₁ q₂ : Q} (h : q₁ ≠ q₂) (p : Pat) (x : Q → Bool) :
    chi (zstr q₁ q₂ p) x = F2.boolSign ℂ (decide (p.1 = 1) && x q₁) * F2.boolSign ℂ (decide (p.2 =
      1) && x q₂) := by
  unfold chi
  rw [prod_eq_mul q₁ q₂ h (fun c _ hc => by simp [zstr, hc.1, hc.2, F2.boolSign])
    (fun h' => absurd (mem_univ _) h') (fun h' => absurd (mem_univ _) h')]
  simp [zstr, h, h.symm]

open PhaseCodeThreshold in
/-- **A fault diagonal on two qubits** (block diagonal in their computational basis) **is a
combination of the `Z` strings on them.** -/
theorem expand₂ {M : Type*} [AddCommGroup M] [Module ℂ M] {q₁ q₂ : Q} (h : q₁ ≠ q₂)
    (T : Bool → Bool → M) : ∃ B : Pat → M,
      ∀ x, T (x q₁) (x q₂) = ∑ p : Pat, chi (zstr q₁ q₂ p) x • B p := by
  refine ⟨fun p => (1 / 4 : ℂ) • ∑ u : Bool, ∑ v : Bool,
    (F2.boolSign ℂ (decide (p.1 = 1) && u) * F2.boolSign ℂ (decide (p.2 = 1) && v)) • T u v,
      fun x => ?_⟩
  simp only [chi_zstr h, Fintype.sum_prod_type, F2.sum_eq, Fintype.sum_bool]
  cases x q₁ <;> cases x q₂ <;> simp [F2.boolSign] <;> module

open PhaseCodeThreshold in
/-- **A fault diagonal on one qubit is a combination of `1` and `Z` on it.** -/
theorem expand₁ {M : Type*} [AddCommGroup M] [Module ℂ M] (q : Q) (T : Bool → M) :
    ∃ B : Pat → M, (∀ p : Pat, p.2 ≠ 0 → B p = 0) ∧
      ∀ x, T (x q) = ∑ p : Pat, chi (zstr q q (p.1, 0)) x • B p := by
  refine ⟨fun p => if p.2 = 0 then (1 / 2 : ℂ) • ∑ u : Bool,
    F2.boolSign ℂ (decide (p.1 = 1) && u) • T u
    else 0, fun p hp => by simp [hp], fun x => ?_⟩
  have hc : ∀ a : F2, chi (zstr q q (a, 0)) x = F2.boolSign ℂ (decide (a = 1) && x q) := by
    intro a
    unfold chi
    rw [prod_eq_single q (fun c _ hc => by simp [zstr, hc, F2.boolSign])
      (fun h' => absurd (mem_univ _) h')]
    simp [zstr]
  simp only [hc, Fintype.sum_prod_type, F2.sum_eq, Fintype.sum_bool]
  cases x q <;> simp [F2.boolSign] <;> module

end DiagCirc
