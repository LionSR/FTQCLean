/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.FibonacciAnyons.Density

/-!
# The exchanges of Fibonacci anyons as a universal set of gates

By the density theorem (`Fibonacci.mem_braidClosure`), the exchanges of `n ≥ 3` Fibonacci anyons
and their inverses are a universal set of gates on each fusion space, in the sense of
`FTQCLean.GateDensity.Universal`: with the phases they generate a dense group. The Solovay–Kitaev
theorem for these gates gives a braid with a number of exchanges that is polylogarithmic in the
accuracy. For three anyons with the total charge `τ` this approximates every element of SU(2).

## Main definitions

* `Fibonacci.exchanges`: the exchanges and their inverses as gates on one fusion space.
* `Fibonacci.twoPaths`: the two states of three anyons with the total charge `τ` as a qubit.

## Main statements

* `Fibonacci.exchanges_universal`: the exchanges are a universal set of gates.
* `Fibonacci.exists_braid_word`: the approximation of a unitary by a braid of polylogarithmic
  length.
* `Fibonacci.three_anyons_dense`: the braids of three anyons are dense in SU(2) up to a phase.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
introduction of Chapter 17; M. H. Freedman, M. Larsen and Z. Wang, *A modular functor which is
universal for quantum computation*, Commun. Math. Phys. 227 (2002).
-/

open Matrix QuantumCircuit SolovayKitaev FTQCLean.GateDensity
open scoped Matrix.Norms.L2Operator

namespace Fibonacci

variable {n : ℕ}

/-- **The exchanges of `n` anyons and their inverses**, as gates on the fusion space with the total
charge `a`. -/
def exchanges (n : ℕ) (a : Charge) : Set (unitaryGroup (FusionPath n a) ℂ) :=
  {g | ∃ p : Fin (n - 1) × Bool, g = fibRep n (BraidGroup.ofWord [p]) a}

theorem fibRep_ofWord_cons (p : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool)) (a : Charge) :
    fibRep n (BraidGroup.ofWord (p :: w)) a =
      fibRep n (BraidGroup.ofWord [p]) a * fibRep n (BraidGroup.ofWord w) a := by
  rw [← List.singleton_append, BraidGroup.ofWord_append, map_mul, Pi.mul_apply]

/-- The products of the gates are the braids. -/
theorem exists_word_of_forall_mem {a : Charge} {u : List (unitaryGroup (FusionPath n a) ℂ)}
    (hu : ∀ g ∈ u, g ∈ exchanges n a) : ∃ w : List (Fin (n - 1) × Bool),
      fibRep n (BraidGroup.ofWord w) a = u.prod ∧ w.length = u.length := by
  induction u with
  | nil => exact ⟨[], by simp [BraidGroup.ofWord], rfl⟩
  | cons g u ih =>
    obtain ⟨w, hw, hl⟩ := ih fun g hg => hu g (List.mem_cons_of_mem _ hg)
    obtain ⟨p, hp⟩ := hu g List.mem_cons_self
    exact ⟨p :: w, by rw [fibRep_ofWord_cons, hw, ← hp, List.prod_cons], by simp [hl]⟩

theorem fibRep_mem_closure (b : BraidGroup n) (a : Charge) :
    fibRep n b a ∈ Subgroup.closure (exchanges n a) := by
  obtain ⟨w, rfl⟩ := BraidGroup.exists_ofWord_eq b
  induction w with
  | nil => simp [BraidGroup.ofWord, one_mem]
  | cons p w ih =>
    rw [fibRep_ofWord_cons]
    exact mul_mem (Subgroup.subset_closure ⟨p, rfl⟩) ih

theorem nonempty_fusionPath (hn : 3 ≤ n) (a : Charge) : Nonempty (FusionPath n a) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  cases a
  · exact nonempty_vac m
  · exact nonempty_tau (m + 1)

/-- **The exchanges of `n ≥ 3` Fibonacci anyons are a universal set of gates** on each fusion
space: with the phases they generate a dense subgroup of the unitary group. -/
theorem exchanges_universal (hn : 3 ≤ n) (a : Charge) : Universal (exchanges n a) := by
  have := nonempty_fusionPath hn a
  constructor
  · rintro _ ⟨⟨i, b⟩, rfl⟩
    refine ⟨(i, !b), ?_⟩
    rw [← Pi.inv_apply, ← map_inv]
    cases b <;> simp [BraidGroup.ofWord]
  · intro u
    set K := (Subgroup.closure (exchanges n a ∪ ScalarSet (FusionPath n a))).topologicalClosure
    change u ∈ K
    obtain ⟨μ, hμ, hv⟩ := exists_phase_mem_specialUnitaryGroup u
    obtain ⟨hv₁, hv₂⟩ := mem_specialUnitaryGroup_iff.1 hv
    have hμ0 : μ ≠ 0 := fun h => by simp [h] at hμ
    set v : unitaryGroup (FusionPath n a) ℂ := ⟨_, hv₁⟩
    have h₁ : (Pi.mulSingle a v : FusionGroup n) ∈ braidClosure n := by
      refine mem_braidClosure hn _ fun b => ?_
      rcases eq_or_ne b a with rfl | hb
      · rw [Pi.mulSingle_eq_same]
        exact hv₂
      · rw [Pi.mulSingle_eq_of_ne hb]
        exact det_one
    have h₂ : braidClosure n ≤ K.comap (Pi.evalMonoidHom _ a) := by
      refine Subgroup.topologicalClosure_minimal _ ?_
        ((Subgroup.isClosed_topologicalClosure _).preimage (continuous_apply a))
      rintro _ ⟨b, rfl⟩
      exact Subgroup.le_topologicalClosure _
        (Subgroup.closure_mono Set.subset_union_left (fibRep_mem_closure b a))
    have h₃ : v ∈ K := by
      have := h₂ h₁
      rwa [Subgroup.mem_comap, Pi.evalMonoidHom_apply, Pi.mulSingle_eq_same] at this
    have h₄ : u * v⁻¹ ∈ K := by
      refine Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (.inr ⟨μ, ?_⟩))
      have : u.val = μ • v.val := by
        change u.val = μ • μ⁻¹ • u.val
        rw [smul_smul, mul_inv_cancel₀ hμ0, one_smul]
      rw [Submonoid.coe_mul, this, Matrix.smul_mul, ← Submonoid.coe_mul, mul_inv_cancel]
      rfl
    have := K.mul_mem h₄ h₃
    rwa [inv_mul_cancel_right] at this

/-- **The approximation of a unitary on the fusion space by a braid**, up to a phase, with a number
of exchanges that is polylogarithmic in the accuracy (the Solovay–Kitaev theorem). -/
theorem exists_braid_word (hn : 3 ≤ n) (a : Charge) : ∃ K : ℝ, 1 ≤ K ∧
    ∀ (V : unitaryGroup (FusionPath n a) ℂ) (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
      ∃ (w : List (Fin (n - 1) × Bool)) (z : ℂ), ‖z‖ = 1 ∧
        ‖z • (fibRep n (BraidGroup.ofWord w) a).val - V.val‖ < ε ∧
        (w.length : ℝ) ≤ K * Real.log (1 / ε) ^
          skExponentM (Fintype.card (FusionPath n a) - 1) := by
  have := nonempty_fusionPath hn a
  obtain ⟨K, hK, h⟩ := (exchanges_universal hn a).words
  refine ⟨K, hK, fun V ε hε hε' => ?_⟩
  obtain ⟨u, z, hu, hz, h₁, h₂⟩ := h V ε hε hε'
  obtain ⟨w, hw, hl⟩ := exists_word_of_forall_mem hu
  exact ⟨w, z, hz, hw ▸ h₁, hl ▸ h₂⟩

/-- The two states of three anyons with the total charge `τ`, as the states of a qubit: the charge
of the first two anyons is `1` or `τ`. -/
def twoPaths : Fin 2 ≃ FusionPath 3 .tau where
  toFun := ![pathOne, pathTau]
  invFun x := if x = pathOne then 0 else 1
  left_inv := by decide
  right_inv := by decide

/-- **The braids of three Fibonacci anyons are dense in SU(2) up to a phase**, on the qubit of the
two states with the total charge `τ`. -/
theorem three_anyons_dense (U : specialUnitaryGroup (Fin 2) ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (b : BraidGroup 3) (z : ℂ), ‖z‖ = 1 ∧
      ‖z • (fibRep 3 b .tau).val.submatrix twoPaths twoPaths - U.val‖ < ε := by
  obtain ⟨K, -, h⟩ := exists_braid_word (n := 3) le_rfl .tau
  let V : unitaryGroup (FusionPath 3 .tau) ℂ := ⟨reindex twoPaths twoPaths U.val,
    reindex_mem_unitaryGroup _ _ (mem_specialUnitaryGroup_iff.1 U.property).1⟩
  obtain ⟨w, z, hz, h₁, -⟩ := h V (min ε (1 / 2)) (by positivity) (min_le_right _ _)
  refine ⟨BraidGroup.ofWord w, z, hz, lt_of_eq_of_lt ?_ (h₁.trans_le (min_le_left _ _))⟩
  rw [← l2_opNorm_reindex_equiv twoPaths.symm]
  congr 1
  ext i j
  simp [V, reindex_apply]

end Fibonacci
