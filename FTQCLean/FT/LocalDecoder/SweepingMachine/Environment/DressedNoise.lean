/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepingMachine.Environment.PatternDressing
import FTQCLean.FT.LocalDecoder.SweepingMachine.Circuit.FlatCircuit

/-!
# The noise of the system, dressed by a realized bath

The noise of the system alone acts on the qubits with a trivial environment. With an environment
`E` it acts as `M ⊗ 1` (`liftE`), with the same amplitudes (`ForcedAmplitudes.liftE`). After every
noise period `k < 6` the bath acts by a unitary dressing in the span of the faults of the period
(`dressing_mem`); the dressed noise has the same amplitudes, with all the slots of the periods
`k < 6` added to the forced faults of the span (`InsPeriodNoise.dress`)
(`docs/research/baths/noncommuting_bath_proof.md`, Lemma 5).
-/

open Finset Matrix LocalFamilies BathFamilies BathAmplitudes PeriodAmplitudes PeriodHamiltonian
open scoped Kronecker

namespace LocalDecoder.Sweep.Circuit

open Torus Memory Memory.Invariant
open Toric.Extraction (Anc Bits Slot)

variable {L : ℕ} {E : Type} [Fintype E] [DecidableEq E]

/-- An operator with a trivial environment, extended by the identity of `E`. -/
def liftE {n m : Type} (M : Matrix (n × Unit) (m × Unit) ℂ) : Matrix (n × E) (m × E) ℂ :=
  fun i j => M (i.1, ()) (j.1, ()) * (1 : Matrix E E ℂ) i.2 j.2

theorem liftE_mulVec {n m : Type} [Fintype m] (M : Matrix (n × Unit) (m × Unit) ℂ)
    (x : m × E → ℂ) (i : n) (e : E) :
    (liftE M *ᵥ x) (i, e) = (M *ᵥ fun j => x (j.1, e)) (i, ()) := by
  simp only [mulVec, dotProduct, liftE, Fintype.sum_prod_type, Fintype.univ_unit, sum_singleton]
  refine sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single e (fun e' _ he' => by simp [one_apply_ne' he']) (by simp)]
  simp

omit [DecidableEq E] in
/-- The squared norm of a vector, slice by slice of `E`. -/
theorem star_dotProduct_slices {m : Type} [Fintype m] (y : m × E → ℂ) :
    star y ⬝ᵥ y = ∑ e, star (fun j : m × Unit => y (j.1, e)) ⬝ᵥ fun j => y (j.1, e) := by
  simp only [dotProduct, Fintype.sum_prod_type, Fintype.univ_unit, sum_singleton, Pi.star_apply]
  exact sum_comm

theorem liftE_bounded {n m : Type} [Fintype n] [Fintype m] {c : ℝ}
    {K : Unit → Matrix (n × Unit) (m × Unit) ℂ} (h : Bounded c K) :
    Bounded c fun r => (liftE (K r) : Matrix (n × E) (m × E) ℂ) := by
  refine ⟨h.1, fun x => ?_⟩
  have hx := fun e => h.2 fun j => x (j.1, e)
  simp only [nsq, Fintype.univ_unit, sum_singleton] at hx ⊢
  rw [star_dotProduct_slices x]
  have e1 : (star (liftE (K ()) *ᵥ x) ⬝ᵥ (liftE (K ()) *ᵥ x)) =
      ∑ e, star (K () *ᵥ fun j => x (j.1, e)) ⬝ᵥ (K () *ᵥ fun j => x (j.1, e)) := by
    rw [star_dotProduct_slices]
    refine sum_congr rfl fun e _ => ?_
    congr 1 <;> funext j <;> simp [liftE_mulVec]
  rw [e1, Complex.re_sum, Complex.re_sum, mul_sum]
  exact sum_le_sum fun e _ => hx e

omit [Fintype E] in
theorem liftE_add {n m : Type} (M N : Matrix (n × Unit) (m × Unit) ℂ) :
    (liftE (M + N) : Matrix (n × E) (m × E) ℂ) = liftE M + liftE N := by
  ext i j; simp [liftE, add_mul]

omit [Fintype E] in
theorem liftE_smul {n m : Type} (c : ℂ) (M : Matrix (n × Unit) (m × Unit) ℂ) :
    (liftE (c • M) : Matrix (n × E) (m × E) ℂ) = c • liftE M := by
  ext i j; simp [liftE, mul_assoc]

omit [Fintype E] in
theorem liftE_sum {n m ι : Type} (s : Finset ι) (M : ι → Matrix (n × Unit) (m × Unit) ℂ) :
    (liftE (∑ i ∈ s, M i) : Matrix (n × E) (m × E) ℂ) = ∑ i ∈ s, liftE (M i) := by
  ext i j; simp [liftE, Matrix.sum_apply, Finset.sum_mul]

omit [Fintype E] in
theorem liftE_mem {S X n m : Type} [Zero X] [DecidableEq X]
    {f : (S → X → ℂ) → Matrix n m ℂ} {Φ : Finset S} {M : Matrix (n × Unit) (m × Unit) ℂ}
    (hM : M ∈ faultSpan Unit f Φ) : (liftE M : Matrix (n × E) (m × E) ℂ) ∈ faultSpan E f Φ := by
  induction hM using Submodule.span_induction with
  | mem M hM =>
    obtain ⟨ω, B, hω, rfl⟩ := hM
    have e : (liftE (f (basis ω) ⊗ₖ B) : Matrix (n × E) (m × E) ℂ) =
        f (basis ω) ⊗ₖ (B () () • (1 : Matrix E E ℂ)) := by
      ext i j
      simp [liftE, kroneckerMap_apply]
      ring
    rw [e]
    exact mem_faultSpan hω _
  | zero =>
    have e : (liftE (0 : Matrix (n × Unit) (m × Unit) ℂ) : Matrix (n × E) (m × E) ℂ) = 0 := by
      ext; simp [liftE]
    rw [e]
    exact Submodule.zero_mem _
  | add M N _ _ h h' => rw [liftE_add]; exact Submodule.add_mem _ h h'
  | smul c M _ h => rw [liftE_smul]; exact Submodule.smul_mem _ c h

theorem liftE_preserves {n m : Type} [Fintype n] [Fintype m]
    {W : Unit → Matrix (n × Unit) (m × Unit) ℂ} (h : Preserves W) :
    Preserves fun r => (liftE (W r) : Matrix (n × E) (m × E) ℂ) := by
  intro x
  have hx := fun e => h fun j => x (j.1, e)
  simp only [nsq, Fintype.univ_unit, sum_singleton] at hx ⊢
  rw [star_dotProduct_slices x]
  have e1 : (star (liftE (W ()) *ᵥ x) ⬝ᵥ (liftE (W ()) *ᵥ x)) =
      ∑ e, star (W () *ᵥ fun j => x (j.1, e)) ⬝ᵥ (W () *ᵥ fun j => x (j.1, e)) := by
    rw [star_dotProduct_slices]
    refine sum_congr rfl fun e _ => ?_
    congr 1 <;> funext j <;> simp [liftE_mulVec]
  rw [e1, Complex.re_sum, Complex.re_sum]
  exact sum_congr rfl fun e _ => hx e

/-- **The amplitudes of a period with a trivial environment hold with any environment.** -/
theorem ForcedAmplitudes.liftE {S X n m : Type} [DecidableEq S] [Zero X]
    [DecidableEq X]
    [Fintype n] [Fintype m] {A F : Finset S} {p : ℝ}
    {K : Finset S → Matrix (n × Unit) (m × Unit) ℂ} {W : Matrix (n × Unit) (m × Unit) ℂ}
    {f : (S → X → ℂ) → Matrix n m ℂ}
    (h : ForcedAmplitudes (R := Unit) A F p (fun Φ _ => K Φ) (fun _ => W) fun _ => f) :
    ForcedAmplitudes (R := Unit) A F p (fun Φ _ => (liftE (K Φ) : Matrix (n × E) (m × E) ℂ))
      (fun _ => liftE W) fun _ => f where
  depends := h.depends
  inter Φ := funext fun _ => by rw [congrFun (h.inter Φ) ()]
  mem Φ r := liftE_mem (h.mem Φ r)
  bounded Q hQ := by
    have hb := liftE_bounded (E := E) (h.bounded Q hQ)
    simpa only [liftE_sum] using hb
  total r := by rw [← liftE_sum, h.total r]
  preserves := liftE_preserves h.preserves

/-- The noise of a round, with any environment. -/
def InsPeriodNoise.lift {p : ℝ} {F G : Finset (Slot L)} (N : InsPeriodNoise L Unit p F G) :
    InsPeriodNoise L E p F G :=
  ⟨fun k => liftE (N.U k), liftE N.D, fun k Φ => liftE (N.pathU k Φ), fun Φ => liftE (N.pathD Φ),
    fun k hk => ForcedAmplitudes.liftE (N.amplitudes k hk),
    ForcedAmplitudes.liftE N.amplitudes_data⟩

theorem stepSet_subset_before {k : ℕ} (hk : k < 6) : stepSet L k ⊆ before L 6 := fun _ hs =>
  mem_filter.2 ⟨mem_univ _, (mem_filter.1 hs).2 ▸ hk⟩

/-- **The noise of a round dressed by the bath**: after every period `k < 6` a unitary in the span
of the faults of the period. -/
noncomputable def InsPeriodNoise.dress {p : ℝ} {F G : Finset (Slot L)}
    (N : InsPeriodNoise L E p F G)
    (D : ℕ → Matrix (Bits L × E) (Bits L × E) ℂ)
    (hD : ∀ k < 6, D k ∈ faultSpan E (layerOp k) (stepSet L k))
    (hP : ∀ k < 6, ∀ x, (star (D k *ᵥ x) ⬝ᵥ (D k *ᵥ x)).re = (star x ⬝ᵥ x).re) :
    InsPeriodNoise L E p F (G ∪ before L 6) where
  U k := if k < 6 then N.U k * D k else N.U k
  D := N.D
  pathU k Φ := if k < 6 then N.pathU k Φ * D k else N.pathU k Φ
  pathD := N.pathD
  amplitudes k hk := by
    simp only [hk, ↓reduceIte]
    have h := ForcedAmplitudes.mul_unitary (N.amplitudes k hk) (hD k hk) (hP k hk)
    have e : stepSet L k ∩ G ∪ stepSet L k = stepSet L k ∩ (G ∪ before L 6) := by
      rw [inter_union_distrib_left, inter_eq_left.2 (stepSet_subset_before hk)]
    rw [← e]
    exact h
  amplitudes_data := by
    have e : stepSet L 6 ∩ (G ∪ before L 6) = stepSet L 6 ∩ G := by
      rw [inter_union_distrib_left]
      have h0 : stepSet L 6 ∩ before L 6 = ∅ :=
        disjoint_iff_inter_eq_empty.1 (disjoint_before 6)
      rw [h0, union_empty]
    rw [e]
    exact N.amplitudes_data

/-- A matrix of scalars, flattened, is the matrix with the identity of the environment. -/
theorem flat_map_algebraMap {n m : Type} (M : Matrix (n × Unit) (m × Unit) ℂ) :
    flat (M.map (algebraMap ℂ (Matrix E E ℂ))) = liftE M := by
  ext i j
  simp only [flat, liftE, map_apply, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply,
    smul_eq_mul]

end LocalDecoder.Sweep.Circuit
