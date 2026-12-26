/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Fibonacci.Attempts
import FTQCLean.FT.Threshold.Fibonacci.Transversal

/-!
# A stage of the Fibonacci scheme

Every step of the Fibonacci scheme has the same form: encoded Bell pairs are prepared, each in
several attempts, and the chosen ones enter a transversal circuit. This file specializes
`CSSTower.SelectCircuit.compose_spec` to that case, for parts whose acceptance depends only on the
faults.

## Main definitions

* `FibonacciScheme.picBasis`: the bases of a picture.
* `FibonacciScheme.picRun`: the run of a small circuit in a picture.

## Main statements

* `FibonacciScheme.stage_spec`: the run and the outcome of a stage.
* `FibonacciScheme.cov_parts`: the errors of the chosen Bell pairs of all parts, and an event of the
  locations of the transversal circuit, are quasi-independent.
* `FibonacciScheme.cov_parts_exhaust`: the event that some part has no accepted attempt.

Source: P. Aliferis and J. Preskill, *Fibonacci scheme for fault-tolerant quantum computation*,
arXiv:0809.5063, Section III; D. Gottesman, *Surviving as a Quantum Computer in a Classical World*
(draft of 31 March 2026), Section 13.1.
-/

open Finset WeightedCover CSSTower
open scoped ENNReal

namespace FibonacciScheme

/-- The bases of the picture `m`: the opposite ones in the Z picture. -/
def picBasis {Out : Type} (C : Circuit Out) (m : Bool) (l : C.L) : Bool :=
  bif m then !C.basis l else C.basis l

/-- **The run of a circuit in the picture `m`**, from the bits `x` with an empty record. -/
def picRun {Out : Type} (C : Circuit Out) (m : Bool) (F : C.L → Fault) (ω : C.L → Bool)
    (x : C.Q → Bool) : PSt C.Q C.L :=
  CSSTower.run (picBasis C m) C.prog (fun l => pic m (F l)) ω ⟨x, 0⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι] {O : ι → Type} {S : ∀ i, SelectCircuit (O i)}
  {κ : ι → Type} [∀ i, Fintype (κ i)] {out : ∀ i, κ i → (S i).Q} {ok : ∀ i, O i → Bool} {M : ℕ}
  {Out Out' : Type} {C : Circuit Out'} {A : Type} [Fintype A] [DecidableEq A]
  {rd : (A × C.L → Bool) → (∀ i, O i) → Out} {slot : (Σ i, κ i) → A × C.Q}

/-- The faults, or the tape, of the chosen attempt of the part `i`. -/
def partGot {V : Type} {R : ι → Type} {K : Type} (acc : ∀ i, (R i → Fault) → Bool)
    (F : (Σ i, Fin (M + 1) × R i) ⊕ K → Fault) (ω : (Σ i, Fin (M + 1) × R i) ⊕ K → V) (i : ι) :
    R i → V := fun l =>
  ω (Sum.inl ⟨i, firstOk fun k => acc i fun l => F (Sum.inl ⟨i, k, l⟩), l⟩)

/-- **The run of a stage**: the transversal circuit runs, slice by slice and picture by picture,
from the output qubits of the chosen attempts (and zero elsewhere), and the outcome is the readout
of its record and of the outcomes of the chosen attempts. -/
theorem stage_spec (hslot : Function.Injective slot) (hne : ∀ i, (S i).prog ≠ [])
    (acc : ∀ i, ((S i).L → Fault) → Bool) (hacc : ∀ i F ω, ok i ((S i).outcome F ω) = acc i F)
    (F : (Σ i, Fin (M + 1) × (S i).L) ⊕ (A × C.L) → Fault)
    (ω : (Σ i, Fin (M + 1) × (S i).L) ⊕ (A × C.L) → Bool) :
    ∃ X : Bool → A × C.Q → Bool,
      (∀ m i x, X m (slot ⟨i, x⟩) =
        (pic m ((S i).run (partGot acc F F i) (partGot acc F ω i))).v (out i x)) ∧
      (∀ m q, (∀ p, slot p ≠ q) → X m q = 0) ∧
      (∀ m a q, (pic m ((SelectCircuit.compose S out ok (C.transversal A rd) slot M).run F ω)).v
          (Sum.inr (a, q)) = (picRun C m (fun l => F (Sum.inr (a, l)))
            (fun l => ω (Sum.inr (a, l))) fun q => X m (a, q)).v q) ∧
      (SelectCircuit.compose S out ok (C.transversal A rd) slot M).outcome F ω =
        rd (fun x => (picRun C (C.basis x.2) (fun l => F (Sum.inr (x.1, l)))
            (fun l => ω (Sum.inr (x.1, l))) fun q => X (C.basis x.2) (x.1, q)).r x.2)
          fun i => (S i).outcome (partGot acc F F i) (partGot acc F ω i) := by
  obtain ⟨s, h1, h2, h3, h4, h5, h6⟩ := SelectCircuit.compose_spec (S := S) (out := out)
    (ok := ok) (M := M) (W := C.transversal A rd) (slot := slot) hslot hne F ω
  have hc : ∀ i, SelectCircuit.chosen (S := S) (M := M) (W := C.transversal A rd) ok F ω i =
      firstOk fun k => acc i fun l => F (Sum.inl ⟨i, k, l⟩) := fun i =>
    congrArg firstOk (funext fun k =>
      hacc i (fun l => F (Sum.inl ⟨i, k, l⟩)) fun l => ω (Sum.inl ⟨i, k, l⟩))
  have hF : ∀ i, SelectCircuit.partOf (S := S) (M := M) (W := C.transversal A rd) F i
      (SelectCircuit.chosen (S := S) (M := M) (W := C.transversal A rd) ok F ω i) =
        partGot acc F F i := fun i =>
    congrArg (SelectCircuit.partOf (S := S) (M := M) (W := C.transversal A rd) F i) (hc i)
  have hω : ∀ i, SelectCircuit.partOf (S := S) (M := M) (W := C.transversal A rd) ω i
      (SelectCircuit.chosen (S := S) (M := M) (W := C.transversal A rd) ok F ω i) =
        partGot acc F ω i := fun i =>
    congrArg (SelectCircuit.partOf (S := S) (M := M) (W := C.transversal A rd) ω i) (hc i)
  simp only [hF, hω] at h3 h6
  have hs : ∀ (m : Bool) (a : A), C.slice a (pic m s) = ⟨fun q => (pic m s).v (a, q), 0⟩ := by
    intro m a
    refine PSt.ext rfl (funext fun l => ?_)
    cases m
    · exact congrFun h1 (a, l)
    · exact congrFun h2 (a, l)
  have hrun : ∀ (m : Bool) (a : A), C.slice a (CSSTower.run (picBasis (C.transversal A rd) m)
      (C.transversal A rd).prog (fun l => pic m (F (Sum.inr l))) (fun l => ω (Sum.inr l))
        (pic m s)) = picRun C m (fun l => F (Sum.inr (a, l))) (fun l => ω (Sum.inr (a, l)))
          fun q => (pic m s).v (a, q) := fun m a => by
    rw [picRun, ← hs m a]
    exact C.run_transversal rd (picBasis C m) (fun l => pic m (F (Sum.inr l)))
      (fun l => ω (Sum.inr l)) (pic m s) a
  refine ⟨fun m => (pic m s).v, fun m i x => ?_, fun m q hq => ?_, fun m a q => ?_, ?_⟩
  · cases m
    · exact (h3 i x).1
    · exact (h3 i x).2
  · cases m
    · exact (h4 q hq).1
    · exact (h4 q hq).2
  · rw [← hrun]
    cases m
    · exact (h5 (a, q)).1
    · exact (h5 (a, q)).2
  · rw [h6]
    refine congrArg₂ rd (funext fun x => ?_) rfl
    rw [← hrun]
    cases C.basis x.2 <;> rfl

/-! ### Errors of the chosen parts -/

section Parts

variable {ι : Type} [Fintype ι] {lev : ι → ℕ} {R : ι → Type} {K : Type} {M : ℕ} {q : ℝ≥0∞}
  {x : ι → Bool → ℕ → ℝ≥0∞} {ρ γ : ι → ℝ≥0∞} {acc : ∀ i, (R i → Fault) → Bool}
  {n : ∀ i, (R i → Fault) → Bool → Bool → Noise (lev i)}

/-- **The errors of the chosen Bell pairs** of all parts are quasi-independent, with all strengths
of the part `i` multiplied by `γ i`, and independent of the locations outside the parts. -/
theorem cov_parts (h : ∀ i, Good q (x i) (ρ i) (acc i) (n i)) (hγ1 : ∀ i, 1 ≤ γ i)
    (hγ : ∀ i, ∑ k ∈ range (M + 1), ρ i ^ k ≤ γ i) (m : Bool) (p : ∀ i, Bool → Pat (lev i))
    {E : Set (K → Fault)} {v : ℝ≥0∞} (hE : Cov q E v) :
    Cov q {F : (Σ i, Fin (M + 1) × R i) ⊕ K → Fault |
      (∀ i, acc i (partGot acc F F i) = true ∧
        ∀ h, (p i h).Match (n i (partGot acc F F i) m h)) ∧ (fun l => F (Sum.inr l)) ∈ E}
      ((∏ i, ∏ h, (p i h).wt fun l => γ i * x i m l) * v) := by
  have hd : ∀ (i i' : ι) (a : Fin (M + 1) × R i) (b : Fin (M + 1) × R i'),
      (⟨i, a⟩ : Σ i, Fin (M + 1) × R i) = ⟨i', b⟩ → i = i' := fun _ _ _ _ h => congrArg Sigma.fst h
  have h1 := Cov.iInter_regions (V := Fault) (q := q) (L := Σ i, Fin (M + 1) × R i)
    (R := fun i => Fin (M + 1) × R i)
    (fun i a => ⟨i, a⟩) (fun i => sigma_mk_injective (β := fun i => Fin (M + 1) × R i))
    hd (fun i => (h i).first (hγ1 i) (hγ i) m (p i))
  exact (h1.inter_sum hE).mono (fun F hF => hF) le_rfl

/-- **Some part has no accepted attempt.** -/
theorem cov_parts_exhaust (h : ∀ i, Cov q {F | acc i F = false} (ρ i)) :
    Cov q {F : (Σ i, Fin (M + 1) × R i) ⊕ K → Fault | ∃ i, acc i (partGot acc F F i) = false}
      (∑ i, ρ i ^ (M + 1)) := by
  have h1 : ∀ i, Cov q {F : (Σ i, Fin (M + 1) × R i) ⊕ K → Fault |
      acc i (partGot acc F F i) = false} (ρ i ^ (M + 1)) := fun i => by
    have hg : Function.Injective fun l : Fin (M + 1) × R i =>
        (Sum.inl ⟨i, l⟩ : (Σ i, Fin (M + 1) × R i) ⊕ K) :=
      Sum.inl_injective.comp (sigma_mk_injective (β := fun i => Fin (M + 1) × R i))
    exact ((cov_exhaust (M := M) (h i)).region hg).mono (fun F hF => hF) le_rfl
  exact Dom.mono (Dom.iUnion h1) (fun F hF => Set.mem_iUnion.mpr hF) le_rfl

end Parts

end FibonacciScheme
