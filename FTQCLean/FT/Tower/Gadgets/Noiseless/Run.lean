/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Gadgets.Noiseless.LocOp

/-!
# Noiseless simulation step by step

An encoded computation is a list of steps `i`; step `i` of the encoded computation has a record
`x : X i` and the branch operator `K i x`, and step `i` of the simulated computation has a bit
`b` and the branch operator `A i b`. A classical decoder runs along the steps with a state `f`
(the tracked Pauli frames): from the record `x` of step `i` it computes the next state and the
decoded bit of the step (`run`).

`sum_run` is the noiseless simulation theorem in this form: suppose a relation `Rel f c Φ ψ`
between a decoder state, a weight `c`, an encoded vector `Φ` and a simulated vector `ψ` holds,
is preserved by the steps with the weight multiplied by `wt i f x`, gives `‖Φ‖² = c ‖ψ‖²`, and the
weights of the records of every step decoded to a bit `b` sum to `1` whenever `A i b ≠ 0`. The
relation also depends on the list of the steps still to come, and `‖Φ‖² = c ‖ψ‖²` is required
only when no step remains. Then
the encoded records decoded to `r₀` have total squared norm the squared norm of the simulated
branch `r₀`. The summation runs over all records of the steps of the list, all other records
being fixed.

Source: Aliferis–Gottesman–Preskill, quant-ph/0504218, §3 (correctness of rectangles and the
ideal decoder); Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 14.3.

## Main statements

* `FTQCLean.Tower.Noiseless.sum_run`: noiseless simulation along a list of steps.
-/

open Finset Matrix

namespace FTQCLean.Tower.Noiseless

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)]

/-- The product of the matrices `M i` along a list, the first one acting first. -/
def listOp {m : Type} [Fintype m] [DecidableEq m] (M : ι → Matrix m m ℂ) (ℓ : List ι) :
    Matrix m m ℂ :=
  (ℓ.map M).reverse.prod

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem listOp_nil {m : Type} [Fintype m] [DecidableEq m] (M : ι → Matrix m m ℂ) :
    listOp M [] = 1 := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem listOp_cons {m : Type} [Fintype m] [DecidableEq m] (M : ι → Matrix m m ℂ) (i : ι)
    (ℓ : List ι) : listOp M (i :: ℓ) = listOp M ℓ * M i := by
  simp [listOp]

variable {Fr : Type}

/-- One step of the decoder: the state and the decoded record after step `i`. -/
def runStep (step : ∀ i, Fr → X i → Fr × F2) (s : ∀ i, X i) (st : Fr × (ι → F2)) (i : ι) :
    Fr × (ι → F2) :=
  ((step i st.1 (s i)).1, Function.update st.2 i (step i st.1 (s i)).2)

/-- The decoder run along a list of steps. -/
def run (step : ∀ i, Fr → X i → Fr × F2) (s : ∀ i, X i) (ℓ : List ι) (st : Fr × (ι → F2)) :
    Fr × (ι → F2) :=
  ℓ.foldl (runStep step s) st

/-- The records that agree with `s₀` off the steps of `ℓ`. -/
def agreeOff (ℓ : List ι) (s₀ : ∀ i, X i) : Finset (∀ i, X i) :=
  univ.filter fun s => ∀ i, i ∉ ℓ → s i = s₀ i

theorem agreeOff_filter {i : ι} {ℓ : List ι} (hi : i ∉ ℓ) (s₀ : ∀ i, X i) (x : X i) :
    (agreeOff (i :: ℓ) s₀).filter (fun s => s i = x) = agreeOff ℓ (Function.update s₀ i x) := by
  ext s
  simp only [agreeOff, mem_filter, mem_univ, true_and, List.mem_cons, not_or]
  constructor
  · rintro ⟨h, rfl⟩ j hj
    by_cases hji : j = i
    · subst hji
      simp
    · rw [Function.update_of_ne hji]
      exact h j ⟨hji, hj⟩
  · intro h
    have hx : s i = x := by rw [h i hi, Function.update_self]
    refine ⟨fun j hj => ?_, hx⟩
    rw [h j hj.2, Function.update_of_ne hj.1]

/-- **Noiseless simulation along a list of steps.** -/
theorem sum_run {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (step : ∀ i, Fr → X i → Fr × F2) (A : ∀ _ : ι, F2 → Matrix n n ℂ)
    (K : ∀ i, X i → Matrix m m ℂ) (wt : ∀ i, Fr → X i → ℝ)
    (Rel : List ι → Fr → ℝ → (m → ℂ) → (n → ℂ) → Prop)
    (hstep : ∀ i ℓ f c Φ ψ x, Rel (i :: ℓ) f c Φ ψ →
      Rel ℓ (step i f x).1 (c * wt i f x) (K i x *ᵥ Φ) (A i (step i f x).2 *ᵥ ψ))
    (hend : ∀ f c Φ ψ, Rel [] f c Φ ψ → vecNormSq Φ = c * vecNormSq ψ)
    (hwt : ∀ i f b, A i b ≠ 0 → ∑ x with (step i f x).2 = b, wt i f x = 1)
    (ℓ : List ι) (hℓ : ℓ.Nodup) (f : Fr) (c : ℝ) (Φ : m → ℂ) (ψ : n → ℂ) (h : Rel ℓ f c Φ ψ)
    (r r₀ : ι → F2) (s₀ : ∀ i, X i) :
    ∑ s ∈ agreeOff ℓ s₀, (if (run step s ℓ (f, r)).2 = r₀ then
        vecNormSq (listOp (fun i => K i (s i)) ℓ *ᵥ Φ) else 0) =
      if ∀ i, i ∉ ℓ → r i = r₀ i then c * vecNormSq (listOp (fun i => A i (r₀ i)) ℓ *ᵥ ψ) else 0 :=
          by
  induction ℓ generalizing f c Φ ψ r s₀ with
  | nil =>
    have hset : agreeOff [] s₀ = {s₀} := by
      ext s
      simp only [agreeOff, List.not_mem_nil, not_false_eq_true, forall_const, mem_filter,
        mem_univ, true_and, mem_singleton]
      exact ⟨fun h => funext h, fun h i => h ▸ rfl⟩
    rw [hset, sum_singleton]
    simp only [run, List.foldl_nil, listOp_nil, one_mulVec, List.not_mem_nil, not_false_eq_true,
      forall_const]
    by_cases hr : r = r₀
    · rw [ite_eq_left hr, ite_eq_left fun i => congrFun hr i]
      simpa using hend f c Φ ψ h
    · rw [ite_eq_right hr, ite_eq_right fun h' => hr (funext h')]
  | cons i ℓ ih =>
    have hi : i ∉ ℓ := (List.nodup_cons.1 hℓ).1
    rw [← sum_fiberwise (agreeOff (i :: ℓ) s₀) (fun s => s i)]
    simp_rw [agreeOff_filter hi]
    have key : ∀ x : X i, ∑ s ∈ agreeOff ℓ (Function.update s₀ i x),
        (if (run step s (i :: ℓ) (f, r)).2 = r₀ then
          vecNormSq (listOp (fun i => K i (s i)) (i :: ℓ) *ᵥ Φ) else 0) =
        if (step i f x).2 = r₀ i ∧ ∀ j, j ∉ i :: ℓ → r j = r₀ j then
          c * wt i f x * vecNormSq (listOp (fun i => A i (r₀ i)) ℓ *ᵥ (A i (r₀ i) *ᵥ ψ)) else 0 :=
              by
      intro x
      have hs : ∀ s ∈ agreeOff ℓ (Function.update s₀ i x), s i = x := fun s hs => by
        rw [(mem_filter.1 hs).2 i hi, Function.update_self]
      refine (sum_congr rfl fun s hsm => ?_).trans
        ((ih (List.nodup_cons.1 hℓ).2 _ _ _ _ (hstep i ℓ f c Φ ψ x h)
          (Function.update r i (step i f x).2) (Function.update s₀ i x)).trans ?_)
      · have hsi := hs s hsm
        simp only [run, List.foldl_cons, runStep, listOp_cons, ← mulVec_mulVec, hsi]
        rfl
      · have hcond : (∀ j, j ∉ ℓ → Function.update r i (step i f x).2 j = r₀ j) ↔
            ((step i f x).2 = r₀ i ∧ ∀ j, j ∉ i :: ℓ → r j = r₀ j) := by
          constructor
          · intro h'
            refine ⟨by simpa using h' i hi, fun j hj => ?_⟩
            rw [List.mem_cons, not_or] at hj
            have := h' j hj.2
            rwa [Function.update_of_ne hj.1] at this
          · rintro ⟨h1, h2⟩ j hj
            by_cases hji : j = i
            · subst hji
              simpa using h1
            · rw [Function.update_of_ne hji]
              exact h2 j (by simp [hji, hj])
        rw [if_congr hcond rfl rfl]
        by_cases hc : (step i f x).2 = r₀ i ∧ ∀ j, j ∉ i :: ℓ → r j = r₀ j
        · rw [ite_eq_left hc, ite_eq_left hc, hc.1]
        · rw [ite_eq_right hc, ite_eq_right hc]
    rw [sum_congr rfl fun x _ => key x, listOp_cons, ← mulVec_mulVec]
    by_cases hag : ∀ j, j ∉ i :: ℓ → r j = r₀ j
    · rw [ite_eq_left hag]
      rw [sum_congr rfl fun x _ => if_congr (and_iff_left hag) rfl rfl, ← sum_filter]
      by_cases hA : A i (r₀ i) = 0
      · simp [hA, vecNormSq_zero]
      · rw [← sum_mul, ← mul_sum, hwt i f (r₀ i) hA, mul_one]
    · rw [ite_eq_right hag]
      exact sum_eq_zero fun x _ => ite_eq_right fun hc => hag hc.2

end FTQCLean.Tower.Noiseless
