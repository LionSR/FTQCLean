/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepRule.Async.Lindblad

/-!
# Complements to the memory theorem in continuous time

* `toomLindbladian_apply`: the generator is a sum over the faces only.
* `trace_toomRecovery`: the recovery preserves the trace.
* `exists_codeState`: there is a density matrix that all checks fix, so the theorem is not empty.
-/

open Finset hiding restrict
open ConstantOverheadTeleport SweepRule.SmallSteps SweepRule.MasterEquation BoundMagic
open scoped Matrix ComplexOrder

namespace SweepRule.MasterEquation

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### The recovery preserves the trace -/

theorem outcome_sq (v : Symp ι F2) (b : F2) :
    (outcome (v, b))ᴴ * outcome (v, b) + (outcome (v, b + 1))ᴴ * outcome (v, b + 1) = 1 := by
  have h : ∀ b, (outcome (v, b))ᴴ * outcome (v, b) = outcome (v, b) := fun b => by
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
      simp only [outcome, ZMod.val_zero, show (1 : F2).val = 1 from rfl, pow_zero, pow_one,
        Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
        conjTranspose_pauli, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
        Matrix.one_mul, Matrix.mul_one, pauli_mul_self, star_div₀, star_one, star_ofNat,
        star_neg] <;> module
  rw [h, h]
  rcases F2.eq_zero_or_eq_one b with rfl | rfl
  · simp only [outcome, show ((0 : F2) + 1).val = 1 from rfl, ZMod.val_zero]
    module
  · simp only [outcome, show ((1 : F2) + 1).val = 0 from rfl, show (1 : F2).val = 1 from rfl]
    module

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The projectors for all outcomes of the checks in `l`. -/
theorem sum_proj (h : κ → Symp ι F2) {l : List κ} (hl : l.Nodup) :
    (2 ^ l.length : ℂ) • ∑ s : κ → F2, (proj (l.map fun k => (h k, s k)))ᴴ *
      proj (l.map fun k => (h k, s k)) = (Fintype.card (κ → F2) : ℂ) • (1 : QubitOp ι) := by
  induction l with
  | nil =>
    simp only [proj, List.map_nil, List.length_nil, List.prod_nil, pow_zero, one_smul,
      Matrix.conjTranspose_one, Matrix.mul_one, sum_const, card_univ]
    rw [Nat.cast_smul_eq_nsmul]
  | cons k l ih =>
    obtain ⟨hk, hl⟩ := List.nodup_cons.1 hl
    let P : (κ → F2) → QubitOp ι := fun s => proj (l.map fun k => (h k, s k))
    let O : F2 → QubitOp ι := fun b => (outcome (h k, b))ᴴ * outcome (h k, b)
    let e : (κ → F2) ≃ (κ → F2) := Equiv.addRight (Pi.single k 1)
    have h1 : ∀ s : κ → F2, (proj ((k :: l).map fun k => (h k, s k)))ᴴ *
        proj ((k :: l).map fun k => (h k, s k)) = (P s)ᴴ * O (s k) * P s := fun s => by
      simp only [proj, List.map_cons, List.prod_cons, Matrix.conjTranspose_mul, Matrix.mul_assoc,
        P, O]
    have h2 : ∀ s, P (e s) = P s := fun s => by
      refine congrArg proj (List.map_congr_left fun k' hk' => ?_)
      have : k' ≠ k := fun h' => hk (h' ▸ hk')
      simp [e, this]
    have h3 : ∑ s, (P s)ᴴ * O (s k) * P s = ∑ s, (P s)ᴴ * O (s k + 1) * P s := by
      rw [← Equiv.sum_comp e]
      exact sum_congr rfl fun s _ => by rw [h2]; simp [e]
    have h4 : (2 : ℂ) • ∑ s, (P s)ᴴ * O (s k) * P s = ∑ s, (P s)ᴴ * P s := by
      nth_rw 1 [two_smul, h3, ← sum_add_distrib]
      exact sum_congr rfl fun s _ => by
        rw [← Matrix.add_mul, ← Matrix.mul_add, add_comm, outcome_sq, Matrix.mul_one]
    rw [sum_congr rfl fun s _ => h1 s, List.length_cons, pow_succ, mul_smul, h4]
    exact ih hl

omit [DecidableEq κ] in
theorem trace_recovery (h : κ → Symp ι F2) (C : (κ → F2) → Symp ι F2) (X : QubitOp ι) :
    (recovery h C X).trace = X.trace := by
  classical
  have h1 := sum_proj h (nodup_toList (univ : Finset κ))
  rw [length_toList, card_univ, Fintype.card_fun, show Fintype.card F2 = 2 from rfl, Nat.cast_pow,
    Nat.cast_ofNat] at h1
  have h2 := smul_right_injective _ (show (2 : ℂ) ^ Fintype.card κ ≠ 0 by positivity) h1
  have h3 : ∀ s : κ → F2, (pauli (C s) * proj (univ.toList.map fun k => (h k, s k)) * X *
      (pauli (C s) * proj (univ.toList.map fun k => (h k, s k)))ᴴ).trace =
        ((proj (univ.toList.map fun k => (h k, s k)))ᴴ *
          proj (univ.toList.map fun k => (h k, s k)) * X).trace := fun s => by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.conjTranspose_mul, conjTranspose_pauli,
      ← Matrix.mul_assoc, Matrix.mul_assoc _ (pauli _) (pauli _), pauli_mul_self, Matrix.mul_one]
  simp only [recovery, Matrix.trace_sum]
  rw [sum_congr rfl fun s _ => h3 s, ← Matrix.trace_sum, ← Matrix.sum_mul]
  exact congrArg Matrix.trace ((congrArg (· * X) h2).trans (Matrix.one_mul X))

end SweepRule.MasterEquation

namespace SweepRule.Dim

variable {L : ℕ} [NeZero L]

/-- **The recovery preserves the trace.** -/
theorem trace_toomRecovery (X : QubitOp (Face L)) : (toomRecovery X).trace = X.trace :=
  trace_recovery _ _ X

/-! ### The generator -/

/-- Events that do nothing. -/
theorem dissipator_idle {j : Ev L} (h : evPauli j = 0) (h' : evCond j = []) (ρ : QubitOp (Face L)) :
    dissipator (jump evPauli evCond j) ρ = 0 := by
  have h1 : jump evPauli evCond j = 1 := by
    rw [jump, h, h', pauli, Pauli.herm_zero, map_one]
    simp [MasterEquation.proj]
  rw [h1, dissipator, Matrix.conjTranspose_one]
  simp only [Matrix.one_mul, Matrix.mul_one]
  module

omit [NeZero L] in
theorem lift_single {b : Bool} {c : Cell 4 L} (h : #c.2 ≠ 2) :
    lift b (Pi.single (side b c) 1) = 0 := by
  have h1 : ∀ f : Face L, (Pi.single (side b c) 1 : Cell 4 L → F2) (side b f) = 0 := fun f =>
    Pi.single_eq_of_ne (fun e => h ((card_side b c).1 (by
      rw [← e]; exact (card_side b _).2 f.property))) _
  cases b <;> apply Symp.ext_xz <;> funext f <;> simp [lift, h1]

theorem sum_events {V : Type} [AddCommGroup V] [Module ℂ V] (γ : Cell 4 L → Bool × Bool → ℝ)
    {D : Ev L → V} (h1 : ∀ b c, #c.2 ≠ 2 → D (.inl (b, c)) = 0)
    (h2 : ∀ k c, #c.2 ≠ 2 → D (.inr (c, k)) = 0) (h3 : ∀ c, D (.inr (c, false, false)) = 0) :
    ∑ j, (evRate γ j : ℂ) • D j = ∑ f : Face L, (D (.inl (false, f.val)) + D (.inl (true, f.val)) +
      ((γ f (true, false) : ℂ) • D (.inr (f.val, true, false)) +
        (γ f (true, true) : ℂ) • D (.inr (f.val, true, true)) +
        (γ f (false, true) : ℂ) • D (.inr (f.val, false, true)))) := by
  have hface : ∀ F : Cell 4 L → V, (∀ c, #c.2 ≠ 2 → F c = 0) → ∑ c, F c = ∑ f : Face L, F f :=
    fun F hF => by
      rw [← sum_filter_add_sum_filter_not univ (fun c : Cell 4 L => #c.2 = 2),
        sum_eq_zero (s := univ.filter fun c : Cell 4 L => ¬ #c.2 = 2) fun c hc =>
          hF c (mem_filter.1 hc).2, add_zero]
      exact sum_subtype _ (by simp) F
  simp only [Fintype.sum_sum_type, evRate, Complex.ofReal_one, one_smul]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, hface _ (h1 true), hface _ (h1 false),
    Fintype.sum_prod_type,
    hface _ fun c hc => sum_eq_zero fun k _ => by rw [h2 k c hc, smul_zero],
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun f _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool, h3, smul_zero]
  abel

/-- **The generator as a sum over the faces**: Toom's rule in both sectors with the rate `1`, and
the noise with the Pauli operators `Z`, `Y` and `X`. -/
theorem toomLindbladian_apply (γ : Cell 4 L → Bool × Bool → ℝ) (ρ : QubitOp (Face L)) :
    toomLindbladian γ ρ = ∑ f : Face L, (dissipator (jump evPauli evCond (.inl (false, f.val))) ρ +
      dissipator (jump evPauli evCond (.inl (true, f.val))) ρ +
      ((γ f (true, false) : ℂ) • dissipator (pauli (evPauli (.inr (f.val, true, false)))) ρ +
        (γ f (true, true) : ℂ) • dissipator (pauli (evPauli (.inr (f.val, true, true)))) ρ +
        (γ f (false, true) : ℂ) • dissipator (pauli (evPauli (.inr (f.val, false, true)))) ρ)) := by
  have hpauli : ∀ z, pauli (evPauli (.inr z)) = jump evPauli evCond (.inr z : Ev L) := fun z => by
    simp [jump, evCond, MasterEquation.proj]
  simp only [hpauli]
  refine sum_events γ (D := fun j => dissipator (jump evPauli evCond j) ρ) (fun b c hc => ?_)
    (fun k c hc => dissipator_idle ?_ rfl ρ) fun c => dissipator_idle (by simp [evPauli]) rfl ρ
  · exact dissipator_idle (show evPauli (.inl (b, c)) = 0 from lift_single hc) (ite_eq_right hc) ρ
  · have h1 := lift_single (b := false) hc
    rw [show side false c = c from rfl] at h1
    simp only [evPauli, h1, lift_single (b := true) hc, ite_self, add_zero]

/-! ### A code state -/

omit [NeZero L] in
theorem card_of_boundary {c c' : Cell 4 L} (h : boundary (Pi.single c 1) c' ≠ 0) :
    #c.2 = #c'.2 + 1 := by
  obtain ⟨i, hi, hne⟩ := exists_ne_zero_of_sum_ne_zero h
  by_contra hc
  have h1 : ∀ v : Vertex 4 L, (Pi.single c 1 : Cell 4 L → F2) (v, insert i c'.2) = 0 := fun v =>
    Pi.single_eq_of_ne (fun e => hc (by rw [← e, ← card_insert_of_notMem (mem_compl.1 hi)])) _
  exact hne (by rw [h1, h1, add_zero])

/-- The checks of the two sectors commute. -/
theorem form_check_check (c z : Cell 4 L) :
    Symp.form (check (true, z)) (check (false, c)) = 0 := by
  rw [form_check]
  have hval : ∀ c' : Cell 4 L, sec true (check (false, c)) c' =
      if #c'.2 = 2 then boundary (Pi.single (dualCell c) 1) c' else 0 := fun c' => by
    have h1 := boundary_single_dual (dualCell c) c'
    rw [dualCell_dualCell] at h1
    rw [h1]
    exact dite_congr (propext (card_side true c')) (fun _ => rfl) fun _ => rfl
  by_cases h : #(dualCell c).2 = 3
  · have h2 : sec true (check (false, c)) = boundary (Pi.single (dualCell c) 1) := by
      funext c'
      rw [hval]
      refine ite_eq_left_iff.2 fun h3 => by_contra fun hne => h3 ?_
      have := card_of_boundary (Ne.symm hne)
      omega
    rw [h2, boundary_boundary]
    rfl
  · have h2 : sec true (check (false, c)) = 0 := by
      funext c'
      rw [hval]
      refine ite_eq_right_iff.2 fun h3 => by_contra fun hne => h ?_
      have := card_of_boundary hne
      omega
    rw [h2, boundary_zero]
    rfl

/-- **The code space is not empty**: there is a density matrix that all checks fix. It is the
uniform superposition of the products of the `X` checks, applied to the state `0`. -/
theorem exists_codeState : ∃ ρ : QubitOp (Face L), ρ.PosSemidef ∧ ρ.trace = 1 ∧
    ∀ z, pauli (check z) * ρ = ρ := by
  classical
  let C : AddSubgroup (Face L → F2) := AddSubgroup.closure
    (Set.range fun c => Symp.x (check (false, c)))
  let ψ : (Face L → F2) → ℂ := fun x => if x ∈ C then 1 else 0
  have horth : ∀ z, ∀ x ∈ C, Symp.z (check (true, z)) ⬝ᵥ x = 0 := fun z x hx => by
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨c, rfl⟩ := hx
      have h1 := form_check_check c z
      rw [Symp.form_apply] at h1
      simpa [check] using h1
    | zero => exact dotProduct_zero _
    | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
    | neg x _ hx => rw [dotProduct_neg, hx, neg_zero]
  have hψ : ∀ z, pauli (check z) *ᵥ ψ = ψ := by
    rintro ⟨b, c⟩
    funext t
    have h1 : ∀ s, pauli (check (b, c)) t s * ψ s =
        if s = t + Symp.x (check (b, c)) then pauli (check (b, c)) t s * ψ s else 0 := fun s => by
      rw [pauli_apply]
      by_cases h : t = s + Symp.x (check (b, c))
      · rw [ite_eq_left h, ite_eq_left ((F2.vec_eq_add_comm _ _ _).1 h)]
      · rw [ite_eq_right h, zero_mul, ite_self]
    rw [Matrix.mulVec, dotProduct, sum_congr rfl fun s _ => h1 s, sum_ite_eq',
      ite_eq_left (mem_univ _), pauli_apply, ite_eq_left ((F2.vec_eq_add_comm _ _ _).2 rfl)]
    have hY : Pauli.numY (check (b, c)) = 0 := by cases b <;> simp [Pauli.numY, check]
    rw [hY]
    cases b
    · have h2 : t + Symp.x (check (false, c)) ∈ C ↔ t ∈ C :=
        C.add_mem_cancel_right (AddSubgroup.subset_closure ⟨c, rfl⟩)
      simp [ψ, h2, show Symp.z (check (false, c) : Symp (Face L) F2) = 0 from rfl]
    · rw [show Symp.x (check (true, c) : Symp (Face L) F2) = 0 from rfl, add_zero]
      by_cases ht : t ∈ C <;> simp [ψ, ht, horth c t]
  let ρ : QubitOp (Face L) := Matrix.vecMulVec ψ (star ψ)
  have hρ : ρ.PosSemidef := Matrix.posSemidef_vecMulVec_self_star ψ
  have htr : ρ.trace ≠ 0 := fun h => by
    have h1 := congrFun (congrFun (hρ.trace_eq_zero_iff.1 h) 0) 0
    simp [ρ, ψ, Matrix.vecMulVec_apply, C.zero_mem] at h1
  refine ⟨ρ.trace⁻¹ • ρ, hρ.smul (inv_nonneg.2 hρ.trace_nonneg), ?_, fun z => ?_⟩
  · rw [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ htr]
  · rw [Matrix.mul_smul, Matrix.mul_vecMulVec, hψ]

end SweepRule.Dim
