/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.PhaseCodeCausal

/-!
# CSS circuits with a causal adaptive Pauli adversary: the Born rule

Gottesman's local stochastic fault model (arXiv:1310.2984, Section 2, l.95–125) lets an
adversary choose the locations and the types of the faults. This file covers the class of
adversaries that choose **Pauli faults causally from earlier measurement outcomes**: the Pauli
fault `F r s` at the location `s` is a function of the measurement record `r`, and depends only
on the cells of `r` at the locations of smaller rank than `s`, for a rank `rk` along which the
program is sorted. The bases of the measurements may be chosen in the same way (classical
feed-forward), as in `CSSInput.sum_adaptive_recDistI`. The adversary sees only the classical
record; a fault chosen on the quantum state itself, or a fault that is not a Pauli operator, is
not covered.

The Born probability of a record `r` under such an adversary is that of `r` in the circuit run
with the bases `bas r` and the faults `F r` (`CSSInput.recDistI`): the adversary's choice on the
record `r` is the one that is in force on the branches that produce `r`.

## Main statements

* `CSSInput.CausalF`: the bases and the Pauli faults are causal functions of the record.
* `CSSInput.existsUnique_grec_fix`, `CSSInput.grs`: in the two-bit model from a point `(x, z)`
  with the tape `ω`, the record consistent with the adversary's choices is the unique fixed
  point `r = grec (bas r) (F r) ω x z`.
* `CSSInput.recDistI_causalFault_eq` (**two-bit form**): the Born law under the adversary is the
  combination, with the coefficients `c_ρ(x, z)` of the phase-point expansion of the input, of
  the laws of that fixed point under a uniform tape.
* `CSSInput.sum_causalFault_recDistI`, `CSSInput.isProbDist_causalFault` (**normalization**): the
  Born probabilities sum to `Re tr ρ`; on a density matrix they form a probability distribution.

Source: D. Gottesman, *Fault-tolerant quantum computation with constant overhead*,
arXiv:1310.2984, Section 2, l.95–125 (the local stochastic fault model with an adversary).
-/

open Matrix Finset CSSTower

open scoped ComplexOrder

namespace CSSInput

/-! ### The record of a run is read in time order -/

section Run

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

/-- **The record of a run in one picture is read in time order**: along a program sorted by the
rank `rk`, the record cell `j` depends only on the bases and faults of the locations of rank at
most `rk j`. -/
theorem run_r_congr (rk : L → ℕ) {P : List (L × Op Q)}
    (hs : P.Pairwise fun x y => rk x.1 ≤ rk y.1) {β β' : L → Bool} {G G' : L → PF}
    (ω : L → Bool) (s : PSt Q L) (j : L)
    (h : ∀ x ∈ P, rk x.1 ≤ rk j → β x.1 = β' x.1 ∧ G x.1 = G' x.1) :
    (run β P G ω s).r j = (run β' P G' ω s).r j := by
  have hne : ∀ (β : L → Bool) (G : L → PF) (s : PSt Q L) (x : L × Op Q) (j : L), j ≠ x.1 →
      (step (β x.1) x.1 x.2 (G x.1) (ω x.1) s).r j = s.r j := by
    intro β G s x j hj
    obtain ⟨l, op⟩ := x
    rw [step_r]
    cases op <;> (try split_ifs) <;> simp [Function.update_of_ne hj]
  exact PhaseCausal.foldl_causal rk Prod.fst PSt.r _ _ (hne β G) (hne β' G') j P hs
    (fun x hx hle s => by obtain ⟨h1, h2⟩ := h x hx hle; rw [h1, h2]) s s (Or.inl rfl)

/-- **The record of the two-bit run is read in time order**: along a program sorted by the rank
`rk`, the record at `j` depends only on the bases and faults of the locations of rank at most
`rk j`, and on the basis at `j`. -/
theorem grec_congr_causal (rk : L → ℕ) {P : List (L × Op Q)}
    (hs : P.Pairwise fun x y => rk x.1 ≤ rk y.1) {β β' : L → Bool} {F F' : L → Fault}
    (ω : L → Bool) (x₀ z₀ : Q → Bool) (j : L) (hj : β j = β' j)
    (h : ∀ x ∈ P, rk x.1 ≤ rk j → β x.1 = β' x.1 ∧ F x.1 = F' x.1) :
    grec β F P ω x₀ z₀ j = grec β' F' P ω x₀ z₀ j := by
  unfold grec grun
  rw [hj]
  have hX := run_r_congr rk hs (β := β) (β' := β') (G := fun l => (F l).1)
    (G' := fun l => (F' l).1) ω ⟨x₀, 0⟩ j fun x hx hle => by
      obtain ⟨h1, h2⟩ := h x hx hle
      exact ⟨h1, by rw [h2]⟩
  have hZ := run_r_congr rk hs (β := fun l => !β l) (β' := fun l => !β' l)
    (G := fun l => (F l).2) (G' := fun l => (F' l).2) ω ⟨z₀, 0⟩ j fun x hx hle => by
      obtain ⟨h1, h2⟩ := h x hx hle
      exact ⟨by rw [h1], by rw [h2]⟩
  rw [hX, hZ]

end Run

/-! ### Causal adaptive Pauli faults -/

section Causal

variable {Out : Type} (C : Circuit Out)

/-- **A causal adaptive Pauli adversary** (with causal adaptive bases): the program of `C` is
sorted by the rank `rk`, and the basis `bas r s` and the Pauli fault `F r s` of every location
`s` depend only on the cells of the record `r` at the locations of smaller rank than `s`. This is
the class of adversaries of Gottesman's fault model (arXiv:1310.2984, Section 2, l.95–125) that
choose Pauli faults from the classical outcomes already measured. -/
structure CausalF (bas : (C.L → Bool) → C.L → Bool) (F : (C.L → Bool) → C.L → Fault)
    (rk : C.L → ℕ) : Prop extends CausalB C bas rk where
  fault : ∀ r r' s, (∀ j, rk j < rk s → r j = r' j) → F r s = F r' s

variable {C} {bas : (C.L → Bool) → C.L → Bool} {F : (C.L → Bool) → C.L → Fault}
  {rk : C.L → ℕ}

/-- In the two-bit model from `(x₀, z₀)` with the tape `ω`, exactly one record is consistent
with the choices of a causal adversary: the unique `r` with `r = grec (bas r) (F r) ω x₀ z₀`. -/
theorem existsUnique_grec_fix (hc : CausalF C bas F rk) (x₀ z₀ : C.Q → Bool)
    (ω : C.L → Bool) : ∃! r, grec (bas r) (F r) C.prog ω x₀ z₀ = r :=
  ATower.existsUnique_fix rk (fun r => grec (bas r) (F r) C.prog ω x₀ z₀) fun r r' j h =>
    grec_congr_causal rk hc.sorted ω x₀ z₀ j (hc.bas r r' j h) fun x _ hle =>
      ⟨hc.bas r r' x.1 fun i hi => h i (by omega),
        hc.fault r r' x.1 fun i hi => h i (by omega)⟩

variable (bas F) in
/-- **The record of the two-bit run under a causal adversary**, from the point `(x₀, z₀)` with
the tape `ω`: the unique record `r` with `r = grec (bas r) (F r) ω x₀ z₀`. -/
noncomputable def grs (x₀ z₀ : C.Q → Bool) (ω : C.L → Bool) : C.L → Bool :=
  if h : ∃ r, grec (bas r) (F r) C.prog ω x₀ z₀ = r then h.choose else 0

theorem grec_eq_iff_grs (hc : CausalF C bas F rk) (x₀ z₀ : C.Q → Bool) (ω r : C.L → Bool) :
    grec (bas r) (F r) C.prog ω x₀ z₀ = r ↔ grs bas F x₀ z₀ ω = r := by
  have hex : ∃ r, grec (bas r) (F r) C.prog ω x₀ z₀ = r := (existsUnique_grec_fix hc x₀ z₀ ω).exists
  have hs : grec (bas (grs bas F x₀ z₀ ω)) (F (grs bas F x₀ z₀ ω)) C.prog ω x₀ z₀ =
      grs bas F x₀ z₀ ω := by
    rw [grs, dite_eq_left hex]
    exact hex.choose_spec
  exact ⟨fun h => (existsUnique_grec_fix hc x₀ z₀ ω).unique hs h, fun h => h ▸ hs⟩

/-- **The Born law under a causal adaptive Pauli adversary, in two-bit form**: the Born
probability of the record `r`, computed with the bases `bas r` and the Pauli faults `F r`, is
the combination, with the coefficients `c_ρ(x, z)` of the phase-point expansion of `ρ`, of the
laws under a uniform tape of the record consistent with the adversary (`grs`). -/
theorem recDistI_causalFault_eq (hc : CausalF C bas F rk)
    (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ) (r : C.L → Bool) :
    recDistI (rebase C (bas r)) ρ (F r) r = (∑ x : C.Q → Bool, ∑ z : C.Q → Bool,
      ppCoef ρ x z * (lawOf (fun ω => grs bas F x z ω) r : ℂ)).re := by
  have e : ∀ x z : C.Q → Bool, #{ω | grecord (rebase C (bas r)) x z (F r) ω = r} =
      #{ω | grs bas F x z ω = r} := fun x z =>
    congrArg _ (Finset.filter_congr fun ω _ => grec_eq_iff_grs hc x z ω r)
  simp only [recDistI_eq, lawOf, e]

/-- **The Born rule under a causal adaptive Pauli adversary is normalized**: the Born
probabilities of the records of `C` on the input `ρ`, each computed with the bases and the Pauli
faults the adversary chooses on that record, sum to `Re tr ρ`. -/
theorem sum_causalFault_recDistI (hc : CausalF C bas F rk)
    (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ) :
    ∑ r, recDistI (rebase C (bas r)) ρ (F r) r = (trace ρ).re := by
  simp only [recDistI_causalFault_eq hc]
  rw [← Complex.re_sum]
  congr 1
  have hl : ∀ x z : C.Q → Bool,
      ∑ r, ppCoef ρ x z * (lawOf (fun ω => grs bas F x z ω) r : ℂ) = ppCoef ρ x z := by
    intro x z
    rw [← Finset.mul_sum, ← Complex.ofReal_sum, (isProbDist_lawOf _).sum_eq_one,
      Complex.ofReal_one, mul_one]
  calc ∑ r, ∑ x : C.Q → Bool, ∑ z : C.Q → Bool,
        ppCoef ρ x z * (lawOf (fun ω => grs bas F x z ω) r : ℂ)
      = ∑ x : C.Q → Bool, ∑ z : C.Q → Bool, ∑ r,
        ppCoef ρ x z * (lawOf (fun ω => grs bas F x z ω) r : ℂ) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ x : C.Q → Bool, ∑ z : C.Q → Bool, ppCoef ρ x z := by simp only [hl]
    _ = trace ρ := by
        conv_rhs => rw [← sum_ppCoef_smul ρ]
        simp only [Matrix.trace_sum, Matrix.trace_smul, trace_ppo, smul_eq_mul, mul_one]

/-- **On a density matrix the Born law under a causal adaptive Pauli adversary is a probability
distribution on the records.** -/
theorem isProbDist_causalFault (hc : CausalF C bas F rk) {ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ}
    (hρ : MTower.IsDensity ρ) :
    IsProbDist fun r => recDistI (rebase C (bas r)) ρ (F r) r where
  nonneg r := recDistI_nonneg (rebase C (bas r)) hρ.psd (F r) r
  sum_eq_one := by rw [sum_causalFault_recDistI hc, hρ.trace_eq, Complex.one_re]

end Causal

end CSSInput
