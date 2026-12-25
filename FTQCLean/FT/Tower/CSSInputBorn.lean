/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.BornBridge
import FTQCLean.FT.Tower.InputBorn

/-!
# CSS circuits on arbitrary input states, and with adaptive bases: the Born rule

`FTQCLean.FT.Tower.BornBridge` identifies the two-bit sampling model of the CSS circuits of
`FTQCLean.FT.Tower.PauliCircuit` with the Born rule on the input `|0…0⟩`. This file extends the
identification to **every input density matrix** and to circuits whose **bases are chosen by
classical feed-forward**, the two ingredients that make CSS circuits universal: a circuit that
consumes the non-stabilizer states `|A⟩ = T|+⟩` and `|Y⟩ = S|+⟩` and chooses the bases of its
later measurements on its earlier outcomes implements the `T` gate by injection with its `S`
correction (`|Y⟩` injection measured in the `Z` basis applies `S`, in the `X` basis the identity,
up to Pauli corrections).

## The observation

The phase-point operators `A(x, z)` (`CSSTower.ppo`) form a basis of all operators
(`CSSInput.sum_ppCoef_smul`: `ρ = ∑ c_ρ(x, z) A(x, z)`), and the identity of `CSSTower.inv_prog`
holds for every initial point (`CSSInput.inv_progG`). So the Born-rule record distribution of a
CSS circuit on any input `ρ` is the combination, with the (complex) coefficients `c_ρ(x, z)`, of
the record distributions of the two-bit model started at the points `(x, z)`
(`CSSInput.recDistI_eq`). The two-bit model being linear, a statement proved for the sampling
model from every initial point transfers to the Born rule on every input.

## Main statements

* `CSSInput.inv_progG`: the Kraus evolution of `A(x₀, z₀)` is the mixture of the phase-point
  operators of the two-bit run from `(x₀, z₀)`.
* `CSSInput.sum_ppCoef_smul`: the phase-point expansion of a matrix.
* `CSSInput.recDistI_eq`, `CSSInput.bornLawI_eq`: the Born rule on any input, through the
  two-bit model from the phase points.
* `CSSInput.isProbDist_bornLawI`: on a density matrix the Born law is a probability distribution.
* `CSSInput.sum_adaptive_recDistI` (**the Born rule with causal adaptive bases is normalized**):
  if the basis of every location is a function of the records of the locations of smaller rank,
  the Born probabilities of the records, each computed with the bases chosen on that record, sum
  to `tr ρ`.

## Restrictions

* CSS locations (preparations of `|0⟩`/`|+⟩`, `CNOT`, waits, `Z`/`X` measurements) with Pauli
  faults fixed in advance; the non-Clifford resources are in the input only.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Sections 2.3 (the Born rule), 6.2, 10.1 (locations), 12.3 (CSS circuits), 13.2 (magic states,
classically controlled corrections).
-/

open Matrix Finset CSSTower

open scoped ComplexOrder

namespace CSSInput

/-! ### The two-bit run from any initial point -/

section Run

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] (β : L → Bool) (F : L → Fault)

/-- The run of a program in the pair of pictures, with the tape `ω`, from the point
`(x₀, z₀)`. -/
def grun (P : List (L × Op Q)) (ω : L → Bool) (x₀ z₀ : Q → Bool) : PSt Q L × PSt Q L :=
  (run β P (fun l => (F l).1) ω ⟨x₀, 0⟩, run (fun l => !β l) P (fun l => (F l).2) ω ⟨z₀, 0⟩)

/-- The record of the run from `(x₀, z₀)`: the `Z` measurements from the X picture, the `X`
measurements from the Z picture. -/
def grec (P : List (L × Op Q)) (ω : L → Bool) (x₀ z₀ : Q → Bool) (l : L) : Bool :=
  if β l then (grun β F P ω x₀ z₀).2.r l else (grun β F P ω x₀ z₀).1.r l

theorem grun_snoc (P : List (L × Op Q)) (x : L × Op Q) (ω : L → Bool) (x₀ z₀ : Q → Bool) :
    grun β F (P ++ [x]) ω x₀ z₀ =
      pstep (β x.1) x.1 x.2 (F x.1) (ω x.1) (grun β F P ω x₀ z₀) := by
  simp [grun, pstep, run_append]

theorem grec_snoc (P : List (L × Op Q)) (x : L × Op Q) (ω : L → Bool) (x₀ z₀ : Q → Bool) :
    grec β F (P ++ [x]) ω x₀ z₀ = qupd x.1 x.2
      (pbit (β x.1) x.2 (grun β F P ω x₀ z₀) + flipOf (β x.1) (F x.1)) (grec β F P ω x₀ z₀) := by
  obtain ⟨l, op⟩ := x
  funext l'
  unfold grec
  cases op with
  | meas q =>
    simp only [grun_snoc, pstep, step_r, qupd, pbit, flipOf]
    by_cases hl : l' = l
    · subst hl
      cases β l' <;> simp
    · cases β l <;> simp [Function.update_of_ne hl]
  | _ => simp only [grun_snoc, pstep, step_r, qupd]

theorem grun_update {P : List (L × Op Q)} {l : L} (hl : l ∉ P.map Prod.fst) (ω : L → Bool)
    (c : Bool) (x₀ z₀ : Q → Bool) :
    grun β F P (Function.update ω l c) x₀ z₀ = grun β F P ω x₀ z₀ := by
  have h : ∀ x ∈ P, Function.update ω l c x.1 = ω x.1 := fun x hx =>
    Function.update_of_ne (ne_of_not_mem_fst hl hx) _ _
  simp only [grun]
  rw [run_congr (fun x hx => ⟨rfl, rfl, h x hx⟩), run_congr (fun x hx => ⟨rfl, rfl, h x hx⟩)]

theorem grec_update {P : List (L × Op Q)} {l : L} (hl : l ∉ P.map Prod.fst) (ω : L → Bool)
    (c : Bool) (x₀ z₀ : Q → Bool) :
    grec β F P (Function.update ω l c) x₀ z₀ = grec β F P ω x₀ z₀ := by
  unfold grec
  rw [grun_update β F hl]

variable [Fintype Q] [Fintype L]

/-- **The invariant of the run from any initial point**: for every program `P` with distinct
labels and every weight `g` of the records,
`2^|P| ∑_m g(rec m) K_m A(x₀, z₀) K_mᴴ = ∑_ω g(rec ω) A(x(ω), z(ω))`, the run starting at
`(x₀, z₀)`. -/
theorem inv_progG (x₀ z₀ : Q → Bool) (P : List (L × Op Q)) (hP : (P.map Prod.fst).Nodup)
    (g : (L → Bool) → ℂ) :
    (2 : ℂ) ^ P.length • ∑ m, g (qrec β F P m) •
        (kprod β F P m * ppoB x₀ z₀ * (kprod β F P m)ᴴ) =
      ∑ ω, g (grec β F P ω x₀ z₀) • ppS (grun β F P ω x₀ z₀) := by
  induction P using List.reverseRecOn generalizing g with
  | nil =>
    have hr : ∀ ω, grec β F ([] : List (L × Op Q)) ω x₀ z₀ = 0 := fun ω => by
      funext l
      simp only [grec, grun, run_nil]
      split_ifs <;> rfl
    simp only [List.length_nil, pow_zero, one_smul, qrec, List.foldl_nil, kprod, Matrix.one_mul,
      conjTranspose_one, Matrix.mul_one, hr, grun, run_nil]
  | append_singleton P x ih =>
    obtain ⟨l, op⟩ := x
    rw [List.map_append, List.nodup_append] at hP
    have hl : l ∉ P.map Prod.fst := fun h => hP.2.2 l h l List.mem_cons_self rfl
    have ih := ih hP.1
    refine (smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0)) ?_
    simp only
    have hq : (2 : ℂ) • ((2 : ℂ) ^ (P ++ [(l, op)]).length • ∑ m,
        g (qrec β F (P ++ [(l, op)]) m) •
          (kprod β F (P ++ [(l, op)]) m * ppoB x₀ z₀ * (kprod β F (P ++ [(l, op)]) m)ᴴ)) =
        ∑ ω, (2 : ℂ) • ∑ b, g (qupd l op (b + flipOf (β l) (F l)) (grec β F P ω x₀ z₀)) •
          (kraus (β l) op (F l) b * ppS (grun β F P ω x₀ z₀) * (kraus (β l) op (F l) b)ᴴ) := by
      simp only [List.length_append, List.length_singleton, pow_succ, qrec_snoc, kprod_snoc,
        CSSTower.conj_mul]
      rw [mul_smul, sum_flip l (fun m b =>
          g (qupd l op (b + flipOf (β l) (F l)) (qrec β F P m)) •
            (kraus (β l) op (F l) b * (kprod β F P m * ppoB x₀ z₀ * (kprod β F P m)ᴴ) *
              (kraus (β l) op (F l) b)ᴴ))
          (fun m c b => by simp only [qrec_update β F hl, kprod_update β F hl]),
        Finset.sum_comm, Finset.smul_sum]
      have hb : ∀ b, (2 : ℂ) ^ P.length • ∑ m,
          g (qupd l op (b + flipOf (β l) (F l)) (qrec β F P m)) •
            (kraus (β l) op (F l) b * (kprod β F P m * ppoB x₀ z₀ * (kprod β F P m)ᴴ) *
              (kraus (β l) op (F l) b)ᴴ) =
          ∑ ω, g (qupd l op (b + flipOf (β l) (F l)) (grec β F P ω x₀ z₀)) •
            (kraus (β l) op (F l) b * ppS (grun β F P ω x₀ z₀) *
              (kraus (β l) op (F l) b)ᴴ) := by
        intro b
        rw [← conj_sum_smul, ← conj_smul,
          ih (fun R => g (qupd l op (b + flipOf (β l) (F l)) R)), conj_sum_smul]
      simp only [hb]
      rw [Finset.sum_comm, Finset.smul_sum]
    rw [hq]
    simp only [li, grec_snoc, grun_snoc]
    rw [sum_flip l (fun ω w =>
        g (qupd l op (pbit (β l) op (grun β F P ω x₀ z₀) + flipOf (β l) (F l))
          (grec β F P ω x₀ z₀)) • ppS (pstep (β l) l op (F l) w (grun β F P ω x₀ z₀)))
        (fun ω c w => by simp only [grec_update β F hl, grun_update β F hl])]

end Run

/-! ### The phase-point expansion of a matrix -/

section Expansion

variable {Q : Type} [Fintype Q] [DecidableEq Q]

omit [Fintype Q] [DecidableEq Q] in
/-- The bit vector of a vector over `F2`. -/
def ofF (v : Q → F2) : Q → Bool := fun q => decide (v q = 1)

omit [Fintype Q] [DecidableEq Q] in
theorem toF_ofF (v : Q → F2) : toF (ofF v) = v := by
  funext q
  simp only [toF, ofF]
  rcases F2.eq_zero_or_eq_one (v q) with h | h <;> simp [h, bf]

omit [Fintype Q] [DecidableEq Q] in
theorem ofF_toF (x : Q → Bool) : ofF (toF x) = x := by
  have key : ∀ b : Bool, decide (bf b = 1) = b := fun b => by cases b <;> rfl
  funext q
  exact key (x q)

omit [Fintype Q] [DecidableEq Q] in
/-- Bit vectors and vectors over `F2`. -/
def eqvF (Q : Type) : (Q → Bool) ≃ (Q → F2) where
  toFun := toF
  invFun := ofF
  left_inv := ofF_toF
  right_inv := toF_ofF

omit [Fintype Q] [DecidableEq Q] in
/-- `bf` of a sum of bits is the sum of the `bf`s. -/
theorem bf_sum {ι : Type} (s : Finset ι) (b : ι → Bool) :
    bf (∑ i ∈ s, b i) = ∑ i ∈ s, bf (b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, bf_add, ih]

/-- **The coefficient of `A(x, z)`** in the phase-point expansion of `ρ`. -/
noncomputable def ppCoef (ρ : Matrix (Q → F2) (Q → F2) ℂ) (x z : Q → Bool) : ℂ :=
  ((2 : ℂ) ^ Fintype.card Q)⁻¹ * ∑ u, ρ u (toF x) * sg (toF z ⬝ᵥ (u + toF x))

/-- **The phase-point operators span all operators**: `ρ = ∑ c_ρ(x, z) A(x, z)`. -/
theorem sum_ppCoef_smul (ρ : Matrix (Q → F2) (Q → F2) ℂ) :
    ∑ x : Q → Bool, ∑ z : Q → Bool, ppCoef ρ x z • ppoB x z = ρ := by
  ext u v
  rw [Matrix.sum_apply]
  simp_rw [Matrix.sum_apply, Matrix.smul_apply, ppoB, ppo_apply, smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_eq_single (ofF v) (fun x _ hx => ?_) (by simp)]
  · simp only [toF_ofF, ↓reduceIte, ppCoef]
    have hz : ∀ z : Q → Bool, ((2 : ℂ) ^ Fintype.card Q)⁻¹ *
        (∑ u', ρ u' v * sg (toF z ⬝ᵥ (u' + v))) * sg (toF z ⬝ᵥ (u + v)) =
        ((2 : ℂ) ^ Fintype.card Q)⁻¹ * ∑ u', ρ u' v * sg (toF z ⬝ᵥ (u' + u)) := by
      intro z
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun u' _ => ?_
      rw [mul_assoc, ← sg_add, ← dotProduct_add]
      congr 3
      rw [show u' + v + (u + v) = u' + u + (v + v) by abel, F2.vec_add_self, add_zero]
    simp only [hz]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [← Finset.mul_sum, sum_sg_dot]
    rw [Finset.sum_eq_single u (fun u' _ hu' => ?_) (by simp)]
    · simp only [F2.vec_add_self, ↓reduceIte]
      field_simp
    · have : u' + u ≠ 0 := fun h => hu' (by
        have := congrArg (· + u) h
        simpa [add_assoc, F2.vec_add_self] using this)
      simp [this]
  · have : v ≠ toF x := fun h => hx (by
      have key : ∀ b : Bool, b = decide (bf b = 1) := fun b => by cases b <;> rfl
      rw [h]; funext q; exact key (x q))
    simp [this]

end Expansion

/-! ### The Born rule of a CSS circuit on an input density matrix -/

section Born

variable {Out : Type} (C : Circuit Out)

/-- The record of the two-bit run of `C` from the point `(x₀, z₀)`. -/
def grecord (x₀ z₀ : C.Q → Bool) (F : C.L → Fault) (ω : C.L → Bool) : C.L → Bool :=
  grec C.basis F C.prog ω x₀ z₀

/-- **The Born probability of the record `r`** of the circuit `C` with the Pauli faults `F` on
the input `ρ`: `Re tr ∑_{m ↦ r} K_m ρ K_mᴴ`. -/
noncomputable def recDistI (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ) (F : C.L → Fault)
    (r : C.L → Bool) : ℝ :=
  (trace (∑ m, if C.qrecord F m = r then C.krausOf F m * ρ * (C.krausOf F m)ᴴ else 0)).re

/-- **The Born-rule outcome distribution** of `C` with the Pauli faults `F` on the input `ρ`. -/
noncomputable def bornLawI [DecidableEq Out] (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ)
    (F : C.L → Fault) (x : Out) : ℝ :=
  ∑ r, if C.readout r = x then recDistI C ρ F r else 0

/-- **The Born rule on any input, through the two-bit model**: the Born-weighted sum over the
branches of the weight `g` of their records is the combination, with the coefficients of the
phase-point expansion of `ρ`, of the averages of `g` over the two-bit runs from the points. -/
theorem trace_sum_eq (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ) (F : C.L → Fault)
    (g : (C.L → Bool) → ℂ) :
    trace (∑ m, g (C.qrecord F m) • (C.krausOf F m * ρ * (C.krausOf F m)ᴴ)) =
      ∑ x : C.Q → Bool, ∑ z : C.Q → Bool, ppCoef ρ x z *
        (((2 : ℂ) ^ Fintype.card C.L)⁻¹ * ∑ ω, g (grecord C x z F ω)) := by
  have hpt : ∀ x z : C.Q → Bool,
      trace (∑ m, g (C.qrecord F m) • (C.krausOf F m * ppoB x z * (C.krausOf F m)ᴴ)) =
        ((2 : ℂ) ^ Fintype.card C.L)⁻¹ * ∑ ω, g (grecord C x z F ω) := by
    intro x z
    have h := congrArg trace (inv_progG C.basis F x z C.prog C.nodup g)
    rw [Matrix.trace_smul, Matrix.trace_sum, Matrix.trace_sum, C.length_prog] at h
    simp only [Matrix.trace_smul, trace_ppo, smul_eq_mul, mul_one] at h
    rw [Matrix.trace_sum]
    simp only [Matrix.trace_smul, smul_eq_mul]
    unfold grecord
    rw [← h, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul]
    rfl
  conv_lhs => rw [← sum_ppCoef_smul ρ]
  have e : ∀ m, C.krausOf F m * (∑ x : C.Q → Bool, ∑ z : C.Q → Bool, ppCoef ρ x z • ppoB x z) *
      (C.krausOf F m)ᴴ = ∑ x : C.Q → Bool, ∑ z : C.Q → Bool,
        ppCoef ρ x z • (C.krausOf F m * ppoB x z * (C.krausOf F m)ᴴ) := by
    intro m
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    exact conj_sum_smul _ _ _ _
  simp only [e, Finset.smul_sum, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← hpt x z, Matrix.trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Matrix.trace_smul, smul_eq_mul]
  ring

/-- **The weighted trace** of the Kraus evolution of an operator `σ`, with the weight `g` of the
records: linear in `σ`. -/
noncomputable def wtr (F : C.L → Fault) (g : (C.L → Bool) → ℂ)
    (σ : Matrix (C.Q → F2) (C.Q → F2) ℂ) : ℂ :=
  trace (∑ m, g (C.qrecord F m) • (C.krausOf F m * σ * (C.krausOf F m)ᴴ))

theorem wtr_sum {ι : Type} (F : C.L → Fault) (g : (C.L → Bool) → ℂ) (s : Finset ι)
    (a : ι → ℂ) (σ : ι → Matrix (C.Q → F2) (C.Q → F2) ℂ) :
    wtr C F g (∑ i ∈ s, a i • σ i) = ∑ i ∈ s, a i * wtr C F g (σ i) := by
  unfold wtr
  simp only [conj_sum_smul, Finset.smul_sum, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

theorem wtr_add (F : C.L → Fault) (g : (C.L → Bool) → ℂ)
    (σ τ : Matrix (C.Q → F2) (C.Q → F2) ℂ) : wtr C F g (σ + τ) = wtr C F g σ + wtr C F g τ := by
  unfold wtr
  simp only [Matrix.mul_add, Matrix.add_mul, smul_add, Finset.sum_add_distrib, Matrix.trace_add]

theorem wtr_smul (F : C.L → Fault) (g : (C.L → Bool) → ℂ) (a : ℂ)
    (σ : Matrix (C.Q → F2) (C.Q → F2) ℂ) : wtr C F g (a • σ) = a * wtr C F g σ := by
  have h := wtr_sum C F g {()} (fun _ => a) (fun _ => σ)
  simpa using h

theorem wtr_finsum {ι : Type} (F : C.L → Fault) (g : (C.L → Bool) → ℂ) (s : Finset ι)
    (σ : ι → Matrix (C.Q → F2) (C.Q → F2) ℂ) :
    wtr C F g (∑ i ∈ s, σ i) = ∑ i ∈ s, wtr C F g (σ i) := by
  have h := wtr_sum C F g s (fun _ => 1) σ
  simpa using h

/-- The weighted trace of a phase-point operator: the average over the tapes of the weight of the
record of the two-bit run from the point. -/
theorem wtr_ppoB (F : C.L → Fault) (g : (C.L → Bool) → ℂ) (x z : C.Q → Bool) :
    wtr C F g (ppoB x z) = ((2 : ℂ) ^ Fintype.card C.L)⁻¹ * ∑ ω, g (grecord C x z F ω) := by
  have h := congrArg trace (inv_progG C.basis F x z C.prog C.nodup g)
  rw [Matrix.trace_smul, Matrix.trace_sum, Matrix.trace_sum, C.length_prog] at h
  simp only [Matrix.trace_smul, trace_ppo, smul_eq_mul, mul_one] at h
  unfold wtr grecord
  rw [Matrix.trace_sum]
  simp only [Matrix.trace_smul, smul_eq_mul]
  rw [← h, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul]
  rfl

theorem bornLawI_eq_wtr [DecidableEq Out] (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ)
    (F : C.L → Fault) (x : Out) :
    bornLawI C ρ F x = (wtr C F (fun r => if C.readout r = x then 1 else 0) ρ).re := by
  unfold bornLawI recDistI wtr
  have e : ∀ r, (if C.readout r = x then (trace (∑ m, if C.qrecord F m = r then
      C.krausOf F m * ρ * (C.krausOf F m)ᴴ else 0)).re else 0) =
      (trace (∑ m, if C.qrecord F m = r then (if C.readout r = x then (1 : ℂ) else 0) •
        (C.krausOf F m * ρ * (C.krausOf F m)ᴴ) else 0)).re := by
    intro r
    split_ifs with hx
    · simp
    · simp
  simp only [e]
  rw [← Complex.re_sum]
  congr 1
  simp only [Matrix.trace_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_eq_single (C.qrecord F m) (fun r _ hr => by simp [Ne.symm hr]) (by simp)]
  simp

/-- **The record distribution on any input**, as a combination of the record distributions of
the two-bit model from the phase points. -/
theorem recDistI_eq (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ) (F : C.L → Fault) (r : C.L → Bool) :
    recDistI C ρ F r = (∑ x : C.Q → Bool, ∑ z : C.Q → Bool,
      ppCoef ρ x z * (lawOf (fun ω => grecord C x z F ω) r : ℂ)).re := by
  have h := trace_sum_eq C ρ F fun r' => if r' = r then 1 else 0
  have e1 : (∑ m, (if C.qrecord F m = r then (1 : ℂ) else 0) •
      (C.krausOf F m * ρ * (C.krausOf F m)ᴴ)) =
      ∑ m, if C.qrecord F m = r then C.krausOf F m * ρ * (C.krausOf F m)ᴴ else 0 := by
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> simp
  rw [e1] at h
  rw [recDistI, h]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
  congr 1
  rw [lawOf, Finset.sum_boole]
  push_cast
  ring

/-- The sum of the record distribution is the real part of the trace of the input. -/
theorem sum_recDistI (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ) (F : C.L → Fault) :
    ∑ r, recDistI C ρ F r = (trace ρ).re := by
  simp only [recDistI_eq]
  rw [← Complex.re_sum]
  congr 1
  have hl : ∀ x z : C.Q → Bool,
      ∑ r, ppCoef ρ x z * (lawOf (fun ω => grecord C x z F ω) r : ℂ) = ppCoef ρ x z := by
    intro x z
    rw [← Finset.mul_sum, ← Complex.ofReal_sum, (isProbDist_lawOf _).sum_eq_one,
      Complex.ofReal_one, mul_one]
  calc ∑ r, ∑ x : C.Q → Bool, ∑ z : C.Q → Bool,
        ppCoef ρ x z * (lawOf (fun ω => grecord C x z F ω) r : ℂ)
      = ∑ x : C.Q → Bool, ∑ z : C.Q → Bool, ∑ r,
        ppCoef ρ x z * (lawOf (fun ω => grecord C x z F ω) r : ℂ) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ x : C.Q → Bool, ∑ z : C.Q → Bool, ppCoef ρ x z := by simp only [hl]
    _ = trace ρ := by
        conv_rhs => rw [← sum_ppCoef_smul ρ]
        simp only [Matrix.trace_sum, Matrix.trace_smul, trace_ppo, smul_eq_mul, mul_one]

theorem recDistI_nonneg {ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ} (hρ : ρ.PosSemidef)
    (F : C.L → Fault) (r : C.L → Bool) : 0 ≤ recDistI C ρ F r := by
  unfold recDistI
  rw [Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_nonneg fun m _ => ?_
  split_ifs
  · exact (Complex.nonneg_iff.mp (hρ.mul_mul_conjTranspose_same (C.krausOf F m)).trace_nonneg).1
  · simp

/-- **On a density matrix the Born-rule outcome distribution is a probability distribution.** -/
theorem isProbDist_bornLawI [DecidableEq Out] [Fintype Out]
    {ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ} (hρ : MTower.IsDensity ρ) (F : C.L → Fault) :
    IsProbDist (bornLawI C ρ F) where
  nonneg x := Finset.sum_nonneg fun r _ => by
    split_ifs
    · exact recDistI_nonneg C hρ.psd F r
    · exact le_rfl
  sum_eq_one := by
    unfold bornLawI
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [sum_recDistI, hρ.trace_eq, Complex.one_re]

end Born

/-! ### Adaptive bases: the Born rule with classical feed-forward is normalized -/

section Adaptive

/-- The record of a branch at `j` depends only on the branch and the basis at `j`. -/
theorem qrec_congr_at {Q L : Type} [DecidableEq L] {β β' : L → Bool} (F : L → Fault)
    (P : List (L × Op Q)) {m m' : L → Bool} {j : L} (hb : β j = β' j) (hm : m j = m' j) :
    qrec β F P m j = qrec β' F P m' j := by
  have key : ∀ (P : List (L × Op Q)) (r r' : L → Bool), r j = r' j →
      (P.foldl (fun r x => qupd x.1 x.2 (m x.1 + flipOf (β x.1) (F x.1)) r) r) j =
        (P.foldl (fun r x => qupd x.1 x.2 (m' x.1 + flipOf (β' x.1) (F x.1)) r) r') j := by
    intro P
    induction P with
    | nil => exact fun _ _ h => h
    | cons x P ih =>
      intro r r' h
      simp only [List.foldl_cons]
      refine ih _ _ ?_
      obtain ⟨l, op⟩ := x
      cases op with
      | meas q =>
        simp only [qupd]
        by_cases hl : j = l
        · subst hl; simp [hm, hb]
        · simp [Function.update_of_ne hl, h]
      | _ => exact h
  exact key P 0 0 rfl

variable {Out : Type} (C : Circuit Out)

/-- The circuit `C` with the bases `b`. -/
abbrev rebase (b : C.L → Bool) : Circuit Out where
  Q := C.Q
  L := C.L
  prog := C.prog
  nodup := C.nodup
  complete := C.complete
  basis := b
  readout := C.readout

/-- **Causal bases**: the program is sorted by the rank `rk`, and the basis of every location
depends only on the records of the locations of smaller rank. -/
structure CausalB (bas : (C.L → Bool) → C.L → Bool) (rk : C.L → ℕ) : Prop where
  sorted : C.prog.Pairwise fun x y => rk x.1 ≤ rk y.1
  bas : ∀ ρ ρ' s, (∀ j, rk j < rk s → ρ j = ρ' j) → bas ρ s = bas ρ' s

variable {C} {bas : (C.L → Bool) → C.L → Bool} {rk : C.L → ℕ}

theorem existsUnique_rs (hc : CausalB C bas rk) (F : C.L → Fault) (m : C.L → Bool) :
    ∃! r, qrec (bas r) F C.prog m = r :=
  ATower.existsUnique_fix rk (fun r => qrec (bas r) F C.prog m) fun r r' j h =>
    qrec_congr_at F C.prog (hc.bas r r' j h) rfl

variable (bas) in
/-- **The record of the branch `m` under feed-forward**: the record of `m` with the bases chosen
on that record (the unique fixed point). -/
noncomputable def rs (F : C.L → Fault) (m : C.L → Bool) : C.L → Bool :=
  if h : ∃ r, qrec (bas r) F C.prog m = r then h.choose else 0

theorem rs_spec (hc : CausalB C bas rk) (F : C.L → Fault) (m : C.L → Bool) :
    qrec (bas (rs bas F m)) F C.prog m = rs bas F m := by
  have h : ∃ r, qrec (bas r) F C.prog m = r := (existsUnique_rs hc F m).exists
  rw [rs, dite_eq_left h]
  exact h.choose_spec

theorem qrec_eq_iff (hc : CausalB C bas rk) (F : C.L → Fault) (m r : C.L → Bool) :
    qrec (bas r) F C.prog m = r ↔ r = rs bas F m :=
  ⟨fun h => (existsUnique_rs hc F m).unique h (rs_spec hc F m), fun h => h ▸ rs_spec hc F m⟩

/-- The record under feed-forward up to the rank `n` depends only on the branch up to `n`. -/
theorem rs_congr (hc : CausalB C bas rk) (F : C.L → Fault) {m m' : C.L → Bool} (n : ℕ)
    (h : ∀ i, rk i ≤ n → m i = m' i) : ∀ j, rk j ≤ n → rs bas F m j = rs bas F m' j := by
  have key : ∀ k, ∀ j, rk j = k → rk j ≤ n → rs bas F m j = rs bas F m' j := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro j hj hjn
      rw [← rs_spec hc F m, ← rs_spec hc F m']
      refine qrec_congr_at F C.prog (hc.bas _ _ j fun i hi => ih (rk i) (hj ▸ hi) i rfl
        (by omega)) (h j hjn)
  exact fun j hj => key _ j rfl hj

/-- **The chain rule with an input**: summed over all branches, the traces of the evolved input
by the adaptive Kraus operators of the first `n` locations make `2 ^ (|L| - n) tr ρ`. -/
theorem chain_takeI (hc : CausalB C bas rk) (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ)
    (F : C.L → Fault) : ∀ n ≤ C.prog.length,
      (∑ m, trace (kprod (bas (rs bas F m)) F (C.prog.take n) m * ρ *
        (kprod (bas (rs bas F m)) F (C.prog.take n) m)ᴴ)) * 2 ^ n =
        2 ^ Fintype.card C.L * trace ρ
  | 0, _ => by
    simp only [List.take_zero, kprod, List.foldl_nil, Matrix.one_mul, conjTranspose_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      nsmul_eq_mul, pow_zero, mul_one]
    push_cast
    rfl
  | n + 1, hn => by
    have hlt : n < C.prog.length := hn
    have ih := chain_takeI hc ρ F n hlt.le
    set x := C.prog[n] with hx
    have htake : C.prog.take (n + 1) = C.prog.take n ++ [x] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hlt]; rfl
    have hpre : ∀ y ∈ C.prog.take n, rk y.1 ≤ rk x.1 ∧ y.1 ≠ x.1 := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
      rw [List.length_take] at hi
      have hi' : i < n := lt_of_lt_of_le hi (min_le_left _ _)
      rw [List.getElem_take]
      refine ⟨List.pairwise_iff_getElem.mp hc.sorted i n (by omega) hlt hi', fun he => ?_⟩
      have := (List.Nodup.getElem_inj_iff (l := C.prog.map Prod.fst) C.nodup
        (i := i) (j := n) (hi := by simp; omega) (hj := by simp; omega)).mp
        (by simpa using he)
      omega
    have hnot : x.1 ∉ (C.prog.take n).map Prod.fst := by
      intro hm
      obtain ⟨y, hy, he⟩ := List.mem_map.mp hm
      exact (hpre y hy).2 he
    -- the records below the rank of `x` do not see the branch at `x`
    have hrs : ∀ (m : C.L → Bool) (b : Bool) (j : C.L), rk j < rk x.1 →
        rs bas F (Function.update m x.1 b) j = rs bas F m j := by
      intro m b j hj
      refine rs_congr hc F (rk j) (fun i hi => ?_) j le_rfl
      rw [Function.update_of_ne]
      rintro rfl
      omega
    have hbas : ∀ (m : C.L → Bool) (b : Bool) (y : C.L), rk y ≤ rk x.1 →
        bas (rs bas F (Function.update m x.1 b)) y = bas (rs bas F m) y := fun m b y hy =>
      hc.bas _ _ y fun j hj => hrs m b j (by omega)
    have hK : ∀ (m : C.L → Bool) (b : Bool),
        kprod (bas (rs bas F (Function.update m x.1 b))) F (C.prog.take n)
          (Function.update m x.1 b) =
        kprod (bas (rs bas F m)) F (C.prog.take n) m := by
      intro m b
      rw [kprod_update _ _ hnot]
      unfold kprod
      exact foldl_congr_mem (fun y hy M => by rw [hbas m b y.1 (hpre y hy).1]) 1
    have hstep : ∀ m : C.L → Bool,
        ∑ b : Bool, trace (kprod (bas (rs bas F (Function.update m x.1 b))) F
          (C.prog.take (n + 1)) (Function.update m x.1 b) * ρ *
          (kprod (bas (rs bas F (Function.update m x.1 b))) F (C.prog.take (n + 1))
            (Function.update m x.1 b))ᴴ) =
        trace (kprod (bas (rs bas F m)) F (C.prog.take n) m * ρ *
          (kprod (bas (rs bas F m)) F (C.prog.take n) m)ᴴ) := by
      intro m
      rw [htake]
      simp only [kprod_snoc, Function.update_self, hK, hbas m _ x.1 le_rfl]
      set M := kprod (bas (rs bas F m)) F (C.prog.take n) m * ρ *
        (kprod (bas (rs bas F m)) F (C.prog.take n) m)ᴴ
      have e : ∀ b, trace (kraus (bas (rs bas F m) x.1) x.2 (F x.1) b *
          kprod (bas (rs bas F m)) F (C.prog.take n) m * ρ *
          (kraus (bas (rs bas F m) x.1) x.2 (F x.1) b *
            kprod (bas (rs bas F m)) F (C.prog.take n) m)ᴴ) =
          trace ((kraus (bas (rs bas F m) x.1) x.2 (F x.1) b)ᴴ *
            kraus (bas (rs bas F m) x.1) x.2 (F x.1) b * M) := by
        intro b
        rw [CSSTower.conj_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      simp only [e]
      rw [← Matrix.trace_sum, ← Finset.sum_mul, sum_kraus_conjTranspose_mul, Matrix.one_mul]
    have h2 : ∀ g : (C.L → Bool) → ℂ, ∑ m, ∑ b : Bool, g (Function.update m x.1 b) =
        2 * ∑ m, g m := by
      intro g
      let e : (C.L → Bool) ≃ (C.L → Bool) :=
        ⟨fun m => Function.update m x.1 (!m x.1), fun m => Function.update m x.1 (!m x.1),
          fun m => by funext j; by_cases hj : j = x.1 <;> simp [Function.update, hj],
          fun m => by funext j; by_cases hj : j = x.1 <;> simp [Function.update, hj]⟩
      have h1 : ∀ m, ∑ b : Bool, g (Function.update m x.1 b) = g m + g (e m) := by
        intro m
        rw [Fintype.sum_bool]
        cases hm : m x.1
        · simp only [e, Equiv.coe_fn_mk, hm, Bool.not_false]
          rw [show Function.update m x.1 false = m from by
            rw [← hm]; exact Function.update_eq_self _ m]
          ring
        · simp only [e, Equiv.coe_fn_mk, hm, Bool.not_true]
          rw [show Function.update m x.1 true = m from by
            rw [← hm]; exact Function.update_eq_self _ m]
      simp only [h1, Finset.sum_add_distrib]
      rw [Equiv.sum_comp e g]
      ring
    have h3 := h2 fun m => trace (kprod (bas (rs bas F m)) F (C.prog.take (n + 1)) m * ρ *
      (kprod (bas (rs bas F m)) F (C.prog.take (n + 1)) m)ᴴ)
    simp only [hstep] at h3
    rw [← ih, pow_succ, h3]
    ring

/-- **The Born rule with causal adaptive bases is normalized**: the Born probabilities of the
records of `C` on the input `ρ`, each computed with the bases chosen on that record, sum to
`Re tr ρ`, for every Pauli fault pattern. -/
theorem sum_adaptive_recDistI (hc : CausalB C bas rk) (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ)
    (F : C.L → Fault) : ∑ r, recDistI (rebase C (bas r)) ρ F r = (trace ρ).re := by
  unfold recDistI
  rw [← Complex.re_sum]
  congr 1
  simp only [Matrix.trace_sum]
  change ∑ r : C.L → Bool, ∑ m : C.L → Bool, trace (if qrec (bas r) F C.prog m = r then
      kprod (bas r) F C.prog m * ρ * (kprod (bas r) F C.prog m)ᴴ else 0) = trace ρ
  rw [Finset.sum_comm]
  have e : ∀ m : C.L → Bool, (∑ r, trace (if qrec (bas r) F C.prog m = r then
      kprod (bas r) F C.prog m * ρ * (kprod (bas r) F C.prog m)ᴴ else 0)) =
      trace (kprod (bas (rs bas F m)) F C.prog m * ρ *
        (kprod (bas (rs bas F m)) F C.prog m)ᴴ) := by
    intro m
    rw [Finset.sum_eq_single (rs bas F m) (fun r _ hr => ?_) (by simp)]
    · rw [ite_eq_left (rs_spec hc F m)]
    · rw [ite_eq_right (fun h => hr ((qrec_eq_iff hc F m r).mp h)), Matrix.trace_zero]
  simp only [e]
  have h := chain_takeI hc ρ F C.prog.length le_rfl
  rw [List.take_length, C.length_prog] at h
  have hp : (2 : ℂ) ^ Fintype.card C.L ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [mul_comm] at h
  exact mul_left_cancel₀ hp h

end Adaptive

end CSSInput
