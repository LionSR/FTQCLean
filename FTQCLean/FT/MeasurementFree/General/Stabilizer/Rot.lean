/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.General.Stabilizer.State
/-!
# Logical rotations from measurements of logical Pauli operators (Section 13.3)

Gottesman, Section 13.3. Every Clifford gate is a product of rotations `1 + i P` for Pauli
operators `P`, up to scalars and Pauli operators. With an ancilla qubit in any state the rotation
is made by the measurements of `Z`, `P ⊗ Y`, `X`, with `Z`, `Y`, `X` on the ancilla, followed by
the operator `P` if the sum of the three outcomes is `1`. This file proves this for the logical
qubits of the blocks of a stabilizer code: the blocks `(0, n)` hold the data, the blocks `(1, n)`
the ancillas.

## Main statements

* `eb`: the logical Pauli operators of the data and of the ancillas.
* `iot`: the logical data with the ancillas in a basis state; `rot_algebra`: the three
  measurements and the correction.
* `rot`, `rot_DS`: the program of a rotation with `s` faults adds at most `s` errors.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 12.2.3, 13.3.
-/

open Finset Matrix

namespace HilbertMB

namespace StabKit

open Pauli HilbertStrip SteaneCh Wire
open PauliFrame.ECCircuit (sgn sgn_add sgn_zero sgn_mul_self)

section Algebra

variable {N lam J : Type}

/-- The basis state of the data and of the ancillas. -/
def pr (a b : N × lam → F2) (p : (Fin 2 × N) × lam) : F2 :=
  if p.1.1 = 0 then a (p.1.2, p.2) else b (p.1.2, p.2)

variable [Fintype N] [DecidableEq N] [Fintype lam] [DecidableEq lam]

/-- **A logical Pauli operator of the data**, `j = 0`, **or of the ancillas**, `j = 1`. -/
def eb (j : Fin 2) : Pauli (N × lam) →* Pauli ((Fin 2 × N) × lam) :=
  (GenPauli.reindex (Equiv.prodAssoc (Fin 2) N lam).symm).toMonoidHom.comp (embedBlock j)

omit [DecidableEq N] [DecidableEq lam] in
/-- The part `X` of an operator of the data or of the ancillas. -/
@[simp] theorem eb_x (j : Fin 2) (P : Pauli (N × lam)) (p : (Fin 2 × N) × lam) :
    (eb j P).x p = if p.1.1 = j then P.x (p.1.2, p.2) else 0 := rfl

omit [DecidableEq N] [DecidableEq lam] in
/-- The part `Z` of an operator of the data or of the ancillas. -/
@[simp] theorem eb_z (j : Fin 2) (P : Pauli (N × lam)) (p : (Fin 2 × N) × lam) :
    (eb j P).z p = if p.1.1 = j then P.z (p.1.2, p.2) else 0 := rfl

omit [DecidableEq N] [DecidableEq lam] in
/-- The phase of an operator of the data or of the ancillas. -/
@[simp] theorem eb_phase (j : Fin 2) (P : Pauli (N × lam)) : (eb j P).phase = P.phase := rfl

omit [DecidableEq N] [DecidableEq lam] in
/-- The operators of the data commute with those of the ancillas. -/
theorem commute_eb (P Q : Pauli (N × lam)) : Commute (eb 0 P) (eb 1 Q) :=
  (commute_embedBlock_of_ne zero_ne_one P Q).map
    (GenPauli.reindex (Equiv.prodAssoc (Fin 2) N lam).symm).toMonoidHom

/-- **The data with the ancillas in the basis state `x`.** -/
def iot (x : N × lam → F2) : Matrix ((Fin 2 × N) × lam → F2) (N × lam → F2) ℂ :=
  Matrix.of fun q a => if q = pr a x then 1 else 0

omit [Fintype N] [DecidableEq N] [Fintype lam] [DecidableEq lam] in
/-- Sums of configurations of the data and the ancillas. -/
theorem pr_add (a b a' b' : N × lam → F2) : pr a b + pr a' b' = pr (a + a') (b + b') := by
  funext p
  simp only [Pi.add_apply, pr]
  split_ifs <;> rfl

omit [Fintype N] [DecidableEq N] [Fintype lam] [DecidableEq lam] in
/-- A configuration determines its two parts. -/
theorem pr_injective {a b a' b' : N × lam → F2} (h : pr a b = pr a' b') : a = a' ∧ b = b' :=
  ⟨funext fun n => congrFun h ((0, n.1), n.2), funext fun n => congrFun h ((1, n.1), n.2)⟩

/-- A Pauli operator on the data. -/
theorem data_mul_iot (P : Pauli (N × lam)) (x : N × lam → F2) :
    toMatrix (eb 0 P) * iot x = iot x * toMatrix P := by
  have hx : (eb 0 P).x = pr P.x 0 := by
    funext p
    simp [pr]
  have hz : ∀ a, (eb 0 P).z ⬝ᵥ pr a x = P.z ⬝ᵥ a := fun a => by
    simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, pr]
  ext q a
  rw [Matrix.mul_apply, Matrix.mul_apply, sum_eq_single (pr a x), sum_eq_single (a + P.x)]
  · rw [iot, of_apply, of_apply, ite_eq_left rfl, mul_one, Pauli.toMatrix_apply,
      Pauli.toMatrix_apply, ite_eq_left rfl, hz, hx, pr_add, add_zero, eb_phase, ite_mul,
      one_mul, zero_mul]
  · intro b _ hb
    rw [Pauli.toMatrix_apply, ite_eq_right hb, mul_zero]
  · exact fun h => absurd (mem_univ _) h
  · intro b _ hb
    rw [iot, of_apply, ite_eq_right hb, mul_zero]
  · exact fun h => absurd (mem_univ _) h

/-- A Pauli operator on the ancillas. -/
theorem anc_mul_iot (Q : Pauli (N × lam)) (x : N × lam → F2) :
    toMatrix (eb 1 Q) * iot x =
      (Complex.I ^ Q.phase.val * sgn (Q.z ⬝ᵥ x)) • iot (x + Q.x) := by
  have hx : (eb 1 Q).x = pr 0 Q.x := by
    funext p
    rcases p with ⟨⟨i, n⟩, j⟩
    fin_cases i <;> simp [pr]
  have hz : ∀ a, (eb 1 Q).z ⬝ᵥ pr a x = Q.z ⬝ᵥ x := fun a => by
    simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, pr]
  ext q a
  rw [Matrix.mul_apply, sum_eq_single (pr a x)]
  · rw [iot, of_apply, ite_eq_left rfl, mul_one, Matrix.smul_apply, iot, of_apply,
      Pauli.toMatrix_apply, hz, hx, pr_add, add_zero, eb_phase, smul_eq_mul, mul_ite,
      mul_one, mul_zero, ← Pauli.phaseChar_toPhase]
    rfl
  · intro b _ hb
    rw [iot, of_apply, ite_eq_right hb, mul_zero]
  · exact fun h => absurd (mem_univ _) h

/-- The operator `X` of the ancilla `n`. -/
def aX (n : N) : Pauli N := GenPauli.ofX (Pi.single n 1)

/-- The operator `Z` of the ancilla `n`. -/
def aZ (n : N) : Pauli N := GenPauli.ofZ (Pi.single n 1)

/-- The operator `Y = i X Z` of the ancilla `n`. -/
def aY (n : N) : Pauli N :=
  GenPauli.scalar 1 * (GenPauli.ofX (Pi.single n 1) * GenPauli.ofZ (Pi.single n 1))

/-- The operator `X` of an ancilla in a basis state. -/
theorem aX_mul_iot (n : N × lam) (x : N × lam → F2) : toMatrix (eb 1 (aX n)) * iot x =
    iot (x + Pi.single n 1) := by
  rw [anc_mul_iot]
  simp [aX]

/-- The operator `Z` of an ancilla in a basis state. -/
theorem aZ_mul_iot (n : N × lam) (x : N × lam → F2) : toMatrix (eb 1 (aZ n)) * iot x =
    sgn (x n) • iot x := by
  rw [anc_mul_iot]
  simp [aZ]

/-- The operator `Y` of an ancilla in a basis state. -/
theorem aY_mul_iot (n : N × lam) (x : N × lam → F2) : toMatrix (eb 1 (aY n)) * iot x =
    (Complex.I * sgn (x n)) • iot (x + Pi.single n 1) := by
  rw [anc_mul_iot]
  simp [aY, show (1 : ZMod 4).val = 1 from rfl]

/-- The square of `X`. -/
theorem aX_sq (n : N) : aX n * aX n = 1 := by
  rw [aX, ← GenPauli.ofX_add, ← Pi.single_add, show (1 + 1 : F2) = 0 from rfl, Pi.single_zero,
    GenPauli.ofX_zero]

/-- The square of `Z`. -/
theorem aZ_sq (n : N) : aZ n * aZ n = 1 := by
  rw [aZ, ← GenPauli.ofZ_add, ← Pi.single_add, show (1 + 1 : F2) = 0 from rfl, Pi.single_zero,
    GenPauli.ofZ_zero]

/-- The square of `Y`. -/
theorem aY_sq (n : N) : aY n * aY n = 1 := by
  refine GenPauli.ext ?_ ?_ ?_
  · funext m
    simp [aY, F2.add_self]
  · funext m
    simp [aY, F2.add_self]
  · have h : (1 : ZMod 4) + 1 + F2.toPhase 1 = 0 := by decide
    simpa [aY, dotProduct_single, add_assoc] using h

/-- **The three measurements and the correction** apply the rotation `1 + i P` to the data
(Gottesman, Section 13.3). -/
theorem rot_algebra {P : Pauli (N × lam)} (hP : P * P = 1) (n : N × lam) (b₀ b₁ b₂ : F2)
    (x : N × lam → F2) (L : Matrix (N × lam → F2) J ℂ) :
    toMatrix (eb 0 (pw P (b₀ + b₁ + b₂))) *
      ((1 + sgn b₂ • toMatrix (eb 1 (aX n))) *
        ((1 + sgn b₁ • toMatrix (eb 0 P * eb 1 (aY n))) *
          ((1 + sgn b₀ • toMatrix (eb 1 (aZ n))) * (iot x * L)))) ∈
      Submodule.span ℂ
        {K | ∃ y : N × lam → F2, K = iot y * ((1 + Complex.I • toMatrix P) * L)} := by
  classical
  set U := toMatrix P with hU
  set e : N × lam → F2 := Pi.single n 1 with he
  have hUU : U * U = 1 := by rw [hU, ← map_mul, hP, map_one]
  have hee : x + e + e = x := by
    rw [add_assoc, he, ← Pi.single_add, show (1 + 1 : F2) = 0 from rfl, Pi.single_zero, add_zero]
  have hs : ∀ b : F2, sgn b * sgn b = 1 := sgn_mul_self
  have hX : ∀ (y : N × lam → F2) (K : Matrix (N × lam → F2) J ℂ),
      toMatrix (eb 1 (aX n)) * (iot y * K) = iot (y + e) * K := fun y K => by
    rw [← Matrix.mul_assoc, aX_mul_iot]
  have hY : ∀ (y : N × lam → F2) (K : Matrix (N × lam → F2) J ℂ),
      toMatrix (eb 0 P * eb 1 (aY n)) * (iot y * K) =
        (Complex.I * sgn (y n)) • (iot (y + e) * (U * K)) := fun y K => by
    rw [map_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (iot y), aY_mul_iot, Matrix.smul_mul,
      Matrix.mul_smul, ← Matrix.mul_assoc, data_mul_iot, Matrix.mul_assoc]
  have hZ : toMatrix (eb 1 (aZ n)) * (iot x * L) = sgn (x n) • (iot x * L) := by
    rw [← Matrix.mul_assoc, aZ_mul_iot, Matrix.smul_mul]
  set s := sgn b₀ * sgn b₁ * sgn b₂ with hsd
  have h1 : (1 + sgn b₂ • toMatrix (eb 1 (aX n))) *
      ((1 + sgn b₁ • toMatrix (eb 0 P * eb 1 (aY n))) *
        ((1 + sgn b₀ • toMatrix (eb 1 (aZ n))) * (iot x * L))) =
      (1 + sgn b₀ * sgn (x n)) • (iot x * ((1 + (Complex.I * s) • U) * L) +
        sgn b₂ • (iot (x + e) * ((1 + (Complex.I * s) • U) * L))) := by
    by_cases hb : b₀ = x n
    · simp only [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul,
        hZ, hY, hX, hee, ← hb, smul_smul, smul_add]
      have h2 := hs b₀
      have h3 := hs b₂
      rw [hsd]
      generalize sgn b₀ = p₀ at h2 ⊢
      generalize sgn b₁ = p₁
      generalize sgn b₂ = p₂ at h3 ⊢
      match_scalars
      · ring
      · ring
      · linear_combination (-(1 + p₀ * p₀) * Complex.I * p₀ * p₁) * h3
      · ring
    · have h2 : sgn b₀ * sgn (x n) = -1 := by
        have h3 : b₀ + x n = 1 := (F2.eq_zero_or_eq_one _).resolve_left fun h =>
          hb (by rw [← add_zero b₀, ← F2.add_self (x n), ← add_assoc, h, zero_add])
        rw [← sgn_add, h3, PauliFrame.ECCircuit.sgn_one]
      rw [Matrix.add_mul 1 _ (iot x * L), Matrix.one_mul, Matrix.smul_mul, hZ, smul_smul, h2]
      simp
  have h4 : ∃ c : ℂ, toMatrix (pw P (b₀ + b₁ + b₂)) * (1 + (Complex.I * s) • U) =
      c • (1 + Complex.I • U) := by
    have h5 : s = sgn (b₀ + b₁ + b₂) := by rw [sgn_add, sgn_add]
    rw [h5, pw]
    rcases F2.eq_zero_or_eq_one (b₀ + b₁ + b₂) with h | h
    · exact ⟨1, by rw [h, ite_eq_right zero_ne_one, sgn_zero, map_one, Matrix.one_mul, mul_one,
        one_smul]⟩
    · refine ⟨-Complex.I, ?_⟩
      rw [h, ite_eq_left rfl, PauliFrame.ECCircuit.sgn_one, ← hU, Matrix.mul_add, Matrix.mul_one,
        Matrix.mul_smul, hUU, smul_add, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul,
        mul_neg, mul_one, add_comm]
  obtain ⟨c, hc⟩ := h4
  rw [h1, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_smul]
  have h6 : ∀ y : N × lam → F2, toMatrix (eb 0 (pw P (b₀ + b₁ + b₂))) *
      (iot y * ((1 + (Complex.I * s) • U) * L)) = c • (iot y * ((1 + Complex.I • U) * L)) := by
    intro y
    rw [← Matrix.mul_assoc, data_mul_iot, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ L, hc,
      Matrix.smul_mul, Matrix.mul_smul]
  rw [h6, h6]
  have h7 : ∀ y : N × lam → F2, iot y * ((1 + Complex.I • U) * L) ∈
      Submodule.span ℂ {K | ∃ y : N × lam → F2, K = iot y * ((1 + Complex.I • U) * L)} := fun y =>
    Submodule.subset_span ⟨y, rfl⟩
  exact Submodule.smul_mem _ _ (add_mem (Submodule.smul_mem _ _ (h7 _))
    (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (h7 _))))

end Algebra

section Program

variable {ι κ N lam Bc V J : Type} [Fintype ι] [DecidableEq ι] [Fintype N] [DecidableEq N]
  [Fintype lam] [DecidableEq lam] {S : StabCode ι} {Cl : Type} [DecidableEq Cl] (cl : ι → Cl)
  (F : S.Frame lam κ) (z₀ : F.toLogicalFrame.ZeroState)

/-- **The encoded data states `𝓛` with errors in at most `R` columns**, the ancilla blocks being in
encoded basis states. -/
noncomputable def DS (d : (Fin 2 × N) × ι ↪ V) (R : ℕ) (𝓛 : Set (Matrix (N × lam → F2) J ℂ)) :
    Submodule ℂ (Matrix (V → F2) J ℂ) :=
  ES cl F z₀ d R {K | ∃ x, ∃ L ∈ 𝓛, K = iot x * L}

/-- A product of Pauli operators on the data. -/
def up (Pl : List (Option Bc × Pauli (N × lam))) :
    List (Option Bc × Pauli ((Fin 2 × N) × lam)) :=
  Pl.map fun f => (f.1, eb 0 f.2)

omit [DecidableEq N] [DecidableEq lam] in
/-- The product on the data. -/
theorem enV_up (θ : Bc → F2) (Pl : List (Option Bc × Pauli (N × lam))) :
    enV θ (up Pl) = eb 0 (enV θ Pl) := by
  induction Pl with
  | nil => exact (map_one _).symm
  | cons f fs ih =>
    rw [up, List.map_cons, enV, ← up, ih, enV, map_mul]
    congr 1
    unfold pw
    split_ifs
    · rfl
    · exact (map_one _).symm

variable [Fintype κ] [DecidableEq κ] (w : ((Fin 2 × N) × ι) ⊕ ((Fin 2 × N) × ι) ⊕ Unit ↪ V) (t : ℕ)
  (x₀ : (Fin 2 × N) × ι) (n : N × lam) (Pl : List (Option Bc × Pauli (N × lam))) (l : ℕ)

/-- The measurement of one Pauli operator without condition. -/
def one (Bc : Type) {Λ : Type} (Q : Pauli Λ) : List (Option Bc × Pauli Λ) := [(none, Q)]

/-- The operator measured. -/
theorem enV_one {Λ : Type} [Fintype Λ] (θ : Bc → F2) (Q : Pauli Λ) :
    enV θ (one Bc Q) = Q := by
  rw [one, enV, enV, one_mul]
  exact ite_eq_left rfl

/-- The operators of the second measurement. -/
def mid : List (Option Bc × Pauli ((Fin 2 × N) × lam)) := (none, eb 1 (aY n)) :: up Pl

/-- The operator of the second measurement. -/
theorem enV_mid (θ : Bc → F2) : enV θ (mid n Pl) =
    eb 0 (enV θ Pl) * eb 1 (aY n) := by
  rw [mid, enV, enV_up]
  congr 1

/-- The number of the first location of the second measurement. -/
noncomputable def rl₁ : ℕ :=
  l + (lm F w t x₀ (one Bc (eb 1 (aZ n))) l).length

/-- The number of the first location of the third measurement. -/
noncomputable def rl₂ : ℕ :=
  rl₁ (Bc := Bc) F w t x₀ n l +
    (lm F w t x₀ (mid n Pl) (rl₁ (Bc := Bc) F w t x₀ n l)).length

/-- **The sum of the three outcomes of a rotation.** -/
noncomputable def rB (r : ℕ → F2) (θ : Bc → F2) : F2 :=
  lB F w t x₀ (one Bc (eb 1 (aZ n))) l (eb 1 (aZ n)) r +
    lB F w t x₀ (mid n Pl) (rl₁ (Bc := Bc) F w t x₀ n l) (enV θ (mid n Pl)) r +
      lB F w t x₀ (one Bc (eb 1 (aX n))) (rl₂ F w t x₀ n Pl l) (eb 1 (aX n)) r

/-- **The program of a rotation** `1 + i P` of the data (Gottesman, Section 13.3). -/
noncomputable def rot : List (MLoc V Bc) :=
  lm F w t x₀ (one Bc (eb 1 (aZ n))) l ++
    (lm F w t x₀ (mid n Pl) (rl₁ (Bc := Bc) F w t x₀ n l) ++
      (lm F w t x₀ (one Bc (eb 1 (aX n))) (rl₂ F w t x₀ n Pl l) ++
        pau (dW w) fun r θ => lop F (Fin 2 × N)
          (eb 0 (pw (enV θ Pl) (rB F w t x₀ n Pl l r θ)))))

variable {cl F z₀ w t x₀ n Pl l}

/-- The logical outcome is read from the locations of the measurement. -/
theorem lB_congr {Lc : List (Option Bc × Pauli ((Fin 2 × N) × lam))} {P : Pauli ((Fin 2 × N) × lam)}
    {r r' : ℕ → F2} (h : ∀ i, l ≤ i → i < l + (lm F w t x₀ Lc l).length → r i = r' i) :
    lB F w t x₀ Lc l P r = lB F w t x₀ Lc l P r' := by
  have h1 := jO_congr (w := w) (t := t) (x₀ := x₀) (en := lEn F Lc) (ks := lK (Fin 2 × N) κ) h
  unfold lB lS
  rw [h1]

variable [DecidableEq V] [Fintype V] {θ : Bc → F2} {s R : ℕ} {r r' : ℕ → F2}
  {M : Matrix (V → F2) (V → F2) ℂ} {T : Matrix (V → F2) J ℂ} {𝓛 : Set (Matrix (N × lam → F2) J ℂ)}
  {C₀ : Type} [DecidableEq C₀] {p : V → C₀}

/-- **A rotation of the logical data** with `s` faults adds at most `s` errors (Gottesman,
Section 13.3). -/
theorem rot_DS (hw : Spaced p (Prod.map id cl) w) (hF : F.IsMinCol cl)
    (hd : S.ColDistGE cl (2 * t + 1)) (hP : enV θ Pl * enV θ Pl = 1)
    (h : MRun p θ l (rot F w t x₀ n Pl l) s r r' M) (hR : R + s ≤ t)
    (hT : T ∈ DS cl F z₀ (dW w) R 𝓛) :
    M * T ∈ DS cl F z₀ (dW w) (R + s)
      ((fun L => (1 + Complex.I • toMatrix (enV θ Pl)) * L) '' 𝓛) := by
  obtain ⟨s₁, s₂, r₁, M₁, M₂, h1, k1, rfl, rfl⟩ := MRun.append_inv h
  obtain ⟨s₃, s₄, r₂, M₃, M₄, h2, k2, rfl, rfl⟩ := MRun.append_inv k1
  obtain ⟨s₅, s₆, r₃, M₅, M₆, h3, h4, rfl, rfl⟩ := MRun.append_inv k2
  change MRun p θ (rl₁ (Bc := Bc) F w t x₀ n l) _ s₃ r₁ r₂ M₃ at h2
  change MRun p θ (rl₂ F w t x₀ n Pl l) _ s₅ r₂ r₃ M₅ at h3
  have e1 := lm_ES (z₀ := z₀) hw hF hd (enV_one θ _)
    (by rw [← map_mul, aZ_sq, map_one]) h1 (by omega) hT
  have hsq : enV θ (mid n Pl) * enV θ (mid n Pl) = 1 := by
    have hc : Commute (eb 0 (enV θ Pl)) (eb 1 (aY n)) :=
      commute_eb _ _
    rw [enV_mid, hc.symm.mul_mul_mul_comm, ← map_mul, ← map_mul, hP, aY_sq, map_one, map_one,
      mul_one]
  have e2 := lm_ES (z₀ := z₀) hw hF hd rfl hsq h2 (by omega) e1
  have e3 := lm_ES (z₀ := z₀) hw hF hd (enV_one θ _)
    (by rw [← map_mul, aX_sq, map_one]) h3 (by omega) e2
  have e4 := pau_ES hw h4 e3
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  refine ES_mono (by omega) ?_ e4
  rintro _ ⟨_, ⟨_, ⟨_, ⟨_, ⟨x, L, hL, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  have c1 : lB F w t x₀ (one Bc (eb 1 (aZ n))) l (eb 1 (aZ n)) r₁ =
      lB F w t x₀ (one Bc (eb 1 (aZ n))) l (eb 1 (aZ n)) r₃ :=
    lB_congr fun i _ h' => ((MRun.agree h3 (.inl (h'.trans_le (Nat.le_add_right _ _)))).trans
      (MRun.agree h2 (.inl h'))).symm
  have c2 : lB F w t x₀ (mid n Pl) (rl₁ (Bc := Bc) F w t x₀ n l) (enV θ (mid n Pl)) r₂ =
      lB F w t x₀ (mid n Pl) (rl₁ (Bc := Bc) F w t x₀ n l) (enV θ (mid n Pl)) r₃ :=
    lB_congr fun i _ h' => (MRun.agree h3 (.inl h')).symm
  have key := rot_algebra hP n
    (lB F w t x₀ (one Bc (eb 1 (aZ n))) l (eb 1 (aZ n)) r₃)
    (lB F w t x₀ (mid n Pl) (rl₁ (Bc := Bc) F w t x₀ n l) (enV θ (mid n Pl)) r₃)
    (lB F w t x₀ (one Bc (eb 1 (aX n))) (rl₂ F w t x₀ n Pl l) (eb 1 (aX n)) r₃) x L
  rw [← enV_mid] at key
  refine Submodule.span_mono ?_ (?_ : _ ∈ Submodule.span ℂ {K | ∃ y : N × lam → F2,
    K = iot y * ((1 + Complex.I • toMatrix (enV θ Pl)) * L)})
  · rintro _ ⟨y, rfl⟩
    exact ⟨y, _, ⟨L, hL, rfl⟩, rfl⟩
  · change toMatrix (eb 0 (pw (enV θ Pl) (rB F w t x₀ n Pl l r₃ θ))) *
      ((1 + _ • _) * ((1 + _ • _) * ((1 + _ • _) * (iot x * L)))) ∈ _
    rw [c1, c2]
    exact key

end Program

end StabKit

end HilbertMB
