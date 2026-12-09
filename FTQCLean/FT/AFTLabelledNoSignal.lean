/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AFTLabelled

/-!
# No-signalling for labelled stabilizer circuits

Zhou et al., arXiv:2406.17653v2, SI Theorem 10 with feed-forward, needs that the Born-rule law
of the outcomes measured on some qubits does not depend on gates applied to other qubits. Here
this is proved for the fault-free labelled circuits `AFT.LOp` in the Heisenberg picture.

The **effect** `AFT.LOp.eff ops Φ` of a circuit for an operator-valued function `Φ` of the
labelled record is `∑_v K_vᴴ Φ(push v) K_v`, `K_v` the operator of the branch `v` of the
fault-free circuit (`AFT.LOp.sum_branchOp`); it is computed backwards through the circuit,
conjugating by every gate and summing over the two outcomes of every measurement. The expectation
of a function of the record under the Born-rule law is `⟨ψ, eff ops G ψ⟩`
(`AFT.LOp.sum_probR_mul`).

Let `A` be a set of qubits. A circuit is **split by `A`** when every gate fixes the Pauli
operators supported on `A`, and every measurement is either supported on `A` or supported off `A`
with a label outside a set `Λ`. If the function `Φ` reads only the labels in `Λ` and its values
commute with the gates and with the Pauli operators off `A`, the effect of the circuit is the
effect of its measurements supported on `A` alone (`AFT.LOp.eff_eq_eff_qpart`): the gates and
the measurements off `A` do not change the law of what is read on `A`.

## Main results

* `AFT.LOp.eff_append`: the effect of a concatenation.
* `AFT.LOp.sum_branchOp`, `AFT.LOp.sum_probR_mul`: the effect is the Born-rule expectation.
* `AFT.LOp.eff_eq_eff_qpart`: **no-signalling** for circuits split by a set of qubits.
-/

open Matrix Pauli

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace AFT

namespace LOp

variable {ι Mech Lbl : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq Lbl]

/-- **The effect of a fault-free labelled circuit** (Heisenberg picture, Zhou et al.,
arXiv:2406.17653v2, SI §B, Born rule): for an operator-valued function `Φ` of the labelled record,
the operator `∑_v K_vᴴ Φ(push v) K_v`, computed backwards through the circuit. Fault locations
are skipped. -/
noncomputable def eff : List (LOp ι Mech Lbl) → ((Lbl → F2) → Matrix (ι → F2) (ι → F2) ℂ) →
    Matrix (ι → F2) (ι → F2) ℂ
  | [], Φ => Φ 0
  | gate g :: ops, Φ => g.toMatrixᴴ * eff ops Φ * g.toMatrix
  | meas ℓ P :: ops, Φ => ∑ b : F2,
      (measProj P b)ᴴ * eff ops (fun f => Φ (Pi.single ℓ b + f)) * measProj P b
  | fault _ _ :: ops, Φ => eff ops Φ

/-- The effect of a concatenation: the effect of the second part, as a function of the record of
the first, is read by the first part. (2406.17653 SI §B) -/
theorem eff_append (A B : List (LOp ι Mech Lbl))
    (Φ : (Lbl → F2) → Matrix (ι → F2) (ι → F2) ℂ) :
    eff (A ++ B) Φ = eff A fun f => eff B fun f' => Φ (f + f') := by
  induction A generalizing Φ with
  | nil => simp only [List.nil_append, eff, zero_add]
  | cons op A ih =>
    cases op with
    | gate g => simp only [List.cons_append, eff, ih]
    | meas ℓ P => simp only [List.cons_append, eff, ih, add_assoc]
    | fault μ E => simp only [List.cons_append, eff, ih]

/-- The branch operator of the fault-free circuit `ops` with the outcomes `v`. -/
noncomputable abbrev branch (ops : List (LOp ι Mech Lbl)) (v : Fin (FOp.nMeas (circ ops)) → F2) :
    Matrix (ι → F2) (ι → F2) ℂ :=
  StabCircuit.branchOp (FOp.toStab 0 (circ ops)) (List.ofFn v)

/-- The labelled record of a measurement followed by a circuit. -/
theorem push_cons_meas (ℓ : Lbl) (P : Pauli ι) (ops : List (LOp ι Mech Lbl)) (b : F2)
    (w : Fin (FOp.nMeas (circ ops)) → F2) :
    push (meas ℓ P :: ops) (Fin.cons b w : Fin (FOp.nMeas (circ ops) + 1) → F2) =
      Pi.single ℓ b + push ops w := by
  simp only [push, Fin.cons_zero, Fin.tail_cons]

/-- The branch operator of a measurement followed by a circuit. -/
theorem branch_cons_meas (ℓ : Lbl) (P : Pauli ι) (ops : List (LOp ι Mech Lbl)) (b : F2)
    (w : Fin (FOp.nMeas (circ ops)) → F2) :
    StabCircuit.branchOp (FOp.toStab 0 (circ (meas ℓ P :: ops)))
      (List.ofFn (n := FOp.nMeas (circ (meas ℓ P :: ops)))
        (Fin.cons b w : Fin (FOp.nMeas (circ ops) + 1) → F2)) =
      StabCircuit.branchOp (FOp.toStab 0 (circ ops)) (List.ofFn w) * measProj P b := by
  change StabCircuit.branchOp (StabCircuit.measure P fun _ => FOp.toStab 0 (circ ops))
    (List.ofFn (n := FOp.nMeas (circ ops) + 1) (Fin.cons b w)) = _
  rw [List.ofFn_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rfl

theorem sum_fun_succ {n : ℕ} {M : Type*} [AddCommMonoid M] (F : (Fin (n + 1) → F2) → M) :
    ∑ v, F v = ∑ b : F2, ∑ w : Fin n → F2, F (Fin.cons b w) := by
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => F2).sum_comp, Fintype.sum_prod_type]
  rfl

/-- **The effect is the sum over the branches** (2406.17653 SI §B, Born rule):
`eff ops Φ = ∑_v K_vᴴ Φ(push v) K_v`. -/
theorem sum_branchOp (ops : List (LOp ι Mech Lbl))
    (Φ : (Lbl → F2) → Matrix (ι → F2) (ι → F2) ℂ) :
    ∑ v, (branch ops v)ᴴ * Φ (push ops v) * branch ops v = eff ops Φ := by
  induction ops generalizing Φ with
  | nil =>
    have h0 : ∀ v : Fin (FOp.nMeas (circ ([] : List (LOp ι Mech Lbl)))) → F2, List.ofFn v = [] :=
      fun v => List.eq_nil_of_length_eq_zero (by rw [List.length_ofFn]; rfl)
    refine (Fintype.sum_unique (ι := Fin 0 → F2) _).trans ?_
    simp only [branch]
    erw [h0 default]
    simp [eff, push, FOp.toStab, StabCircuit.branchOp]
  | cons op ops ih =>
    cases op with
    | gate g =>
      change ∑ v, (branch ops v * g.toMatrix)ᴴ * Φ (push ops v) * (branch ops v * g.toMatrix) =
        g.toMatrixᴴ * eff ops Φ * g.toMatrix
      rw [← ih Φ, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    | fault μ E =>
      have h : FOp.toStab (0 : Mech → F2) (circ (fault μ E :: ops)) =
          FOp.toStab 0 (circ ops) := by
        simp [circ, erase, FOp.toStab]
      change ∑ v : Fin (FOp.nMeas (circ ops)) → F2,
        (StabCircuit.branchOp (FOp.toStab 0 (circ (fault μ E :: ops))) (List.ofFn v))ᴴ *
          Φ (push ops v) *
          StabCircuit.branchOp (FOp.toStab 0 (circ (fault μ E :: ops))) (List.ofFn v) =
        eff ops Φ
      rw [h]
      exact ih Φ
    | meas ℓ P =>
      refine (sum_fun_succ (n := FOp.nMeas (circ ops)) _).trans ?_
      simp only [branch_cons_meas, push_cons_meas]
      simp only [eff]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← ih, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [conjTranspose_mul, Matrix.mul_assoc]

/-- The Born-rule probability of a branch as an expectation of `K_vᴴ K_v`. -/
theorem star_mulVec_dotProduct (K : Matrix (ι → F2) (ι → F2) ℂ) (ψ : (ι → F2) → ℂ) :
    star (K *ᵥ ψ) ⬝ᵥ (K *ᵥ ψ) = star ψ ⬝ᵥ ((Kᴴ * K) *ᵥ ψ) := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]

/-- **The Born-rule expectation is the effect** (2406.17653 SI §B, Born rule): the expectation
of a function `G` of the labelled record of the fault-free circuit, started in a stabilizer state
`S`, is `⟨ψ, eff ops G ψ⟩` for any normalized state `ψ` of `S`. -/
theorem sum_probR_mul (ops : List (LOp ι Mech Lbl)) (hC : FOp.MeasHerm (circ ops))
    {S : Subgroup (Pauli ι)} (hS : FOp.IsStabState S) {ψ : (ι → F2) → ℂ}
    (hψ : ψ ∈ fixedSpace (S : Set (Pauli ι))) (hn : star ψ ⬝ᵥ ψ = 1) (G : (Lbl → F2) → ℝ) :
    ((∑ v, FOp.probR 0 (circ ops) S v * G (push ops v) : ℝ) : ℂ) =
      star ψ ⬝ᵥ (eff ops (fun f => (G f : ℂ) • (1 : Matrix (ι → F2) (ι → F2) ℂ)) *ᵥ ψ) := by
  rw [← sum_branchOp, sum_mulVec, dotProduct_sum]
  push_cast
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← FOp.born_eq_probR 0 (circ ops) hC hS hψ hn v, star_mulVec_dotProduct, Matrix.mul_smul,
    Matrix.mul_one, Matrix.smul_mul, smul_mulVec, dotProduct_smul, smul_eq_mul, mul_comm]

/-- Two circuits with the same effect of `G` give `G` the same Born-rule expectation. -/
theorem sum_probR_mul_eq (ops ops' : List (LOp ι Mech Lbl)) (hC : FOp.MeasHerm (circ ops))
    (hC' : FOp.MeasHerm (circ ops')) {S : Subgroup (Pauli ι)} (hS : FOp.IsStabState S)
    {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ fixedSpace (S : Set (Pauli ι))) (hn : star ψ ⬝ᵥ ψ = 1)
    (G : (Lbl → F2) → ℝ)
    (h : eff ops (fun f => (G f : ℂ) • (1 : Matrix (ι → F2) (ι → F2) ℂ)) =
      eff ops' fun f => (G f : ℂ) • (1 : Matrix (ι → F2) (ι → F2) ℂ)) :
    ∑ v, FOp.probR 0 (circ ops) S v * G (push ops v) =
      ∑ v, FOp.probR 0 (circ ops') S v * G (push ops' v) := by
  apply Complex.ofReal_injective
  rw [sum_probR_mul ops hC hS hψ hn, sum_probR_mul ops' hC' hS hψ hn, h]

/-- The computational-basis state `|0…0⟩` is a normalized state of `zeroStab`. -/
theorem single_zero_mem_fixedSpace :
    (Pi.single 0 1 : (ι → F2) → ℂ) ∈ fixedSpace ((zeroStab ι : Subgroup (Pauli ι)) : Set _) ∧
      star (Pi.single 0 1 : (ι → F2) → ℂ) ⬝ᵥ Pi.single 0 1 = 1 := by
  refine ⟨fun P hP => ?_, by simp⟩
  obtain ⟨z, rfl⟩ := hP
  change toMatrix (GenPauli.ofZ (Multiplicative.toAdd z)) *ᵥ _ = _
  funext t
  simp only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, toMatrix_apply]
  simp [show (0 : ZMod 4).val = 0 from rfl]

/-! ### Circuits split by a set of qubits -/

/-- The Pauli operator `R` is supported on the qubits `A`. -/
def SuppIn (A : ι → Prop) (R : Pauli ι) : Prop :=
  ∀ i, ¬ A i → R.x i = 0 ∧ R.z i = 0

/-- **An operation split by the qubits `A`** (2406.17653 SI Theorem 10, feed-forward): a gate
fixing every Pauli operator supported on `A`; a Hermitian measurement supported on `A`, or
supported off `A` with a label outside `Λ`; or a fault location. -/
def GoodOp (A : ι → Prop) (Λ : Set Lbl) : LOp ι Mech Lbl → Prop
  | gate g => ∀ R : Pauli ι, SuppIn A R → g.toPauliAut R = R
  | meas ℓ P => P.IsHermitian ∧ (SuppIn A P ∨ (ℓ ∉ Λ ∧ SuppIn (fun i => ¬ A i) P))
  | fault _ _ => True

open Classical in
/-- The measurements of a circuit supported on the qubits `A`, in order. -/
noncomputable def qpart (A : ι → Prop) : List (LOp ι Mech Lbl) → List (LOp ι Mech Lbl)
  | [] => []
  | gate _ :: ops => qpart A ops
  | meas ℓ P :: ops => if SuppIn A P then meas ℓ P :: qpart A ops else qpart A ops
  | fault _ _ :: ops => qpart A ops

theorem qpart_append (A : ι → Prop) (X Y : List (LOp ι Mech Lbl)) :
    qpart A (X ++ Y) = qpart A X ++ qpart A Y := by
  induction X with
  | nil => rfl
  | cons op X ih =>
    cases op with
    | gate g => exact ih
    | fault μ E => exact ih
    | meas ℓ P =>
      simp only [List.cons_append, qpart]
      split_ifs <;> simp [ih]

/-- A matrix commuting with every gate that fixes the Pauli operators supported on `A` and with
every Pauli operator supported off `A`: an operator on the qubits `A`. -/
def Cm (A : ι → Prop) (M : Matrix (ι → F2) (ι → F2) ℂ) : Prop :=
  (∀ g : CliffordGate ι, (∀ R : Pauli ι, SuppIn A R → g.toPauliAut R = R) →
    Commute M g.toMatrix) ∧
  ∀ R : Pauli ι, SuppIn (fun i => ¬ A i) R → Commute M (toMatrix R)

theorem cm_smul_one (A : ι → Prop) (c : ℂ) : Cm A (c • (1 : Matrix (ι → F2) (ι → F2) ℂ)) :=
  ⟨fun _ _ => (Commute.one_left _).smul_left c, fun _ _ => (Commute.one_left _).smul_left c⟩

theorem Cm.mul {A : ι → Prop} {M N : Matrix (ι → F2) (ι → F2) ℂ} (hM : Cm A M) (hN : Cm A N) :
    Cm A (M * N) :=
  ⟨fun g hg => (hM.1 g hg).mul_left (hN.1 g hg), fun R hR => (hM.2 R hR).mul_left (hN.2 R hR)⟩

theorem Cm.sum {A : ι → Prop} {M : F2 → Matrix (ι → F2) (ι → F2) ℂ} (hM : ∀ b, Cm A (M b)) :
    Cm A (∑ b, M b) :=
  ⟨fun g hg => Commute.sum_left _ _ _ fun b _ => (hM b).1 g hg,
    fun R hR => Commute.sum_left _ _ _ fun b _ => (hM b).2 R hR⟩

/-- Pauli operators with disjoint supports commute. -/
theorem commute_toMatrix_of_suppIn {A : ι → Prop} {P R : Pauli ι} (hP : SuppIn A P)
    (hR : SuppIn (fun i => ¬ A i) R) : Commute (toMatrix P) (toMatrix R) := by
  refine toMatrix_mul_eq_iff.2 ?_
  have h0 : ∀ i, P.z i * R.x i = 0 ∧ P.x i * R.z i = 0 := fun i => by
    by_cases hi : A i
    · obtain ⟨h1, h2⟩ := hR i (not_not.2 hi)
      simp [h1, h2]
    · obtain ⟨h1, h2⟩ := hP i hi
      simp [h1, h2]
  rw [Symp.form_apply]
  simp only [GenPauli.x_toSymp, GenPauli.z_toSymp, dotProduct, fun i => (h0 i).1,
    fun i => (h0 i).2, Finset.sum_const_zero, sub_zero]

theorem suppIn_signed {A : ι → Prop} {P : Pauli ι} (hP : SuppIn A P) (b : F2) :
    SuppIn A (signed b P) :=
  hP

theorem commute_measProj {M : Matrix (ι → F2) (ι → F2) ℂ} {P : Pauli ι} {b : F2}
    (h : Commute M (toMatrix (signed b P))) : Commute M (measProj P b) :=
  ((Commute.one_right M).add_right h).smul_right _

/-- A gate fixing `R` commutes with its matrix. -/
theorem commute_toMatrix_gate {g : CliffordGate ι} {R : Pauli ι} (h : g.toPauliAut R = R) :
    Commute (toMatrix R) g.toMatrix := by
  have := g.toMatrix_mul_toMatrix R
  rw [← CliffordGate.toPauliAut_apply, h] at this
  exact this.symm

theorem cm_measProj {A : ι → Prop} {P : Pauli ι} (hP : SuppIn A P) (b : F2) :
    Cm A (measProj P b) := by
  refine ⟨fun g hg => ?_, fun R hR => ?_⟩
  · exact (commute_measProj (commute_toMatrix_gate (hg _ (suppIn_signed hP b))).symm).symm
  · exact (commute_measProj
      (commute_toMatrix_of_suppIn (suppIn_signed hP b) hR).symm).symm

theorem signed_mul_self {P : Pauli ι} (hP : P.IsHermitian) (b : F2) :
    signed b P * signed b P = 1 := by
  have h : (signed b P).IsHermitian := by
    rw [isHermitian_iff_phase] at hP ⊢
    change P.phase + F2.toPhase b + (P.phase + F2.toPhase b) = F2.toPhase (P.z ⬝ᵥ P.x)
    rw [← hP]
    have : F2.toPhase b + F2.toPhase b = 0 := by
      rcases F2.eq_zero_or_eq_one b with rfl | rfl <;> decide
    linear_combination this
  exact GenPauli.isHermitian_iff_mul_self.1 h

theorem conjTranspose_measProj {P : Pauli ι} (hP : P.IsHermitian) (b : F2) :
    (measProj P b)ᴴ = measProj P b := by
  have hhalf : star (1 / 2 : ℂ) = 1 / 2 := by norm_num
  rw [measProj, conjTranspose_smul, hhalf, conjTranspose_add, conjTranspose_one,
    conjTranspose_toMatrix, inv_eq_of_mul_eq_one_right (signed_mul_self hP b)]

theorem measProj_mul_self {P : Pauli ι} (hP : P.IsHermitian) (b : F2) :
    measProj P b * measProj P b = measProj P b := by
  have hT : toMatrix (signed b P) * toMatrix (signed b P) = 1 := by
    rw [← map_mul, signed_mul_self hP b, map_one]
  have e : (1 + toMatrix (signed b P)) * (1 + toMatrix (signed b P)) =
      (2 : ℂ) • (1 + toMatrix (signed b P)) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, hT, two_smul]
    abel
  rw [measProj, Matrix.smul_mul, Matrix.mul_smul, e, smul_smul, smul_smul]
  congr 1
  norm_num

theorem sum_measProj (P : Pauli ι) : ∑ b : F2, measProj P b = 1 := by
  rw [F2.sum_univ_two, measProj, measProj, signed_zero, signed_one, toMatrix_neg, ← smul_add]
  rw [show (1 : Matrix (ι → F2) (ι → F2) ℂ) + toMatrix P + (1 + -toMatrix P) =
    (2 : ℂ) • 1 by rw [two_smul]; abel, smul_smul]
  norm_num

/-- **The effect of the measurements on `A` is an operator on `A`.** -/
theorem cm_eff_qpart (A : ι → Prop) (Λ : Set Lbl) (ops : List (LOp ι Mech Lbl))
    (hG : ∀ op ∈ ops, GoodOp A Λ op) (Φ : (Lbl → F2) → Matrix (ι → F2) (ι → F2) ℂ)
    (hΦ : ∀ f, Cm A (Φ f)) : Cm A (eff (qpart A ops) Φ) := by
  induction ops generalizing Φ with
  | nil => exact hΦ 0
  | cons op ops ih =>
    have hG' := fun op' h => hG op' (List.mem_cons_of_mem _ h)
    cases op with
    | gate g => exact ih hG' Φ hΦ
    | fault μ E => exact ih hG' Φ hΦ
    | meas ℓ P =>
      simp only [qpart]
      split_ifs with hP
      · have hH : P.IsHermitian := (hG _ List.mem_cons_self).1
        refine Cm.sum fun b => ?_
        rw [conjTranspose_measProj hH]
        exact ((cm_measProj hP b).mul (ih hG' _ fun f => hΦ _)).mul (cm_measProj hP b)
      · exact ih hG' Φ hΦ

/-- **No-signalling for circuits split by a set of qubits** (Zhou et al., arXiv:2406.17653v2,
SI Theorem 10 with feed-forward): if every operation of `ops` is split by the qubits `A`
(`GoodOp`), and `Φ` reads only the labels in `Λ` and takes values that are operators on `A`, the
effect of `ops` is the effect of its measurements supported on `A`. Gates fixing the operators
on `A` and measurements off `A`, whose outcomes are not read, do not change it. -/
theorem eff_eq_eff_qpart (A : ι → Prop) (Λ : Set Lbl) (ops : List (LOp ι Mech Lbl))
    (hG : ∀ op ∈ ops, GoodOp A Λ op) (Φ : (Lbl → F2) → Matrix (ι → F2) (ι → F2) ℂ)
    (hΦ : ∀ f, Cm A (Φ f)) (hinv : ∀ f f', (∀ ℓ ∈ Λ, f ℓ = f' ℓ) → Φ f = Φ f') :
    eff ops Φ = eff (qpart A ops) Φ := by
  induction ops generalizing Φ with
  | nil => rfl
  | cons op ops ih =>
    have hG' := fun op' h => hG op' (List.mem_cons_of_mem _ h)
    have hop := hG _ List.mem_cons_self
    cases op with
    | fault μ E => exact ih hG' Φ hΦ hinv
    | gate g =>
      change g.toMatrixᴴ * eff ops Φ * g.toMatrix = eff (qpart A ops) Φ
      have hunit : g.toMatrixᴴ * g.toMatrix = 1 :=
        Unitary.star_mul_self_of_mem g.toMatrix_mem_unitaryGroup
      rw [ih hG' Φ hΦ hinv, Matrix.mul_assoc, ((cm_eff_qpart A Λ ops hG' Φ hΦ).1 g hop).eq,
        ← Matrix.mul_assoc, hunit, Matrix.one_mul]
    | meas ℓ P =>
      obtain ⟨hH, hP⟩ := hop
      by_cases hA : SuppIn A P
      · have hq : qpart A (meas ℓ P :: ops) = meas ℓ P :: qpart A ops := by
          simp [qpart, hA]
        rw [hq]
        change ∑ b : F2, _ = ∑ b : F2, _
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [ih hG' _ (fun f => hΦ _) fun f f' h => hinv _ _ fun ℓ' hℓ' => by
          simp only [Pi.add_apply, h ℓ' hℓ']]
      · obtain ⟨hℓ, hP⟩ := hP.resolve_left hA
        have hq : qpart A (meas ℓ P :: ops) = qpart A ops := by simp [qpart, hA]
        rw [hq]
        have hsh : ∀ b : F2, (fun f => Φ (Pi.single ℓ b + f)) = Φ := fun b => funext fun f =>
          hinv _ _ fun ℓ' hℓ' => by
            have : ℓ' ≠ ℓ := fun e => hℓ (e ▸ hℓ')
            rw [Pi.add_apply, Pi.single_eq_of_ne this, zero_add]
        simp only [eff]
        simp only [hsh, ih hG' Φ hΦ hinv]
        have hE := (cm_eff_qpart A Λ ops hG' Φ hΦ).2
        have hb : ∀ b : F2, (measProj P b)ᴴ * eff (qpart A ops) Φ * measProj P b =
            eff (qpart A ops) Φ * measProj P b := fun b => by
          have hc := commute_measProj (hE _ (suppIn_signed hP b))
          rw [conjTranspose_measProj hH, Matrix.mul_assoc, hc.eq, ← Matrix.mul_assoc,
            measProj_mul_self hH, ← hc.eq]
        simp only [hb]
        rw [← Finset.mul_sum, sum_measProj, Matrix.mul_one]

end LOp

end AFT
