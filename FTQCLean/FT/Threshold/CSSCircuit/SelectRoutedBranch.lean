/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.CSSCircuit.SelectRouted
import FTQCLean.FT.Threshold.AGP.Grid.KitLaw

/-!
# The branches of the circuit with classical control of a circuit with selected attempts

The circuit with classical control `CSSTower.SelectCircuit.routedCM` of a circuit with selected
attempts `D`, with a pattern of Pauli faults (`CSSTower.SelectCircuit.pauliRouted`), is a mixture
of branches, one for every assignment `ω` of outcome bits to the locations: the branch applies the
Kraus operators of the locations with these outcomes and faults, every switch exchanging the
qubits chosen on the records of the branch so far (`CSSTower.SelectCircuit.rkprod`). This file
proves that the state of the circuit after `t` locations, for every record, is the mixture of the
branches with that record (`CSSTower.SelectCircuit.smul_routedSt`), so that the outcome
distribution is the total Born probability of the branches read out as each outcome
(`CSSTower.SelectCircuit.out_pauliRouted_eq`).

## Main definitions

* `CSSTower.SelectCircuit.rkprod`: the Kraus operator of a branch.
* `CSSTower.SelectCircuit.routedProb`: the Born probability of a branch.

## Main statements

* `CSSTower.SelectCircuit.smul_routedSt`: the state as a mixture of branches.
* `CSSTower.SelectCircuit.out_pauliRouted_eq`: **the outcome distribution as a sum of Born
  probabilities of branches.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1, 10.2, 14.1.
-/

open Finset Matrix
open scoped Kronecker

namespace CSSTower

open BitTower HilbertStrip HilbertMB HilbertMB.Kit MInj

/-- **A location of the circuit with classical control acts on a branch as its Kraus operators**,
summed over its outcomes with the record `m` after it: the Pauli operator of the fault after the
ideal Kraus operators and the exchange `U` of the switch. -/
theorem sum_location_routed {Q L R Y : Type} [Fintype Q] [DecidableEq Q] [Fintype L]
    [DecidableEq L]
    [Fintype R] [DecidableEq R] [Fintype Y] (β : Bool) (op : Op Q) (f : Fault) (l : L)
    (r m : L → Bool) (U : Matrix (Q → F2) (Q → F2) ℂ) (A : Matrix (Q → F2) Y ℂ)
    (S : Matrix Y Y ℂ) :
    (∑ k, if updOf β l false op ((shOf β false op).vis (flipO β (flipOf β f) false op k)) r = m then
      ((pmat (toF (faultX op f)) (toF (faultZ op f)) *
          (baseKraus β op ((shOf β false op).bit k) * U)) ⊗ₖ (1 : Matrix R R ℂ)) *
        ((A * S * Aᴴ) ⊗ₖ (1 : Matrix R R ℂ)) *
        ((pmat (toF (faultX op f)) (toF (faultZ op f)) *
          (baseKraus β op ((shOf β false op).bit k) * U)) ⊗ₖ (1 : Matrix R R ℂ))ᴴ else 0) =
      ∑ b, if qupd l op (b + flipOf β f) r = m then
        (kraus β op f b * U * A * S * (kraus β op f b * U * A)ᴴ) ⊗ₖ (1 : Matrix R R ℂ)
      else 0 := by
  rw [← sum_outcomes β false op _ fun h => ?_]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [updOf_flipO]
    refine ite_congr rfl (fun _ => ?_) fun _ => rfl
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.mul_one, Matrix.mul_one]
    congr 1
    rw [show kraus β op f ((shOf β false op).bit k) =
      pmat (toF (faultX op f)) (toF (faultZ op f)) * baseKraus β op ((shOf β false op).bit k)
      from rfl]
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  · have hb : baseKraus β op true = 0 := by
      cases op with
      | prep q => exact absurd rfl (h q).1
      | meas q => exact absurd rfl (h q).2
      | cnot a c h => rfl
      | wait q => rfl
    have h1 : kraus β op f true = 0 := by rw [kraus, hb, Matrix.mul_zero]
    simp [h1]

namespace SelectCircuit

variable {Out : Type} (D : SelectCircuit Out)

/-! ### The branches -/

/-- One location of the circuit with classical control in the branch `ω`, acting on the Kraus
operator of the branch so far and on the record so far. -/
noncomputable def rstep (F : D.L → Fault) (ω : D.L → Bool)
    (Mr : Matrix (D.Q → F2) (D.Q → F2) ℂ × (D.L → Bool)) (x : D.L × Op D.Q) :
    Matrix (D.Q → F2) (D.Q → F2) ℂ × (D.L → Bool) :=
  (kraus (D.basis x.1) x.2 (F x.1) (ω x.1) * D.switchOp (D.choicesOn Mr.2) x.1 * Mr.1,
    qupd x.1 x.2 (ω x.1 + flipOf (D.basis x.1) (F x.1)) Mr.2)

/-- **The Kraus operator of the branch `ω`** of the locations `P` of the circuit with classical
control, with the Pauli faults `F`: the product of the Kraus operators of the locations, the first
on the right, every switch exchanging the qubits chosen on the records of the branch so far. -/
noncomputable def rkprod (F : D.L → Fault) (P : List (D.L × Op D.Q)) (ω : D.L → Bool) :
    Matrix (D.Q → F2) (D.Q → F2) ℂ :=
  (P.foldl (D.rstep F ω) (1, 0)).1

theorem foldl_rstep_snd (F : D.L → Fault) (ω : D.L → Bool) (P : List (D.L × Op D.Q))
    (M : Matrix (D.Q → F2) (D.Q → F2) ℂ) (r : D.L → Bool) :
    (P.foldl (D.rstep F ω) (M, r)).2 =
      P.foldl (fun r x => qupd x.1 x.2 (ω x.1 + flipOf (D.basis x.1) (F x.1)) r) r := by
  induction P generalizing M r with
  | nil => rfl
  | cons x P ih => exact ih _ _

/-- The records of the branch after the locations `P`. -/
theorem foldl_rstep_snd_zero (F : D.L → Fault) (ω : D.L → Bool) (P : List (D.L × Op D.Q)) :
    (P.foldl (D.rstep F ω) (1, 0)).2 = qrec D.basis F P ω :=
  D.foldl_rstep_snd F ω P 1 0

theorem rkprod_snoc (F : D.L → Fault) (P : List (D.L × Op D.Q)) (x : D.L × Op D.Q)
    (ω : D.L → Bool) :
    D.rkprod F (P ++ [x]) ω = kraus (D.basis x.1) x.2 (F x.1) (ω x.1) *
      D.switchOp (D.choicesOn (qrec D.basis F P ω)) x.1 * D.rkprod F P ω := by
  unfold rkprod
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ← D.foldl_rstep_snd_zero]
  rfl

theorem rkprod_update (F : D.L → Fault) {P : List (D.L × Op D.Q)} {l : D.L}
    (hl : l ∉ P.map Prod.fst) (ω : D.L → Bool) (c : Bool) :
    D.rkprod F P (Function.update ω l c) = D.rkprod F P ω := by
  unfold rkprod
  exact congrArg Prod.fst (foldl_congr_mem (f := D.rstep F (Function.update ω l c))
    (f' := D.rstep F ω) (fun x hx Mr => by
      simp only [rstep, Function.update_of_ne (ne_of_not_mem_fst hl hx)]) _)

/-- **The Born probability of the branch `ω`** of the circuit with classical control on the
initial state `|0…0⟩`. -/
noncomputable def routedProb (F : D.L → Fault) (ω : D.L → Bool) : ℝ :=
  ∑ u, Complex.normSq (D.rkprod F D.prog ω u 0)

/-! ### The state as a mixture of branches -/

variable {D} {h2 : 2 ≤ D.prog.length} {F : D.L → Fault}

variable (h2 F) in
/-- The state of the circuit with classical control with the Pauli faults `F` after `t`
locations, for every record. -/
noncomputable def routedSt (t : ℕ) :
    (D.L → Bool) → Matrix ((D.Q → F2) × Unit) ((D.Q → F2) × Unit) ℂ :=
  (D.pauliRouted h2 F).toRealization.state t

theorem routedSt_zero (m : D.L → Bool) : routedSt h2 F 0 m =
    if m = 0 then vecMulVec (Pi.single 0 1) (star (Pi.single 0 1)) ⊗ₖ 1 else 0 := by
  have h : routedSt h2 F 0 = Function.update (fun _ : D.L → Bool => 0) (0 : D.L → Bool)
      (vecMulVec (Pi.single 0 1) (star (Pi.single 0 1)) ⊗ₖ 1) :=
    CKFam.step_one (M := D.L → Bool) (Function.update _ _ _)
  rw [h, Function.update_apply]

variable (h2 F) in
/-- The location `t` with its Pauli fault as an instrument, with the records as the classical
memory. -/
noncomputable def routedLoc {t : ℕ} (ht : t < D.prog.length) :
    CKFam ((D.Q → F2) × Unit) (D.L → Bool) :=
  ⟨fun m => ⟨(shOf (D.basis D.prog[t].1) false D.prog[t].2).O, fun k =>
      (D.faultPmat D.prog[t].2 (F D.prog[t].1) * (baseKraus (D.basis D.prog[t].1) D.prog[t].2
        ((shOf (D.basis D.prog[t].1) false D.prog[t].2).bit k) *
        D.switchOp (D.choicesOn m) D.prog[t].1)) ⊗ₖ (1 : Matrix Unit Unit ℂ)⟩,
    fun m k => updOf (D.basis D.prog[t].1) D.prog[t].1 false D.prog[t].2
      ((shOf (D.basis D.prog[t].1) false D.prog[t].2).vis
        (flipO (D.basis D.prog[t].1) (flipOf (D.basis D.prog[t].1) (F D.prog[t].1)) false
          D.prog[t].2 k)) m⟩

theorem routedSt_succ {t : ℕ} (ht : t < D.prog.length) :
    routedSt h2 F (t + 1) = (routedLoc F ht).step (routedSt h2 F t) := by
  have hj : t < D.prog.length - 2 + 2 := by omega
  refine ((D.pauliRouted h2 F).toRealization.state_succ t).trans ?_
  have h4 : (D.pauliRouted h2 F).toRealization.locN t =
      (D.pauliRouted h2 F).loc ⟨t, hj⟩ := dite_eq_left hj
  rw [h4]
  rfl

theorem single_zero_eq_vecMulVec {Q : Type} [Fintype Q] :
    Matrix.single (0 : Q → F2) (0 : Q → F2) (1 : ℂ) =
      vecMulVec (Pi.single 0 1) (star (Pi.single 0 1)) := by
  ext x y
  rw [Matrix.single_apply, vecMulVec_apply, Pi.star_apply, Pi.single_apply, Pi.single_apply]
  by_cases hx : x = 0
  · subst hx
    by_cases hy : y = 0
    · subst hy
      simp
    · simp [hy, Ne.symm hy]
  · by_cases hy : y = 0
    · subst hy
      simp [hx, Ne.symm hx]
    · simp [hx, hy, Ne.symm hx, Ne.symm hy]

/-- **The state of the circuit with classical control with the Pauli faults `F`** after `t`
locations: the mixture of its branches, with their records. -/
theorem smul_routedSt :
    ∀ t ≤ D.prog.length, ∀ m : D.L → Bool, (2 : ℂ) ^ (D.prog.length - t) •
      routedSt h2 F t m =
        ∑ ω, if qrec D.basis F (D.prog.take t) ω = m then
          (D.rkprod F (D.prog.take t) ω * Matrix.single (0 : D.Q → F2) (0 : D.Q → F2) (1 : ℂ) *
            (D.rkprod F (D.prog.take t) ω)ᴴ) ⊗ₖ (1 : Matrix Unit Unit ℂ) else 0
  | 0, _, m => by
    have h4 : ∀ ω, qrec D.basis F (D.prog.take 0) ω = 0 := fun ω => rfl
    have h5 : ∀ ω, D.rkprod F (D.prog.take 0) ω = 1 := fun ω => rfl
    simp only [routedSt_zero, h4, h5, Matrix.one_mul, conjTranspose_one, Matrix.mul_one,
      single_zero_eq_vecMulVec, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, ← D.length_prog, Nat.sub_zero]
    rw [← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_pow, Nat.cast_ofNat]
    by_cases hm : m = 0
    · subst hm
      simp
    · rw [ite_eq_right hm, ite_eq_right (Ne.symm hm), smul_zero]
  | t + 1, ht, m => by
    have ht' : t < D.prog.length := ht
    have ih := smul_routedSt t ht'.le
    refine (smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0)) ?_
    have h3 : (2 : ℂ) * 2 ^ (D.prog.length - (t + 1)) = 2 ^ (D.prog.length - t) := by
      rw [← pow_succ']
      congr 1
      omega
    have hl : (D.prog[t]).1 ∉ (D.prog.take t).map Prod.fst := by
      have h5 := D.nodup
      rw [← List.take_append_drop t D.prog, List.drop_eq_getElem_cons ht', List.map_append,
        List.nodup_append] at h5
      exact fun h6 => h5.2.2 _ h6 _ (List.mem_cons_self ..) rfl
    simp only
    rw [smul_smul, h3, routedSt_succ ht', HilbertMB.Kit.step_sum _ _ _ _ _ ih m]
    have h5 : D.prog.take (t + 1) = D.prog.take t ++ [D.prog[t]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem ht']
      rfl
    simp only [h5, CSSTower.qrec_snoc, rkprod_snoc]
    rw [CSSTower.sum_flip (D.prog[t]).1 (fun ω b =>
      if qupd (D.prog[t]).1 (D.prog[t]).2 (b + flipOf (D.basis (D.prog[t]).1) (F (D.prog[t]).1))
        (qrec D.basis F (D.prog.take t) ω) = m then
        (kraus (D.basis (D.prog[t]).1) (D.prog[t]).2 (F (D.prog[t]).1) b *
          D.switchOp (D.choicesOn (qrec D.basis F (D.prog.take t) ω)) (D.prog[t]).1 *
          D.rkprod F (D.prog.take t) ω * Matrix.single (0 : D.Q → F2) (0 : D.Q → F2) (1 : ℂ) *
          (kraus (D.basis (D.prog[t]).1) (D.prog[t]).2 (F (D.prog[t]).1) b *
            D.switchOp (D.choicesOn (qrec D.basis F (D.prog.take t) ω)) (D.prog[t]).1 *
            D.rkprod F (D.prog.take t) ω)ᴴ) ⊗ₖ (1 : Matrix Unit Unit ℂ) else 0)
      fun ω c b => by simp only [CSSTower.qrec_update _ _ hl, D.rkprod_update F hl]]
    refine Finset.sum_congr rfl fun ω _ => ?_
    exact sum_location_routed _ _ _ _ _ m _ _ _

theorem trace_routed (ω : D.L → Bool) :
    ((D.rkprod F D.prog ω * Matrix.single (0 : D.Q → F2) (0 : D.Q → F2) (1 : ℂ) *
      (D.rkprod F D.prog ω)ᴴ) ⊗ₖ (1 : Matrix Unit Unit ℂ)).trace = (D.routedProb F ω : ℂ) := by
  rw [Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_unit, Nat.cast_one, mul_one,
    D.toCircuit.trace_conj_single]
  rfl

/-- **The outcome distribution of a pattern of Pauli faults on the circuit with classical
control**: the total Born probability of the branches whose records are read out as the
outcome. -/
theorem out_pauliRouted_eq [DecidableEq Out] (o : Out) :
    (D.pauliRouted h2 F).out o =
      ∑ ω with D.readout (qrec D.basis F D.prog ω) = o, D.routedProb F ω := by
  have h1 : (D.pauliRouted h2 F).out o =
      ∑ m : D.L → Bool, ∑ x with D.readout m = o,
        ∑ e, (routedSt h2 F (D.prog.length - 2 + 2) m (x, e) (x, e)).re := rfl
  have h3 : ∀ m : D.L → Bool, routedSt h2 F (D.prog.length - 2 + 2) m =
      ∑ ω, if qrec D.basis F D.prog ω = m then
        (D.rkprod F D.prog ω * Matrix.single (0 : D.Q → F2) (0 : D.Q → F2) (1 : ℂ) *
          (D.rkprod F D.prog ω)ᴴ) ⊗ₖ (1 : Matrix Unit Unit ℂ) else 0 := by
    intro m
    have h4 := smul_routedSt (h2 := h2) (F := F) _ le_rfl m
    rw [Nat.sub_self, pow_zero, one_smul, List.take_length] at h4
    rw [show D.prog.length - 2 + 2 = D.prog.length by omega]
    exact h4
  have h5 : ∀ m : D.L → Bool, (∑ x with D.readout m = o,
      ∑ e, (routedSt h2 F (D.prog.length - 2 + 2) m (x, e) (x, e)).re) =
        ∑ ω, if qrec D.basis F D.prog ω = m then
          (if D.readout m = o then D.routedProb F ω else 0) else 0 := by
    intro m
    by_cases hm : D.readout m = o
    · have h6 : ∑ x, ∑ e, (routedSt h2 F (D.prog.length - 2 + 2) m (x, e) (x, e)).re =
          (routedSt h2 F (D.prog.length - 2 + 2) m).trace.re := by
        rw [Matrix.trace, Complex.re_sum, Fintype.sum_prod_type]
        rfl
      simp only [hm, Finset.filter_true, ↓reduceIte]
      rw [h6, h3, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      split_ifs
      · rw [trace_routed, Complex.ofReal_re]
      · simp
    · simp [hm]
  rw [h1, Finset.sum_congr rfl fun m _ => h5 m, Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (mem_univ _)]

end SelectCircuit

end CSSTower
