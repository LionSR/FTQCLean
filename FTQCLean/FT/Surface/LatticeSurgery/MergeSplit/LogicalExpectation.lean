/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.LatticeSurgery.MergeSplit.PostMeasurement

/-!
# The logical state has the expectations of the logical operators

`LogicalQubits.logicalState A₁ A₂ B φ` is a state of two qubits. Here it is shown that it is the
right one: if `A₁` and `A₂` commute and `B` anticommutes with both, then **the expectation of every
logical Pauli operator that commutes with `Z₁ Z₂`** in this state is that of the corresponding
physical operator in `φ`. These are the operators `Z₁ ^ s₁ Z₂ ^ s₂` and `X₁ X₂ Z₁ ^ s₁ Z₂ ^ s₂`,
so also `Y₁ X₂`, `X₁ Y₂` and `Y₁ Y₂` up to phases.

* `sum_logicalState_diag`, `sum_logicalState_flip`: the expectations.
* `logicalVec_eq_zero`: for an eigenvector of `A₁ A₂` the state has only one value of `Z₁ Z₂`, so it
  has no coherences that `logicalState` does not contain.
* `patchOp_zero`, `patchOp_one`, `jointOp_eq`, `jointOp_mul_patchOp`: the operators of the two
  patches in merge and split satisfy these relations.
* `patchOp_mul_patchOp_mulVec`: every branch of the noisy circuit is an eigenvector of `L₁ L₂`.
-/

open Finset Matrix FTQCLean.Semantics QuantumCircuit ComposableFT
open scoped ComplexOrder

namespace LogicalQubits

variable {n : Type*} [Fintype n] [DecidableEq n] {A₁ A₂ B : Matrix n n ℂ}

omit [Fintype n] in
theorem sum_sgn_proj (A : Matrix n n ℂ) (s : F2) :
    ∑ x : F2, F2.sign ℂ (s * x) • proj A x = bpow A s := by
  have h2 : ∀ g : F2 → Matrix n n ℂ, ∑ x, g x = g 0 + g 1 := Fin.sum_univ_two
  rw [h2, mul_zero, F2.sign_zero, one_smul, mul_one]
  rcases F2.eq_zero_or_eq_one s with rfl | rfl
  · rw [F2.sign_zero, one_smul, proj_add_proj]
    exact (ite_eq_right (by decide)).symm
  · rw [proj, proj, F2.sign_zero, F2.sign_one, one_smul, neg_one_smul, neg_one_smul, ← smul_neg,
      ← smul_add, show (1 + A) + -(1 + -A) = (2 : ℂ) • A by rw [two_smul]; abel, smul_smul]
    norm_num [bpow]

/-- The sum of the joint projectors with signs. -/
theorem sum_sgn_proj_mul (A₁ A₂ : Matrix n n ℂ) (s : F2 × F2) :
    ∑ x : F2 × F2, F2.sign ℂ (s.1 * x.1 + s.2 * x.2) • (proj A₁ x.1 * proj A₂ x.2) =
      bpow A₁ s.1 * bpow A₂ s.2 := by
  rw [← sum_sgn_proj A₁, ← sum_sgn_proj A₂, Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [F2.sign_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- The joint projector is an orthogonal projector. -/
theorem inner_proj_mul (h₁ : IsSign A₁) (h₂ : IsSign A₂) (hc : A₁ * A₂ = A₂ * A₁) (x y : F2)
    (u v : n → ℂ) : star (proj A₁ x *ᵥ (proj A₂ y *ᵥ u)) ⬝ᵥ (proj A₁ x *ᵥ (proj A₂ y *ᵥ v)) =
      star u ⬝ᵥ ((proj A₁ x * proj A₂ y) *ᵥ v) := by
  rw [star_mulVec, h₁.proj_herm, ← dotProduct_mulVec, mulVec_mulVec _ (proj A₁ x) (proj A₁ x),
    h₁.proj_mul_self, star_mulVec, h₂.proj_herm, ← dotProduct_mulVec, mulVec_mulVec,
    mulVec_mulVec, ← proj_proj_comm hc, Matrix.mul_assoc, h₂.proj_mul_self]

/-- **The expectations of `Z₁ ^ s₁ Z₂ ^ s₂`.** -/
theorem sum_logicalState_diag (h₁ : IsSign A₁) (h₂ : IsSign A₂) (hB : IsSign B)
    (hc : A₁ * A₂ = A₂ * A₁) (φ : n → ℂ) (s : F2 × F2) :
    ∑ x, F2.sign ℂ (s.1 * x.1 + s.2 * x.2) * logicalState A₁ A₂ B φ x x =
      star φ ⬝ᵥ ((bpow A₁ s.1 * bpow A₂ s.2) *ᵥ φ) := by
  rw [← sum_sgn_proj_mul, sum_mulVec, dotProduct_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, logicalState, of_apply, ite_eq_left rfl,
    logicalVec, hB.bpow_norm, inner_proj_mul h₁ h₂ hc]

/-- **The expectations of `X₁ X₂ Z₁ ^ s₁ Z₂ ^ s₂`**, so also of the operators with `Y`. The matrix
of this operator has the entry `sgn (s₁ x₁ + s₂ x₂)` at `(x + (1, 1), x)`. -/
theorem sum_logicalState_flip (h₁ : IsSign A₁) (h₂ : IsSign A₂) (hB : IsSign B)
    (hc : A₁ * A₂ = A₂ * A₁) (c₁ : A₁ * B = F2.sign ℂ 1 • (B * A₁)) (c₂ : A₂ * B =
      F2.sign ℂ 1 • (B * A₂))
    (φ : n → ℂ) (s : F2 × F2) :
    ∑ x, F2.sign ℂ (s.1 * x.1 + s.2 * x.2) * logicalState A₁ A₂ B φ x (x + (1, 1)) =
      star φ ⬝ᵥ (B *ᵥ ((bpow A₁ s.1 * bpow A₂ s.2) *ᵥ φ)) := by
  rw [← sum_sgn_proj_mul, sum_mulVec, mulVec_sum, dotProduct_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [smul_mulVec, mulVec_smul, dotProduct_smul, smul_eq_mul]
  refine congrArg _ ?_
  have hpar : ∀ x y : F2, x + y = x + 1 + (y + 1) := by decide
  rw [logicalState, of_apply, Prod.fst_add, Prod.snd_add, ite_eq_left (hpar _ _), logicalVec,
    logicalVec, Prod.fst_add, Prod.snd_add]
  -- one power of `B` moves to the other side
  have hswap : ∀ (z : F2) (u v : n → ℂ), star (bpow B (z + 1) *ᵥ u) ⬝ᵥ (bpow B z *ᵥ v) =
      star (B *ᵥ u) ⬝ᵥ v := by
    intro z u v
    have h01 : ¬ ((0 : F2) = 1) := by decide
    rcases F2.eq_zero_or_eq_one z with rfl | rfl
    · simp [bpow]
    · rw [show (1 : F2) + 1 = 0 from rfl]
      simp only [bpow, h01, ite_true, ite_false, one_mulVec]
      rw [star_mulVec, hB.herm, ← dotProduct_mulVec]
  have hmove : B *ᵥ (proj A₁ (x.1 + 1) *ᵥ (proj A₂ (x.2 + 1) *ᵥ φ)) =
      proj A₁ x.1 *ᵥ (proj A₂ x.2 *ᵥ (B *ᵥ φ)) := by
    rw [mulVec_mulVec _ (proj A₂ x.2) B, proj_mul_of_move c₂, ← mulVec_mulVec,
      mulVec_mulVec _ (proj A₁ x.1) B, proj_mul_of_move c₁, ← mulVec_mulVec]
  rw [hswap, hmove, inner_proj_mul h₁ h₂ hc, star_mulVec, hB.herm, ← dotProduct_mulVec]

/-- An eigenvector of `A₁ A₂` has only components with one value of `Z₁ Z₂`. -/
theorem logicalVec_eq_zero (h₁ : IsSign A₁) (h₂ : IsSign A₂) (hc : A₁ * A₂ = A₂ * A₁) {φ : n → ℂ}
    {z : F2} (hφ : A₁ *ᵥ (A₂ *ᵥ φ) = F2.sign ℂ z • φ) {x : F2 × F2} (hx : x.1 + x.2 ≠ z) :
    logicalVec A₁ A₂ B φ x = 0 := by
  have e1 : A₂ *ᵥ φ = F2.sign ℂ z • (A₁ *ᵥ φ) := by
    rw [← mulVec_smul, ← hφ, mulVec_mulVec, h₁.sq, one_mulVec]
  have e2 : A₁ *ᵥ φ = F2.sign ℂ z • (A₂ *ᵥ φ) := by rw [e1, smul_smul, F2.sign_mul_self, one_smul]
  have e3 : A₂ * proj A₂ x.2 = F2.sign ℂ x.2 • proj A₂ x.2 := by
    rw [proj, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, h₂.sq,
      smul_comm (F2.sign ℂ x.2), smul_add (F2.sign ℂ x.2),
        smul_smul (F2.sign ℂ x.2) (F2.sign ℂ x.2), F2.sign_mul_self,
      one_smul, add_comm]
  have e4 : A₁ *ᵥ (proj A₂ x.2 *ᵥ φ) = F2.sign ℂ (z + x.2) • (proj A₂ x.2 *ᵥ φ) := by
    rw [mulVec_mulVec, mul_proj_comm hc, ← mulVec_mulVec, e2, mulVec_smul, mulVec_mulVec,
      ← mul_proj_comm rfl, e3, smul_mulVec, smul_smul, F2.sign_add]
  have hne : ∀ x y z : F2, x + y ≠ z → ¬ x = z + y := by decide
  rw [logicalVec, proj_mulVec_of_eigen e4, ite_eq_right (hne _ _ _ hx), mulVec_zero]

omit [DecidableEq n] in
/-- Two operators that move through `K` and act together as the outcome of `K`. -/
theorem eigen_of_move {K L₁ L₂ S : Matrix n n ℂ} {a b c : F2} {ψ : n → ℂ}
    (h₁ : L₁ * K = F2.sign ℂ a • (K * A₁)) (h₂ : L₂ * K = F2.sign ℂ b • (K * A₂)) (hS : K * S =
      F2.sign ℂ c • K)
    (hψ : A₁ *ᵥ (A₂ *ᵥ ψ) = S *ᵥ ψ) :
    ∃ z : F2, L₁ *ᵥ (L₂ *ᵥ (K *ᵥ ψ)) = F2.sign ℂ z • (K *ᵥ ψ) := by
  refine ⟨b + (a + c), ?_⟩
  rw [mulVec_mulVec _ L₂ K, h₂, smul_mulVec, mulVec_smul, ← mulVec_mulVec _ K, mulVec_mulVec _ L₁ K,
    h₁, smul_mulVec, ← mulVec_mulVec _ K, hψ, mulVec_mulVec _ K, hS, smul_mulVec, smul_smul,
    smul_smul, F2.sign_add, F2.sign_add, mul_assoc]

end LogicalQubits

namespace FowlerCircuit

open LogicalQubits

variable {m T : ℕ} {b : CheckBasis} {k : ℕ}

theorem framed_congr {ι : Type} {φ φ' : ι → CheckBasis} {r r' : ι → F2} (h : ∀ q, r q = r' q)
    (h' : ∀ q, r' q ≠ 0 → φ q = φ' q) : Pauli.framed φ r = Pauli.framed φ' r' := by
  obtain rfl : r = r' := funext h
  ext q
  · by_cases h0 : r q = 0
    · simp [Pauli.framed, h0]
    · simp [Pauli.framed, h' q h0]
  · by_cases h0 : r q = 0
    · simp [Pauli.framed, h0]
    · simp [Pauli.framed, h' q h0]
  · rfl

/-- **The logical operators after the split** are the same operators as before the merge. -/
theorem endOp_read (a : CheckBasis) (j : Fin 2) :
    endOp a m T (vertexFun (readSet m k j.castSucc)) = startOp a (surgeryParity k j.castSucc) := by
  classical
  have hanc : ∀ q : Qubit m T, ¬ IsData q → surgeryParity k j.castSucc q = 0 := by
    intro q hq
    fin_cases j <;> cases q <;> first | rfl | exact (hq trivial).elim
  refine framed_congr (fun q => ?_) fun q hq => ?_
  · unfold openRegion
    split_ifs with hd
    · have h1 := surgeryParity_eq (b := a) (k := k) j.castSucc (q.role a)
      rw [measStep_of_isData ((isData_role a q).2 hd)] at h1
      rw [min_eq_right (by omega)]
      refine Eq.trans ?_ h1.symm
      unfold vertexFun
      rfl
    · rw [hanc _ fun h => hd ((isData_role a q).1 h)]
      exact potential_data_last _ (by omega)
  · have hd : IsData q := by
      by_contra hd
      exact hq (hanc _ fun h => hd ((isData_role a q).1 h))
    cases a <;> cases q <;> first | rfl | exact hd.elim

theorem patchOp_zero (a : CheckBasis) :
    patchOp a m T k 0 = Pauli.toMatrix (startOp a obsParity) := by
  unfold patchOp
  rw [endOp_read]
  rfl

theorem patchOp_one (a : CheckBasis) :
    patchOp a m T k 1 = Pauli.toMatrix (startOp a farParity) := by
  unfold patchOp
  rw [endOp_read]
  rfl

theorem jointOp_eq : jointOp b m T = Pauli.toMatrix (startOp b obsParity) := by
  have h := endOp_read (m := m) (T := T) (k := 0) b 0
  unfold jointOp
  exact congrArg (fun P : Pauli (Qubit m T) => Pauli.toMatrix P) h

open Classical in
/-- Operators of the two bases anticommute on the common data qubits. -/
theorem form_startOp_other {r r' : Qubit m T → F2} (hr : ∀ t X Y, r (.xa t X Y) = 0)
    (hr' : ∀ t X Y, r' (.xa t X Y) = 0) :
    Symp.form (startOp b r).toSymp (startOp b.other r').toSymp =
      ∑ q : Qubit m T, if IsData q then r (q.role b) * r' (q.role b.other) else 0 := by
  rw [startOp, startOp, Pauli.form_toSymp_framed]
  refine sum_congr rfl fun q _ => ?_
  cases b <;> cases q <;>
    simp [IsData, frame, CheckBasis.flips, CheckBasis.other, Pauli.framed, Qubit.role,
      Qubit.transpose, hr, hr']

/-- The logical operators of the two bases cross in one data qubit. -/
theorem form_obsParity (j : Fin 2) : Symp.form (startOp b (obsParity : Qubit m T → F2)).toSymp
    (startOp b.other (surgeryParity k j.castSucc : Qubit m T → F2)).toSymp = 1 := by
  classical
  rw [form_startOp_other (fun _ _ _ => rfl) fun _ _ _ => by fin_cases j <;> rfl]
  let y : Fin (m + 1) := ![0, Fin.last m] j
  have hy : ∀ X Y : Fin (m + 1), surgeryParity k j.castSucc (.h X Y : Qubit m T) =
      if X = y then 1 else 0 := by
    intro X Y
    fin_cases j
    · exact if_congr (Fin.ext_iff (b := (0 : Fin (m + 1)))).symm rfl rfl
    · exact if_congr (Fin.ext_iff (b := Fin.last m)).symm rfl rfl
  have hx : ∀ X Y : Fin (m + 1), obsParity (.h X Y : Qubit m T) = if X = 0 then 1 else 0 :=
    fun X Y => if_congr (Fin.ext_iff (b := (0 : Fin (m + 1)))).symm rfl rfl
  have hterm : ∀ q : Qubit m T, (if IsData q then obsParity (q.role b) *
      surgeryParity k j.castSucc (q.role b.other) else 0) =
        if q = (Qubit.h 0 y).role b then 1 else 0 := by
    intro q
    cases q with
    | h X Y =>
      refine (ite_eq_left trivial).trans ?_
      cases b
      · change obsParity (.h Y X) * surgeryParity k j.castSucc (.h X Y) =
          if Qubit.h X Y = Qubit.h y 0 then 1 else 0
        rw [hx, hy]
        by_cases h1 : X = y <;> by_cases h2 : Y = 0 <;> simp [h1, h2]
      · change obsParity (.h X Y) * surgeryParity k j.castSucc (.h Y X) =
          if Qubit.h X Y = Qubit.h 0 y then 1 else 0
        rw [hx, hy]
        by_cases h1 : X = 0 <;> by_cases h2 : Y = y <;> simp [h1, h2]
    | v i Y =>
      refine (ite_eq_left trivial).trans ?_
      cases b
      · exact (mul_eq_zero_of_left rfl _).trans (ite_eq_right (by rintro ⟨⟩)).symm
      · exact (mul_eq_zero_of_left rfl _).trans (ite_eq_right (by rintro ⟨⟩)).symm
    | _ =>
      refine (ite_eq_right fun h => h).trans (ite_eq_right ?_).symm
      cases b <;> rintro ⟨⟩
  rw [sum_congr rfl fun q _ => hterm q, sum_ite_eq', ite_eq_left (mem_univ _)]

/-- The operator `X₁ X₂` anticommutes with `Z₁` and with `Z₂`. -/
theorem patchOp_mul_jointOp (j : Fin 2) : patchOp b.other m T k j * jointOp b m T =
    F2.sign ℂ 1 • (jointOp b m T * patchOp b.other m T k j) := by
  have h := FlatCircuit.toMatrix_mul_comm_sign
    (startOp b.other (surgeryParity k j.castSucc : Qubit m T → F2)) (startOp b obsParity)
  rw [form_obsParity] at h
  rw [jointOp_eq, patchOp, endOp_read]
  exact h

theorem isSign_patchOp (a : CheckBasis) (j : Fin 2) : IsSign (patchOp a m T k j) := by
  unfold patchOp
  rw [endOp_read]
  exact isSign_startOp _ _

theorem isSign_jointOp : IsSign (jointOp b m T) := by
  rw [jointOp_eq]
  exact isSign_startOp _ _

theorem patchOp_mul_comm (a : CheckBasis) :
    patchOp a m T k 0 * patchOp a m T k 1 = patchOp a m T k 1 * patchOp a m T k 0 := by
  rw [patchOp_zero, patchOp_one]
  exact startOp_mul_comm _ _ _

variable {ψ : (Qubit m T → F2) → ℂ} {E : Finset (openCircuit m T).Mech}

/-- **Every branch of the noisy circuit is an eigenvector of `L₁ L₂`** after the split. So its two
logical qubits have one value of `Z₁ Z₂`. -/
theorem patchOp_mul_patchOp_mulVec (hk : k < m) (h' : IsSurgeryInput b.other m T k ψ)
    (hE : ∀ μ ∈ E, μ.2.1 ∈ (openCircuit m T).ops μ.1) (p : (openCircuit m T).Branch E) :
    ∃ z : F2, patchOp b.other m T k 0 *ᵥ (patchOp b.other m T k 1 *ᵥ
      ((openCircuit m T).noisyKraus E p *ᵥ ψ)) =
        F2.sign ℂ z • ((openCircuit m T).noisyKraus E p *ᵥ ψ) := by
  have h0 := open_heisenberg_read (a := b.other) hk 0 hE p
  have h1 := open_heisenberg_read (a := b.other) hk 1 hE p
  have h2 := open_heisenberg_read (a := b.other) hk 2 hE p
  rw [endOp_outcome, map_one, Matrix.one_mul] at h2
  have h2 := eq_sgn_smul h2
  have hS : Pauli.toMatrix (startOp b.other (startParity b.other m T (readSet m k 0))) *ᵥ
      (Pauli.toMatrix (startOp b.other (startParity b.other m T (readSet m k 1))) *ᵥ ψ) =
      Pauli.toMatrix (startOp b.other (startParity b.other m T (readSet m k 2))) *ᵥ ψ := by
    rw [mulVec_mulVec, ← map_mul, ← startOp_add]
    refine Fixes.mulVec_eq ?_
    have h3 := h'.fixes_seam hk
    rw [← startParity_near (b := b.other), ← startParity_far (b := b.other)] at h3
    exact h3
  exact eigen_of_move h0 h1 h2 hS

end FowlerCircuit
