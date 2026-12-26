/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.TCount.MatrixSemantics

/-!
# Stabilizer groups of state vectors and the stabilizer-nullity bound

For a vector `ψ` on the register `ι → F2`, `stab ψ` is the group of Pauli operators `P` with
`P ψ = ψ`. Its order `2^{n - ν(ψ)}` defines the stabilizer nullity `ν(ψ)` of Beverland,
Campbell, Howard and Kliuchnikov (arXiv:1904.01124, Definition 3.1). This file proves the
monotonicity facts behind their lower bound (Theorem 3.2 there, for the operations below):

* `TCount.card_stab_ket0`: `|0…0⟩` has `2^n` stabilizers;
* `TCount.card_stab_clifford`: a Clifford gate does not decrease the order;
* `TCount.card_stab_tPow`: a gate `diag(1, ω^k)` decreases it by at most a factor two;
* `TCount.card_stab_post`: a postselected Pauli measurement `ψ ↦ (1 + Q) ψ` does not decrease it.

So a computation that starts in `|0…0⟩` and uses Clifford gates, postselected Pauli
measurements and `t` gates `T^k` ends in a state with at least `2^{n - t}` stabilizers
(`TCount.card_stab_runOps`). Adaptive computations with feedforward are covered branch by branch:
every branch is such a postselected sequence.
-/

namespace TCount

open Matrix Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The stabilizer group of a vector: the Pauli operators fixing it. -/
def stab (ψ : (ι → F2) → ℂ) : Subgroup (Pauli ι) where
  carrier := {P | Pauli.toMatrix P *ᵥ ψ = ψ}
  mul_mem' {P Q} hP hQ := by
    simp only [Set.mem_ofPred_eq] at hP hQ ⊢
    rw [map_mul, ← Matrix.mulVec_mulVec, hQ, hP]
  one_mem' := by simp
  inv_mem' {P} hP := by
    simp only [Set.mem_ofPred_eq] at hP ⊢
    conv_lhs => rw [← hP]
    rw [Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec]

lemma mem_stab {ψ : (ι → F2) → ℂ} {P : Pauli ι} : P ∈ stab ψ ↔ Pauli.toMatrix P *ᵥ ψ = ψ :=
  Iff.rfl

lemma stab_smul {ψ : (ι → F2) → ℂ} {c : ℂ} (hc : c ≠ 0) : stab (c • ψ) = stab ψ := by
  ext P
  simp only [mem_stab, Matrix.mulVec_smul]
  constructor
  · intro h; exact smul_right_injective _ hc h
  · intro h; rw [h]

/-- A homomorphism to `ℤ/2` has a kernel of index at most two. -/
lemma card_le_two_mul_card_ker {G : Type*} [Group G] [Finite G]
    (f : G →* Multiplicative (ZMod 2)) : Nat.card G ≤ 2 * Nat.card f.ker := by
  have h1 := f.ker.card_mul_index
  rw [Subgroup.index_ker] at h1
  have h2 : Nat.card f.range ≤ 2 := by
    calc Nat.card f.range ≤ Nat.card (Multiplicative (ZMod 2)) := Finite.card_subtype_le _
      _ = 2 := by simp [Nat.card_eq_fintype_card]
  rw [← h1]
  nlinarith [Nat.zero_le (Nat.card f.ker)]

/-- `|0…0⟩` is fixed by the `2^n` operators `Z^z`. -/
theorem card_stab_ket0 : 2 ^ Fintype.card ι ≤ Nat.card (stab (Pi.single (0 : ι → F2) (1 : ℂ))) := by
  let f : (ι → F2) → stab (Pi.single (0 : ι → F2) (1 : ℂ)) := fun z =>
    ⟨⟨0, z, 0⟩, by
      rw [mem_stab]
      funext t
      simp only [Matrix.mulVec, dotProduct, Pauli.toMatrix_apply, add_zero]
      rw [Finset.sum_eq_single t]
      · by_cases ht : t = 0
        · subst ht; simp
        · simp [ht]
      · intro s _ hs; simp [Ne.symm hs]
      · simp⟩
  have hf : Function.Injective f := by
    intro z z' h
    have := congrArg (fun P : stab _ => (P : Pauli ι).z) h
    simpa [f] using this
  have := Nat.card_le_card_of_injective f hf
  simpa [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card] using this

/-- A Clifford gate maps stabilizers to stabilizers. -/
theorem card_stab_clifford (g : CliffordGate ι) (ψ : (ι → F2) → ℂ) :
    Nat.card (stab ψ) ≤ Nat.card (stab (g.toMatrix *ᵥ ψ)) := by
  let f : stab ψ → stab (g.toMatrix *ᵥ ψ) := fun P =>
    ⟨g.apply P, by
      rw [mem_stab, Matrix.mulVec_mulVec, ← g.toMatrix_mul_toMatrix, ← Matrix.mulVec_mulVec,
        P.property]⟩
  have hf : Function.Injective f := by
    intro P P' h
    have h' : g.toPauliAut (P : Pauli ι) = g.toPauliAut P' := by
      simpa [f] using congrArg Subtype.val h
    exact Subtype.ext (g.toPauliAut.injective h')
  exact Nat.card_le_card_of_injective f hf

/-- `T^k` on wire `j` commutes with every Pauli operator without `X` at `j`. -/
lemma tPow_commute {k : ZMod 8} {j : ι} {P : Pauli ι} (hP : P.x j = 0) :
    tPow k j * Pauli.toMatrix P = Pauli.toMatrix P * tPow k j := by
  ext t s
  simp only [tPow, Matrix.diagonal_mul, Matrix.mul_diagonal, Pauli.toMatrix_apply]
  by_cases h : t = s + P.x
  · have htj : t j = s j := by rw [h, Pi.add_apply, hP, add_zero]
    simp only [h, ite_true] at *
    rw [htj, mul_comm]
  · simp [h]

/-- The `X`-exponent at a wire, a homomorphism to `ℤ/2`. -/
def xAt (j : ι) : Pauli ι →* Multiplicative (ZMod 2) where
  toFun P := Multiplicative.ofAdd (P.x j)
  map_one' := rfl
  map_mul' P Q := by simp [ofAdd_add]

/-- A gate `T^k` divides the order of the stabilizer group by at most two. -/
theorem card_stab_tPow (k : ZMod 8) (j : ι) (ψ : (ι → F2) → ℂ) :
    Nat.card (stab ψ) ≤ 2 * Nat.card (stab (tPow k j *ᵥ ψ)) := by
  let χ := (xAt j).comp (stab ψ).subtype
  refine (card_le_two_mul_card_ker χ).trans (Nat.mul_le_mul_left 2 ?_)
  let f : χ.ker → stab (tPow k j *ᵥ ψ) := fun P =>
    ⟨P.val.val, by
      have hx : (P.val.val : Pauli ι).x j = 0 := by
        have := P.property
        rw [MonoidHom.mem_ker] at this
        exact Multiplicative.ofAdd.injective this
      rw [mem_stab, Matrix.mulVec_mulVec, ← tPow_commute hx, ← Matrix.mulVec_mulVec,
        P.val.property]⟩
  have hf : Function.Injective f := by
    intro P P' h
    have h' : (P.val.val : Pauli ι) = P'.val.val :=
      congrArg (fun x : stab (tPow k j *ᵥ ψ) => (x : Pauli ι)) h
    exact Subtype.ext (Subtype.ext h')
  exact Nat.card_le_card_of_injective f hf

/-- The symplectic form against `Q`, a homomorphism to `ℤ/2`. -/
def formWith (Q : Pauli ι) : Pauli ι →* Multiplicative (ZMod 2) where
  toFun P := Multiplicative.ofAdd (Symp.form P.toSymp Q.toSymp)
  map_one' := by simp
  map_mul' P P' := by
    simp only [GenPauli.toSymp_mul, map_add, LinearMap.add_apply, ofAdd_add]

/-- A postselected measurement of a Hermitian Pauli operator `Q`, `ψ ↦ (1 + Q) ψ`, with a
nonzero result, does not decrease the order of the stabilizer group. -/
theorem card_stab_post (Q : Pauli ι) (hQ : Q * Q = 1) (ψ : (ι → F2) → ℂ)
    (hne : (1 + Pauli.toMatrix Q) *ᵥ ψ ≠ 0) :
    Nat.card (stab ψ) ≤ Nat.card (stab ((1 + Pauli.toMatrix Q) *ᵥ ψ)) := by
  set ψ' := (1 + Pauli.toMatrix Q) *ᵥ ψ with hψ'
  have hQQ : Pauli.toMatrix Q * Pauli.toMatrix Q = 1 := by rw [← map_mul, hQ, map_one]
  -- an operator of `stab ψ` commuting with `Q` fixes `ψ'`
  have hcomm : ∀ P ∈ stab ψ, Symp.form P.toSymp Q.toSymp = 0 → P ∈ stab ψ' := by
    intro P hP h0
    have hc : Pauli.toMatrix P * Pauli.toMatrix Q = Pauli.toMatrix Q * Pauli.toMatrix P :=
      Pauli.toMatrix_mul_eq_iff.mpr h0
    have hc' : Pauli.toMatrix P * (1 + Pauli.toMatrix Q) =
        (1 + Pauli.toMatrix Q) * Pauli.toMatrix P := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, hc]
    rw [mem_stab, hψ', Matrix.mulVec_mulVec, hc', ← Matrix.mulVec_mulVec, hP]
  have hQψ' : Pauli.toMatrix Q *ᵥ ψ' = ψ' := by
    rw [hψ', Matrix.mulVec_mulVec, Matrix.mul_add, Matrix.mul_one, hQQ, add_comm]
  by_cases hall : ∀ P ∈ stab ψ, Symp.form P.toSymp Q.toSymp = 0
  · exact Subgroup.card_le_of_le (fun P hP => hcomm P hP (hall P hP))
  · rw [not_forall] at hall
    obtain ⟨P0, hall⟩ := hall
    rw [not_imp] at hall
    obtain ⟨hP0, hform⟩ := hall
    have hform1 : Symp.form P0.toSymp Q.toSymp = 1 := by
      generalize Symp.form P0.toSymp Q.toSymp = z at hform ⊢; revert z; decide
    have hanti : Pauli.toMatrix P0 * Pauli.toMatrix Q = -(Pauli.toMatrix Q * Pauli.toMatrix P0) :=
      Pauli.toMatrix_mul_eq_neg_iff.mpr hform1
    -- `Q` does not fix `ψ`
    have hQψ : Pauli.toMatrix Q *ᵥ ψ ≠ ψ := by
      intro h
      apply hne
      have e1 : Pauli.toMatrix P0 *ᵥ (Pauli.toMatrix Q *ᵥ ψ) =
          -(Pauli.toMatrix Q *ᵥ (Pauli.toMatrix P0 *ᵥ ψ)) := by
        rw [Matrix.mulVec_mulVec, hanti, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec]
      rw [h, hP0, h] at e1
      have hψ0 : ψ = 0 := by
        have : (2 : ℂ) • ψ = 0 := by rw [two_smul]; nth_rw 1 [e1]; simp
        exact (smul_eq_zero.mp this).resolve_left two_ne_zero
      rw [hψ', hψ0, Matrix.mulVec_zero]
    let χ := (formWith Q).comp (stab ψ).subtype
    refine (card_le_two_mul_card_ker χ).trans ?_
    have hker : ∀ P : χ.ker, Symp.form (P.val.val : Pauli ι).toSymp Q.toSymp = 0 := by
      intro P
      have := P.property
      rw [MonoidHom.mem_ker] at this
      exact Multiplicative.ofAdd.injective this
    let f : χ.ker × Bool → stab ψ' := fun p =>
      if p.2 then ⟨Q * p.1.val.val, by
          rw [mem_stab, map_mul, ← Matrix.mulVec_mulVec]
          rw [(mem_stab.mp (hcomm _ p.1.val.property (hker p.1))), hQψ']⟩
      else ⟨p.1.val.val, hcomm _ p.1.val.property (hker p.1)⟩
    have hf : Function.Injective f := by
      rintro ⟨P, b⟩ ⟨P', b'⟩ h
      have hv := congrArg Subtype.val h
      cases b <;> cases b' <;> simp only [f, Bool.false_eq_true, ite_false, ite_true] at hv
      · simp [Subtype.ext (Subtype.ext hv)]
      · exfalso
        apply hQψ
        have : Q = P.val.val * P'.val.val⁻¹ := by rw [hv, mul_inv_cancel_right]
        rw [← mem_stab, this]
        exact (stab ψ).mul_mem P.val.property ((stab ψ).inv_mem P'.val.property)
      · exfalso
        apply hQψ
        have : Q = P'.val.val * P.val.val⁻¹ := by rw [← hv, mul_inv_cancel_right]
        rw [← mem_stab, this]
        exact (stab ψ).mul_mem P'.val.property ((stab ψ).inv_mem P.val.property)
      · simp [Subtype.ext (Subtype.ext (mul_left_cancel hv))]
    have := Nat.card_le_card_of_injective f hf
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at this
    linarith

/-! ### Postselected Clifford+T computations -/

/-- The operations of a postselected Clifford+`T` computation on the register `ι → F2`: a
Clifford gate of the library, a gate `T^k = diag(1, ω^k)`, or the projection `ψ ↦ (1 + Q) ψ`
onto the `+1` eigenspace of a Hermitian Pauli operator `Q` (a Pauli measurement with a chosen
outcome; the outcome `-1` is the measurement of `-Q`). States are not normalized. -/
inductive Op (ι : Type*) [Fintype ι] where
  | cliff (g : CliffordGate ι)
  | tgate (k : ZMod 8) (j : ι)
  | post (Q : Pauli ι) (hQ : Q * Q = 1)

namespace Op

/-- Action of an operation on a vector. -/
noncomputable def act : Op ι → ((ι → F2) → ℂ) → ((ι → F2) → ℂ)
  | cliff g, ψ => g.toMatrix *ᵥ ψ
  | tgate k j, ψ => tPow k j *ᵥ ψ
  | post Q _, ψ => (1 + Pauli.toMatrix Q) *ᵥ ψ

lemma act_zero (o : Op ι) : o.act 0 = 0 := by
  cases o <;> simp [act]

/-- Whether an operation is a `T`-type gate. -/
def isT : Op ι → Bool
  | tgate _ _ => true
  | _ => false

end Op

/-- Run a list of operations, the first one first. -/
noncomputable def runOps : List (Op ι) → ((ι → F2) → ℂ) → ((ι → F2) → ℂ)
  | [], ψ => ψ
  | o :: L, ψ => runOps L (o.act ψ)

/-- The number of `T`-type gates. -/
def numT (L : List (Op ι)) : ℕ := L.countP Op.isT

lemma runOps_zero (L : List (Op ι)) : runOps L 0 = 0 := by
  induction L with
  | nil => rfl
  | cons o L ih => simp [runOps, Op.act_zero, ih]

/-- **Stabilizer-nullity bound for postselected Clifford+`T` computations** (Beverland, Campbell,
Howard, Kliuchnikov, arXiv:1904.01124, Theorem 3.2, for these operations). If the final vector
is nonzero, the order of its stabilizer group is at least `|stab ψ| / 2^t`. -/
theorem card_stab_runOps (L : List (Op ι)) (ψ : (ι → F2) → ℂ) (hne : runOps L ψ ≠ 0) :
    Nat.card (stab ψ) ≤ 2 ^ numT L * Nat.card (stab (runOps L ψ)) := by
  induction L generalizing ψ with
  | nil => simp [runOps, numT]
  | cons o L ih =>
    have hne' : o.act ψ ≠ 0 := by
      intro h; apply hne; simp only [runOps, h, runOps_zero]
    have h1 := ih (o.act ψ) hne
    simp only [runOps, numT, List.countP_cons] at h1 hne ⊢
    rw [← numT] at h1 ⊢
    cases o with
    | cliff g =>
      have := card_stab_clifford g ψ
      simp only [Op.isT, Bool.false_eq_true, ite_false, add_zero]
      exact this.trans h1
    | tgate k j =>
      have := card_stab_tPow k j ψ
      simp only [Op.isT, ite_true, pow_succ]
      calc Nat.card (stab ψ) ≤ 2 * Nat.card (stab (tPow k j *ᵥ ψ)) := this
        _ ≤ 2 * (2 ^ numT L * Nat.card (stab (runOps L (tPow k j *ᵥ ψ)))) :=
          Nat.mul_le_mul_left 2 h1
        _ = _ := by simp only [Op.act]; ring
    | post Q hQ =>
      have := card_stab_post Q hQ ψ hne'
      simp only [Op.isT, Bool.false_eq_true, ite_false, add_zero]
      exact this.trans h1

/-! ### The `CCZ` layer state -/

omit [Fintype ι] [DecidableEq ι] in
lemma add_self_F2 (x : ι → F2) : x + x = 0 := by
  funext i; simp only [Pi.add_apply, Pi.zero_apply]; generalize x i = z; revert z; decide

/-- A Pauli operator on a vector: `(P ψ)(t) = i^k (-1)^{z · (t + x)} ψ(t + x)`. -/
lemma pauli_mulVec_apply (P : Pauli ι) (ψ : (ι → F2) → ℂ) (t : ι → F2) :
    (Pauli.toMatrix P *ᵥ ψ) t =
      Complex.I ^ P.phase.val * (-1) ^ (P.z ⬝ᵥ (t + P.x)).val * ψ (t + P.x) := by
  simp only [Matrix.mulVec, dotProduct, Pauli.toMatrix_apply]
  rw [Finset.sum_eq_single (t + P.x)]
  · have : t = t + P.x + P.x := by rw [add_assoc, add_self_F2, add_zero]
    rw [ite_eq_left_iff.mpr (fun h => absurd this h)]
  · intro s _ hs
    rw [ite_eq_right_iff.mpr (fun h => absurd (by rw [h, add_assoc, add_self_F2, add_zero]) hs)]
    simp
  · simp

variable (m : ℕ) (A : Type*) [Fintype A] [DecidableEq A]

/-- The cubic `∑ᵢ t(i,0) t(i,1) t(i,2)` of the layer, on the data part of a register. -/
def layerCubic (t : (Fin m × Fin 3) ⊕ A → F2) : F2 :=
  ∑ i, t (Sum.inl (i, 0)) * t (Sum.inl (i, 1)) * t (Sum.inl (i, 2))

/-- The unnormalized state `CCZ^{⊗m} |+⟩^{⊗3m} ⊗ |0⟩^A`. -/
noncomputable def cczState : ((Fin m × Fin 3) ⊕ A → F2) → ℂ := fun t =>
  if ∀ a, t (Sum.inr a) = 0 then (-1) ^ (layerCubic m A t).val else 0

/-- `(-1)^a` for a bit `a`. -/
noncomputable def sgn (a : F2) : ℂ := (-1) ^ a.val

lemma F2_cases (a : F2) : a = 0 ∨ a = 1 := by revert a; decide

lemma sgn_zero : sgn 0 = 1 := by simp [sgn]

lemma sgn_one : sgn 1 = -1 := by
  unfold sgn; rw [ZMod.val_one]; simp

lemma sgn_add (a b : F2) : sgn (a + b) = sgn a * sgn b := by
  rcases F2_cases a with rfl | rfl <;> rcases F2_cases b with rfl | rfl
  · simp [sgn_zero]
  · simp [sgn_zero]
  · simp [sgn_zero]
  · rw [show (1 : F2) + 1 = 0 from rfl, sgn_zero, sgn_one]; ring

lemma sgn_mul_self (a : F2) : sgn a * sgn a = 1 := by
  rw [← sgn_add, show a + a = 0 by revert a; decide, sgn_zero]

lemma sgn_injective : Function.Injective sgn := by
  intro a b h
  rcases F2_cases a with rfl | rfl <;> rcases F2_cases b with rfl | rfl
  · rfl
  · rw [sgn_zero, sgn_one] at h; norm_num at h
  · rw [sgn_zero, sgn_one] at h; norm_num at h
  · rfl

lemma sgn_ne_zero (a : F2) : sgn a ≠ 0 := by simp [sgn]

lemma I_pow_eq_one {c : ZMod 4} (h : Complex.I ^ c.val = 1) : c = 0 := by
  fin_cases c
  · rfl
  · exfalso
    simp only [ZMod.val, pow_one] at h
    have := congrArg Complex.im h
    simp at this
  · exfalso; norm_num [ZMod.val, pow_two] at h
  · exfalso
    have : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, pow_two, Complex.I_mul_I]; ring
    simp only [ZMod.val] at h
    rw [this, neg_eq_iff_eq_neg] at h
    have := congrArg Complex.im h
    simp at this

variable {m A}

omit [Fintype A] in
/-- The four-point sum of the layer cubic in the directions `(i,q)`, `(i,r)` at `x` is the
coordinate `x(i,p)`, for `{p, q, r} = {0, 1, 2}`. -/
lemma layerCubic_second_diff (x : (Fin m × Fin 3) ⊕ A → F2) (i : Fin m) (p q r : Fin 3)
    (hpqr : (p = 0 ∧ q = 1 ∧ r = 2) ∨ (p = 1 ∧ q = 0 ∧ r = 2) ∨ (p = 2 ∧ q = 0 ∧ r = 1)) :
    let eq : (Fin m × Fin 3) ⊕ A → F2 := Pi.single (Sum.inl (i, q)) 1
    let er : (Fin m × Fin 3) ⊕ A → F2 := Pi.single (Sum.inl (i, r)) 1
    layerCubic m A x + layerCubic m A (eq + x) + layerCubic m A (er + x) +
      layerCubic m A (eq + er + x) = x (Sum.inl (i, p)) := by
  intro eq er
  simp only [layerCubic, ← Finset.sum_add_distrib]
  rw [Finset.sum_eq_single i]
  · rcases hpqr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    · simp only [eq, er, Pi.add_apply, Pi.single_apply, Sum.inl.injEq, Prod.mk.injEq, true_and]
      simp only [show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
        show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
        show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ite_true, ite_false,
        zero_add, add_zero]
      generalize x (Sum.inl (i, 0)) = a; generalize x (Sum.inl (i, 1)) = b
      generalize x (Sum.inl (i, 2)) = c
      revert a b c; decide
  · intro i' _ hi'
    simp only [eq, er, Pi.add_apply, Pi.single_apply, Sum.inl.injEq, Prod.mk.injEq, hi',
      false_and, ite_false, zero_add]
    generalize x (Sum.inl (i', 0)) * x (Sum.inl (i', 1)) * x (Sum.inl (i', 2)) = a
    revert a; decide
  · simp

omit [DecidableEq A] in
lemma cczState_of_zero {t : (Fin m × Fin 3) ⊕ A → F2} (ht : ∀ a, t (Sum.inr a) = 0) :
    cczState m A t = sgn (layerCubic m A t) := by
  simp [cczState, ht, sgn]

/-- **The stabilizer group of `CCZ^{⊗m}|+⟩ ⊗ |0⟩`**: an operator fixing it has no `X` part,
no `Z` on the data qubits, and trivial phase. In particular the state has stabilizer nullity
`3m` (arXiv:1904.01124, Section 3, for `CCZ`). -/
theorem mem_stab_cczState {P : Pauli ((Fin m × Fin 3) ⊕ A)} (hP : P ∈ stab (cczState m A)) :
    P.x = 0 ∧ (∀ d, P.z (Sum.inl d) = 0) ∧ P.phase = 0 := by
  have key : ∀ t, Complex.I ^ P.phase.val * (-1) ^ (P.z ⬝ᵥ (t + P.x)).val * cczState m A (t + P.x) =
      cczState m A t := fun t => by rw [← pauli_mulVec_apply, mem_stab.mp hP]
  have hI : Complex.I ^ P.phase.val ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  -- no `X` on the ancillas
  have hxA : ∀ a, P.x (Sum.inr a) = 0 := by
    let t0 : (Fin m × Fin 3) ⊕ A → F2 := Sum.elim 0 (fun a => P.x (Sum.inr a))
    have h0 : ∀ a, (t0 + P.x) (Sum.inr a) = 0 := by
      intro a; simp only [Pi.add_apply, t0, Sum.elim_inr]
      generalize P.x (Sum.inr a) = z; revert z; decide
    have hne : cczState m A t0 ≠ 0 := by
      rw [← key t0, cczState_of_zero h0]
      exact mul_ne_zero (mul_ne_zero hI (pow_ne_zero _ (by norm_num))) (sgn_ne_zero _)
    intro a
    by_contra hxa
    apply hne
    have : ¬ ∀ a, t0 (Sum.inr a) = 0 := fun h => hxa (by simpa [t0] using h a)
    simp [cczState, this]
  -- the phase function on the data
  set G : ((Fin m × Fin 3) ⊕ A → F2) → F2 := fun t =>
    layerCubic m A t + P.z ⬝ᵥ (t + P.x) + layerCubic m A (t + P.x)
  have hG : ∀ t, (∀ a, t (Sum.inr a) = 0) → Complex.I ^ P.phase.val = sgn (G t) := by
    intro t ht
    have ht' : ∀ a, (t + P.x) (Sum.inr a) = 0 := by
      intro a; simp [ht a, hxA a]
    have e := key t
    rw [cczState_of_zero ht', cczState_of_zero ht] at e
    have e2 : Complex.I ^ P.phase.val =
        sgn (layerCubic m A t) * (sgn (P.z ⬝ᵥ (t + P.x)) * sgn (layerCubic m A (t + P.x))) := by
      rw [← e]
      unfold sgn
      have h1 := sgn_mul_self (P.z ⬝ᵥ (t + P.x))
      have h2 := sgn_mul_self (layerCubic m A (t + P.x))
      unfold sgn at h1 h2
      linear_combination (-(Complex.I ^ P.phase.val)) * ((-1) ^ (P.z ⬝ᵥ (t + P.x)).val *
        (-1) ^ (P.z ⬝ᵥ (t + P.x)).val) * h2 - (Complex.I ^ P.phase.val) * h1
    rw [e2, ← sgn_add, ← sgn_add]
    simp only [G, add_assoc]
  have hGconst : ∀ t, (∀ a, t (Sum.inr a) = 0) → G t = G 0 :=
    fun t ht => sgn_injective ((hG t ht).symm.trans (hG 0 (fun _ => rfl)))
  -- no `X` on the data
  have hxD : ∀ i (p q r : Fin 3), ((p = 0 ∧ q = 1 ∧ r = 2) ∨ (p = 1 ∧ q = 0 ∧ r = 2) ∨
      (p = 2 ∧ q = 0 ∧ r = 1)) → P.x (Sum.inl (i, p)) = 0 := by
    intro i p q r hpqr
    have hF0 := layerCubic_second_diff (A := A) 0 i p q r hpqr
    have hFx := layerCubic_second_diff (A := A) P.x i p q r hpqr
    simp only at hF0 hFx
    set eq : (Fin m × Fin 3) ⊕ A → F2 := Pi.single (Sum.inl (i, q)) 1
    set er : (Fin m × Fin 3) ⊕ A → F2 := Pi.single (Sum.inl (i, r)) 1
    have hz : ∀ v : (Fin m × Fin 3) ⊕ A → F2, (∀ a, v (Sum.inr a) = 0) →
        ∀ a, (v : _ → F2) (Sum.inr a) = 0 := fun v hv => hv
    have h0 : ∀ a, (0 : (Fin m × Fin 3) ⊕ A → F2) (Sum.inr a) = 0 := fun _ => rfl
    have hq : ∀ a, eq (Sum.inr a) = 0 := fun a => by simp [eq]
    have hr : ∀ a, er (Sum.inr a) = 0 := fun a => by simp [er]
    have hqr : ∀ a, (eq + er) (Sum.inr a) = 0 := fun a => by simp [eq, er]
    have e1 := hGconst eq hq
    have e2 := hGconst er hr
    have e3 := hGconst (eq + er) hqr
    have hsum : G 0 + G eq + G er + G (eq + er) = 0 := by
      rw [e1, e2, e3]; generalize G 0 = g; revert g; decide
    simp only [add_zero, Pi.zero_apply] at hF0
    simp only [G, zero_add, dotProduct_add, dotProduct_zero] at hsum
    generalize P.x (Sum.inl (i, p)) = xp at hFx ⊢
    generalize layerCubic m A eq = a1 at hsum hF0
    generalize layerCubic m A er = a2 at hsum hF0
    generalize layerCubic m A (eq + er) = a3 at hsum hF0
    generalize layerCubic m A 0 = a4 at hsum hF0
    generalize layerCubic m A P.x = b1 at hsum hFx
    generalize layerCubic m A (eq + P.x) = b2 at hsum hFx
    generalize layerCubic m A (er + P.x) = b3 at hsum hFx
    generalize layerCubic m A (eq + er + P.x) = b4 at hsum hFx
    generalize P.z ⬝ᵥ eq = c1 at hsum
    generalize P.z ⬝ᵥ er = c2 at hsum
    generalize P.z ⬝ᵥ P.x = c3 at hsum
    revert a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 xp
    decide
  have hx : P.x = 0 := by
    funext w
    rcases w with ⟨i, p⟩ | a
    · fin_cases p
      · exact hxD i 0 1 2 (Or.inl ⟨rfl, rfl, rfl⟩)
      · exact hxD i 1 0 2 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      · exact hxD i 2 0 1 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
    · exact hxA a
  have hGx : ∀ t, G t = P.z ⬝ᵥ t := by
    intro t
    simp only [G, hx, add_zero]
    generalize layerCubic m A t = a; generalize P.z ⬝ᵥ t = b; revert a b; decide
  have hz : ∀ d, P.z (Sum.inl d) = 0 := by
    intro d
    have := hGconst (Pi.single (Sum.inl d) 1) (fun a => by simp)
    rw [hGx, hGx, dotProduct_single, mul_one, dotProduct_zero] at this
    exact this
  refine ⟨hx, hz, I_pow_eq_one ?_⟩
  rw [hG 0 (fun _ => rfl), hGx, dotProduct_zero, sgn_zero]

/-- The stabilizer group of `CCZ^{⊗m}|+⟩ ⊗ |0⟩^A` has at most `2^{|A|}` elements. -/
theorem card_stab_cczState : Nat.card (stab (cczState m A)) ≤ 2 ^ Fintype.card A := by
  let f : stab (cczState m A) → (A → F2) := fun P a =>
    (P : Pauli ((Fin m × Fin 3) ⊕ A)).z (Sum.inr a)
  have hf : Function.Injective f := by
    intro P P' h
    obtain ⟨hx, hz, hc⟩ := mem_stab_cczState P.property
    obtain ⟨hx', hz', hc'⟩ := mem_stab_cczState P'.property
    apply Subtype.ext
    apply GenPauli.ext
    · rw [hx, hx']
    · funext w
      rcases w with d | a
      · rw [hz d, hz' d]
      · exact congrFun h a
    · rw [hc, hc']
  have := Nat.card_le_card_of_injective f hf
  simpa [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card] using this

/-- **Postselected Clifford+`T` computations need `3m` `T` gates for `m` `CCZ` gates**
(Beverland, Campbell, Howard, Kliuchnikov, arXiv:1904.01124, stabilizer nullity bound with
`ν(CCZ) = 3`; Jiang and Wang). Let a list of operations on data qubits `Fin m × Fin 3` and
ancillas `A` (Clifford gates of the library, gates `T^k = diag(1, ω^k)`, and postselected
measurements of Hermitian Pauli operators) map `|0…0⟩` to a nonzero multiple of
`CCZ^{⊗m} |+⟩^{⊗3m} ⊗ |0⟩^A`. Then it contains at least `3m` gates `T^k`.

This covers every branch of an adaptive computation with measurements and feedforward that
implements `CCZ^{⊗m}` and returns its ancillas to `|0⟩` (applied to `H^{⊗3m}|0⟩`). Gates `T^k`
with `k` even are counted too; they can be replaced by library Clifford gates. -/
theorem cczLayer_numT_ge (L : List (Op ((Fin m × Fin 3) ⊕ A))) {c : ℂ} (hc : c ≠ 0)
    (hL : runOps L (Pi.single 0 1) = c • cczState m A) : 3 * m ≤ numT L := by
  have hψ : cczState m A ≠ 0 := by
    intro h
    have := congrFun h 0
    simp [cczState, layerCubic] at this
  have hne : runOps L (Pi.single 0 1) ≠ 0 := by
    rw [hL]; exact smul_ne_zero hc hψ
  have h1 := card_stab_runOps L _ hne
  rw [hL, stab_smul hc] at h1
  have h0 := card_stab_ket0 (ι := (Fin m × Fin 3) ⊕ A)
  have h2 := card_stab_cczState (m := m) (A := A)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h0
  have key : 2 ^ (m * 3) * 2 ^ Fintype.card A ≤ 2 ^ numT L * 2 ^ Fintype.card A := by
    rw [← pow_add]
    calc 2 ^ (m * 3 + Fintype.card A) ≤ _ := h0
      _ ≤ _ := h1
      _ ≤ 2 ^ numT L * 2 ^ Fintype.card A := Nat.mul_le_mul_left _ h2
  have key' : 2 ^ (m * 3) ≤ 2 ^ numT L :=
    Nat.le_of_mul_le_mul_right key (by positivity)
  have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp key'
  omega

end TCount

namespace TCount

open Matrix Pauli

open Finset

/-! ### A generic endgame, and the `T` and multi-controlled-`Z` states -/

section Generic

variable {D A : Type*} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]

/-- If every stabilizer of `Ψ` has no `X` part, no `Z` on the data `D` and trivial phase, then
any postselected Clifford+`T` computation preparing a multiple of `Ψ` from `|0…0⟩` uses at
least `|D|` gates `T^k`: `Ψ` has stabilizer nullity `|D|`. -/
theorem numT_ge_of_stab {Ψ : (D ⊕ A → F2) → ℂ} (hΨ : Ψ ≠ 0)
    (hstab : ∀ P ∈ stab Ψ, P.x = 0 ∧ (∀ d, P.z (Sum.inl d) = 0) ∧ P.phase = 0)
    (L : List (Op (D ⊕ A))) {c : ℂ} (hc : c ≠ 0) (hL : runOps L (Pi.single 0 1) = c • Ψ) :
    Fintype.card D ≤ numT L := by
  have hcard : Nat.card (stab Ψ) ≤ 2 ^ Fintype.card A := by
    let f : stab Ψ → (A → F2) := fun P a => (P : Pauli (D ⊕ A)).z (Sum.inr a)
    have hf : Function.Injective f := by
      intro P P' h
      obtain ⟨hx, hz, hc⟩ := hstab P P.property
      obtain ⟨hx', hz', hc'⟩ := hstab P' P'.property
      apply Subtype.ext
      apply GenPauli.ext
      · rw [hx, hx']
      · funext w
        rcases w with d | a
        · rw [hz d, hz' d]
        · exact congrFun h a
      · rw [hc, hc']
    have := Nat.card_le_card_of_injective f hf
    simpa [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card] using this
  have hne : runOps L (Pi.single 0 1) ≠ 0 := by rw [hL]; exact smul_ne_zero hc hΨ
  have h1 := card_stab_runOps L _ hne
  rw [hL, stab_smul hc] at h1
  have h0 := card_stab_ket0 (ι := D ⊕ A)
  rw [Fintype.card_sum] at h0
  have key : 2 ^ Fintype.card D * 2 ^ Fintype.card A ≤ 2 ^ numT L * 2 ^ Fintype.card A := by
    rw [← pow_add]
    calc 2 ^ (Fintype.card D + Fintype.card A) ≤ _ := h0
      _ ≤ _ := h1
      _ ≤ 2 ^ numT L * 2 ^ Fintype.card A := Nat.mul_le_mul_left _ hcard
  have key' : 2 ^ Fintype.card D ≤ 2 ^ numT L :=
    Nat.le_of_mul_le_mul_right key (by positivity)
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp key'

/-- The key equation for a stabilizer `P` of `Ψ`: `i^k (-1)^{z·(t+x)} Ψ(t + x) = Ψ(t)`. -/
lemma stab_key {Ψ : (D ⊕ A → F2) → ℂ} {P : Pauli (D ⊕ A)} (hP : P ∈ stab Ψ) (t : D ⊕ A → F2) :
    Complex.I ^ P.phase.val * (-1) ^ (P.z ⬝ᵥ (t + P.x)).val * Ψ (t + P.x) = Ψ t := by
  rw [← pauli_mulVec_apply, mem_stab.mp hP]

/-- If `Ψ` vanishes off `|·⟩|0⟩` and is nonzero on all of `|·⟩|0⟩`, its stabilizers have no
`X` on the ancillas. -/
lemma stab_x_anc {Ψ : (D ⊕ A → F2) → ℂ}
    (hsupp : ∀ t, Ψ t ≠ 0 ↔ ∀ a, t (Sum.inr a) = 0) {P : Pauli (D ⊕ A)} (hP : P ∈ stab Ψ) :
    ∀ a, P.x (Sum.inr a) = 0 := by
  let t0 : D ⊕ A → F2 := Sum.elim 0 (fun a => P.x (Sum.inr a))
  have h0 : ∀ a, (t0 + P.x) (Sum.inr a) = 0 := by
    intro a; simp only [Pi.add_apply, t0, Sum.elim_inr]
    generalize P.x (Sum.inr a) = z; revert z; decide
  have hne : Ψ t0 ≠ 0 := by
    rw [← stab_key hP t0]
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) (pow_ne_zero _
      (by norm_num))) ((hsupp _).mpr h0)
  intro a
  have := (hsupp t0).mp hne a
  simpa [t0] using this

variable (D A) in
/-- The unnormalized state `C^{n-1}Z |+⟩^{⊗n} ⊗ |0⟩^A` on data `D`. -/
noncomputable def mczState : (D ⊕ A → F2) → ℂ := fun t =>
  if ∀ a, t (Sum.inr a) = 0 then sgn (∏ d, t (Sum.inl d)) else 0

omit [DecidableEq D] [DecidableEq A] in
lemma mczState_supp (t : D ⊕ A → F2) :
    mczState D A t ≠ 0 ↔ ∀ a, t (Sum.inr a) = 0 := by
  unfold mczState
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => sgn_ne_zero _⟩
  · exact ⟨fun h' => absurd rfl h', fun h' => absurd h' h⟩

/-- **The multi-controlled-`Z` state has stabilizer nullity `n`** for `n ≥ 3` data qubits
(arXiv:1904.01124, Section 3). -/
theorem mem_stab_mczState (h3 : 3 ≤ Fintype.card D) {P : Pauli (D ⊕ A)}
    (hP : P ∈ stab (mczState D A)) :
    P.x = 0 ∧ (∀ d, P.z (Sum.inl d) = 0) ∧ P.phase = 0 := by
  have hxA := stab_x_anc mczState_supp hP
  set f : (D ⊕ A → F2) → F2 := fun t => ∏ d, t (Sum.inl d)
  have hval : ∀ t, (∀ a, t (Sum.inr a) = 0) → mczState D A t = sgn (f t) := by
    intro t ht; simp [mczState, ht, f]
  set G : (D ⊕ A → F2) → F2 := fun t => f t + P.z ⬝ᵥ (t + P.x) + f (t + P.x)
  have hG : ∀ t, (∀ a, t (Sum.inr a) = 0) → Complex.I ^ P.phase.val = sgn (G t) := by
    intro t ht
    have ht' : ∀ a, (t + P.x) (Sum.inr a) = 0 := by intro a; simp [ht a, hxA a]
    have e := stab_key hP t
    rw [hval _ ht', hval _ ht] at e
    have e2 : Complex.I ^ P.phase.val =
        sgn (f t) * (sgn (P.z ⬝ᵥ (t + P.x)) * sgn (f (t + P.x))) := by
      rw [← e]
      unfold sgn
      have h1 := sgn_mul_self (P.z ⬝ᵥ (t + P.x))
      have h2 := sgn_mul_self (f (t + P.x))
      unfold sgn at h1 h2
      linear_combination (-(Complex.I ^ P.phase.val)) * ((-1) ^ (P.z ⬝ᵥ (t + P.x)).val *
        (-1) ^ (P.z ⬝ᵥ (t + P.x)).val) * h2 - (Complex.I ^ P.phase.val) * h1
    rw [e2, ← sgn_add, ← sgn_add]
    simp only [G, add_assoc]
  have hGconst : ∀ t, (∀ a, t (Sum.inr a) = 0) → G t = G 0 :=
    fun t ht => sgn_injective ((hG t ht).symm.trans (hG 0 (fun _ => rfl)))
  -- no `X` on the data
  have hxD : ∀ p, P.x (Sum.inl p) = 0 := by
    intro p
    by_contra hxp
    have hxp1 : P.x (Sum.inl p) = 1 := by
      generalize P.x (Sum.inl p) = z at hxp ⊢; revert z; decide
    -- two more data qubits
    obtain ⟨q, r, hpq, hpr, hqr⟩ : ∃ q r : D, p ≠ q ∧ p ≠ r ∧ q ≠ r := by
      have : 1 < (univ.erase p).card := by rw [card_erase_of_mem (mem_univ p)]; simp; omega
      obtain ⟨q, hq, r, hr, hqr⟩ := one_lt_card.mp this
      exact ⟨q, r, (ne_of_mem_erase hq).symm, (ne_of_mem_erase hr).symm, hqr⟩
    let b : D ⊕ A → F2 := Sum.elim (fun d => if d = p ∨ d = q ∨ d = r then 0
      else 1 + P.x (Sum.inl d)) 0
    let eq : D ⊕ A → F2 := Pi.single (Sum.inl q) 1
    let er : D ⊕ A → F2 := Pi.single (Sum.inl r) 1
    have hb0 : ∀ a, b (Sum.inr a) = 0 := fun a => rfl
    have hT0 : ∀ u : D ⊕ A → F2, (∀ a, u (Sum.inr a) = 0) → ∀ a, (b + u) (Sum.inr a) = 0 := by
      intro u hu a; simp [hb0 a, hu a]
    have hq0 : ∀ a, eq (Sum.inr a) = 0 := fun a => by simp [eq]
    have hr0 : ∀ a, er (Sum.inr a) = 0 := fun a => by simp [er]
    have hqr0 : ∀ a, (eq + er) (Sum.inr a) = 0 := fun a => by simp [eq, er]
    have e0 := hGconst b hb0
    have e1 := hGconst (b + eq) (hT0 _ hq0)
    have e2 := hGconst (b + er) (hT0 _ hr0)
    have e3 := hGconst (b + (eq + er)) (hT0 _ hqr0)
    -- the product restricted to `p, q, r`
    have hprod : ∀ y : D ⊕ A → F2, (∀ d, d ≠ p → d ≠ q → d ≠ r → y (Sum.inl d) = 1) →
        f y = y (Sum.inl p) * y (Sum.inl q) * y (Sum.inl r) := by
      intro y hy
      simp only [f]
      rw [← prod_subset (subset_univ ({p, q, r} : Finset D))]
      · rw [prod_insert (by simp [hpq, hpr]), prod_pair hqr, mul_assoc]
      · intro d _ hd
        simp only [mem_insert, mem_singleton, not_or] at hd
        exact hy d hd.1 hd.2.1 hd.2.2
    -- `f` vanishes at the points `b + u`, since their coordinate `p` is `0`
    have hfb : ∀ u : D ⊕ A → F2, u (Sum.inl p) = 0 → f (b + u) = 0 := by
      intro u hu
      simp only [f]
      apply prod_eq_zero (mem_univ p)
      simp [b, hu]
    have hfbx : ∀ u : D ⊕ A → F2, u (Sum.inl p) = 0 →
        (∀ d, d ≠ p → d ≠ q → d ≠ r → u (Sum.inl d) = 0) →
        f (b + u + P.x) =
          (u (Sum.inl q) + P.x (Sum.inl q)) * (u (Sum.inl r) + P.x (Sum.inl r)) := by
      intro u hup hud
      rw [hprod]
      · simp only [Pi.add_apply, b, Sum.elim_inl, hup, hxp1, true_or, or_true, ite_true,
          zero_add, one_mul]
      · intro d h1 h2 h3
        simp only [Pi.add_apply, b, Sum.elim_inl, h1, h2, h3, or_self, ite_false, hud d h1 h2 h3,
          add_zero]
        generalize P.x (Sum.inl d) = z; revert z; decide
    have u0 := hfbx 0 rfl (fun _ _ _ _ => rfl)
    have u1 := hfbx eq (by simp [eq, Ne.symm hpq]) (fun d h1 h2 h3 => by simp [eq, h2])
    have u2 := hfbx er (by simp [er, Ne.symm hpr]) (fun d h1 h2 h3 => by simp [er, h3])
    have u3 := hfbx (eq + er) (by simp [eq, er, Ne.symm hpq, Ne.symm hpr])
      (fun d h1 h2 h3 => by simp [eq, er, h2, h3])
    have f0 := hfb 0 rfl
    have f1 := hfb eq (by simp [eq, Ne.symm hpq])
    have f2 := hfb er (by simp [er, Ne.symm hpr])
    have f3 := hfb (eq + er) (by simp [eq, er, Ne.symm hpq, Ne.symm hpr])
    simp only [add_zero] at u0 f0
    generalize G 0 = g at e0 e1 e2 e3
    simp only [G, dotProduct_add] at e0 e1 e2 e3
    rw [f0, u0] at e0
    rw [f1, u1] at e1
    rw [f2, u2] at e2
    rw [f3, u3] at e3
    simp only [eq, er, Pi.add_apply, Pi.single_eq_same, Pi.single_apply, Sum.inl.injEq,
      Ne.symm hqr, hqr, ite_false, add_zero, zero_add, Pi.zero_apply] at e0 e1 e2 e3
    generalize P.z ⬝ᵥ b = zb at e0 e1 e2 e3
    generalize P.z ⬝ᵥ P.x = zx at e0 e1 e2 e3
    generalize P.z ⬝ᵥ Pi.single (Sum.inl q) 1 = zq at e1 e3
    generalize P.z ⬝ᵥ Pi.single (Sum.inl r) 1 = zr at e2 e3
    generalize P.x (Sum.inl q) = xq at e0 e1 e2 e3
    generalize P.x (Sum.inl r) = xr at e0 e1 e2 e3
    revert g zb zx zq zr xq xr
    decide
  have hx : P.x = 0 := by
    funext w
    rcases w with d | a
    · exact hxD d
    · exact hxA a
  have hGx : ∀ t, G t = P.z ⬝ᵥ t := by
    intro t
    simp only [G, hx, add_zero]
    generalize f t = a; generalize P.z ⬝ᵥ t = c; revert a c; decide
  have hz : ∀ d, P.z (Sum.inl d) = 0 := by
    intro d
    have := hGconst (Pi.single (Sum.inl d) 1) (fun a => by simp)
    rw [hGx, hGx, dotProduct_single, mul_one, dotProduct_zero] at this
    exact this
  refine ⟨hx, hz, I_pow_eq_one ?_⟩
  rw [hG 0 (fun _ => rfl), hGx, dotProduct_zero, sgn_zero]

/-- **Postselected Clifford+`T` computations need `n` `T` gates for a multi-controlled `Z` on
`n ≥ 3` qubits** (arXiv:1904.01124, stabilizer nullity of `C^{n-1}Z`), counting gates `T^k`. -/
theorem mcz_numT_ge (h3 : 3 ≤ Fintype.card D) (L : List (Op (D ⊕ A))) {c : ℂ} (hc : c ≠ 0)
    (hL : runOps L (Pi.single 0 1) = c • mczState D A) : Fintype.card D ≤ numT L := by
  have hΨ : mczState D A ≠ 0 := by
    intro h
    have := (mczState_supp (D := D) (A := A) 0).mpr (fun _ => rfl)
    exact this (congrFun h 0)
  exact numT_ge_of_stab hΨ (fun P hP => mem_stab_mczState h3 hP) L hc hL

lemma omega8_sq : ω8 ^ 2 = Complex.I := by
  rw [ω8, ← Complex.exp_natCast_mul]
  have : ((2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 8) = Real.pi / 2 * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_mul_I]
  simp

lemma omega8_four : ω8 ^ 4 = -1 := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, omega8_sq, Complex.I_sq]

lemma I_pow_eq_omegaPow (c : ZMod 4) : Complex.I ^ c.val = omegaPow (2 * (c.val : ZMod 8)) := by
  rw [omegaPow, ← omega8_sq, ← pow_mul]
  rw [← ω8_pow_mod]
  congr 1
  fin_cases c <;> rfl

lemma neg_one_pow_eq_omegaPow (a : F2) : (-1 : ℂ) ^ a.val = omegaPow (four a) := by
  rw [omegaPow, ← omega8_four, ← pow_mul]
  rw [← ω8_pow_mod (4 * a.val)]
  congr 1
  rcases F2_cases a with rfl | rfl <;> rfl

variable (D A) in
/-- The unnormalized state `T^{⊗n} |+⟩^{⊗n} ⊗ |0⟩^A`: `|x⟩|0⟩ ↦ ω^{|x|}`. -/
noncomputable def tState : (D ⊕ A → F2) → ℂ := fun t =>
  if ∀ a, t (Sum.inr a) = 0 then omegaPow (∑ d, bitZ8 (t (Sum.inl d))) else 0

omit [DecidableEq D] [DecidableEq A] in
lemma tState_supp (t : D ⊕ A → F2) :
    tState D A t ≠ 0 ↔ ∀ a, t (Sum.inr a) = 0 := by
  unfold tState
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => by simp [omegaPow, ω8, Complex.exp_ne_zero]⟩
  · exact ⟨fun h' => absurd rfl h', fun h' => absurd h' h⟩

/-- **The state `|T⟩^{⊗n}` has stabilizer nullity `n`.** -/
theorem mem_stab_tState {P : Pauli (D ⊕ A)} (hP : P ∈ stab (tState D A)) :
    P.x = 0 ∧ (∀ d, P.z (Sum.inl d) = 0) ∧ P.phase = 0 := by
  have hxA := stab_x_anc tState_supp hP
  set wt : (D ⊕ A → F2) → ZMod 8 := fun t => ∑ d, bitZ8 (t (Sum.inl d))
  have heq : ∀ t, (∀ a, t (Sum.inr a) = 0) →
      2 * (P.phase.val : ZMod 8) + four (P.z ⬝ᵥ (t + P.x)) + wt (t + P.x) = wt t := by
    intro t ht
    have ht' : ∀ a, (t + P.x) (Sum.inr a) = 0 := by intro a; simp [ht a, hxA a]
    have e := stab_key hP t
    simp only [tState, ht, ht', implies_true, ite_true] at e
    rw [I_pow_eq_omegaPow, neg_one_pow_eq_omegaPow, ← omegaPow_add, ← omegaPow_add] at e
    exact omegaPow_injective e
  have hxD : ∀ j, P.x (Sum.inl j) = 0 := by
    intro j
    by_contra hxj
    have hxj1 : P.x (Sum.inl j) = 1 := by
      generalize P.x (Sum.inl j) = z at hxj ⊢; revert z; decide
    have e0 := heq 0 (fun _ => rfl)
    have e1 := heq (Pi.single (Sum.inl j) (1 : F2)) (fun a => by simp)
    have hb1 : bitZ8 1 = 1 := by decide
    have hb0 : bitZ8 0 = 0 := by decide
    have hw1 : wt (Pi.single (Sum.inl j) (1 : F2)) = 1 := by
      change ∑ d, bitZ8 ((Pi.single (Sum.inl j) (1 : F2) : D ⊕ A → F2) (Sum.inl d)) = 1
      rw [sum_eq_single j]
      · simp [hb1]
      · intro d _ hd; simp [hd, hb0]
      · simp
    have hwx : wt ((Pi.single (Sum.inl j) (1 : F2) : D ⊕ A → F2) + P.x) = wt P.x - 1 := by
      change ∑ d, bitZ8 (((Pi.single (Sum.inl j) (1 : F2) : D ⊕ A → F2) + P.x) (Sum.inl d)) =
        ∑ d, bitZ8 (P.x (Sum.inl d)) - 1
      rw [← sum_erase_add _ _ (mem_univ j), ← sum_erase_add _ _ (mem_univ j)]
      have : ∑ d ∈ univ.erase j,
          bitZ8 (((Pi.single (Sum.inl j) (1 : F2) : D ⊕ A → F2) + P.x) (Sum.inl d)) =
          ∑ d ∈ univ.erase j, bitZ8 (P.x (Sum.inl d)) := by
        refine sum_congr rfl fun d hd => ?_
        simp [ne_of_mem_erase hd]
      rw [this]
      simp only [Pi.add_apply, Pi.single_eq_same, hxj1]
      rw [show (1 : F2) + 1 = 0 from rfl, hb0, hb1]; ring
    rw [zero_add] at e0
    rw [hw1, hwx] at e1
    have hw0 : wt 0 = 0 := by simp [wt, bitZ8]
    rw [hw0] at e0
    generalize wt P.x = W at e0 e1
    generalize P.z ⬝ᵥ P.x = a at e0
    generalize P.z ⬝ᵥ (Pi.single (Sum.inl j) 1 + P.x) = b at e1
    generalize (P.phase.val : ZMod 8) = cc at e0 e1
    revert W a b cc
    decide
  have hx : P.x = 0 := by
    funext w
    rcases w with d | a
    · exact hxD d
    · exact hxA a
  have hz0 : 2 * (P.phase.val : ZMod 8) = 0 := by
    have := heq 0 (fun _ => rfl)
    simpa [hx, four, bitZ8] using this
  refine ⟨hx, fun d => ?_, ?_⟩
  · have := heq (Pi.single (Sum.inl d) 1) (fun a => by simp)
    rw [hx, add_zero, hz0, zero_add, add_eq_right, dotProduct_single, mul_one] at this
    have h4 : ∀ z : F2, four z = 0 → z = 0 := by decide
    exact h4 _ this
  · have hv := P.phase.val_lt
    have : ∀ v : ℕ, v < 4 → 2 * (v : ZMod 8) = 0 → v = 0 := by decide
    have := this _ hv hz0
    exact (ZMod.val_eq_zero _).mp this

/-- **Postselected Clifford+`T` computations need `n` `T` gates to prepare `|T⟩^{⊗n}`**
(arXiv:1904.01124, stabilizer nullity of `|T⟩`). -/
theorem tState_numT_ge (L : List (Op (D ⊕ A))) {c : ℂ} (hc : c ≠ 0)
    (hL : runOps L (Pi.single 0 1) = c • tState D A) : Fintype.card D ≤ numT L := by
  have hΨ : tState D A ≠ 0 := by
    intro h
    have := (tState_supp (D := D) (A := A) 0).mpr (fun _ => rfl)
    exact this (congrFun h 0)
  exact numT_ge_of_stab hΨ (fun P hP => mem_stab_tState hP) L hc hL

end Generic

end TCount
