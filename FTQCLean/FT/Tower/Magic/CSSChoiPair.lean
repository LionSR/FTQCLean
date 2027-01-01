/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.CliffordT.CliffordBridge

/-!
# Encoded magic pairs from a CSS Choi state and a raw magic state

Gottesman (`arXiv:1310.2984v3`, Section 6, lines 441–449) teleports a logical gate `U` through
the encoded ancilla `(1 ⊗ U)|Φ⟩`; for the `T` gate this ancilla is a magic state, not a
stabilizer state, and the source prepares it in a concatenated code (l.447–449). This file gives
the state-level identity behind a different preparation, which is this library's construction and
not the source's: the ancilla is obtained from a CSS state, which the existing Clifford towers
prepare, and one raw one-qubit magic state, by a junction of four physical locations.

Let `V` be a binary code on the qubits `R` and `w` a vector, read as the linear form
`u ↦ w · u`. The **Choi code** `choiCode V w` on `R ⊕ Unit` is the graph `{(u, w · u) : u ∈ V}`;
its CSS state is `∑_y G|y⟩ ⊗ |y⟩` up to normalization, where `G|y⟩` is the normalized uniform
superposition of the words `u ∈ V` with `w · u = y`. The state `cosetRho V w τ = G τ G†` is a
one-qubit state `τ` encoded in this way.

The junction: a raw qubit `m` in the state `τ`, a controlled-NOT from `m` to the extra qubit
`a'` of the Choi state, a measurement of `X` on `m` (bit `s`) and of `Z` on `a'` (bit `t`). On
phase-point coefficients the controlled-NOT and the two measurements act by moving the point: a
point `(a, b)` of `τ` and a point `(x ⊕ x', z ⊕ z')` of the Choi state give the outcomes
`t = x' + a`, `s = z' + b` and leave the point `(x, z)` on `R`. The coefficient of the
unnormalized state left on `R` at the outcomes `(t, s)` is therefore
`∑_{a,b} c_τ(a, b) c_Choi(x ⊕ (a + t), z ⊕ (b + s))`, and `sum_ppCoef_choiCode` computes it:
it is `1/4` times the coefficient of `cosetRho V w τ` at the point shifted by the logical Pauli
operator `X^{tℓ} Z^{sw}`, for any `ℓ ∈ V` with `w · ℓ = 1`. Every outcome has probability `1/4`
and the encoded state is left up to a known logical Pauli operator.

For a CSS code `C` and a logical qubit `q`, the Choi code is taken over the code `bellXCode C` of
the encoded Bell pairs, with `w = pairLogZ C q` (a logical `Z` on the second block) and
`ℓ = pairLogX C q` (the logical `X` on both blocks). With the raw state `magicRho = T|+⟩⟨+|T†`,
`cosetRho` is the encoded magic pair `cssPairInRho C (teleState T_q)`
(`cssPairInRho_teleState_tGate`), which gives `sum_ppCoef_magicPair`.

## Main definitions

* `FTQCLean.Tower.choiCode`: the graph of a linear form on a code.
* `FTQCLean.Tower.cosetRho`: a one-qubit state encoded along the cosets of a linear form.
* `FTQCLean.Tower.magicRho`: the raw magic state `T|+⟩⟨+|T†`.
* `FTQCLean.Tower.pairLogZ`, `FTQCLean.Tower.pairLogX`: logical `Z` and `X` operators of a
  logical qubit of the encoded Bell pairs.

## Main statements

* `FTQCLean.Tower.mem_choiCode`, `FTQCLean.Tower.mem_dual_choiCode`: the `X` and `Z`
  stabilizers of the Choi state.
* `FTQCLean.Tower.ppCoef_cosetRho`: the coefficients of an encoded one-qubit state.
* `FTQCLean.Tower.sum_ppCoef_choiCode`: the junction identity for an arbitrary one-qubit state.
* `FTQCLean.Tower.cssPairInRho_teleState_tGate`: the encoded `T` pair is `cosetRho` of
  `magicRho`.
* `FTQCLean.Tower.sum_ppCoef_magicPair`: the junction identity for the encoded `T` pair.
-/

open Matrix Finset CSSTower CSSInput PhaseTeleport CircuitMemory

namespace FTQCLean.Tower

/-! ### The Choi code of a linear form and the encoded one-qubit state -/

section Choi

variable {R : Type} [Fintype R] [DecidableEq R]

/-- **The Choi code of a linear form** `u ↦ w · u` on a code `V`: the words of `R ⊕ Unit` whose
restriction `u` to `R` lies in `V` and whose extra bit is `w · u`. Its CSS state is
`∑_y G|y⟩ ⊗ |y⟩` up to normalization, with `G|y⟩` the uniform superposition of the words of `V`
with `w · u = y`. -/
def choiCode (V : LinearCode F2 R) (w : R → F2) : LinearCode F2 (R ⊕ Unit) where
  carrier := {v | (fun r => v (Sum.inl r)) ∈ V ∧ v (Sum.inr ()) = w ⬝ᵥ fun r => v (Sum.inl r)}
  add_mem' {u v} hu hv := by
    refine ⟨V.add_mem hu.1 hv.1, ?_⟩
    simp only [Pi.add_apply]
    rw [hu.2, hv.2, ← dotProduct_add]
    rfl
  zero_mem' := ⟨V.zero_mem, by simp⟩
  smul_mem' c v hv := by
    refine ⟨V.smul_mem c hv.1, ?_⟩
    simp only [Pi.smul_apply]
    rw [hv.2, ← dotProduct_smul]
    rfl

omit [DecidableEq R] in
/-- **The `X` stabilizers of the Choi state**: the words `(u, w · u)` with `u ∈ V`. -/
theorem mem_choiCode {V : LinearCode F2 R} {w : R → F2} {v : R ⊕ Unit → F2} :
    v ∈ choiCode V w ↔
      (fun r => v (Sum.inl r)) ∈ V ∧ v (Sum.inr ()) = w ⬝ᵥ fun r => v (Sum.inl r) :=
  Iff.rfl

omit [DecidableEq R] in
/-- **The `Z` stabilizers of the Choi state**: the words `(z, z')` with `z + z' w ∈ V^⊥`. -/
theorem mem_dual_choiCode {V : LinearCode F2 R} {w : R → F2} {v : R ⊕ Unit → F2} :
    v ∈ (choiCode V w).dual ↔ (fun r => v (Sum.inl r)) + v (Sum.inr ()) • w ∈ V.dual := by
  have key : ∀ u : R → F2, Sum.elim u (fun _ => w ⬝ᵥ u) ⬝ᵥ v =
      u ⬝ᵥ ((fun r => v (Sum.inl r)) + v (Sum.inr ()) • w) := by
    intro u
    rw [dotProduct, Fintype.sum_sum_type, dotProduct_add, dotProduct_smul, dotProduct_comm w]
    simp [dotProduct, mul_comm]
  have hsplit : ∀ v' ∈ choiCode V w,
      v' = Sum.elim (fun r => v' (Sum.inl r)) fun _ => w ⬝ᵥ fun r => v' (Sum.inl r) := by
    intro v' hv'
    funext j
    rcases j with r | j
    · rfl
    · exact hv'.2
  rw [LinearCode.mem_dual, LinearCode.mem_dual]
  constructor
  · intro h u hu
    rw [← key]
    exact h _ ⟨hu, rfl⟩
  · intro h v' hv'
    rw [hsplit v' hv', key]
    exact h _ hv'.1

/-- **A one-qubit state encoded along the cosets of a linear form**: `G τ G†`, where `G|y⟩` is the
normalized uniform superposition of the words `u ∈ V` with `w · u = y`. The entry at `(u, v)` is
`(2 / |V|) τ(w · u, w · v)` for `u, v ∈ V` and `0` otherwise. -/
noncomputable def cosetRho (V : LinearCode F2 R) (w : R → F2)
    (τ : Matrix (Unit → F2) (Unit → F2) ℂ) : Matrix (R → F2) (R → F2) ℂ :=
  Matrix.of fun u v => by
    classical
    exact if u ∈ V ∧ v ∈ V then 2 / (Nat.card V : ℂ) * τ (fun _ => w ⬝ᵥ u) (fun _ => w ⬝ᵥ v)
      else 0

omit [DecidableEq R] in
open scoped Classical in
theorem cosetRho_apply (V : LinearCode F2 R) (w : R → F2) (τ : Matrix (Unit → F2) (Unit → F2) ℂ)
    (u v : R → F2) :
    cosetRho V w τ u v =
      if u ∈ V ∧ v ∈ V then 2 / (Nat.card V : ℂ) * τ (fun _ => w ⬝ᵥ u) (fun _ => w ⬝ᵥ v)
      else 0 :=
  rfl

/-- **The entries of a one-qubit matrix from its coefficients**: `τ(y, y')` is the sum over `b` of
the coefficient of `τ` at `(y', b)` times `(-1)^{b (y + y')}`. -/
theorem unit_apply_eq_sum_ppCoef (τ : Matrix (Unit → F2) (Unit → F2) ℂ) (y y' : F2) :
    τ (fun _ => y) (fun _ => y') =
      ∑ b : Unit → Bool, ppCoef τ (ofF fun _ => y') b * F2.sign ℂ (F2.ofBool (b ()) * (y + y')) :=
        by
  conv_lhs => rw [← sum_ppCoef_smul τ]
  rw [Matrix.sum_apply, Finset.sum_eq_single (ofF fun _ => y')]
  · rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul, ppoB, ppo_apply, toF_ofF, ite_eq_left rfl]
    congr 2
    simp [dotProduct]
  · intro a _ ha
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Matrix.smul_apply, ppoB, ppo_apply, ite_eq_right, smul_zero]
    intro h
    exact ha ((ofF_toF a).symm.trans (congrArg ofF h.symm))
  · simp

open scoped Classical in
/-- **The coefficients of an encoded one-qubit state**: the coefficient of `cosetRho V w τ` at
`(x, z)` is `2^{1-n}` times, for `x ∈ V`, the sum over `b` of the coefficient of `τ` at
`(w · x, b)` over the `b` with `z + b w ∈ V^⊥`, and `0` for `x ∉ V`. -/
theorem ppCoef_cosetRho (V : LinearCode F2 R) (w : R → F2)
    (τ : Matrix (Unit → F2) (Unit → F2) ℂ) (x z : R → Bool) :
    ppCoef (cosetRho V w τ) x z = 2 * ((2 : ℂ) ^ Fintype.card R)⁻¹ *
      if toF x ∈ V then ∑ b : Unit → Bool, ppCoef τ (ofF fun _ => w ⬝ᵥ toF x) b *
        (if toF z + F2.ofBool (b ()) • w ∈ V.dual then 1 else 0) else 0 := by
  classical
  rw [ppCoef]
  by_cases hx : toF x ∈ V
  · have hmem : ∀ u, u + toF x ∈ V ↔ u ∈ V := fun u => V.add_mem_iff_left hx
    have hterm : ∀ u, cosetRho V w τ u (toF x) * F2.sign ℂ (toF z ⬝ᵥ (u + toF x)) =
        2 / (Nat.card V : ℂ) * ∑ b : Unit → Bool, ppCoef τ (ofF fun _ => w ⬝ᵥ toF x) b *
          (if u + toF x ∈ V then F2.sign ℂ ((toF z + F2.ofBool (b ()) • w) ⬝ᵥ (u + toF x)) else 0)
            := by
      intro u
      rw [cosetRho_apply, hmem, unit_apply_eq_sum_ppCoef τ]
      by_cases hu : u ∈ V
      · simp only [hu, hx, and_self, ↓reduceIte, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [add_dotProduct, smul_dotProduct, dotProduct_add, smul_eq_mul, mul_add,
          F2.sign_add]
        ring
      · simp [hu]
    have hsum : ∀ w' : R → F2, ∑ u : R → F2,
        (if u + toF x ∈ V then F2.sign ℂ (w' ⬝ᵥ (u + toF x)) else 0) =
          if w' ∈ V.dual then (Nat.card V : ℂ) else 0 := by
      intro w'
      rw [← sum_code_sg V w']
      exact Fintype.sum_equiv (Equiv.addRight (toF x)) _ _ fun _ => rfl
    rw [Finset.sum_congr rfl fun u _ => hterm u, ← Finset.mul_sum, Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hsum]
    rw [ite_eq_left hx, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h0 := natCard_code_ne_zero V
    split_ifs
    · field_simp
    · simp
  · simp [cosetRho_apply, hx]

/-- **The junction identity** (this library's construction, not Gottesman's: the source,
`arXiv:1310.2984v3`, Section 6, lines 441–449, prepares magic ancillas in a concatenated code).
Let `ℓ ∈ V` with `w · ℓ = 1`. A one-qubit state `τ` on a qubit `m` and the CSS state of the Choi
code `choiCode V w` on `R ⊕ {a'}` are joined by a controlled-NOT from `m` to `a'`, and `X` is
measured on `m` with outcome `s` and `Z` on `a'` with outcome `t`. The coefficient at `(x, z)`
of the unnormalized state left on `R`, the sum over the points `(a, b)` of `τ` of their
coefficient times that of the Choi state at `(x ⊕ (a + t), z ⊕ (b + s))`, is `1/4` times the
coefficient of the encoded state `cosetRho V w τ` at `(x + t ℓ, z + s w)`: every outcome has
probability `1/4` and leaves the encoded state up to the logical Pauli operator `X^{tℓ} Z^{sw}`. -/
theorem sum_ppCoef_choiCode {V : LinearCode F2 R} {w ℓ : R → F2} (hℓ : ℓ ∈ V)
    (hwℓ : w ⬝ᵥ ℓ = 1) (τ : Matrix (Unit → F2) (Unit → F2) ℂ) (t s : Bool) (x z : R → Bool) :
    ∑ a : Unit → Bool, ∑ b : Unit → Bool, ppCoef τ a b *
        ppCoef (cssRho (choiCode V w)) (Sum.elim x (a + fun _ => t))
          (Sum.elim z (b + fun _ => s)) =
      4⁻¹ * ppCoef (cosetRho V w τ) (x + ofF (F2.ofBool t • ℓ)) (z + ofF (F2.ofBool s • w)) := by
  classical
  have hL : ∀ a b : Unit → Bool,
      ppCoef (cssRho (choiCode V w)) (Sum.elim x (a + fun _ => t))
          (Sum.elim z (b + fun _ => s)) =
        if toF x ∈ V ∧ F2.ofBool (a ()) + F2.ofBool t = w ⬝ᵥ toF x ∧
            toF z + (F2.ofBool (b ()) + F2.ofBool s) • w ∈ V.dual
          then ((2 : ℂ) ^ (Fintype.card R + 1))⁻¹ else 0 := by
    intro a b
    rw [ppCoef_cssRho]
    refine if_congr ?_ (by rw [Fintype.card_sum, Fintype.card_unit]) rfl
    rw [toF_elim, toF_elim, mem_choiCode, mem_dual_choiCode]
    simp only [Sum.elim_inl, Sum.elim_inr, toF_apply, Pi.add_apply, bf_add, and_assoc]
    rfl
  have hW : w ⬝ᵥ (toF x + F2.ofBool t • ℓ) = w ⬝ᵥ toF x + F2.ofBool t := by
    rw [dotProduct_add, dotProduct_smul, hwℓ, smul_eq_mul, mul_one]
  simp only [hL]
  rw [ppCoef_cosetRho, toF_add, toF_ofF, toF_add, toF_ofF, V.add_mem_iff_left (V.smul_mem _ hℓ),
    hW]
  by_cases hx : toF x ∈ V
  · rw [ite_eq_left hx]
    set a0 : Unit → Bool := ofF fun _ => w ⬝ᵥ toF x + F2.ofBool t with ha0_def
    have ha0 : F2.ofBool (a0 ()) + F2.ofBool t = w ⬝ᵥ toF x := by
      have h := congrFun (toF_ofF fun _ : Unit => w ⬝ᵥ toF x + F2.ofBool t) ()
      rw [toF_apply] at h
      rw [h, add_assoc, F2.add_self, add_zero]
    rw [Finset.sum_eq_single a0 (fun a _ ha => ?_) (by simp)]
    · rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hd : toF z + (F2.ofBool (b ()) + F2.ofBool s) • w =
        toF z + F2.ofBool s • w + F2.ofBool (b ()) • w := by
        rw [add_smul]
        abel
      simp only [hx, ha0, hd, true_and]
      split_ifs
      · ring
      · simp
    · refine Finset.sum_eq_zero fun b _ => ?_
      rw [ite_eq_right, mul_zero]
      rintro ⟨-, h, -⟩
      refine ha ((ofF_toF a).symm.trans (congrArg ofF (funext fun u => ?_)))
      cases u
      rw [toF_apply, ← h, add_assoc, F2.add_self, add_zero]
  · simp [hx]

end Choi

/-! ### The encoded magic pair of a CSS code -/

section Pair

variable {Q : Type} [Fintype Q] [DecidableEq Q] (C : CSSCode Q)

/-- **The raw magic state** `|A⟩⟨A|`, `|A⟩ = T|+⟩`, on one qubit: the state `|+⟩⟨+|` (the CSS
state of the full code) conjugated by the `T` gate. -/
noncomputable def magicRho : Matrix (Unit → F2) (Unit → F2) ℂ :=
  Clifford.tGate () * cssRho ⊤ * (Clifford.tGate ())ᴴ

/-- **The entries of the raw magic state**: `1/2` times the `T` phase of the row times the
conjugate `T` phase of the column. -/
theorem magicRho_apply (y y' : Unit → F2) :
    magicRho y y' = 2⁻¹ *
      (Complex.exp ((-1 : ℂ) ^ ((y ()).val + 1) * ((Real.pi / 8 : ℝ) : ℂ) * Complex.I) *
        star (Complex.exp ((-1 : ℂ) ^ ((y' ()).val + 1) * ((Real.pi / 8 : ℝ) : ℂ) *
          Complex.I))) := by
  classical
  have hcard : (Nat.card (⊤ : LinearCode F2 Unit) : ℂ) = 2 := by
    rw [Nat.card_congr Submodule.topEquiv.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun,
      ZMod.card, Fintype.card_unit]
    norm_num
  rw [magicRho, Clifford.tGate, Clifford.rot_eq_diagonal, diagonal_conjTranspose, mul_diagonal,
    diagonal_mul, cssRho_apply, ite_eq_left (And.intro Submodule.mem_top Submodule.mem_top), hcard]
  simp only [Pi.star_apply]
  ring

/-- **A logical `Z` operator of the second block** of the encoded Bell pairs at the logical
qubit `q`: the image of `Z` on the pivot `q` of the second block under the network of the `X`
stabilizers. Its pairing with a word `u` is the logical `X` coordinate at `q` of the second block
(`pairLogZ_dotProduct`). -/
noncomputable def pairLogZ (q : cssLogPiv C) : Q ⊕ Q → F2 :=
  (cssStabBasis C).pair.encZ (Pi.single (Sum.inr (q : Q)) 1)

/-- **The logical `X` operator of both blocks** at the logical qubit `q`: the basis vector of
`C_Z^⊥` at `q` on each block. -/
noncomputable def pairLogX (q : cssLogPiv C) : Q ⊕ Q → F2 :=
  Sum.elim ((cssDualBasis C).vec q) ((cssDualBasis C).vec q)

theorem pairLogZ_dotProduct (q : cssLogPiv C) (u : Q ⊕ Q → F2) :
    pairLogZ C q ⬝ᵥ u = (cssStabBasis C).pair.encX u (Sum.inr (q : Q)) := by
  rw [dotProduct_comm, pairLogZ, PivotBasis.dotProduct_encZ, dotProduct_single, mul_one]

/-- The logical `X` operator of both blocks is a word of the encoded Bell pairs. -/
theorem pairLogX_mem (q : cssLogPiv C) : pairLogX C q ∈ bellXCode C := by
  have hq : (q : Q) ∈ (cssDualBasis C).piv := (mem_sdiff.1 q.property).1
  refine Submodule.mem_inf.2 ⟨(cssDualBasis C).vec_mem _ hq, ?_⟩
  rw [Submodule.mem_comap, LinearMap.add_apply, pairLogX, sndBlock_sumElim, fstBlock_sumElim,
    F2.vec_add_self]
  exact C.C_X.zero_mem

/-- The logical `Z` operator of the second block and the logical `X` operator of both blocks
anticommute. -/
theorem pairLogZ_dotProduct_pairLogX (q : cssLogPiv C) : pairLogZ C q ⬝ᵥ pairLogX C q = 1 := by
  have hq := mem_sdiff.1 q.property
  have hsub : (cssStabBasis C).piv ⊆ (cssDualBasis C).piv := (exists_cssStabBasis C).choose_spec
  rw [pairLogZ_dotProduct, PivotBasis.pair_encX, pairLogX, sndBlock_sumElim, Sum.elim_inr]
  simp only [PivotBasis.encX]
  rw [Finset.sum_eq_zero fun p _ => ?_, add_zero, (cssDualBasis C).vec_piv _ hq.1 _ hq.1,
    ite_eq_left rfl]
  split_ifs with h
  · rw [(cssDualBasis C).vec_piv _ hq.1 _ (hsub h.1),
      ite_eq_right fun e : p = (q : Q) => hq.2 (e ▸ h.1)]
  · rfl

/-- **The words of the encoded Bell pairs** are those that the network of the `X` stabilizers
sends into the code of the first network with logical coordinates in the logical Bell code. -/
theorem mem_bellXCode_iff (u : Q ⊕ Q → F2) :
    u ∈ bellXCode C ↔ (cssStabBasis C).pair.encX u ∈
        (cssPrepCode C).comap fstBlock ⊓ (cssPrepCode C).comap sndBlock ∧
      (fun p : pairReg (cssLogPiv C) => (cssStabBasis C).pair.encX u p) ∈
        bellLogCode (cssLogPiv C) := by
  rw [PivotBasis.pair_encX]
  simp only [bellXCode, Submodule.mem_inf, Submodule.mem_comap, fstBlock_sumElim,
    sndBlock_sumElim, encX_mem_cssPrepCode_iff, LinearMap.add_apply]
  constructor
  · rintro ⟨h1, h2⟩
    have h2' : sndBlock u ∈ C.C_Z.dual := by
      have := add_mem (C.orth h2) h1
      rwa [F2.vec_add_add_cancel] at this
    refine ⟨⟨h1, h2'⟩, fun p => (encX_eq_on_cssLogPiv_iff C h1 h2').2 ?_ p p.property⟩
    rw [add_comm]
    exact h2
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, ?_⟩
    rw [add_comm]
    exact (encX_eq_on_cssLogPiv_iff C h1 h2).1 fun p hp => h3 ⟨p, hp⟩

open scoped Classical in
/-- **The encoded vectorization state of a diagonal matrix** `diag d`: on the words of the encoded
Bell pairs, a constant times `d` at the logical coordinates of the second block of the row times
the conjugate at those of the column. -/
theorem cssPairInRho_teleState_diagonal_apply (d : (cssLogPiv C → F2) → ℂ)
    (u v : Q ⊕ Q → F2) :
    cssPairInRho C (teleState (diagonal d)) u v =
      if u ∈ bellXCode C ∧ v ∈ bellXCode C then
        (2 : ℂ) ^ #(pairReg (cssLogPiv C)) /
            Nat.card ↥((cssPrepCode C).comap fstBlock ⊓ (cssPrepCode C).comap sndBlock) *
          ((2 : ℂ) ^ Fintype.card (cssLogPiv C))⁻¹ *
          (d (fun p => (cssStabBasis C).pair.encX u (Sum.inr (p : Q))) *
            star (d (fun p => (cssStabBasis C).pair.encX v (Sum.inr (p : Q)))))
      else 0 := by
  classical
  have hdiag : ∀ a : pairReg (cssLogPiv C) → F2,
      diagonal d
          (fun p => ((pairRegEquiv (cssLogPiv C)).symm.arrowCongr (Equiv.refl F2) a) (Sum.inr p))
          (fun p => ((pairRegEquiv (cssLogPiv C)).symm.arrowCongr (Equiv.refl F2) a) (Sum.inl p)) =
        if a ∈ bellLogCode (cssLogPiv C) then d (fun p => a (logSnd p)) else 0 := by
    intro a
    rw [diagonal_apply]
    exact if_congr ⟨fun h p => (congrFun h p).symm, fun h => funext fun p => (h p).symm⟩ rfl rfl
  rw [cssPairInRho, netRho_apply, encRho_apply, mem_bellXCode_iff, mem_bellXCode_iff]
  simp only [submatrix_apply, teleState, of_apply, hdiag]
  by_cases hu : (cssStabBasis C).pair.encX u ∈
      (cssPrepCode C).comap fstBlock ⊓ (cssPrepCode C).comap sndBlock <;>
    by_cases hv : (cssStabBasis C).pair.encX v ∈
      (cssPrepCode C).comap fstBlock ⊓ (cssPrepCode C).comap sndBlock <;>
    by_cases hu' : (fun p : pairReg (cssLogPiv C) => (cssStabBasis C).pair.encX u p) ∈
      bellLogCode (cssLogPiv C) <;>
    by_cases hv' : (fun p : pairReg (cssLogPiv C) => (cssStabBasis C).pair.encX v p) ∈
      bellLogCode (cssLogPiv C) <;>
    simp [hu, hv, hu', hv', logSnd]
  ring

/-- **The constant of the encoded vectorization states** is `1 / |bellXCode C|`, read off from
the encoded Bell pairs `cssPairInRho C (teleState 1) = cssRho (bellXCode C)`. -/
theorem cssPairInRho_const :
    (2 : ℂ) ^ #(pairReg (cssLogPiv C)) /
        Nat.card ↥((cssPrepCode C).comap fstBlock ⊓ (cssPrepCode C).comap sndBlock) *
      ((2 : ℂ) ^ Fintype.card (cssLogPiv C))⁻¹ = (Nat.card (bellXCode C) : ℂ)⁻¹ := by
  classical
  have hone : cssPairInRho C (teleState 1) = cssRho (bellXCode C) :=
    (cssPairRho_eq_cssPairInRho C []).symm.trans (cssPairRho_nil C)
  have h0 : (0 : Q ⊕ Q → F2) ∈ bellXCode C := zero_mem _
  have h := cssPairInRho_teleState_diagonal_apply C (fun _ => 1) 0 0
  rw [diagonal_one, hone, cssRho_apply, ite_eq_left (And.intro h0 h0),
    ite_eq_left (And.intro h0 h0), star_one, mul_one, mul_one] at h
  exact h.symm

/-- **The encoded `T` pair is the raw magic state encoded along the logical `Z` of the second
block** (Gottesman `arXiv:1310.2984v3`, Section 6, lines 441–449, for the ancilla
`(1 ⊗ T_q)|Φ⟩`): `cssPairInRho C (teleState T_q) = cosetRho (bellXCode C) (pairLogZ C q)
magicRho`. -/
theorem cssPairInRho_teleState_tGate (q : cssLogPiv C) :
    cssPairInRho C (teleState (Clifford.tGate q)) =
      cosetRho (bellXCode C) (pairLogZ C q) magicRho := by
  classical
  ext u v
  rw [Clifford.tGate, Clifford.rot_eq_diagonal, cssPairInRho_teleState_diagonal_apply,
    cssPairInRho_const, cosetRho_apply, magicRho_apply, pairLogZ_dotProduct, pairLogZ_dotProduct]
  split_ifs
  · beta_reduce
    ring
  · rfl

/-- **The junction identity for the encoded `T` pair** (this library's construction, not
Gottesman's: the source, `arXiv:1310.2984v3`, Section 6, lines 441–449, prepares the magic
ancilla `(1 ⊗ T_q)|Φ⟩` in a concatenated code). A raw magic state `T|+⟩` on a qubit `m` and the
CSS state of the Choi code of the logical `Z` of the second block on the encoded Bell pairs are
joined by a controlled-NOT from `m` to the extra qubit `a'`, and `X` is measured on `m`
(outcome `s`) and `Z` on `a'` (outcome `t`). The coefficient at `(x, z)` of the unnormalized
state left on the pair is `1/4` times that of the encoded `T` pair
`cssPairInRho C (teleState T_q)` at `(x + t X̄, z + s Z̄)`, with `X̄ = pairLogX C q` the logical
`X` of both blocks and `Z̄ = pairLogZ C q` the logical `Z` of the second block. -/
theorem sum_ppCoef_magicPair (q : cssLogPiv C) (t s : Bool) (x z : Q ⊕ Q → Bool) :
    ∑ a : Unit → Bool, ∑ b : Unit → Bool, ppCoef magicRho a b *
        ppCoef (cssRho (choiCode (bellXCode C) (pairLogZ C q))) (Sum.elim x (a + fun _ => t))
          (Sum.elim z (b + fun _ => s)) =
      4⁻¹ * ppCoef (cssPairInRho C (teleState (Clifford.tGate q)))
        (x + ofF (F2.ofBool t • pairLogX C q)) (z + ofF (F2.ofBool s • pairLogZ C q)) := by
  rw [cssPairInRho_teleState_tGate]
  exact sum_ppCoef_choiCode (pairLogX_mem C q) (pairLogZ_dotProduct_pairLogX C q) magicRho t s x z

end Pair

end FTQCLean.Tower
