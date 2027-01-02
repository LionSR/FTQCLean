/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Hilbert.Code

/-!
# Error correction of a padded Steane block in decoded coordinates

An error-correction gadget of the AGP tower acts on one Steane block and on padding systems
(its ancillas and attempts). In the Pauli frame, a branch with at most one fault is a Pauli
operator `E` after an operator `K` of the ideal locations, with flipped outcome bits
(Section 10.1.3). The operator `K` commutes with the stabilizer and the logical operators of the
Steane code, since it only copies syndromes to the ancillas, and it absorbs every stabilizer
element with the sign of its commutation with a Pauli operator `P₀` of the data qubits: it
accepts only inputs whose syndrome is that of `P₀`, the syndrome read off its outcome bits
(`MemTower.IsSyndromeOp`).

In the decoded coordinates of Section 14.4.2 such an operator is the identity on the logical
qubit times an operator of the syndrome register, supported on the syndrome of `P₀` on both
sides (`MemTower.IsSyndromeOp.conj_apply`). So `c • E * K` satisfies the ECRP and the ECCP
(Definitions 10.17 and 10.18) as soon as the syndrome of `P₀ E` has a correction of weight at
most the number of faults and, when the syndrome of `P₀` passes the input filter, `E` has
trivial logical action on it (`MemTower.IsSyndromeOp.isECb`).

## Main statements

* `MemTower.IsSyndromeOp`: the hypotheses on `K`, on the rows of the Hamming check matrix and on
  the transversal logical operators.
* `MemTower.IsSyndromeOp.conj_apply`: `K` in decoded coordinates.
* `MemTower.IsSyndromeOp.isECb`: the ECRP and ECCP of `c • E * K`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 3.4 and 10.1.3, Definitions 10.7, 10.17 and 10.18, Section 14.4.2.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

namespace MemTower

open HilbertStrip BlockCode

variable {X : Type} [Fintype X] [DecidableEq X]

/-! ### Pauli operators of the data qubits in decoded coordinates -/

section Decoded

variable (X) in
/-- A Pauli operator of the data qubits of a padded block, the identity on the padding. -/
def padP (g : Pauli (Fin 7)) : Pauli (Fin 7 ⊕ X) :=
  ⟨Sum.elim g.x 0, Sum.elim g.z 0, g.phase⟩

omit [Fintype X] [DecidableEq X] in
theorem dataPart_padP (g : Pauli (Fin 7)) : dataPart X (padP X g) = g :=
  rfl

omit [Fintype X] [DecidableEq X] in
theorem padPart_padP (g : Pauli (Fin 7)) : padPart X (padP X g) = 1 :=
  rfl

omit [DecidableEq X] in
theorem padP_mul (g h : Pauli (Fin 7)) : padP X (g * h) = padP X g * padP X h := by
  ext1
  · funext j
    cases j <;> simp [padP]
  · funext j
    cases j <;> simp [padP]
  · simp [padP, dotProduct, Fintype.sum_sum_type]

omit [Fintype X] [DecidableEq X] in
theorem padP_one : padP X (1 : Pauli (Fin 7)) = 1 := by
  ext1
  · funext j
    cases j <;> rfl
  · funext j
    cases j <;> rfl
  · rfl

/-- The matrix of the identity on the padding. -/
theorem toMatrix_one_apply' (u u' : X → F2) :
    Pauli.toMatrix (1 : Pauli X) u u' = if u = u' then 1 else 0 := by
  rw [Pauli.toMatrix_apply]
  simp

/-- The entries of a decoded Pauli operator of a padded block. -/
theorem padded_conj_toMatrix_apply (P : Pauli (Fin 7 ⊕ X)) (l l' : F2) (s s' : κS → F2)
    (u u' : X → F2) :
    ((sCodeF.padded X).D * Pauli.toMatrix P * ((sCodeF.padded X).D)ᴴ) (l, s, u) (l', s', u') =
      DepthOne.sFrame.decodedMatrix (dataPart X P) (eF l, s) (eF l', s') *
        Pauli.toMatrix (padPart X P) u u' := by
  rw [sCodeF.padded_conj_toMatrix]
  rfl

/-- Decoding by a \*-decoder is multiplicative. -/
theorem conj_mul {Y Lb Rb : Type} [Fintype Y] [DecidableEq Y] [Fintype Lb] [DecidableEq Lb]
    [Fintype Rb] [DecidableEq Rb] (Q : BlockCode Y Lb Rb) (A B : Matrix Y Y ℂ) :
    Q.D * (A * B) * Q.Dᴴ = (Q.D * A * Q.Dᴴ) * (Q.D * B * Q.Dᴴ) := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Q.Dᴴ Q.D, Q.D_isometry, Matrix.one_mul]

/-- **An element of the Steane stabilizer in decoded coordinates** is diagonal: the sign with
which it commutes with the correction of the syndrome (Section 3.4.2). -/
theorem padded_conj_padP_of_mem {g : Pauli (Fin 7)} (hg : g ∈ Steane713.code) :
    (sCodeF.padded X).D * Pauli.toMatrix (padP X g) * ((sCodeF.padded X).D)ᴴ =
      diagonal fun i : F2 × (κS → F2) × (X → F2) =>
        F2.sign ℂ (Symp.form g.toSymp (DepthOne.sFrame.dec i.2.1).toSymp) := by
  have hs : DepthOne.sFrame.syndrome g = 0 :=
    DepthOne.sFrame.isBasis.isGeneratedBy.syndrome_eq_zero_iff.2
      (Steane713.code.mem_normalizer_of_mem hg)
  ext ⟨l, s, u⟩ ⟨l', s', u'⟩
  rw [padded_conj_toMatrix_apply, dataPart_padP, padPart_padP, toMatrix_one_apply',
    StabCode.Frame.decodedMatrix_apply, hs, add_zero,
    DepthOne.sFrame.logicalAction_of_mem hg, diagonal_apply, GenPauli.toMatrix_scalar,
    Pauli.phaseChar_toPhase, Matrix.smul_apply, Matrix.one_apply]
  by_cases hs : s = s' <;> by_cases hl : l = l' <;> by_cases hu : u = u' <;>
    simp [hs, hl, hu, F2.sign, eF.injective.eq_iff]

theorem eF_apply (l : F2) (j : Fin 1) : eF l j = l := by
  fin_cases j
  rfl

theorem eF_eq_add_single (l l' : F2) : eF l = eF l' + Pi.single 0 1 ↔ l = l' + 1 := by
  constructor
  · intro h
    simpa [eF_apply] using congrFun h 0
  · intro h
    funext j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    simp [eF_apply, h]

/-- **A logical operator in decoded coordinates** (Section 3.4.2): the logical Pauli operator
on the logical qubit, with a sign depending on the syndrome. -/
theorem padded_conj_padP_toHom_apply (P : Pauli (Fin 1)) (l l' : F2) (s s' : κS → F2)
    (u u' : X → F2) :
    ((sCodeF.padded X).D * Pauli.toMatrix (padP X (DepthOne.sFrame.toHom P)) *
        ((sCodeF.padded X).D)ᴴ) (l, s, u) (l', s', u') =
      Pauli.toMatrix P (eF l) (eF l') *
        ((if s = s' then F2.sign ℂ (Symp.form (DepthOne.sFrame.toHom P).toSymp
          (DepthOne.sFrame.dec s).toSymp) else 0) * (if u = u' then 1 else 0)) := by
  rw [padded_conj_toMatrix_apply, dataPart_padP, padPart_padP, toMatrix_one_apply',
    StabCode.Frame.decodedMatrix_toHom, kroneckerMap_apply, diagonal_apply]
  simp only [F2.sign, mul_assoc]

private theorem F2_eq_add_one_comm (a b : F2) : a = b + 1 ↔ b = a + 1 := by
  revert a b
  decide

/-- **The logical `Z` operator in decoded coordinates**: the sign of the logical bit, times a
sign depending on the syndrome. -/
theorem padded_conj_logicalZ :
    (sCodeF.padded X).D * Pauli.toMatrix (padP X Steane713.logicalZ) *
        ((sCodeF.padded X).D)ᴴ =
      diagonal fun x : F2 × (κS → F2) × (X → F2) => F2.sign ℂ x.1 *
        F2.sign ℂ (Symp.form Steane713.logicalZ.toSymp (DepthOne.sFrame.dec x.2.1).toSymp) := by
  have hZ : DepthOne.sFrame.toHom (Pauli.Z 0) = Steane713.logicalZ := by
    rw [StabCode.LogicalFrame.toHom_Z, DepthOne.sFrame_zbar]
  rw [← hZ]
  ext ⟨l, s, u⟩ ⟨l', s', u'⟩
  rw [padded_conj_padP_toHom_apply, diagonal_apply, Pauli.toMatrix_Z_apply, eF_apply]
  simp only [eF.injective.eq_iff, Prod.mk.injEq]
  by_cases hs : s = s' <;> by_cases hl : l = l' <;> by_cases hu : u = u' <;>
    simp [hs, hl, hu, F2.sign]

/-- **The logical `X` operator in decoded coordinates**, row by row: it flips the logical bit,
with a sign depending on the syndrome. -/
theorem padded_conj_logicalX :
    (sCodeF.padded X).D * Pauli.toMatrix (padP X Steane713.logicalX) *
        ((sCodeF.padded X).D)ᴴ =
      Matrix.of fun r m : F2 × (κS → F2) × (X → F2) => if m = (r.1 + 1, r.2) then
        F2.sign ℂ (Symp.form Steane713.logicalX.toSymp (DepthOne.sFrame.dec r.2.1).toSymp)
      else 0 := by
  have hX : DepthOne.sFrame.toHom (Pauli.X 0) = Steane713.logicalX := by
    rw [StabCode.LogicalFrame.toHom_X, DepthOne.sFrame_xbar]
  rw [← hX]
  ext ⟨l, s, u⟩ ⟨l', s', u'⟩
  rw [padded_conj_padP_toHom_apply, Matrix.of_apply, Pauli.toMatrix_X_apply]
  simp only [eF_eq_add_single, Prod.mk.injEq, F2_eq_add_one_comm l' l, @eq_comm _ s' s,
    @eq_comm _ u' u]
  by_cases hl : l = l' + 1 <;> by_cases hs : s = s' <;> by_cases hu : u = u' <;>
    simp [hl, hs, hu]

/-- The logical `X` operator in decoded coordinates, column by column. -/
theorem padded_conj_logicalX' :
    (sCodeF.padded X).D * Pauli.toMatrix (padP X Steane713.logicalX) *
        ((sCodeF.padded X).D)ᴴ =
      Matrix.of fun m c : F2 × (κS → F2) × (X → F2) => if m = (c.1 + 1, c.2) then
        F2.sign ℂ (Symp.form Steane713.logicalX.toSymp (DepthOne.sFrame.dec c.2.1).toSymp)
      else 0 := by
  rw [padded_conj_logicalX]
  ext ⟨l, s, u⟩ ⟨l', s', u'⟩
  simp only [Matrix.of_apply, Prod.mk.injEq, F2_eq_add_one_comm l' l, @eq_comm _ s' s,
    @eq_comm _ u' u]
  by_cases hc : l = l' + 1 ∧ s = s' ∧ u = u'
  · rw [ite_eq_left hc, ite_eq_left hc, hc.2.1]
  · rw [ite_eq_right hc, ite_eq_right hc]

end Decoded

/-! ### Operators reading a syndrome -/

section SyndromeOp

variable (X) in
/-- **An operator of a padded block reading the syndrome of `P₀`** (Sections 3.4 and 10.1.3): it
commutes with the stabilizer elements `X^a`, `Z^a` built on the rows `a` of the Hamming check
matrix and with the transversal logical operators, and it absorbs `X^a` and `Z^a` with the
signs of their commutation with `P₀`, so that it accepts only inputs whose syndrome is that of
`P₀`. -/
structure IsSyndromeOp (K : Matrix (Fin 7 ⊕ X → F2) (Fin 7 ⊕ X → F2) ℂ) (P₀ : Pauli (Fin 7)) :
    Prop where
  commX : ∀ i, Commute (Pauli.toMatrix (padP X (Pauli.ofX (Hamming743.checkMatrix i)))) K
  commZ : ∀ i, Commute (Pauli.toMatrix (padP X (Pauli.ofZ (Hamming743.checkMatrix i)))) K
  synX : ∀ i, K * Pauli.toMatrix (padP X (Pauli.ofX (Hamming743.checkMatrix i))) =
    F2.sign ℂ (Hamming743.checkMatrix i ⬝ᵥ P₀.z) • K
  synZ : ∀ i, K * Pauli.toMatrix (padP X (Pauli.ofZ (Hamming743.checkMatrix i))) =
    F2.sign ℂ (Hamming743.checkMatrix i ⬝ᵥ P₀.x) • K
  logX : Commute (Pauli.toMatrix (padP X Steane713.logicalX)) K
  logZ : Commute (Pauli.toMatrix (padP X Steane713.logicalZ)) K

variable {K : Matrix (Fin 7 ⊕ X → F2) (Fin 7 ⊕ X → F2) ℂ} {P₀ : Pauli (Fin 7)}

/-- The rows of a check matrix give the whole stabilizer: an operator commuting with `f a` and
absorbing it with the sign `a ⬝ᵥ w` for every row `a` does so for every word of the dual
`[7, 3, 4]` code, `f` being multiplicative. -/
private theorem forall_mem_dual (f : (Fin 7 → F2) → Pauli (Fin 7)) (w : Fin 7 → F2)
    (hf : ∀ a b, f (a + b) = f a * f b) (h0 : f 0 = 1)
    (hrow : ∀ i, Commute (Pauli.toMatrix (padP X (f (Hamming743.checkMatrix i)))) K ∧
      K * Pauli.toMatrix (padP X (f (Hamming743.checkMatrix i))) =
        F2.sign ℂ (Hamming743.checkMatrix i ⬝ᵥ w) • K) :
    ∀ x ∈ Hamming743.code.dual, Commute (Pauli.toMatrix (padP X (f x))) K ∧
      K * Pauli.toMatrix (padP X (f x)) = F2.sign ℂ (x ⬝ᵥ w) • K := by
  have hzero : Commute (Pauli.toMatrix (padP X (f 0))) K ∧
      K * Pauli.toMatrix (padP X (f 0)) = F2.sign ℂ ((0 : Fin 7 → F2) ⬝ᵥ w) • K := by
    rw [h0, padP_one, map_one, zero_dotProduct, F2.sign_zero, one_smul, Matrix.mul_one]
    exact ⟨Commute.one_left K, rfl⟩
  intro x hx
  rw [Hamming743.dual_code] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact hrow i
  | zero => exact hzero
  | add y z _ _ hy hz =>
    rw [hf, padP_mul, map_mul, add_dotProduct, F2.sign_add]
    refine ⟨hy.1.mul_left hz.1, ?_⟩
    rw [← Matrix.mul_assoc, hy.2, Matrix.smul_mul, hz.2, smul_smul]
  | smul c y _ hy =>
    rcases F2.eq_zero_or_eq_one c with rfl | rfl
    · rw [zero_smul]
      exact hzero
    · rwa [one_smul]

/-- **An operator reading the syndrome of `P₀` commutes with the stabilizer** and absorbs each
of its elements with the sign of its commutation with `P₀`. -/
theorem IsSyndromeOp.of_mem (h : IsSyndromeOp X K P₀) {g : Pauli (Fin 7)}
    (hg : g ∈ Steane713.code) :
    Commute (Pauli.toMatrix (padP X g)) K ∧
      K * Pauli.toMatrix (padP X g) = F2.sign ℂ (Symp.form g.toSymp P₀.toSymp) • K := by
  obtain ⟨hx, hz, hp⟩ : g.x ∈ Hamming743.code.dual ∧ g.z ∈ Hamming743.code.dual ∧
      g.phase = 0 := hg
  have hX := forall_mem_dual (K := K) Pauli.ofX P₀.z
    GenPauli.ofX_add rfl (fun i => ⟨h.commX i, h.synX i⟩) _ hx
  have hZ := forall_mem_dual (K := K) Pauli.ofZ P₀.x
    GenPauli.ofZ_add rfl (fun i => ⟨h.commZ i, h.synZ i⟩) _ hz
  have hg' : g = Pauli.ofX g.x * Pauli.ofZ g.z := by
    ext1 <;> simp [hp]
  have hsub : ∀ a b : F2, a - b = b + a := by decide
  rw [hg', padP_mul, map_mul, Symp.form_apply]
  refine ⟨hX.1.mul_left hZ.1, ?_⟩
  rw [← Matrix.mul_assoc, hX.2, Matrix.smul_mul, hZ.2, smul_smul, ← F2.sign_add]
  congr 2
  simp only [GenPauli.z_toSymp, GenPauli.x_toSymp, GenPauli.mul_x, GenPauli.mul_z,
    GenPauli.ofX_x, GenPauli.ofX_z, GenPauli.ofZ_x, GenPauli.ofZ_z, add_zero, zero_add, hsub,
    dotProduct_comm]

/-- Decoding keeps commutation. -/
private theorem commute_conj {A : Matrix (Fin 7 ⊕ X → F2) (Fin 7 ⊕ X → F2) ℂ}
    (hA : Commute A K) :
    Commute ((sCodeF.padded X).D * A * ((sCodeF.padded X).D)ᴴ)
      ((sCodeF.padded X).D * K * ((sCodeF.padded X).D)ᴴ) := by
  change _ * _ = _ * _
  rw [← conj_mul, ← conj_mul, hA.eq]

/-- **The decoded operator of an operator reading the syndrome `σ` of `P₀` vanishes outside the
syndrome `σ`**, on both sides. -/
theorem IsSyndromeOp.syndrome_eq_of_ne_zero (h : IsSyndromeOp X K P₀)
    {r c : F2 × (κS → F2) × (X → F2)}
    (hrc : ((sCodeF.padded X).D * K * ((sCodeF.padded X).D)ᴴ) r c ≠ 0) :
    r.2.1 = DepthOne.sFrame.syndrome P₀ ∧ c.2.1 = DepthOne.sFrame.syndrome P₀ := by
  have key : ∀ i, r.2.1 i = c.2.1 i ∧ c.2.1 i = DepthOne.sFrame.syndrome P₀ i := by
    intro i
    have hm : DepthOne.sFrame.gen i ∈ Steane713.code :=
      DepthOne.sFrame.isBasis.isGeneratedBy.mem i
    obtain ⟨hc, hs⟩ := h.of_mem hm
    have hd : ∀ x : F2 × (κS → F2) × (X → F2),
        Symp.form (DepthOne.sFrame.gen i).toSymp (DepthOne.sFrame.dec x.2.1).toSymp = x.2.1 i :=
      fun x => congrFun (DepthOne.sFrame.syndrome_dec x.2.1) i
    have h1 := congrFun (congrFun (commute_conj hc).eq r) c
    rw [padded_conj_padP_of_mem hm, diagonal_mul, mul_diagonal, hd, hd] at h1
    have h2 : ((sCodeF.padded X).D * K * ((sCodeF.padded X).D)ᴴ) *
        ((sCodeF.padded X).D * Pauli.toMatrix (padP X (DepthOne.sFrame.gen i)) *
          ((sCodeF.padded X).D)ᴴ) =
        F2.sign ℂ (Symp.form (DepthOne.sFrame.gen i).toSymp P₀.toSymp) •
          ((sCodeF.padded X).D * K * ((sCodeF.padded X).D)ᴴ) := by
      rw [← conj_mul, hs, Matrix.mul_smul, Matrix.smul_mul]
    rw [padded_conj_padP_of_mem hm] at h2
    have h3 := congrFun (congrFun h2 r) c
    rw [mul_diagonal, Matrix.smul_apply, smul_eq_mul, hd] at h3
    exact ⟨F2.sign_injective (mul_right_cancel₀ hrc (h1.trans (mul_comm _ _))),
      F2.sign_injective (mul_left_cancel₀ hrc (h3.trans (mul_comm _ _)))⟩
  exact ⟨funext fun i => (key i).1.trans (key i).2, funext fun i => (key i).2⟩

/-- **The decoded operator of an operator reading a syndrome keeps the logical bit.** -/
theorem IsSyndromeOp.fst_eq_of_ne_zero (h : IsSyndromeOp X K P₀)
    {r c : F2 × (κS → F2) × (X → F2)}
    (hrc : ((sCodeF.padded X).D * K * ((sCodeF.padded X).D)ᴴ) r c ≠ 0) : r.1 = c.1 := by
  obtain ⟨hr, hc⟩ := h.syndrome_eq_of_ne_zero hrc
  have h1 := congrFun (congrFun (commute_conj h.logZ).eq r) c
  rw [padded_conj_logicalZ, diagonal_mul, mul_diagonal, hr, hc] at h1
  have hne : F2.sign ℂ (Symp.form Steane713.logicalZ.toSymp
      (DepthOne.sFrame.dec (DepthOne.sFrame.syndrome P₀)).toSymp) *
      ((sCodeF.padded X).D * K * ((sCodeF.padded X).D)ᴴ) r c ≠ 0 :=
    mul_ne_zero (F2.sign_ne_zero _) hrc
  have h2 : (F2.sign ℂ r.1 - F2.sign ℂ c.1) * (F2.sign ℂ (Symp.form Steane713.logicalZ.toSymp
      (DepthOne.sFrame.dec (DepthOne.sFrame.syndrome P₀)).toSymp) *
      ((sCodeF.padded X).D * K * ((sCodeF.padded X).D)ᴴ) r c) = 0 := by
    linear_combination h1
  exact F2.sign_injective (sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right hne))

/-- A matrix with one entry in each row, in the position `f r`. -/
private theorem of_mul_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ι) (d : ι → ℂ)
    (A : Matrix ι ι ℂ) (r c : ι) :
    ((Matrix.of fun r m => if m = f r then d r else 0) * A) r c = d r * A (f r) c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (f r)]
  · simp
  · intro m _ hm
    simp [hm]
  · simp

/-- A matrix with one entry in each column, in the position `g c`. -/
private theorem mul_of_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → ι) (d : ι → ℂ)
    (A : Matrix ι ι ℂ) (r c : ι) :
    (A * Matrix.of fun m c => if m = g c then d c else 0) r c = A r (g c) * d c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (g c)]
  · simp
  · intro m _ hm
    simp [hm]
  · simp

/-- **The decoded operator of an operator reading a syndrome commutes with the logical `X`.** -/
theorem IsSyndromeOp.logicalX_apply (h : IsSyndromeOp X K P₀)
    (r c : F2 × (κS → F2) × (X → F2)) :
    F2.sign ℂ (Symp.form Steane713.logicalX.toSymp (DepthOne.sFrame.dec r.2.1).toSymp) *
        ((sCodeF.padded X).D * K * ((sCodeF.padded X).D)ᴴ) (r.1 + 1, r.2) c =
      ((sCodeF.padded X).D * K * ((sCodeF.padded X).D)ᴴ) r (c.1 + 1, c.2) *
        F2.sign ℂ (Symp.form Steane713.logicalX.toSymp (DepthOne.sFrame.dec c.2.1).toSymp) := by
  have h1 := congrFun (congrFun (commute_conj h.logX).eq r) c
  calc _ = (((sCodeF.padded X).D * Pauli.toMatrix (padP X Steane713.logicalX) *
          ((sCodeF.padded X).D)ᴴ) * ((sCodeF.padded X).D * K * ((sCodeF.padded X).D)ᴴ)) r c := by
        rw [padded_conj_logicalX, of_mul_apply]
    _ = _ := h1
    _ = _ := by rw [padded_conj_logicalX', mul_of_apply]

/-- **An operator reading the syndrome of `P₀`, in decoded coordinates** (Section 3.4.2 in the
coordinates of Section 14.4.2): the identity on the logical qubit times an operator of the
syndrome register, supported on the syndrome `σ` of `P₀` on both sides. -/
theorem IsSyndromeOp.conj_apply (h : IsSyndromeOp X K P₀) (l l' : F2)
    (x x' : (κS → F2) × (X → F2)) :
    ((sCodeF.padded X).D * K * ((sCodeF.padded X).D)ᴴ) (l, x) (l', x') =
      if l = l' ∧ x.1 = DepthOne.sFrame.syndrome P₀ ∧ x'.1 = DepthOne.sFrame.syndrome P₀ then
        ((sCodeF.padded X).D * K * ((sCodeF.padded X).D)ᴴ) (0, DepthOne.sFrame.syndrome P₀, x.2)
          (0, DepthOne.sFrame.syndrome P₀, x'.2)
      else 0 := by
  obtain ⟨s, u⟩ := x
  obtain ⟨s', u'⟩ := x'
  by_cases hc : l = l' ∧ s = DepthOne.sFrame.syndrome P₀ ∧ s' = DepthOne.sFrame.syndrome P₀
  · rw [ite_eq_left hc]
    obtain ⟨rfl, rfl, rfl⟩ := hc
    rcases F2.eq_zero_or_eq_one l with rfl | rfl
    · rfl
    · have h1 := h.logicalX_apply (0, DepthOne.sFrame.syndrome P₀, u)
        (1, DepthOne.sFrame.syndrome P₀, u')
      have h11 : (1 : F2) + 1 = 0 := by decide
      simp only [zero_add, h11] at h1
      exact mul_left_cancel₀ (F2.sign_ne_zero _) (h1.trans (mul_comm _ _))
  · rw [ite_eq_right hc]
    by_contra hne
    obtain ⟨hr, hc'⟩ := h.syndrome_eq_of_ne_zero hne
    exact hc ⟨h.fst_eq_of_ne_zero hne, hr, hc'⟩

end SyndromeOp

/-! ### ECRP and ECCP -/

section EC

variable {K : Matrix (Fin 7 ⊕ X → F2) (Fin 7 ⊕ X → F2) ℂ} {P₀ : Pauli (Fin 7)}

/-- The filters of the padded Steane code next to the logical qubit: the syndromes whose
correction has weight at most `r` (Definition 10.7). -/
theorem one_kronecker_padded_filt (r : ℕ) :
    (1 : Matrix F2 F2 ℂ) ⊗ₖ (sCodeF.padded X).filt r =
      diagonal fun x : F2 × (κS → F2) × (X → F2) =>
        if (DepthOne.sFrame.dec x.2.1).weight ≤ r then (1 : ℂ) else 0 := by
  rw [sCodeF.padded_filt, sCodeF_filt, Stab.blockCode_filt_eq _ _ DepthOne.sFrame_isMinWeight]
  ext ⟨l, s, u⟩ ⟨l', s', u'⟩
  simp only [kroneckerMap_apply, diagonal_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hl : l = l' <;> by_cases hs : s = s' <;> by_cases hu : u = u' <;> simp [hl, hs, hu]

/-- The decoded operator of `c • E * K`, for `K` reading the syndrome `σ` of `P₀`: it takes the
syndrome `σ` to `σ` plus the syndrome of `E`, with the logical action of `E` on `σ`. -/
theorem IsSyndromeOp.conj_smul_toMatrix_mul_apply (h : IsSyndromeOp X K P₀)
    (E : Pauli (Fin 7 ⊕ X)) (c : ℂ) (l l' : F2) (s s' : κS → F2) (u u' : X → F2) :
    ((sCodeF.padded X).D * (c • Pauli.toMatrix E * K) * ((sCodeF.padded X).D)ᴴ) (l, s, u)
        (l', s', u') =
      if s = DepthOne.sFrame.syndrome P₀ + DepthOne.sFrame.syndrome (dataPart X E) ∧
          s' = DepthOne.sFrame.syndrome P₀ then
        c * (Pauli.toMatrix (DepthOne.sFrame.logicalAction (dataPart X E)
          (DepthOne.sFrame.syndrome P₀)) (eF l) (eF l') *
          (Pauli.toMatrix (padPart X E) *
            Matrix.of fun v v' => ((sCodeF.padded X).D * K * ((sCodeF.padded X).D)ᴴ)
              (0, DepthOne.sFrame.syndrome P₀, v) (0, DepthOne.sFrame.syndrome P₀, v')) u u')
      else 0 := by
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, conj_mul, Matrix.smul_apply,
    smul_eq_mul, Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.sum_eq_single l' (fun a _ ha => Finset.sum_eq_zero fun x _ => by
      rw [h.conj_apply, ite_eq_right (fun hc => ha hc.1), mul_zero]) (by simp),
    Fintype.sum_prod_type,
    Finset.sum_eq_single (DepthOne.sFrame.syndrome P₀) (fun b _ hb =>
      Finset.sum_eq_zero fun v _ => by
        rw [h.conj_apply, ite_eq_right (fun hc => hb hc.2.1), mul_zero]) (by simp)]
  have hK : ∀ v, ((sCodeF.padded X).D * K * ((sCodeF.padded X).D)ᴴ)
      (l', DepthOne.sFrame.syndrome P₀, v) (l', s', u') =
      if s' = DepthOne.sFrame.syndrome P₀ then ((sCodeF.padded X).D * K * ((sCodeF.padded X).D)ᴴ)
        (0, DepthOne.sFrame.syndrome P₀, v) (0, DepthOne.sFrame.syndrome P₀, u') else 0 := by
    intro v
    rw [h.conj_apply]
    simp only [true_and]
  simp only [hK, padded_conj_toMatrix_apply, StabCode.Frame.decodedMatrix_apply]
  by_cases h₂ : s' = DepthOne.sFrame.syndrome P₀
  · by_cases h₁ : s = DepthOne.sFrame.syndrome P₀ + DepthOne.sFrame.syndrome (dataPart X E)
    · subst h₁ h₂
      simp only [ite_true, and_self, Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      ring_nf
    · simp [h₁]
  · simp [h₂]

/-- **ECRP and ECCP of an error-correction branch on a padded Steane block** (Definitions 10.17
and 10.18, in the decoded coordinates of Section 14.4.2): `c • E * K`, for `K` reading the
syndrome `σ` of `P₀`, outputs `s`-filtered states when the syndrome `σ` plus that of `E` has a
correction of weight at most `s`, and acts on `r`-filtered inputs as the logical identity when
`E` has trivial logical action on `σ` whenever `σ` passes the `r`-filter. -/
theorem IsSyndromeOp.isECb (h : IsSyndromeOp X K P₀) (E : Pauli (Fin 7 ⊕ X)) (c : ℂ)
    {t s : ℕ}
    (hrp : s ≤ t → (DepthOne.sFrame.dec (DepthOne.sFrame.syndrome P₀ +
      DepthOne.sFrame.syndrome (dataPart X E))).weight ≤ s)
    (hcp : ∀ r, r + s ≤ t → (DepthOne.sFrame.dec (DepthOne.sFrame.syndrome P₀)).weight ≤ r →
      (DepthOne.sFrame.logicalAction (dataPart X E) (DepthOne.sFrame.syndrome P₀)).toSymp = 0) :
    (sCodeF.padded X).IsECb t (c • Pauli.toMatrix E * K) s := by
  refine ⟨fun hs => ?_, fun r hr => ?_⟩
  · rw [one_kronecker_padded_filt]
    ext ⟨l, s₁, u⟩ ⟨l', s₂, u'⟩
    rw [diagonal_mul, h.conj_smul_toMatrix_mul_apply]
    by_cases hc : s₁ = DepthOne.sFrame.syndrome P₀ + DepthOne.sFrame.syndrome (dataPart X E) ∧
      s₂ = DepthOne.sFrame.syndrome P₀
    · rw [ite_eq_left hc, ite_eq_left (hc.1 ▸ hrp hs), one_mul]
    · rw [ite_eq_right hc, mul_zero]
  · rw [one_kronecker_padded_filt]
    by_cases hw : (DepthOne.sFrame.dec (DepthOne.sFrame.syndrome P₀)).weight ≤ r
    · have hLA := hcp r hr hw
      have hLA' : ∀ l l' : F2, Pauli.toMatrix (DepthOne.sFrame.logicalAction (dataPart X E)
          (DepthOne.sFrame.syndrome P₀)) (eF l) (eF l') =
          if l = l' then Pauli.phaseChar (DepthOne.sFrame.logicalAction (dataPart X E)
            (DepthOne.sFrame.syndrome P₀)).phase else 0 := by
        intro l l'
        conv_lhs => rw [GenPauli.toSymp_eq_zero_iff.1 hLA]
        rw [GenPauli.toMatrix_scalar, Matrix.smul_apply, Matrix.one_apply]
        by_cases hl : l = l' <;> simp [hl, eF.injective.eq_iff]
      refine ⟨Matrix.of fun x x' =>
        if x.1 = DepthOne.sFrame.syndrome P₀ + DepthOne.sFrame.syndrome (dataPart X E) ∧
          x'.1 = DepthOne.sFrame.syndrome P₀ then
          c * (Pauli.phaseChar (DepthOne.sFrame.logicalAction (dataPart X E)
            (DepthOne.sFrame.syndrome P₀)).phase * (Pauli.toMatrix (padPart X E) *
            Matrix.of fun v v' => ((sCodeF.padded X).D * K * ((sCodeF.padded X).D)ᴴ)
              (0, DepthOne.sFrame.syndrome P₀, v) (0, DepthOne.sFrame.syndrome P₀, v')) x.2 x'.2)
        else 0, ?_⟩
      ext ⟨l, s₁, u⟩ ⟨l', s₂, u'⟩
      rw [mul_diagonal, kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
        h.conj_smul_toMatrix_mul_apply, hLA']
      dsimp only
      by_cases hc : s₁ = DepthOne.sFrame.syndrome P₀ + DepthOne.sFrame.syndrome (dataPart X E) ∧
        s₂ = DepthOne.sFrame.syndrome P₀
      · by_cases hl : l = l' <;> simp [hl, hc, hw]
      · rw [ite_eq_right hc, ite_eq_right hc]
        simp
    · refine ⟨0, ?_⟩
      ext ⟨l, s₁, u⟩ ⟨l', s₂, u'⟩
      rw [mul_diagonal, kroneckerMap_apply, Matrix.zero_apply, mul_zero,
        h.conj_smul_toMatrix_mul_apply]
      by_cases hc : s₁ = DepthOne.sFrame.syndrome P₀ + DepthOne.sFrame.syndrome (dataPart X E) ∧
        s₂ = DepthOne.sFrame.syndrome P₀
      · rw [ite_eq_left hc, ite_eq_right (hc.2 ▸ hw), mul_zero]
      · rw [ite_eq_right hc, zero_mul]

end EC

end MemTower

end HilbertMB
