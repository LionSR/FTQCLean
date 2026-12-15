/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Hamiltonian.DistBranch

/-!
# The Fourier argument for leaf-faulty runs with twisted covariance

This file is the algebraic half of Lemma 15.7 (p. 312) in Gram form for two fault runs of the
scheduled tower with injection whose level-`0` bad sets are leaves. It is the Fourier argument
of `QIn.gram_runsI` with the inputs *twisted* by a Pauli operator on the bad leaves of each run.

Let `B κ` be the matrix of the decoded Gram form of the two runs at the logical record `κ`, in
the basis of the raw register (`QHam.gBW`). Suppose there are raw Pauli frames `P` on the bad
leaves of the first run and `P'` on those of the second with two properties.
* **Twisted support** (`QHam.TwistSupp`): the first run from `ψ` vanishes on the logical records
  that the ideal level-`0` circuit cannot produce from `P ψ`; likewise for the second run.
* **Twisted covariance** (`QHam.TwistCov`): for a raw Pauli `u` trivial on the bad leaves common
  to both runs and any level-`0` path from `u`, the Gram form of the runs from `u ψ` and `u φ`
  is the Gram form from `ψ` and `φ` at the shifted record, times the signs of the commutation
  of `u` with `P` and with `P'`.

Then the twisted matrix `B' κ = P B κ P'ᴴ` (`QHam.gBT`) satisfies:
* its dead Fourier coefficients vanish (from `QHam.sum_chiR_gBW_dead`);
* for a live character `a`, the raw Heisenberg operator `W_a` multiplies it by the character on
  both sides (twisted support, as in `QIn.mul_gB_live`);
* its total over the records commutes with every raw Pauli operator off the common bad leaves
  (twisted covariance), so it acts on the common bad leaves only.

By Fourier inversion `B' κ = gR κ' κ T'`, with `T' = ∑_κ B' κ` on the common bad leaves. So
`B κ = Pᴴ gR κ' κ (T' P')`: the left operator `P` acts on the bad leaves of the first run, and
`T' P'` on those of the second.

Twisted covariance is needed only off the common bad leaves. Off the bad leaves of one run, the
one-sided frames (`QHam.exists_frame_jlevelW_left`) supply it, which is what makes the argument
close. Neither property alone suffices. The two Pauli frames must be the same in the support
and in the covariance, otherwise the counterexamples of the fine route (a live character on two
bad leaves, one of each run) satisfy every other hypothesis.

## Main definitions

* `QHam.sgnFr`: the commutation sign of two raw Pauli frames.
* `QHam.heisR`: the ideal level-`0` Heisenberg operator of a record character on the raw register.
* `QHam.gBT`: the twisted Gram matrix.
* `QHam.TwistSupp`, `QHam.TwistCov`: twisted support and twisted covariance.

## Main statements

* `QHam.gram_eq_of_twist`: twisted support and covariance give the Gram form of Lemma 15.7 with
  one operator per side.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Lemma 15.7 (p. 312), with Lemma 14.5 (support).
-/

open Matrix Finset

namespace QHam

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower

/-- **The commutation sign of two Pauli frames**: `X^{u.1} Z^{u.2}` and `X^{v.1} Z^{v.2}` commute
up to `(-1)^{u.2 · v.1 + u.1 · v.2}`. -/
noncomputable def sgnFr {X : Type} [Fintype X] (u v : Fr X) : ℂ :=
  sg (u.2 ⬝ᵥ v.1 + u.1 ⬝ᵥ v.2)

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MagicIn A Rm)
  (F : Fac)

/-- **The ideal Heisenberg operator of the record character `a` on the raw register**: the
Heisenberg evolution of `a` through the slice `κ'` of the level `0`, pulled back along the
placement of the raw register. -/
noncomputable def heisR (κ' a : (compW A M F).C.L → Bool) :
    Matrix (Rm × F.Lv → F2) (Rm × F.Lv → F2) ℂ :=
  (isoM (jlevel (compMagic A M F) 0).ι)ᴴ *
    @id (Matrix ((jlevel (compMagic A M F) 0).B.Q → F2) ((jlevel (compMagic A M F) 0).B.Q → F2) ℂ)
      (pmatO (((lv0 A M F).slice κ').heis 0 a)) *
    isoM (jlevel (compMagic A M F) 0).ι

/-- **The twisted Gram matrix** `P B Pᴴ'` of two fault runs of the slice `κ'` of the level `n`
at the logical record `κ`, for raw Pauli frames `P` and `P'`. -/
noncomputable def gBT (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    (N N' : (jlevelW (compMagic A M F) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F) n).B.Q → F2)
        ((jlevelW (compMagic A M F) n).B.Q → F2) ℂ)
    (P P' : Fr (Rm × F.Lv)) (κ : (compW A M F).C.L → Bool) :
    Matrix (Rm × F.Lv → F2) (Rm × F.Lv → F2) ℂ :=
  pmat P.1 P.2 * gBW A M F κ' n N N' κ * (pmat P'.1 P'.2)ᴴ

/-- **Twisted support** (Lemma 14.5 with a leaf Pauli): the fault run with the operators `N`
from the raw state `v` vanishes on every configuration decoding to a logical record `κ` that the
ideal slice `κ'` of the level `0` cannot produce from `X^{P.1} Z^{P.2} v`. -/
def TwistSupp (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    (N : (jlevelW (compMagic A M F) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F) n).B.Q → F2)
        ((jlevelW (compMagic A M F) n).B.Q → F2) ℂ)
    (P : Fr (Rm × F.Lv)) : Prop :=
  ∀ (v : (Rm × F.Lv → F2) → ℂ) (κ : (compW A M F).C.L → Bool),
    (∀ m, ((lv0 A M F).slice κ').qrecord 0 m = κ →
      ((lv0 A M F).slice κ').krausOf 0 m *ᵥ
        (isoM (jlevel (compMagic A M F) 0).ι *ᵥ (pmat P.1 P.2 *ᵥ v)) = 0) →
    ∀ p, readQ ((lvn A M F n).slice κ') p = κ → runW A M F n N v p = 0

/-- **Twisted covariance** off the set `T` of raw qubits: for every raw Pauli frame `u` trivial
on `T` and every path of the slice `κ'` of the level `0` from `u`, with record flip `t`, the
decoded Gram form at `κ` of the runs from `X^{u.1} Z^{u.2} ψ` and `X^{u.1} Z^{u.2} φ` is the
decoded Gram form at `κ + t` of the runs from `ψ` and `φ`, times the commutation signs of `u`
with `P` and with `P'`. -/
def TwistCov (κ' : (compW A M F).C.L → Bool) (n : ℕ) (T : Finset (Rm × F.Lv))
    (N N' : (jlevelW (compMagic A M F) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F) n).B.Q → F2)
        ((jlevelW (compMagic A M F) n).B.Q → F2) ℂ)
    (P P' : Fr (Rm × F.Lv)) : Prop :=
  ∀ (u : Fr (Rm × F.Lv)), (∀ r ∈ T, u.1 r = 0 ∧ u.2 r = 0) →
    ∀ (wf : Fr (compW A M F).C.Q) (Fl : (compW A M F).C.L → Bool),
      SPath ((lv0 A M F).slice κ').basis ((lv0 A M F).slice κ').had
        ((lv0 A M F).slice κ').ph ∅ (lv0 A M F).B.prog
        (ext (jlevel (compMagic A M F) 0).ι u.1, ext (jlevel (compMagic A M F) 0).ι u.2) wf Fl →
      ∀ (ψ φ : (Rm × F.Lv → F2) → ℂ) (κ : (compW A M F).C.L → Bool),
        gramQ (readQ ((lvn A M F n).slice κ')) (runW A M F n N (pmat u.1 u.2 *ᵥ ψ))
            (runW A M F n N' (pmat u.1 u.2 *ᵥ φ)) κ =
          sgnFr u P * sgnFr u P' *
            gramQ (readQ ((lvn A M F n).slice κ')) (runW A M F n N ψ) (runW A M F n N' φ)
              (κ + (regRec (lv0 A M F).B.prog Fl : (compW A M F).C.L → Bool))

/-- Conjugation by a fixed matrix commutes with linear combinations. -/
theorem sum_smul_conj {K X Y : Type} [Fintype K] [Fintype X]
    (c : K → ℂ) (V : Matrix X Y ℂ) (G : K → Matrix X X ℂ) :
    ∑ k, c k • (Vᴴ * G k * V) = Vᴴ * (∑ k, c k • G k) * V := by
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]

/-- **The Fourier transform of the ideal effects on the raw register** is the raw Heisenberg
operator. -/
theorem sum_chiR_gR (κ' a : (compW A M F).C.L → Bool) :
    ∑ κ, (chiR a κ : ℂ) • gR A M F κ' κ = heisR A M F κ' a := by
  unfold gR heisR
  rw [sum_smul_conj]
  exact congrArg (fun X : Matrix ((jlevel (compMagic A M F) 0).B.Q → F2)
    ((jlevel (compMagic A M F) 0).B.Q → F2) ℂ =>
      (isoM (jlevel (compMagic A M F) 0).ι)ᴴ * X * isoM (jlevel (compMagic A M F) 0).ι)
    (sum_chiR_gE ((lv0 A M F).slice κ') a)

/-- A bit vector vanishing off the range of an injective map is the extension by `0` of its
restriction to the range. -/
theorem eq_ext_comp {R Q : Type} {ι : R → Q} (hι : Function.Injective ι) {b : Q → F2}
    (hb : ∀ z ∉ Set.range ι, b z = 0) : b = ext ι (b ∘ ι) := by
  funext z
  by_cases hz : z ∈ Set.range ι
  · obtain ⟨r, rfl⟩ := hz
    exact (congrFun (ext_comp hι (b ∘ ι)) r).symm
  · rw [hb z hz, ext_off _ hz]

/-- **A Hermitian Pauli operator supported on a placed register restricts to it**: it commutes
with the placement `V` of the register, as its compression `Vᴴ W V`, which is a Hermitian
involution. -/
theorem pmatO_isoM_of_zero {R Q : Type} [Fintype R] [DecidableEq R] [Fintype Q] [DecidableEq Q]
    {ι : R → Q} (hι : Function.Injective ι) {H : PW Q} (hH : H ≠ none)
    (hz : ∀ w, H = some w → ∀ q ∉ Set.range ι, w.2.1 q = false ∧ w.2.2 q = false)
    (hWh : (pmatO H)ᴴ = pmatO H) :
    pmatO H * isoM ι = isoM ι * ((isoM ι)ᴴ * pmatO H * isoM ι) ∧
      ((isoM ι)ᴴ * pmatO H * isoM ι)ᴴ = (isoM ι)ᴴ * pmatO H * isoM ι ∧
      (isoM ι)ᴴ * pmatO H * isoM ι * ((isoM ι)ᴴ * pmatO H * isoM ι) = 1 := by
  obtain ⟨w, rfl⟩ := Option.ne_none_iff_exists'.mp hH
  have hWW : pmatO (some w) * pmatO (some w) = 1 := pmat4_mul_self_of_herm hWh
  have hWX : pmatO (some w) * isoM ι = isoM ι *
      (Pauli.phaseChar w.1 • pmat (toF w.2.1 ∘ ι) (toF w.2.2 ∘ ι)) := by
    have e1 := eq_ext_comp hι (b := toF w.2.1) fun z hz' => by simp [toF, (hz w rfl z hz').1]
    have e2 := eq_ext_comp hι (b := toF w.2.2) fun z hz' => by simp [toF, (hz w rfl z hz').2]
    change (Pauli.phaseChar w.1 • pmat (toF w.2.1) (toF w.2.2)) * isoM ι = _
    rw [Matrix.smul_mul, Matrix.mul_smul]
    nth_rewrite 1 [e1, e2]
    rw [pmat_ext_mul_isoM hι]
  have hR : (isoM ι)ᴴ * pmatO (some w) * isoM ι =
      Pauli.phaseChar w.1 • pmat (toF w.2.1 ∘ ι) (toF w.2.2 ∘ ι) := by
    rw [Matrix.mul_assoc, hWX, ← Matrix.mul_assoc, isoM_iso hι, Matrix.one_mul]
  refine ⟨by rw [hR]; exact hWX, ?_, ?_⟩
  · rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hWh, Matrix.mul_assoc]
  · nth_rewrite 2 [hR]
    rw [Matrix.mul_assoc, ← hWX, Matrix.mul_assoc, ← Matrix.mul_assoc (pmatO (some w)), hWW,
      Matrix.one_mul, isoM_iso hι]

/-- **A live raw Heisenberg operator is a Pauli operator on the raw register**: the ideal
Heisenberg operator of a live character commutes with the placement of the raw register, as the
raw Heisenberg operator, which is a Hermitian involution. -/
theorem heisR_live (κ' a : (compW A M F).C.L → Bool)
    (ha : ((lv0 A M F).slice κ').heis 0 a ≠ none) :
    @id (Matrix ((jlevel (compMagic A M F) 0).B.Q → F2) ((jlevel (compMagic A M F) 0).B.Q → F2) ℂ)
        (pmatO (((lv0 A M F).slice κ').heis 0 a)) * isoM (jlevel (compMagic A M F) 0).ι =
      isoM (jlevel (compMagic A M F) 0).ι * heisR A M F κ' a ∧
    (heisR A M F κ' a)ᴴ = heisR A M F κ' a ∧ heisR A M F κ' a * heisR A M F κ' a = 1 := by
  set C := (lv0 A M F).slice κ'
  have hg := jgood_level (compMagic A M F) 0
  exact pmatO_isoM_of_zero hg.inj ha
    (sback_fixP C.basis C.had C.ph C.dg a 0 C.prog _ _
      (jlevel (compMagic A M F) 0).range_subset_regT (hg.pf κ')).2 (heis_conjTranspose C a)

variable {A M F}

/-- A Pauli matrix is unitary: `X^a Z^b (X^a Z^b)ᴴ = 1`. -/
theorem pmat_mul_conjTranspose_self {Q : Type} [Fintype Q] [DecidableEq Q] (a b : Q → F2) :
    pmat a b * (pmat a b)ᴴ = 1 := by
  have h := Pauli.toMatrix_mem_unitaryGroup (⟨a, b, 0⟩ : Pauli Q)
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at h
  exact h

/-- **Eigenvectors move along an intertwiner**: if `W' V = V W` and `W x = μ x`, then
`W' (V x) = μ (V x)`. -/
theorem mulVec_eigen_of_intertwine {X Y : Type} [Fintype X] [Fintype Y] {W' : Matrix X X ℂ}
    {V : Matrix X Y ℂ} {W : Matrix Y Y ℂ} (h : W' * V = V * W) {x : Y → ℂ} {μ : ℂ}
    (hx : W *ᵥ x = μ • x) : W' *ᵥ (V *ᵥ x) = μ • (V *ᵥ x) := by
  rw [mulVec_mulVec, h, ← mulVec_mulVec, hx, mulVec_smul]

/-- **An involution acts on a matrix by a sign once one spectral projector kills it**: if
`W² = 1` and the projector `(1 + μ W) / 2` annihilates `G` for the sign `μ = -c`, then
`W G = c G`. -/
theorem mul_eq_smul_of_hproj {n : Type} [Fintype n] [DecidableEq n] {W G : Matrix n n ℂ}
    (hWW : W * W = 1) {c : ℝ} (hc : c = 1 ∨ c = -1)
    (kill : ∀ μ : ℝ, (μ = 1 ∨ μ = -1) → c = -μ → hproj W μ * G = 0) :
    W * G = (c : ℂ) • G := by
  have hsplit : W * G = hproj W 1 * G - hproj W (-1) * G := by
    calc W * G = W * ((hproj W 1 + hproj W (-1)) * G) := by rw [hproj_add, Matrix.one_mul]
      _ = (W * hproj W 1) * G + (W * hproj W (-1)) * G := by
          rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = hproj W 1 * G - hproj W (-1) * G := by
          rw [mul_hproj hWW (by norm_num), mul_hproj hWW (by norm_num), Matrix.smul_mul,
            Matrix.smul_mul, one_smul, neg_one_smul, sub_eq_add_neg]
  have hB : G = hproj W 1 * G + hproj W (-1) * G := by
    rw [← Matrix.add_mul, hproj_add, Matrix.one_mul]
  rcases hc with h | h
  · have h1 : hproj W (-1) * G = 0 := by
      have := kill (-1) (Or.inr rfl) (by rw [h]; norm_num)
      simpa using this
    rw [hsplit, h1, sub_zero, h, Complex.ofReal_one, one_smul]
    conv_rhs => rw [hB, h1, add_zero]
  · have h1 : hproj W 1 * G = 0 := by
      have := kill 1 (Or.inl rfl) (by rw [h])
      simpa using this
    rw [hsplit, h1, zero_sub, h]
    conv_rhs => rw [hB, h1, zero_add]
    simp

/-- The Gram form is conjugate symmetric. -/
theorem star_gramQ {X Out : Type} [Fintype X] [DecidableEq Out] (f : X → Out) (ξ ξ' : X → ℂ)
    (o : Out) : star (gramQ f ξ ξ' o) = gramQ f ξ' ξ o := by
  unfold gramQ
  rw [star_sum]
  exact sum_congr rfl fun p _ => by rw [star_mul', star_star, mul_comm]

/-- **The Gram matrices are conjugate symmetric** in the two runs. -/
theorem gBW_conjTranspose (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    (N N' : (jlevelW (compMagic A M F) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F) n).B.Q → F2)
        ((jlevelW (compMagic A M F) n).B.Q → F2) ℂ)
    (κ : (compW A M F).C.L → Bool) :
    (gBW A M F κ' n N N' κ)ᴴ = gBW A M F κ' n N' N κ := by
  ext y y'
  rw [conjTranspose_apply]
  exact star_gramQ _ _ _ _

/-- **The twisted Gram matrices are conjugate symmetric** in the two runs and their frames. -/
theorem gBT_conjTranspose (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    (N N' : (jlevelW (compMagic A M F) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F) n).B.Q → F2)
        ((jlevelW (compMagic A M F) n).B.Q → F2) ℂ)
    (P P' : Fr (Rm × F.Lv)) (κ : (compW A M F).C.L → Bool) :
    (gBT A M F κ' n N N' P P' κ)ᴴ = gBT A M F κ' n N' N P' P κ := by
  unfold gBT
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, gBW_conjTranspose,
    Matrix.mul_assoc]

/-- **Twisted live characters, left**: with twisted support of the first run, the raw Heisenberg
operator of a live character multiplies the twisted Gram matrix by the character. -/
theorem heisR_mul_gBT (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    {N N' : (jlevelW (compMagic A M F) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F) n).B.Q → F2)
        ((jlevelW (compMagic A M F) n).B.Q → F2) ℂ}
    {P P' : Fr (Rm × F.Lv)} (hS : TwistSupp A M F κ' n N P) (a : (compW A M F).C.L → Bool)
    (ha : ((lv0 A M F).slice κ').heis 0 a ≠ none) (κ : (compW A M F).C.L → Bool) :
    heisR A M F κ' a * gBT A M F κ' n N N' P P' κ =
      (chiR a κ : ℂ) • gBT A M F κ' n N N' P P' κ := by
  obtain ⟨hWi, hWh, hWW⟩ := heisR_live A M F κ' a ha
  refine mul_eq_smul_of_hproj hWW (chiR_pm a κ) fun μ hμ hr => ?_
  ext y y'
  rw [Matrix.zero_apply, ← star_bv_dot_mulVec_bv
    (hproj (heisR A M F κ' a) μ * gBT A M F κ' n N N' P P' κ) y y', ← mulVec_mulVec]
  conv_lhs => rw [← hproj_herm hWh μ]
  rw [← star_mulVec_dot]
  set x := hproj (heisR A M F κ' a) μ *ᵥ bv y with hx
  have hv : heisR A M F κ' a *ᵥ x = (μ : ℂ) • x := by
    rw [hx, mulVec_mulVec, mul_hproj hWW (by rcases hμ with rfl | rfl <;> norm_num),
      smul_mulVec]
  have hPx : pmat P.1 P.2 *ᵥ ((pmat P.1 P.2)ᴴ *ᵥ x) = x := by
    rw [mulVec_mulVec, pmat_mul_conjTranspose_self, one_mulVec]
  have hk := hS ((pmat P.1 P.2)ᴴ *ᵥ x) κ fun m hm => by
    rw [hPx]
    exact kraus_eq_zero_of_eigen ((lv0 A M F).slice κ') a hμ
      (mulVec_eigen_of_intertwine hWi hv) hr m hm
  have e : ∀ z, star x ⬝ᵥ (pmat P.1 P.2 *ᵥ z) = star ((pmat P.1 P.2)ᴴ *ᵥ x) ⬝ᵥ z := fun z => by
    rw [star_mulVec_dot ((pmat P.1 P.2)ᴴ) x z, conjTranspose_conjTranspose]
  unfold gBT
  rw [← mulVec_mulVec, ← mulVec_mulVec, e, ← gram_eq_gBW]
  unfold gramQ
  exact sum_eq_zero fun p hp => by rw [hk p (mem_filter.mp hp).2, star_zero, zero_mul]

/-- **Twisted live characters, right**: with twisted support of the second run, the raw
Heisenberg operator of a live character multiplies the twisted Gram matrix on the right by the
character. -/
theorem gBT_mul_heisR (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    {N N' : (jlevelW (compMagic A M F) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F) n).B.Q → F2)
        ((jlevelW (compMagic A M F) n).B.Q → F2) ℂ}
    {P P' : Fr (Rm × F.Lv)} (hS' : TwistSupp A M F κ' n N' P') (a : (compW A M F).C.L → Bool)
    (ha : ((lv0 A M F).slice κ').heis 0 a ≠ none) (κ : (compW A M F).C.L → Bool) :
    gBT A M F κ' n N N' P P' κ * heisR A M F κ' a =
      (chiR a κ : ℂ) • gBT A M F κ' n N N' P P' κ := by
  obtain ⟨-, hWh, -⟩ := heisR_live A M F κ' a ha
  have h := congrArg conjTranspose (heisR_mul_gBT κ' n (N' := N) (P' := P) hS' a ha κ)
  rw [← gBT_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, hWh,
    conjTranspose_smul, conjTranspose_conjTranspose] at h
  rw [h, Complex.star_def, Complex.conj_ofReal]

/-- **Dead characters of the twisted Gram matrices vanish**, as those of the Gram matrices. -/
theorem sum_chiR_gBT_dead (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    {Φ Φ' : Finset (jlevelW (compMagic A M F) n).B.L}
    (hΦ : jbadToW (compMagic A M F) n Φ ⊆ leafW A M F)
    (hΦ' : jbadToW (compMagic A M F) n Φ' ⊆ leafW A M F)
    {N N' : (jlevelW (compMagic A M F) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F) n).B.Q → F2)
        ((jlevelW (compMagic A M F) n).B.Q → F2) ℂ}
    (hN : N ∈ Frames ((lvn A M F n).slice κ') Φ)
    (hN' : N' ∈ Frames ((lvn A M F n).slice κ') Φ') (P P' : Fr (Rm × F.Lv))
    (a : (compW A M F).C.L → Bool) (hW : ((lv0 A M F).slice κ').heis 0 a = none) :
    ∑ κ, (chiR a κ : ℂ) • gBT A M F κ' n N N' P P' κ = 0 := by
  have h := sum_chiR_gBW_dead A M F κ' n hΦ hΦ' hN hN' a hW
  calc ∑ κ, (chiR a κ : ℂ) • gBT A M F κ' n N N' P P' κ =
        pmat P.1 P.2 * (∑ κ, (chiR a κ : ℂ) • gBW A M F κ' n N N' κ) * (pmat P'.1 P'.2)ᴴ := by
        simp only [gBT, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    _ = 0 := by rw [h, Matrix.mul_zero, Matrix.zero_mul]

-- SKEL unit=g15.dsup_fourier size=M route=gT_eq/isLocalMat_sum_gBW: exists_spath, sgnFr cancels
/-- **The total twisted Gram matrix acts on `T` only**: by twisted covariance off `T`, the sum
over the logical records of the twisted Gram matrices commutes with `X_q` and `Z_q` for every
raw qubit `q` outside `T`. -/
theorem isLocalMat_sum_gBT (κ' : (compW A M F).C.L → Bool) (n : ℕ) {T : Finset (Rm × F.Lv)}
    {N N' : (jlevelW (compMagic A M F) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F) n).B.Q → F2)
        ((jlevelW (compMagic A M F) n).B.Q → F2) ℂ}
    {P P' : Fr (Rm × F.Lv)} (hC : TwistCov A M F κ' n T N N' P P') :
    IsLocalMat T (∑ κ, gBT A M F κ' n N N' P P' κ) := by
  sorry

-- SKEL unit=g15.dsup_fourier size=M route=eq_of_chiR_smul: dead by sum_chiR_gBT_dead, live W_a T'
/-- **Fourier inversion of the twisted Gram matrices**: with twisted support on both sides, each
twisted Gram matrix is the ideal effect times the total twisted Gram matrix. -/
theorem gBT_eq_gR_mul (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    {Φ Φ' : Finset (jlevelW (compMagic A M F) n).B.L}
    (hΦ : jbadToW (compMagic A M F) n Φ ⊆ leafW A M F)
    (hΦ' : jbadToW (compMagic A M F) n Φ' ⊆ leafW A M F)
    {N N' : (jlevelW (compMagic A M F) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F) n).B.Q → F2)
        ((jlevelW (compMagic A M F) n).B.Q → F2) ℂ}
    (hN : N ∈ Frames ((lvn A M F n).slice κ') Φ)
    (hN' : N' ∈ Frames ((lvn A M F n).slice κ') Φ') {P P' : Fr (Rm × F.Lv)}
    (hS : TwistSupp A M F κ' n N P) (hS' : TwistSupp A M F κ' n N' P')
    (κ : (compW A M F).C.L → Bool) :
    gBT A M F κ' n N N' P P' κ = gR A M F κ' κ * ∑ κ₀, gBT A M F κ' n N N' P P' κ₀ := by
  sorry

-- SKEL unit=g15.dsup_fourier size=M route=untwist gBT_eq_gR_mul by pmat P, P' (pmat unitary)
/-- **Lemma 15.7 in Gram form from twisted support and covariance.** Let two fault runs on
leaf-faulty paths `Φ` and `Φ'` have twisted support with raw Pauli frames `P` and `P'`, and
twisted covariance off their common bad leaves, with `P'` on the bad leaves of `Φ'`. Then there
is one operator `Y` on the bad leaves of `Φ'` such that the decoded Gram form of the runs is
`⟨P ψ, gR κ' κ (Y φ)⟩`. -/
theorem gram_eq_of_twist (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    {Φ Φ' : Finset (jlevelW (compMagic A M F) n).B.L}
    (hΦ : jbadToW (compMagic A M F) n Φ ⊆ leafW A M F)
    (hΦ' : jbadToW (compMagic A M F) n Φ' ⊆ leafW A M F)
    {N N' : (jlevelW (compMagic A M F) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F) n).B.Q → F2)
        ((jlevelW (compMagic A M F) n).B.Q → F2) ℂ}
    (hN : N ∈ Frames ((lvn A M F n).slice κ') Φ)
    (hN' : N' ∈ Frames ((lvn A M F n).slice κ') Φ') {P P' : Fr (Rm × F.Lv)}
    (hP' : IsLocalMat (leafBad A M F n Φ') (pmat P'.1 P'.2))
    (hS : TwistSupp A M F κ' n N P) (hS' : TwistSupp A M F κ' n N' P')
    (hC : TwistCov A M F κ' n (leafBad A M F n Φ ∩ leafBad A M F n Φ') N N' P P') :
    ∃ Y : Matrix (Rm × F.Lv → F2) (Rm × F.Lv → F2) ℂ, IsLocalMat (leafBad A M F n Φ') Y ∧
      ∀ (ψ φ : (Rm × F.Lv → F2) → ℂ) (κ : (compW A M F).C.L → Bool),
        gramQ (readQ ((lvn A M F n).slice κ')) (runW A M F n N ψ) (runW A M F n N' φ) κ =
          star (pmat P.1 P.2 *ᵥ ψ) ⬝ᵥ (gR A M F κ' κ *ᵥ (Y *ᵥ φ)) := by
  sorry

end QHam
