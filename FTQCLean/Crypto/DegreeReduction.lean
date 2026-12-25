/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Crypto.MultipartyFourier

/-!
# Transversal Toffoli gates and degree reduction on polynomial sharings

Crépeau, Gottesman and Smith (arXiv:quant-ph/0206138, Section 1.3, "Fourier and Toffoli gates")
compute on data shared with a polynomial code in which products are possible. The product of two
polynomials of degree at most `δ` has degree at most `2 δ`, so a Toffoli gate that acts share by
share writes its result into a block of the code with the larger degree `δ' ≥ 2 δ`. A **degree
reduction** then brings this block back to degree `δ`. The circuit is due to Gottesman and Bennett:

1. prepare an ancilla block in the state `∑ₐ |ā⟩` of the code with degree `δ`;
2. add the ancilla to the data, share by share;
3. measure the data block in the computational basis; the outcome is a word of shares of some `b`;
4. apply `X^b S₋₁`, that is `z ↦ b - z`, to every share of the ancilla.

The ancilla block now holds the data, with degree `δ`. Only the measurement needs communication.

Thresholds are used in place of degrees, as in the other files: `k = δ + 1` and `k' = δ' + 1`.

## Main definitions

* `PolynomialSharing.transversalToffoli`: the Toffoli gate on every share.
* `PolynomialSharing.targetThresholds`: the thresholds `(k, k, k')` of its three blocks.
  `PolynomialSharing.toffoliThresholds` is for the gadget with a magic state: `(k, k, n + 1 - k)`.
* `PolynomialSharing.shareWith`: a state of a secret and a further system, with the secret shared.
* `PolynomialSharing.sumFromAncilla`, `PolynomialSharing.reducePost`: steps 2 and 3.

## Main statements

* `PolynomialSharing.permMatrix_transversalToffoli_mul_encoderMixed`: for `2 k - 1 ≤ k'` the
  transversal gate on blocks with the thresholds `(k, k, k')` is the encoded Toffoli gate.
* `PolynomialSharing.degreeReduction`: the circuit takes a sharing with threshold `k'` to the
  sharing of the same state with threshold `k ≤ k'`, for every outcome. The secret may be entangled
  with any other system.
* `PolynomialSharing.reducePost_eq_zero`: outcomes that are not words of shares do not occur.
* `PolynomialSharing.existsUnique_outcome`: `b` is determined if at most `t` of the broadcast
  outcomes are false and `n ≥ k' + 2 t`.

## Restrictions

The players follow the circuit, except that they may broadcast false outcomes. The ancilla is
assumed to be correct.
-/

open Finset Matrix

namespace PolynomialSharing

variable {F : Type} [Field F] {ι : Type} {α : ι → F} {k k' : ℕ}

/-! ### The transversal Toffoli gate -/

/-- The Toffoli gate `|a, b, c⟩ ↦ |a, b, c + a b⟩` applied to the shares of every player. -/
def transversalToffoli : Equiv.Perm (Fin 3 → ι → F) where
  toFun x := ![x 0, x 1, x 2 + x 0 * x 1]
  invFun x := ![x 0, x 1, x 2 - x 0 * x 1]
  left_inv x := by
    funext b
    fin_cases b <;> simp
  right_inv x := by
    funext b
    fin_cases b <;> simp

/-- The thresholds `(k, k, k')` of the two factors and the target. -/
def targetThresholds (k k' : ℕ) : Fin 3 → ℕ := ![k, k, k']

/-- Shares go to shares of the result, and only shares do. -/
theorem isShare_transversalToffoli_iff (hkk : 2 * k - 1 ≤ k') (s : Fin 3 → F)
    (x : Fin 3 → ι → F) :
    (∀ b, IsShare α (targetThresholds k k' b) (toffoliPerm 1 s b) (transversalToffoli x b)) ↔
      ∀ b, IsShare α (targetThresholds k k' b) (s b) (x b) := by
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
  change (IsShare α k (s 0) (x 0) ∧ IsShare α k (s 1) (x 1) ∧
      IsShare α k' (s 2 + 1 * s 0 * s 1) (x 2 + x 0 * x 1)) ↔
    IsShare α k (s 0) (x 0) ∧ IsShare α k (s 1) (x 1) ∧ IsShare α k' (s 2) (x 2)
  refine and_congr_right fun h0 => and_congr_right fun h1 => ?_
  have h : IsShare α k' (s 0 * s 1) (x 0 * x 1) := (h0.mul h1).mono (by omega)
  rw [one_mul]
  exact ⟨fun h2 => by simpa using h2.sub h, fun h2 => h2.add h⟩

section States

variable [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]

/-- **The Toffoli gate is transversal into a block of larger degree** (Crépeau–Gottesman–Smith,
Section 1.3): if the first two blocks have threshold `k` and the target has threshold
`k' ≥ 2 k - 1`, the gate on every share is the encoded gate. -/
theorem permMatrix_transversalToffoli_mul_encoderMixed (hα : Function.Injective α) (hk1 : 1 ≤ k)
    (hkk : 2 * k - 1 ≤ k') (hk' : k' ≤ Fintype.card ι) :
    Qudit.permMatrix transversalToffoli * encoderMixed α (targetThresholds k k') =
      encoderMixed α (targetThresholds k k') * Qudit.permMatrix (toffoliPerm (1 : F)) := by
  have hκ1 : ∀ b : Fin 3, 1 ≤ targetThresholds k k' b := by
    simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
    exact ⟨hk1, hk1, by change 1 ≤ k'; omega⟩
  have hκ : ∀ b : Fin 3, targetThresholds k k' b ≤ Fintype.card ι := by
    simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
    exact ⟨by change k ≤ _; omega, by change k ≤ _; omega, hk'⟩
  ext x s
  have hl : (Qudit.permMatrix transversalToffoli * encoderMixed α (targetThresholds k k') :
      Matrix (Fin 3 → ι → F) (Fin 3 → F) ℂ) x s =
      encoderMixed α (targetThresholds k k') (transversalToffoli.symm x) s := by
    rw [Matrix.mul_apply, sum_eq_single (transversalToffoli.symm x)]
    · simp [Qudit.permMatrix_apply]
    · intro y _ hy
      rw [Qudit.permMatrix_apply, ite_eq_right, zero_mul]
      rintro rfl
      exact hy (Equiv.symm_apply_apply _ _).symm
    · exact fun h => absurd (mem_univ _) h
  have hr : (encoderMixed α (targetThresholds k k') * Qudit.permMatrix (toffoliPerm (1 : F)) :
      Matrix (Fin 3 → ι → F) (Fin 3 → F) ℂ) x s =
      encoderMixed α (targetThresholds k k') x (toffoliPerm 1 s) := by
    rw [Matrix.mul_apply, sum_eq_single (toffoliPerm 1 s)]
    · simp [Qudit.permMatrix_apply]
    · intro y _ hy
      rw [Qudit.permMatrix_apply, ite_eq_right hy, mul_zero]
    · exact fun h => absurd (mem_univ _) h
  rw [hl, hr]
  have h := isShare_transversalToffoli_iff (α := α) hkk s (transversalToffoli.symm x)
  rw [Equiv.apply_symm_apply] at h
  by_cases hx : ∀ b, IsShare α (targetThresholds k k' b) (s b) (transversalToffoli.symm x b)
  · rw [encoderMixed_apply_of_isShare hα hκ hx, encoderMixed_apply_of_isShare hα hκ (h.2 hx)]
  · rw [encoderMixed_apply_of_not hκ1 hx, encoderMixed_apply_of_not hκ1 fun h' => hx (h.1 h')]

/-! ### Degree reduction -/

omit [DecidableEq ι] in
/-- The value of a superposition of shared secrets at a word of shares of `s`. -/
theorem sum_mul_shareState (hα : Function.Injective α) (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι)
    (v : F → ℂ) {s : F} {x : ι → F} (hx : IsShare α k s x) :
    ∑ a, v a * shareState α k a x = v s := by
  rw [sum_eq_single s, shareState_apply_of_isShare hα hk hx, mul_one]
  · intro a _ ha
    rw [shareState_apply_of_not_isShare hk1 fun h => ha (h.secret_eq hα hk hx), mul_zero]
  · exact fun h => absurd (mem_univ _) h

omit [DecidableEq ι] in
theorem sum_mul_shareState_eq_zero (hk1 : 1 ≤ k) (v : F → ℂ) {x : ι → F}
    (hx : ∀ s, ¬ IsShare α k s x) : ∑ a, v a * shareState α k a x = 0 :=
  sum_eq_zero fun a _ => by rw [shareState_apply_of_not_isShare hk1 (hx a), mul_zero]

variable {E : Type} [Fintype E] [DecidableEq E]

/-- The state `v` of a further system `E` and a secret, after the secret is shared with
threshold `k`. -/
noncomputable def shareWith (α : ι → F) (k : ℕ) (v : E × F → ℂ) : E × (ι → F) → ℂ :=
  fun p => ∑ s, v (p.1, s) * shareState α k s p.2

/-- The `SUM` gate from the ancilla (second register) to the data, on every share. -/
def sumFromAncilla : Equiv.Perm ((E × (ι → F)) × (ι → F)) where
  toFun p := ((p.1.1, p.1.2 + p.2), p.2)
  invFun p := ((p.1.1, p.1.2 - p.2), p.2)
  left_inv p := by simp
  right_inv p := by simp

/-- The state of the ancilla after the `SUM` gates and the outcome `y` of the measurement of the
data (unnormalized). -/
noncomputable def reducePost (Ψ : E × (ι → F) → ℂ) (w : (ι → F) → ℂ) (y : ι → F) :
    E × (ι → F) → ℂ :=
  fun p => (Qudit.permMatrix sumFromAncilla *ᵥ fun q : (E × (ι → F)) × (ι → F) =>
    Ψ q.1 * w q.2) ((p.1, y), p.2)

theorem reducePost_apply (Ψ : E × (ι → F) → ℂ) (w : (ι → F) → ℂ) (y : ι → F) (e : E)
    (z : ι → F) : reducePost Ψ w y (e, z) = Ψ (e, y - z) * w z := by
  rw [reducePost, mulVec, dotProduct, sum_eq_single ((e, y - z), z)]
  · simp [Qudit.permMatrix_apply, sumFromAncilla]
  · intro q _ hq
    rw [Qudit.permMatrix_apply, ite_eq_right, zero_mul]
    intro h
    exact hq (by rw [← sumFromAncilla.symm_apply_apply q, ← h]; rfl)
  · exact fun h => absurd (mem_univ _) h

/-- The ancilla `∑ₐ |ā⟩` with threshold `k`. -/
noncomputable def plusShare (α : ι → F) (k : ℕ) : (ι → F) → ℂ :=
  fun z => ∑ a, shareState α k a z

/-- **Degree reduction** (Crépeau–Gottesman–Smith, Section 1.3; circuit of Gottesman and Bennett).
Let `v` be a state of a secret and a system `E`, with the secret shared with threshold `k'`. Add an
ancilla `∑ₐ |ā⟩` with threshold `k ≤ k'` to the data, measure the data with an outcome `y` that is a
word of shares of `b`, and apply `z ↦ b - z` to every share of the ancilla. The result is `v` with
the secret shared with threshold `k`. All outcomes have the same weight. -/
theorem degreeReduction (hα : Function.Injective α) (hk1 : 1 ≤ k) (hkk : k ≤ k')
    (hk' : k' ≤ Fintype.card ι) (v : E × F → ℂ) {b : F} {y : ι → F} (hy : IsShare α k' b y) :
    Qudit.permMatrix ((Equiv.refl E).prodCongr (Equiv.subLeft fun _ : ι => b)) *ᵥ
      reducePost (shareWith α k' v) (plusShare α k) y = shareWith α k v := by
  have hk := hkk.trans hk'
  have hconst : IsShare α k b fun _ => b :=
    ⟨Polynomial.C b, Polynomial.mem_degreeLT.2
      (Polynomial.degree_C_le.trans_lt (by exact_mod_cast hk1)), by simp, by simp⟩
  funext ⟨e, z⟩
  have hpost : (Qudit.permMatrix ((Equiv.refl E).prodCongr (Equiv.subLeft fun _ : ι => b)) *ᵥ
      reducePost (shareWith α k' v) (plusShare α k) y) (e, z) =
      reducePost (shareWith α k' v) (plusShare α k) y (e, (fun _ => b) - z) := by
    rw [mulVec, dotProduct, sum_eq_single (e, (fun _ => b) - z)]
    · simp [Qudit.permMatrix_apply]
    · rintro ⟨e', z'⟩ - hq
      rw [Qudit.permMatrix_apply, ite_eq_right, zero_mul]
      intro h
      simp only [Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq,
        Equiv.subLeft_apply, Prod.mk.injEq] at h
      exact hq (by rw [h.1, h.2, sub_sub_cancel])
    · exact fun h => absurd (mem_univ _) h
  rw [hpost, reducePost_apply]
  simp only [shareWith, plusShare]
  by_cases hz : ∃ s, IsShare α k s z
  · obtain ⟨s, hz⟩ := hz
    have h1 : IsShare α k' s (y - ((fun _ => b) - z)) := by
      simpa using hy.sub ((hconst.sub hz).mono hkk)
    have h2 := sum_mul_shareState hα hk1 hk (fun _ => 1) (hconst.sub hz)
    simp only [one_mul] at h2
    rw [sum_mul_shareState hα (hk1.trans hkk) hk' (fun s => v (e, s)) h1, h2, mul_one,
      sum_mul_shareState hα hk1 hk (fun s => v (e, s)) hz]
  · have h2 := sum_mul_shareState_eq_zero hk1 (fun _ => 1) (x := (fun _ => b) - z) (α := α)
      fun s hs => hz ⟨b - s, by simpa using hconst.sub hs⟩
    simp only [one_mul] at h2
    rw [h2, mul_zero, sum_mul_shareState_eq_zero hk1 _ fun s hs => hz ⟨s, hs⟩]

/-- **Outcomes that are not words of shares do not occur** in the degree reduction. -/
theorem reducePost_eq_zero (hk1 : 1 ≤ k) (hkk : k ≤ k') (v : E × F → ℂ) {y : ι → F}
    (hy : ∀ b, ¬ IsShare α k' b y) : reducePost (shareWith α k' v) (plusShare α k) y = 0 := by
  funext ⟨e, z⟩
  rw [reducePost_apply]
  by_cases hz : ∃ s, IsShare α k s z
  · obtain ⟨s, hz⟩ := hz
    have : shareWith α k' v (e, y - z) = 0 :=
      sum_mul_shareState_eq_zero (hk1.trans hkk) (fun s => v (e, s)) fun a ha =>
        hy (a + s) (by simpa using ha.add (hz.mono hkk))
    rw [this, zero_mul, Pi.zero_apply]
  · have h2 := sum_mul_shareState_eq_zero hk1 (fun _ => 1) (α := α) fun s hs => hz ⟨s, hs⟩
    simp only [one_mul] at h2
    rw [plusShare, h2, mul_zero, Pi.zero_apply]

end States

/-- **The correction does not depend on the cheaters**: if `n ≥ k' + 2 t` and the broadcast word
`y'` differs from the outcome `y` on at most `t` sites, then `b` is the only secret with a word of
shares that differs from `y'` on at most `t` sites. -/
theorem existsUnique_outcome [Fintype ι] {t : ℕ} (hα : Function.Injective α)
    (hn : k' + 2 * t ≤ Fintype.card ι) {b : F} {y y' : ι → F} (hy : IsShare α k' b y)
    {T : Finset ι} (hT : #T ≤ t) (hyy : ∀ i ∉ T, y' i = y i) :
    ∃! c, ∃ x, IsShare α k' c x ∧ ∃ T' : Finset ι, #T' ≤ t ∧ ∀ i ∉ T', y' i = x i :=
  ⟨b, ⟨y, hy, T, hT, hyy⟩, fun _ ⟨_, hx, _, hT', h⟩ => hx.eq_of_agree_off hα hn hy hT' hT h hyy⟩

end PolynomialSharing
