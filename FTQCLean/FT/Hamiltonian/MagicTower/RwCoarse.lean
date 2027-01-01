/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.MagicTower.RwSupport
import FTQCLean.FT.Hamiltonian.MagicTower.DistGramLeaf

/-!
# Lemma 15.7 in Gram form with operators on the union of the bad leaves

For two fault paths of the scheduled tower with injection whose level-`0` bad sets are leaves,
the decoded Gram form of their fault runs at the logical record `κ` is
`∑_i ⟨X_i ψ, gR κ' κ (Y_i φ)⟩`, with `X_i` and `Y_i` on the union `S` of the bad leaves of the
two paths. The form with `X_i` on the bad leaves of the first path and `Y_i` on those of the
second is not claimed: it does not follow from support and covariance.

Let `B κ` be the Gram matrix of the runs (`QHam.SMagic.gBW`) and `B̂ a = ∑_κ χ_a(κ) B κ`.
* `B̂ a = 0` for a dead character (`QHam.SMagic.sum_chiR_gBW_dead`).
* For a live `a` with Heisenberg operator `W_a`, the product `Z_a = B̂ a W_a` acts on `S`: the
  frames off `S` multiply `B̂ a` and `W_a` by the same sign.
* The live characters form a group on which `a ↦ W_a` is multiplicative. If `W_c` commutes
  with the Pauli operators on `S`, then `W_c B κ = χ_c(κ) B κ` (support), so `Z_{a + c} = Z_a`.
* Averaging over the Pauli operators `Q` on `S` kills the Pauli operators that are not trivial
  on `S`. Hence the map `E ↦ ∑_{a live} ∑_Q Z_a (W_a Q W_a) E Qᴴ`, suitably normalized, sends
  `W_b` to `Z_b W_b = B̂ b` for every live `b`, and by Fourier inversion `gR κ' κ` to `B κ`.

## Main statements

* `QHam.SMagic.heisR_add`: the raw Heisenberg operators are multiplicative on the live characters.
* `QHam.SMagic.isLocalMat_sum_chiR_gBW_mul_heisR`: `B̂ a W_a` acts on the union of the bad leaves.
* `QHam.gram_coarse_rw`: the Gram form with operators on the union of the bad leaves.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Lemma 15.7 (p. 312).
-/

open Matrix Finset

namespace QHam

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower

/-! ### Pauli averages -/

section Average

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **A matrix invariant under the Pauli frames trivial on `S` acts only on `S`.** -/
theorem isLocalMat_of_conj {S : Finset Q} {T : Matrix (Q → F2) (Q → F2) ℂ}
    (h : ∀ u : Fr Q, (∀ r ∈ S, u.1 r = 0 ∧ u.2 r = 0) →
      (pmat u.1 u.2)ᴴ * T * pmat u.1 u.2 = T) : IsLocalMat S T := by
  refine isLocalMat_of_pauli _ (fun q hq y y' => ?_) (fun q hq y y' => ?_)
  · have h := congrFun (congrFun (h (Pi.single q 1, 0) fun r hr =>
      ⟨Pi.single_eq_of_ne (by rintro rfl; exact hq hr) _, rfl⟩) y) y'
    rw [conj_apply_bv] at h
    simp only [pmat_x_bv, star_bv_dot_mulVec_bv] at h
    exact h
  · have h := congrFun (congrFun (h (0, Pi.single q 1) fun r hr =>
      ⟨rfl, Pi.single_eq_of_ne (by rintro rfl; exact hq hr) _⟩) y) y'
    rw [conj_apply_bv] at h
    simp only [pmat_z_bv, mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul,
      star_bv_dot_mulVec_bv, F2.star_sign, single_dotProduct, one_mul, smul_eq_mul] at h
    linear_combination h

/-- **Covariance of the Fourier coefficients**: if conjugation by `U` shifts a family of
matrices indexed by the records by `t`, it multiplies each Fourier coefficient
`∑_κ χ_a(κ) G_κ` by `χ_a(t)`. -/
theorem conj_sum_chiR {L X : Type} [Fintype L] [DecidableEq L] [Fintype X] (U : Matrix X X ℂ)
    {G : (L → Bool) → Matrix X X ℂ} {t : L → Bool} (h : ∀ κ, Uᴴ * G κ * U = G (κ + t))
    (a : L → Bool) :
    Uᴴ * (∑ κ, (chiR a κ : ℂ) • G κ) * U = (chiR a t : ℂ) • ∑ κ, (chiR a κ : ℂ) • G κ := by
  rw [← sum_smul_conj]
  simp only [h]
  exact sum_chiR_shift G a t

/-- **Conjugating by a product of Pauli frames** is conjugating by each in turn:
`X^{a + a'} Z^{b + b'}` is `X^a Z^b X^{a'} Z^{b'}` up to a sign. -/
theorem pmat_add_conj (a b a' b' : Q → F2) (M : Matrix (Q → F2) (Q → F2) ℂ) :
    pmat (a + a') (b + b') * M * (pmat (a + a') (b + b'))ᴴ =
      pmat a b * (pmat a' b' * M * (pmat a' b')ᴴ) * (pmat a b)ᴴ := by
  have h : pmat (a + a') (b + b') = F2.sign ℂ (b ⬝ᵥ a') • (pmat a b * pmat a' b') := by
    rw [CSSTower.pmat_mul_pmat, smul_smul, F2.sign_mul_self, one_smul]
  rw [h, conjTranspose_smul, conjTranspose_mul, F2.star_sign]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, F2.sign_mul_self, one_smul,
    Matrix.mul_assoc]

/-- **The Pauli average on `S` of an operator that a frame on `S` negates vanishes.** -/
theorem sum_pmat_conj_eq_zero {S : Finset Q} {u₀ : Fr Q}
    (hu₀ : ∀ r ∉ S, u₀.1 r = 0 ∧ u₀.2 r = 0) {M : Matrix (Q → F2) (Q → F2) ℂ}
    (hM : pmat u₀.1 u₀.2 * M * (pmat u₀.1 u₀.2)ᴴ = -M) :
    ∑ u : Fr Q, (if ∀ r ∉ S, u.1 r = 0 ∧ u.2 r = 0 then
      pmat u.1 u.2 * M * (pmat u.1 u.2)ᴴ else 0) = 0 := by
  set s := ∑ u : Fr Q, (if ∀ r ∉ S, u.1 r = 0 ∧ u.2 r = 0 then
    pmat u.1 u.2 * M * (pmat u.1 u.2)ᴴ else 0)
  have hiff : ∀ u : Fr Q, (∀ r ∉ S, (u + u₀).1 r = 0 ∧ (u + u₀).2 r = 0) ↔
      ∀ r ∉ S, u.1 r = 0 ∧ u.2 r = 0 := fun u =>
    forall_congr' fun r => imp_congr_right fun hr => by
      rw [Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.add_apply, (hu₀ r hr).1, (hu₀ r hr).2,
        add_zero, add_zero]
  have e : s = -s := by
    calc s = ∑ u : Fr Q, (if ∀ r ∉ S, (u + u₀).1 r = 0 ∧ (u + u₀).2 r = 0 then
          pmat (u + u₀).1 (u + u₀).2 * M * (pmat (u + u₀).1 (u + u₀).2)ᴴ else 0) :=
          (Fintype.sum_equiv (Equiv.addRight u₀) _ _ fun _ => rfl).symm
      _ = ∑ u : Fr Q, -(if ∀ r ∉ S, u.1 r = 0 ∧ u.2 r = 0 then
          pmat u.1 u.2 * M * (pmat u.1 u.2)ᴴ else 0) := by
          refine sum_congr rfl fun u _ => ?_
          by_cases hu : ∀ r ∉ S, u.1 r = 0 ∧ u.2 r = 0
          · rw [ite_eq_left ((hiff u).mpr hu), ite_eq_left hu, Prod.fst_add, Prod.snd_add,
              pmat_add_conj, hM, Matrix.mul_neg, Matrix.neg_mul]
          · rw [ite_eq_right (fun h => hu ((hiff u).mp h)), ite_eq_right hu, neg_zero]
      _ = -s := by rw [sum_neg_distrib]
  have h2 : (2 : ℂ) • s = 0 := by
    rw [two_smul]
    nth_rewrite 1 [e]
    exact neg_add_cancel s
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- **The Pauli average on `S` of an operator commuting with the frames on `S`** is the
operator times the number of these frames. -/
theorem sum_pmat_conj_of_commute {S : Finset Q} {M : Matrix (Q → F2) (Q → F2) ℂ}
    (hM : ∀ u : Fr Q, (∀ r ∉ S, u.1 r = 0 ∧ u.2 r = 0) →
      M * pmat u.1 u.2 = pmat u.1 u.2 * M) :
    ∑ u : Fr Q, (if ∀ r ∉ S, u.1 r = 0 ∧ u.2 r = 0 then
      pmat u.1 u.2 * M * (pmat u.1 u.2)ᴴ else 0) =
      ((univ.filter fun u : Fr Q => ∀ r ∉ S, u.1 r = 0 ∧ u.2 r = 0).card : ℂ) • M := by
  rw [← sum_filter, Nat.cast_smul_eq_nsmul ℂ, ← sum_const]
  refine sum_congr rfl fun u hu => ?_
  rw [← hM u (mem_filter.mp hu).2, Matrix.mul_assoc, pmat_mul_conjTranspose_self,
    Matrix.mul_one]

/-- **A unitary conjugating `M` to `±M` without commuting with it conjugates it to `-M`.** -/
theorem conj_eq_neg_of_ne {X : Type} [Fintype X] [DecidableEq X] {U M : Matrix X X ℂ}
    (hU : U * Uᴴ = 1) {χ : ℝ} (hχ : χ = 1 ∨ χ = -1) (h : Uᴴ * M * U = (χ : ℂ) • M)
    (hne : M * U ≠ U * M) : U * M * Uᴴ = -M := by
  have e : U * (Uᴴ * M * U) * Uᴴ = M := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul, Matrix.mul_assoc, hU,
      Matrix.mul_one]
  rcases hχ with rfl | rfl
  · refine absurd ?_ hne
    rw [Complex.ofReal_one, one_smul] at h
    calc M * U = U * (Uᴴ * M * U) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul]
      _ = U * M := by rw [h]
  · rw [h, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, Matrix.mul_neg,
      Matrix.neg_mul] at e
    exact neg_eq_iff_eq_neg.mp e

/-- **The Pauli average on `S` as a Gram form** (the algebraic core of Lemma 15.7 with operators
on `S`). Let `W_a` be a family of operators indexed by the characters of the records, each
either `0` (dead) or an involution (live), multiplicative from a live character, and multiplied
by a sign `χ_a(t_u)` under conjugation by every Pauli frame `u`. Let `B̂_a` vanish at the dead
characters, let `B̂_a W_a` act on `S` for the live ones, and let `B̂_{a + c} = W_c B̂_a` whenever
`W_c` is live and commutes with the Pauli frames on `S`. Then
`B̂_a = ∑_i X_iᴴ W_a Y_i` for every character `a`, with all `X_i` and `Y_i` on `S`. -/
theorem exists_sum_conj_eq {L : Type} [Fintype L] {S : Finset Q}
    {W Bh : (L → Bool) → Matrix (Q → F2) (Q → F2) ℂ}
    (hadd : ∀ a b, W a ≠ 0 → W (a + b) = W a * W b) (hinv : ∀ a, W a ≠ 0 → W a * W a = 1)
    (hdead : ∀ a, W a = 0 → Bh a = 0) (hloc : ∀ a, W a ≠ 0 → IsLocalMat S (Bh a * W a))
    (hconj : ∀ u : Fr Q, ∃ t : L → Bool, ∀ a,
      (pmat u.1 u.2)ᴴ * W a * pmat u.1 u.2 = (chiR a t : ℂ) • W a)
    (hleft : ∀ a c, W c ≠ 0 → (∀ P : Fr Q, (∀ r ∉ S, P.1 r = 0 ∧ P.2 r = 0) →
      W c * pmat P.1 P.2 = pmat P.1 P.2 * W c) → Bh (a + c) = W c * Bh a) :
    ∃ (m : ℕ) (X Y : Fin m → Matrix (Q → F2) (Q → F2) ℂ), (∀ i, IsLocalMat S (X i)) ∧
      (∀ i, IsLocalMat S (Y i)) ∧ ∀ a, ∑ i, (X i)ᴴ * W a * Y i = Bh a := by
  classical
  obtain ⟨LS, hLS⟩ : ∃ LS : Finset (L → Bool), ∀ c, c ∈ LS ↔ W c ≠ 0 ∧
      ∀ P : Fr Q, (∀ r ∉ S, P.1 r = 0 ∧ P.2 r = 0) →
        W c * pmat P.1 P.2 = pmat P.1 P.2 * W c :=
    ⟨univ.filter fun c => W c ≠ 0 ∧ ∀ P : Fr Q, (∀ r ∉ S, P.1 r = 0 ∧ P.2 r = 0) →
      W c * pmat P.1 P.2 = pmat P.1 P.2 * W c, fun c => by rw [mem_filter, and_iff_right
        (mem_univ c)]⟩
  set U := univ.filter fun u : Fr Q => ∀ r ∉ S, u.1 r = 0 ∧ u.2 r = 0 with hU
  have hcancel : ∀ a b : L → Bool, b + (a + b) = a := fun a b => by
    rw [add_comm a b, ← add_assoc, bvec_add_self, zero_add]
  have hne : ∀ a c, W a ≠ 0 → W c ≠ 0 → W (a + c) ≠ 0 := fun a c ha hc h => by
    have h1 : W a * W c * (W c * W a) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (W c), hinv c hc, Matrix.one_mul, hinv a ha]
    rw [← hadd a c ha, h, Matrix.zero_mul] at h1
    exact zero_ne_one h1
  -- `B̂_b W_b` is constant on the classes of the characters off `S`
  have hZ : ∀ b c, W b ≠ 0 → c ∈ LS → Bh (b + c) * W (b + c) = Bh b * W b := by
    intro b c hb hc
    obtain ⟨hc0, hcomm⟩ := (hLS c).mp hc
    have hWc : IsLocalMat (univ \ S) (W c) := isLocalMat_of_conj fun u hu => by
      rw [Matrix.mul_assoc, hcomm u fun r hr => hu r (mem_sdiff.mpr ⟨mem_univ r, hr⟩),
        ← Matrix.mul_assoc, pmat_conjTranspose_mul_self, Matrix.one_mul]
    have hcm := (hloc b hb).commute hWc disjoint_sdiff
    rw [hleft b c hc0 hcomm, hadd b c hb]
    calc W c * Bh b * (W b * W c) = W c * (Bh b * W b * W c) := by
          simp only [Matrix.mul_assoc]
      _ = Bh b * W b := by rw [hcm, ← Matrix.mul_assoc, hinv c hc0, Matrix.one_mul]
  -- the Pauli average on `S` keeps the characters off `S` and kills the others
  have hA : ∀ c, ∑ u : Fr Q, (if ∀ r ∉ S, u.1 r = 0 ∧ u.2 r = 0 then
      pmat u.1 u.2 * W c * (pmat u.1 u.2)ᴴ else 0) =
        if c ∈ LS then (U.card : ℂ) • W c else 0 := by
    intro c
    split_ifs with hc
    · exact sum_pmat_conj_of_commute ((hLS c).mp hc).2
    · by_cases hc0 : W c = 0
      · simp [hc0]
      · have h : ¬ ∀ P : Fr Q, (∀ r ∉ S, P.1 r = 0 ∧ P.2 r = 0) →
            W c * pmat P.1 P.2 = pmat P.1 P.2 * W c := fun h => hc ((hLS c).mpr ⟨hc0, h⟩)
        simp only [not_forall] at h
        obtain ⟨u₀, hu₀, hne₀⟩ := h
        obtain ⟨t, ht⟩ := hconj u₀
        exact sum_pmat_conj_eq_zero hu₀ (conj_eq_neg_of_ne (pmat_mul_conjTranspose_self _ _)
          (chiR_pm c t) (ht c) hne₀)
  -- one term of the map, at the live character `b`
  have hT : ∀ b, W b ≠ 0 → ∀ a₀, ∑ u : Fr Q, (if ∀ r ∉ S, u.1 r = 0 ∧ u.2 r = 0 then
      Bh a₀ * W a₀ * (W a₀ * pmat u.1 u.2 * W a₀) * W b * (pmat u.1 u.2)ᴴ else 0) =
        if a₀ + b ∈ LS then (U.card : ℂ) • Bh b else 0 := by
    intro b hb a₀
    have e : ∑ u : Fr Q, (if ∀ r ∉ S, u.1 r = 0 ∧ u.2 r = 0 then
        Bh a₀ * W a₀ * (W a₀ * pmat u.1 u.2 * W a₀) * W b * (pmat u.1 u.2)ᴴ else 0) =
          Bh a₀ * W a₀ * W a₀ * ∑ u : Fr Q, (if ∀ r ∉ S, u.1 r = 0 ∧ u.2 r = 0 then
            pmat u.1 u.2 * (W a₀ * W b) * (pmat u.1 u.2)ᴴ else 0) := by
      rw [Matrix.mul_sum]
      refine sum_congr rfl fun u _ => ?_
      split_ifs
      · simp only [Matrix.mul_assoc]
      · rw [Matrix.mul_zero]
    by_cases ha₀ : W a₀ = 0
    · have hn : a₀ + b ∉ LS := fun h => by
        have h1 := hne b (a₀ + b) hb ((hLS _).mp h).1
        rw [hcancel, ha₀] at h1
        exact h1 rfl
      rw [e, ite_eq_right hn, ha₀, Matrix.mul_zero, Matrix.zero_mul]
    · rw [e, ← hadd a₀ b ha₀, hA]
      split_ifs with h
      · have hz := hZ b (a₀ + b) hb h
        rw [hcancel] at hz
        rw [Matrix.mul_smul, Matrix.mul_assoc (Bh a₀ * W a₀), hadd a₀ b ha₀,
          ← Matrix.mul_assoc (W a₀), hinv a₀ ha₀, Matrix.one_mul, hz, Matrix.mul_assoc,
          hinv b hb, Matrix.mul_one]
      · rw [Matrix.mul_zero]
  -- the whole map, at the live character `b`
  have hS : ∀ b, W b ≠ 0 → ∑ a₀, ∑ u : Fr Q, (if ∀ r ∉ S, u.1 r = 0 ∧ u.2 r = 0 then
      Bh a₀ * W a₀ * (W a₀ * pmat u.1 u.2 * W a₀) * W b * (pmat u.1 u.2)ᴴ else 0) =
        ((LS.card : ℂ) * U.card) • Bh b := by
    intro b hb
    rw [sum_congr rfl fun a₀ _ => hT b hb a₀,
      Fintype.sum_equiv (Equiv.addRight b)
        (fun a₀ => if a₀ + b ∈ LS then (U.card : ℂ) • Bh b else 0)
        (fun c => if c ∈ LS then (U.card : ℂ) • Bh b else 0) fun _ => rfl,
      ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul]
  have hpos : ∀ b, W b ≠ 0 → (LS.card : ℂ) * U.card ≠ 0 := by
    intro b hb
    have h0 : W 0 = 1 := by rw [← bvec_add_self b, hadd b b hb, hinv b hb]
    have hLS0 : (0 : L → Bool) ∈ LS := (hLS 0).mpr ⟨by rw [h0]; exact one_ne_zero,
      fun P _ => by rw [h0, Matrix.one_mul, Matrix.mul_one]⟩
    have hU0 : (0 : Fr Q) ∈ U := mem_filter.mpr ⟨mem_univ _, fun r _ => ⟨rfl, rfl⟩⟩
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (card_ne_zero_of_mem hLS0))
      (Nat.cast_ne_zero.mpr (card_ne_zero_of_mem hU0))
  -- the operators, indexed by a character and a Pauli frame
  set X' : (L → Bool) × Fr Q → Matrix (Q → F2) (Q → F2) ℂ := fun i =>
    if ∀ r ∉ S, i.2.1 r = 0 ∧ i.2.2 r = 0 then
      (Bh i.1 * W i.1 * (W i.1 * pmat i.2.1 i.2.2 * W i.1))ᴴ else 0 with hX'
  set Y' : (L → Bool) × Fr Q → Matrix (Q → F2) (Q → F2) ℂ := fun i =>
    if ∀ r ∉ S, i.2.1 r = 0 ∧ i.2.2 r = 0 then
      ((LS.card : ℂ) * U.card)⁻¹ • (pmat i.2.1 i.2.2)ᴴ else 0 with hY'
  have hXY : ∀ a, ∑ i, (X' i)ᴴ * W a * Y' i = Bh a := by
    intro a
    by_cases ha : W a = 0
    · rw [hdead a ha, ha]
      simp
    · rw [Fintype.sum_prod_type]
      calc ∑ a₀, ∑ u, (X' (a₀, u))ᴴ * W a * Y' (a₀, u) =
            ((LS.card : ℂ) * U.card)⁻¹ • ∑ a₀, ∑ u : Fr Q,
              (if ∀ r ∉ S, u.1 r = 0 ∧ u.2 r = 0 then Bh a₀ * W a₀ *
                (W a₀ * pmat u.1 u.2 * W a₀) * W a * (pmat u.1 u.2)ᴴ else 0) := by
            simp only [smul_sum]
            refine sum_congr rfl fun a₀ _ => sum_congr rfl fun u _ => ?_
            simp only [hX', hY']
            split_ifs
            · rw [conjTranspose_conjTranspose, Matrix.mul_smul]
            · rw [conjTranspose_zero, Matrix.zero_mul, Matrix.zero_mul, smul_zero]
        _ = Bh a := by rw [hS a ha, smul_smul, inv_mul_cancel₀ (hpos a ha), one_smul]
  have hX : ∀ i, IsLocalMat S (X' i) := by
    rintro ⟨a₀, u⟩
    simp only [hX']
    split_ifs with hu
    · refine IsLocalMat.conjTranspose ?_
      by_cases ha₀ : W a₀ = 0
      · rw [ha₀, Matrix.mul_zero, Matrix.zero_mul]
        exact isLocalMat_zero S
      · obtain ⟨t, ht⟩ := hconj u
        have hpu : IsLocalMat S (pmat u.1 u.2) := isLocalMat_pmat
          (mem_supF.mpr fun q hq => (hu q hq).1) (mem_supF.mpr fun q hq => (hu q hq).2)
        have h1 : W a₀ * pmat u.1 u.2 = pmat u.1 u.2 * ((chiR a₀ t : ℂ) • W a₀) := by
          rw [← ht a₀, ← Matrix.mul_assoc, ← Matrix.mul_assoc, pmat_mul_conjTranspose_self,
            Matrix.one_mul]
        have e : W a₀ * pmat u.1 u.2 * W a₀ = (chiR a₀ t : ℂ) • pmat u.1 u.2 := by
          rw [h1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hinv a₀ ha₀,
            Matrix.mul_one]
        rw [e]
        exact (hloc a₀ ha₀).mul (hpu.smul _)
    · exact isLocalMat_zero S
  have hY : ∀ i, IsLocalMat S (Y' i) := by
    rintro ⟨a₀, u⟩
    simp only [hY']
    split_ifs with hu
    · exact (isLocalMat_pmat (mem_supF.mpr fun q hq => (hu q hq).1)
        (mem_supF.mpr fun q hq => (hu q hq).2)).conjTranspose.smul _
    · exact isLocalMat_zero S
  set e := Fintype.equivFin ((L → Bool) × Fr Q)
  refine ⟨Fintype.card ((L → Bool) × Fr Q), fun j => X' (e.symm j), fun j => Y' (e.symm j),
    fun j => hX _, fun j => hY _, fun a => ?_⟩
  rw [← hXY a]
  exact Equiv.sum_comp e.symm fun i => (X' i)ᴴ * W a * Y' i

end Average

namespace SMagic

variable {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R] {𝓜 : Type}
  [SMagic 𝓜 A R] (M : 𝓜)

/-! ### The ideal effects and the raw Heisenberg operators -/

/-- The level-`0` bad set of the empty fault path of the level `0` is empty. -/
theorem jbadToW_zero_empty : jbadToW M 0 ∅ = ∅ :=
  image_empty _

/-- The empty fault path of the level `0` has no bad leaves. -/
theorem leafBad_zero_empty : leafBad M 0 ∅ = ∅ := by
  ext r
  simp only [leafBad, mem_filter, mem_univ, true_and, jbadToW_zero_empty]
  exact iff_of_false (notMem_empty _) (notMem_empty _)

/-- **The ideal effects are the Gram matrices of the ideal runs of the level `0`.** -/
theorem gR_eq_gBW_idealM (κ' κ : A.C.L → Bool) :
    gR M κ' κ = gBW M κ' 0 (idealM ((lvn M 0).slice κ'))
      (idealM ((lvn M 0).slice κ')) κ := by
  ext y y'
  exact (star_bv_dot_mulVec_bv _ y y').symm.trans (gram_ideal_zero κ' κ (bv y) (bv y')).symm

/-- **A live raw Heisenberg operator multiplies each ideal effect by its character.** -/
theorem heisR_mul_gR (κ' a : A.C.L → Bool)
    (ha : ((lv0 M).slice κ').heis 0 a ≠ none) (κ : A.C.L → Bool) :
    heisR M κ' a * gR M κ' κ = (chiR a κ : ℂ) • gR M κ' κ := by
  rw [gR_eq_gBW_idealM]
  refine heisR_mul_gBW_of_commute M κ' 0 (Φ := ∅)
    (by rw [jbadToW_zero_empty]; exact empty_subset _) (idealM_mem_frames _ _) a ha
    (fun P hP => ?_) κ
  have h1 : P.1 = 0 := funext fun r => (hP r (by simp [leafBad_zero_empty])).1
  have h2 : P.2 = 0 := funext fun r => (hP r (by simp [leafBad_zero_empty])).2
  rw [h1, h2, pmat_zero_zero, Matrix.mul_one, Matrix.one_mul]

/-- **The raw Heisenberg operator of a dead character vanishes.** -/
theorem heisR_eq_zero (κ' a : A.C.L → Bool)
    (hW : ((lv0 M).slice κ').heis 0 a = none) : heisR M κ' a = 0 := by
  unfold heisR
  rw [hW]
  simp [pmatO]

/-- **The raw Heisenberg operator of a live character does not vanish.** -/
theorem heisR_ne_zero (κ' a : A.C.L → Bool)
    (ha : ((lv0 M).slice κ').heis 0 a ≠ none) : heisR M κ' a ≠ 0 := by
  intro h
  have h1 := (heisR_live M κ' a ha).2.2
  rw [h, Matrix.zero_mul] at h1
  exact zero_ne_one h1

/-- **The raw Heisenberg operators are multiplicative on the live characters.** -/
theorem heisR_add (κ' a b : A.C.L → Bool)
    (ha : ((lv0 M).slice κ').heis 0 a ≠ none) :
    heisR M κ' (a + b) = heisR M κ' a * heisR M κ' b := by
  rw [← sum_chiR_gR M κ' (a + b), ← sum_chiR_gR M κ' b, Matrix.mul_sum]
  refine sum_congr rfl fun κ _ => ?_
  rw [Matrix.mul_smul, heisR_mul_gR M κ' a ha κ, smul_smul, chiR_comm (a + b), chiR_add,
    chiR_comm κ a, chiR_comm κ b, Complex.ofReal_mul, mul_comm]

/-! ### Covariance off the bad leaves -/

/-- **Covariance of the Gram matrices**: for a path of the level `0` from the raw frame `u`
avoiding the level-`0` bad sets of both runs, with record flip `t`, conjugating the Gram
matrix at `κ` by `X^{u.1} Z^{u.2}` gives the Gram matrix at `κ + t`. -/
theorem conj_gBW (κ' : A.C.L → Bool) {Ψ₀ : Finset A.C.L}
    {u : Fr R} {wf : Fr A.C.Q} {Fl : A.C.L → Bool}
    (hpath : SPath ((lv0 M).slice κ').basis ((lv0 M).slice κ').had
      ((lv0 M).slice κ').ph Ψ₀ (lv0 M).B.prog
      (ext (jlev0 M).ι u.1, ext (jlev0 M).ι u.2) wf Fl)
    (n : ℕ) {Φ Φ' : Finset (jlevelW M n).B.L}
    (hΦ : jbadToW M n Φ ∪ jbadToW M n Φ' ⊆ Ψ₀)
    {N N' : (jlevelW M n).B.L → Bool →
      Matrix ((jlevelW M n).B.Q → F2)
        ((jlevelW M n).B.Q → F2) ℂ}
    (hN : N ∈ Frames ((lvn M n).slice κ') Φ)
    (hN' : N' ∈ Frames ((lvn M n).slice κ') Φ') (κ : A.C.L → Bool) :
    (pmat u.1 u.2)ᴴ * gBW M κ' n N N' κ * pmat u.1 u.2 =
      gBW M κ' n N N' (κ + (regRec (lv0 M).B.prog Fl : A.C.L → Bool)) := by
  ext y y'
  rw [conj_apply_bv, ← gram_eq_gBW, gramW_pmat M κ' hpath n hΦ hN hN']
  rfl

/-- **Covariance of the raw Heisenberg operators**: for a path of the level `0` from the raw
frame `u` with record flip `t`, conjugating `W_a` by `X^{u.1} Z^{u.2}` multiplies it by
`χ_a(t)`. -/
theorem conj_heisR (κ' : A.C.L → Bool) {Ψ₀ : Finset A.C.L}
    {u : Fr R} {wf : Fr A.C.Q} {Fl : A.C.L → Bool}
    (hpath : SPath ((lv0 M).slice κ').basis ((lv0 M).slice κ').had
      ((lv0 M).slice κ').ph Ψ₀ (lv0 M).B.prog
      (ext (jlev0 M).ι u.1, ext (jlev0 M).ι u.2) wf Fl)
    (a : A.C.L → Bool) :
    (pmat u.1 u.2)ᴴ * heisR M κ' a * pmat u.1 u.2 =
      (chiR a (regRec (lv0 M).B.prog Fl) : ℂ) • heisR M κ' a := by
  rw [← sum_chiR_gR M κ' a]
  refine conj_sum_chiR _ (fun κ => ?_) a
  rw [gR_eq_gBW_idealM, gR_eq_gBW_idealM]
  exact conj_gBW M κ' hpath 0 (Φ := ∅) (Φ' := ∅)
    (by rw [jbadToW_zero_empty, union_self]; exact empty_subset _) (idealM_mem_frames _ _)
    (idealM_mem_frames _ _) κ

-- The conjugation signs of `B̂ a` and `W_a` agree for every character; liveness is not needed.
set_option linter.unusedVariables false in
/-- **The Fourier coefficient of a live character, times its Heisenberg operator, acts on the
union of the bad leaves.** -/
theorem isLocalMat_sum_chiR_gBW_mul_heisR (κ' : A.C.L → Bool) (n : ℕ)
    {Φ Φ' : Finset (jlevelW M n).B.L}
    (hΦ : jbadToW M n Φ ⊆ leaves M)
    (hΦ' : jbadToW M n Φ' ⊆ leaves M)
    {N N' : (jlevelW M n).B.L → Bool →
      Matrix ((jlevelW M n).B.Q → F2)
        ((jlevelW M n).B.Q → F2) ℂ}
    (hN : N ∈ Frames ((lvn M n).slice κ') Φ)
    (hN' : N' ∈ Frames ((lvn M n).slice κ') Φ') (a : A.C.L → Bool)
    (ha : ((lv0 M).slice κ').heis 0 a ≠ none) :
    IsLocalMat (leafBad M n Φ ∪ leafBad M n Φ')
      ((∑ κ, (chiR a κ : ℂ) • gBW M κ' n N N' κ) * heisR M κ' a) := by
  refine isLocalMat_of_conj fun u hu => ?_
  obtain ⟨wf, Fl, hp⟩ := exists_spath_off M κ' (union_subset hΦ hΦ') u fun r hr =>
    hu r (mem_leafBad_union M hr)
  have hB := conj_sum_chiR (pmat u.1 u.2) (fun κ => conj_gBW M κ' hp n subset_rfl hN hN' κ) a
  have hW := conj_heisR M κ' hp a
  calc (pmat u.1 u.2)ᴴ * ((∑ κ, (chiR a κ : ℂ) • gBW M κ' n N N' κ) * heisR M κ' a) *
        pmat u.1 u.2 = ((pmat u.1 u.2)ᴴ * (∑ κ, (chiR a κ : ℂ) • gBW M κ' n N N' κ) *
          pmat u.1 u.2) * ((pmat u.1 u.2)ᴴ * heisR M κ' a * pmat u.1 u.2) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (pmat u.1 u.2) (pmat u.1 u.2)ᴴ, pmat_mul_conjTranspose_self,
          Matrix.one_mul]
    _ = _ := by
        rw [hB, hW, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
          chiR_mul_self, Complex.ofReal_one, one_smul]

/-- **Lemma 15.7 in Gram form for leaf-faulty runs** (operators on the union of the bad
leaves). For two fault paths of the level `n` whose level-`0` bad sets are leaves, there are
operators `X_i`, `Y_i` on the raw qubits of the union of their bad leaves such that, for all raw
inputs and logical records, the decoded Gram form of the runs is
`∑_i ⟨X_i ψ, gR κ' κ (Y_i φ)⟩`. -/
theorem gram_coarse_rw (κ' : A.C.L → Bool) (n : ℕ)
    {Φ Φ' : Finset (jlevelW M n).B.L}
    (hΦ : jbadToW M n Φ ⊆ leaves M)
    (hΦ' : jbadToW M n Φ' ⊆ leaves M)
    {N N' : (jlevelW M n).B.L → Bool →
      Matrix ((jlevelW M n).B.Q → F2)
        ((jlevelW M n).B.Q → F2) ℂ}
    (hN : N ∈ Frames ((lvn M n).slice κ') Φ)
    (hN' : N' ∈ Frames ((lvn M n).slice κ') Φ') :
    ∃ (m : ℕ) (X Y : Fin m → Matrix (R → F2) (R → F2) ℂ),
      (∀ i, IsLocalMat (leafBad M n Φ ∪ leafBad M n Φ') (X i)) ∧
      (∀ i, IsLocalMat (leafBad M n Φ ∪ leafBad M n Φ') (Y i)) ∧
      ∀ (ψ φ : (R → F2) → ℂ) (κ : A.C.L → Bool),
        gramQ (readQ ((lvn M n).slice κ')) (runW M n N ψ) (runW M n N' φ) κ =
          ∑ i, star (X i *ᵥ ψ) ⬝ᵥ (gR M κ' κ *ᵥ (Y i *ᵥ φ)) := by
  obtain ⟨m, X, Y, hX, hY, hXY⟩ := exists_sum_conj_eq (W := heisR M κ')
    (Bh := fun a => ∑ κ, (chiR a κ : ℂ) • gBW M κ' n N N' κ)
    (fun a b ha => heisR_add M κ' a b fun h => ha (heisR_eq_zero M κ' a h))
    (fun a ha => (heisR_live M κ' a fun h => ha (heisR_eq_zero M κ' a h)).2.2)
    (fun a ha => sum_chiR_gBW_dead M κ' n hΦ hΦ' hN hN' a
      (by_contra fun h => heisR_ne_zero M κ' a h ha))
    (fun a ha => isLocalMat_sum_chiR_gBW_mul_heisR M κ' n hΦ hΦ' hN hN' a
      fun h => ha (heisR_eq_zero M κ' a h))
    (fun u => by
      obtain ⟨wf, Fl, hs⟩ := exists_spath ((lv0 M).slice κ')
        (ext (jlev0 M).ι u.1, ext (jlev0 M).ι u.2)
      exact ⟨_, conj_heisR M κ' hs⟩)
    (fun a c hc hcomm => by
      rw [Matrix.mul_sum]
      refine sum_congr rfl fun κ _ => ?_
      rw [Matrix.mul_smul, heisR_mul_gBW_of_commute M κ' n hΦ hN c
        (fun h => hc (heisR_eq_zero M κ' c h))
        (fun P hP => hcomm P fun r hr => hP r fun h => hr (mem_union_left _ h)) κ, smul_smul,
        chiR_comm (a + c), chiR_add, chiR_comm κ a, chiR_comm κ c, Complex.ofReal_mul])
  have hG : ∀ κ, gBW M κ' n N N' κ = ∑ i, (X i)ᴴ * gR M κ' κ * Y i := by
    refine congrFun (eq_of_chiR_smul fun a => ?_)
    rw [← hXY a, ← sum_chiR_gR M κ' a]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sum]
    exact sum_comm
  refine ⟨m, X, Y, hX, hY, fun ψ φ κ => ?_⟩
  rw [gram_eq_gBW, hG κ, Matrix.sum_mulVec, dotProduct_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, star_mulVec_dot]


end SMagic

/-- **Lemma 15.7 in Gram form for leaf-faulty runs of the composite circuit**
(`QHam.SMagic.gram_coarse_rw`): the operators act on the union of the bad leaves. -/
theorem gram_coarse_rw {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out)
    (M : MagicIn A Rm) (F : Fac) (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    {Φ Φ' : Finset (jlevelW (compMagic A M F) n).B.L}
    (hΦ : jbadToW (compMagic A M F) n Φ ⊆ leafW A M F)
    (hΦ' : jbadToW (compMagic A M F) n Φ' ⊆ leafW A M F)
    {N N' : (jlevelW (compMagic A M F) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F) n).B.Q → F2)
        ((jlevelW (compMagic A M F) n).B.Q → F2) ℂ}
    (hN : N ∈ Frames ((lvn A M F n).slice κ') Φ)
    (hN' : N' ∈ Frames ((lvn A M F n).slice κ') Φ') :
    ∃ (m : ℕ) (X Y : Fin m → Matrix (Rm × F.Lv → F2) (Rm × F.Lv → F2) ℂ),
      (∀ i, IsLocalMat (leafBad A M F n Φ ∪ leafBad A M F n Φ') (X i)) ∧
      (∀ i, IsLocalMat (leafBad A M F n Φ ∪ leafBad A M F n Φ') (Y i)) ∧
      ∀ (ψ φ : (Rm × F.Lv → F2) → ℂ) (κ : (compW A M F).C.L → Bool),
        gramQ (readQ ((lvn A M F n).slice κ')) (runW A M F n N ψ) (runW A M F n N' φ) κ =
          ∑ i, star (X i *ᵥ ψ) ⬝ᵥ (gR A M F κ' κ *ᵥ (Y i *ᵥ φ)) :=
  SMagic.gram_coarse_rw (compMagic A M F) κ' n hΦ hΦ' hN hN'

end QHam
