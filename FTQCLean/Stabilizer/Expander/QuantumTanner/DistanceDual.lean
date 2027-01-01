/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Expander.QuantumTanner.Distance

/-!
# The distance of quantum Tanner codes: the dual side and the full distance

The roles of the vertex types are exchanged: the generators of `C_Z` (words of `C_A^⊥ ⊗ C_B^⊥`)
live at the vertices of types `10` and `01`, and a word of `C_X^⊥` has local views in
`C_A^⊥ ⊞ C_B^⊥` at the vertices of types `00` and `11`. The gluing is the inverse link.

## Main results

* `QuantumTanner.mem_C_Z_of_mem_dual_C_X`: low-weight words of `C_X^⊥` lie in `C_Z`.
* `QuantumTanner.distGE_code`: **quantum Tanner codes have distance larger than `W`** under the
  Leverrier–Zémor hypotheses on both pairs of local codes.

## References

* A. Leverrier and G. Zémor, *Quantum Tanner codes*, FOCS 2022, arXiv:2202.13641, Theorem 17.
-/

open Finset LinearCode RobustComplex

namespace QuantumTanner

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {A B : Finset G}

/-! ### The inverse link -/

variable (A B) in
/-- The gluing seen from the vertices of types `10` (`false`) and `01` (`true`). -/
def dlink : Link A B (Bool × G) (Bool × G) where
  rN := (link A B).rB
  cN := (link A B).cB
  rB := (link A B).rN
  cB := (link A B).cN
  rN_rB := by rintro ⟨_ | _, h⟩ a <;> simp [link]
  cN_cB := by rintro ⟨_ | _, h⟩ b <;> simp [link]

omit [Fintype G] [DecidableEq G] in
theorem dlink_compatible (x : Sq A B → F2) : (dlink A B).Compatible (chkView x) (genView x) := by
  refine ⟨fun t a b => ?_, fun t b' b => ?_⟩
  · have := (link_compatible x).1 ((link A B).rB t a) a b
    rw [(link A B).rN_rB] at this
    exact this.symm
  · have := (link_compatible x).2 ((link A B).cB t b) b' b
    rw [(link A B).cN_cB] at this
    exact this.symm

/-! ### Mixing for the inverse link -/

/-- Mixing between generator and check vertices for the inverse link. -/
theorem sum_ddeg_le {Δ : ℕ} {lam : ℝ} (hΔA : A.card ≤ Δ) (hΔB : B.card ≤ Δ) (hlam : 0 ≤ lam)
    (hA : ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, leftOp A w g ^ 2 ≤ lam ^ 2 * ∑ g, w g ^ 2)
    (hB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lam ^ 2 * ∑ g, v g ^ 2)
    (S T : Finset (Bool × G)) :
    (∑ t ∈ T, (dlink A B).deg S t : ℝ) ≤
      Δ / Fintype.card G * S.card * T.card + 2 * lam * √(S.card * T.card) := by
  refine sum_deg_le_of_card_le _ hΔA hΔB hlam S T ?_ ?_ <;> rintro (_ | _)
  · simpa [dlink, link, sl] using card_rowR_le hlam hA (sl T false) (sl S false)
  · simpa [dlink, link, sl] using card_rowL_le hlam hA (sl T true) (sl S true)
  · simpa [dlink, link, sl] using card_colL_le hlam hB (sl T false) (sl S true)
  · simpa [dlink, link, sl] using card_colR_le hlam hB (sl T true) (sl S false)

/-- Squares between `P` (type `00`) and `Q` (type `11`). -/
theorem card_square_le' {lamA lamB : ℝ} (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB)
    (hA : ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, leftOp A w g ^ 2 ≤ lamA ^ 2 * ∑ g, w g ^ 2)
    (hB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lamB ^ 2 * ∑ g, v g ^ 2)
    (P Q : Finset G) :
    (#{q : Sq A B | L00 A B q ∈ P ∧ L11 A B q ∈ Q} : ℝ) ≤
      A.card * B.card * P.card * Q.card / Fintype.card G +
        lamA * lamB * √(P.card * Q.card) := by
  have h := Bipartite.card_le_mixing isRegular_L00 isRegular_L11
    (mul_nonneg hlamA hlamB) (isSpectral_square hA hB) P Q
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have e : ((Fintype.card (Sq A B) : ℕ) : ℝ) * P.card * Q.card /
      (Fintype.card G * Fintype.card G) = A.card * B.card * P.card * Q.card / Fintype.card G := by
    simp only [Sq, Fintype.card_prod, Fintype.card_coe]
    push_cast
    field_simp
  rwa [e] at h

/-! ### The distance theorem -/

variable {CA : LinearCode F2 A} {CB : LinearCode F2 B}

theorem place_mem_C_Z_10 {c : A × B → F2} (hc : c ∈ productCode CA.dual CB.dual) (h : G) :
    place (L10 A B) h c ∈ (code CA CB).C_Z := by
  refine ⟨(Pi.single h ⟨c, hc⟩, 0), ?_⟩
  rw [checkMap_apply, Finset.sum_eq_single h (fun h' _ hh' => by simp [Pi.single_eq_of_ne hh'])
    (by simp)]
  simp

theorem place_mem_C_Z_01 {c : A × B → F2} (hc : c ∈ productCode CA.dual CB.dual) (h : G) :
    place (L01 A B) h c ∈ (code CA CB).C_Z := by
  refine ⟨(0, Pi.single h ⟨c, hc⟩), ?_⟩
  rw [checkMap_apply, Finset.sum_eq_single (s := Finset.univ) (f := fun h' =>
      place (L01 A B) h' ((Pi.single h ⟨c, hc⟩ : G → productCode CA.dual CB.dual) h' :
        A × B → F2)) h (fun h' _ hh' => by simp [Pi.single_eq_of_ne hh']) (by simp)]
  simp

/-- **Distance of quantum Tanner codes, `X`-side** (Leverrier–Zémor, Theorem 17). The same
hypotheses for the dual local codes `C_A^⊥`, `C_B^⊥` make every word of `C_X^⊥` of weight at
most `W` a word of `C_Z`. -/
theorem mem_C_Z_of_mem_dual_C_X {Δ d w κ d₁ d' w' m₀ W : ℕ} {lam : ℝ}
    (hΔA : A.card ≤ Δ) (hΔB : B.card ≤ Δ) (hlam : 0 ≤ lam)
    (hA : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, leftOp A v g ^ 2 ≤ lam ^ 2 * ∑ g, v g ^ 2)
    (hB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lam ^ 2 * ∑ g, v g ^ 2)
    (hdA : ∀ a ∈ CA.dual, a ≠ 0 → d ≤ hammingNorm a)
    (hdB : ∀ b ∈ CB.dual, b ≠ 0 → d ≤ hammingNorm b)
    (hrob : IsRobust CA.dual CB.dual d d w) (hκ : ∀ m, m * d ≤ w → m ≤ κ) (hκd : κ < d)
    (hpunct : ∀ (A' : Finset A) (B' : Finset B), A'ᶜ.card + B'ᶜ.card ≤ d₁ →
      IsRobust (CA.dual.puncture A') (CB.dual.puncture B') d' d' w')
    (hd' : 0 < d') (hd'd : d' + d₁ ≤ d) (hw' : 2 * w' ≤ d' * d')
    (hκw' : (A.card + B.card) * κ ≤ w')
    (hdec : 3 * ((A.card + B.card) * κ) + 2 * (d₁ * (A.card + B.card)) < m₀ * (d - κ))
    (hw0 : 0 < w)
    (hC1 : 4 * Δ * W ≤ (d - κ) * d * Fintype.card G)
    (hC2 : 4 * Δ ^ 2 * W ≤ w * d * Fintype.card G)
    (hC3 : 16 * lam ^ 4 ≤ (w : ℝ) ^ 2)
    (hC4 : 64 * m₀ * lam ^ 2 ≤ ((d - κ : ℕ) : ℝ) ^ 2)
    (hC5 : 2 * ((A.card + B.card : ℕ) : ℝ) * (32 * lam ^ 6 + 16 * lam ^ 4 * w) <
      (d₁ + 1) * (w : ℝ) ^ 2 * ((d - κ : ℕ) : ℝ))
    {x : Sq A B → F2} (hx : x ∈ (code CA CB).C_X.dual) (hxW : hammingNorm x ≤ W) :
    x ∈ (code CA CB).C_Z := by
  have hs : ∀ i, IsChart (bif i then L11 A B else L00 A B) (bif i then sq11 else sq00) := by
    rintro (_ | _)
    exacts [isChart_00, isChart_11]
  refine mem_of_reduce (L := fun i => bif i then L01 A B else L10 A B)
    (s := fun i => bif i then sq01 else sq10) ?_ (code CA CB).C_Z_le_C_X_dual
    (fun x hx hx0 hxW => ?_) hx hxW
  · rintro (_ | _)
    exacts [isChart_10, isChart_01]
  · have hY : ∀ i h, genView x (i, h) = view (bif i then sq11 else sq00) h x := by
      rintro (_ | _) h <;> rfl
    have hloc : ∀ v, genView x v ∈ dualTensor CA.dual CB.dual := by
      rintro ⟨_ | _, h⟩
      exacts [((mem_dual_C_X_iff x).1 hx h).1, ((mem_dual_C_X_iff x).1 hx h).2]
    obtain ⟨⟨_ | _, h⟩, c, hc, hlt⟩ := exists_reduce_of_views hlam hdA hdB hrob hκ
      hκd hpunct hd' hd'd hw' hκw' hdec hw0 hC1 hC2 hC3 hC4 hC5 (dlink_compatible x)
      (sum_ddeg_le hΔA hΔB hlam hA hB)
      (sum_hammingNorm_pair_le hs hΔA hΔB hlam (card_square_le' hlam hlam hA hB) hY)
      (sum_hammingNorm_pair hs hY) hloc hx0 hxW
    exacts [⟨false, h, c, place_mem_C_Z_10 hc h, hlt⟩, ⟨true, h, c, place_mem_C_Z_01 hc h, hlt⟩]

/-- **Quantum Tanner codes have distance larger than `W`** (Leverrier–Zémor, Theorem 17): with
the hypotheses of `mem_C_X_of_mem_dual_C_Z` for `(C_A, C_B)` and of `mem_C_Z_of_mem_dual_C_X`
for `(C_A^⊥, C_B^⊥)` (same parameters), both the `X`- and the `Z`-distance exceed `W`. -/
theorem distGE_code {Δ d w κ d₁ d' w' m₀ W : ℕ} {lam : ℝ}
    (hΔA : A.card ≤ Δ) (hΔB : B.card ≤ Δ) (hlam : 0 ≤ lam)
    (hA : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, leftOp A v g ^ 2 ≤ lam ^ 2 * ∑ g, v g ^ 2)
    (hB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lam ^ 2 * ∑ g, v g ^ 2)
    (hdA : ∀ a ∈ CA, a ≠ 0 → d ≤ hammingNorm a) (hdB : ∀ b ∈ CB, b ≠ 0 → d ≤ hammingNorm b)
    (hdA' : ∀ a ∈ CA.dual, a ≠ 0 → d ≤ hammingNorm a)
    (hdB' : ∀ b ∈ CB.dual, b ≠ 0 → d ≤ hammingNorm b)
    (hrob : IsRobust CA CB d d w) (hrob' : IsRobust CA.dual CB.dual d d w)
    (hκ : ∀ m, m * d ≤ w → m ≤ κ) (hκd : κ < d)
    (hpunct : ∀ (A' : Finset A) (B' : Finset B), A'ᶜ.card + B'ᶜ.card ≤ d₁ →
      IsRobust (CA.puncture A') (CB.puncture B') d' d' w')
    (hpunct' : ∀ (A' : Finset A) (B' : Finset B), A'ᶜ.card + B'ᶜ.card ≤ d₁ →
      IsRobust (CA.dual.puncture A') (CB.dual.puncture B') d' d' w')
    (hd' : 0 < d') (hd'd : d' + d₁ ≤ d) (hw' : 2 * w' ≤ d' * d')
    (hκw' : (A.card + B.card) * κ ≤ w')
    (hdec : 3 * ((A.card + B.card) * κ) + 2 * (d₁ * (A.card + B.card)) < m₀ * (d - κ))
    (hw0 : 0 < w)
    (hC1 : 4 * Δ * W ≤ (d - κ) * d * Fintype.card G)
    (hC2 : 4 * Δ ^ 2 * W ≤ w * d * Fintype.card G)
    (hC3 : 16 * lam ^ 4 ≤ (w : ℝ) ^ 2)
    (hC4 : 64 * m₀ * lam ^ 2 ≤ ((d - κ : ℕ) : ℝ) ^ 2)
    (hC5 : 2 * ((A.card + B.card : ℕ) : ℝ) * (32 * lam ^ 6 + 16 * lam ^ 4 * w) <
      (d₁ + 1) * (w : ℝ) ^ 2 * ((d - κ : ℕ) : ℝ)) :
    (code CA CB).toStabCode.DistGE (W + 1) := by
  rw [CSSCode.distGE_toStabCode_iff]
  refine ⟨fun x hx hw => ?_, fun z hz hw => ?_⟩
  · exact mem_C_X_of_mem_dual_C_Z hΔA hΔB hlam hA hB hdA hdB hrob hκ hκd hpunct hd' hd'd hw'
      hκw' hdec hw0 hC1 hC2 hC3 hC4 hC5 hx (by omega)
  · exact mem_C_Z_of_mem_dual_C_X hΔA hΔB hlam hA hB hdA' hdB' hrob' hκ hκd hpunct' hd' hd'd
      hw' hκw' hdec hw0 hC1 hC2 hC3 hC4 hC5 hz (by omega)

/-! ### Rate -/

/-- **Rate of quantum Tanner codes** with `|A| = |B| = Δ` and `dim C_A + dim C_B = Δ`:
`n (k_A - k_B)² ≤ k Δ²`, where `n = |G| Δ²`. With `k_A = ρ Δ` this is `k ≥ (1 - 2ρ)² n`. -/
theorem card_mul_sq_le_numLogical {Δ : ℕ} (hA : A.card = Δ) (hB : B.card = Δ)
    (hk : Module.finrank F2 CA + Module.finrank F2 CB = Δ) :
    ((Fintype.card G * Δ ^ 2 : ℕ) : ℤ) *
        ((Module.finrank F2 CA : ℤ) - Module.finrank F2 CB) ^ 2 ≤
      ((code CA CB).toStabCode.numLogical : ℤ) * Δ ^ 2 := by
  classical
  have h := card_le_numLogical_add (CA := CA) (CB := CB)
  have hA' := finrank_dual_add_finrank CA
  have hB' := finrank_dual_add_finrank CB
  rw [Fintype.card_coe] at hA' hB'
  set kA := Module.finrank F2 CA
  set kB := Module.finrank F2 CB
  have e1 : Module.finrank F2 CA.dual = kB := by omega
  have e2 : Module.finrank F2 CB.dual = kA := by omega
  rw [e1, e2, hA, hB] at h
  have h1 : ((Fintype.card G : ℕ) : ℤ) * Δ ^ 2 ≤
      ((code CA CB).toStabCode.numLogical : ℤ) + 4 * Fintype.card G * kA * kB := by
    have : ((Fintype.card G * (Δ * Δ) : ℕ) : ℤ) ≤ (((code CA CB).toStabCode.numLogical +
        2 * Fintype.card G * (kA * kB + kB * kA) : ℕ) : ℤ) := by exact_mod_cast h
    push_cast at this
    nlinarith
  have hΔ : (Δ : ℤ) = kA + kB := by exact_mod_cast hk.symm
  push_cast
  calc (Fintype.card G : ℤ) * Δ ^ 2 * ((kA : ℤ) - kB) ^ 2 =
        ((Fintype.card G : ℤ) * Δ ^ 2 - 4 * Fintype.card G * kA * kB) * Δ ^ 2 := by
        rw [hΔ]; ring
    _ ≤ ((code CA CB).toStabCode.numLogical : ℤ) * Δ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

end QuantumTanner
