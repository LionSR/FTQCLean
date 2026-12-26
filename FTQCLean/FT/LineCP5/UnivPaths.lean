/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LineCP.LineAmplitude
import FTQCLean.FT.Tower.BaconShor5Universal

/-!
# The universal `[[25, 1, 5]]` tower on a single line: fault paths and encoded inputs

Gottesman, Section 15.2.2 (p. 284) with Section 15.8.3. For the universal tower on a single line
(`BS5Tower.ultower`: measurement and preparation bases chosen by classical feed-forward, on an
input encoded once more per level) this file supplies the two halves of Theorem 15.5 that do not
depend on the noise model: the level reduction of the fault-path operators (Lemma 15.7) and the
Born law of the fault paths whose level-`0` fault path is empty (Lemma 14.5 and Theorem 14.6
iterated, on every branch of the feed-forward).

## Main definitions

* `BS5Tower.encU`: the pure input `ψ` encoded once more per level.
* `BS5Tower.cbadU`: the level-`0` fault path of a fault path of the level `m`.
* `BS5Tower.UCirc.recLaw`: the ideal probability of a logical record.

## Main statements

* `BS5Tower.inp_ultower_eq`, `BS5Tower.sum_norm_encU`: the input of the level `m` is the pure
  state of `encU`, a unit vector.
* `BS5Tower.norm_sum_cbadU_ne_le` (**Lemma 15.7 for the universal line tower**).
* `BS5Tower.bornLawI_slice_eq_of_cbadU_eq_empty` (**Lemma 14.5 and Theorem 14.6 iterated, on
  every branch**).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2 (p. 284), Section 15.8.3 (Theorem 15.5, Lemma 15.7), Lemma 14.5, Theorem 14.6.
-/

open Finset Matrix BS5Line CSSLine
open CSSTower (Circuit Op Fault)
open CSSInput (recDistI bornLawI rebase)

namespace BS5Tower

/-! ### The ideal probability of a logical record -/

section RecLaw

variable {Out : Type}

/-- **The ideal probability of the logical record `κ`** of a universal circuit: the Born
probability of `κ` on the input in the circuit with the bases chosen on `κ`. -/
noncomputable def UCirc.recLaw (A : UCirc Out) (κ : A.C.L → Bool) : ℝ :=
  recDistI (rebase A.C (A.bas κ)) A.ρ 0 κ

theorem UCirc.recLaw_nonneg (A : UCirc Out) (κ : A.C.L → Bool) : 0 ≤ A.recLaw κ :=
  CSSInput.recDistI_nonneg (rebase A.C (A.bas κ)) A.hρ.psd 0 κ

/-- The ideal outcome distribution is the law of the readout of the logical record. -/
theorem UCirc.bornLaw_eq_sum_recLaw [DecidableEq Out] (A : UCirc Out) (x : Out) :
    A.bornLaw x = ∑ κ with A.C.readout κ = x, A.recLaw κ := by
  rw [UCirc.bornLaw, sum_filter]
  rfl

/-- A logical record whose outcome is impossible is impossible. -/
theorem UCirc.recLaw_eq_zero_of_bornLaw [DecidableEq Out] (A : UCirc Out) {κ : A.C.L → Bool}
    (h : A.bornLaw (A.C.readout κ) = 0) : A.recLaw κ = 0 := by
  rw [UCirc.bornLaw_eq_sum_recLaw] at h
  exact (sum_eq_zero_iff_of_nonneg fun κ' _ => A.recLaw_nonneg κ').mp h κ
    (mem_filter.mpr ⟨mem_univ _, rfl⟩)

/-- The Born law of the level `0` on the branch `κ` is the Born probability of the records in
the circuit with the bases chosen on `κ`. -/
theorem bornLawI_slice_zero (A : UCirc Out) (κ κ' : A.C.L → Bool) :
    bornLawI ((ulevel0 A).slice κ) A.ρ 0 κ' = recDistI (rebase A.C (A.bas κ)) A.ρ 0 κ' := by
  change (∑ r, if r = κ' then recDistI (rebase A.C (A.bas κ)) A.ρ 0 r else 0) = _
  rw [Finset.sum_ite_eq' univ κ', ite_eq_left (mem_univ _)]

end RecLaw

/-! ### The encoded pure input -/

section Input

section Norm

variable {m n : Type} [Fintype m] [Fintype n]

/-- The squared length of a complex vector is the pairing of its conjugate with itself. -/
theorem ofReal_sum_norm_sq (w : n → ℂ) : ((∑ x, ‖w x‖ ^ 2 : ℝ) : ℂ) = star w ⬝ᵥ w := by
  push_cast
  exact Finset.sum_congr rfl fun x _ => (Complex.conj_mul' (w x)).symm

/-- A matrix with orthonormal columns keeps the squared length of every vector. -/
theorem sum_norm_sq_mulVec_of_isometry [DecidableEq n] {M : Matrix m n ℂ} (hM : Mᴴ * M = 1)
    (v : n → ℂ) : ∑ x, ‖(M *ᵥ v) x‖ ^ 2 = ∑ x, ‖v x‖ ^ 2 := by
  have h : star (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hM,
      Matrix.one_mulVec]
  exact_mod_cast (ofReal_sum_norm_sq _).trans (h.trans (ofReal_sum_norm_sq _).symm)

end Norm

variable {Out : Type} (A : UCirc Out) {N₀ : ℕ} (e₀ : A.C.Q ≃ Fin N₀)

/-- **The pure input encoded once more per level**: `ψ` at the level `0`, and at the level
`k + 1` the compact encoding (`BS5Tower.encWc`) of the input of the level `k`. -/
noncomputable def encU : (k : ℕ) → ((A.C.Q → F2) → ℂ) → ((ultower A e₀ k).lv.B.Q → F2) → ℂ
  | 0, ψ => ψ
  | k + 1, ψ => encWc (Q := (ultower A e₀ k).lv.B.Q) false *ᵥ encU k ψ

variable {A}

/-- **The input of every level is the pure state of the encoded vector**, when the input of the
circuit is the pure state of `ψ`. -/
theorem inp_ultower_eq {ψ : (A.C.Q → F2) → ℂ} (hψ : A.ρ = vecMulVec ψ (star ψ)) (k : ℕ) :
    (ultower A e₀ k).lv.inp = vecMulVec (encU A e₀ k ψ) (star (encU A e₀ k ψ)) := by
  induction k with
  | zero => exact hψ
  | succ k ih =>
    change encWc (Q := (ultower A e₀ k).lv.B.Q) false * (ultower A e₀ k).lv.inp *
      (encWc (Q := (ultower A e₀ k).lv.B.Q) false)ᴴ = _
    rw [ih, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
    rfl

/-- **The compact encoding preserves the norm.** -/
theorem sum_norm_encU (ψ : (A.C.Q → F2) → ℂ) (k : ℕ) :
    ∑ y, ‖encU A e₀ k ψ y‖ ^ 2 = ∑ y, ‖ψ y‖ ^ 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← ih]
    exact sum_norm_sq_mulVec_of_isometry (encWc_isometry false) _

/-- A pure input state is given by a unit vector. -/
theorem UCirc.sum_norm_of_pure {ψ : (A.C.Q → F2) → ℂ} (hψ : A.ρ = vecMulVec ψ (star ψ)) :
    ∑ y, ‖ψ y‖ ^ 2 = 1 := by
  have h := A.hρ.trace_eq
  rw [hψ, Matrix.trace_vecMulVec, dotProduct_comm, ← ofReal_sum_norm_sq] at h
  exact_mod_cast h

end Input

/-! ### The fault paths of the universal line tower -/

section Paths

variable {Out : Type} (A : UCirc Out) {N₀ : ℕ} (e₀ : A.C.Q ≃ Fin N₀)
  (h0 : LineNN e₀ A.C.prog)

/-- **The level-`0` fault path** of a fault path of the level `m` of the universal line tower:
the bad locations of `BS5Line.lineLevelReduction` at every level (Definition 15.1). They do not
depend on the branch of the feed-forward, since all branches share their program. -/
noncomputable def cbadU : (m : ℕ) → Finset (ultower A e₀ m).lv.B.L → Finset A.C.L
  | 0, Φ => Φ
  | m + 1, Φ => cbadU m ((lineLevelReduction ((ultower A e₀ m).lv.slice 0) (ultower A e₀ m).e
      (lineNN_ultower e₀ h0 m)).bad Φ)

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Lemma 15.7 for every level of the universal line tower, concatenated**: if the fault-path
operators of the level `m` are locally bounded with the amplitude `q ≤ 10⁻⁶⁰`, the level-`0`
operators (eq. (15.67) iterated) are locally bounded with the amplitude `cohRate q m`. -/
theorem isLocallyBounded_sum_cbadU (m : ℕ) :
    ∀ (Wt : Finset (ultower A e₀ m).lv.B.L → E) (q : ℝ), 0 ≤ q → q ≤ 1 / 10 ^ 60 →
      IsLocallyBounded Wt (fun _ => q) →
        IsLocallyBounded (fun Ω => ∑ Φ with cbadU A e₀ h0 m Φ = Ω, Wt Φ)
          fun _ => cohRate q m := by
  induction m with
  | zero =>
    intro Wt q _ _ hW S
    have h : (fun Ω => ∑ Φ with cbadU A e₀ h0 0 Φ = Ω, Wt Φ) = Wt := by
      funext Ω
      change ∑ Φ ∈ univ.filter (fun Φ : Finset A.C.L => Φ = Ω), Wt Φ = Wt Ω
      rw [filter_eq', ite_eq_left (mem_univ _)]
      exact sum_singleton _ _
    rw [h, cohRate_zero]
    exact hW S
  | succ m ih =>
    intro Wt q hq hle hW
    have hstep := isLocallyBounded_lineLevel ((ultower A e₀ m).lv.slice 0) (ultower A e₀ m).e
      (lineNN_ultower e₀ h0 m) hq
      (by linarith [show (1 : ℝ) / 10 ^ 60 ≤ 1 / 2 by norm_num]) (small_line hq hle) hW
    have h1 := cohStep_le_half hq hle
    have h := ih _ (cohStep q) (cohStep_nonneg hq) (h1.trans ((half_le_self hq).trans hle)) hstep
    rw [cohRate_succ]
    refine fun S => le_trans (le_of_eq ?_) (h S)
    congr 1
    refine sum_congr rfl fun Ω _ => ?_
    simp only [NonMarkovianLevel.levelWeight, AddMonoidHom.id_apply]
    exact BitTower.sum_filter_comp_eq _ (cbadU A e₀ h0 m) Wt Ω

/-- **Lemma 15.7 for the universal line tower, concatenated** (eqs. (15.97)-(15.102)): if the
fault-path operators of the level `m` are locally bounded with the amplitude `q ≤ 10⁻⁶⁰`, the
fault paths with a nonempty level-`0` fault path sum to at most `(1 + cohRate q m) ^ T - 1`,
`T` the number of locations of the logical circuit. -/
theorem norm_sum_cbadU_ne_le {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 10 ^ 60) (m : ℕ)
    (Wt : Finset (ultower A e₀ m).lv.B.L → E) (hW : IsLocallyBounded Wt fun _ => q) :
    ‖∑ Φ with cbadU A e₀ h0 m Φ ≠ ∅, Wt Φ‖ ≤ (1 + cohRate q m) ^ Fintype.card A.C.L - 1 := by
  have h := NonMarkovianThreshold.norm_sum_nonempty_le
    (isLocallyBounded_sum_cbadU A e₀ h0 m Wt q hq hq' hW)
  rw [prod_const, card_univ] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  rw [sum_filter, sum_filter, ← sum_fiberwise univ (cbadU A e₀ h0 m)
    (fun Φ => if cbadU A e₀ h0 m Φ ≠ ∅ then Wt Φ else 0)]
  refine sum_congr rfl fun Ω _ => ?_
  by_cases h : Ω.Nonempty
  · rw [ite_eq_left h]
    refine sum_congr rfl fun Φ hΦ => ?_
    rw [(mem_filter.mp hΦ).2, ite_eq_left (ne_empty_iff_nonempty.mpr h)]
  · rw [ite_eq_right h]
    refine sum_eq_zero fun Φ hΦ => ?_
    rw [(mem_filter.mp hΦ).2, ite_eq_right fun h' => h (ne_empty_iff_nonempty.mp h')]

/-- **Lemma 14.5 and Theorem 14.6 iterated on the line, on every branch, in the Born rule**: on
every logical record `κ`, Pauli faults `F` of the level `m` confined to a fault path whose
level-`0` fault path is empty give, on the encoded input, the Born law of the logical circuit
with the bases chosen on `κ`. -/
theorem bornLawI_slice_eq_of_cbadU_eq_empty (m : ℕ) (Φ : Finset (ultower A e₀ m).lv.B.L)
    (κ : A.C.L → Bool) (F : (ultower A e₀ m).lv.B.L → Fault) (hF : ∀ l, l ∉ Φ → F l = 0)
    (h : cbadU A e₀ h0 m Φ = ∅) :
    bornLawI ((ultower A e₀ m).lv.slice κ) (ultower A e₀ m).lv.inp F =
      bornLawI ((ulevel0 A).slice κ) A.ρ 0 := by
  induction m with
  | zero =>
    change Φ = ∅ at h
    subst h
    obtain rfl : F = 0 := funext fun l => hF l (notMem_empty l)
    rfl
  | succ m ih =>
    obtain ⟨G, hG, hlaw⟩ := bornLawI_line ((ultower A e₀ m).lv.slice κ) (ultower A e₀ m).e
      (lineNN_ultower e₀ h0 m) (Φ := Φ) hF
    exact (hlaw (ultower A e₀ m).lv.inp).trans (ih ((lineLevelReduction
      ((ultower A e₀ m).lv.slice 0) (ultower A e₀ m).e (lineNN_ultower e₀ h0 m)).bad Φ) G hG h)

/-- **A record of positive probability on a good fault path decodes to a possible logical
record**: if Pauli faults confined to a fault path with empty level-`0` fault path give the
physical record `r` a positive Born probability in the branch `κ` that the controller decodes
from `r`, then `κ` has positive ideal probability. -/
theorem recLaw_pos_of_recDistI_pos (m : ℕ) (Φ : Finset (ultower A e₀ m).lv.B.L)
    (F : (ultower A e₀ m).lv.B.L → Fault) (hF : ∀ l, l ∉ Φ → F l = 0)
    (h : cbadU A e₀ h0 m Φ = ∅) (r : (ultower A e₀ m).lv.B.L → Bool)
    (hr : 0 < recDistI ((ultower A e₀ m).lv.slice ((ultower A e₀ m).lv.dec r))
      (ultower A e₀ m).lv.inp F r) :
    0 < A.recLaw ((ultower A e₀ m).lv.dec r) := by
  have hg := ugood_ultower e₀ m
  have hlaw := congrFun (bornLawI_slice_eq_of_cbadU_eq_empty A e₀ h0 m Φ
    ((ultower A e₀ m).lv.dec r) F hF h) ((ultower A e₀ m).lv.dec r)
  rw [bornLawI_slice_zero] at hlaw
  rw [UCirc.recLaw, ← hlaw, bornLawI]
  refine sum_pos' (fun r' _ => ?_) ⟨r, mem_univ r, ?_⟩
  · split_ifs
    · exact CSSInput.recDistI_nonneg ((ultower A e₀ m).lv.slice _) hg.inp.psd F r'
    · exact le_rfl
  · split_ifs with hc
    · exact hr
    · exact absurd (ULevel.roK_dec hg r) hc

end Paths

end BS5Tower
