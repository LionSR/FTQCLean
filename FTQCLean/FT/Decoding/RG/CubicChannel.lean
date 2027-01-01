/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.RG.ChannelThreshold
import FTQCLean.FT.Decoding.RG.CubicMemory

/-!
# Haah's cubic code with general noise channels

* `HZ_single`: the checks for the `Z` errors are the generators of the `X` stabilizers.
* `cubicCSS`: the cubic code as a CSS code on `2 L ^ 3` qubits.
* `cubic_channel_le`: **the renormalization group decoder of Bravyi and Haah, arXiv:1112.3252,
  corrects arbitrary independent channels on the qubits of the cubic code**, for example coherent
  rotations, below an explicit threshold and with the exponent of `cubic_memory_prob_fail_le` for
  stochastic noise. The number of encoded qubits of this code depends on `L`; the bound does not
  depend on it. The syndrome is measured without errors.
-/

open Finset Matrix ClusterChannels LinkedSets CubicCore

namespace RGDecoder

namespace Cubic

variable {L : ℕ} [NeZero L]

/-! ### The checks -/

theorem coeff_monomial_rel {m : Fin 3 →₀ ℕ} (hm : ∀ j, m j < L) (n v : V L) :
    (MvPolynomial.monomial m (1 : ZMod 2)).coeff (rel n v) = if v = n + toV m then 1 else 0 := by
  rw [MvPolynomial.coeff_monomial]
  refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
  · rw [h, add_toV_rel]
  · rw [h, rel_add_toV hm]

/-- **The checks for `Z` errors are the generators of the `X` stabilizers.** -/
theorem HZ_single (hL : 2 ≤ L) (i : Q L) (n : V L) : HZ (Pi.single i 1) n = stab n i := by
  obtain ⟨q, v⟩ := i
  have hs : ∀ a b : Fin 3, a ≠ b → ∀ j, (Finsupp.single a 1 + Finsupp.single b 1 : Fin 3 →₀ ℕ) j <
      L := fun a b hab j => by
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
    split_ifs <;> omega
  have hs1 : ∀ a : Fin 3, ∀ j, (Finsupp.single a 1 : Fin 3 →₀ ℕ) j < L := fun a j => by
    simp only [Finsupp.single_apply]; split_ifs <;> omega
  have h0 : ∀ j, (0 : Fin 3 →₀ ℕ) j < L := fun j => by
    rw [Finsupp.coe_zero, Pi.zero_apply]; omega
  have t0 : (toV 0 : V L) = 0 := by funext j; simp [toV]
  have t1 : ∀ a, (toV (Finsupp.single a 1) : V L) = ee a := fun a => by
    funext j
    rcases eq_or_ne j a with rfl | h
    · simp [toV, ee]
    · simp [toV, ee, h]
  have t2 : ∀ a b, (toV (Finsupp.single a 1 + Finsupp.single b 1) : V L) = ee a + ee b :=
    fun a b => by rw [← t1, ← t1]; funext j; simp [toV]
  have one_eq : (1 : B) = MvPolynomial.monomial 0 1 := rfl
  have e3 : (1 : V L) = ee 0 + ee 1 + ee 2 := by
    funext j; fin_cases j <;> simp [ee]
  have d0 : n + 1 - ee 0 = n + (ee 1 + ee 2 : V L) := by rw [e3]; abel
  have d1 : n + 1 - ee 1 = n + (ee 0 + ee 2 : V L) := by rw [e3]; abel
  have d2 : n + 1 - ee 2 = n + (ee 0 + ee 1 : V L) := by rw [e3]; abel
  have h01 : ¬ (0 : Fin 2) = 1 := by decide
  have h10 : ¬ (1 : Fin 2) = 0 := by decide
  rw [stab, Y_apply]
  simp only [HZ, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, Prod.mk.injEq]
  rcases (by fin_cases q <;> simp : q = 0 ∨ q = 1) with rfl | rfl
  · simp only [g3, X_eq, one_eq, MvPolynomial.monomial_mul_monomial, mul_one,
      AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, ite_true]
    simp only [coeff_monomial_rel h0, coeff_monomial_rel (hs 0 1 (by decide)),
      coeff_monomial_rel (hs 1 2 (by decide)), coeff_monomial_rel (hs 0 2 (by decide)), t0, t2,
      Fin.sum_univ_three, d0, d1, d2, add_zero, true_and, h10, false_and, ite_false, zero_add,
      eq_comm (a := v)]
    ring
  · simp only [f3, X_eq, one_eq, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, h10,
      ite_false]
    simp only [coeff_monomial_rel h0, coeff_monomial_rel (hs1 _), t0, t1, Fin.sum_univ_three,
      add_zero, true_and, h01, false_and, ite_false, eq_comm (a := v)]
    ring

/-- The matrix of the `X` checks. -/
noncomputable def cubicHX (L : ℕ) [NeZero L] : Matrix (V L) (Q L) F2 := LinearMap.toMatrix' HZ

/-- The matrix of the `Z` checks. -/
noncomputable def cubicHZ (L : ℕ) [NeZero L] : Matrix (V L) (Q L) F2 := LinearMap.toMatrix' H

theorem row_cubicHX (hL : 2 ≤ L) (n : V L) : (cubicHX L).row n = stab n := by
  funext i
  rw [Matrix.row, cubicHX, LinearMap.toMatrix'_apply, HZ_single hL]

theorem row_cubicHZ (hL : 2 ≤ L) (n : V L) : (cubicHZ L).row n = mir (stab (-n)) := by
  funext i
  have h1 : mir (Pi.single i (1 : F2)) = Pi.single (i.1.rev, -i.2) 1 := by
    funext k
    rw [mir_apply, Pi.single_apply, Pi.single_apply]
    refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
    · rw [← h]; simp
    · rw [h]; simp
  have h2 := HZ_eq (mir (Pi.single i (1 : F2))) (-n)
  rw [mir_mir, neg_neg, h1, HZ_single hL] at h2
  rw [Matrix.row, cubicHZ, LinearMap.toMatrix'_apply, ← h2, mir_apply]

theorem cubic_orth (hL : 4 ≤ L) : cubicHX L * (cubicHZ L)ᵀ = 0 := by
  ext n c
  have h1 : (cubicHX L * (cubicHZ L)ᵀ) n c = (cubicHZ L *ᵥ (cubicHX L).row n) c := by
    rw [Matrix.mul_apply, mulVec, dotProduct]
    exact sum_congr rfl fun i _ => mul_comm _ _
  rw [h1, row_cubicHX (by omega), cubicHZ, LinearMap.toMatrix'_mulVec, H_stab hL]
  rfl

/-- **The cubic code** on `2 L ^ 3` qubits. -/
noncomputable def cubicCSS (hL : 4 ≤ L) : CSSCode (Q L) :=
  CSSCode.ofCheck (cubicHX L) (cubicHZ L) (cubic_orth hL)

theorem S_le (hL : 4 ≤ L) {x : Q L → F2} (hx : x ∈ S) : x ∈ (cubicCSS hL).C_X := by
  have h : (S : Submodule F2 (Q L → F2)) ≤ (cubicCSS hL).C_X := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨n, rfl⟩
    rw [← row_cubicHX (by omega)]
    exact LinearCode.row_mem_ofGenerator _ n
  exact h hx

theorem SZ_le (hL : 4 ≤ L) {x : Q L → F2} (hx : x ∈ SZ) : x ∈ (cubicCSS hL).C_Z := by
  have h : (SZ : Submodule F2 (Q L → F2)) ≤ (cubicCSS hL).C_Z := by
    rw [SZ, S, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    have h1 := row_cubicHZ (L := L) (by omega) (-n)
    rw [neg_neg] at h1
    rw [← h1]
    exact LinearCode.row_mem_ofGenerator _ _
  exact h hx

/-! ### The threshold -/

/-- **The renormalization group decoder of the cubic code corrects general noise channels.** For
`L ≥ 6` there is a decoder, which consists of the decoders of Bravyi and Haah for the two types of
errors, such that the following holds. Let every qubit have an arbitrary channel, whose distance to
the identity is at most `p ≤ exp(-81) / 4000`, for example a coherent rotation. After an ideal
measurement of the syndrome and the correction, the state has trace distance at most
`2 (exp (2 L³ (p / p₀) ^ (((⌊L/3⌋ - 2) / 6) ^ log_6 3)) - 1)` to the encoded state, which may be
entangled with a reference system. -/
theorem cubic_channel_le (hL : 6 ≤ L) :
    ∃ (RX RZ : (V L → F2) → Q L → F2),
      (∀ e, (torusCode (cubicData L hL)).Decodes e (e + RX (H e))) ∧
      (∀ e, (torusCode (cubicZData L hL)).Decodes e (e + RZ (HZ e))) ∧
      ∀ (J A : Type) [Fintype J] [Nonempty J] [Fintype A] [DecidableEq A] (p : ℝ), 0 ≤ p →
        p ≤ linkThreshold 500 3 4 → ∀ K : Q L → J → Matrix F2 F2 ℂ, (∀ v, IsKrausFamily (K v)) →
        (∀ v, distToId (K v) ≤ p) → ∀ ψ : (Q L → F2) × A → ℂ, star ψ ⬝ᵥ ψ = 1 →
        (∀ a, (fun x => ψ (x, a)) ∈ (cubicCSS (L := L) (by omega)).toStabCode.codeSpace) →
        traceDistance (vecMulVec ψ (star ψ))
          (corrected (CSSCode.checkGenerators (cubicHX L) (cubicHZ L)) (cssDecoder RX RZ) K ψ) ≤
            2 * (Real.exp (2 * (L : ℝ) ^ 3 * (p / linkThreshold 500 3 4) ^
              ⌈((((L / 3 : ℕ) : ℝ) - 2) / 6) ^ Real.logb 6 3⌉₊) - 1) := by
  obtain ⟨RX, hRX⟩ := (torusCode (cubicData L hL)).exists_decoder
  obtain ⟨RZ, hRZ⟩ := (torusCode (cubicZData L hL)).exists_decoder
  refine ⟨RX, RZ, hRX, hRZ, fun J A _ _ _ _ p hp hpp K hK hKp ψ hψ1 hψ => ?_⟩
  have hb : ∀ x : V L, #{i : Q L | i.2 = x} ≤ 2 := by
    intro x
    have h1 : (univ.filter fun i : Q L => i.2 = x) ⊆ (univ : Finset (Fin 2)) ×ˢ {x} := by
      intro i hi
      exact mem_product.2 ⟨mem_univ _, mem_singleton.2 (mem_filter.1 hi).2⟩
    refine (card_le_card h1).trans (le_of_eq ?_)
    rw [card_product, card_singleton, card_univ, Fintype.card_fin]
  have h := css_channel_le (cubic_orth (L := L) (by omega)) (CX := torusCode (cubicData L hL))
    (CZ := torusCode (cubicZData L hL)) (fun x => (LinearMap.toMatrix'_mulVec H x).symm)
    (fun z => (LinearMap.toMatrix'_mulVec HZ z).symm) (fun x hx => S_le (by omega) hx)
    (fun x hx => SZ_le (by omega) hx) hRX hRZ (Lt := L / 3) (by omega) le_rfl le_rfl
    (c := 250) (D := 3) (by norm_num) (card_siteDist_le (cubicData L hL) hb)
    (card_siteDist_le (cubicZData L hL) hb) hp hpp hK hKp hψ1 hψ
  have hcard : (Fintype.card (Q L) : ℝ) = 2 * (L : ℝ) ^ 3 := by
    have : Fintype.card (Q L) = 2 * L ^ 3 := by simp [ZMod.card]
    rw [this]; push_cast; ring
  rw [hcard] at h
  exact h

end Cubic

end RGDecoder
