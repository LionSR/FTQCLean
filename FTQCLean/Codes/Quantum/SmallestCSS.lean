/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Small

/-!
# The `[[7, 1, 3]]` code is the smallest CSS code correcting one error

Gottesman remarks (opening of Section 5.2, p. 82) that "the 7-qubit code is the smallest CSS
code that corrects 1 error", stated there without proof. This file proves it, for degenerate
codes as well: a CSS code with at least one logical qubit and distance at least `3` has at least
`7` physical qubits, and the bound is attained by the Steane code `Steane713.css`.

## The argument

Write `a = dim C_X`, `b = dim C_Z` and `n = a + b + k`. Consider the quotient `Q = 𝔽₂ⁿ / C_Z`
and the map `f : Q → 𝔽₂ⁿ / C_Xᗮ` (well defined since `C_Z ≤ C_Xᗮ`); `f` sends the class of a
`Z` error to its syndrome. If the `Z` distance is at least `3`, then two single-qubit `Z` errors
with the same syndrome differ by an element of `C_Z` (their difference has weight at most `2`).
Hence the classes `q(eᵢ)` of the unit vectors take at most `2^a - 1` nonzero values; since they
span `Q`, which has dimension `n - b`,

`n - b ≤ 2^a - 1`  (`CSSCode.card_add_one_le_two_pow_add_finrank`),

a degenerate version of the CSS Hamming bound. Symmetrically `n - a ≤ 2^b - 1`. If `a ≤ 1` this
forces `n ≤ a + b`, so `k = 0`. If `a = 2`, equality holds throughout: the three nonzero classes
`u₁, u₂, u₃` are a basis of `Q` (of dimension `3`), their syndromes are the three nonzero
syndromes, and `u₁ + u₂ + u₃` is a nonzero logical class. The coordinate functional dual to
`uⱼ` is then an `X`-type logical operator supported exactly on the qubits whose unit vector has
class `uⱼ`, which therefore number at least `3` for each `j`: `n ≥ 9`
(`CSSCode.nine_le_card_of_finrank_C_X_eq_two`; Shor's `[[9, 1, 3]]` code is of this type). If
`a, b ≥ 3`, then `n ≥ a + b + 1 ≥ 7`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 5.2 (opening paragraph, p. 82), with the CSS construction of Section 5.1 (pp. 77–80).

## Main statements

* `CSSCode.card_add_one_le_two_pow_add_finrank`: `n + 1 ≤ 2 ^ dim C_X + dim C_Z` when the
  `Z`-distance is at least `3` (and the symmetric
  `CSSCode.card_add_one_le_two_pow_add_finrank'`).
* `CSSCode.nine_le_card_of_finrank_C_X_eq_two`: with two independent `X` checks, a CSS code with
  `k ≥ 1` and `d ≥ 3` has `n ≥ 9`.
* `CSSCode.seven_le_card`: a CSS code with `k ≥ 1` and `d ≥ 3` has `n ≥ 7`.
* `CSSCode.exists_css_seven_one_three`, `CSSCode.no_small_css`: the minimum number of qubits of a
  CSS code with `k ≥ 1` and `d ≥ 3` is `7`.
-/

open Module Finset

namespace CSSCode

variable {ι : Type*} [Fintype ι]

/-! ### Auxiliary facts -/

section Aux

variable [DecidableEq ι]

/-- A vector supported on a two-element set has Hamming weight at most `2`. -/
theorem hammingNorm_single_sub_single_le (i j : ι) :
    hammingNorm ((Pi.single i 1 : ι → F2) - Pi.single j 1) ≤ 2 := by
  refine le_trans (card_le_card (t := {i, j}) fun l hl => ?_) card_le_two
  simp only [mem_filter, mem_univ, true_and] at hl
  simp only [mem_insert, mem_singleton]
  by_contra h
  push Not at h
  exact hl (by simp [h.1, h.2])

/-- A unit vector has Hamming weight at most `1`. -/
theorem hammingNorm_single_le (i : ι) : hammingNorm (Pi.single i 1 : ι → F2) ≤ 1 := by
  refine le_trans (card_le_card (t := {i}) fun l hl => ?_) (card_singleton i).le
  simp only [mem_filter, mem_univ, true_and] at hl
  simp only [mem_singleton]
  by_contra h
  exact hl (by simp [h])

/-- For a linear functional `g` on `ι → F2`, `z ⬝ᵥ (g eᵢ)ᵢ = g z`. -/
theorem dotProduct_apply_single (g : (ι → F2) →ₗ[F2] F2) (z : ι → F2) :
    z ⬝ᵥ (fun i => g (Pi.single i 1)) = g z := by
  conv_rhs => rw [g.pi_apply_eq_sum_univ z]
  simp only [dotProduct, smul_eq_mul]
  refine sum_congr rfl fun i _ => ?_
  congr 2
  ext j
  simp [Pi.single_apply, eq_comm]

end Aux

/-- The sum of all vectors of a two-dimensional `F2`-vector space is zero. -/
theorem sum_univ_eq_zero_of_finrank_eq_two {V : Type*} [AddCommGroup V] [Module F2 V]
    [Fintype V] (hV : finrank F2 V = 2) : ∑ v : V, v = 0 := by
  have hfin : FiniteDimensional F2 V := Module.Finite.of_finite
  let e : V ≃ₗ[F2] (Fin 2 → F2) := LinearEquiv.ofFinrankEq _ _ (by simp [hV])
  have h : ∑ w : Fin 2 → F2, w = 0 := by decide
  apply e.injective
  rw [map_sum, map_zero, ← h]
  exact Equiv.sum_comp e.toEquiv id

/-! ### The degenerate CSS Hamming bound -/

section Quotients

variable (C : CSSCode ι)

theorem finrank_quotient_C_Z :
    finrank F2 ((ι → F2) ⧸ C.C_Z) + finrank F2 C.C_Z = Fintype.card ι := by
  rw [Submodule.finrank_quotient_add_finrank, Module.finrank_fintype_fun_eq_card]

theorem finrank_quotient_C_X_dual :
    finrank F2 ((ι → F2) ⧸ C.C_X.dual) = finrank F2 C.C_X := by
  have h1 := Submodule.finrank_quotient_add_finrank C.C_X.dual
  have h2 := LinearCode.finrank_dual_add_finrank C.C_X
  rw [Module.finrank_fintype_fun_eq_card] at h1
  omega

/-- The syndrome map `𝔽₂ⁿ / C_Z → 𝔽₂ⁿ / C_Xᗮ` of `Z` errors. -/
noncomputable def syndromeQ : ((ι → F2) ⧸ C.C_Z) →ₗ[F2] (ι → F2) ⧸ C.C_X.dual :=
  Submodule.factor C.C_Z_le_C_X_dual

@[simp] theorem syndromeQ_mk (x : ι → F2) :
    C.syndromeQ (Submodule.Quotient.mk x) = Submodule.Quotient.mk x :=
  Submodule.factor_mk C.C_Z_le_C_X_dual x

section Dec

variable [DecidableEq ι]

/-- The class in `𝔽₂ⁿ / C_Z` of the unit vector `eᵢ`. -/
noncomputable def unitClass (i : ι) : (ι → F2) ⧸ C.C_Z :=
  Submodule.Quotient.mk (Pi.single i 1)

open Classical in
/-- The nonzero classes of the unit vectors in `𝔽₂ⁿ / C_Z`. -/
noncomputable def unitClasses : Finset ((ι → F2) ⧸ C.C_Z) :=
  (univ.image C.unitClass).erase 0

theorem span_unitClasses : Submodule.span F2 (C.unitClasses : Set ((ι → F2) ⧸ C.C_Z)) = ⊤ := by
  classical
  have h1 : Submodule.span F2 (Set.range C.unitClass) = ⊤ := by
    have : Set.range C.unitClass = C.C_Z.mkQ '' Set.range (Pi.basisFun F2 ι) := by
      rw [← Set.range_comp]
      exact congrArg Set.range (funext fun i => by simp [unitClass])
    rw [this, Submodule.span_image, (Pi.basisFun F2 ι).span_eq, Submodule.map_top,
      Submodule.range_mkQ]
  rw [eq_top_iff, ← h1, unitClasses, coe_erase, coe_image, coe_univ, Set.image_univ]
  refine Submodule.span_le.2 fun u hu => ?_
  by_cases h0 : u = 0
  · rw [h0]
    exact Submodule.zero_mem _
  · exact Submodule.subset_span ⟨hu, h0⟩

theorem finrank_quotient_le_card_unitClasses :
    finrank F2 ((ι → F2) ⧸ C.C_Z) ≤ #C.unitClasses := by
  have h := finrank_span_finset_le_card (R := F2) C.unitClasses
  rwa [Set.finrank, span_unitClasses, finrank_top] at h

/-- With `Z`-distance at least `3`, two unit vectors with the same syndrome have the same
class modulo `C_Z`. -/
theorem syndromeQ_injOn (hZ : C.ZDistGE 3) :
    Set.InjOn C.syndromeQ (Set.range C.unitClass) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
  simp only [unitClass, syndromeQ_mk, Submodule.Quotient.eq] at h
  have hmem := hZ _ h (lt_of_le_of_lt (hammingNorm_single_sub_single_le i j) (by norm_num))
  exact (Submodule.Quotient.eq _).2 hmem

/-- With `Z`-distance at least `3`, a unit vector with trivial syndrome lies in `C_Z`. -/
theorem unitClass_eq_zero_of_syndromeQ (hZ : C.ZDistGE 3) {i : ι}
    (h : C.syndromeQ (C.unitClass i) = 0) : C.unitClass i = 0 := by
  simp only [unitClass, syndromeQ_mk, Submodule.Quotient.mk_eq_zero] at h ⊢
  exact hZ _ h (lt_of_le_of_lt (hammingNorm_single_le i) (by norm_num))

theorem card_unitClasses_le (hZ : C.ZDistGE 3) :
    #C.unitClasses + 1 ≤ 2 ^ finrank F2 C.C_X := by
  classical
  let P := (ι → F2) ⧸ C.C_X.dual
  let _ : Fintype P := Fintype.ofFinite P
  have hcard : Fintype.card P = 2 ^ finrank F2 C.C_X := by
    rw [Module.card_eq_pow_finrank (K := F2), ZMod.card, finrank_quotient_C_X_dual]
  have hmaps : ∀ u ∈ C.unitClasses, C.syndromeQ u ∈ (univ : Finset P).erase 0 := by
    intro u hu
    simp only [unitClasses, mem_erase, mem_image, mem_univ, true_and] at hu
    obtain ⟨hu0, i, rfl⟩ := hu
    exact mem_erase.2 ⟨fun h => hu0 (C.unitClass_eq_zero_of_syndromeQ hZ h), mem_univ _⟩
  have hinj : Set.InjOn C.syndromeQ (C.unitClasses : Set _) := by
    refine (C.syndromeQ_injOn hZ).mono fun u hu => ?_
    simp only [unitClasses, coe_erase, coe_image, coe_univ, Set.image_univ] at hu
    exact hu.1
  have h := card_le_card_of_injOn _ hmaps hinj
  rw [card_erase_of_mem (mem_univ _), card_univ, hcard] at h
  have : 1 ≤ 2 ^ finrank F2 C.C_X := Nat.one_le_two_pow
  omega

end Dec

/-- **Degenerate CSS Hamming bound.** If the `Z`-distance of a CSS code is at least `3`, then
`n + 1 ≤ 2 ^ dim C_X + dim C_Z`: the `n` single-qubit `Z` errors fall into at most
`2 ^ dim C_X - 1` nonzero classes modulo `C_Z`, which span `𝔽₂ⁿ / C_Z`. -/
theorem card_add_one_le_two_pow_add_finrank (hZ : C.ZDistGE 3) :
    Fintype.card ι + 1 ≤ 2 ^ finrank F2 C.C_X + finrank F2 C.C_Z := by
  classical
  have h1 := C.finrank_quotient_C_Z
  have h2 := C.finrank_quotient_le_card_unitClasses
  have h3 := C.card_unitClasses_le hZ
  omega

/-- **Degenerate CSS Hamming bound**, `X` version: if the `X`-distance is at least `3`, then
`n + 1 ≤ 2 ^ dim C_Z + dim C_X`. -/
theorem card_add_one_le_two_pow_add_finrank' (hX : C.XDistGE 3) :
    Fintype.card ι + 1 ≤ 2 ^ finrank F2 C.C_Z + finrank F2 C.C_X := by
  classical
  exact C.dual.card_add_one_le_two_pow_add_finrank hX

end Quotients

/-! ### Two independent `X` checks force `n ≥ 9` -/

section TwoChecks

variable (C : CSSCode ι)

variable [DecidableEq ι] in
/-- If the classes `unitClasses` are linearly independent, the coordinate functional dual to
`u` takes the value `1` exactly on the unit vectors of class `u`. -/
theorem coord_unitClass_ne_zero_iff {u : (ι → F2) ⧸ C.C_Z} (hu : u ∈ C.unitClasses)
    (hli : LinearIndependent F2 (Subtype.val : C.unitClasses → (ι → F2) ⧸ C.C_Z))
    (hsp : ⊤ ≤ Submodule.span F2 (Set.range (Subtype.val : C.unitClasses → _))) (i : ι) :
    (Basis.mk hli hsp).coord ⟨u, hu⟩ (C.unitClass i) ≠ 0 ↔ C.unitClass i = u := by
  by_cases h0 : C.unitClass i = 0
  · rw [h0, map_zero]
    exact ⟨fun h => absurd rfl h, fun h => absurd (h ▸ hu) (by simp [unitClasses])⟩
  · have hmem : C.unitClass i ∈ C.unitClasses := by
      simp [unitClasses, h0]
    have hB : C.unitClass i = Basis.mk hli hsp ⟨C.unitClass i, hmem⟩ :=
      (Basis.mk_apply hli hsp ⟨C.unitClass i, hmem⟩).symm
    conv_lhs => rw [hB]
    classical
    rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
    split_ifs with h
    · exact ⟨fun _ => congrArg Subtype.val h, fun _ => one_ne_zero⟩
    · exact ⟨fun h' => absurd rfl h', fun h' => absurd (Subtype.ext h') h⟩

/-- **Two independent `X` checks are not enough below `9` qubits.** A CSS code with
`dim C_X = 2`, at least one logical qubit and distance at least `3` (in both `X` and `Z`) has
at least `9` physical qubits (Shor's `[[9, 1, 3]]` code is of this type, with the roles of
`X` and `Z` exchanged). -/
theorem nine_le_card_of_finrank_C_X_eq_two (hX : C.XDistGE 3) (hZ : C.ZDistGE 3)
    (ha : finrank F2 C.C_X = 2) (hk : 1 ≤ C.toStabCode.numLogical) : 9 ≤ Fintype.card ι := by
  classical
  have hn := C.numLogical_toStabCode_add
  have h1 := C.finrank_quotient_C_Z
  have h2 := C.finrank_quotient_le_card_unitClasses
  have h3 := C.card_unitClasses_le hZ
  rw [ha] at h3 hn
  norm_num at h3
  -- the three nonzero classes are a basis of `𝔽₂ⁿ / C_Z`
  have hT : #C.unitClasses = 3 := by omega
  have hQ : finrank F2 ((ι → F2) ⧸ C.C_Z) = 3 := by omega
  have hsp : ⊤ ≤ Submodule.span F2 (Set.range (Subtype.val : C.unitClasses → _)) := by
    rw [Subtype.range_coe]
    exact (C.span_unitClasses).ge
  have hli : LinearIndependent F2 (Subtype.val : C.unitClasses → (ι → F2) ⧸ C.C_Z) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hsp (by rw [Fintype.card_coe, hT, hQ])
  -- their syndromes are the three nonzero syndromes
  let P := (ι → F2) ⧸ C.C_X.dual
  let _ : Fintype P := Fintype.ofFinite P
  have hPdim : finrank F2 P = 2 := by rw [finrank_quotient_C_X_dual, ha]
  have hcardP : Fintype.card P = 4 := by
    rw [Module.card_eq_pow_finrank (K := F2), ZMod.card, hPdim]; norm_num
  have hinj : Set.InjOn C.syndromeQ (C.unitClasses : Set _) := by
    refine (C.syndromeQ_injOn hZ).mono fun u hu => ?_
    simp only [unitClasses, coe_erase, coe_image, coe_univ, Set.image_univ] at hu
    exact hu.1
  have himg : C.unitClasses.image C.syndromeQ = (univ : Finset P).erase 0 := by
    refine eq_of_subset_of_card_le (fun w hw => ?_) ?_
    · obtain ⟨u, hu, rfl⟩ := mem_image.1 hw
      simp only [unitClasses, mem_erase, mem_image, mem_univ, true_and] at hu
      obtain ⟨hu0, i, rfl⟩ := hu
      exact mem_erase.2 ⟨fun h => hu0 (C.unitClass_eq_zero_of_syndromeQ hZ h), mem_univ _⟩
    · rw [card_image_of_injOn hinj, card_erase_of_mem (mem_univ _), card_univ, hcardP, hT]
  -- the sum of the three classes is a logical class
  set w := ∑ u ∈ C.unitClasses, u with hw
  have hfw : C.syndromeQ w = 0 := by
    have hsi : ∑ u ∈ C.unitClasses, C.syndromeQ u =
        ∑ w ∈ C.unitClasses.image C.syndromeQ, w := (sum_image (f := id) hinj).symm
    rw [hw, map_sum, hsi, himg, sum_erase (s := univ) (f := fun w : P => w) (a := 0) rfl]
    exact sum_univ_eq_zero_of_finrank_eq_two hPdim
  obtain ⟨y, hy⟩ := Submodule.mkQ_surjective C.C_Z w
  have hyX : y ∈ C.C_X.dual := by
    rw [← hy] at hfw
    simpa [Submodule.Quotient.mk_eq_zero] using hfw
  -- the dual functionals give `X` logical operators of weight `#{i | q eᵢ = u}`
  set B := Basis.mk hli hsp
  have hweight : ∀ u (hu : u ∈ C.unitClasses), 3 ≤ #{i | C.unitClass i = u} := by
    intro u hu
    set g : (ι → F2) →ₗ[F2] F2 := B.coord ⟨u, hu⟩ ∘ₗ C.C_Z.mkQ
    set x : ι → F2 := fun i => g (Pi.single i 1)
    have hxZ : x ∈ C.C_Z.dual := by
      refine LinearCode.mem_dual.2 fun z hz => ?_
      rw [dotProduct_apply_single]
      simp [g, (Submodule.Quotient.mk_eq_zero _).2 hz]
    have hgw : g y = 1 := by
      have h1 : g y = B.coord ⟨u, hu⟩ w := by simp [g, ← hy]
      have hwB : w = ∑ v : C.unitClasses, B v := by
        rw [hw, ← sum_coe_sort]
        exact sum_congr rfl fun v _ => (Basis.mk_apply hli hsp v).symm
      rw [h1, hwB, map_sum]
      simp [Basis.coord_apply, Finsupp.single_apply]
    have hxX : x ∉ C.C_X := by
      intro hx
      have h0 := LinearCode.mem_dual.1 hyX x hx
      rw [dotProduct_comm, dotProduct_apply_single, hgw] at h0
      exact one_ne_zero h0
    have hw3 : ¬ hammingNorm x < 3 := fun h => hxX (hX x hxZ h)
    have hsupp : hammingNorm x = #{i | C.unitClass i = u} := by
      rw [hammingNorm]
      congr 1
      ext i
      simp only [mem_filter, mem_univ, true_and]
      exact C.coord_unitClass_ne_zero_iff hu hli hsp i
    omega
  -- the fibres are disjoint
  have hsum : ∑ u ∈ C.unitClasses, #{i | C.unitClass i = u} ≤ Fintype.card ι := by
    rw [← card_biUnion fun u _ v _ huv =>
      disjoint_filter.2 fun i _ h1 h2 => huv (h1.symm.trans h2)]
    exact card_le_univ _
  have hge : 3 * 3 ≤ ∑ u ∈ C.unitClasses, #{i | C.unitClass i = u} :=
    calc 3 * 3 = ∑ _u ∈ C.unitClasses, 3 := by rw [sum_const, hT, smul_eq_mul]
      _ ≤ _ := sum_le_sum fun u hu => hweight u hu
  omega

end TwoChecks

/-! ### The main theorem -/

/-- **The smallest CSS code correcting one error has `7` qubits** (Gottesman, p. 82): a
CSS code with at least one logical qubit and distance at least `3` (degenerate codes included)
has at least `7` physical qubits. -/
theorem seven_le_card (C : CSSCode ι) (hk : 1 ≤ C.toStabCode.numLogical)
    (hd : C.toStabCode.DistGE 3) : 7 ≤ Fintype.card ι := by
  obtain ⟨hX, hZ⟩ := distGE_toStabCode_iff.1 hd
  have hn := C.numLogical_toStabCode_add
  have hA := C.card_add_one_le_two_pow_add_finrank hZ
  have hB := C.card_add_one_le_two_pow_add_finrank' hX
  set a := finrank F2 C.C_X with ha
  set b := finrank F2 C.C_Z with hb
  rcases Nat.lt_or_ge a 3 with ha3 | ha3
  · interval_cases a
    · simp at hA; omega
    · simp at hA; omega
    · have := C.nine_le_card_of_finrank_C_X_eq_two hX hZ ha.symm hk
      omega
  rcases Nat.lt_or_ge b 3 with hb3 | hb3
  · interval_cases b
    · simp at hB; omega
    · simp at hB; omega
    · have := C.dual.nine_le_card_of_finrank_C_X_eq_two hZ hX hb.symm
        (by rw [numLogical_dual]; exact hk)
      omega
  omega

/-- The Steane code is a CSS code with parameters `[[7, 1, 3]]`. -/
theorem exists_css_seven_one_three :
    ∃ C : CSSCode (Fin 7), C.toStabCode.numLogical = 1 ∧ C.toStabCode.DistGE 3 :=
  ⟨Steane713.css, Steane713.numLogical_code, Steane713.distGE_code⟩

/-- There is no CSS code with `n ≤ 6` physical qubits, at least one logical qubit and distance at
least `3`. -/
theorem no_small_css {n : ℕ} (hn : n ≤ 6) (C : CSSCode (Fin n))
    (hk : 1 ≤ C.toStabCode.numLogical) : ¬ C.toStabCode.DistGE 3 := fun hd => by
  have := C.seven_le_card hk hd
  rw [Fintype.card_fin] at this
  omega

/-- The least number of physical qubits of a CSS code with at least one logical qubit and
distance at least `3` is `7`. -/
theorem sInf_card_css_eq_seven :
    sInf {n : ℕ | ∃ C : CSSCode (Fin n), 1 ≤ C.toStabCode.numLogical ∧ C.toStabCode.DistGE 3} =
      7 := by
  refine le_antisymm (Nat.sInf_le ⟨Steane713.css, Steane713.numLogical_code.ge,
    Steane713.distGE_code⟩) (le_csInf ⟨7, Steane713.css, Steane713.numLogical_code.ge,
    Steane713.distGE_code⟩ fun n ⟨C, hk, hd⟩ => ?_)
  simpa using C.seven_le_card hk hd

end CSSCode
