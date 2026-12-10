/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Cyclic.ConstacyclicFourier
import FTQCLean.Classical.HermitianReedSolomon

/-!
# Quantum codes from constacyclic codes

Let `K = GF(q)`, `L = GF(q²)` and `M ⊇ L` a finite field containing a primitive `n`-th root of
unity `α` and an `n`-th root `β` of some `λ ∈ L^×`. The roots of `X^n - λ` are
`ζ_k = β α^k` (`ConstacyclicCode.Quantum.zeta`), and every `λ`-constacyclic code over `L` with
generator in `L[X]` is cut out by a set of such roots.

Assume `β^{q+1} = α^s`. The `q`-power Frobenius sends `ζ_k` to the inverse of `ζ_{μ k}` with
`μ k = -s - q k` (`ConstacyclicCode.Quantum.zeta_mu_mul`). Let `Z ⊆ ZMod n` be a defining set closed
under `ζ ↦ ζ^{q²}` with `Z ∩ μ(Z) = ∅`, containing `δ - 1` consecutive indices. Then

* the code `A` with defining set `Y = {k | μ k ∉ Z}` satisfies `A ⊆ A^{⊥h}` and has dimension `|Z|`;
* its Hermitian dual is the code `B` with defining set `Z`, of minimum weight at least `δ` by the
  constacyclic BCH bound

(`ConstacyclicCode.Quantum.exists_code`). The Hermitian construction then gives a
`[[n, n - 2|Z|, ≥ δ]]_q` stabilizer code (`ConstacyclicCode.Quantum.exists_fieldStabCode` and
`ConstacyclicCode.Quantum.exists_evenFieldStabCode`).

## References

* X. Kai and S. Zhu, *New quantum MDS codes from negacyclic codes*, IEEE Trans. Inf. Theory 59
  (2013).
* B. Chen, S. Ling and G. Zhang, *Application of constacyclic codes to quantum MDS codes*, IEEE
  Trans. Inf. Theory 61 (2015).
* A. Ashikhmin and E. Knill, *Nonbinary quantum stabilizer codes*, IEEE Trans. Inf. Theory 47
  (2001).
-/

open Polynomial Finset Module

namespace ConstacyclicCode.Quantum

open CyclicCode (toPoly)

section Roots

variable {L M : Type*} [Field L] [Field M] [Algebra L M] {n : ℕ} [NeZero n]

/-- The root `ζ_k = β α^k` of `X^n - λ`. -/
def zeta (α β : M) (k : ZMod n) : M := β * α ^ k.val

variable {α β : M}

theorem zeta_injective (hα : IsPrimitiveRoot α n) (hβ0 : β ≠ 0) :
    Function.Injective (zeta (n := n) α β) := by
  intro k k' h
  simp only [zeta, mul_right_inj' hβ0] at h
  exact ZMod.val_injective n (hα.pow_inj (ZMod.val_lt k) (ZMod.val_lt k') h)

omit [NeZero n] in
theorem zeta_pow (hα : IsPrimitiveRoot α n) {lam : L} (hβ : β ^ n = algebraMap L M lam)
    (k : ZMod n) : zeta α β k ^ n = algebraMap L M lam := by
  rw [zeta, mul_pow, ← pow_mul, mul_comm k.val, pow_mul, hα.pow_eq_one, one_pow, mul_one, hβ]

/-- Every root of `X^n - λ` is some `ζ_k`. -/
theorem exists_zeta_eq (hα : IsPrimitiveRoot α n) (hβ0 : β ≠ 0) {lam : L}
    (hβ : β ^ n = algebraMap L M lam) {ω : M} (hω : ω ^ n = algebraMap L M lam) :
    ∃ k : ZMod n, zeta α β k = ω := by
  have h1 : (ω / β) ^ n = 1 := by
    rw [div_pow, hω, hβ, div_self]
    rw [← hβ]
    exact pow_ne_zero _ hβ0
  obtain ⟨i, hi, hi'⟩ := hα.eq_pow_of_pow_eq_one h1
  refine ⟨(i : ZMod n), ?_⟩
  rw [zeta, ZMod.val_cast_of_lt hi, hi', mul_div_cancel₀ _ hβ0]

theorem transform_eq (c : ZMod n → L) (k : ZMod n) :
    Fourier.transform α β (fun i => algebraMap L M (c i)) k =
      aeval (zeta α β k) (toPoly L c) := by
  rw [CyclicCode.aeval_toPoly, Fourier.transform]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [zeta, mul_pow, ← pow_mul]
  ring

/-- A monic polynomial whose roots over `M` are distinct roots of `X^n - λ` divides it. -/
theorem dvd_modulus {lam : L} {g : L[X]} (hg : g.Monic) {S : Finset M}
    (hgS : g.map (algebraMap L M) = ∏ x ∈ S, (X - C x))
    (hS : ∀ x ∈ S, x ^ n = algebraMap L M lam) : g ∣ modulus n lam := by
  rw [← map_dvd_map (algebraMap L M) (algebraMap L M).injective hg, hgS,
    Finset.prod_eq_multiset_prod]
  have hm : (modulus n lam).map (algebraMap L M) ≠ 0 :=
    ((monic_modulus lam).map _).ne_zero
  rw [Multiset.prod_X_sub_C_dvd_iff_le_roots hm, Multiset.le_iff_subset S.nodup]
  intro x hx
  rw [mem_roots hm, IsRoot, eval_map, ← aeval_def]
  simp [hS x hx]

/-- The `q`-power Frobenius sends `ζ_k` to the inverse of `ζ_{μ k}`, `μ k = -s - q k`. -/
theorem zeta_mu_mul (hα : IsPrimitiveRoot α n) {Q s : ℕ} (hs : β ^ (Q + 1) = α ^ s)
    (k : ZMod n) : zeta α β (-(s : ZMod n) - (Q : ZMod n) * k) * zeta α β k ^ Q = 1 := by
  set m := -(s : ZMod n) - (Q : ZMod n) * k
  have h1 : zeta α β m * zeta α β k ^ Q = α ^ (s + m.val + Q * k.val) := by
    rw [zeta, zeta, mul_pow, ← pow_mul, pow_add, pow_add, ← hs, pow_succ, pow_mul]
    ring
  rw [h1, hα.pow_eq_one_iff_dvd, ← ZMod.natCast_eq_zero_iff]
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, m]
  ring

omit [NeZero n] in
theorem pow_val_natCast (hα : IsPrimitiveRoot α n) (a : ℕ) :
    α ^ ((a : ZMod n)).val = α ^ a := by
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.mod_add_div a n, pow_add, pow_mul, hα.pow_eq_one, one_pow, mul_one]

end Roots

section Main

variable {K L M : Type*} [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
  [Field M] [Finite M] [Algebra L M] [Algebra K M]
  {n : ℕ} [NeZero n] {α β : M}

/-- **The constacyclic Hermitian pair, root form.** Under the hypotheses of the module
docstring (without the consecutive-roots condition) there is an `L`-linear code `A ⊆ A^{⊥h}` of
dimension `|Z|` whose Hermitian dual is the constacyclic code generated by a polynomial vanishing
on `ζ(Z)`; in particular every word of `A^{⊥h}` vanishes on `ζ(Z)`. -/
theorem exists_code_roots (hL : finrank K L = 2) {lam : L} (hlam : lam ≠ 0)
    (hα : IsPrimitiveRoot α n) (hβ : β ^ n = algebraMap L M lam) {s : ℕ}
    (hs : β ^ (Fintype.card K + 1) = α ^ s) (Z : Finset (ZMod n))
    (hZfrob : ∀ k ∈ Z, ∃ k' ∈ Z, zeta α β k' = zeta α β k ^ Fintype.card L)
    (hZdisj : ∀ k ∈ Z, -(s : ZMod n) - (Fintype.card K : ZMod n) * k ∉ Z) :
    ∃ A : LinearCode L (ZMod n),
      A ≤ A.hermitianDual (ReedSolomon.frob (K := K) (L := L) : L →+* L) ∧ finrank L A = #Z ∧
      (∃ g : L[X], A.hermitianDual (ReedSolomon.frob (K := K) (L := L) : L →+* L) = gen n lam g ∧
        ∀ k ∈ Z, aeval (zeta α β k) g = 0) ∧
      ∀ y ∈ A.hermitianDual (ReedSolomon.frob (K := K) (L := L) : L →+* L), ∀ k ∈ Z,
        aeval (zeta α β k) (toPoly L y) = 0 := by
  classical
  set q := Fintype.card K
  set Q := Fintype.card L
  have hα0 : α ≠ 0 := hα.ne_zero (NeZero.ne n)
  have hβ0 : β ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne n), eq_comm, map_eq_zero] at hβ
    exact hlam hβ
  set ζ : ZMod n → M := zeta α β
  have hζinj : Function.Injective ζ := zeta_injective hα hβ0
  have hζ0 : ∀ k, ζ k ≠ 0 := fun k => mul_ne_zero hβ0 (pow_ne_zero _ hα0)
  set φ := FiniteField.frobeniusAlgEquivOfAlgebraic L M
  have hφ : ∀ x, φ x = x ^ Q := fun _ => rfl
  set τ := FiniteField.frobeniusAlgEquivOfAlgebraic K M
  have hτ : ∀ x, τ x = x ^ q := fun _ => rfl
  set μ : ZMod n → ZMod n := fun k => -(s : ZMod n) - (q : ZMod n) * k
  have hμ : ∀ k, ζ (μ k) * ζ k ^ q = 1 := zeta_mu_mul hα hs
  have hμ' : ∀ k, ζ (μ k) = (ζ k ^ q)⁻¹ := fun k => eq_inv_of_mul_eq_one_left (hμ k)
  have hμinj : Function.Injective μ := by
    intro k k' h
    have h1 := hμ' k
    rw [h, hμ' k', inv_inj] at h1
    exact hζinj (τ.injective (by rw [hτ, hτ]; exact h1.symm))
  -- the Frobenius permutes the roots in `Z`
  set SZ := Z.image ζ
  have hSZ : ∀ x ∈ SZ, x ^ Q ∈ SZ := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hx
    obtain ⟨k', hk', h'⟩ := hZfrob k hk
    exact mem_image.2 ⟨k', hk', h'⟩
  have hSZim : SZ.image (· ^ Q) = SZ := by
    refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
      exact hSZ y hy
    · rw [card_image_of_injective (f := fun x : M => x ^ Q) _ (fun x y h => φ.injective h)]
  have hpull : ∀ j : ZMod n, ∀ z ∈ Z, ζ j ^ Q = ζ z → j ∈ Z := by
    intro j z hz h
    have : ζ z ∈ SZ.image (· ^ Q) := by
      rw [hSZim]
      exact mem_image_of_mem _ hz
    obtain ⟨x, hx, hx'⟩ := mem_image.1 this
    obtain ⟨z₀, hz₀, rfl⟩ := mem_image.1 hx
    have : ζ j = ζ z₀ := φ.injective (by rw [hφ, hφ, h, ← hx'])
    rw [hζinj this]
    exact hz₀
  -- the defining set `Y` of the small code
  set Y : Finset (ZMod n) := univ.filter fun k => μ k ∉ Z
  have hlamQ : algebraMap L M lam ^ Q = algebraMap L M lam := by
    rw [← map_pow, FiniteField.pow_card]
  have hYfrob : ∀ k ∈ Y, ∃ k' ∈ Y, ζ k' = ζ k ^ Q := by
    intro k hk
    obtain ⟨k', hk'⟩ := exists_zeta_eq hα hβ0 hβ (ω := ζ k ^ Q) (by
      rw [← pow_mul, mul_comm, pow_mul, zeta_pow hα hβ, hlamQ])
    refine ⟨k', ?_, hk'⟩
    simp only [Y, mem_filter, mem_univ, true_and] at hk ⊢
    intro hmem
    apply hk
    refine hpull (μ k) (μ k') hmem ?_
    rw [hμ' k', hμ' k, show ζ k' = ζ k ^ Q from hk', inv_pow, ← pow_mul, ← pow_mul, mul_comm]
  set SY := Y.image ζ
  have hSY : ∀ x ∈ SY, x ^ Q ∈ SY := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hx
    obtain ⟨k', hk', h'⟩ := hYfrob k hk
    exact mem_image.2 ⟨k', hk', h'⟩
  obtain ⟨gZ, hgZm, hgZ⟩ := exists_map_eq_prod (L := L) hSZ
  obtain ⟨gY, hgYm, hgY⟩ := exists_map_eq_prod (L := L) hSY
  have hroot : ∀ P : Finset (ZMod n), ∀ x ∈ P.image ζ, x ^ n = algebraMap L M lam := by
    intro P x hx
    obtain ⟨k, -, rfl⟩ := mem_image.1 hx
    exact zeta_pow hα hβ k
  have hdZ := dvd_modulus hgZm hgZ (hroot Z)
  have hdY := dvd_modulus hgYm hgY (hroot Y)
  set A := gen n lam gY
  set B := gen n lam gZ
  have memA : ∀ c, c ∈ A ↔ ∀ k ∈ Y, aeval (ζ k) (toPoly L c) = 0 := by
    intro c
    rw [mem_gen_iff_roots hgYm hdY hgY, Finset.forall_mem_image]
  have memB : ∀ c, c ∈ B ↔ ∀ k ∈ Z, aeval (ζ k) (toPoly L c) = 0 := by
    intro c
    rw [mem_gen_iff_roots hgZm hdZ hgZ, Finset.forall_mem_image]
  -- orthogonality from the transform
  have horth : ∀ (P P' : Finset (ZMod n)) (c c' : ZMod n → L),
      (∀ k ∈ P, aeval (ζ k) (toPoly L c) = 0) → (∀ k ∈ P', aeval (ζ k) (toPoly L c') = 0) →
      (∀ k, k ∈ P ∨ μ k ∈ P') →
      ∑ i, (ReedSolomon.frob (K := K) (L := L) : L →+* L) (c i) * c' i = 0 := by
    intro P P' c c' hc hc' hPP
    apply (algebraMap L M).injective
    rw [map_zero, map_sum]
    have := Fourier.sum_mul_eq_zero hα (τ : M →+* M) (Q := q) (s := s) rfl rfl hs
      (fun i => algebraMap L M (c i)) (fun i => algebraMap L M (c' i)) (by
        intro k l hkl
        have hl : l = μ k := by
          simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] at hkl
          simp only [μ]
          linear_combination hkl
        rw [transform_eq, transform_eq]
        rcases hPP k with h | h
        · exact Or.inl (hc k h)
        · rw [← hl] at h
          exact Or.inr (hc' l h))
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul]
    congr 1
    change algebraMap L M (c i ^ q) = (algebraMap L M (c i)) ^ q
    rw [map_pow]
  have hAA : A ≤ A.hermitianDual (ReedSolomon.frob (K := K) (L := L) : L →+* L) := by
    intro y hy
    rw [LinearCode.mem_hermitianDual]
    intro x hx
    refine horth Y Y x y ((memA x).1 hx) ((memA y).1 hy) fun k => ?_
    by_cases hk : k ∈ Y
    · exact Or.inl hk
    · right
      simp only [Y, mem_filter, mem_univ, true_and, not_not] at hk ⊢
      exact hZdisj _ hk
  have hBA : B ≤ A.hermitianDual (ReedSolomon.frob (K := K) (L := L) : L →+* L) := by
    intro y hy
    rw [LinearCode.mem_hermitianDual]
    intro x hx
    refine horth Y Z x y ((memA x).1 hx) ((memB y).1 hy) fun k => ?_
    by_cases hk : k ∈ Y
    · exact Or.inl hk
    · right
      simpa [Y] using hk
  -- dimensions
  have hcardZ : #Z ≤ n := by
    have := Finset.card_le_univ Z
    rwa [ZMod.card] at this
  have hcardY : #Y = n - #Z := by
    have h1 : (univ.filter fun k => μ k ∈ Z).image μ = Z := by
      refine Finset.Subset.antisymm (fun x hx => ?_) (fun x hx => ?_)
      · obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
        exact (mem_filter.1 hy).2
      · obtain ⟨y, rfl⟩ := (Finite.injective_iff_surjective.1 hμinj) x
        exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hx⟩)
    have h2 : #(univ.filter fun k => μ k ∈ Z) = #Z := by
      conv_rhs => rw [← h1]
      rw [card_image_of_injective _ hμinj]
    have h3 := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset (ZMod n))) (fun k => μ k ∈ Z)
    rw [card_univ, ZMod.card, h2] at h3
    simp only [Y]
    omega
  have hdimA : finrank L A = #Z := by
    rw [finrank_gen_of_roots hgYm hdY hgY, card_image_of_injective _ hζinj, hcardY]
    omega
  have hdimB : finrank L B = n - #Z := by
    rw [finrank_gen_of_roots hgZm hdZ hgZ, card_image_of_injective _ hζinj]
  have hbij : Function.Bijective (ReedSolomon.frob (K := K) (L := L) : L →+* L) :=
    Function.Involutive.bijective (ReedSolomon.frob_frob hL)
  have hdimAd := LinearCode.finrank_hermitianDual_add_finrank hbij A
  rw [ZMod.card, hdimA] at hdimAd
  have hBeq : B = A.hermitianDual (ReedSolomon.frob (K := K) (L := L) : L →+* L) :=
    Submodule.eq_of_le_of_finrank_eq hBA (by omega)
  refine ⟨A, hAA, hdimA, ⟨gZ, hBeq.symm, fun k hk => ?_⟩, fun y hy => ?_⟩
  · rw [aeval_def, eval₂_eq_eval_map, hgZ, eval_prod]
    exact Finset.prod_eq_zero (mem_image_of_mem _ hk) (by simp)
  · rw [← hBeq] at hy
    exact (memB y).1 hy

/-- **The constacyclic Hermitian pair.** Under the hypotheses of the module docstring there is an
`L`-linear code `A ⊆ A^{⊥h}` of dimension `|Z|` whose Hermitian dual has minimum weight at
least `δ`. -/
theorem exists_code [DecidableEq L] (hL : finrank K L = 2) {lam : L} (hlam : lam ≠ 0)
    (hα : IsPrimitiveRoot α n) (hβ : β ^ n = algebraMap L M lam) {s : ℕ}
    (hs : β ^ (Fintype.card K + 1) = α ^ s) (Z : Finset (ZMod n))
    (hZfrob : ∀ k ∈ Z, ∃ k' ∈ Z, zeta α β k' = zeta α β k ^ Fintype.card L)
    (hZdisj : ∀ k ∈ Z, -(s : ZMod n) - (Fintype.card K : ZMod n) * k ∉ Z)
    {b δ : ℕ} (hcons : ∀ j < δ - 1, ((b + j : ℕ) : ZMod n) ∈ Z) :
    ∃ A : LinearCode L (ZMod n),
      A ≤ A.hermitianDual (ReedSolomon.frob (K := K) (L := L) : L →+* L) ∧ finrank L A = #Z ∧
      ∀ y ∈ A.hermitianDual (ReedSolomon.frob (K := K) (L := L) : L →+* L), y ≠ 0 →
        δ ≤ hammingNorm y := by
  obtain ⟨A, hA, hdim, ⟨g, hg, hgZ⟩, -⟩ :=
    exists_code_roots hL hlam hα hβ hs Z hZfrob hZdisj
  refine ⟨A, hA, hdim, fun y hy hy0 => ?_⟩
  rw [hg] at hy
  refine bch_bound hlam hα hβ b δ (fun j hj => ?_) hy hy0
  have := hgZ _ (hcons j hj)
  simpa only [zeta, pow_val_natCast hα] using this

/-- **Quantum constacyclic codes from root conditions, odd characteristic**: if every nonzero
word vanishing on `ζ(Z)` has weight at least `δ`, there is a `[[n, n - 2|Z|, ≥ δ]]_q` code. -/
theorem exists_fieldStabCode_of_roots {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] (hp : Odd p)
    [DecidableEq K] [DecidableEq L] (hL : finrank K L = 2) {lam : L} (hlam : lam ≠ 0)
    (hα : IsPrimitiveRoot α n) (hβ : β ^ n = algebraMap L M lam) {s : ℕ}
    (hs : β ^ (Fintype.card K + 1) = α ^ s) (Z : Finset (ZMod n))
    (hZfrob : ∀ k ∈ Z, ∃ k' ∈ Z, zeta α β k' = zeta α β k ^ Fintype.card L)
    (hZdisj : ∀ k ∈ Z, -(s : ZMod n) - (Fintype.card K : ZMod n) * k ∉ Z) {δ : ℕ}
    (hdist : ∀ y : ZMod n → L, y ≠ 0 → (∀ k ∈ Z, aeval (zeta α β k) (toPoly L y) = 0) →
      δ ≤ hammingNorm y) :
    ∃ (S : FieldStabCode p K (ZMod n)) (hS : S.IsTrue),
      S.numLogicalF hS + 2 * #Z = n ∧ S.DistGE δ := by
  classical
  obtain ⟨A, hA, hdim, -, hroots⟩ := exists_code_roots hL hlam hα hβ hs Z hZfrob hZdisj
  obtain ⟨β', hβ'⟩ := ReedSolomon.exists_frob_ne hL
  obtain ⟨S, hS, h1, h2⟩ := Hermitian.exists_fieldStabCode (ReedSolomon.frob (K := K)) hp
    (ReedSolomon.frob_frob hL) hβ' hL A hA (d := δ)
    fun y hy hyA => hdist y (fun h => hyA (h ▸ A.zero_mem)) (hroots y hy)
  refine ⟨S, hS, ?_, h2⟩
  rw [hdim, ZMod.card] at h1
  exact h1

/-- **Quantum constacyclic codes from root conditions, characteristic two**. -/
theorem exists_evenFieldStabCode_of_roots [Algebra (ZMod 2) K] [DecidableEq K] [DecidableEq L]
    (hL : finrank K L = 2) {lam : L} (hlam : lam ≠ 0)
    (hα : IsPrimitiveRoot α n) (hβ : β ^ n = algebraMap L M lam) {s : ℕ}
    (hs : β ^ (Fintype.card K + 1) = α ^ s) (Z : Finset (ZMod n))
    (hZfrob : ∀ k ∈ Z, ∃ k' ∈ Z, zeta α β k' = zeta α β k ^ Fintype.card L)
    (hZdisj : ∀ k ∈ Z, -(s : ZMod n) - (Fintype.card K : ZMod n) * k ∉ Z) {δ : ℕ}
    (hdist : ∀ y : ZMod n → L, y ≠ 0 → (∀ k ∈ Z, aeval (zeta α β k) (toPoly L y) = 0) →
      δ ≤ hammingNorm y) :
    ∃ (S : EvenFieldStabCode K (ZMod n)) (hS : S.IsTrue),
      S.numLogicalF hS + 2 * #Z = n ∧ S.DistGE δ := by
  classical
  obtain ⟨A, hA, hdim, -, hroots⟩ := exists_code_roots hL hlam hα hβ hs Z hZfrob hZdisj
  obtain ⟨β', hβ'⟩ := ReedSolomon.exists_frob_ne hL
  obtain ⟨S, hS, h1, h2⟩ := Hermitian.exists_evenFieldStabCode (ReedSolomon.frob (K := K))
    (ReedSolomon.frob_frob hL) hβ' hL A hA (d := δ)
    fun y hy hyA => hdist y (fun h => hyA (h ▸ A.zero_mem)) (hroots y hy)
  refine ⟨S, hS, ?_, h2⟩
  rw [hdim, ZMod.card] at h1
  exact h1

/-- **Quantum constacyclic codes, odd characteristic**: a `[[n, n - 2|Z|, ≥ δ]]_q` code. -/
theorem exists_fieldStabCode {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] (hp : Odd p)
    [DecidableEq K] (hL : finrank K L = 2) {lam : L} (hlam : lam ≠ 0)
    (hα : IsPrimitiveRoot α n) (hβ : β ^ n = algebraMap L M lam) {s : ℕ}
    (hs : β ^ (Fintype.card K + 1) = α ^ s) (Z : Finset (ZMod n))
    (hZfrob : ∀ k ∈ Z, ∃ k' ∈ Z, zeta α β k' = zeta α β k ^ Fintype.card L)
    (hZdisj : ∀ k ∈ Z, -(s : ZMod n) - (Fintype.card K : ZMod n) * k ∉ Z)
    {b δ : ℕ} (hcons : ∀ j < δ - 1, ((b + j : ℕ) : ZMod n) ∈ Z) :
    ∃ (S : FieldStabCode p K (ZMod n)) (hS : S.IsTrue),
      S.numLogicalF hS + 2 * #Z = n ∧ S.DistGE δ := by
  classical
  obtain ⟨A, hA, hdim, hd⟩ := exists_code hL hlam hα hβ hs Z hZfrob hZdisj hcons
  obtain ⟨β', hβ'⟩ := ReedSolomon.exists_frob_ne hL
  obtain ⟨S, hS, h1, h2⟩ := Hermitian.exists_fieldStabCode (ReedSolomon.frob (K := K)) hp
    (ReedSolomon.frob_frob hL) hβ' hL A hA (d := δ)
    fun y hy hyA => hd y hy fun h => hyA (h ▸ A.zero_mem)
  refine ⟨S, hS, ?_, h2⟩
  rw [hdim, ZMod.card] at h1
  exact h1

/-- **Quantum constacyclic codes, characteristic two**: a `[[n, n - 2|Z|, ≥ δ]]_q` code. -/
theorem exists_evenFieldStabCode [Algebra (ZMod 2) K] [DecidableEq K]
    (hL : finrank K L = 2) {lam : L} (hlam : lam ≠ 0)
    (hα : IsPrimitiveRoot α n) (hβ : β ^ n = algebraMap L M lam) {s : ℕ}
    (hs : β ^ (Fintype.card K + 1) = α ^ s) (Z : Finset (ZMod n))
    (hZfrob : ∀ k ∈ Z, ∃ k' ∈ Z, zeta α β k' = zeta α β k ^ Fintype.card L)
    (hZdisj : ∀ k ∈ Z, -(s : ZMod n) - (Fintype.card K : ZMod n) * k ∉ Z)
    {b δ : ℕ} (hcons : ∀ j < δ - 1, ((b + j : ℕ) : ZMod n) ∈ Z) :
    ∃ (S : EvenFieldStabCode K (ZMod n)) (hS : S.IsTrue),
      S.numLogicalF hS + 2 * #Z = n ∧ S.DistGE δ := by
  classical
  obtain ⟨A, hA, hdim, hd⟩ := exists_code hL hlam hα hβ hs Z hZfrob hZdisj hcons
  obtain ⟨β', hβ'⟩ := ReedSolomon.exists_frob_ne hL
  obtain ⟨S, hS, h1, h2⟩ := Hermitian.exists_evenFieldStabCode (ReedSolomon.frob (K := K))
    (ReedSolomon.frob_frob hL) hβ' hL A hA (d := δ)
    fun y hy hyA => hd y hy fun h => hyA (h ▸ A.zero_mem)
  refine ⟨S, hS, ?_, h2⟩
  rw [hdim, ZMod.card] at h1
  exact h1

end Main

end ConstacyclicCode.Quantum
