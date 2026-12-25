/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Synthesis.Kloosterman.DivisorSum
import FTQCLean.FT.Synthesis.Kloosterman.PairNorm

/-!
# The conic `x² + √2 x y + y² = c` modulo ideals of `ℤ[√2]`

For an ideal `𝔡` of `ℤ[√2]` the plane `(ℤ[√2]/𝔡)²` is `ℤ[ω]/𝔡ℤ[ω]`, through `t = x + y ω`, and
the relative norm `t t̄` is the form `x² + √2 x y + y²`. So `𝔡 ∣ m - t t̄` exactly when the residue
of `t` lies on the conic `C_c(𝔡) = {x² + √2 x y + y² ≡ c (mod 𝔡)}` with `c = m`. This file counts
the points of these conics for `𝔡` coprime to `2 c`:

* the reduction `C_c(𝔡) → C_c(𝔣)` for `𝔡 ⊆ 𝔣` has fibers of one size
  (`exists_fiberCard_eq`), so `ρ_c(𝔡) = #C_c(𝔡)` is that size times `ρ_c(𝔣)`
  (`conicCard_eq_mul`);
* by the Chinese remainder theorem `ρ_c(𝔞 𝔟) = ρ_c(𝔞) ρ_c(𝔟)` for coprime `𝔞, 𝔟`
  (`conicCard_mul`);
* by Hensel's lemma each step `𝔡 𝔭 → 𝔡` with `𝔭 ∣ 𝔡` has fibers of size `N𝔭`
  (`fiberCard_hensel`), so `ρ_c(𝔭^{j+1}) = N𝔭^j ρ_c(𝔭)` (`conicCard_prime_pow`);
* for a prime `𝔭` of odd norm `q`, `ρ_c(𝔭) = q - χ(𝔭)` (`conicCard_prime`), where
  `χ(𝔭) = χ₄(q)` is the character of `ℤ[ω]` over `ℤ[√2]`; in particular `ρ_c(𝔡) > 0`
  (`conicCard_pos`).

These are the local densities of the norm equation `|u|² + |t|² = 2^k` (Gottesman,
Theorem 15.2 (i); see `docs/paper-gaps/thm15_2_clause_i.tex`).
-/

namespace CliffordTExact.NormSum

open Ideal Finset Zsqrtd

/-- The plane `(ℤ[√2]/𝔡)²`. -/
abbrev Plane (𝔡 : Ideal (ℤ√2)) : Type := (ℤ√2 ⧸ 𝔡) × (ℤ√2 ⧸ 𝔡)

/-- The conic `x² + √2 x y + y² = c` modulo `𝔡`. -/
def conicSet (𝔡 : Ideal (ℤ√2)) (c : ℤ√2) : Set (Plane 𝔡) :=
  {v | pnorm (Ideal.Quotient.mk 𝔡 sqrtd) v = Ideal.Quotient.mk 𝔡 c}

theorem mem_conicSet {𝔡 : Ideal (ℤ√2)} {c : ℤ√2} {v : Plane 𝔡} :
    v ∈ conicSet 𝔡 c ↔ pnorm (Ideal.Quotient.mk 𝔡 sqrtd) v = Ideal.Quotient.mk 𝔡 c :=
  Iff.rfl

/-- The number `ρ_c(𝔡)` of points of the conic modulo `𝔡`. -/
noncomputable def conicCard (𝔡 : Ideal (ℤ√2)) (c : ℤ√2) : ℕ := Nat.card (conicSet 𝔡 c)

/-- Reduction of the plane modulo `𝔣 ⊇ 𝔡`. -/
def planeRed {𝔡 𝔣 : Ideal (ℤ√2)} (h : 𝔡 ≤ 𝔣) : Plane 𝔡 →+ Plane 𝔣 :=
  AddMonoidHom.prodMap (Ideal.Quotient.factor h).toAddMonoidHom
    (Ideal.Quotient.factor h).toAddMonoidHom

/-- The number of points of the conic modulo `𝔡` over a point modulo `𝔣 ⊇ 𝔡`. -/
noncomputable def fiberCard {𝔡 𝔣 : Ideal (ℤ√2)} (h : 𝔡 ≤ 𝔣) (c : ℤ√2) (w : Plane 𝔣) : ℕ :=
  Nat.card {v // v ∈ conicSet 𝔡 c ∧ planeRed h v = w}

variable {𝔡 𝔢 𝔣 𝔭 : Ideal (ℤ√2)} {c : ℤ√2}

theorem planeRed_apply (h : 𝔡 ≤ 𝔣) (v : Plane 𝔡) :
    planeRed h v = (Ideal.Quotient.factor h v.1, Ideal.Quotient.factor h v.2) := rfl

theorem planeRed_surjective (h : 𝔡 ≤ 𝔣) : Function.Surjective (planeRed h) :=
  Prod.map_surjective.2 ⟨Ideal.Quotient.factor_surjective h,
    Ideal.Quotient.factor_surjective h⟩

theorem planeRed_planeRed (hde : 𝔡 ≤ 𝔢) (hef : 𝔢 ≤ 𝔣) (v : Plane 𝔡) :
    planeRed hef (planeRed hde v) = planeRed (hde.trans hef) v := by
  obtain ⟨⟨a, b⟩, rfl⟩ := Prod.map_surjective.2 ⟨Ideal.Quotient.mk_surjective (I := 𝔡),
    Ideal.Quotient.mk_surjective (I := 𝔡)⟩ v
  simp only [Prod.map_apply, planeRed_apply, Ideal.Quotient.factor_mk]

theorem planeRed_self (v : Plane 𝔡) : planeRed (le_refl 𝔡) v = v := by
  obtain ⟨⟨a, b⟩, rfl⟩ := Prod.map_surjective.2 ⟨Ideal.Quotient.mk_surjective (I := 𝔡),
    Ideal.Quotient.mk_surjective (I := 𝔡)⟩ v
  simp only [Prod.map_apply, planeRed_apply, Ideal.Quotient.factor_mk]

theorem pnorm_planeRed (h : 𝔡 ≤ 𝔣) (v : Plane 𝔡) :
    pnorm (Ideal.Quotient.mk 𝔣 sqrtd) (planeRed h v) =
      Ideal.Quotient.factor h (pnorm (Ideal.Quotient.mk 𝔡 sqrtd) v) := by
  rw [map_pnorm, Ideal.Quotient.factor_mk]
  rfl

theorem planeRed_mem_conicSet (h : 𝔡 ≤ 𝔣) {v : Plane 𝔡} (hv : v ∈ conicSet 𝔡 c) :
    planeRed h v ∈ conicSet 𝔣 c := by
  rw [mem_conicSet, pnorm_planeRed, hv, Ideal.Quotient.factor_mk]

theorem finite_quotient (h𝔡 : 𝔡 ≠ ⊥) : Finite (ℤ√2 ⧸ 𝔡) :=
  finiteQuotientOfFreeOfNeBot 𝔡 h𝔡

/-- Counting a finite set along a map whose fibers all have `n` elements. -/
theorem natCard_eq_mul_of_fiber {α β : Type*} [Finite α] [Finite β] (f : α → β)
    (P : α → Prop) (Q : β → Prop) (hPQ : ∀ a, P a → Q (f a)) (n : ℕ)
    (hn : ∀ b, Q b → Nat.card {a // P a ∧ f a = b} = n) :
    Nat.card {a // P a} = n * Nat.card {b // Q b} := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fintype.card_subtype,
    card_eq_sum_card_fiberwise (f := f) (t := univ.filter Q) (fun a ha => by
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha ⊢
      exact hPQ a ha)]
  rw [sum_congr rfl fun b hb => ?_, sum_const, smul_eq_mul, mul_comm]
  rw [← hn b (mem_filter.1 hb).2, Nat.card_eq_fintype_card, Fintype.card_subtype, filter_filter]

/-- The size of the conic is the common size of the fibers times the size of the image. -/
theorem conicCard_eq_mul (h𝔡 : 𝔡 ≠ ⊥) (h : 𝔡 ≤ 𝔣) {n : ℕ}
    (hn : ∀ w ∈ conicSet 𝔣 c, fiberCard h c w = n) : conicCard 𝔡 c = n * conicCard 𝔣 c := by
  have := finite_quotient h𝔡
  have := finite_quotient (fun h𝔣 => h𝔡 (le_bot_iff.1 (h𝔣 ▸ h)))
  exact natCard_eq_mul_of_fiber (planeRed h) (· ∈ conicSet 𝔡 c) (· ∈ conicSet 𝔣 c)
    (fun _ hv => planeRed_mem_conicSet h hv) n hn

/-- Fibers of one size compose. -/
theorem fiberCard_trans (h𝔡 : 𝔡 ≠ ⊥) (hde : 𝔡 ≤ 𝔢) (hef : 𝔢 ≤ 𝔣) {n₁ n₂ : ℕ}
    (h₁ : ∀ e ∈ conicSet 𝔢 c, fiberCard hde c e = n₁)
    (h₂ : ∀ w ∈ conicSet 𝔣 c, fiberCard hef c w = n₂) :
    ∀ w ∈ conicSet 𝔣 c, fiberCard (hde.trans hef) c w = n₁ * n₂ := by
  intro w hw
  have := finite_quotient h𝔡
  have := finite_quotient (fun h𝔢 => h𝔡 (le_bot_iff.1 (h𝔢 ▸ hde)))
  rw [← h₂ w hw]
  refine natCard_eq_mul_of_fiber (planeRed hde) _ (fun e => e ∈ conicSet 𝔢 c ∧
    planeRed hef e = w) (fun v hv => ⟨planeRed_mem_conicSet hde hv.1, by
      rw [planeRed_planeRed, hv.2]⟩) n₁ fun e he => ?_
  rw [← h₁ e he.1]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun v => ?_)
  constructor
  · rintro ⟨⟨hv, _⟩, hve⟩
    exact ⟨hv, hve⟩
  · rintro ⟨hv, hve⟩
    exact ⟨⟨hv, by rw [← planeRed_planeRed hde hef, hve, he.2]⟩, hve⟩

theorem fiberCard_self (w : Plane 𝔡) (hw : w ∈ conicSet 𝔡 c) :
    fiberCard (le_refl 𝔡) c w = 1 := by
  rw [fiberCard, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => Subtype.ext ?_⟩, ⟨⟨w, hw, planeRed_self w⟩⟩⟩
  have ha := a.prop.2
  have hb := b.prop.2
  rw [planeRed_self] at ha hb
  rw [ha, hb]

/-! ### The Chinese remainder theorem -/

section CRT

variable {𝔞 𝔟 : Ideal (ℤ√2)}

theorem factor_crt_symm_fst (hcop : 𝔞 ⊔ 𝔟 = ⊤) (h : 𝔞 * 𝔟 ≤ 𝔞) (p : (ℤ√2 ⧸ 𝔞) × (ℤ√2 ⧸ 𝔟)) :
    Ideal.Quotient.factor h
      ((Ideal.quotientMulEquivQuotientProd 𝔞 𝔟 (isCoprime_iff_sup_eq.2 hcop)).symm p) = p.1 := by
  have := congrArg Prod.fst
    ((Ideal.quotientMulEquivQuotientProd 𝔞 𝔟 (isCoprime_iff_sup_eq.2 hcop)).apply_symm_apply p)
  rwa [Ideal.quotientMulEquivQuotientProd_fst] at this

theorem factor_crt_symm_snd (hcop : 𝔞 ⊔ 𝔟 = ⊤) (h : 𝔞 * 𝔟 ≤ 𝔟) (p : (ℤ√2 ⧸ 𝔞) × (ℤ√2 ⧸ 𝔟)) :
    Ideal.Quotient.factor h
      ((Ideal.quotientMulEquivQuotientProd 𝔞 𝔟 (isCoprime_iff_sup_eq.2 hcop)).symm p) = p.2 := by
  have := congrArg Prod.snd
    ((Ideal.quotientMulEquivQuotientProd 𝔞 𝔟 (isCoprime_iff_sup_eq.2 hcop)).apply_symm_apply p)
  rwa [Ideal.quotientMulEquivQuotientProd_snd] at this

/-- An element modulo `𝔞 𝔟` is determined by its residues modulo the coprime `𝔞` and `𝔟`. -/
theorem eq_iff_factor_eq (hcop : 𝔞 ⊔ 𝔟 = ⊤) (ha : 𝔞 * 𝔟 ≤ 𝔞) (hb : 𝔞 * 𝔟 ≤ 𝔟)
    {x y : ℤ√2 ⧸ 𝔞 * 𝔟} :
    x = y ↔ Ideal.Quotient.factor ha x = Ideal.Quotient.factor ha y ∧
      Ideal.Quotient.factor hb x = Ideal.Quotient.factor hb y := by
  refine ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun h => ?_⟩
  refine (Ideal.quotientMulEquivQuotientProd 𝔞 𝔟 (isCoprime_iff_sup_eq.2 hcop)).injective ?_
  ext
  · simpa only [Ideal.quotientMulEquivQuotientProd_fst] using h.1
  · simpa only [Ideal.quotientMulEquivQuotientProd_snd] using h.2

theorem mem_conicSet_mul_iff (hcop : 𝔞 ⊔ 𝔟 = ⊤) (ha : 𝔞 * 𝔟 ≤ 𝔞) (hb : 𝔞 * 𝔟 ≤ 𝔟)
    {v : Plane (𝔞 * 𝔟)} :
    v ∈ conicSet (𝔞 * 𝔟) c ↔ planeRed ha v ∈ conicSet 𝔞 c ∧ planeRed hb v ∈ conicSet 𝔟 c := by
  rw [mem_conicSet, eq_iff_factor_eq hcop ha hb, mem_conicSet, mem_conicSet, pnorm_planeRed,
    pnorm_planeRed, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk]

/-- **Chinese remainder theorem for the conic**: over a point modulo `𝔞` the conic modulo `𝔞 𝔟`
has as many points as the conic modulo `𝔟`. -/
theorem fiberCard_crt (hd : 𝔡 = 𝔞 * 𝔟) (hcop : 𝔞 ⊔ 𝔟 = ⊤) (h : 𝔡 ≤ 𝔞) {w : Plane 𝔞}
    (hw : w ∈ conicSet 𝔞 c) : fiberCard h c w = conicCard 𝔟 c := by
  subst hd
  have hb : 𝔞 * 𝔟 ≤ 𝔟 := Ideal.mul_le_right
  refine Nat.card_congr
    { toFun := fun v => ⟨planeRed hb v.val, ((mem_conicSet_mul_iff hcop h hb).1 v.prop.1).2⟩
      invFun := fun u => ⟨((Ideal.quotientMulEquivQuotientProd 𝔞 𝔟
        (isCoprime_iff_sup_eq.2 hcop)).symm (w.1, u.val.1), (Ideal.quotientMulEquivQuotientProd 𝔞 𝔟
        (isCoprime_iff_sup_eq.2 hcop)).symm (w.2, u.val.2)), ?_, ?_⟩
      left_inv := fun v => ?_
      right_inv := fun u => ?_ }
  · rw [mem_conicSet_mul_iff hcop h hb, planeRed_apply, planeRed_apply,
      factor_crt_symm_fst hcop h, factor_crt_symm_fst hcop h, factor_crt_symm_snd hcop hb,
      factor_crt_symm_snd hcop hb]
    exact ⟨hw, u.prop⟩
  · rw [planeRed_apply, factor_crt_symm_fst hcop h, factor_crt_symm_fst hcop h]
  · refine Subtype.ext (Prod.ext ?_ ?_)
    · refine (eq_iff_factor_eq hcop h hb).2 ⟨?_, ?_⟩
      · rw [factor_crt_symm_fst hcop h]
        exact (congrArg Prod.fst v.prop.2).symm
      · rw [factor_crt_symm_snd hcop hb]
        rfl
    · refine (eq_iff_factor_eq hcop h hb).2 ⟨?_, ?_⟩
      · rw [factor_crt_symm_fst hcop h]
        exact (congrArg Prod.snd v.prop.2).symm
      · rw [factor_crt_symm_snd hcop hb]
        rfl
  · refine Subtype.ext ?_
    change planeRed hb _ = _
    rw [planeRed_apply, factor_crt_symm_snd hcop hb, factor_crt_symm_snd hcop hb]

/-- `ρ_c(𝔞 𝔟) = ρ_c(𝔞) ρ_c(𝔟)` for coprime `𝔞`, `𝔟`. -/
theorem conicCard_mul (hcop : 𝔞 ⊔ 𝔟 = ⊤) (h0 : 𝔞 * 𝔟 ≠ ⊥) :
    conicCard (𝔞 * 𝔟) c = conicCard 𝔞 c * conicCard 𝔟 c := by
  rw [conicCard_eq_mul h0 Ideal.mul_le_left fun w hw => fiberCard_crt rfl hcop _ hw, mul_comm]

end CRT

/-! ### Hensel's lemma -/

section Hensel

variable {δ : ℤ√2}

/-- Multiplication by `δ ∈ 𝔢` as an additive map `ℤ[√2]/𝔭 → ℤ[√2]/(𝔢 𝔭)`. -/
def mulQuot (𝔢 𝔭 : Ideal (ℤ√2)) (hδ : δ ∈ 𝔢) : ℤ√2 ⧸ 𝔭 →+ ℤ√2 ⧸ 𝔢 * 𝔭 :=
  (Submodule.liftQ 𝔭 ((Submodule.mkQ (𝔢 * 𝔭)).comp (LinearMap.mulLeft (ℤ√2) δ)) fun x hx => by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, LinearMap.mulLeft_apply]
    exact mul_mem_mul hδ hx).toAddMonoidHom

theorem mulQuot_mk (hδ : δ ∈ 𝔢) (x : ℤ√2) :
    mulQuot 𝔢 𝔭 hδ (Ideal.Quotient.mk 𝔭 x) = Ideal.Quotient.mk (𝔢 * 𝔭) (δ * x) := rfl

theorem mulQuot_mul (hδ : δ ∈ 𝔢) (hle : 𝔢 * 𝔭 ≤ 𝔭) (x : ℤ√2 ⧸ 𝔭) (y : ℤ√2 ⧸ 𝔢 * 𝔭) :
    mulQuot 𝔢 𝔭 hδ x * y = mulQuot 𝔢 𝔭 hδ (x * Ideal.Quotient.factor hle y) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [Ideal.Quotient.factor_mk, ← map_mul, mulQuot_mk, mulQuot_mk, ← map_mul, mul_assoc]

theorem mulQuot_mul_mulQuot (hδ : δ ∈ 𝔢) (hδp : δ ∈ 𝔭) (x x' : ℤ√2 ⧸ 𝔭) :
    mulQuot 𝔢 𝔭 hδ x * mulQuot 𝔢 𝔭 hδ x' = 0 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x'
  rw [mulQuot_mk, mulQuot_mk, ← map_mul, Ideal.Quotient.eq_zero_iff_mem,
    show δ * a * (δ * b) = δ * (a * (δ * b)) by ring]
  exact mul_mem_mul hδ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hδp))

theorem factor_mulQuot (hδ : δ ∈ 𝔢) (h : 𝔢 * 𝔭 ≤ 𝔢) (x : ℤ√2 ⧸ 𝔭) :
    Ideal.Quotient.factor h (mulQuot 𝔢 𝔭 hδ x) = 0 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [mulQuot_mk, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mul_mem_right _ _ hδ

theorem mulQuot_injective (hδ : δ ∈ 𝔢) (h𝔢 : span {δ} = 𝔢) (hδ0 : δ ≠ 0) :
    Function.Injective (mulQuot 𝔢 𝔭 hδ) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [mulQuot_mk, Ideal.Quotient.eq_zero_iff_mem, ← h𝔢, mem_span_singleton_mul] at hx
  obtain ⟨z, hz, hza⟩ := hx
  rw [mul_left_cancel₀ hδ0 hza] at hz
  exact Ideal.Quotient.eq_zero_iff_mem.2 hz

theorem exists_mulQuot_eq (hδ : δ ∈ 𝔢) (h𝔢 : span {δ} = 𝔢) (h : 𝔢 * 𝔭 ≤ 𝔢)
    {y : ℤ√2 ⧸ 𝔢 * 𝔭} (hy : Ideal.Quotient.factor h y = 0) : ∃ x, mulQuot 𝔢 𝔭 hδ x = y := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem, ← h𝔢,
    mem_span_singleton'] at hy
  obtain ⟨a, rfl⟩ := hy
  exact ⟨Ideal.Quotient.mk 𝔭 a, by rw [mulQuot_mk, mul_comm δ a]⟩

/-- **Hensel's lemma for the conic**: if `𝔭 ∣ 𝔢` is a prime of odd norm not dividing `c`, every
point of the conic modulo `𝔢` has exactly `N𝔭` lifts to a point of the conic modulo `𝔢 𝔭`. The
lifts of a point `v₀` are `v₀ + δ z`, `z ∈ (ℤ[√2]/𝔭)²`, with `𝔢 = (δ)`; since `δ² ∈ 𝔢 𝔭`, the
condition on `z` is the affine equation `B(v₀, z) ≡ e (mod 𝔭)`, whose linear part is nonzero
because `v₀ ≢ 0 (mod 𝔭)` and the form is nondegenerate (`4 - 2 = 2 ≢ 0`). -/
theorem fiberCard_hensel (hd : 𝔡 = 𝔢 * 𝔭) (hp : 𝔭.IsPrime) (hp0 : 𝔭 ≠ ⊥) (he : 𝔢 ≤ 𝔭)
    (he0 : 𝔢 ≠ ⊥) (h2 : (2 : ℤ√2) ∉ 𝔭) (hc : c ∉ 𝔭) (h : 𝔡 ≤ 𝔢) {w : Plane 𝔢}
    (hw : w ∈ conicSet 𝔢 c) : fiberCard h c w = absNorm 𝔭 := by
  subst hd
  set δ := Submodule.IsPrincipal.generator 𝔢 with hδdef
  have h𝔢 : span {δ} = 𝔢 := span_singleton_generator 𝔢
  have hδ : δ ∈ 𝔢 := Submodule.IsPrincipal.generator_mem 𝔢
  have hδ0 : δ ≠ 0 := fun h0 => he0 (by rw [← h𝔢, h0, span_singleton_eq_bot])
  have hδp : δ ∈ 𝔭 := he hδ
  have : 𝔭.IsMaximal := hp.isMaximal hp0
  let := Ideal.Quotient.field 𝔭
  have := finite_quotient hp0
  have := Fintype.ofFinite (ℤ√2 ⧸ 𝔭)
  classical
  have hp' : 𝔢 * 𝔭 ≤ 𝔭 := Ideal.mul_le_right
  set ι := mulQuot 𝔢 𝔭 hδ
  have hιι : ∀ x x', ι x * ι x' = 0 := mulQuot_mul_mulQuot hδ hδp
  obtain ⟨v₀, hv₀⟩ := planeRed_surjective h w
  set s := Ideal.Quotient.mk (𝔢 * 𝔭) sqrtd
  set sF := Ideal.Quotient.mk 𝔭 sqrtd
  set r := planeRed hp' v₀
  set α := 2 * r.1 + sF * r.2
  set β := sF * r.1 + 2 * r.2
  have hfac : ∀ x : ℤ√2, Ideal.Quotient.factor hp' (Ideal.Quotient.mk (𝔢 * 𝔭) x) =
      Ideal.Quotient.mk 𝔭 x := fun x => Ideal.Quotient.factor_mk _ _
  -- the norm form along the lifts
  have hexp : ∀ z : Plane 𝔭, pnorm s (v₀ + (ι z.1, ι z.2)) =
      pnorm s v₀ + ι (α * z.1 + β * z.2) := by
    intro z
    rw [pnorm_add]
    have hn : pnorm s (ι z.1, ι z.2) = 0 := by
      simp only [pnorm, sq, hιι, mul_assoc, mul_zero, add_zero]
    rw [hn, add_zero]
    congr 1
    simp only
    rw [mulQuot_mul hδ hp', mulQuot_mul hδ hp', ← map_add]
    congr 1
    simp only [map_add, map_mul, map_ofNat, α, β, r, planeRed_apply, s, hfac, sF]
    ring
  -- the defect of `v₀`
  obtain ⟨e, hee⟩ : ∃ e, ι e = Ideal.Quotient.mk (𝔢 * 𝔭) c - pnorm s v₀ := by
    refine exists_mulQuot_eq hδ h𝔢 h ?_
    rw [map_sub, ← pnorm_planeRed, Ideal.Quotient.factor_mk, hv₀, hw, sub_self]
  -- the point `r = v₀ mod 𝔭` lies on the conic, so the linear part is nonzero
  have hr : pnorm sF r = Ideal.Quotient.mk 𝔭 c := by
    have := planeRed_mem_conicSet he hw
    rwa [← hv₀, planeRed_planeRed] at this
  have hsF : sF ^ 2 = 2 := by
    rw [← map_pow, sq, dmuld, Int.cast_ofNat, map_ofNat]
  have h2F : (2 : ℤ√2 ⧸ 𝔭) ≠ 0 := by
    rw [← map_ofNat (Ideal.Quotient.mk 𝔭) 2, Ne, Ideal.Quotient.eq_zero_iff_mem]
    exact h2
  have hcF : Ideal.Quotient.mk 𝔭 c ≠ 0 := by
    rw [Ne, Ideal.Quotient.eq_zero_iff_mem]
    exact hc
  have hαβ : α ≠ 0 ∨ β ≠ 0 := by
    by_contra hne
    push Not at hne
    have h1 : (2 : ℤ√2 ⧸ 𝔭) * r.1 = 0 := by
      linear_combination 2 * hne.1 - sF * hne.2 + r.1 * hsF
    have h2' : (2 : ℤ√2 ⧸ 𝔭) * r.2 = 0 := by
      linear_combination 2 * hne.2 - sF * hne.1 + r.2 * hsF
    have hr1 := (mul_eq_zero.1 h1).resolve_left h2F
    have hr2 := (mul_eq_zero.1 h2').resolve_left h2F
    apply hcF
    rw [← hr, pnorm, hr1, hr2]
    ring
  -- the lifts on the conic are the solutions of `α z₁ + β z₂ = e`
  have hbij : Function.Bijective (fun z : {z : Plane 𝔭 // α * z.1 + β * z.2 = e} =>
      (⟨v₀ + (ι z.val.1, ι z.val.2), by
        rw [mem_conicSet, hexp, z.prop, hee, add_sub_cancel], by
        rw [map_add, hv₀, planeRed_apply, factor_mulQuot hδ h, factor_mulQuot hδ h,
          Prod.mk_zero_zero, add_zero]⟩ :
        {v // v ∈ conicSet (𝔢 * 𝔭) c ∧ planeRed h v = w})) := by
    constructor
    · intro z z' hzz
      have := congrArg Subtype.val hzz
      simp only [add_right_inj, Prod.mk.injEq] at this
      exact Subtype.ext (Prod.ext (mulQuot_injective hδ h𝔢 hδ0 this.1)
        (mulQuot_injective hδ h𝔢 hδ0 this.2))
    · rintro ⟨v, hv, hvw⟩
      have hd : planeRed h (v - v₀) = 0 := by rw [map_sub, hvw, hv₀, sub_self]
      obtain ⟨z₁, hz₁⟩ := exists_mulQuot_eq hδ h𝔢 h (congrArg Prod.fst hd)
      obtain ⟨z₂, hz₂⟩ := exists_mulQuot_eq hδ h𝔢 h (congrArg Prod.snd hd)
      have hv' : v = v₀ + (ι z₁, ι z₂) := by
        rw [hz₁, hz₂]
        ext <;> simp
      refine ⟨⟨(z₁, z₂), mulQuot_injective hδ h𝔢 hδ0 ?_⟩, Subtype.ext hv'.symm⟩
      have : pnorm s v = Ideal.Quotient.mk (𝔢 * 𝔭) c := hv
      rw [hv', hexp (z₁, z₂)] at this
      change ι _ = ι e
      rw [hee, ← this]
      ring
  rw [fiberCard, ← Nat.card_eq_of_bijective _ hbij, Nat.card_eq_fintype_card,
    Fintype.card_subtype, card_affine_line hαβ, ← Nat.card_eq_fintype_card, card_quotient]

end Hensel

/-! ### Primes and uniform fibers -/

section Primes

/-- A prime of odd norm does not contain `2`. -/
theorem two_notMem_of_odd (hp : 𝔭.IsPrime) (hp0 : 𝔭 ≠ ⊥) (hodd : absNorm 𝔭 % 2 = 1) :
    (2 : ℤ√2) ∉ 𝔭 := by
  have : 𝔭.IsMaximal := hp.isMaximal hp0
  let := Ideal.Quotient.field 𝔭
  have := finite_quotient hp0
  let := Fintype.ofFinite (ℤ√2 ⧸ 𝔭)
  intro h2
  have hq := FiniteField.cast_card_eq_zero (ℤ√2 ⧸ 𝔭)
  rw [← Nat.card_eq_fintype_card, card_quotient, ← Nat.div_add_mod (absNorm 𝔭) 2, hodd]
    at hq
  have h2' : (2 : ℤ√2 ⧸ 𝔭) = 0 := by
    rw [← map_ofNat (Ideal.Quotient.mk 𝔭) 2, Ideal.Quotient.eq_zero_iff_mem]
    exact h2
  push_cast at hq
  rw [h2', zero_mul, zero_add] at hq
  exact one_ne_zero hq

/-- For a prime `𝔭` of odd norm `q` not dividing `c`, the conic modulo `𝔭` has `q - χ(𝔭)`
points: `q - 1` if `q ≡ 1 (mod 4)` and `q + 1` if `q ≡ 3 (mod 4)`. -/
theorem conicCard_prime (hp : 𝔭.IsPrime) (hp0 : 𝔭 ≠ ⊥) (hodd : absNorm 𝔭 % 2 = 1)
    (hc : c ∉ 𝔭) : (conicCard 𝔭 c : ℤ) = absNorm 𝔭 - chi 𝔭 := by
  have h2 := two_notMem_of_odd hp hp0 hodd
  have : 𝔭.IsMaximal := hp.isMaximal hp0
  let := Ideal.Quotient.field 𝔭
  have := finite_quotient hp0
  let := Fintype.ofFinite (ℤ√2 ⧸ 𝔭)
  classical
  have hq : Fintype.card (ℤ√2 ⧸ 𝔭) = absNorm 𝔭 := by
    rw [← Nat.card_eq_fintype_card, card_quotient]
  have h2F : (2 : ℤ√2 ⧸ 𝔭) ≠ 0 := by
    rw [← map_ofNat (Ideal.Quotient.mk 𝔭) 2, Ne, Ideal.Quotient.eq_zero_iff_mem]
    exact h2
  have hsF : Ideal.Quotient.mk 𝔭 sqrtd ^ 2 = 2 := by
    rw [← map_pow, sq, dmuld, Int.cast_ofNat, map_ofNat]
  have hcF : Ideal.Quotient.mk 𝔭 c ≠ 0 := by
    rw [Ne, Ideal.Quotient.eq_zero_iff_mem]
    exact hc
  have hcard : conicCard 𝔭 c =
      (univ.filter fun v : Plane 𝔭 => pnorm (Ideal.Quotient.mk 𝔭 sqrtd) v =
        Ideal.Quotient.mk 𝔭 c).card := by
    rw [conicCard, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  rw [hcard, chi_eq, ite_eq_right (by omega)]
  by_cases hi : IsSquare (-1 : ℤ√2 ⧸ 𝔭)
  · have h4 := (FiniteField.isSquare_neg_one_iff).1 hi
    rw [hq] at h4
    rw [card_pnorm_of_isSquare h2F hsF hi hcF, hq, ite_eq_left (by omega)]
    have : 1 ≤ absNorm 𝔭 := by omega
    push_cast [this]
    ring
  · have h4 := (FiniteField.isSquare_neg_one_iff).not.1 hi
    rw [hq, not_not] at h4
    rw [card_pnorm_of_not_isSquare h2F hsF hi hcF, hq, ite_eq_right (by omega)]
    push_cast
    ring

/-- The conic modulo `𝔭` is nonempty. -/
theorem conicCard_prime_pos (hp : 𝔭.IsPrime) (hp0 : 𝔭 ≠ ⊥) (hodd : absNorm 𝔭 % 2 = 1)
    (hc : c ∉ 𝔭) : 0 < conicCard 𝔭 c := by
  have h := conicCard_prime hp hp0 hodd hc
  have h1 : absNorm 𝔭 ≠ 1 := fun h1 => hp.ne_top (absNorm_eq_one_iff.1 h1)
  rcases chi_mem 𝔭 with h0 | h0 | h0 <;> rw [h0] at h <;> omega

/-- `ρ_c(𝔭^{j+1}) = N𝔭^j ρ_c(𝔭)`. -/
theorem conicCard_prime_pow (hp : 𝔭.IsPrime) (hp0 : 𝔭 ≠ ⊥) (hodd : absNorm 𝔭 % 2 = 1)
    (hc : c ∉ 𝔭) (j : ℕ) : conicCard (𝔭 ^ (j + 1)) c = absNorm 𝔭 ^ j * conicCard 𝔭 c := by
  induction j with
  | zero => rw [zero_add, pow_one, pow_zero, one_mul]
  | succ j ih =>
    have h0 : 𝔭 ^ (j + 1 + 1) ≠ ⊥ := pow_ne_zero _ hp0
    have hle : 𝔭 ^ (j + 1) ≤ 𝔭 := Ideal.pow_le_self (Nat.succ_ne_zero j)
    rw [conicCard_eq_mul h0 (Ideal.pow_le_pow_right (Nat.le_succ _)) fun w hw =>
      fiberCard_hensel (pow_succ 𝔭 (j + 1)) hp hp0 hle (pow_ne_zero _ hp0)
        (two_notMem_of_odd hp hp0 hodd) hc _ hw, ih, pow_succ]
    ring

theorem sup_eq_top_of_not_le (hp : 𝔭.IsPrime) (hp0 : 𝔭 ≠ ⊥) (h : ¬𝔢 ≤ 𝔭) : 𝔢 ⊔ 𝔭 = ⊤ := by
  by_contra hne
  exact h (le_sup_left.trans ((hp.isMaximal hp0).eq_of_le hne le_sup_right).symm.le)

/-- Ideals containing an ideal of odd norm have odd norm. -/
theorem odd_of_le (h : 𝔡 ≤ 𝔢) (hodd : absNorm 𝔡 % 2 = 1) : absNorm 𝔢 % 2 = 1 := by
  obtain ⟨k, hk⟩ := absNorm_dvd_absNorm_of_le h
  rw [hk, Nat.mul_mod] at hodd
  rcases Nat.mod_two_eq_zero_or_one (absNorm 𝔢) with h0 | h0
  · rw [h0, zero_mul] at hodd
    exact absurd hodd (by decide)
  · exact h0

theorem coprime_of_le (h : 𝔡 ≤ 𝔢) (hc : 𝔡 ⊔ span {c} = ⊤) : 𝔢 ⊔ span {c} = ⊤ :=
  top_le_iff.1 (hc ▸ sup_le_sup_right h _)

theorem notMem_of_coprime (hc : 𝔡 ⊔ span {c} = ⊤) (h : 𝔡 ≤ 𝔢) (h𝔢 : 𝔢 ≠ ⊤) : c ∉ 𝔢 :=
  fun hce => h𝔢 (top_le_iff.1 (hc ▸ sup_le h ((span_singleton_le_iff_mem _).2 hce)))

/-- The conic modulo `⊤` is a point. -/
theorem conicCard_top : conicCard ⊤ c = 1 := by
  have : Subsingleton (ℤ√2 ⧸ (⊤ : Ideal (ℤ√2))) := Ideal.Quotient.subsingleton_iff.2 rfl
  rw [conicCard, Nat.card_eq_one_iff_unique]
  exact ⟨inferInstance, ⟨⟨0, Subsingleton.elim _ _⟩⟩⟩

/-- **Uniform fibers.** For `𝔡 ⊆ 𝔣` with `𝔡` of odd norm and coprime to `c`, the reduction of
the conic modulo `𝔡` to the conic modulo `𝔣` has fibers of one size. Induction on the cofactor
`𝔤` with `𝔡 = 𝔣 𝔤`, one prime at a time: a prime step is Hensel's lemma when the prime already
divides, and the Chinese remainder theorem otherwise. -/
theorem exists_fiberCard_eq (h𝔡 : 𝔡 ≠ ⊥) (hodd : absNorm 𝔡 % 2 = 1) (hc : 𝔡 ⊔ span {c} = ⊤)
    (h : 𝔡 ≤ 𝔣) : ∃ n, ∀ w ∈ conicSet 𝔣 c, fiberCard h c w = n := by
  obtain ⟨𝔤, h𝔤⟩ := Ideal.dvd_iff_le.2 h
  induction 𝔤 using UniqueFactorizationMonoid.induction_on_prime generalizing 𝔡 with
  | h₁ => exact absurd (h𝔤.trans (mul_zero 𝔣)) h𝔡
  | h₂ x hx =>
    rw [Ideal.isUnit_iff.1 hx, Ideal.mul_top] at h𝔤
    subst h𝔤
    exact ⟨1, fun w hw => fiberCard_self w hw⟩
  | h₃ 𝔤 𝔮 _ hq ih =>
    have hq0 : 𝔮 ≠ ⊥ := hq.ne_zero
    have hqp : 𝔮.IsPrime := Ideal.isPrime_of_prime hq
    have hde : 𝔡 ≤ 𝔣 * 𝔤 := by
      rw [h𝔤, ← mul_assoc, mul_comm 𝔣 𝔮, mul_assoc]
      exact Ideal.mul_le_right
    have hd : 𝔡 = 𝔣 * 𝔤 * 𝔮 := by rw [h𝔤]; ring
    have he0 : 𝔣 * 𝔤 ≠ ⊥ := fun he => h𝔡 (le_bot_iff.1 (he ▸ hde))
    have hodd' : absNorm (𝔣 * 𝔤) % 2 = 1 := odd_of_le hde hodd
    have hc' : 𝔣 * 𝔤 ⊔ span {c} = ⊤ := coprime_of_le hde hc
    obtain ⟨n₂, hn₂⟩ := ih he0 hodd' hc' Ideal.mul_le_left rfl
    by_cases hle : 𝔣 * 𝔤 ≤ 𝔮
    · refine ⟨absNorm 𝔮 * n₂, fiberCard_trans h𝔡 hde Ideal.mul_le_left (fun e he =>
        fiberCard_hensel hd hqp hq0 hle he0 (two_notMem_of_odd hqp hq0 (odd_of_le (hde.trans hle)
          hodd)) (notMem_of_coprime hc (hde.trans hle) hqp.ne_top) hde he) hn₂⟩
    · exact ⟨conicCard 𝔮 c * n₂, fiberCard_trans h𝔡 hde Ideal.mul_le_left (fun e he =>
        fiberCard_crt hd (sup_eq_top_of_not_le hqp hq0 hle) hde he) hn₂⟩

/-- The conic modulo an ideal of odd norm coprime to `c` is nonempty. -/
theorem conicCard_pos (h𝔡 : 𝔡 ≠ ⊥) (hodd : absNorm 𝔡 % 2 = 1) (hc : 𝔡 ⊔ span {c} = ⊤) :
    0 < conicCard 𝔡 c := by
  refine Ideal.induction_on_coprime (P := fun 𝔡 => absNorm 𝔡 % 2 = 1 → 𝔡 ⊔ span {c} = ⊤ →
    0 < conicCard 𝔡 c) (fun _ _ => by rw [conicCard_top]; exact one_pos) ?_ ?_ 𝔡 h𝔡 hodd hc
  · intro 𝔭 e hp hp0 hodd hc
    cases e with
    | zero =>
      rw [pow_zero, Ideal.one_eq_top, conicCard_top]
      exact one_pos
    | succ e =>
      have hle : 𝔭 ^ (e + 1) ≤ 𝔭 := Ideal.pow_le_self (Nat.succ_ne_zero e)
      have hc' := notMem_of_coprime hc hle hp.ne_top
      rw [conicCard_prime_pow hp hp0 (odd_of_le hle hodd) hc']
      exact Nat.mul_pos (pow_pos (absNorm_pos hp0) _)
        (conicCard_prime_pos hp hp0 (odd_of_le hle hodd) hc')
  · intro 𝔞 𝔟 hab ha0 hb0 ha hb hodd hc
    have h𝔞 : 𝔞 * 𝔟 ≤ 𝔞 := Ideal.mul_le_left
    have h𝔟 : 𝔞 * 𝔟 ≤ 𝔟 := Ideal.mul_le_right
    rw [conicCard_mul hab (mul_ne_zero ha0 hb0)]
    exact Nat.mul_pos (ha (odd_of_le h𝔞 hodd) (coprime_of_le h𝔞 hc))
      (hb (odd_of_le h𝔟 hodd) (coprime_of_le h𝔟 hc))

end Primes

end CliffordTExact.NormSum
