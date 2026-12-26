/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Synthesis.Kloosterman.LocalConic
import FTQCLean.ForMathlib.NumberTheory.AddCharCount

/-!
# Exponential sums over the conic modulo `𝔡`

For an additive character `φ` of the plane `(ℤ[√2]/𝔡)²` let `ann φ` be the ideal of `x` with
`φ (x v) = 1` for all `v`; it contains `𝔡`, and `φ` is the pullback of a character of the plane
modulo `ann φ` whose own annihilator is `ann φ`. The conic sums
`S_𝔡(φ) = ∑_{v ∈ C_c(𝔡)} φ v` therefore reduce to these primitive characters
(`conicSum_comp_planeRed`, by the uniform fibers of `LocalConic`), factor over coprime ideals
(`conicSum_mul`), and at a prime are Kloosterman sums over a circle. This gives, for a
primitive character modulo `𝔣`,
`|S_𝔣(φ)| ≤ τ(𝔣) σ'(𝔣) N𝔣^{3/4}` (`norm_conicSum_le`), where `τ(𝔣)` is the number of divisors and
`σ'(𝔣) = ∑_{𝔢² ∣ 𝔣} N𝔢` accounts for the prime powers, where the trivial bound is used.

With the Fourier counting lemma `AddChar.abs_card_filter_sub_le` this gives the number of points
of a finite family `P : α → ℤ[√2]²` that lie on the conic modulo `𝔡`
(`abs_card_filter_conic_sub_le`): it is `|B| ρ_c(𝔡) / N𝔡²` up to an error expressed through
the exponential sums of the family modulo the divisors of `𝔡`. This is the local input of the
circle method for the norm equation (Gottesman, Theorem 15.2 (i); see
`docs/paper-gaps/thm15_2_clause_i.tex`).
-/

namespace CliffordTExact.NormSum

open Ideal Finset Zsqrtd

variable {𝔡 𝔣 𝔞 𝔟 𝔭 : Ideal (ℤ√2)} {c : ℤ√2}

/-! ### The plane as a module -/

theorem smul_mk (x a : ℤ√2) : x • Ideal.Quotient.mk 𝔡 a = Ideal.Quotient.mk 𝔡 (x * a) := rfl

theorem smul_eq_zero_of_mem {x : ℤ√2} (hx : x ∈ 𝔡) (v : Plane 𝔡) : x • v = 0 := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective v.1
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective v.2
  refine Prod.ext ?_ ?_
  · rw [Prod.smul_fst, ← ha, smul_mk, Prod.fst_zero, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right _ _ hx
  · rw [Prod.smul_snd, ← hb, smul_mk, Prod.snd_zero, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right _ _ hx

theorem planeRed_smul (h : 𝔡 ≤ 𝔣) (x : ℤ√2) (v : Plane 𝔡) :
    planeRed h (x • v) = x • planeRed h v := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective v.1
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective v.2
  refine Prod.ext ?_ ?_
  · rw [planeRed_apply, planeRed_apply, Prod.smul_fst, Prod.smul_fst, ← ha, smul_mk,
      Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk, smul_mk]
  · rw [planeRed_apply, planeRed_apply, Prod.smul_snd, Prod.smul_snd, ← hb, smul_mk,
      Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk, smul_mk]

/-- Reduction of pairs modulo `𝔡`. -/
def planeMk (𝔡 : Ideal (ℤ√2)) : ℤ√2 × ℤ√2 →+ Plane 𝔡 :=
  AddMonoidHom.prodMap (Ideal.Quotient.mk 𝔡).toAddMonoidHom (Ideal.Quotient.mk 𝔡).toAddMonoidHom

theorem planeMk_apply (p : ℤ√2 × ℤ√2) :
    planeMk 𝔡 p = (Ideal.Quotient.mk 𝔡 p.1, Ideal.Quotient.mk 𝔡 p.2) := rfl

theorem planeRed_planeMk (h : 𝔡 ≤ 𝔣) (p : ℤ√2 × ℤ√2) :
    planeRed h (planeMk 𝔡 p) = planeMk 𝔣 p := by
  rw [planeMk_apply, planeRed_apply, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk]
  rfl

theorem natCard_plane (𝔡 : Ideal (ℤ√2)) : Nat.card (Plane 𝔡) = absNorm 𝔡 ^ 2 := by
  rw [Nat.card_prod, card_quotient, sq]

/-! ### The annihilator of a character -/

/-- The annihilator `{x | ∀ v, φ (x v) = 1}` of a character of the plane modulo `𝔡`. -/
def charAnn (φ : AddChar (Plane 𝔡) ℂ) : Ideal (ℤ√2) where
  carrier := {x | ∀ v : Plane 𝔡, φ (x • v) = 1}
  add_mem' {x y} hx hy v := by
    rw [Set.mem_ofPred_eq] at hx hy
    rw [add_smul, AddChar.map_add_eq_mul, hx, hy, one_mul]
  zero_mem' v := by rw [zero_smul, AddChar.map_zero_eq_one]
  smul_mem' a x hx v := by
    rw [Set.mem_ofPred_eq] at hx
    rw [smul_eq_mul, mul_comm, mul_smul]
    exact hx _

theorem mem_charAnn {φ : AddChar (Plane 𝔡) ℂ} {x : ℤ√2} :
    x ∈ charAnn φ ↔ ∀ v, φ (x • v) = 1 := Iff.rfl

theorem le_charAnn (φ : AddChar (Plane 𝔡) ℂ) : 𝔡 ≤ charAnn φ := fun x hx v => by
  rw [smul_eq_zero_of_mem hx, AddChar.map_zero_eq_one]

theorem charAnn_eq_top_iff {φ : AddChar (Plane 𝔡) ℂ} : charAnn φ = ⊤ ↔ φ = 1 := by
  constructor
  · intro h
    ext v
    have := (mem_charAnn.1 (h ▸ Submodule.mem_top : (1 : ℤ√2) ∈ charAnn φ)) v
    rwa [one_smul] at this
  · rintro rfl
    exact eq_top_iff.2 fun x _ v => one_apply _

theorem charAnn_comp_planeRed (h : 𝔡 ≤ 𝔣) (φ : AddChar (Plane 𝔣) ℂ) :
    charAnn (φ.compAddMonoidHom (planeRed h)) = charAnn φ := by
  ext x
  rw [mem_charAnn, mem_charAnn]
  constructor
  · intro hx w
    obtain ⟨v, rfl⟩ := planeRed_surjective h w
    rw [← planeRed_smul]
    exact hx v
  · intro hx v
    rw [AddChar.compAddMonoidHom_apply, planeRed_smul]
    exact hx _

/-- A character is the pullback of a character of the plane modulo its annihilator, and that
character has the same annihilator. -/
theorem exists_eq_comp_planeRed {φ : AddChar (Plane 𝔡) ℂ} (h𝔣 : charAnn φ = 𝔣) (h : 𝔡 ≤ 𝔣) :
    ∃ φ' : AddChar (Plane 𝔣) ℂ, charAnn φ' = 𝔣 ∧ φ = φ'.compAddMonoidHom (planeRed h) := by
  subst h𝔣
  have hker : ∀ v, planeRed h v = 0 → φ v = 1 := by
    intro v hv
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective v.1
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective v.2
    have ha' : a ∈ charAnn φ := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.factor_mk h, ha]
      exact congrArg Prod.fst hv
    have hb' : b ∈ charAnn φ := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.factor_mk h, hb]
      exact congrArg Prod.snd hv
    have hv' : v = a • (1, 0) + b • (0, 1) := by
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero, ← ha,
          ← map_one (Ideal.Quotient.mk 𝔡), smul_mk, mul_one]
      · simp only [Prod.snd_add, Prod.smul_snd, smul_zero, zero_add, ← hb,
          ← map_one (Ideal.Quotient.mk 𝔡), smul_mk, mul_one]
    rw [hv', AddChar.map_add_eq_mul, ha' _, hb' _, one_mul]
  refine ⟨AddChar.descend (planeRed h) (planeRed_surjective h) φ hker, ?_,
    (AddChar.compAddMonoidHom_descend _ _ _ _).symm⟩
  conv_rhs => rw [← AddChar.compAddMonoidHom_descend (planeRed h) (planeRed_surjective h) φ hker]
  exact (charAnn_comp_planeRed h _).symm

/-! ### Conic sums -/

/-- The conic sum `S_𝔡(φ) = ∑_{v ∈ C_c(𝔡)} φ v`. -/
noncomputable def conicSum (𝔡 : Ideal (ℤ√2)) (c : ℤ√2) (φ : AddChar (Plane 𝔡) ℂ) : ℂ :=
  ∑ᶠ v ∈ conicSet 𝔡 c, φ v

theorem conicSum_eq_sum [Fintype (Plane 𝔡)] [DecidablePred (· ∈ conicSet 𝔡 c)]
    (φ : AddChar (Plane 𝔡) ℂ) :
    conicSum 𝔡 c φ = ∑ v ∈ univ.filter (· ∈ conicSet 𝔡 c), φ v :=
  finsum_mem_eq_sum_of_inter_support_eq _ (by ext; simp)

theorem conicCard_eq_card [Fintype (Plane 𝔡)] [DecidablePred (· ∈ conicSet 𝔡 c)] :
    conicCard 𝔡 c = (univ.filter (· ∈ conicSet 𝔡 c)).card := by
  rw [conicCard, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem fiberCard_eq_card [Fintype (Plane 𝔡)] [DecidablePred (· ∈ conicSet 𝔡 c)]
    [DecidableEq (Plane 𝔣)] (h : 𝔡 ≤ 𝔣) (w : Plane 𝔣) :
    fiberCard h c w = ((univ.filter (· ∈ conicSet 𝔡 c)).filter fun v => planeRed h v = w).card := by
  rw [fiberCard, Nat.card_eq_fintype_card, Fintype.card_subtype, filter_filter]

theorem norm_conicSum_le_conicCard (h𝔡 : 𝔡 ≠ ⊥) (φ : AddChar (Plane 𝔡) ℂ) :
    ‖conicSum 𝔡 c φ‖ ≤ conicCard 𝔡 c := by
  have := finite_quotient h𝔡
  let := Fintype.ofFinite (ℤ√2 ⧸ 𝔡)
  classical
  rw [conicSum_eq_sum, conicCard_eq_card]
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  simp [AddChar.norm_apply]

/-- **Reduction to primitive characters**: the conic sum of a pullback from `𝔣 ⊇ 𝔡` is
`ρ_c(𝔡) / ρ_c(𝔣)` times the conic sum modulo `𝔣`. -/
theorem conicSum_comp_planeRed (h𝔡 : 𝔡 ≠ ⊥) (hodd : absNorm 𝔡 % 2 = 1)
    (hc : 𝔡 ⊔ span {c} = ⊤) (h : 𝔡 ≤ 𝔣) (φ : AddChar (Plane 𝔣) ℂ) :
    conicSum 𝔡 c (φ.compAddMonoidHom (planeRed h)) =
      (conicCard 𝔡 c / conicCard 𝔣 c : ℂ) * conicSum 𝔣 c φ := by
  have h𝔣 : 𝔣 ≠ ⊥ := fun h0 => h𝔡 (le_bot_iff.1 (h0 ▸ h))
  obtain ⟨n, hn⟩ := exists_fiberCard_eq h𝔡 hodd hc h
  have hcard := conicCard_eq_mul h𝔡 h hn
  have hpos := conicCard_pos h𝔣 (odd_of_le h hodd) (coprime_of_le h hc)
  have := finite_quotient h𝔡
  have := finite_quotient h𝔣
  let := Fintype.ofFinite (ℤ√2 ⧸ 𝔡)
  let := Fintype.ofFinite (ℤ√2 ⧸ 𝔣)
  classical
  have hratio : (conicCard 𝔡 c / conicCard 𝔣 c : ℂ) = n := by
    rw [hcard, Nat.cast_mul, mul_div_assoc, div_self (Nat.cast_ne_zero.2 hpos.ne'), mul_one]
  rw [hratio, conicSum_eq_sum, conicSum_eq_sum, mul_sum]
  simp only [AddChar.compAddMonoidHom_apply]
  rw [← sum_fiberwise_of_maps_to' (t := univ.filter (· ∈ conicSet 𝔣 c)) (fun v hv => by
    rw [mem_filter] at hv ⊢
    exact ⟨mem_univ _, planeRed_mem_conicSet h hv.2⟩)]
  refine sum_congr rfl fun w hw => ?_
  rw [sum_const, ← fiberCard_eq_card h w, hn w (mem_filter.1 hw).2, nsmul_eq_mul]

/-! ### The Chinese remainder theorem for conic sums -/

section CRT

/-- The section `x ↦ (x, 0)` of `ℤ[√2]/𝔞𝔟 → ℤ[√2]/𝔞` given by the Chinese remainder theorem. -/
noncomputable def crtInl (hcop : 𝔞 ⊔ 𝔟 = ⊤) : ℤ√2 ⧸ 𝔞 →+ ℤ√2 ⧸ 𝔞 * 𝔟 :=
  (Ideal.quotientMulEquivQuotientProd 𝔞 𝔟
    (isCoprime_iff_sup_eq.2 hcop)).symm.toAddEquiv.toAddMonoidHom.comp (AddMonoidHom.inl _ _)

/-- The section `y ↦ (0, y)` of `ℤ[√2]/𝔞𝔟 → ℤ[√2]/𝔟` given by the Chinese remainder theorem. -/
noncomputable def crtInr (hcop : 𝔞 ⊔ 𝔟 = ⊤) : ℤ√2 ⧸ 𝔟 →+ ℤ√2 ⧸ 𝔞 * 𝔟 :=
  (Ideal.quotientMulEquivQuotientProd 𝔞 𝔟
    (isCoprime_iff_sup_eq.2 hcop)).symm.toAddEquiv.toAddMonoidHom.comp (AddMonoidHom.inr _ _)

/-- The section `Plane 𝔞 → Plane (𝔞 𝔟)` of the Chinese remainder theorem. -/
noncomputable def planeInl (hcop : 𝔞 ⊔ 𝔟 = ⊤) : Plane 𝔞 →+ Plane (𝔞 * 𝔟) :=
  (crtInl hcop).prodMap (crtInl hcop)

/-- The section `Plane 𝔟 → Plane (𝔞 𝔟)` of the Chinese remainder theorem. -/
noncomputable def planeInr (hcop : 𝔞 ⊔ 𝔟 = ⊤) : Plane 𝔟 →+ Plane (𝔞 * 𝔟) :=
  (crtInr hcop).prodMap (crtInr hcop)

/-- The component modulo `𝔞` of a character of the plane modulo `𝔞 𝔟`. -/
noncomputable def crtFst (hcop : 𝔞 ⊔ 𝔟 = ⊤) (φ : AddChar (Plane (𝔞 * 𝔟)) ℂ) : AddChar (Plane 𝔞) ℂ :=
  φ.compAddMonoidHom (planeInl hcop)

/-- The component modulo `𝔟` of a character of the plane modulo `𝔞 𝔟`. -/
noncomputable def crtSnd (hcop : 𝔞 ⊔ 𝔟 = ⊤) (φ : AddChar (Plane (𝔞 * 𝔟)) ℂ) : AddChar (Plane 𝔟) ℂ :=
  φ.compAddMonoidHom (planeInr hcop)

variable (hcop : 𝔞 ⊔ 𝔟 = ⊤)
include hcop

theorem factor_crtInl_left (x : ℤ√2 ⧸ 𝔞) :
    Ideal.Quotient.factor (Ideal.mul_le_left (I := 𝔞) (J := 𝔟)) (crtInl hcop x) = x :=
  factor_crt_symm_fst hcop _ (x, 0)

theorem factor_crtInl_right (x : ℤ√2 ⧸ 𝔞) :
    Ideal.Quotient.factor (Ideal.mul_le_right (I := 𝔞) (J := 𝔟)) (crtInl hcop x) = 0 :=
  factor_crt_symm_snd hcop _ (x, 0)

theorem factor_crtInr_left (y : ℤ√2 ⧸ 𝔟) :
    Ideal.Quotient.factor (Ideal.mul_le_left (I := 𝔞) (J := 𝔟)) (crtInr hcop y) = 0 :=
  factor_crt_symm_fst hcop _ (0, y)

theorem factor_crtInr_right (y : ℤ√2 ⧸ 𝔟) :
    Ideal.Quotient.factor (Ideal.mul_le_right (I := 𝔞) (J := 𝔟)) (crtInr hcop y) = y :=
  factor_crt_symm_snd hcop _ (0, y)

theorem crtInl_add_crtInr (z : ℤ√2 ⧸ 𝔞 * 𝔟) :
    crtInl hcop (Ideal.Quotient.factor Ideal.mul_le_left z) +
      crtInr hcop (Ideal.Quotient.factor Ideal.mul_le_right z) = z := by
  refine (eq_iff_factor_eq hcop Ideal.mul_le_left Ideal.mul_le_right).2 ⟨?_, ?_⟩
  · rw [map_add, factor_crtInl_left, factor_crtInr_left, add_zero]
  · rw [map_add, factor_crtInl_right, factor_crtInr_right, zero_add]

theorem planeRed_planeInl_left (w : Plane 𝔞) :
    planeRed (Ideal.mul_le_left (I := 𝔞) (J := 𝔟)) (planeInl hcop w) = w := by
  rw [planeRed_apply]
  exact Prod.ext (factor_crtInl_left hcop _) (factor_crtInl_left hcop _)

theorem planeRed_planeInl_right (w : Plane 𝔞) :
    planeRed (Ideal.mul_le_right (I := 𝔞) (J := 𝔟)) (planeInl hcop w) = 0 := by
  rw [planeRed_apply]
  exact Prod.ext (factor_crtInl_right hcop _) (factor_crtInl_right hcop _)

theorem planeRed_planeInr_left (w : Plane 𝔟) :
    planeRed (Ideal.mul_le_left (I := 𝔞) (J := 𝔟)) (planeInr hcop w) = 0 := by
  rw [planeRed_apply]
  exact Prod.ext (factor_crtInr_left hcop _) (factor_crtInr_left hcop _)

theorem planeRed_planeInr_right (w : Plane 𝔟) :
    planeRed (Ideal.mul_le_right (I := 𝔞) (J := 𝔟)) (planeInr hcop w) = w := by
  rw [planeRed_apply]
  exact Prod.ext (factor_crtInr_right hcop _) (factor_crtInr_right hcop _)

theorem planeInl_add_planeInr (v : Plane (𝔞 * 𝔟)) :
    planeInl hcop (planeRed Ideal.mul_le_left v) + planeInr hcop (planeRed Ideal.mul_le_right v) =
      v :=
  Prod.ext (crtInl_add_crtInr hcop v.1) (crtInl_add_crtInr hcop v.2)

theorem apply_eq_crtFst_mul_crtSnd (φ : AddChar (Plane (𝔞 * 𝔟)) ℂ) (v : Plane (𝔞 * 𝔟)) :
    φ v = crtFst hcop φ (planeRed Ideal.mul_le_left v) *
      crtSnd hcop φ (planeRed Ideal.mul_le_right v) := by
  rw [crtFst, crtSnd, AddChar.compAddMonoidHom_apply, AddChar.compAddMonoidHom_apply,
    ← AddChar.map_add_eq_mul, planeInl_add_planeInr]

/-- **Multiplicativity of conic sums** over coprime ideals. -/
theorem conicSum_mul (h0 : 𝔞 * 𝔟 ≠ ⊥) (φ : AddChar (Plane (𝔞 * 𝔟)) ℂ) :
    conicSum (𝔞 * 𝔟) c φ = conicSum 𝔞 c (crtFst hcop φ) * conicSum 𝔟 c (crtSnd hcop φ) := by
  have ha0 : 𝔞 ≠ ⊥ := left_ne_zero_of_mul h0
  have hb0 : 𝔟 ≠ ⊥ := right_ne_zero_of_mul h0
  have := finite_quotient h0
  have := finite_quotient ha0
  have := finite_quotient hb0
  let := Fintype.ofFinite (ℤ√2 ⧸ 𝔞 * 𝔟)
  let := Fintype.ofFinite (ℤ√2 ⧸ 𝔞)
  let := Fintype.ofFinite (ℤ√2 ⧸ 𝔟)
  classical
  have ha : 𝔞 * 𝔟 ≤ 𝔞 := Ideal.mul_le_left
  have hb : 𝔞 * 𝔟 ≤ 𝔟 := Ideal.mul_le_right
  rw [conicSum_eq_sum, conicSum_eq_sum, conicSum_eq_sum, sum_mul_sum, ← sum_product']
  refine sum_nbij' (fun v => (planeRed ha v, planeRed hb v))
    (fun p => planeInl hcop p.1 + planeInr hcop p.2) ?_ ?_ ?_ ?_ ?_
  · intro v hv
    have h := (mem_conicSet_mul_iff hcop ha hb).1 (mem_filter.1 hv).2
    exact mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, h.1⟩, mem_filter.2 ⟨mem_univ _, h.2⟩⟩
  · intro p hp
    obtain ⟨hp1, hp2⟩ := mem_product.1 hp
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rw [mem_conicSet_mul_iff hcop ha hb, map_add, map_add, planeRed_planeInl_left,
      planeRed_planeInr_left, planeRed_planeInl_right, planeRed_planeInr_right, add_zero,
      zero_add]
    exact ⟨(mem_filter.1 hp1).2, (mem_filter.1 hp2).2⟩
  · intro v _
    exact planeInl_add_planeInr hcop v
  · intro p _
    simp only [map_add, planeRed_planeInl_left, planeRed_planeInr_left, planeRed_planeInl_right,
      planeRed_planeInr_right, add_zero, zero_add]
  · intro v _
    exact apply_eq_crtFst_mul_crtSnd hcop φ v

theorem charAnn_crtFst {φ : AddChar (Plane (𝔞 * 𝔟)) ℂ} (hφ : charAnn φ = 𝔞 * 𝔟) :
    charAnn (crtFst hcop φ) = 𝔞 := by
  refine le_antisymm (fun x hx => ?_) (le_charAnn _)
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 (hcop ▸ Submodule.mem_top : (1 : ℤ√2) ∈ 𝔞 ⊔ 𝔟)
  have hxz : x * z ∈ charAnn φ := fun v => by
    rw [← planeInl_add_planeInr hcop ((x * z) • v), planeRed_smul Ideal.mul_le_right,
      smul_eq_zero_of_mem (Ideal.mul_mem_left _ x hz), map_zero, add_zero,
      planeRed_smul, mul_smul]
    exact hx _
  rw [← mul_one x, ← hyz, mul_add]
  exact add_mem (Ideal.mul_mem_left _ x hy) (Ideal.mul_le_left (hφ ▸ hxz))

theorem charAnn_crtSnd {φ : AddChar (Plane (𝔞 * 𝔟)) ℂ} (hφ : charAnn φ = 𝔞 * 𝔟) :
    charAnn (crtSnd hcop φ) = 𝔟 := by
  refine le_antisymm (fun x hx => ?_) (le_charAnn _)
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 (hcop ▸ Submodule.mem_top : (1 : ℤ√2) ∈ 𝔞 ⊔ 𝔟)
  have hxy : x * y ∈ charAnn φ := fun v => by
    rw [← planeInl_add_planeInr hcop ((x * y) • v), planeRed_smul Ideal.mul_le_left,
      smul_eq_zero_of_mem (Ideal.mul_mem_left _ x hy), map_zero, zero_add,
      planeRed_smul, mul_smul]
    exact hx _
  rw [← mul_one x, ← hyz, mul_add]
  exact add_mem (Ideal.mul_le_right (hφ ▸ hxy)) (Ideal.mul_mem_left _ x hz)

end CRT

/-! ### The bound for primitive characters -/

section Bound

open Classical in
/-- `σ'(𝔣) = ∑_{𝔢² ∣ 𝔣} N𝔢`. -/
noncomputable def sqDivisorSum (𝔣 : Ideal (ℤ√2)) : ℕ :=
  ∑ 𝔢 ∈ (divisors 𝔣).filter (fun 𝔢 => 𝔢 ^ 2 ∣ 𝔣), absNorm 𝔢

/-- The bound `τ(𝔣) σ'(𝔣) N𝔣^{3/4}` for the conic sums of primitive characters modulo `𝔣`. -/
noncomputable def conicBound (𝔣 : Ideal (ℤ√2)) : ℝ :=
  (divisors 𝔣).card * sqDivisorSum 𝔣 * (absNorm 𝔣 : ℝ) ^ (3 / 4 : ℝ)

theorem conicBound_nonneg (𝔣 : Ideal (ℤ√2)) : 0 ≤ conicBound 𝔣 := by
  unfold conicBound
  positivity

theorem conicBound_pow_four (𝔣 : Ideal (ℤ√2)) :
    conicBound 𝔣 ^ 4 =
      (((divisors 𝔣).card * sqDivisorSum 𝔣 : ℕ) : ℝ) ^ 4 * (absNorm 𝔣 : ℝ) ^ 3 := by
  rw [conicBound, mul_pow, ← Real.rpow_natCast ((absNorm 𝔣 : ℝ) ^ (3 / 4 : ℝ)) 4,
    ← Real.rpow_mul (Nat.cast_nonneg _)]
  push_cast
  norm_num

theorem card_divisors_mul (h : 𝔞 ⊔ 𝔟 = ⊤) (ha : 𝔞 ≠ ⊥) (hb : 𝔟 ≠ ⊥) :
    (divisors (𝔞 * 𝔟)).card = (divisors 𝔞).card * (divisors 𝔟).card := by
  simp only [card_eq_sum_ones]
  rw [sum_divisors_mul h ha hb, sum_mul_sum]
  simp

theorem card_divisors_prime_pow (hp : 𝔭.IsPrime) (hp0 : 𝔭 ≠ ⊥) (e : ℕ) :
    (divisors (𝔭 ^ e)).card = e + 1 := by
  rw [card_eq_sum_ones, sum_divisors_prime_pow hp hp0, sum_const, card_range, smul_eq_mul,
    mul_one]

theorem sqDivisorSum_mul (h : 𝔞 ⊔ 𝔟 = ⊤) (ha : 𝔞 ≠ ⊥) (hb : 𝔟 ≠ ⊥) :
    sqDivisorSum (𝔞 * 𝔟) = sqDivisorSum 𝔞 * sqDivisorSum 𝔟 := by
  classical
  simp only [sqDivisorSum, sum_filter]
  rw [sum_divisors_mul h ha hb, sum_mul_sum]
  refine sum_congr rfl fun 𝔢₁ h₁ => sum_congr rfl fun 𝔢₂ h₂ => ?_
  rw [mem_divisors_of_ne_bot ha] at h₁
  rw [mem_divisors_of_ne_bot hb] at h₂
  have hiff : (𝔢₁ * 𝔢₂) ^ 2 ∣ 𝔞 * 𝔟 ↔ 𝔢₁ ^ 2 ∣ 𝔞 ∧ 𝔢₂ ^ 2 ∣ 𝔟 := by
    constructor
    · intro hd
      have h₁' : 𝔞 ⊔ 𝔟 ≤ 𝔢₁ ⊔ 𝔟 := sup_le ((Ideal.le_of_dvd h₁).trans le_sup_left) le_sup_right
      have h₂' : 𝔞 ⊔ 𝔟 ≤ 𝔢₂ ⊔ 𝔞 := sup_le le_sup_right ((Ideal.le_of_dvd h₂).trans le_sup_left)
      have hc₁ : IsCoprime (𝔢₁ ^ 2) 𝔟 :=
        (isCoprime_iff_sup_eq.2 (top_le_iff.1 (h ▸ h₁'))).pow_left
      have hc₂ : IsCoprime (𝔢₂ ^ 2) 𝔞 :=
        (isCoprime_iff_sup_eq.2 (top_le_iff.1 (h ▸ h₂'))).pow_left
      exact ⟨hc₁.dvd_of_dvd_mul_right ((pow_dvd_pow_of_dvd (dvd_mul_right _ _) 2).trans hd),
        hc₂.dvd_of_dvd_mul_left ((pow_dvd_pow_of_dvd (dvd_mul_left _ _) 2).trans hd)⟩
    · rintro ⟨hd₁, hd₂⟩
      rw [mul_pow]
      exact mul_dvd_mul hd₁ hd₂
  by_cases hx : 𝔢₁ ^ 2 ∣ 𝔞 <;> by_cases hy : 𝔢₂ ^ 2 ∣ 𝔟 <;> simp [hiff, hx, hy]

theorem pow_le_sqDivisorSum (hp : 𝔭.IsPrime) (hp0 : 𝔭 ≠ ⊥) (e : ℕ) :
    absNorm 𝔭 ^ (e / 2) ≤ sqDivisorSum (𝔭 ^ e) := by
  classical
  rw [sqDivisorSum, sum_filter, sum_divisors_prime_pow hp hp0]
  have hd : (𝔭 ^ (e / 2)) ^ 2 ∣ 𝔭 ^ e := by
    rw [← pow_mul]
    exact pow_dvd_pow _ (by omega)
  refine le_trans (le_of_eq ?_) (single_le_sum (f := fun j => if (𝔭 ^ j) ^ 2 ∣ 𝔭 ^ e then
    absNorm (𝔭 ^ j) else 0) (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega : e / 2 < e + 1)))
  simp only [hd, ↓reduceIte, map_pow]

theorem conicBound_top : conicBound ⊤ = 1 := by
  classical
  have h1 : sqDivisorSum ⊤ = 1 := by
    rw [sqDivisorSum, divisors_top, filter_singleton, ite_eq_left (by rw [top_pow]),
      sum_singleton, absNorm_top]
  rw [conicBound, divisors_top, card_singleton, h1, absNorm_top]
  norm_num

theorem conicBound_mul (h : 𝔞 ⊔ 𝔟 = ⊤) (ha : 𝔞 ≠ ⊥) (hb : 𝔟 ≠ ⊥) :
    conicBound (𝔞 * 𝔟) = conicBound 𝔞 * conicBound 𝔟 := by
  rw [conicBound, conicBound, conicBound, card_divisors_mul h ha hb, sqDivisorSum_mul h ha hb,
    map_mul]
  push_cast
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  ring

/-- At a prime of odd norm `q` not dividing `c`, a nontrivial character has
`|S_𝔭(φ)|⁴ ≤ 3 q² (q + 1)`. -/
theorem norm_conicSum_pow_four_le_of_prime (hp : 𝔭.IsPrime) (hp0 : 𝔭 ≠ ⊥)
    (hodd : absNorm 𝔭 % 2 = 1) (hc : c ∉ 𝔭) {φ : AddChar (Plane 𝔭) ℂ} (hφ : φ ≠ 1) :
    ‖conicSum 𝔭 c φ‖ ^ 4 ≤ 3 * (absNorm 𝔭 : ℝ) ^ 2 * (absNorm 𝔭 + 1) := by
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
  have hT : univ.filter (· ∈ conicSet 𝔭 c) = univ.filter fun v : Plane 𝔭 =>
      pnorm (Ideal.Quotient.mk 𝔭 sqrtd) v = Ideal.Quotient.mk 𝔭 c :=
    Finset.ext fun v => by simp only [mem_filter, mem_univ, true_and]; rfl
  rw [conicSum_eq_sum, ← hq, hT]
  exact norm_sum_pnorm_pow_four_le h2F hsF hcF hφ

/-- **Conic sums of primitive characters**: for `𝔣` of odd norm coprime to `c` and a character
`φ` modulo `𝔣` with annihilator `𝔣`, `|S_𝔣(φ)| ≤ τ(𝔣) σ'(𝔣) N𝔣^{3/4}`. -/
theorem norm_conicSum_le (h𝔣 : 𝔣 ≠ ⊥) (hodd : absNorm 𝔣 % 2 = 1) (hc : 𝔣 ⊔ span {c} = ⊤)
    {φ : AddChar (Plane 𝔣) ℂ} (hφ : charAnn φ = 𝔣) : ‖conicSum 𝔣 c φ‖ ≤ conicBound 𝔣 := by
  refine Ideal.induction_on_coprime (P := fun 𝔣 => absNorm 𝔣 % 2 = 1 → 𝔣 ⊔ span {c} = ⊤ →
    ∀ φ : AddChar (Plane 𝔣) ℂ, charAnn φ = 𝔣 → ‖conicSum 𝔣 c φ‖ ≤ conicBound 𝔣)
    ?_ ?_ ?_ 𝔣 h𝔣 hodd hc φ hφ
  · intro _ _ φ _
    refine (norm_conicSum_le_conicCard top_ne_bot φ).trans (le_of_eq ?_)
    rw [conicCard_top, conicBound_top, Nat.cast_one]
  · intro 𝔭 e hp hp0 hodd hc
    rcases e with _ | _ | k
    · rw [pow_zero, one_eq_top]
      intro φ _
      refine (norm_conicSum_le_conicCard top_ne_bot φ).trans (le_of_eq ?_)
      rw [conicCard_top, conicBound_top, Nat.cast_one]
    · rw [zero_add, pow_one] at hodd hc ⊢
      intro φ hφ
      have hφ1 : φ ≠ 1 := fun h1 => hp.ne_top (hφ ▸ charAnn_eq_top_iff.2 h1)
      have hc' := notMem_of_coprime hc le_rfl hp.ne_top
      have h4 := norm_conicSum_pow_four_le_of_prime hp hp0 hodd hc' hφ1
      refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (conicBound_nonneg _) (h4.trans ?_)
      have hτ : (divisors 𝔭).card = 2 := by simpa using card_divisors_prime_pow hp hp0 1
      rw [conicBound_pow_four, hτ]
      have hσ : 1 ≤ sqDivisorSum 𝔭 := by simpa using pow_le_sqDivisorSum hp hp0 1
      have hσ' : (1 : ℝ) ≤ sqDivisorSum 𝔭 := by exact_mod_cast hσ
      have hq : (1 : ℝ) ≤ absNorm 𝔭 := by exact_mod_cast absNorm_pos hp0
      have h16 : (2 : ℝ) ^ 4 ≤ (2 * sqDivisorSum 𝔭) ^ 4 :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 4
      push_cast
      calc 3 * (absNorm 𝔭 : ℝ) ^ 2 * (absNorm 𝔭 + 1) ≤ 2 ^ 4 * (absNorm 𝔭 : ℝ) ^ 3 := by
            nlinarith [pow_pos (by linarith : (0 : ℝ) < absNorm 𝔭) 2]
        _ ≤ (2 * sqDivisorSum 𝔭) ^ 4 * (absNorm 𝔭 : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_right h16 (by positivity)
    · intro φ _
      have hle : 𝔭 ^ (k + 1 + 1) ≤ 𝔭 := Ideal.pow_le_self (by omega)
      have hc' := notMem_of_coprime hc hle hp.ne_top
      have hodd' := odd_of_le hle hodd
      have hρ := conicCard_prime hp hp0 hodd' hc'
      have hρ' : conicCard 𝔭 c ≤ absNorm 𝔭 + 1 := by
        rcases chi_mem 𝔭 with h0 | h0 | h0 <;> rw [h0] at hρ <;> omega
      have hcard : conicCard (𝔭 ^ (k + 1 + 1)) c ≤ 2 * absNorm 𝔭 ^ (k + 1 + 1) := by
        rw [conicCard_prime_pow hp hp0 hodd' hc' (k + 1)]
        have := absNorm_pos hp0
        calc absNorm 𝔭 ^ (k + 1) * conicCard 𝔭 c ≤ absNorm 𝔭 ^ (k + 1) * (2 * absNorm 𝔭) :=
              Nat.mul_le_mul_left _ (by omega)
          _ = 2 * absNorm 𝔭 ^ (k + 1 + 1) := by ring
      have hS : ‖conicSum (𝔭 ^ (k + 1 + 1)) c φ‖ ≤ 2 * (absNorm 𝔭 : ℝ) ^ (k + 1 + 1) := by
        refine (norm_conicSum_le_conicCard (pow_ne_zero _ hp0) φ).trans ?_
        exact_mod_cast hcard
      refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (conicBound_nonneg _)
        ((pow_le_pow_left₀ (norm_nonneg _) hS 4).trans ?_)
      rw [conicBound_pow_four, card_divisors_prime_pow hp hp0, map_pow]
      set e := k + 1 + 1 with he
      have hσ := pow_le_sqDivisorSum hp hp0 e
      have hq := absNorm_pos hp0
      have key : 2 ^ 4 * (absNorm 𝔭 ^ e) ^ 4 ≤
          ((e + 1) * sqDivisorSum (𝔭 ^ e)) ^ 4 * (absNorm 𝔭 ^ e) ^ 3 := by
        have h16 : 2 ^ 4 ≤ (e + 1) ^ 4 := Nat.pow_le_pow_left (by omega) 4
        have hpow : absNorm 𝔭 ^ e ≤ sqDivisorSum (𝔭 ^ e) ^ 4 :=
          (Nat.pow_le_pow_right hq (by omega : e ≤ e / 2 * 4)).trans
            (by rw [pow_mul]; exact Nat.pow_le_pow_left hσ 4)
        calc 2 ^ 4 * (absNorm 𝔭 ^ e) ^ 4 = 2 ^ 4 * absNorm 𝔭 ^ e * (absNorm 𝔭 ^ e) ^ 3 := by
              ring
          _ ≤ (e + 1) ^ 4 * sqDivisorSum (𝔭 ^ e) ^ 4 * (absNorm 𝔭 ^ e) ^ 3 := by gcongr
          _ = _ := by ring
      rw [mul_pow]
      exact_mod_cast key
  · intro 𝔞 𝔟 hab ha0 hb0 ha hb hodd hc φ hφ
    have h𝔞 : 𝔞 * 𝔟 ≤ 𝔞 := Ideal.mul_le_left
    have h𝔟 : 𝔞 * 𝔟 ≤ 𝔟 := Ideal.mul_le_right
    rw [conicSum_mul hab (mul_ne_zero ha0 hb0), _root_.norm_mul, conicBound_mul hab ha0 hb0]
    exact mul_le_mul (ha (odd_of_le h𝔞 hodd) (coprime_of_le h𝔞 hc) _ (charAnn_crtFst hab hφ))
      (hb (odd_of_le h𝔟 hodd) (coprime_of_le h𝔟 hc) _ (charAnn_crtSnd hab hφ))
      (norm_nonneg _) (conicBound_nonneg _)

end Bound

/-! ### Counting points on the conic -/

section Count

/-- `∑_{φ ≠ 1} |∑_{y ∈ B} φ (P y)|` over the nontrivial characters `φ` of the plane modulo `𝔣`:
the exponential sums of the family `P` reduced modulo `𝔣`. -/
noncomputable def boxCharSum (𝔣 : Ideal (ℤ√2)) {α : Type*} (B : Finset α)
    (P : α → ℤ√2 × ℤ√2) : ℝ :=
  ∑ᶠ φ ∈ {φ : AddChar (Plane 𝔣) ℂ | φ ≠ 1}, ‖∑ y ∈ B, φ (planeMk 𝔣 (P y))‖

theorem boxCharSum_eq_sum [Finite (Plane 𝔣)] {α : Type*} (B : Finset α)
    (P : α → ℤ√2 × ℤ√2) :
    boxCharSum 𝔣 B P = ∑ φ ∈ univ.filter fun φ : AddChar (Plane 𝔣) ℂ => φ ≠ 1,
      ‖∑ y ∈ B, φ (planeMk 𝔣 (P y))‖ := by
  classical
  exact finsum_mem_eq_sum_of_inter_support_eq _ (by ext; simp)

theorem boxCharSum_nonneg (𝔣 : Ideal (ℤ√2)) {α : Type*} (B : Finset α)
    (P : α → ℤ√2 × ℤ√2) : 0 ≤ boxCharSum 𝔣 B P :=
  finsum_nonneg fun _ => finsum_nonneg fun _ => norm_nonneg _

/-- **Counting points on the conic.** For `𝔡` of odd norm coprime to `c`, the number of members
of a finite family `P` lying on the conic `x² + √2 x y + y² ≡ c (mod 𝔡)` is
`|B| ρ_c(𝔡) / N𝔡²` up to `N𝔡⁻² ∑_{𝔣 ∣ 𝔡, 𝔣 ≠ 1} (ρ_c(𝔡) / ρ_c(𝔣)) τ(𝔣) σ'(𝔣) N𝔣^{3/4} E_𝔣`,
where `E_𝔣` is the sum of the absolute values of the nontrivial exponential sums of `P` modulo
`𝔣` (`boxCharSum`). -/
theorem abs_card_filter_conic_sub_le (h𝔡 : 𝔡 ≠ ⊥) (hodd : absNorm 𝔡 % 2 = 1)
    (hc : 𝔡 ⊔ span {c} = ⊤) {α : Type*} (B : Finset α) (P : α → ℤ√2 × ℤ√2)
    [DecidablePred fun y => planeMk 𝔡 (P y) ∈ conicSet 𝔡 c] :
    |((B.filter fun y => planeMk 𝔡 (P y) ∈ conicSet 𝔡 c).card : ℝ) -
        B.card * conicCard 𝔡 c / absNorm 𝔡 ^ 2| ≤
      (∑ 𝔣 ∈ (divisors 𝔡).erase ⊤,
        (conicCard 𝔡 c / conicCard 𝔣 c : ℝ) * conicBound 𝔣 * boxCharSum 𝔣 B P) /
        absNorm 𝔡 ^ 2 := by
  have := finite_quotient h𝔡
  let := Fintype.ofFinite (ℤ√2 ⧸ 𝔡)
  classical
  have hG : (Fintype.card (Plane 𝔡) : ℝ) = absNorm 𝔡 ^ 2 := by
    rw [← Nat.card_eq_fintype_card, natCard_plane]
    push_cast
    rfl
  have hcount := AddChar.abs_card_filter_sub_le (fun y => planeMk 𝔡 (P y)) B
    (univ.filter (· ∈ conicSet 𝔡 c))
  have hfilter : (B.filter fun y => planeMk 𝔡 (P y) ∈ univ.filter (· ∈ conicSet 𝔡 c)) =
      B.filter fun y => planeMk 𝔡 (P y) ∈ conicSet 𝔡 c :=
    filter_congr fun y _ => by rw [mem_filter, and_iff_right (mem_univ _)]
  rw [hfilter, ← conicCard_eq_card, hG] at hcount
  refine hcount.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  simp_rw [← conicSum_eq_sum]
  -- group the characters by their annihilators
  rw [← sum_fiberwise_of_maps_to (g := charAnn) (t := (divisors 𝔡).erase ⊤) fun φ hφ => by
    refine mem_erase.2 ⟨fun h => (mem_filter.1 hφ).2 (charAnn_eq_top_iff.1 h), ?_⟩
    exact (mem_divisors_of_ne_bot h𝔡).2 (Ideal.dvd_iff_le.2 (le_charAnn φ))]
  refine sum_le_sum fun 𝔣 h𝔣 => ?_
  obtain ⟨hne, hdiv⟩ := mem_erase.1 h𝔣
  have hle : 𝔡 ≤ 𝔣 := Ideal.le_of_dvd ((mem_divisors_of_ne_bot h𝔡).1 hdiv)
  have h𝔣0 : 𝔣 ≠ ⊥ := fun h0 => h𝔡 (le_bot_iff.1 (h0 ▸ hle))
  have := finite_quotient h𝔣0
  let := Fintype.ofFinite (ℤ√2 ⧸ 𝔣)
  have hK : (0 : ℝ) ≤ conicCard 𝔡 c / conicCard 𝔣 c := by positivity
  -- the conic sum of each character with annihilator `𝔣`
  have hterm : ∀ φ ∈ (univ.filter fun φ : AddChar (Plane 𝔡) ℂ => φ ≠ 1).filter
      (fun φ => charAnn φ = 𝔣), ‖conicSum 𝔡 c φ‖ * ‖∑ y ∈ B, φ (planeMk 𝔡 (P y))‖ ≤
        (conicCard 𝔡 c / conicCard 𝔣 c : ℝ) * conicBound 𝔣 *
          ‖∑ y ∈ B, φ (planeMk 𝔡 (P y))‖ := by
    intro φ hφ
    obtain ⟨φ', hφ', rfl⟩ := exists_eq_comp_planeRed (mem_filter.1 hφ).2 hle
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [conicSum_comp_planeRed h𝔡 hodd hc hle, _root_.norm_mul, norm_div, Complex.norm_natCast,
      Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (norm_conicSum_le h𝔣0 (odd_of_le hle hodd)
      (coprime_of_le hle hc) hφ') hK
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hK (conicBound_nonneg _))
  -- each character with annihilator `𝔣` is a pullback of a nontrivial character modulo `𝔣`
  have hsub : (univ.filter fun φ : AddChar (Plane 𝔡) ℂ => φ ≠ 1).filter
      (fun φ => charAnn φ = 𝔣) ⊆ (univ.filter fun φ : AddChar (Plane 𝔣) ℂ => φ ≠ 1).image
        fun φ' => φ'.compAddMonoidHom (planeRed hle) := by
    intro φ hφ
    obtain ⟨φ', hφ', rfl⟩ := exists_eq_comp_planeRed (mem_filter.1 hφ).2 hle
    refine mem_image.2 ⟨φ', mem_filter.2 ⟨mem_univ _, fun h1 => hne ?_⟩, rfl⟩
    rw [← hφ', charAnn_eq_top_iff]
    exact h1
  refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _).trans (le_of_eq ?_)
  rw [sum_image fun φ₁ _ φ₂ _ h =>
    AddChar.compAddMonoidHom_injective_left _ (planeRed_surjective hle) h, boxCharSum_eq_sum]
  refine sum_congr rfl fun φ' _ => ?_
  simp only [AddChar.compAddMonoidHom_apply, planeRed_planeMk]

end Count

end CliffordTExact.NormSum
