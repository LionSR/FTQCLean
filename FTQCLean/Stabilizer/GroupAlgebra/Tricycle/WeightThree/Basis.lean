/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.GroupAlgebra.Tricycle.OrderEight

/-!
# Two-generated abelian 2-groups and the monomial basis

A two-generated abelian 2-group is `ℤ_{2^a} × ℤ_{2^b}`; in characteristic two the monomials in
`1 + δ_{(1,0)}` and `1 + δ_{(0,1)}` form a basis of its group algebra.
-/

open Finset Matrix Module

namespace Tricycle

theorem domCongr_single {R G₁ G₂ : Type*} [CommRing R] [AddCommGroup G₁]
    [AddCommGroup G₂] (e : G₁ ≃+ G₂) (g : G₁) (c : R) :
    (AddMonoidAlgebra.domCongr R R e).toRingEquiv (AddMonoidAlgebra.single g c) =
      AddMonoidAlgebra.single (e g) c :=
  AddMonoidAlgebra.mapDomain_single

/-! ### Part 1: 2-generated finite abelian 2-group normal form -/

section TwoGenTwoGroup

private theorem nat_pow_two_dvd_of_addOrderOf {G : Type*} [AddCommGroup G] {e : ℕ}
    (hexp : ∀ g : G, (2 ^ e) • g = 0) (g : G) :
    ∃ k : ℕ, addOrderOf g = 2 ^ k := by
  have hdvd : addOrderOf g ∣ 2 ^ e := addOrderOf_dvd_of_nsmul_eq_zero (hexp g)
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd
  exact ⟨k, hk⟩

private theorem card_quotient_twoMul_le_four {H : Type*} [AddCommGroup H] [Finite H]
    {s t : H} (hgen : ∀ h : H, ∃ n₁ n₂ : ℕ, h = n₁ • s + n₂ • t) :
    let twoH : AddSubgroup H := (AddMonoidHom.mk' (fun h : H => (2 : ℕ) • h)
      (fun x y => nsmul_add x y 2)).range
    Nat.card (H ⧸ twoH) ≤ 4 := by
  classical
  have := Fintype.ofFinite H
  intro twoH
  let f : ZMod 2 × ZMod 2 → H ⧸ twoH := fun p =>
    QuotientAddGroup.mk (p.1.val • s + p.2.val • t)
  have hsurj : Function.Surjective f := by
    intro q
    obtain ⟨h, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨n₁, n₂, rfl⟩ := hgen h
    refine ⟨((n₁ : ZMod 2), (n₂ : ZMod 2)), ?_⟩
    dsimp only [f]
    rw [QuotientAddGroup.eq]
    have hm1 : ((n₁ : ZMod 2).val : ℕ) = n₁ % 2 := ZMod.val_natCast (n := 2) n₁
    have hm2 : ((n₂ : ZMod 2).val : ℕ) = n₂ % 2 := ZMod.val_natCast (n := 2) n₂
    rw [hm1, hm2]
    have hd1 : (n₁ % 2) • s + (2 * (n₁ / 2)) • s = n₁ • s := by
      rw [← add_nsmul, add_comm, Nat.div_add_mod]
    have hd2 : (n₂ % 2) • t + (2 * (n₂ / 2)) • t = n₂ • t := by
      rw [← add_nsmul, add_comm, Nat.div_add_mod]
    refine ⟨(n₁ / 2) • s + (n₂ / 2) • t, ?_⟩
    change (2 : ℕ) • ((n₁ / 2) • s + (n₂ / 2) • t) =
      -((n₁ % 2) • s + (n₂ % 2) • t) + (n₁ • s + n₂ • t)
    rw [nsmul_add, ← mul_nsmul', ← mul_nsmul', ← hd1, ← hd2]
    abel
  rw [Nat.card_eq_fintype_card]
  have hle := Fintype.card_le_of_surjective f hsurj
  have h4 : Fintype.card (ZMod 2 × ZMod 2) = 4 := by decide
  omega

private theorem card_twoTorsion_eq_card_quotient_twoMul {Q : Type*} [AddCommGroup Q] [Finite Q] :
    let twoQ : AddSubgroup Q := (AddMonoidHom.mk' (fun q : Q => (2 : ℕ) • q)
      (fun x y => nsmul_add x y 2)).range
    Nat.card {q : Q // q + q = 0} = Nat.card (Q ⧸ twoQ) := by
  classical
  have := Fintype.ofFinite Q
  intro twoQ
  let φ : Q →+ Q := AddMonoidHom.mk' (fun q : Q => (2 : ℕ) • q) (fun x y => nsmul_add x y 2)
  have hker_eq : Nat.card {q : Q // q + q = 0} = Nat.card φ.ker := by
    refine Nat.card_congr
      { toFun := fun ⟨q, hq⟩ => ⟨q, by change (2 : ℕ) • q = 0; rw [two_nsmul]; exact hq⟩
        invFun := fun ⟨q, hq⟩ =>
          ⟨q, by change (2 : ℕ) • q = 0 at hq; rw [two_nsmul] at hq; exact hq⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  have hfirst := QuotientAddGroup.quotientKerEquivRange φ
  have hcard1 : Nat.card (Q ⧸ φ.ker) * Nat.card φ.ker = Nat.card Q :=
    (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker).symm
  have hcard2 : Nat.card (Q ⧸ twoQ) * Nat.card twoQ = Nat.card Q :=
    (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup twoQ).symm
  have hrange : Nat.card (Q ⧸ φ.ker) = Nat.card twoQ :=
    Nat.card_congr hfirst.toEquiv
  rw [hrange] at hcard1
  have hpos : 0 < Nat.card twoQ := by rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos
  rw [hker_eq]
  nlinarith

private theorem isAddCyclic_quotient_maxOrder {H : Type*} [AddCommGroup H] [Finite H]
    {e b : ℕ} (hexp : ∀ h : H, (2 ^ e) • h = 0)
    {s t x : H} (hgen : ∀ h : H, ∃ n₁ n₂ : ℕ, h = n₁ • s + n₂ • t)
    (hb : addOrderOf x = 2 ^ b) (hbpos : 1 ≤ b)
    (h2b : ∀ h : H, (2 ^ b) • h = 0) :
    IsAddCyclic (H ⧸ AddSubgroup.zmultiples x) := by
  classical
  have := Fintype.ofFinite H
  let X : AddSubgroup H := AddSubgroup.zmultiples x
  let twoH : AddSubgroup H := (AddMonoidHom.mk' (fun h : H => (2 : ℕ) • h)
    (fun u v => nsmul_add u v 2)).range
  let K : AddSubgroup H := X ⊔ twoH
  have hx_not_twoH : x ∉ twoH := by
    rintro ⟨z, hz⟩
    change (2 : ℕ) • z = x at hz
    have hb1 : 2 ^ b = 2 ^ (b - 1) * 2 := by
      cases b with
      | zero => omega
      | succ b' => rw [pow_succ]; rfl
    have hzero : (2 ^ (b - 1)) • x = 0 := by
      calc
        (2 ^ (b - 1)) • x = (2 ^ (b - 1)) • ((2 : ℕ) • z) := by rw [hz]
        _ = (2 ^ (b - 1) * 2) • z := by rw [← mul_nsmul']
        _ = (2 ^ b) • z := by rw [← hb1]
        _ = 0 := h2b z
    have hdvd : addOrderOf x ∣ 2 ^ (b - 1) := addOrderOf_dvd_of_nsmul_eq_zero hzero
    have hle := Nat.le_of_dvd (Nat.pow_pos (by omega)) hdvd
    rw [hb] at hle
    have hlt : 2 ^ (b - 1) < 2 ^ b := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  have htwoH_le_K : twoH ≤ K := le_sup_right
  have hxK : x ∈ K := (le_sup_left : X ≤ K) (AddSubgroup.mem_zmultiples x)
  have htwoH_lt_K : Nat.card twoH < Nat.card K := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    let f : twoH → K := fun z => ⟨z.val, htwoH_le_K z.property⟩
    have hinj : Function.Injective f := fun u v huv =>
      Subtype.ext (congrArg (Subtype.val : K → H) huv)
    have hne_mem : (⟨x, hxK⟩ : K) ∉ Finset.univ.image f := by
      rintro hm
      obtain ⟨z, _, hz⟩ := Finset.mem_image.1 hm
      have hzx : z.val = x := congrArg (Subtype.val : K → H) hz
      exact hx_not_twoH (hzx ▸ z.property)
    have hsub : Finset.univ.image f ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
      exact ⟨⟨x, hxK⟩, Finset.mem_univ _, hne_mem⟩
    have hlt := Finset.card_lt_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Finset.card_univ] at hlt
    exact hlt
  have hdvd_twoH_K : Nat.card twoH ∣ Nat.card K := AddSubgroup.card_dvd_of_le htwoH_le_K
  have h2mul : 2 * Nat.card twoH ≤ Nat.card K := by
    obtain ⟨m, hm⟩ := hdvd_twoH_K
    have hm2 : 2 ≤ m := by
      by_contra hlt2
      have : m = 0 ∨ m = 1 := by omega
      rcases this with rfl | rfl <;> omega
    nlinarith
  have hqK : Nat.card (H ⧸ K) ≤ 2 := by
    have h1 : Nat.card (H ⧸ twoH) * Nat.card twoH = Nat.card H :=
      (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup twoH).symm
    have h2 : Nat.card (H ⧸ K) * Nat.card K = Nat.card H :=
      (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup K).symm
    have hle4 := card_quotient_twoMul_le_four hgen
    have hpos : 0 < Nat.card twoH := by rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos
    nlinarith
  let Q := H ⧸ X
  let twoQ : AddSubgroup Q := (AddMonoidHom.mk' (fun q : Q => (2 : ℕ) • q)
    (fun u v => nsmul_add u v 2)).range
  let π : H →+ Q ⧸ twoQ := (QuotientAddGroup.mk' twoQ).comp (QuotientAddGroup.mk' X)
  have hK_le_ker : K ≤ π.ker := by
    rw [sup_le_iff]
    constructor
    · intro h hh
      change QuotientAddGroup.mk (QuotientAddGroup.mk h : Q) = (0 : Q ⧸ twoQ)
      have h0 : (QuotientAddGroup.mk h : Q) = 0 := (QuotientAddGroup.eq_zero_iff h).2 hh
      rw [h0]; rfl
    · rintro _ ⟨z, rfl⟩
      change QuotientAddGroup.mk (QuotientAddGroup.mk ((2 : ℕ) • z) : Q) = (0 : Q ⧸ twoQ)
      rw [QuotientAddGroup.eq_zero_iff]
      refine ⟨QuotientAddGroup.mk z, ?_⟩
      change (2 : ℕ) • (QuotientAddGroup.mk z : Q) = QuotientAddGroup.mk ((2 : ℕ) • z)
      exact (map_nsmul (QuotientAddGroup.mk' X) 2 z).symm
  let ψ : H ⧸ K →+ Q ⧸ twoQ := QuotientAddGroup.lift K π hK_le_ker
  have hψ_surj : Function.Surjective ψ := fun r => by
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective r
    obtain ⟨h, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact ⟨QuotientAddGroup.mk h, rfl⟩
  have hcard_twoQ : Nat.card (Q ⧸ twoQ) ≤ 2 := by
    rw [Nat.card_eq_fintype_card]
    have hqK' : Fintype.card (H ⧸ K) ≤ 2 := by rwa [← Nat.card_eq_fintype_card]
    exact (Fintype.card_le_of_surjective ψ hψ_surj).trans hqK'
  have hcard_tors : Fintype.card {q : Q // q + q = 0} ≤ 2 := by
    rw [← Nat.card_eq_fintype_card, card_twoTorsion_eq_card_quotient_twoMul]
    exact hcard_twoQ
  have hexpQ : ∀ q : Q, (2 ^ e) • q = 0 := fun q => by
    obtain ⟨h, rfl⟩ := QuotientAddGroup.mk_surjective q
    change (2 ^ e) • (QuotientAddGroup.mk' X h) = 0
    rw [← map_nsmul, hexp h, map_zero]
  exact isAddCyclic_of_twoPower_of_twoTorsion_le_two hexpQ hcard_tors

theorem zsmul_eq_nat_emod_nsmul {M : Type*} [AddCommGroup M] {m : ℕ} (hm : 0 < m)
    {x : M} (hx : m • x = 0) (z : ℤ) :
    (z % (m : ℤ)).toNat • x = z • x := by
  have hpos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hnn : 0 ≤ z % (m : ℤ) := Int.emod_nonneg z (ne_of_gt hpos)
  rw [← natCast_zsmul, Int.toNat_of_nonneg hnn]
  have hdiv := Int.emod_add_mul_ediv z (m : ℤ)
  have hmz : (m : ℤ) • x = 0 := by rw [natCast_zsmul]; exact hx
  calc
    (z % (m : ℤ)) • x = (z % (m : ℤ)) • x + (z / (m : ℤ)) • ((m : ℤ) • x) := by
      rw [hmz, smul_zero, add_zero]
    _ = (z % (m : ℤ) + (m : ℤ) * (z / (m : ℤ))) • x := by
      rw [← mul_zsmul, add_zsmul, mul_comm (z / _)]
    _ = z • x := by rw [hdiv]

/-- Every finite abelian 2-group generated by two elements `s, t` is isomorphic to
`ZMod (2 ^ a) × ZMod (2 ^ b)`. -/
theorem exists_addEquiv_zmod_prod_of_twoGen_twoGroup {H : Type*} [AddCommGroup H] [Finite H]
    {e : ℕ} (hexp : ∀ h : H, (2 ^ e) • h = 0)
    {s t : H} (hgen : ∀ h : H, ∃ n₁ n₂ : ℕ, h = n₁ • s + n₂ • t) :
    ∃ a b : ℕ, Nonempty (ZMod (2 ^ a) × ZMod (2 ^ b) ≃+ H) := by
  classical
  have := Fintype.ofFinite H
  have hne : (Finset.univ : Finset H).Nonempty := ⟨0, Finset.mem_univ 0⟩
  obtain ⟨x, _, hxmax⟩ := Finset.exists_max_image (Finset.univ : Finset H) addOrderOf hne
  obtain ⟨b, hb⟩ := nat_pow_two_dvd_of_addOrderOf hexp x
  by_cases hb0 : b = 0
  · refine ⟨0, 0, ⟨?_⟩⟩
    have hsub : ∀ h : H, h = 0 := fun h => by
      have hle : addOrderOf h ≤ 1 := by
        have := hxmax h (Finset.mem_univ h)
        rw [hb, hb0, pow_zero] at this
        exact this
      have hpos : 0 < addOrderOf h := addOrderOf_pos_iff.2 (isOfFinAddOrder_of_finite h)
      have h1 : addOrderOf h = 1 := by omega
      simpa [h1] using addOrderOf_nsmul_eq_zero h
    exact
      { toFun := fun _ => 0
        invFun := fun _ => (0, 0)
        left_inv := fun ⟨p, q⟩ => by
          have h1 : 2 ^ b = 1 := by rw [hb0]; rfl
          have hp : p = 0 := (ZMod.val_eq_zero p).1 (by have := p.val_lt; omega)
          have hq : q = 0 := (ZMod.val_eq_zero q).1 (by have := q.val_lt; omega)
          rw [hp, hq]
        right_inv := fun h => (hsub h).symm
        map_add' := fun _ _ => by simp }
  · have h2b_all : ∀ h : H, (2 ^ b) • h = 0 := fun h => by
      obtain ⟨k, hk⟩ := nat_pow_two_dvd_of_addOrderOf hexp h
      have hle : 2 ^ k ≤ 2 ^ b := by
        have := hxmax h (Finset.mem_univ h)
        rw [hb, hk] at this
        exact this
      have hkb : k ≤ b := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).1 hle
      have hdvd : addOrderOf h ∣ 2 ^ b := by rw [hk]; exact Nat.pow_dvd_pow 2 hkb
      exact addOrderOf_dvd_iff_nsmul_eq_zero.1 hdvd
    let X : AddSubgroup H := AddSubgroup.zmultiples x
    let Q := H ⧸ X
    have hcycQ : IsAddCyclic Q :=
      isAddCyclic_quotient_maxOrder hexp hgen hb (by omega) h2b_all
    obtain ⟨q₀, hq₀⟩ := hcycQ.exists_generator
    obtain ⟨y₀, hy₀⟩ := QuotientAddGroup.mk_surjective q₀
    have hexpQ : ∀ q : Q, (2 ^ b) • q = 0 := fun q => by
      obtain ⟨h, rfl⟩ := QuotientAddGroup.mk_surjective q
      change (2 ^ b) • (QuotientAddGroup.mk' X h) = 0
      rw [← map_nsmul, h2b_all h, map_zero]
    obtain ⟨a, ha⟩ := nat_pow_two_dvd_of_addOrderOf hexpQ q₀
    have hab : a ≤ b := by
      have hdvd : addOrderOf q₀ ∣ 2 ^ b := addOrderOf_dvd_of_nsmul_eq_zero (hexpQ q₀)
      rw [ha] at hdvd
      exact (Nat.pow_dvd_pow_iff_le_right (by omega : 1 < 2)).1 hdvd
    have hmemX : (2 ^ a) • y₀ ∈ X := by
      rw [← QuotientAddGroup.eq_zero_iff]
      change (2 ^ a) • (QuotientAddGroup.mk' X y₀) = 0
      rw [show QuotientAddGroup.mk' X y₀ = q₀ from hy₀, ← ha]
      exact addOrderOf_nsmul_eq_zero q₀
    have h2bx : (2 ^ b) • x = 0 := h2b_all x
    obtain ⟨kint, hkint⟩ := AddSubgroup.mem_zmultiples_iff.1 hmemX
    have hk_nat : ∃ k : ℕ, (2 ^ a) • y₀ = k • x :=
      ⟨(kint % ((2 ^ b : ℕ) : ℤ)).toNat, by
        rw [zsmul_eq_nat_emod_nsmul (Nat.pow_pos (by omega)) h2bx kint, hkint]⟩
    obtain ⟨k, hk⟩ := hk_nat
    have hdvd_k : 2 ^ a ∣ k := by
      have hzero : (2 ^ (b - a) * k) • x = 0 := by
        calc
          (2 ^ (b - a) * k) • x = (2 ^ (b - a)) • (k • x) := by rw [mul_nsmul']
          _ = (2 ^ (b - a)) • ((2 ^ a) • y₀) := by rw [← hk]
          _ = (2 ^ (b - a) * 2 ^ a) • y₀ := by rw [← mul_nsmul']
          _ = (2 ^ b) • y₀ := by rw [← pow_add, Nat.sub_add_cancel hab]
          _ = 0 := h2b_all y₀
      have hdvd2b : 2 ^ b ∣ 2 ^ (b - a) * k := by
        rw [← hb]; exact addOrderOf_dvd_of_nsmul_eq_zero hzero
      have hpow : 2 ^ b = 2 ^ (b - a) * 2 ^ a := by rw [← pow_add, Nat.sub_add_cancel hab]
      rw [hpow] at hdvd2b
      exact (Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by omega))).1 hdvd2b
    obtain ⟨m, rfl⟩ := hdvd_k
    let y : H := y₀ - m • x
    have h2ay : (2 ^ a) • y = 0 := by
      dsimp only [y]
      rw [nsmul_sub, hk, ← mul_nsmul, mul_comm (2 ^ a) m, sub_self]
    have hmk_y : (QuotientAddGroup.mk y : Q) = q₀ := by
      rw [← hy₀, QuotientAddGroup.eq]
      have h1 : -y + y₀ = m • x := by dsimp only [y]; abel
      rw [h1]
      exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples x) m
    have hmod_y : ∀ n : ℕ, (n % 2 ^ a) • y = n • y := fun n => by
      have hdiv := Nat.div_add_mod n (2 ^ a)
      calc
        (n % 2 ^ a) • y = (n / 2 ^ a) • ((2 ^ a) • y) + (n % 2 ^ a) • y := by
          rw [h2ay, smul_zero, zero_add]
        _ = (2 ^ a * (n / 2 ^ a) + n % 2 ^ a) • y := by rw [← mul_nsmul, add_nsmul]
        _ = n • y := by rw [hdiv]
    have hmod_x : ∀ n : ℕ, (n % 2 ^ b) • x = n • x := fun n => by
      have hdiv := Nat.div_add_mod n (2 ^ b)
      calc
        (n % 2 ^ b) • x = (n / 2 ^ b) • ((2 ^ b) • x) + (n % 2 ^ b) • x := by
          rw [h2bx, smul_zero, zero_add]
        _ = (2 ^ b * (n / 2 ^ b) + n % 2 ^ b) • x := by rw [← mul_nsmul, add_nsmul]
        _ = n • x := by rw [hdiv]
    let : NeZero (2 ^ a) := ⟨by positivity⟩
    let : NeZero (2 ^ b) := ⟨by positivity⟩
    let φ : ZMod (2 ^ a) × ZMod (2 ^ b) →+ H :=
      { toFun := fun p => p.1.val • y + p.2.val • x
        map_zero' := by simp
        map_add' := fun p q => by
          change (p.1 + q.1).val • y + (p.2 + q.2).val • x =
            (p.1.val • y + p.2.val • x) + (q.1.val • y + q.2.val • x)
          rw [ZMod.val_add, ZMod.val_add, hmod_y, hmod_x, add_nsmul, add_nsmul]
          abel }
    have hinj : Function.Injective φ := by
      intro p q hpq
      have hdiff : φ (p - q) = 0 := by rw [map_sub, hpq, sub_self]
      suffices hpq0 : p - q = 0 from sub_eq_zero.1 hpq0
      rcases h : p - q with ⟨i, j⟩
      rw [h] at hdiff
      change i.val • y + j.val • x = 0 at hdiff
      have hi0 : i = 0 := by
        have hq0 : i.val • q₀ = 0 := by
          have := congrArg (QuotientAddGroup.mk' X) hdiff
          rw [map_add, map_nsmul, map_nsmul, map_zero] at this
          have hx0 : QuotientAddGroup.mk' X x = 0 :=
            (QuotientAddGroup.eq_zero_iff x).2 (AddSubgroup.mem_zmultiples x)
          rw [hx0, smul_zero, add_zero] at this
          simpa [hmk_y] using this
        have hdvd0 : addOrderOf q₀ ∣ i.val := addOrderOf_dvd_of_nsmul_eq_zero hq0
        have hdvd : 2 ^ a ∣ i.val := by rwa [ha] at hdvd0
        have hlt : i.val < 2 ^ a := i.val_lt
        have hiv : i.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
        exact (ZMod.val_eq_zero i).1 hiv
      rw [hi0, ZMod.val_zero, zero_nsmul, zero_add] at hdiff
      have hj0 : j = 0 := by
        have hdvd0 : addOrderOf x ∣ j.val := addOrderOf_dvd_of_nsmul_eq_zero hdiff
        have hdvd : 2 ^ b ∣ j.val := by rwa [hb] at hdvd0
        have hlt : j.val < 2 ^ b := j.val_lt
        have hjv : j.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
        exact (ZMod.val_eq_zero j).1 hjv
      rw [hi0, hj0]; rfl
    have hcardQ : Fintype.card Q = 2 ^ a := by
      have hsurj : Function.Surjective (fun k : Fin (2 ^ a) => (k : ℕ) • q₀) := fun q => by
        obtain ⟨z, rfl⟩ := hq₀ q
        have h2aq : (2 ^ a) • q₀ = 0 := by rw [← ha]; exact addOrderOf_nsmul_eq_zero q₀
        have hpos : (0 : ℤ) < ((2 ^ a : ℕ) : ℤ) := by
          exact_mod_cast Nat.pow_pos (a := 2) (n := a) (by omega)
        have hnn : 0 ≤ z % ((2 ^ a : ℕ) : ℤ) := Int.emod_nonneg z (ne_of_gt hpos)
        have hltz := Int.emod_lt_of_pos z hpos
        refine ⟨⟨(z % ((2 ^ a : ℕ) : ℤ)).toNat, by omega⟩,
          zsmul_eq_nat_emod_nsmul (Nat.pow_pos (by omega)) h2aq z⟩
      have hinjQ : Function.Injective (fun k : Fin (2 ^ a) => (k : ℕ) • q₀) :=
        fun k₁ k₂ hk => by
        dsimp only at hk
        wlog hle : k₁.val ≤ k₂.val generalizing k₁ k₂
        · exact (this k₂ k₁ hk.symm (by omega)).symm
        have hsub : (k₂.val - k₁.val) • q₀ = 0 := by
          have hadd : (k₂.val - k₁.val) • q₀ + k₁.val • q₀ = k₂.val • q₀ := by
            rw [← add_nsmul, Nat.sub_add_cancel hle]
          rw [← hk] at hadd
          exact add_right_cancel (hadd.trans (zero_add _).symm)
        have hdvd0 : addOrderOf q₀ ∣ k₂.val - k₁.val := addOrderOf_dvd_of_nsmul_eq_zero hsub
        have hdvd : 2 ^ a ∣ k₂.val - k₁.val := by rwa [ha] at hdvd0
        have hlt : k₂.val - k₁.val < 2 ^ a := by omega
        have heq : k₂.val - k₁.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
        exact Fin.ext (by omega)
      rw [← Fintype.card_fin (2 ^ a)]
      exact (Fintype.card_of_bijective ⟨hinjQ, hsurj⟩).symm
    have hcardX : Fintype.card X = 2 ^ b := by
      rw [← Nat.card_eq_fintype_card, Nat.card_zmultiples, hb]
    have hcardH : Fintype.card H = 2 ^ a * 2 ^ b := by
      rw [← hcardQ, ← hcardX, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        ← Nat.card_eq_fintype_card]
      exact AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup X
    have hbij : Function.Bijective φ :=
      (Fintype.bijective_iff_injective_and_card φ).2
        ⟨hinj, by rw [Fintype.card_prod, ZMod.card, ZMod.card, hcardH]⟩
    exact ⟨a, b, ⟨AddEquiv.ofBijective φ hbij⟩⟩

end TwoGenTwoGroup

/-! ### Part 2: 3-term 2-periodic annihilators in `K[G_2]` -/

section TwoGenPeriodicAnn

private theorem sum_pow_two_pow_charTwo {R ι : Type*} [CommRing R] (h2 : (2 : R) = 0)
    (s : Finset ι) (f : ι → R) (e : ℕ) :
    (∑ i ∈ s, f i) ^ (2 ^ e) = ∑ i ∈ s, (f i) ^ (2 ^ e) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, pow_two_pow_add_charTwo h2, ih]

private theorem pow_two_pow_eq_single_augK {K G : Type*} [CommRing K] (h2K : (2 : K) = 0)
    [AddCommGroup G] [Finite G] {e : ℕ} (hexp : ∀ g : G, (2 ^ e) • g = 0)
    (r : AddMonoidAlgebra K G) :
    r ^ (2 ^ e) = AddMonoidAlgebra.single 0 ((augHom r) ^ (2 ^ e)) := by
  have := Fintype.ofFinite G
  have h2R : (2 : AddMonoidAlgebra K G) = 0 := by
    rw [← one_add_one_eq_two, AddMonoidAlgebra.one_def, ← AddMonoidAlgebra.single_add,
      one_add_one_eq_two, h2K]
    simp
  have hr : r = ∑ g : G, AddMonoidAlgebra.single g (r.coeff g) := by
    have h := AddMonoidAlgebra.sum_coeff_single r
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)] at h
    exact h.symm
  conv_lhs => rw [hr]
  rw [sum_pow_two_pow_charTwo h2R]
  have hterm : ∀ g : G, (AddMonoidAlgebra.single g (r.coeff g)) ^ (2 ^ e) =
      AddMonoidAlgebra.single (0 : G) ((r.coeff g) ^ (2 ^ e)) := fun g => by
    rw [AddMonoidAlgebra.single_pow, hexp g]
  simp_rw [hterm]
  rw [augHom_apply, sum_pow_two_pow_charTwo h2K]
  ext x
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  by_cases hx : x = 0
  · subst hx
    simp [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  · simp [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hx]

theorem isUnit_of_augK_ne_zero {K G : Type*} [Field K] (h2K : (2 : K) = 0)
    [AddCommGroup G] [Finite G] {e : ℕ} (hexp : ∀ g : G, (2 ^ e) • g = 0)
    {r : AddMonoidAlgebra K G} (h : augHom r ≠ 0) : IsUnit r := by
  have hpow := pow_two_pow_eq_single_augK h2K hexp r
  have hcne : (augHom r) ^ (2 ^ e) ≠ 0 := pow_ne_zero _ h
  have hpos : 1 ≤ 2 ^ e := Nat.one_le_pow _ _ (by omega)
  refine isUnit_iff_exists_inv.2 ⟨((augHom r) ^ (2 ^ e))⁻¹ • r ^ (2 ^ e - 1), ?_⟩
  rw [mul_smul_comm, ← pow_succ', Nat.sub_add_cancel hpos, hpow]
  ext x
  change ((augHom r) ^ (2 ^ e))⁻¹ *
      (AddMonoidAlgebra.single (0 : G) ((augHom r) ^ (2 ^ e))).coeff x =
    (1 : AddMonoidAlgebra K G).coeff x
  rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single]
  by_cases hx : x = 0
  · subst hx
    rw [Finsupp.single_eq_same, Finsupp.single_eq_same, inv_mul_cancel₀ hcne]
  · rw [Finsupp.single_eq_of_ne hx, Finsupp.single_eq_of_ne hx, mul_zero]

private theorem pow_two_pow_eq_zero_of_augK_eq_zero {K G : Type*} [CommRing K] (h2K : (2 : K) = 0)
    [AddCommGroup G] [Finite G] {e : ℕ} (hexp : ∀ g : G, (2 ^ e) • g = 0)
    {r : AddMonoidAlgebra K G} (h : augHom r = 0) : r ^ (2 ^ e) = 0 := by
  rw [pow_two_pow_eq_single_augK h2K hexp r, h,
    zero_pow (Nat.pos_iff_ne_zero.1 (Nat.pow_pos (by omega : 0 < 2)))]
  simp

/-- The group `ℤ_{2^a} × ℤ_{2^b}`. -/
abbrev Pab (a b : ℕ) := ZMod (2 ^ a) × ZMod (2 ^ b)

/-- The element `1 + δ_{(1,0)}` of `K[ℤ_{2^a} × ℤ_{2^b}]`. -/
noncomputable def uGen (K : Type*) [CommRing K] (a b : ℕ) :
    AddMonoidAlgebra K (Pab a b) :=
  1 + AddMonoidAlgebra.single ((1 : ZMod (2 ^ a)), (0 : ZMod (2 ^ b))) (1 : K)

/-- The element `1 + δ_{(0,1)}` of `K[ℤ_{2^a} × ℤ_{2^b}]`. -/
noncomputable def vGen (K : Type*) [CommRing K] (a b : ℕ) :
    AddMonoidAlgebra K (Pab a b) :=
  1 + AddMonoidAlgebra.single ((0 : ZMod (2 ^ a)), (1 : ZMod (2 ^ b))) (1 : K)

theorem augK_uGen {K : Type*} [CommRing K] (h2K : (2 : K) = 0) (a b : ℕ) :
    augHom (uGen K a b) = 0 := by
  let : NeZero (2 ^ a) := ⟨by positivity⟩
  let : NeZero (2 ^ b) := ⟨by positivity⟩
  rw [uGen, map_add, map_one, augHom_single, one_add_one_eq_two, h2K]

theorem augK_vGen {K : Type*} [CommRing K] (h2K : (2 : K) = 0) (a b : ℕ) :
    augHom (vGen K a b) = 0 := by
  let : NeZero (2 ^ a) := ⟨by positivity⟩
  let : NeZero (2 ^ b) := ⟨by positivity⟩
  rw [vGen, map_add, map_one, augHom_single, one_add_one_eq_two, h2K]

/-- `u ^ 2 ^ a = 0` in characteristic two. -/
theorem uGen_pow_eq_zero {K : Type*} [CommRing K] (h2K : (2 : K) = 0) (a b : ℕ) :
    (uGen K a b) ^ (2 ^ a) = 0 := by
  have h2R : (2 : AddMonoidAlgebra K (Pab a b)) = 0 := by
    rw [← one_add_one_eq_two, AddMonoidAlgebra.one_def, ← AddMonoidAlgebra.single_add,
      one_add_one_eq_two, h2K]
    simp
  rw [uGen, pow_two_pow_add_charTwo h2R, one_pow, AddMonoidAlgebra.single_pow, one_pow]
  have hord : (2 ^ a) • ((1 : ZMod (2 ^ a)), (0 : ZMod (2 ^ b))) = 0 := by
    ext
    · simp [Prod.smul_mk, nsmul_eq_mul]
    · simp [Prod.smul_mk]
  rw [hord, ← AddMonoidAlgebra.one_def]
  exact add_self_of_two_eq_zero h2R 1

/-- `v ^ 2 ^ b = 0` in characteristic two. -/
theorem vGen_pow_eq_zero {K : Type*} [CommRing K] (h2K : (2 : K) = 0) (a b : ℕ) :
    (vGen K a b) ^ (2 ^ b) = 0 := by
  have h2R : (2 : AddMonoidAlgebra K (Pab a b)) = 0 := by
    rw [← one_add_one_eq_two, AddMonoidAlgebra.one_def, ← AddMonoidAlgebra.single_add,
      one_add_one_eq_two, h2K]
    simp
  rw [vGen, pow_two_pow_add_charTwo h2R, one_pow, AddMonoidAlgebra.single_pow, one_pow]
  have hord : (2 ^ b) • ((0 : ZMod (2 ^ a)), (1 : ZMod (2 ^ b))) = 0 := by
    ext
    · simp [Prod.smul_mk]
    · simp [Prod.smul_mk, nsmul_eq_mul]
  rw [hord, ← AddMonoidAlgebra.one_def]
  exact add_self_of_two_eq_zero h2R 1

/-- The linear combination of the monomials `u ^ i * v ^ j`. -/
noncomputable def uvBasisMap (K : Type*) [CommRing K] (a b : ℕ) :
    (Fin (2 ^ a) × Fin (2 ^ b) → K) →ₗ[K] AddMonoidAlgebra K (Pab a b) where
  toFun c :=
    ∑ p : Fin (2 ^ a) × Fin (2 ^ b), c p • ((uGen K a b) ^ p.1.val * (vGen K a b) ^ p.2.val)
  map_add' c₁ c₂ := by
    simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' k c := by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

/-- The monomials `u ^ i * v ^ j` form a basis in characteristic two. -/
theorem uvBasisMap_bijective {K : Type*} [Field K] (h2K : (2 : K) = 0) (a b : ℕ) :
    Function.Bijective (uvBasisMap K a b) := by
  let : NeZero (2 ^ a) := ⟨by positivity⟩
  let : NeZero (2 ^ b) := ⟨by positivity⟩
  have h2R : (2 : AddMonoidAlgebra K (Pab a b)) = 0 := by
    rw [← one_add_one_eq_two, AddMonoidAlgebra.one_def, ← AddMonoidAlgebra.single_add,
      one_add_one_eq_two, h2K]
    simp
  have hsurj : Function.Surjective (uvBasisMap K a b) := by
    have hmon : ∀ (i : Fin (2 ^ a)) (j : Fin (2 ^ b)),
        (uGen K a b) ^ i.val * (vGen K a b) ^ j.val ∈ LinearMap.range (uvBasisMap K a b) :=
      fun i j => by
        classical
        refine ⟨Pi.single (M := fun _ => K) (i, j) (1 : K), ?_⟩
        change ∑ p : Fin (2 ^ a) × Fin (2 ^ b),
          Pi.single (M := fun _ => K) (i, j) (1 : K) p •
            ((uGen K a b) ^ p.1.val * (vGen K a b) ^ p.2.val) = _
        rw [Finset.sum_eq_single (i, j)]
        · simp
        · intro p _ hp
          rw [Pi.single_eq_of_ne hp, zero_smul]
        · simp
    have hpow_u : ∀ n : ℕ, n < 2 ^ a →
        (1 + uGen K a b) ^ n = ∑ i ∈ Finset.range (n + 1),
          ((Nat.choose n i : ℕ) : K) • (uGen K a b) ^ i := fun n _ => by
      rw [add_comm 1, add_pow]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [one_pow, mul_one, mul_comm, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul K]
    have hpow_v : ∀ n : ℕ, n < 2 ^ b →
        (1 + vGen K a b) ^ n = ∑ j ∈ Finset.range (n + 1),
          ((Nat.choose n j : ℕ) : K) • (vGen K a b) ^ j := fun n _ => by
      rw [add_comm 1, add_pow]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [one_pow, mul_one, mul_comm, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul K]
    have hsingle : ∀ g : Pab a b,
        AddMonoidAlgebra.single g (1 : K) ∈ LinearMap.range (uvBasisMap K a b) := by
      rintro ⟨x, y⟩
      have hu1 : AddMonoidAlgebra.single ((1 : ZMod (2 ^ a)), (0 : ZMod (2 ^ b))) (1 : K) =
          1 + uGen K a b := by
        rw [uGen, ← add_assoc, add_self_of_two_eq_zero h2R, zero_add]
      have hv1 : AddMonoidAlgebra.single ((0 : ZMod (2 ^ a)), (1 : ZMod (2 ^ b))) (1 : K) =
          1 + vGen K a b := by
        rw [vGen, ← add_assoc, add_self_of_two_eq_zero h2R, zero_add]
      have hxy : AddMonoidAlgebra.single (x, y) (1 : K) =
          (1 + uGen K a b) ^ x.val * (1 + vGen K a b) ^ y.val := by
        rw [← hu1, ← hv1, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_pow,
          AddMonoidAlgebra.single_mul_single, one_pow, one_pow, one_mul]
        congr 1
        ext
        · simp [nsmul_eq_mul]
        · simp [nsmul_eq_mul]
      rw [hxy, hpow_u x.val x.val_lt, hpow_v y.val y.val_lt, Finset.sum_mul]
      refine Submodule.sum_mem _ fun i hi => ?_
      rw [Finset.mul_sum]
      refine Submodule.sum_mem _ fun j hj => ?_
      have hi_lt : i < 2 ^ a := by
        have := Finset.mem_range.1 hi; have := x.val_lt; omega
      have hj_lt : j < 2 ^ b := by
        have := Finset.mem_range.1 hj; have := y.val_lt; omega
      rw [smul_mul_smul_comm]
      exact Submodule.smul_mem _ _ (hmon ⟨i, hi_lt⟩ ⟨j, hj_lt⟩)
    intro r
    have hr : r = ∑ g : Pab a b, r.coeff g • AddMonoidAlgebra.single g (1 : K) := by
      have h := AddMonoidAlgebra.sum_coeff_single r
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp)] at h
      conv_lhs => rw [← h]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hr]
    exact Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _ (hsingle g)
  have hfin : Module.finrank K (Fin (2 ^ a) × Fin (2 ^ b) → K) =
      Module.finrank K (AddMonoidAlgebra K (Pab a b)) := by
    let eFun : AddMonoidAlgebra K (Pab a b) ≃ₗ[K] (Pab a b → K) :=
      { toFun := fun r g => r.coeff g
        map_add' := fun r₁ r₂ => by ext g; simp
        map_smul' := fun c r => by ext g; simp
        invFun := fun f => ∑ g : Pab a b, f g • AddMonoidAlgebra.single g (1 : K)
        left_inv := fun r => by
          have h := AddMonoidAlgebra.sum_coeff_single r
          rw [Finsupp.sum_fintype _ _ (fun _ => by simp)] at h
          conv_rhs => rw [← h]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        right_inv := fun f => by
          ext g
          change (∑ h : Pab a b, f h • AddMonoidAlgebra.single h (1 : K)).coeff g = f g
          simp [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.smul_single,
            AddMonoidAlgebra.coeff_single, Finsupp.single_apply] }
    rw [LinearEquiv.finrank_eq eFun, Module.finrank_pi, Module.finrank_pi,
      Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      ZMod.card, ZMod.card]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).2 hsurj, hsurj⟩

theorem uGen_top_mul_vGen_top_ne_zero {K : Type*} [Field K] (h2K : (2 : K) = 0)
    (a b : ℕ) :
    (uGen K a b) ^ (2 ^ a - 1) * (vGen K a b) ^ (2 ^ b - 1) ≠ 0 := by
  classical
  have hinj := (uvBasisMap_bijective h2K a b).1
  have ha1 : 2 ^ a - 1 < 2 ^ a := Nat.sub_lt (Nat.pow_pos (by omega)) (by omega)
  have hb1 : 2 ^ b - 1 < 2 ^ b := Nat.sub_lt (Nat.pow_pos (by omega)) (by omega)
  let p0 : Fin (2 ^ a) × Fin (2 ^ b) := (⟨2 ^ a - 1, ha1⟩, ⟨2 ^ b - 1, hb1⟩)
  have heq : uvBasisMap K a b (Pi.single (M := fun _ => K) p0 (1 : K)) =
      (uGen K a b) ^ (2 ^ a - 1) * (vGen K a b) ^ (2 ^ b - 1) := by
    change ∑ p : Fin (2 ^ a) × Fin (2 ^ b),
      Pi.single (M := fun _ => K) p0 (1 : K) p •
        ((uGen K a b) ^ p.1.val * (vGen K a b) ^ p.2.val) = _
    rw [Finset.sum_eq_single p0]
    · simp [p0]
    · intro p _ hp; rw [Pi.single_eq_of_ne hp, zero_smul]
    · simp
  intro h0
  rw [← heq, ← map_zero (uvBasisMap K a b)] at h0
  have hpi := hinj h0
  have h1 := congrFun hpi p0
  simp at h1

noncomputable def lin1 {K : Type*} [CommRing K] (a b : ℕ)
    (r : AddMonoidAlgebra K (Pab a b)) : K :=
  letI : NeZero (2 ^ a) := ⟨by positivity⟩
  letI : NeZero (2 ^ b) := ⟨by positivity⟩
  ∑ g : Pab a b, if g.1.val % 2 = 1 then r.coeff g else 0

theorem lin1_add {K : Type*} [CommRing K] (a b : ℕ)
    (r s : AddMonoidAlgebra K (Pab a b)) : lin1 a b (r + s) = lin1 a b r + lin1 a b s := by
  let : NeZero (2 ^ a) := ⟨by positivity⟩
  let : NeZero (2 ^ b) := ⟨by positivity⟩
  dsimp only [lin1]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  split_ifs <;> simp

theorem lin1_smul {K : Type*} [CommRing K] (a b : ℕ) (c : K)
    (r : AddMonoidAlgebra K (Pab a b)) : lin1 a b (c • r) = c * lin1 a b r := by
  let : NeZero (2 ^ a) := ⟨by positivity⟩
  let : NeZero (2 ^ b) := ⟨by positivity⟩
  dsimp only [lin1]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  split_ifs <;> simp

theorem lin1_single {K : Type*} [CommRing K] (a b : ℕ) (g : Pab a b) (c : K) :
    lin1 a b (AddMonoidAlgebra.single g c) = if g.1.val % 2 = 1 then c else 0 := by
  let : NeZero (2 ^ a) := ⟨by positivity⟩
  let : NeZero (2 ^ b) := ⟨by positivity⟩
  classical
  dsimp only [lin1]
  rw [Finset.sum_eq_single g]
  · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  · intro x _ hx
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hx]
    split_ifs <;> rfl
  · simp

theorem lin1_one {K : Type*} [CommRing K] (a b : ℕ) :
    lin1 a b (1 : AddMonoidAlgebra K (Pab a b)) = 0 := by
  rw [AddMonoidAlgebra.one_def, lin1_single]
  simp

theorem lin1_uGen {K : Type*} [CommRing K] {a b : ℕ} (ha : 1 ≤ a) :
    lin1 a b (uGen K a b) = 1 := by
  have hgt : 1 < 2 ^ a := by
    calc 1 < 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha
  have hv : (1 : ZMod (2 ^ a)).val = 1 := by
    have : Fact (1 < 2 ^ a) := ⟨hgt⟩
    exact ZMod.val_one (2 ^ a)
  rw [uGen, lin1_add, lin1_one, zero_add, lin1_single]
  simp [hv]

theorem lin1_vGen {K : Type*} [CommRing K] (a b : ℕ) :
    lin1 a b (vGen K a b) = 0 := by
  rw [vGen, lin1_add, lin1_one, zero_add, lin1_single]
  simp

theorem lin1_mul_of_augK_zero {K : Type*} [CommRing K] (h2K : (2 : K) = 0)
    {a b : ℕ} (ha : 1 ≤ a) (w u : AddMonoidAlgebra K (Pab a b)) (hu : augHom u = 0) :
    lin1 a b (w * u) = augHom w * lin1 a b u := by
  let : NeZero (2 ^ a) := ⟨by positivity⟩
  let : NeZero (2 ^ b) := ⟨by positivity⟩
  have h2dvd : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
  have hmod_add : ∀ x y : ZMod (2 ^ a), (x + y).val % 2 = (x.val + y.val) % 2 := fun x y => by
    rw [ZMod.val_add]
    exact Nat.mod_mod_of_dvd _ h2dvd
  have hlin_sum : ∀ (s : Finset (Pab a b)) (f : Pab a b → AddMonoidAlgebra K (Pab a b)),
      lin1 a b (∑ x ∈ s, f x) = ∑ x ∈ s, lin1 a b (f x) := fun s f => by
    classical
    induction s using Finset.induction_on with
    | empty => simp [lin1]
    | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, lin1_add, ih]
  have hsum : ∀ r : AddMonoidAlgebra K (Pab a b),
      r = ∑ g : Pab a b, AddMonoidAlgebra.single g (r.coeff g) := fun r => by
    have h := AddMonoidAlgebra.sum_coeff_single r
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)] at h
    exact h.symm
  conv_lhs => rw [hsum w, hsum u, Finset.sum_mul, hlin_sum]
  rw [augHom_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, hlin_sum]
  have hstep : ∑ y : Pab a b,
      lin1 a b (AddMonoidAlgebra.single x (w.coeff x) * AddMonoidAlgebra.single y (u.coeff y)) =
      w.coeff x * ∑ y : Pab a b, if (x.1.val + y.1.val) % 2 = 1 then u.coeff y else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [AddMonoidAlgebra.single_mul_single, lin1_single]
    change (if (x.1 + y.1).val % 2 = 1 then w.coeff x * u.coeff y else 0) = _
    rw [hmod_add]
    split_ifs <;> simp
  rw [hstep]
  congr 1
  by_cases hx : x.1.val % 2 = 0
  · refine Finset.sum_congr rfl fun y _ => ?_
    have : (x.1.val + y.1.val) % 2 = y.1.val % 2 := by omega
    rw [this]
  · have hx1 : x.1.val % 2 = 1 := by omega
    have hsplit : (∑ y : Pab a b, if (x.1.val + y.1.val) % 2 = 1 then u.coeff y else 0) +
        lin1 a b u = augHom u := by
      rw [augHom_apply]
      dsimp only [lin1]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : y.1.val % 2 = 1
      · have : (x.1.val + y.1.val) % 2 = 0 := by omega
        simp [this, hy]
      · have : (x.1.val + y.1.val) % 2 = 1 := by omega
        simp [this, hy]
    rw [hu] at hsplit
    exact eq_of_add_eq_zero_of_two_eq_zero h2K hsplit

theorem exists_decomp_uGen_vGen {K : Type*} [Field K] (h2K : (2 : K) = 0)
    (a b : ℕ) (r : AddMonoidAlgebra K (Pab a b)) :
    ∃ (c : K) (h₁ h₂ : AddMonoidAlgebra K (Pab a b)),
      r = c • 1 + vGen K a b * h₁ + uGen K a b * h₂ := by
  let : NeZero (2 ^ a) := ⟨by positivity⟩
  let : NeZero (2 ^ b) := ⟨by positivity⟩
  obtain ⟨f, hf⟩ := (uvBasisMap_bijective h2K a b).2 r
  have ha0 : 0 < 2 ^ a := Nat.pow_pos (by omega)
  have hb0 : 0 < 2 ^ b := Nat.pow_pos (by omega)
  let c0 : K := f (⟨0, ha0⟩, ⟨0, hb0⟩)
  let h₁ : AddMonoidAlgebra K (Pab a b) :=
    ∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ b) => 0 < j.val),
      f (⟨0, ha0⟩, j) • (vGen K a b) ^ (j.val - 1)
  let h₂ : AddMonoidAlgebra K (Pab a b) :=
    ∑ p ∈ Finset.univ.filter (fun p : Fin (2 ^ a) × Fin (2 ^ b) => 0 < p.1.val),
      f p • ((uGen K a b) ^ (p.1.val - 1) * (vGen K a b) ^ p.2.val)
  refine ⟨c0, h₁, h₂, ?_⟩
  rw [← hf]
  change ∑ p : Fin (2 ^ a) × Fin (2 ^ b),
    f p • ((uGen K a b) ^ p.1.val * (vGen K a b) ^ p.2.val) = _
  rw [Fintype.sum_prod_type]
  have hsum_a : ∀ F : Fin (2 ^ a) → AddMonoidAlgebra K (Pab a b),
      (∑ i : Fin (2 ^ a), F i) =
        F ⟨0, ha0⟩ + ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ a) => 0 < i.val), F i := by
    intro F
    classical
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (2 ^ a) => 0 < i.val),
      add_comm]
    congr 1
    rw [Finset.sum_eq_single ⟨0, ha0⟩]
    · intro i hi hne
      exfalso
      have hle : ¬ 0 < i.val := (Finset.mem_filter.1 hi).2
      have h0 : i.val = 0 := by omega
      exact hne (Fin.ext h0)
    · intro hnot
      exfalso; exact hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.not_lt_zero 0⟩)
  have hsum_b : ∀ F : Fin (2 ^ b) → AddMonoidAlgebra K (Pab a b),
      (∑ j : Fin (2 ^ b), F j) =
        F ⟨0, hb0⟩ + ∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ b) => 0 < j.val), F j := by
    intro F
    classical
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (2 ^ b) => 0 < j.val),
      add_comm]
    congr 1
    rw [Finset.sum_eq_single ⟨0, hb0⟩]
    · intro j hj hne
      exfalso
      have hle : ¬ 0 < j.val := (Finset.mem_filter.1 hj).2
      have h0 : j.val = 0 := by omega
      exact hne (Fin.ext h0)
    · intro hnot
      exfalso; exact hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.not_lt_zero 0⟩)
  rw [hsum_a, hsum_b]
  have h00 : f (⟨0, ha0⟩, ⟨0, hb0⟩) • ((uGen K a b) ^ 0 * (vGen K a b) ^ 0) =
      c0 • 1 := by
    simp [c0]
  have h0j : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ b) => 0 < j.val),
      f (⟨0, ha0⟩, j) • ((uGen K a b) ^ 0 * (vGen K a b) ^ j.val) = vGen K a b * h₁ := by
    dsimp only [h₁]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjpos : 0 < j.val := (Finset.mem_filter.1 hj).2
    rw [pow_zero, one_mul, mul_smul_comm, ← pow_succ', Nat.sub_add_cancel hjpos]
  have hij : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ a) => 0 < i.val),
      ∑ j : Fin (2 ^ b), f (i, j) • ((uGen K a b) ^ i.val * (vGen K a b) ^ j.val) =
      uGen K a b * h₂ := by
    dsimp only [h₂]
    rw [Finset.mul_sum]
    have hprod : (Finset.univ.filter (fun i : Fin (2 ^ a) => 0 < i.val)) ×ˢ
        (Finset.univ : Finset (Fin (2 ^ b))) =
        Finset.univ.filter (fun p : Fin (2 ^ a) × Fin (2 ^ b) => 0 < p.1.val) := by
      ext ⟨i, j⟩; simp
    rw [← hprod, Finset.sum_product]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hipos : 0 < i.val := (Finset.mem_filter.1 hi).2
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul_comm, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hipos]
  rw [h00, h0j, hij]

end TwoGenPeriodicAnn

end Tricycle
