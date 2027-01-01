/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.GroupAlgebra.Tricycle.TwoGen.Valuation

/-!
# `d_Z ≤ |G| / 2` for tricycle codes on two-generated abelian 2-groups

## Main statements

For non-principal triples on a finite abelian 2-group `G`:

* `Tricycle.zDistance_le_half_card_of_exists_single_block_twoGroup`: a single-block `Z`-logical
  of any weight gives the bound.
* `Tricycle.zDistance_le_half_card_of_mem_ideal_two_twoGroup`: the bound holds if one symbol lies
  in the ideal of the other two.
* `Tricycle.zDistance_le_half_card_of_twoGen_twoGroup_of_not_isPrincipalTriple`: the bound holds
  if `G` has two generators. The proof compares valuations in the two cyclic quotients.
* `Tricycle.zDistance_le_half_card_of_twoGroup_card_le_sixteen_of_not_isPrincipalTriple`: the
  bound holds if `|G| ≤ 16`.
-/

open Finset Matrix

namespace Tricycle

section TwoGenTwoGroup

/-- Transfer `zDistance` across an additive group isomorphism `e : H ≃+ G`. -/
theorem zDistance_eq_of_addEquiv {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H] (e : H ≃+ G) (a b c : G → F2) :
    (groupCode (a ∘ e) (b ∘ e) (c ∘ e)).zDistance = (groupCode a b c).zDistance := by
  exact zDistance_groupCode_comp_addEquiv e a b c

private theorem isPrincipalTriple_comp_addEquiv_iff {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [Fintype H] (e : H ≃+ G) (a b c : G → F2) :
    IsPrincipalTriple (toAlg (a ∘ e)) (toAlg (b ∘ e)) (toAlg (c ∘ e)) ↔
      IsPrincipalTriple (toAlg a) (toAlg b) (toAlg c) := by
  classical
  let φ : AddMonoidAlgebra F2 H →+* AddMonoidAlgebra F2 G :=
    AddMonoidAlgebra.mapDomainRingHom F2 e.toAddMonoidHom
  let ψ : AddMonoidAlgebra F2 G →+* AddMonoidAlgebra F2 H :=
    AddMonoidAlgebra.mapDomainRingHom F2 e.symm.toAddMonoidHom
  have hφ_toAlg : ∀ f : G → F2, φ (toAlg (f ∘ e)) = toAlg f := fun f => by
    ext g
    have hf := AddMonoidAlgebra.sum_coeff_single (toAlg (f ∘ e))
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)] at hf
    conv_lhs => rw [← hf, map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single (e.symm g)]
    · dsimp only [φ]
      rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single,
        AddMonoidAlgebra.coeff_single, coeff_toAlg, coeff_toAlg]
      change (Finsupp.single (e (e.symm g)) (f (e (e.symm g)))) g = f g
      rw [e.apply_symm_apply, Finsupp.single_eq_same]
    · intro h _ hh
      dsimp only [φ]
      rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single,
        AddMonoidAlgebra.coeff_single]
      have hne : e h ≠ g := fun heq => hh (by rw [← heq, e.symm_apply_apply])
      exact Finsupp.single_eq_of_ne hne.symm
    · simp
  have hψ_toAlg : ∀ f : G → F2, ψ (toAlg f) = toAlg (f ∘ e) := fun f => by
    ext h
    have hf := AddMonoidAlgebra.sum_coeff_single (toAlg f)
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)] at hf
    conv_lhs => rw [← hf, map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single (e h)]
    · dsimp only [ψ]
      rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single,
        AddMonoidAlgebra.coeff_single, coeff_toAlg, coeff_toAlg]
      change (Finsupp.single (e.symm (e h)) (f (e h))) h = f (e h)
      rw [e.symm_apply_apply, Finsupp.single_eq_same]
    · intro g _ hg
      dsimp only [ψ]
      rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single,
        AddMonoidAlgebra.coeff_single]
      have hne : e.symm g ≠ h := fun heq => hg (by rw [← heq, e.apply_symm_apply])
      exact Finsupp.single_eq_of_ne hne.symm
    · simp
  constructor
  · rintro ⟨g, sa, sb, sc, ra, rb, rc, h1, h2, h3, h4⟩
    refine ⟨φ g, φ sa, φ sb, φ sc, φ ra, φ rb, φ rc, ?_, ?_, ?_, ?_⟩
    · rw [← hφ_toAlg a, h1, map_mul]
    · rw [← hφ_toAlg b, h2, map_mul]
    · rw [← hφ_toAlg c, h3, map_mul]
    · rw [← hφ_toAlg a, ← hφ_toAlg b, ← hφ_toAlg c, ← map_mul, ← map_mul, ← map_mul,
        ← map_add, ← map_add, h4]
  · rintro ⟨g, sa, sb, sc, ra, rb, rc, h1, h2, h3, h4⟩
    refine ⟨ψ g, ψ sa, ψ sb, ψ sc, ψ ra, ψ rb, ψ rc, ?_, ?_, ?_, ?_⟩
    · rw [← hψ_toAlg a, h1, map_mul]
    · rw [← hψ_toAlg b, h2, map_mul]
    · rw [← hψ_toAlg c, h3, map_mul]
    · rw [← hψ_toAlg a, ← hψ_toAlg b, ← hψ_toAlg c, ← map_mul, ← map_mul, ← map_mul,
        ← map_add, ← map_add, h4]

private theorem mapDomain_prodComm_uvEquiv {r s : ℕ} [NeZero (2 ^ r)] [NeZero (2 ^ s)]
    (h : Fin (2 ^ r) × Fin (2 ^ s) → F2) :
    AddMonoidAlgebra.mapDomainRingHom F2 (AddEquiv.prodComm (M := ZMod (2 ^ r))
      (N := ZMod (2 ^ s))).toAddMonoidHom (uvEquiv r s h) =
      uvEquiv s r (fun p => h (p.2, p.1)) := by
  let φ : AddMonoidAlgebra F2 (Pab r s) →+* AddMonoidAlgebra F2 (Pab s r) :=
    AddMonoidAlgebra.mapDomainRingHom F2 (AddEquiv.prodComm).toAddMonoidHom
  have hφ_smul : ∀ (c : F2) (z : AddMonoidAlgebra F2 (Pab r s)), φ (c • z) = c • φ z :=
    fun c z => by
    rcases F2.eq_zero_or_eq_one c with rfl | rfl <;> simp
  have hφ_u : φ (uGen F2 r s) = vGen F2 s r := by
    dsimp only [φ, uGen, vGen]
    rw [map_add, map_one, AddMonoidAlgebra.mapDomainRingHom_apply,
      AddMonoidAlgebra.mapDomain_single]
    rfl
  have hφ_v : φ (vGen F2 r s) = uGen F2 s r := by
    dsimp only [φ, uGen, vGen]
    rw [map_add, map_one, AddMonoidAlgebra.mapDomainRingHom_apply,
      AddMonoidAlgebra.mapDomain_single]
    rfl
  change φ (∑ p : Fin (2 ^ r) × Fin (2 ^ s),
    h p • ((uGen F2 r s) ^ p.1.val * (vGen F2 r s) ^ p.2.val)) =
    ∑ q : Fin (2 ^ s) × Fin (2 ^ r),
      h (q.2, q.1) • ((uGen F2 s r) ^ q.1.val * (vGen F2 s r) ^ q.2.val)
  rw [map_sum]
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun p => ?_
  rw [hφ_smul, map_mul, map_pow, map_pow, hφ_u, hφ_v, mul_comm ((vGen F2 s r) ^ _)]
  rfl

private theorem normFst_mem_ideal_implies_valFst_mul_lt {r s : ℕ}
    [NeZero (2 ^ r)] [NeZero (2 ^ s)] (hr : 1 ≤ r) (hs : 1 ≤ s)
    {f g : Fin (2 ^ r) × Fin (2 ^ s) → F2}
    (hf0 : f (⟨0, Nat.pow_pos (by omega)⟩, ⟨0, Nat.pow_pos (by omega)⟩) = 0)
    (hmul : uvEquiv r s f * uvEquiv r s g = normFst r s) :
    valFst f * 2 ^ s < valSnd f * 2 ^ r := by
  let φ : AddMonoidAlgebra F2 (Pab r s) →+* AddMonoidAlgebra F2 (Pab s r) :=
    AddMonoidAlgebra.mapDomainRingHom F2 (AddEquiv.prodComm).toAddMonoidHom
  have hφ_u : φ (uGen F2 r s) = vGen F2 s r := by
    dsimp only [φ, uGen, vGen]
    rw [map_add, map_one, AddMonoidAlgebra.mapDomainRingHom_apply,
      AddMonoidAlgebra.mapDomain_single]
    rfl
  have hφ_norm : φ (normFst r s) = normSnd s r := by
    rw [normFst_eq_uGen2_pow, normSnd_eq_vGen2_pow, map_pow, hφ_u]
  let f' : Fin (2 ^ s) × Fin (2 ^ r) → F2 := fun p => f (p.2, p.1)
  let g' : Fin (2 ^ s) × Fin (2 ^ r) → F2 := fun p => g (p.2, p.1)
  have hmul' : uvEquiv s r f' * uvEquiv s r g' = normSnd s r := by
    rw [← mapDomain_prodComm_uvEquiv f, ← mapDomain_prodComm_uvEquiv g, ← map_mul, hmul, hφ_norm]
  have hval := valSnd_mul_lt_valFst_mul_of_normSnd_mem_ideal hs hr hf0 hmul'
  exact hval

private theorem zDistance_le_half_card_zmodTwoPow_win_fst {r s : ℕ}
    [NeZero (2 ^ r)] [NeZero (2 ^ s)] (hs : 1 ≤ s)
    {x y z : Pab r s → F2} {fx fy fz : Fin (2 ^ r) × Fin (2 ^ s) → F2}
    (hfx : uvEquiv r s fx = toAlg x) (hfy : uvEquiv r s fy = toAlg y)
    (hfz : uvEquiv r s fz = toAlg z) (hx0 : augAlg (toAlg x) = 0)
    (hxy : valFst fx ≤ valFst fy) (hxz : valFst fx ≤ valFst fz)
    (hndvd : ¬ ∃ t, toAlg x * t = normSnd r s) :
    (groupCode x y z).zDistance ≤ (Fintype.card (Pab r s) / 2 : ℕ) := by
  let π1 : AddMonoidAlgebra F2 (Pab r s) →+* AddMonoidAlgebra F2 (ZMod (2 ^ r)) :=
    AddMonoidAlgebra.mapDomainRingHom F2 (AddMonoidHom.fst (ZMod (2 ^ r)) (ZMod (2 ^ s)))
  have hπ1J : π1 (socleAlg (Pab r s)) = 0 := piFst_socleAlg_zero hs
  have h2R1 : (2 : AddMonoidAlgebra F2 (ZMod (2 ^ r))) = 0 := two_eq_zero_addMonoidAlgebra
  obtain ⟨qy, hqy⟩ := valFst_le_implies_piFst_dvd hxy
  obtain ⟨qz, hqz⟩ := valFst_le_implies_piFst_dvd hxz
  rw [hfx, hfy] at hqy; rw [hfx, hfz] at hqz
  let nS : Pab r s → F2 := toAlg.symm (normSnd r s)
  have hnS : toAlg nS = normSnd r s := toAlg.apply_symm_apply _
  obtain ⟨q, hxq, hnq⟩ := exists_ann_mul_ne_zero_of_not_dvd (a := x) (n := nS)
    (by rw [hnS]; exact hndvd)
  have hπq : π1 (toAlg q) ≠ 0 := fun h0 => hnq (by
    rw [hnS]; exact (normSnd_mul_eq_zero_iff_piFst_eq_zero q).2 h0)
  obtain ⟨ε, hε⟩ := toAlg_trimVec q
  have hxt : toAlg x * toAlg (trimVec q) = 0 := by
    rw [hε, mul_add, hxq, zero_add, mul_smul_comm, mul_socleAlg, hx0, zero_smul, smul_zero]
  have hπt : π1 (toAlg (trimVec q)) ≠ 0 := by
    rw [hε, map_add]
    rcases F2.eq_zero_or_eq_one ε with rfl | rfl
    · simpa using hπq
    · simpa [hπ1J] using hπq
  exact (zDistance_le_of_ringHom_dvd h2R1 π1 hqy hqz hxt hπt).trans
    (by exact_mod_cast hammingNorm_trimVec_le q)

private theorem zDistance_le_half_card_zmodTwoPow_win_snd {r s : ℕ}
    [NeZero (2 ^ r)] [NeZero (2 ^ s)] (hr : 1 ≤ r)
    {x y z : Pab r s → F2} {fx fy fz : Fin (2 ^ r) × Fin (2 ^ s) → F2}
    (hfx : uvEquiv r s fx = toAlg x) (hfy : uvEquiv r s fy = toAlg y)
    (hfz : uvEquiv r s fz = toAlg z) (hx0 : augAlg (toAlg x) = 0)
    (hxy : valSnd fx ≤ valSnd fy) (hxz : valSnd fx ≤ valSnd fz)
    (hndvd : ¬ ∃ t, toAlg x * t = normFst r s) :
    (groupCode x y z).zDistance ≤ (Fintype.card (Pab r s) / 2 : ℕ) := by
  let sw : Pab s r ≃+ Pab r s := AddEquiv.prodComm
  rw [← zDistance_eq_of_addEquiv sw x y z]
  have hcard : Fintype.card (Pab s r) = Fintype.card (Pab r s) := Fintype.card_congr sw.toEquiv
  rw [← hcard]
  let φ : AddMonoidAlgebra F2 (Pab r s) →+* AddMonoidAlgebra F2 (Pab s r) :=
    AddMonoidAlgebra.mapDomainRingHom F2 sw.symm.toAddMonoidHom
  have hφ_toAlg : ∀ u : Pab r s → F2, φ (toAlg u) = toAlg (u ∘ sw) := fun u => by
    ext p
    have hu := AddMonoidAlgebra.sum_coeff_single (toAlg u)
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)] at hu
    conv_lhs => rw [← hu, map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single (sw p)]
    · dsimp only [φ]
      rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single,
        AddMonoidAlgebra.coeff_single, coeff_toAlg, coeff_toAlg]
      change (Finsupp.single (sw.symm (sw p)) (u (sw p))) p = u (sw p)
      rw [sw.symm_apply_apply, Finsupp.single_eq_same]
    · intro g _ hg
      dsimp only [φ]
      rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single,
        AddMonoidAlgebra.coeff_single]
      have hne : sw.symm g ≠ p := fun h => hg (by rw [← h, sw.apply_symm_apply])
      exact Finsupp.single_eq_of_ne hne.symm
    · simp
  have hfx' : uvEquiv s r (fun p => fx (p.2, p.1)) = toAlg (x ∘ sw) := by
    rw [← mapDomain_prodComm_uvEquiv fx]; exact (congrArg φ hfx).trans (hφ_toAlg x)
  have hfy' : uvEquiv s r (fun p => fy (p.2, p.1)) = toAlg (y ∘ sw) := by
    rw [← mapDomain_prodComm_uvEquiv fy]; exact (congrArg φ hfy).trans (hφ_toAlg y)
  have hfz' : uvEquiv s r (fun p => fz (p.2, p.1)) = toAlg (z ∘ sw) := by
    rw [← mapDomain_prodComm_uvEquiv fz]; exact (congrArg φ hfz).trans (hφ_toAlg z)
  have hx0' : augAlg (toAlg (x ∘ sw)) = 0 := by
    rw [← hfx', augAlg_uvEquiv]
    exact (augAlg_uvEquiv r s fx).symm.trans (by rw [hfx]; exact hx0)
  have hndvd' : ¬ ∃ t, toAlg (x ∘ sw) * t = normSnd s r := by
    rintro ⟨t, ht⟩
    let ψ : AddMonoidAlgebra F2 (Pab s r) →+* AddMonoidAlgebra F2 (Pab r s) :=
      AddMonoidAlgebra.mapDomainRingHom F2 sw.toAddMonoidHom
    have hψ_x : ψ (toAlg (x ∘ sw)) = toAlg x := by
      rw [← hφ_toAlg]
      have hx := AddMonoidAlgebra.sum_coeff_single (toAlg x)
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp)] at hx
      conv_lhs => rw [← hx, map_sum, map_sum]
      conv_rhs => rw [← hx]
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only [φ, ψ]
      simp [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
    have hψ_n : ψ (normSnd s r) = normFst r s := by
      rw [normSnd_eq_vGen2_pow, normFst_eq_uGen2_pow, map_pow]
      congr 1
      dsimp only [ψ, vGen, uGen, sw]
      rw [map_add, map_one, AddMonoidAlgebra.mapDomainRingHom_apply,
        AddMonoidAlgebra.mapDomain_single]
      rfl
    apply hndvd
    refine ⟨ψ t, ?_⟩
    rw [← hψ_x, ← map_mul, ht, hψ_n]
  exact zDistance_le_half_card_zmodTwoPow_win_fst hr hfx' hfy' hfz' hx0' hxy hxz hndvd'

private theorem zDistance_le_half_card_zmodTwoPow_prod_pos {r s : ℕ}
    [NeZero (2 ^ r)] [NeZero (2 ^ s)] (hr : 1 ≤ r) (hs : 1 ≤ s)
    {a b c : Pab r s → F2}
    (hnotP : ¬ IsPrincipalTriple (toAlg a) (toAlg b) (toAlg c)) :
    (groupCode a b c).zDistance ≤ (Fintype.card (Pab r s) / 2 : ℕ) := by
  have he : ∀ g : Pab r s, (2 ^ max r s) • g = 0 := fun ⟨x, y⟩ => by
    ext
    · change (2 ^ max r s) • x = 0
      have hpow : 2 ^ max r s = 2 ^ (max r s - r) * 2 ^ r := by
        rw [← pow_add, Nat.sub_add_cancel (le_max_left r s)]
      rw [hpow, mul_nsmul', nsmul_eq_mul (2 ^ r), ZMod.natCast_self, zero_mul, smul_zero]
    · change (2 ^ max r s) • y = 0
      have hpow : 2 ^ max r s = 2 ^ (max r s - s) * 2 ^ s := by
        rw [← pow_add, Nat.sub_add_cancel (le_max_right r s)]
      rw [hpow, mul_nsmul', nsmul_eq_mul (2 ^ s), ZMod.natCast_self, zero_mul, smul_zero]
  obtain ⟨ha0, hb0, hc0⟩ := augAlg_eq_zero_of_not_isPrincipalTriple_twoGroup he hnotP
  let fa := (uvEquiv r s).symm (toAlg a)
  let fb := (uvEquiv r s).symm (toAlg b)
  let fc := (uvEquiv r s).symm (toAlg c)
  have hfa : uvEquiv r s fa = toAlg a := (uvEquiv r s).apply_symm_apply _
  have hfb : uvEquiv r s fb = toAlg b := (uvEquiv r s).apply_symm_apply _
  have hfc : uvEquiv r s fc = toAlg c := (uvEquiv r s).apply_symm_apply _
  have hfa0 : fa (⟨0, Nat.pow_pos (by omega)⟩, ⟨0, Nat.pow_pos (by omega)⟩) = 0 := by
    rw [← augAlg_uvEquiv r s fa, hfa, ha0]
  have hfb0 : fb (⟨0, Nat.pow_pos (by omega)⟩, ⟨0, Nat.pow_pos (by omega)⟩) = 0 := by
    rw [← augAlg_uvEquiv r s fb, hfb, hb0]
  have hfc0 : fc (⟨0, Nat.pow_pos (by omega)⟩, ⟨0, Nat.pow_pos (by omega)⟩) = 0 := by
    rw [← augAlg_uvEquiv r s fc, hfc, hc0]
  have hmin_fst :
      (valFst fa ≤ valFst fb ∧ valFst fa ≤ valFst fc) ∨
      (valFst fb ≤ valFst fa ∧ valFst fb ≤ valFst fc) ∨
      (valFst fc ≤ valFst fa ∧ valFst fc ≤ valFst fb) := by omega
  have hmin_snd :
      (valSnd fa ≤ valSnd fb ∧ valSnd fa ≤ valSnd fc) ∨
      (valSnd fb ≤ valSnd fa ∧ valSnd fb ≤ valSnd fc) ∨
      (valSnd fc ≤ valSnd fa ∧ valSnd fc ≤ valSnd fb) := by omega
  have hlt_snd_of : ∀ (x : Pab r s → F2) (fx : Fin (2 ^ r) × Fin (2 ^ s) → F2),
      uvEquiv r s fx = toAlg x →
      fx (⟨0, Nat.pow_pos (by omega)⟩, ⟨0, Nat.pow_pos (by omega)⟩) = 0 →
      (∃ t, toAlg x * t = normSnd r s) → valSnd fx * 2 ^ r < valFst fx * 2 ^ s := by
    rintro x fx hfx hfx0 ⟨t, ht⟩
    rw [← hfx, ← (uvEquiv r s).apply_symm_apply t] at ht
    exact valSnd_mul_lt_valFst_mul_of_normSnd_mem_ideal hr hs hfx0 ht
  have hlt_fst_of : ∀ (x : Pab r s → F2) (fx : Fin (2 ^ r) × Fin (2 ^ s) → F2),
      uvEquiv r s fx = toAlg x →
      fx (⟨0, Nat.pow_pos (by omega)⟩, ⟨0, Nat.pow_pos (by omega)⟩) = 0 →
      (∃ t, toAlg x * t = normFst r s) → valFst fx * 2 ^ s < valSnd fx * 2 ^ r := by
    rintro x fx hfx hfx0 ⟨t, ht⟩
    rw [← hfx, ← (uvEquiv r s).apply_symm_apply t] at ht
    exact normFst_mem_ideal_implies_valFst_mul_lt hr hs hfx0 ht
  have hclose_snd : ∀ (u v : ℕ),
      (valSnd fa ≤ valSnd fb ∧ valSnd fa ≤ valSnd fc → u * 2 ^ s ≤ valFst fa * 2 ^ s ∧
        valSnd fa * 2 ^ r ≤ v * 2 ^ r) →
      (valSnd fb ≤ valSnd fa ∧ valSnd fb ≤ valSnd fc → u * 2 ^ s ≤ valFst fb * 2 ^ s ∧
        valSnd fb * 2 ^ r ≤ v * 2 ^ r) →
      (valSnd fc ≤ valSnd fa ∧ valSnd fc ≤ valSnd fb → u * 2 ^ s ≤ valFst fc * 2 ^ s ∧
        valSnd fc * 2 ^ r ≤ v * 2 ^ r) →
      v * 2 ^ r < u * 2 ^ s →
      (groupCode a b c).zDistance ≤ (Fintype.card (Pab r s) / 2 : ℕ) := by
    intro u v hA hB hC hlt
    rcases hmin_snd with ⟨s1, s2⟩ | ⟨s1, s2⟩ | ⟨s1, s2⟩
    · by_cases haF : ∃ t, toAlg a * t = normFst r s
      · have := hlt_fst_of a fa hfa hfa0 haF; have := hA ⟨s1, s2⟩; omega
      · exact zDistance_le_half_card_zmodTwoPow_win_snd hr hfa hfb hfc ha0 s1 s2 haF
    · by_cases hbF : ∃ t, toAlg b * t = normFst r s
      · have := hlt_fst_of b fb hfb hfb0 hbF; have := hB ⟨s1, s2⟩; omega
      · rw [← zDistance_groupCode_swap01]
        exact zDistance_le_half_card_zmodTwoPow_win_snd hr hfb hfa hfc hb0 s1 s2 hbF
    · by_cases hcF : ∃ t, toAlg c * t = normFst r s
      · have := hlt_fst_of c fc hfc hfc0 hcF; have := hC ⟨s1, s2⟩; omega
      · rw [← zDistance_groupCode_swap02]
        exact zDistance_le_half_card_zmodTwoPow_win_snd hr hfc hfb hfa hc0 s2 s1 hcF
  rcases hmin_fst with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · by_cases haS : ∃ t, toAlg a * t = normSnd r s
    · exact hclose_snd (valFst fa) (valSnd fa)
        (fun _ => ⟨le_rfl, le_rfl⟩)
        (fun hs' => ⟨Nat.mul_le_mul_right _ h1, Nat.mul_le_mul_right _ hs'.1⟩)
        (fun hs' => ⟨Nat.mul_le_mul_right _ h2, Nat.mul_le_mul_right _ hs'.1⟩)
        (hlt_snd_of a fa hfa hfa0 haS)
    · exact zDistance_le_half_card_zmodTwoPow_win_fst hs hfa hfb hfc ha0 h1 h2 haS
  · by_cases hbS : ∃ t, toAlg b * t = normSnd r s
    · exact hclose_snd (valFst fb) (valSnd fb)
        (fun hs' => ⟨Nat.mul_le_mul_right _ h1, Nat.mul_le_mul_right _ hs'.1⟩)
        (fun _ => ⟨le_rfl, le_rfl⟩)
        (fun hs' => ⟨Nat.mul_le_mul_right _ h2, Nat.mul_le_mul_right _ hs'.2⟩)
        (hlt_snd_of b fb hfb hfb0 hbS)
    · rw [← zDistance_groupCode_swap01]
      exact zDistance_le_half_card_zmodTwoPow_win_fst hs hfb hfa hfc hb0 h1 h2 hbS
  · by_cases hcS : ∃ t, toAlg c * t = normSnd r s
    · exact hclose_snd (valFst fc) (valSnd fc)
        (fun hs' => ⟨Nat.mul_le_mul_right _ h1, Nat.mul_le_mul_right _ hs'.2⟩)
        (fun hs' => ⟨Nat.mul_le_mul_right _ h2, Nat.mul_le_mul_right _ hs'.2⟩)
        (fun _ => ⟨le_rfl, le_rfl⟩)
        (hlt_snd_of c fc hfc hfc0 hcS)
    · rw [← zDistance_groupCode_swap02]
      exact zDistance_le_half_card_zmodTwoPow_win_fst hs hfc hfb hfa hc0 h2 h1 hcS

/-- Half-order `Z`-distance bound on `ℤ_{2^r} × ℤ_{2^s}`:
for *all* `r s : ℕ` and every non-principal triple `(a, b, c)` over
`𝔽₂[ZMod (2 ^ r) × ZMod (2 ^ s)]`,
`(groupCode a b c).zDistance ≤ |ZMod (2 ^ r) × ZMod (2 ^ s)| / 2`. -/
theorem zDistance_le_half_card_zmodTwoPow_prod (r s : ℕ) [NeZero (2 ^ r)] [NeZero (2 ^ s)]
    {a b c : ZMod (2 ^ r) × ZMod (2 ^ s) → F2}
    (hnotP : ¬ IsPrincipalTriple (toAlg a) (toAlg b) (toAlg c)) :
    (groupCode a b c).zDistance ≤ (Fintype.card (ZMod (2 ^ r) × ZMod (2 ^ s)) / 2 : ℕ) := by
  by_cases hr : 1 ≤ r
  · by_cases hs : 1 ≤ s
    · exact zDistance_le_half_card_zmodTwoPow_prod_pos hr hs hnotP
    · exfalso
      have hs0 : s = 0 := by omega
      subst hs0
      have hcyc : IsAddCyclic (ZMod (2 ^ r) × ZMod (2 ^ 0)) := by
        refine ⟨⟨((1 : ZMod (2 ^ r)), 0), fun ⟨x, y⟩ => ?_⟩⟩
        refine ⟨(x.val : ℤ), ?_⟩
        ext
        · change (x.val : ℤ) • (1 : ZMod (2 ^ r)) = x
          rw [zsmul_one, Int.cast_natCast, ZMod.natCast_zmod_val]
        · exact Fintype.card_le_one_iff.1 (by simp) _ _
      have _ := isPrincipalIdealRing_addMonoidAlgebra_of_isAddCyclic
        (G := ZMod (2 ^ r) × ZMod (2 ^ 0))
      exact hnotP (isPrincipalTriple_of_isPrincipalIdealRing _ _ _)
  · exfalso
    have hr0 : r = 0 := by omega
    subst hr0
    have hcyc : IsAddCyclic (ZMod (2 ^ 0) × ZMod (2 ^ s)) := by
      refine ⟨⟨(0, (1 : ZMod (2 ^ s))), fun ⟨x, y⟩ => ?_⟩⟩
      refine ⟨(y.val : ℤ), ?_⟩
      ext
      · exact Fintype.card_le_one_iff.1 (by simp) _ _
      · change (y.val : ℤ) • (1 : ZMod (2 ^ s)) = y
        rw [zsmul_one, Int.cast_natCast, ZMod.natCast_zmod_val]
    have _ := isPrincipalIdealRing_addMonoidAlgebra_of_isAddCyclic
      (G := ZMod (2 ^ 0) × ZMod (2 ^ s))
    exact hnotP (isPrincipalTriple_of_isPrincipalIdealRing _ _ _)

/-- Half-order `Z`-distance bound on every 2-generated finite abelian 2-group:
for every finite abelian 2-group `G` generated by two elements `x, y : G` and *every*
non-principal triple `(a, b, c)` over `𝔽₂[G]`, `(groupCode a b c).zDistance ≤ |G| / 2`. -/
theorem zDistance_le_half_card_of_twoGen_twoGroup_of_not_isPrincipalTriple
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {e : ℕ} (he : ∀ g : G, (2 ^ e) • g = 0)
    {x y : G} (hgen : ∀ g : G, ∃ m n : ℤ, g = m • x + n • y)
    {a b c : G → F2}
    (hnotP : ¬ IsPrincipalTriple (toAlg a) (toAlg b) (toAlg c)) :
    (groupCode a b c).zDistance ≤ (Fintype.card G / 2 : ℕ) := by
  have hnat : ∀ (m : ℤ) (g : G), ∃ k : ℕ, m • g = k • g := fun m g => by
    have h1 : (1 : ℤ) ≤ (2 ^ e : ℕ) := by exact_mod_cast Nat.one_le_two_pow (n := e)
    have hpos : 0 ≤ m + (m.natAbs : ℤ) * (2 ^ e : ℕ) := by
      nlinarith [neg_abs_le m, Int.natCast_natAbs m]
    refine ⟨(m + (m.natAbs : ℤ) * (2 ^ e : ℕ)).toNat, ?_⟩
    rw [← natCast_zsmul, Int.toNat_of_nonneg hpos, add_zsmul, mul_zsmul, natCast_zsmul,
      natCast_zsmul, he g, smul_zero, add_zero]
  have hgenN : ∀ g : G, ∃ n₁ n₂ : ℕ, g = n₁ • x + n₂ • y := fun g => by
    obtain ⟨m, n, hmn⟩ := hgen g
    obtain ⟨k₁, hk₁⟩ := hnat m x
    obtain ⟨k₂, hk₂⟩ := hnat n y
    exact ⟨k₁, k₂, by rw [hmn, hk₁, hk₂]⟩
  obtain ⟨r, s, ⟨iso⟩⟩ := exists_addEquiv_zmod_prod_of_twoGen_twoGroup he hgenN
  let : NeZero (2 ^ r) := ⟨by positivity⟩
  let : NeZero (2 ^ s) := ⟨by positivity⟩
  have hnotP' : ¬ IsPrincipalTriple (toAlg (a ∘ iso)) (toAlg (b ∘ iso)) (toAlg (c ∘ iso)) :=
    fun h => hnotP ((isPrincipalTriple_comp_addEquiv_iff iso a b c).1 h)
  have hcard : Fintype.card (ZMod (2 ^ r) × ZMod (2 ^ s)) = Fintype.card G :=
    Fintype.card_congr iso.toEquiv
  rw [← zDistance_eq_of_addEquiv iso a b c, ← hcard]
  exact zDistance_le_half_card_zmodTwoPow_prod r s hnotP'

/-- On `ℤ₄ × ℤ₄` (`|G| = 16`, `48` qubits), every non-principal abelian tricycle code satisfies
`d_Z ≤ 8`. -/
theorem zDistance_le_eight_z4_prod_z4_of_not_isPrincipalTriple
    {a b c : ZMod 4 × ZMod 4 → F2}
    (hnotP : ¬ IsPrincipalTriple (toAlg a) (toAlg b) (toAlg c)) :
    (groupCode a b c).zDistance ≤ 8 := by
  have h := zDistance_le_half_card_zmodTwoPow_prod 2 2 hnotP
  have hcard : Fintype.card (ZMod (2 ^ 2) × ZMod (2 ^ 2)) / 2 = 8 := by decide
  simpa [hcard] using h

/-- Half-order `Z`-distance bound on `G₁ × G₂` where `G₁` is any 2-generated
finite abelian 2-group, `G₂` is any odd-order finite abelian group, and the `G₁`-projection
`projOdd (a, b, c)` is non-principal: `(groupCode a b c).zDistance ≤ |G₁ × G₂| / 2`. -/
theorem zDistance_le_half_card_of_twoGen_twoGroup_prod_odd_of_proj_not_isPrincipalTriple
    {G₁ G₂ : Type*} [AddCommGroup G₁] [Fintype G₁] [DecidableEq G₁]
    [AddCommGroup G₂] [Fintype G₂] [DecidableEq G₂]
    {e : ℕ} (he : ∀ g : G₁, (2 ^ e) • g = 0)
    {x y : G₁} (hgen : ∀ g : G₁, ∃ m n : ℤ, g = m • x + n • y)
    (hodd : Odd (Fintype.card G₂))
    {a b c : G₁ × G₂ → F2}
    (hnotP : ¬ IsPrincipalTriple (toAlg (projOdd a)) (toAlg (projOdd b)) (toAlg (projOdd c))) :
    (groupCode a b c).zDistance ≤ (Fintype.card (G₁ × G₂) / 2 : ℕ) := by
  have h1 := zDistance_le_card_mul_zDistance_projOdd hodd a b c
  have h2 := zDistance_le_half_card_of_twoGen_twoGroup_of_not_isPrincipalTriple he hgen hnotP
  have h3 : (groupCode a b c).zDistance ≤
      ((Fintype.card G₂ * (Fintype.card G₁ / 2) : ℕ) : ℕ∞) := by
    calc (groupCode a b c).zDistance
        ≤ (Fintype.card G₂ : ℕ∞) * (groupCode (projOdd a) (projOdd b) (projOdd c)).zDistance := h1
      _ ≤ (Fintype.card G₂ : ℕ∞) * (Fintype.card G₁ / 2 : ℕ) := mul_le_mul_right h2 _
      _ = ((Fintype.card G₂ * (Fintype.card G₁ / 2) : ℕ) : ℕ∞) := by norm_cast
  have hcard_le : Fintype.card G₂ * (Fintype.card G₁ / 2) ≤ Fintype.card (G₁ × G₂) / 2 := by
    rw [Fintype.card_prod, mul_comm (Fintype.card G₁)]
    have hmul := Nat.mul_le_mul_left (Fintype.card G₂) (Nat.div_mul_le_self (Fintype.card G₁) 2)
    have : (Fintype.card G₂ * (Fintype.card G₁ / 2)) * 2 ≤ Fintype.card G₂ * Fintype.card G₁ := by
      grind
    omega
  exact h3.trans (by exact_mod_cast hcard_le)

end TwoGenTwoGroup

/-! ### Part 4: Half-order bound across every finite abelian 2-group of order `≤ 16` -/

section OrderSixteen

private theorem twoGen_of_closure_eq_top {G : Type*} [AddCommGroup G]
    (x y : G) (hK : ∀ g : G, g ∈ AddSubgroup.closure ({x, y} : Set G)) :
    ∀ g : G, ∃ m n : ℤ, g = m • x + n • y := fun g => by
  refine AddSubgroup.closure_induction
    (p := fun u _ => ∃ m n : ℤ, u = m • x + n • y) ?_ ?_ ?_ ?_ (hK g)
  · intro u hu
    rcases hu with rfl | rfl
    · exact ⟨1, 0, by simp⟩
    · exact ⟨0, 1, by simp⟩
  · exact ⟨0, 0, by simp⟩
  · rintro _ _ _ _ ⟨m1, n1, h1⟩ ⟨m2, n2, h2⟩
    exact ⟨m1 + m2, n1 + n2, by rw [h1, h2, add_zsmul, add_zsmul]; abel⟩
  · rintro _ _ ⟨m, n, h⟩
    exact ⟨-m, -n, by rw [h, neg_zsmul, neg_zsmul]; abel⟩

private theorem twoGen_of_ord_half_card {G : Type*} [AddCommGroup G] [Fintype G]
    (z : G) (hgt : Fintype.card G < 2 * addOrderOf z + 1) :
    ∃ x₁ x₂ : G, ∀ g : G, ∃ m n : ℤ, g = m • x₁ + n • x₂ := by
  classical
  let H := AddSubgroup.zmultiples z
  have hHcard : Fintype.card H = addOrderOf z := by
    rw [← Nat.card_eq_fintype_card]; exact Nat.card_zmultiples z
  by_cases hfull : ∀ g : G, g ∈ H
  · refine ⟨0, z, fun g => ?_⟩
    obtain ⟨n, hn⟩ := hfull g
    exact ⟨0, n, by simp [hn]⟩
  · push Not at hfull
    obtain ⟨x, hx⟩ := hfull
    let K := AddSubgroup.closure ({x, z} : Set G)
    have hHK : H ≤ K := by
      rw [AddSubgroup.zmultiples_le]; exact AddSubgroup.subset_closure (by simp)
    have hK_gt : addOrderOf z < Fintype.card K := by
      have hinj : Function.Injective (fun a : H => (⟨a.val, hHK a.property⟩ : K)) :=
        fun _ _ h => Subtype.ext (congrArg (Subtype.val : K → G) h)
      have hnsurj : ¬ Function.Surjective (fun a : H => (⟨a.val, hHK a.property⟩ : K)) := by
        intro hsurj
        obtain ⟨⟨a, haH⟩, heq⟩ := hsurj ⟨x, AddSubgroup.subset_closure (by simp)⟩
        have hax : a = x := congrArg Subtype.val heq
        exact hx (hax ▸ haH)
      have hle := Fintype.card_le_of_injective _ hinj
      have hne : Fintype.card H ≠ Fintype.card K := fun heq =>
        hnsurj ((Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, heq⟩).2
      omega
    have hKdvd : Fintype.card K ∣ Fintype.card G := by
      have h1 : Nat.card K ∣ Nat.card (⊤ : AddSubgroup G) := AddSubgroup.card_dvd_of_le le_top
      have h2 : Nat.card (⊤ : AddSubgroup G) = Nat.card G :=
        Nat.card_congr AddSubgroup.topEquiv.toEquiv
      rw [h2, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h1
      exact h1
    have hKeq : Fintype.card K = Fintype.card G := by
      obtain ⟨q, hq⟩ := hKdvd
      have hpos : 0 < Fintype.card G := Fintype.card_pos
      have hq1 : q = 1 := by nlinarith
      rw [hq, hq1, mul_one]
    have hKtop : ∀ g : G, g ∈ K := fun g => by
      have hsurj : Function.Surjective (Subtype.val : K → G) :=
        ((Fintype.bijective_iff_injective_and_card _).2 ⟨Subtype.val_injective, hKeq⟩).2
      obtain ⟨⟨_, hg'⟩, rfl⟩ := hsurj g
      exact hg'
    exact ⟨x, z, twoGen_of_closure_eq_top x z hKtop⟩

private noncomputable def addEquivV4Z4 {G : Type*} [AddCommGroup G] [Fintype G]
    (hcard : Fintype.card G = 16) {x1 x2 y : G}
    (hx1 : x1 + x1 = 0) (hx2 : x2 + x2 = 0) (hy4 : (4 : ℕ) • y = 0) (hy2 : y + y ≠ 0)
    (hx1_not : ∀ k : ZMod 4, x1 ≠ k.val • y)
    (hx2_not : ∀ (a : ZMod 2) (k : ZMod 4), x2 ≠ a.val • x1 + k.val • y) :
    (ZMod 2 × ZMod 2) × ZMod 4 ≃+ G := by
  have hy_ord : ∀ k : ZMod 4, k.val • y = 0 → k = 0 := by
    intro k hk
    have h4 : k.val < 4 := k.val_lt
    interval_cases hkv : k.val
    · exact ZMod.val_injective 4 (by simp [hkv])
    · exfalso; rw [one_smul] at hk; exact hy2 (by rw [hk, add_zero])
    · exfalso; rw [two_nsmul] at hk; exact hy2 hk
    · exfalso
      have h43 : (4 : ℕ) • y - (3 : ℕ) • y = y := by
        rw [show (4 : ℕ) = 3 + 1 from rfl, add_nsmul, one_nsmul]; abel
      have hy0 : y = 0 := by rw [← h43, hy4, hk, sub_self]
      exact hy2 (by rw [hy0, add_zero])
  have h2_smul : ∀ (z : G), z + z = 0 → ∀ (a b : ZMod 2),
      (a + b).val • z = a.val • z + b.val • z := fun z hz a b => by
    have ha : a = 0 ∨ a = 1 := (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) a
    have hb : b = 0 ∨ b = 1 := (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) b
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · simp
    · simp
    · simp
    · change (0 : ZMod 2).val • z = (1 : ZMod 2).val • z + (1 : ZMod 2).val • z
      rw [ZMod.val_zero, zero_smul, ZMod.val_one, one_smul, hz]
  have h4_smul : ∀ (a b : ZMod 4), (a + b).val • y = a.val • y + b.val • y := fun a b => by
    have hdiv : (a + b).val + 4 * ((a.val + b.val) / 4) = a.val + b.val := by
      rw [ZMod.val_add]; exact Nat.mod_add_div (a.val + b.val) 4
    calc (a + b).val • y
        = (a + b).val • y + ((a.val + b.val) / 4) • ((4 : ℕ) • y) := by
            rw [hy4, smul_zero, add_zero]
      _ = ((a + b).val + 4 * ((a.val + b.val) / 4)) • y := by
            rw [← mul_nsmul', add_nsmul, mul_comm 4]
      _ = (a.val + b.val) • y := by rw [hdiv]
      _ = a.val • y + b.val • y := add_nsmul _ _ _
  let φ : (ZMod 2 × ZMod 2) × ZMod 4 →+ G :=
    { toFun := fun p => p.1.1.val • x1 + p.1.2.val • x2 + p.2.val • y
      map_zero' := by simp
      map_add' := fun ⟨⟨a1, b1⟩, c1⟩ ⟨⟨a2, b2⟩, c2⟩ => by
        change (a1 + a2).val • x1 + (b1 + b2).val • x2 + (c1 + c2).val • y =
          (a1.val • x1 + b1.val • x2 + c1.val • y) + (a2.val • x1 + b2.val • x2 + c2.val • y)
        rw [h2_smul x1 hx1, h2_smul x2 hx2, h4_smul]
        abel }
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨⟨a, b⟩, c⟩ h0
    change a.val • x1 + b.val • x2 + c.val • y = 0 at h0
    have hb0 : b = 0 := by
      rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) b with rfl | rfl
      · rfl
      · exfalso
        have hneg : x2 = a.val • x1 + (-c).val • y := by
          have hc : c.val • y + (-c).val • y = 0 := by
            rw [← h4_smul, add_neg_cancel, ZMod.val_zero, zero_smul]
          have hx1n : a.val • x1 + a.val • x1 = 0 := by
            rw [← h2_smul x1 hx1]
            rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) a with rfl | rfl
            · rw [add_zero, ZMod.val_zero, zero_smul]
            · change (0 : ZMod 2).val • x1 = 0; rw [ZMod.val_zero, zero_smul]
          calc x2 = (a.val • x1 + a.val • x1) + x2 + (c.val • y + (-c).val • y) := by
                  rw [hx1n, hc, zero_add, add_zero]
            _ = (a.val • x1 + (1 : ZMod 2).val • x2 + c.val • y) +
                  (a.val • x1 + (-c).val • y) := by rw [ZMod.val_one, one_smul]; abel
            _ = a.val • x1 + (-c).val • y := by rw [h0, zero_add]
        exact hx2_not a (-c) hneg
    subst hb0
    have ha0 : a = 0 := by
      rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) a with rfl | rfl
      · rfl
      · exfalso
        have hc : c.val • y + (-c).val • y = 0 := by
          rw [← h4_smul, add_neg_cancel, ZMod.val_zero, zero_smul]
        have hneg : x1 = (-c).val • y := by
          calc x1 = ((1 : ZMod 2).val • x1 + (0 : ZMod 2).val • x2 + c.val • y) +
                  (-c).val • y := by
                simp only [ZMod.val_one, one_smul, ZMod.val_zero, zero_smul, add_zero]
                rw [add_assoc, hc, add_zero]
            _ = (-c).val • y := by rw [h0, zero_add]
        exact hx1_not (-c) hneg
    subst ha0
    simp only [ZMod.val_zero, zero_smul, zero_add] at h0
    have hc0 : c = 0 := hy_ord c h0
    subst hc0; rfl
  have hbij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).2 ⟨hinj, by simp [hcard]⟩
  exact AddEquiv.ofBijective φ hbij

private theorem double_mem_zmultiples_of_not_twoGen_card16 {G : Type*} [AddCommGroup G] [Fintype G]
    (hcard16 : Fintype.card G = 16) {y : G} (hy4 : addOrderOf y = 4)
    (h2gen : ¬ ∃ x : G, ∀ g : G, ∃ m n : ℤ, g = m • x + n • y)
    {u : G} (hu : u ∉ AddSubgroup.zmultiples y) : u + u ∈ AddSubgroup.zmultiples y := by
  classical
  let H := AddSubgroup.zmultiples y
  have hH4 : Fintype.card H = 4 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_zmultiples, hy4]
  let K := AddSubgroup.closure ({u, y} : Set G)
  have hHK : H ≤ K := by rw [AddSubgroup.zmultiples_le]; exact AddSubgroup.subset_closure (by simp)
  have hK_gt : 4 < Fintype.card K := by
    have hinj : Function.Injective (fun a : H => (⟨a.val, hHK a.property⟩ : K)) :=
      fun _ _ h => Subtype.ext (congrArg (Subtype.val : K → G) h)
    have hnsurj : ¬ Function.Surjective (fun a : H => (⟨a.val, hHK a.property⟩ : K)) := by
      intro hs; obtain ⟨⟨a, ha⟩, heq⟩ := hs ⟨u, AddSubgroup.subset_closure (by simp)⟩
      have hau : a = u := congrArg Subtype.val heq
      exact hu (hau ▸ ha)
    have hle := Fintype.card_le_of_injective _ hinj
    have hne : Fintype.card H ≠ Fintype.card K := fun heq =>
      hnsurj ((Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, heq⟩).2
    omega
  have hK_lt : Fintype.card K < 16 := by
    by_contra hge
    have hK16 : Fintype.card K = 16 := by
      have hle := Fintype.card_le_of_injective (Subtype.val : K → G) Subtype.val_injective
      omega
    have hsurj := ((Fintype.bijective_iff_injective_and_card (Subtype.val : K → G)).2
      ⟨Subtype.val_injective, by omega⟩).2
    apply h2gen
    exact ⟨u, twoGen_of_closure_eq_top u y (fun g => by obtain ⟨⟨_, hg⟩, rfl⟩ := hsurj g; exact hg)⟩
  have hKdvd : Fintype.card K ∣ 16 := by
    rw [← hcard16]
    have h1 : Nat.card K ∣ Nat.card (⊤ : AddSubgroup G) := AddSubgroup.card_dvd_of_le le_top
    have h2 : Nat.card (⊤ : AddSubgroup G) = Nat.card G :=
      Nat.card_congr AddSubgroup.topEquiv.toEquiv
    rw [h2, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h1
    exact h1
  have hK8 : Fintype.card K = 8 := by
    obtain ⟨m, hm⟩ := hKdvd
    have hm_le : m ≤ 3 := by nlinarith
    interval_cases m <;> omega
  by_contra huu
  let f : Fin 3 × H → K := fun ⟨i, h⟩ =>
    ⟨i.val • u + h.val, AddSubgroup.add_mem K
      (AddSubgroup.nsmul_mem K (AddSubgroup.subset_closure (by simp)) _) (hHK h.property)⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨i1, h1⟩ ⟨i2, h2⟩ heq
    have hv : i1.val • u + h1.val = i2.val • u + h2.val := congrArg Subtype.val heq
    have hi : i1 = i2 := by
      by_contra hne
      have hdiff : ∀ (a b : ℕ), a < b → b < 3 → (b - a) • u ∉ H := fun a b hab hb => by
        rcases (by omega : b - a = 1 ∨ b - a = 2) with h1' | h2'
        · rw [h1', one_nsmul]; exact hu
        · rw [h2', two_nsmul]; exact huu
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · apply hdiff i1.val i2.val hlt i2.isLt
        have hadd : (i2.val - i1.val) • u + i1.val • u = i2.val • u := by
          rw [← add_nsmul, Nat.sub_add_cancel (le_of_lt hlt)]
        have heq' : (i2.val - i1.val) • u = h1.val - h2.val := by
          grind
        rw [heq']; exact AddSubgroup.sub_mem H h1.property h2.property
      · apply hdiff i2.val i1.val hgt i1.isLt
        have hadd : (i1.val - i2.val) • u + i2.val • u = i1.val • u := by
          rw [← add_nsmul, Nat.sub_add_cancel (le_of_lt hgt)]
        have heq' : (i1.val - i2.val) • u = h2.val - h1.val := by
          grind
        rw [heq']; exact AddSubgroup.sub_mem H h2.property h1.property
    subst hi
    exact Prod.ext rfl (Subtype.ext (add_left_cancel hv))
  have hle := Fintype.card_le_of_injective f hf_inj
  simp [hH4, hK8] at hle

private theorem v4z4_of_exp_four_card16_not_twoGen {G : Type*} [AddCommGroup G] [Fintype G]
    (hcard16 : Fintype.card G = 16) (h4all : ∀ g : G, (4 : ℕ) • g = 0)
    {y : G} (hy2 : y + y ≠ 0) (hy4 : addOrderOf y = 4)
    (h2gen : ¬ ∃ x : G, ∀ g : G, ∃ m n : ℤ, g = m • x + n • y) :
    Nonempty ((ZMod 2 × ZMod 2) × ZMod 4 ≃+ G) := by
  classical
  let H := AddSubgroup.zmultiples y
  have hH4 : Fintype.card H = 4 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_zmultiples, hy4]
  have hH_mem_iff : ∀ g : G, g ∈ H ↔ ∃ k : ZMod 4, g = k.val • y := fun g => by
    constructor
    · rintro ⟨m, rfl⟩
      refine ⟨(m : ZMod 4), ?_⟩
      change m • y = ((m : ZMod 4).val : ℕ) • y
      have hdvd : ((4 : ℕ) : ℤ) ∣ m - ((m : ZMod 4).val : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
          ZMod.natCast_zmod_val, sub_self]
      obtain ⟨q, hq⟩ := hdvd
      have hm : m = ((m : ZMod 4).val : ℤ) + 4 * q := by omega
      conv_lhs => rw [hm]
      rw [add_zsmul, natCast_zsmul, mul_comm 4 q, mul_zsmul,
        show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, natCast_zsmul, h4all y, smul_zero, add_zero]
    · rintro ⟨k, rfl⟩; exact ⟨k.val, natCast_zsmul _ _⟩
  have hadjust : ∀ u : G, u ∉ H → ∃ u' : G, u' + u' = 0 ∧ u' - u ∈ H := fun u hu => by
    obtain ⟨k, hk⟩ := (hH_mem_iff (u + u)).1
      (double_mem_zmultiples_of_not_twoGen_card16 hcard16 hy4 h2gen hu)
    have h2uu : (u + u) + (u + u) = 0 := by
      calc (u + u) + (u + u) = (4 : ℕ) • u := by
            rw [show (4 : ℕ) = 2 + 2 from rfl, add_nsmul, two_nsmul]
        _ = 0 := h4all u
    rw [hk] at h2uu
    have hk4 : k.val < 4 := k.val_lt
    interval_cases hkv : k.val
    · exact ⟨u, by simpa using hk, by simp⟩
    · exfalso; rw [one_smul] at h2uu; exact hy2 h2uu
    · refine ⟨u - y, ?_, ?_⟩
      · grind
      · have : u - y - u = -y := by abel
        rw [this]; exact AddSubgroup.neg_mem H ⟨1, by simp⟩
    · exfalso
      have h33 : (3 : ℕ) • y + (3 : ℕ) • y = y + y := by
        calc (3 : ℕ) • y + (3 : ℕ) • y = (4 : ℕ) • y + (y + y) := by
              rw [show (4 : ℕ) = 2 + 2 from rfl, show (3 : ℕ) = 2 + 1 from rfl]
              simp only [add_nsmul, two_nsmul, one_nsmul]; abel
          _ = y + y := by rw [h4all y, zero_add]
      rw [h33] at h2uu; exact hy2 h2uu
  have hex1 : ∃ u1 : G, u1 ∉ H := by
    by_contra hall; push Not at hall
    have := Fintype.card_le_of_injective (fun g : G => (⟨g, hall g⟩ : H))
      (fun a b h => congrArg Subtype.val h)
    omega
  obtain ⟨u1, hu1⟩ := hex1
  obtain ⟨x1, hx1_2, hx1_sub⟩ := hadjust u1 hu1
  have hx1_notH : x1 ∉ H := fun h => hu1 (by
    have : u1 = x1 - (x1 - u1) := by abel
    rw [this]; exact AddSubgroup.sub_mem H h hx1_sub)
  let H1 := AddSubgroup.closure ({x1, y} : Set G)
  have hH1_lt : Fintype.card H1 < 16 := by
    by_contra hge
    have hH1_16 : Fintype.card H1 = 16 := by
      have := Fintype.card_le_of_injective (Subtype.val : H1 → G) Subtype.val_injective
      omega
    have hsurj := ((Fintype.bijective_iff_injective_and_card (Subtype.val : H1 → G)).2
      ⟨Subtype.val_injective, by omega⟩).2
    apply h2gen
    exact ⟨x1, twoGen_of_closure_eq_top x1 y
      (fun g => by obtain ⟨⟨_, hg⟩, rfl⟩ := hsurj g; exact hg)⟩
  have hex2 : ∃ u2 : G, u2 ∉ H1 := by
    by_contra hall; push Not at hall
    have := Fintype.card_le_of_injective (fun g : G => (⟨g, hall g⟩ : H1))
      (fun a b h => congrArg Subtype.val h)
    omega
  obtain ⟨u2, hu2⟩ := hex2
  have hHH1 : H ≤ H1 := by
    rw [AddSubgroup.zmultiples_le]; exact AddSubgroup.subset_closure (by simp)
  have hu2_notH : u2 ∉ H := fun h => hu2 (hHH1 h)
  obtain ⟨x2, hx2_2, hx2_sub⟩ := hadjust u2 hu2_notH
  have hx2_notH1 : x2 ∉ H1 := fun h => hu2 (by
    have : u2 = x2 - (x2 - u2) := by abel
    rw [this]; exact AddSubgroup.sub_mem H1 h (hHH1 hx2_sub))
  refine ⟨addEquivV4Z4 hcard16 hx1_2 hx2_2 (h4all y) hy2 ?_ ?_⟩
  · intro k hk; exact hx1_notH ((hH_mem_iff x1).2 ⟨k, hk⟩)
  · intro a k hk
    apply hx2_notH1
    rw [hk]
    exact AddSubgroup.add_mem H1
      (AddSubgroup.nsmul_mem H1 (AddSubgroup.subset_closure (by simp)) _)
      (AddSubgroup.nsmul_mem H1 (AddSubgroup.subset_closure (by simp)) _)

private theorem twoGen_or_v4z4_of_twoGroup_card_le_sixteen {G : Type*} [AddCommGroup G]
    [Fintype G] {e : ℕ} (he : ∀ g : G, (2 ^ e) • g = 0) (hcard : Fintype.card G ≤ 16) :
    (∀ g : G, g + g = 0) ∨
    (∃ x y : G, ∀ g : G, ∃ m n : ℤ, g = m • x + n • y) ∨
    Nonempty ((ZMod 2 × ZMod 2) × ZMod 4 ≃+ G) := by
  classical
  by_cases helem : ∀ g : G, g + g = 0
  · exact Or.inl helem
  push Not at helem
  obtain ⟨y, hy2⟩ := helem
  have hord_dvd_exp : addOrderOf y ∣ 2 ^ e := addOrderOf_dvd_of_nsmul_eq_zero (he y)
  have hord_dvd_card : addOrderOf y ∣ Fintype.card G := addOrderOf_dvd_card
  have hord_ge4 : 4 ≤ addOrderOf y := by
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hord_dvd_exp
    have hk_ge2 : 2 ≤ k := by
      by_contra hlt
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · have hy0 : y = 0 := by simpa [hk] using addOrderOf_nsmul_eq_zero y
        exact hy2 (by rw [hy0, add_zero])
      · have h2y : (2 : ℕ) • y = 0 := by simpa [hk] using addOrderOf_nsmul_eq_zero y
        rw [two_nsmul] at h2y; exact hy2 h2y
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk_ge2
      _ = addOrderOf y := hk.symm
  by_cases hex8 : ∃ z : G, 8 ≤ addOrderOf z
  · obtain ⟨z, hz8⟩ := hex8
    exact Or.inr (Or.inl (twoGen_of_ord_half_card z (by omega)))
  push Not at hex8
  have hy4_ord : addOrderOf y = 4 := by
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hord_dvd_exp
    have hk2 : k = 2 := by
      by_contra hne
      rcases (by omega : k ≤ 1 ∨ 3 ≤ k) with h1 | h3
      · have : 2 ^ k ≤ 2 := by rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> norm_num
        omega
      · have : 8 ≤ 2 ^ k := calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) h3
        have := hex8 y; omega
    rw [hk, hk2]; norm_num
  by_cases h2gen : ∃ x : G, ∀ g : G, ∃ m n : ℤ, g = m • x + n • y
  · obtain ⟨x, hx⟩ := h2gen; exact Or.inr (Or.inl ⟨x, y, hx⟩)
  by_cases hle8 : Fintype.card G ≤ 8
  · exact Or.inr (Or.inl (twoGen_of_ord_half_card y (by omega)))
  have h4all : ∀ g : G, (4 : ℕ) • g = 0 := fun g => by
    have hd := addOrderOf_dvd_of_nsmul_eq_zero (he g)
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
    have hk2 : k ≤ 2 := by
      by_contra h3
      have h8 : 8 ≤ 2 ^ k := calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      have := hex8 g; omega
    have hd4 : addOrderOf g ∣ 4 := by rw [hk]; exact Nat.pow_dvd_pow 2 hk2
    obtain ⟨m, hm⟩ := hd4
    rw [hm, mul_comm, mul_nsmul', addOrderOf_nsmul_eq_zero, smul_zero]
  have hcard16 : Fintype.card G = 16 := by
    obtain ⟨q, hq⟩ := hord_dvd_card
    rw [hy4_ord] at hq
    have hq_ne3 : q ≠ 3 := fun h3 => by
      have h3dvd : 3 ∣ Fintype.card G := by omega
      obtain ⟨z, hz⟩ := exists_prime_addOrderOf_dvd_card 3 h3dvd
      have h3_dvd_pow : 3 ∣ 2 ^ e := by rw [← hz]; exact addOrderOf_dvd_of_nsmul_eq_zero (he z)
      exact (by decide : ¬ (3 ∣ 2)) (Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3_dvd_pow)
    omega
  exact Or.inr (Or.inr (v4z4_of_exp_four_card16_not_twoGen hcard16 h4all hy2 hy4_ord h2gen))

/-- Half-order `Z`-distance bound across every finite abelian 2-group of order `≤ 16`:
for every finite abelian 2-group `G` with `|G| ≤ 16` (covering all five order-16 abelian groups
`ℤ₁₆`, `ℤ₂ × ℤ₈`, `ℤ₄²`, `ℤ₂² × ℤ₄`, and `ℤ₂⁴`, plus all smaller 2-groups) and every
non-principal triple `(a, b, c)` over `𝔽₂[G]`, `(groupCode a b c).zDistance ≤ |G| / 2`. -/
theorem zDistance_le_half_card_of_twoGroup_card_le_sixteen_of_not_isPrincipalTriple
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {e : ℕ} (he : ∀ g : G, (2 ^ e) • g = 0) (hcard : Fintype.card G ≤ 16)
    {a b c : G → F2}
    (hnotP : ¬ IsPrincipalTriple (toAlg a) (toAlg b) (toAlg c)) :
    (groupCode a b c).zDistance ≤ (Fintype.card G / 2 : ℕ) := by
  rcases twoGen_or_v4z4_of_twoGroup_card_le_sixteen he hcard with helem | ⟨x, y, hgen⟩ | hiso
  · exact zDistance_le_half_card_of_elemTwoGroup_of_not_isPrincipalTriple helem hnotP
  · exact zDistance_le_half_card_of_twoGen_twoGroup_of_not_isPrincipalTriple he hgen hnotP
  · obtain ⟨iso⟩ := hiso
    have hnotP' : ¬ IsPrincipalTriple (toAlg (a ∘ iso)) (toAlg (b ∘ iso)) (toAlg (c ∘ iso)) :=
      fun h => hnotP ((isPrincipalTriple_comp_addEquiv_iff iso a b c).1 h)
    have hcard' : Fintype.card ((ZMod 2 × ZMod 2) × ZMod 4) = Fintype.card G :=
      Fintype.card_congr iso.toEquiv
    rw [← zDistance_eq_of_addEquiv iso a b c, ← hcard']
    exact zDistance_le_half_card_of_elemProdCyclic_of_not_isPrincipalTriple
      (E := ZMod 2 × ZMod 2) (C := ZMod 4) (fun x => by revert x; decide)
      (e := 2) (fun y => by revert y; decide) hnotP'

end OrderSixteen

end Tricycle
