/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Cert.ParitySearchSound
import FTQCLean.Stabilizer.GroupAlgebra.Apm.ZhaoScan

/-!
# The sparse certificate covers all words of the Zhao check kernel

Table A1 of arXiv:2604.16209, `P = 96`. Each column hits one check in
each of three layers. For every nonempty support, a symmetry commuting
with the checks carries the least occupied orbit to its representative
without changing the orbit IDs of the other points. This supplies a
least site of the transformed word for the branch exclusion theorem.
-/

open Matrix Finset AllApm

namespace ApmZhaoTableA1.Scan

theorem number_injective : Function.Injective number := by
  intro p q
  revert p q
  decide

theorem slot_injective : Function.Injective slot := by
  rintro ⟨p,x⟩ ⟨q,y⟩ h
  simp only [slot] at h
  have := ZMod.val_lt x
  have := ZMod.val_lt y
  exact Prod.ext (number_injective (by dsimp; omega))
    (ZMod.val_injective 96 (by dsimp; omega))

theorem index_injective : Function.Injective index := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  simp only [index] at h
  have := ZMod.val_lt x
  have := ZMod.val_lt y
  exact Prod.ext (Fin.ext (by dsimp; omega)) (ZMod.val_injective 96 (by dsimp; omega))

theorem check_hit (p : Site) (j : Check) :
    kasaiApmHX 3 F G j p = 1 ↔ atLayer p j.1 = j := by
  obtain ⟨q,y⟩ := p
  obtain ⟨i,x⟩ := j
  change (if (A i q).eval x = y then (1 : F2) else 0) = 1 ↔
    (i, (A i q)⁻¹.eval y) = (i,x)
  simp only [Prod.mk.injEq,true_and,ite_eq_left_iff,zero_ne_one,imp_false,not_not]
  exact ⟨fun h => by rw [← h,AffinePerm.eval_inv_eval],
    fun h => by rw [← h,AffinePerm.eval_eval_inv]⟩

theorem valid : layout.Valid (kasaiApmHX 3 F G) where
  inj := slot_injective
  bit p j := by
    change (packed p).testBit (index j) = true ↔ _
    rw [check_hit]
    simp only [packed,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq,index_injective.eq_iff]
    constructor
    · rintro ((h | h) | h) <;> subst j <;> rfl
    · obtain ⟨i,x⟩ := j
      fin_cases i
      · exact fun h => Or.inl (Or.inl h)
      · exact fun h => Or.inl (Or.inr h)
      · exact fun h => Or.inr h
  mem p := mem_filter.mpr ⟨mem_univ _,rfl⟩
  unique p j hj := by
    have hi : j.1 = 2 := (mem_filter.mp hj).2
    rw [check_hit,hi]
    exact eq_comm
  cover p j h := by
    obtain ⟨q,y⟩ := p
    obtain ⟨i,x⟩ := j
    change (if (A i q).eval x = y then (1 : F2) else 0) = 1 at h
    have he : (A i q).eval x = y := by split at h <;> simp_all
    exact List.mem_map.mpr ⟨q,mem_blockColumns q,Prod.ext rfl he⟩

theorem query_eq (s : ℕ) : ∃ j, query s = layout.row j := by
  refine ⟨rowAt (pick s),?_⟩
  unfold query
  cases pick s <;> rfl

/-- Every orbit has fixed residue modulo three. -/
theorem sym_residue : ∀ h ∈ syms, ∀ x, (h.eval x).val % 3 = x.val % 3 := by
  decide +kernel

private def orbit (p : Site) := 3 * number p.1 + p.2.val % 3

private theorem minimum {v : Site → F2} (h0 : v ≠ 0) :
    ∃ (q : Col) (y : ZMod 96), v (q,y) ≠ 0 ∧
      ∀ p, v p ≠ 0 → orbit (q,y) ≤ orbit p := by
  obtain ⟨p,hp⟩ : ∃ p, v p ≠ 0 := by
    by_contra! h
    exact h0 (funext h)
  let T := univ.filter fun p => v p ≠ 0
  obtain ⟨⟨q,y⟩,hy,hmin⟩ := T.exists_min_image orbit
    ⟨p,mem_filter.mpr ⟨mem_univ _,hp⟩⟩
  exact ⟨q,y,(mem_filter.mp hy).2,fun p hp => hmin p (mem_filter.mpr ⟨mem_univ _,hp⟩)⟩

private theorem support_eqns {v : Site → F2} (h : kasaiApmHX 3 F G *ᵥ v = 0) (j : Check) :
    ∑ i ∈ univ.filter (fun p => v p ≠ 0), kasaiApmHX 3 F G j i = 0 := by
  rw [sum_filter]
  refine Eq.trans ?_ (congrFun h j)
  change _ = ∑ p, kasaiApmHX 3 F G j p * v p
  refine sum_congr rfl fun p _ => ?_
  rcases F2.eq_zero_or_eq_one (v p) with hp | hp <;> simp [hp]

/-- Reduction to one least site per occupied orbit. It suffices to
exclude weights up to ten because all words have even weight. -/
theorem weight_ge_of_checked
    (hc : ∀ q ∈ blockColumns, ∀ y ∈ [(0 : ZMod 96), 1, 2], check q y = true)
    {v : Site → F2} (hv : kasaiApmHX 3 F G *ᵥ v = 0) (h0 : v ≠ 0) :
    12 ≤ hammingNorm v := by
  obtain ⟨l,hl⟩ := even_hammingNorm_of_allApm_mulVec_eq_zero (by decide : 0 < 3) A hv
  by_contra! hw
  obtain ⟨q,y,hy,hmin⟩ := minimum h0
  obtain ⟨h,hh,r,hr,he⟩ := syms_cover y
  have hcomm : ∀ i q, Commute h (A i q) :=
    fun i q => (AffinePerm.commute_iff _ _).mpr (syms_commute_HX h hh i q)
  let e : Site ≃ Site := Equiv.prodCongr (Equiv.refl Col) h.toEquiv
  have hv' : kasaiApmHX 3 F G *ᵥ (v ∘ e) = 0 := by
    change blockMatrix (fun i j => (A i j).toMatrix) *ᵥ (fun p => v (p.1,h.eval p.2)) = _
    rw [mulVec_comp_eval A h hcomm v]
    funext p
    exact congrFun hv (p.1,h.eval p.2)
  refine valid.branch_excludes query_eq (hc q (mem_blockColumns q) r hr)
    (support_eqns hv') (mem_filter.mpr ⟨mem_univ _,?_⟩) ?_ ?_
  · change v (q,h.eval r) ≠ 0
    rwa [he]
  · intro p hp
    have h' := hmin (e p) (mem_filter.mp hp).2
    rw [← he] at h'
    change orbit (q,h.eval r) ≤ orbit (p.1,h.eval p.2) at h'
    simp only [orbit,sym_residue h hh] at h'
    have hr' : r.val < 3 := by
      have : ∀ z ∈ [(0 : ZMod 96), 1, 2], z.val < 3 := by decide
      exact this r hr
    change slot (q,r) ≤ slot p
    simp only [slot]
    omega
  · change hammingNorm (v ∘ e) ≤ 2 * 5
    rw [hammingNorm_comp_equiv]
    omega

end ApmZhaoTableA1.Scan
