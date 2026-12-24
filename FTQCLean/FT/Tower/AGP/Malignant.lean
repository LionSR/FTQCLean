/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.AGP.MalignantPairs

/-!
# Malignant sets of locations of an extended rectangle

* `AGP.support_mem_malPairs`: if at most two locations of the `CNOT` extended rectangle are
  faulty, the faults pass the verifications and the rectangle is incorrect, the faulty locations
  are one of the pairs counted in `FTQCLean.FT.Tower.AGP.MalignantPairs`.

Source: P. Aliferis, D. Gottesman, J. Preskill, arXiv:quant-ph/0504218v3, Section 8.2.
-/

open Finset

namespace AGP

open CSSTower

/-! ### Soundness -/

theorem mem_listUE (u : UE) : u ∈ listUE := by
  obtain ⟨h, x | ⟨m, i⟩⟩ := u
  · cases h <;> simp [listUE, mem_attL]
  · cases h <;> cases m <;> simp [listUE]

theorem length_tabE : listUE.length = 142 ∧ tabEX.length = 142 ∧ tabEZ.length = 142 := by
  decide +kernel

/-- Every location is in the list, with the signatures of all its faults. -/
theorem mem_listUL (u : UL) : ∃ y ∈ listUL, y.1 = u ∧
    ∀ p a, sigX p (Pi.single u a) ∈ 0 :: if p then y.2.2 else y.2.1 := by
  rcases u with ⟨r, u⟩ | i
  · obtain ⟨n, hn, hu⟩ := List.mem_iff_getElem.mp (mem_listUE u)
    obtain ⟨l0, l1, l2⟩ := length_tabE
    have h1 : n < tabEX.length := by omega
    have h2 : n < tabEZ.length := by omega
    have hz : ∀ p, ∃ h : n < (tabE p).length, (tabE p)[n] =
        if p then tabEZ[n] else tabEX[n] := by
      intro p
      cases p
      · exact ⟨h1, rfl⟩
      · exact ⟨h2, rfl⟩
    refine ⟨(.inl (r, u), tabEX[n].map (regV false r), tabEZ[n].map (regV true r)), ?_, rfl,
      fun p a => ?_⟩
    · refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨r, ?_, List.mem_map.mpr
        ⟨(u, tabEX[n], tabEZ[n]), ?_, rfl⟩⟩)
      · obtain ⟨a, b⟩ := r
        cases a <;> cases b <;> simp
      · refine List.mem_iff_getElem.mpr ⟨n, by simp; omega, ?_⟩
        rw [List.getElem_zip, List.getElem_zip]
        exact Prod.ext hu rfl
    · rw [sigX_single_inl]
      obtain ⟨h3, h4⟩ := hz p
      have h5 := mem_tabE p (y := (u, (tabE p)[n])) (List.mem_iff_getElem.mpr
        ⟨n, by simp; omega, by rw [List.getElem_zip, hu]⟩) a
      have h6 : regV p r 0 = 0 := by
        cases p <;> simp [regV]
      rcases List.mem_cons.mp h5 with h | h
      · rw [h, h6]
        exact List.mem_cons_self
      · refine List.mem_cons_of_mem _ ?_
        rw [h4] at h
        cases p
        · exact List.mem_map_of_mem h
        · exact List.mem_map_of_mem h
  · refine ⟨(.inr i, gateV i, gateV i), List.mem_append_right _ (List.mem_map.mpr
      ⟨i, List.mem_finRange i, rfl⟩), rfl, fun p a => ?_⟩
    rw [sigX_single_inr, ite_self]
    generalize (fpic p a).1.1 = x, (fpic p a).1.2 = y
    cases p <;> cases x <;> cases y <;> simp [cs, gateV] <;> omega

set_option maxRecDepth 100000 in
theorem chk_listUL : (!chk 0 && listUL.all fun y =>
    y.2.1.all (fun n => !chk n) && y.2.2.all fun n => !chk n) = true := by
  decide +kernel

/-- **One faulty location is harmless.** -/
theorem chk_single (p : Bool) (u : UL) (a : Fault) : chk (sigX p (Pi.single u a)) = false := by
  obtain ⟨h0, h1⟩ := (Bool.and_eq_true _ _).mp chk_listUL
  obtain ⟨y, hy, -, h⟩ := mem_listUL u
  obtain ⟨h2, h3⟩ := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp h1 y hy)
  rcases List.mem_cons.mp (h p a) with e | e
  · rw [e]
    simpa using h0
  · cases p
    · simpa using List.all_eq_true.mp h2 _ e
    · simpa using List.all_eq_true.mp h3 _ e

theorem badP_of_chk {p : Bool} {u v : UL} {a b : Fault} {y z : UL × List ℕ × List ℕ}
    (hy : ∀ p a, sigX p (Pi.single u a) ∈ 0 :: if p then y.2.2 else y.2.1)
    (hz : ∀ p a, sigX p (Pi.single v a) ∈ 0 :: if p then z.2.2 else z.2.1)
    (h : chk (sigX p (Pi.single u a) ^^^ sigX p (Pi.single v b)) = true) : badP y z = true := by
  rcases List.mem_cons.mp (hy p a) with e | e
  · rw [e, Nat.zero_xor, chk_single] at h
    simp at h
  rcases List.mem_cons.mp (hz p b) with e' | e'
  · rw [e', Nat.xor_zero, chk_single] at h
    simp at h
  have : ∀ x x', sigX p (Pi.single u a) ∈ x → sigX p (Pi.single v b) ∈ x' → malN x x' = true :=
    fun x x' h1 h2 => List.any_eq_true.mpr ⟨_, h1, List.any_eq_true.mpr ⟨_, h2, h⟩⟩
  rw [badP, Bool.or_eq_true]
  cases p
  · exact .inl (this _ _ e e')
  · exact .inr (this _ _ e e')

/-- **Soundness of the count**: if at most two locations of the rectangle are faulty, the faults
pass the verifications and the rectangle is incorrect, then the faulty locations are a malignant
pair. -/
theorem support_mem_malPairs {f : UL → Fault} (ha : Acc f) (hb : Bad f)
    (hc : #{u | f u ≠ 0} ≤ 2) : ({u | f u ≠ 0} : Finset UL) ∈ malPairs := by
  obtain ⟨p, j, hb⟩ := hb
  have h := chk_sigX ha hb
  have hf : ∀ (S : Finset UL), (∀ u, u ∉ S → f u = 0) → f = ∑ u ∈ S, Pi.single u (f u) := by
    intro S hS
    funext v
    rw [Finset.sum_apply]
    by_cases hv : v ∈ S
    · rw [sum_eq_single_of_mem v hv fun u _ hu => Pi.single_eq_of_ne hu.symm _, Pi.single_eq_same]
    · rw [hS v hv]
      exact (sum_eq_zero fun u hu => Pi.single_eq_of_ne (by rintro rfl; exact hv hu) _).symm
  have hf := hf {u | f u ≠ 0} fun u hu => by simpa using hu
  have hc' : #{u | f u ≠ 0} = 2 := by
    refine le_antisymm hc (Nat.succ_le_of_lt (lt_of_not_ge fun h1 => ?_))
    obtain ⟨u, hu⟩ : ∃ u : UL, ({u | f u ≠ 0} : Finset UL) ⊆ {u} :=
      ((card_le_one_iff_subset_singleton (s := ({u | f u ≠ 0} : Finset UL))).mp h1)
    have : f = Pi.single u (f u) := by
      funext v
      by_cases hv : v = u
      · subst hv
        simp
      · rw [Pi.single_eq_of_ne hv]
        by_contra h0
        exact hv (mem_singleton.mp (hu (mem_filter.mpr ⟨mem_univ v, h0⟩)))
    rw [this, chk_single] at h
    simp at h
  obtain ⟨u, v, huv, hS⟩ := card_eq_two.mp hc'
  rw [hS, sum_pair huv] at hf
  rw [hf, sigX_add] at h
  obtain ⟨y, hy, hyu, hys⟩ := mem_listUL u
  obtain ⟨z, hz, hzv, hzs⟩ := mem_listUL v
  have hyz : y ≠ z := by
    rintro rfl
    exact huv (hyu.symm.trans hzv)
  rw [hS, malPairs, List.mem_toFinset, List.mem_map]
  rcases mem_pairsL hyz hy hz with h1 | h1
  · exact ⟨(y, z), List.mem_filter.mpr ⟨h1, badP_of_chk hys hzs h⟩, by rw [hyu, hzv]⟩
  · rw [Nat.xor_comm] at h
    exact ⟨(z, y), List.mem_filter.mpr ⟨h1, badP_of_chk hzs hys h⟩, by
      rw [hyu, hzv, pair_comm]⟩

end AGP
