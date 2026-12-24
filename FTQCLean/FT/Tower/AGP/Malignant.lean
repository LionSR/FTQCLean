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

/-- The list `l` contains every location, with the signatures `sig` of all its faults. -/
def Lists (sig : Bool → (UL → Fault) → ℕ) (l : List (UL × List ℕ × List ℕ)) : Prop :=
  ∀ u, ∃ y ∈ l, y.1 = u ∧ ∀ p a, sig p (Pi.single u a) ∈ 0 :: if p then y.2.2 else y.2.1

/-- Every location is in the list, with the signatures of all its faults. -/
theorem lists_listUL : Lists sigX listUL := by
  intro u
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

/-- No location of the list `l` is bad alone. -/
def single (l : List (UL × List ℕ × List ℕ)) : Bool :=
  !chk 0 && l.all fun y => y.2.1.all (fun n => !chk n) && y.2.2.all fun n => !chk n

/-- A fault pattern with at most one faulty location. -/
theorem exists_eq_single {f : UL → Fault} (h : #{u | f u ≠ 0} ≤ 1) :
    ∃ u, f = Pi.single u (f u) := by
  obtain ⟨u, hu⟩ : ∃ u : UL, ({u | f u ≠ 0} : Finset UL) ⊆ {u} :=
    card_le_one_iff_subset_singleton.mp h
  refine ⟨u, funext fun v => ?_⟩
  by_cases hv : v = u
  · subst hv
    simp
  · rw [Pi.single_eq_of_ne hv]
    by_contra h0
    exact hv (mem_singleton.mp (hu (mem_filter.mpr ⟨mem_univ v, h0⟩)))

section Sound

variable {sig : Bool → (UL → Fault) → ℕ} {l : List (UL × List ℕ × List ℕ)}

theorem Lists.chk_single (hl : Lists sig l) (h1 : single l = true) (p : Bool) (u : UL)
    (a : Fault) : chk (sig p (Pi.single u a)) = false := by
  obtain ⟨h0, h1⟩ := (Bool.and_eq_true _ _).mp h1
  obtain ⟨y, hy, -, h⟩ := hl u
  obtain ⟨h2, h3⟩ := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp h1 y hy)
  rcases List.mem_cons.mp (h p a) with e | e
  · rw [e]
    simpa using h0
  · cases p
    · simpa using List.all_eq_true.mp h2 _ e
    · simpa using List.all_eq_true.mp h3 _ e

theorem Lists.badP_of_chk (hl : Lists sig l) (h1 : single l = true) {p : Bool} {u v : UL}
    {a b : Fault} {y z : UL × List ℕ × List ℕ}
    (hy : ∀ p a, sig p (Pi.single u a) ∈ 0 :: if p then y.2.2 else y.2.1)
    (hz : ∀ p a, sig p (Pi.single v a) ∈ 0 :: if p then z.2.2 else z.2.1)
    (h : chk (sig p (Pi.single u a) ^^^ sig p (Pi.single v b)) = true) : badP y z = true := by
  rcases List.mem_cons.mp (hy p a) with e | e
  · rw [e, Nat.zero_xor, hl.chk_single h1] at h
    simp at h
  rcases List.mem_cons.mp (hz p b) with e' | e'
  · rw [e', Nat.xor_zero, hl.chk_single h1] at h
    simp at h
  have : ∀ x x', sig p (Pi.single u a) ∈ x → sig p (Pi.single v b) ∈ x' → malN x x' = true :=
    fun x x' h1 h2 => List.any_eq_true.mpr ⟨_, h1, List.any_eq_true.mpr ⟨_, h2, h⟩⟩
  rw [badP, Bool.or_eq_true]
  cases p
  · exact .inl (this _ _ e e')
  · exact .inr (this _ _ e e')

/-- **Soundness of the count**, for any additive signature: if at most two locations are faulty
and the signature of the faults is bad, then the faulty locations are one of the pairs which
are counted. -/
theorem Lists.support_mem (hl : Lists sig l) (h1 : single l = true)
    (hadd : ∀ p f f', sig p (f + f') = sig p f ^^^ sig p f') {p : Bool} {f : UL → Fault}
    (h : chk (sig p f) = true) (hc : #{u | f u ≠ 0} ≤ 2) :
    ({u | f u ≠ 0} : Finset UL) ∈ malOf l ∧ #{u | f u ≠ 0} = 2 := by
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
    refine le_antisymm hc (Nat.succ_le_of_lt (lt_of_not_ge fun h2 => ?_))
    obtain ⟨u, this⟩ := exists_eq_single h2
    rw [this, hl.chk_single h1] at h
    simp at h
  obtain ⟨u, v, huv, hS⟩ := card_eq_two.mp hc'
  rw [hS, sum_pair huv] at hf
  rw [hf, hadd] at h
  obtain ⟨y, hy, hyu, hys⟩ := hl u
  obtain ⟨z, hz, hzv, hzs⟩ := hl v
  have hyz : y ≠ z := by
    rintro rfl
    exact huv (hyu.symm.trans hzv)
  refine ⟨?_, hc'⟩
  rw [hS, malOf, List.mem_toFinset, List.mem_map]
  rcases mem_pairsL hyz hy hz with h2 | h2
  · exact ⟨(y, z), List.mem_filter.mpr ⟨h2, hl.badP_of_chk h1 hys hzs h⟩, by rw [hyu, hzv]⟩
  · rw [Nat.xor_comm] at h
    exact ⟨(z, y), List.mem_filter.mpr ⟨h2, hl.badP_of_chk h1 hzs hys h⟩, by
      rw [hyu, hzv, pair_comm]⟩

end Sound

set_option maxRecDepth 100000 in
theorem single_listUL : single listUL = true := by
  decide +kernel

/-- **One faulty location is harmless.** -/
theorem chk_single (p : Bool) (u : UL) (a : Fault) : chk (sigX p (Pi.single u a)) = false :=
  lists_listUL.chk_single single_listUL p u a

/-- **Soundness of the count**: if at most two locations of the rectangle are faulty, the faults
pass the verifications and the rectangle is incorrect, then the faulty locations are a malignant
pair. -/
theorem support_mem_malPairs {f : UL → Fault} (ha : Acc f) (hb : Bad f)
    (hc : #{u | f u ≠ 0} ≤ 2) :
    ({u | f u ≠ 0} : Finset UL) ∈ malPairs ∧ #{u | f u ≠ 0} = 2 := by
  obtain ⟨p, j, hb⟩ := hb
  exact lists_listUL.support_mem single_listUL sigX_add (chk_sigX ha hb) hc

/-! ### The preparation rectangle -/

/-- The locations of the rectangle of a preparation in the basis `b`, as locations of the `CNOT`
rectangle: the attempt of a leading error correction, the rests of the block in place of the gate,
and a trailing error correction; 206 locations. -/
def inP (b : Bool) : UL → Bool
  | .inl (r, (h, y)) => r = (true, b) || (r = (false, b) && h = b && y.isLeft)
  | .inr _ => true

@[inherit_doc inP]
def regP (b : Bool) : Finset UL :=
  {u | inP b u = true}

theorem mem_regP {b : Bool} {u : UL} : u ∈ regP b ↔ inP b u = true :=
  mem_filter.trans (and_iff_right (mem_univ u))

theorem card_regP (b : Bool) : #(regP b) = 206 := by
  revert b
  decide +kernel

/-- The logical error of the rectangle of a preparation, in the checked picture. -/
def errP (b : Bool) (f : UL → Fault) : Bool :=
  dec (ea (rgF f (false, b)) b b + gtF f b b + einn b (rgF f (true, b))) +
    dec (eres b (rgF f (true, b)))

set_option maxRecDepth 100000 in
theorem dec_attempt : ∀ x : AL, ∀ f : PF, comb (fun k => look tabC x k / 16) f = 0 →
    Nat.testBit 510 (comb (fun k => look tabC x k % 16) f) = false := by
  decide +kernel

/-- **One faulty location of the preparation rectangle is harmless.** -/
theorem errP_single {b : Bool} {u : UL} (hu : u ∈ regP b) (a : Fault)
    (hA : Acc (Pi.single u a)) : errP b (Pi.single u a) = false := by
  have key : rgF (Pi.single u a) (false, b) = 0 → errP b (Pi.single u a) = false := by
    intro h0
    by_contra hn
    have he : exErr b b (Pi.single u a) = true := by
      rw [errP, h0] at hn
      have h1 : ea 0 b b = 0 := (congrArg (fun F => aw b b F 0) (clean_zero b)).trans (aw_zero b b)
      have h2 : dec 0 = 0 := by decide
      rw [exErr, midE, h0, eres_zero, ite_eq_left rfl, ite_eq_left rfl, h2, add_zero, add_zero,
        add_zero]
      rw [h1] at hn
      exact Bool.not_eq_false _ ▸ hn
    have := chk_sigX hA he
    rw [chk_single] at this
    simp at this
  rcases u with ⟨r, h, x | y⟩ | i
  · by_cases hr : r = (true, b)
    · subst hr
      exact key (by rw [rgF_single, ite_eq_right (by simp)])
    · have hu' : r = (false, b) ∧ h = b := by simpa [mem_regP, inP, hr] using hu
      obtain ⟨rfl, rfl⟩ := hu'
      obtain ⟨h1, h2⟩ := cl_att h h x a
      have h3 := (cl_eq_zero_iff _).mpr (hA (false, h) h)
      rw [rgF_single, ite_eq_left rfl, ev_inl, ite_eq_left rfl, h2 rfl] at h3
      have h4 := dec_attempt x _ h3
      rw [ite_eq_left rfl] at h1
      rw [← h1, ← dec_eq_testBit] at h4
      rw [errP, rgF_single, rgF_single, ite_eq_left rfl, ite_eq_right (by simp), gtF_single_inl,
        eres_zero, einn_zero, ea_inl, ite_eq_left rfl, add_zero, add_zero, h4]
      rfl
  · have hr : r = (true, b) := by simpa [mem_regP, inP] using hu
    subst hr
    exact key (by rw [rgF_single, ite_eq_right (by simp)])
  · exact key (rgF_single_inr _ _ _)

/-- Two faults which make a preparation rectangle incorrect are a pair of its locations. -/
theorem support_mem_regP {b : Bool} {f : UL → Fault} (hf : ∀ u, u ∉ regP b → f u = 0)
    (ha : Acc f) (hb : errP b f = true) (hc : #{u | f u ≠ 0} ≤ 2) :
    ({u | f u ≠ 0} : Finset UL) ∈ powersetCard 2 (regP b) ∧ #{u | f u ≠ 0} = 2 := by
  have hsub : ({u | f u ≠ 0} : Finset UL) ⊆ regP b := fun u hu => by
    by_contra h
    exact (mem_filter.mp hu).2 (hf u h)
  have h2 : #{u | f u ≠ 0} = 2 := by
    refine le_antisymm hc (Nat.succ_le_of_lt (lt_of_not_ge fun h1 => ?_))
    obtain ⟨u, hu⟩ := exists_eq_single h1
    by_cases hur : u ∈ regP b
    · rw [hu] at ha hb
      rw [errP_single hur _ ha] at hb
      simp at hb
    · rw [hf u hur, Pi.single_zero] at hu
      have hn : (.inr 0 : UL) ∈ regP b := by simp [mem_regP, inP]
      have h0 : f = Pi.single (.inr 0) 0 := by rw [hu, Pi.single_zero]
      rw [h0] at ha hb
      rw [errP_single hn _ ha] at hb
      simp at hb
  exact ⟨mem_powersetCard.mpr ⟨hsub, h2⟩, h2⟩

/-- The malignant pairs of the rectangle of a preparation in the basis `b` (`pr = true`), and of
the other rectangles, which are parts of the `CNOT` rectangle. -/
def pairsR (pr b : Bool) : Finset (Finset UL) :=
  if pr then powersetCard 2 (regP b) else malPairs

/-- **At most 37689 malignant pairs** in every rectangle. -/
theorem card_pairsR_le (pr b : Bool) : #(pairsR pr b) ≤ 37689 := by
  cases pr
  · exact card_malPairs_le
  · have h : Nat.choose 206 2 ≤ 37689 := by norm_num [Nat.choose_two_right]
    rw [pairsR, ite_eq_left rfl, card_powersetCard, card_regP]
    exact h

end AGP
