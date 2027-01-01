/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.GroupAlgebra.Tricycle.Quotient

/-!
# Single-block logicals and the monomial basis

Bounds `d_Z ≤ |G| / 2` from a single-block logical or from a symbol in the ideal of the other
two, and the monomial basis of `𝔽₂[ℤ_{2^r} × ℤ_{2^s}]`.
-/

open Finset Matrix

namespace Tricycle

/-! ### Part 1: Annihilator-quotient duality & Single-block trimming -/

section SingleBlockTrimming

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Annihilator-quotient duality in `𝔽₂[G]`: over any finite abelian group `G`, an
element `toAlg n` fails to lie in the principal ideal `(toAlg a)` if and only if there exists
`q : G → F2` annihilating `toAlg a` with `toAlg n * toAlg q ≠ 0`. -/
theorem exists_ann_mul_ne_zero_of_not_dvd {a n : G → F2}
    (hndvd : ¬ ∃ r : AddMonoidAlgebra F2 G, toAlg a * r = toAlg n) :
    ∃ q : G → F2, toAlg a * toAlg q = 0 ∧ toAlg n * toAlg q ≠ 0 := by
  classical
  by_contra hall
  push Not at hall
  have hle : LinearCode.ofCheck (circMatrix a) ≤ LinearCode.ofCheck (circMatrix n) := by
    intro q hq
    rw [LinearCode.mem_ofCheck] at hq ⊢
    have haq : toAlg a * toAlg q = 0 := by
      rw [← toAlg_circMatrix_mulVec, hq, map_zero]
    have hnq := hall q haq
    apply toAlg.injective
    rw [toAlg_circMatrix_mulVec, map_zero]
    exact hnq
  have hdual : (LinearCode.ofCheck (circMatrix n)).dual ≤
      (LinearCode.ofCheck (circMatrix a)).dual := LinearCode.dual_anti hle
  rw [LinearCode.dual_ofCheck, LinearCode.dual_ofCheck] at hdual
  have hrev_n : rev n ∈ LinearCode.ofGenerator (circMatrix n) := by
    rw [LinearCode.mem_ofGenerator]
    refine ⟨Pi.single 0 (1 : F2), ?_⟩
    rw [← Matrix.mulVec_transpose]
    refine (Function.LeftInverse.injective (g := rev) rev_rev) (toAlg.injective ?_)
    rw [rev_rev, rev_circMatrix_transpose_mulVec, toAlg_circMatrix_mulVec]
    have h1 : toAlg (rev (Pi.single 0 (1 : F2) : G → F2)) = 1 := by
      ext g
      rw [coeff_toAlg, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single]
      simp [rev, Pi.single_apply, Finsupp.single_apply, eq_comm]
    rw [h1, mul_one]
  have hmem := hdual hrev_n
  rw [LinearCode.mem_ofGenerator] at hmem
  obtain ⟨r, hr⟩ := hmem
  rw [← Matrix.mulVec_transpose] at hr
  apply hndvd
  refine ⟨toAlg (rev r), ?_⟩
  have hrev_eq := congrArg (fun t => toAlg (rev t)) hr
  simpa [rev_rev, rev_circMatrix_transpose_mulVec, toAlg_circMatrix_mulVec] using hrev_eq

theorem augAlg_eq_zero_of_not_isPrincipalTriple_twoGroup {e : ℕ}
    (he : ∀ g : G, (2 ^ e) • g = 0) {a b c : G → F2}
    (hnotP : ¬ IsPrincipalTriple (toAlg a) (toAlg b) (toAlg c)) :
    augAlg (toAlg a) = 0 ∧ augAlg (toAlg b) = 0 ∧ augAlg (toAlg c) = 0 := by
  have haug_of : ∀ x : AddMonoidAlgebra F2 G,
      (∀ u : AddMonoidAlgebra F2 G, x * u = 1 →
        IsPrincipalTriple (toAlg a) (toAlg b) (toAlg c)) → augAlg x = 0 := fun x hx => by
    by_contra h1
    have hu := isUnit_of_augAlg_eq_one_twoGroup he ((F2.eq_zero_or_eq_one _).resolve_left h1)
    obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.1 hu
    exact hnotP (hx u hu)
  refine ⟨haug_of (toAlg a) (fun u hu => ⟨toAlg a, 1, toAlg b * u, toAlg c * u, 1, 0, 0, by ring,
    by calc toAlg b = toAlg b * (toAlg a * u) := by rw [hu, mul_one]
            _ = toAlg a * (toAlg b * u) := by ring,
    by calc toAlg c = toAlg c * (toAlg a * u) := by rw [hu, mul_one]
            _ = toAlg a * (toAlg c * u) := by ring, by ring⟩),
    haug_of (toAlg b) (fun u hu => ⟨toAlg b, toAlg a * u, 1, toAlg c * u, 0, 1, 0,
    by calc toAlg a = toAlg a * (toAlg b * u) := by rw [hu, mul_one]
            _ = toAlg b * (toAlg a * u) := by ring, by ring,
    by calc toAlg c = toAlg c * (toAlg b * u) := by rw [hu, mul_one]
            _ = toAlg b * (toAlg c * u) := by ring, by ring⟩),
    haug_of (toAlg c) (fun u hu => ⟨toAlg c, toAlg a * u, toAlg b * u, 1, 0, 0, 1,
    by calc toAlg a = toAlg a * (toAlg c * u) := by rw [hu, mul_one]
            _ = toAlg c * (toAlg a * u) := by ring,
    by calc toAlg b = toAlg b * (toAlg c * u) := by rw [hu, mul_one]
            _ = toAlg c * (toAlg b * u) := by ring, by ring, by ring⟩)⟩

private theorem zDistance_le_half_card_of_single_block_zero_twoGroup [DecidableEq G] {e : ℕ}
    (he : ∀ g : G, (2 ^ e) • g = 0) {a b c : G → F2}
    (hnotP : ¬ IsPrincipalTriple (toAlg a) (toAlg b) (toAlg c))
    {q : G → F2} (haq : toAlg a * toAlg q = 0)
    (hqNot : ofBlks (rev q) 0 0 ∉ (groupCode a b c).C_Z) :
    (groupCode a b c).zDistance ≤ (Fintype.card G / 2 : ℕ) := by
  obtain ⟨ha0, hb0, hc0⟩ := augAlg_eq_zero_of_not_isPrincipalTriple_twoGroup he hnotP
  have htrim_bound : ∀ r : G → F2, toAlg a * toAlg r = 0 →
      ofBlks (rev (trimVec r)) 0 0 ∉ (groupCode a b c).C_Z →
      (groupCode a b c).zDistance ≤ (Fintype.card G / 2 : ℕ) := fun r har hnot => by
    obtain ⟨ε, hε⟩ := toAlg_trimVec r
    have hat : toAlg a * toAlg (trimVec r) = 0 := by
      rw [hε, mul_add, har, zero_add, mul_smul_comm, mul_socleAlg, ha0, zero_smul, smul_zero]
    have hX := ofBlks_mem_C_X_dual_zero _ b c hat
    have hwt : hammingNorm (ofBlks (rev (trimVec r)) 0 0) = hammingNorm (trimVec r) := by
      rw [hammingNorm_eq_sum_blk, blk_ofBlks_zero, blk_ofBlks_one, blk_ofBlks_two,
        hammingNorm_zero, add_zero, add_zero, hammingNorm_rev]
    exact (CSSCode.zDistance_le hX hnot).trans
      (by rw [hwt]; exact_mod_cast hammingNorm_trimVec_le r)
  by_cases hB0 : ∃ r : AddMonoidAlgebra F2 G, r ≠ 0 ∧
      ∃ u v w : AddMonoidAlgebra F2 G,
        r = toAlg c * u + toAlg b * w ∧
        (0 : AddMonoidAlgebra F2 G) = toAlg c * v + toAlg a * w ∧
        (0 : AddMonoidAlgebra F2 G) = toAlg a * u + toAlg b * v
  · obtain ⟨r, hrne, u, v, w, h0, h1, h2⟩ := hB0
    obtain ⟨s, hs⟩ := socleAlg_mem_ideal_of_ne_zero he hrne
    refine htrim_bound q haq (fun hmem => hqNot ?_)
    obtain ⟨ε, hε⟩ := toAlg_trimVec q
    rcases F2.eq_zero_or_eq_one ε with hε0 | hε1
    · have hEq : trimVec q = q := toAlg.injective (by simpa [hε0] using hε)
      simpa [hEq] using hmem
    · have hmem' : ofBlks (rev (trimVec q)) (rev 0) (rev 0) ∈ (groupCode a b c).C_Z := by
        simpa [rev_zero] using hmem
      obtain ⟨u', v', w', hu', hv', hw'⟩ := (ofBlks_rev_mem_C_Z _ _ _).1 hmem'
      rw [hε, hε1, one_smul] at hu'
      simp only [map_zero] at hv' hw'
      have hq_mem : ofBlks (rev q) (rev 0) (rev 0) ∈ (groupCode a b c).C_Z := by
        rw [ofBlks_rev_mem_C_Z _ _ _]
        refine ⟨u' + s * u, v' + s * v, w' + s * w, ?_, ?_, ?_⟩
        · calc toAlg q = (toAlg q + socleAlg G) + socleAlg G := by
                  rw [add_assoc, add_self_addMonoidAlgebra, add_zero]
            _ = (toAlg c * u' + toAlg b * w') + (toAlg c * u + toAlg b * w) * s := by
                  rw [hu', ← hs, h0]
            _ = toAlg c * (u' + s * u) + toAlg b * (w' + s * w) := by ring
        · simp only [map_zero]
          grind
        · simp only [map_zero]
          grind
      simpa [rev_zero] using hq_mem
  · push Not at hB0
    have hex : ∃ r : G → F2, toAlg a * toAlg r = 0 ∧ toAlg r ≠ 0 ∧ toAlg r ≠ socleAlg G := by
      by_contra hnone
      push Not at hnone
      have hdvd_of : ∀ x : G → F2, augAlg (toAlg x) = 0 →
          ∃ s : AddMonoidAlgebra F2 G, toAlg a * s = toAlg x := fun x hx0 => by
        by_contra hndvd
        obtain ⟨r, har, hxr⟩ := exists_ann_mul_ne_zero_of_not_dvd hndvd
        by_cases hr0 : toAlg r = 0
        · rw [hr0, mul_zero] at hxr; exact hxr rfl
        · have hrs := hnone r har hr0
          rw [hrs, mul_socleAlg, hx0, zero_smul] at hxr
          exact hxr rfl
      obtain ⟨sb, hsb⟩ := hdvd_of b hb0
      obtain ⟨sc, hsc⟩ := hdvd_of c hc0
      exact hnotP ⟨toAlg a, 1, sb, sc, 1, 0, 0, by ring, hsb.symm, hsc.symm, by ring⟩
    obtain ⟨r, har, hr0, hrs⟩ := hex
    refine htrim_bound r har (fun hmem => ?_)
    have hmem' : ofBlks (rev (trimVec r)) (rev 0) (rev 0) ∈ (groupCode a b c).C_Z := by
      simpa [rev_zero] using hmem
    obtain ⟨u, v, w, h0, h1, h2⟩ := (ofBlks_rev_mem_C_Z _ _ _).1 hmem'
    have htz : toAlg (trimVec r) ≠ 0 := by
      obtain ⟨ε, hε⟩ := toAlg_trimVec r
      rw [hε]
      rcases F2.eq_zero_or_eq_one ε with rfl | rfl
      · simpa using hr0
      · intro hsum
        apply hrs
        calc toAlg r = (toAlg r + socleAlg G) + socleAlg G := by
                rw [add_assoc, add_self_addMonoidAlgebra, add_zero]
          _ = socleAlg G := by rw [one_smul] at hsum; rw [hsum, zero_add]
    exact hB0 (toAlg (trimVec r)) htz u v w h0 (by simpa using h1) (by simpa using h2)

/-- Single-block trimming theorem (all finite abelian 2-groups `G`):
for every finite abelian 2-group `G` and *every* non-principal triple `(a, b, c)` over
`𝔽₂[G]`, if *any* single-block nontrivial `Z`-logical exists (of arbitrary weight), then
`(groupCode a b c).zDistance ≤ |G| / 2`. -/
theorem zDistance_le_half_card_of_exists_single_block_twoGroup [DecidableEq G] {e : ℕ}
    (he : ∀ g : G, (2 ^ e) • g = 0) {a b c : G → F2}
    (hnotP : ¬ IsPrincipalTriple (toAlg a) (toAlg b) (toAlg c))
    (hsingle :
      (∃ q : G → F2, toAlg a * toAlg q = 0 ∧ ofBlks (rev q) 0 0 ∉ (groupCode a b c).C_Z) ∨
      (∃ q : G → F2, toAlg b * toAlg q = 0 ∧ ofBlks 0 (rev q) 0 ∉ (groupCode a b c).C_Z) ∨
      (∃ q : G → F2, toAlg c * toAlg q = 0 ∧ ofBlks 0 0 (rev q) ∉ (groupCode a b c).C_Z)) :
    (groupCode a b c).zDistance ≤ (Fintype.card G / 2 : ℕ) := by
  rcases hsingle with ⟨q, haq, hnot⟩ | ⟨q, hbq, hnot⟩ | ⟨q, hcq, hnot⟩
  · exact zDistance_le_half_card_of_single_block_zero_twoGroup he hnotP haq hnot
  · rw [← zDistance_groupCode_swap01]
    have hnotP' : ¬ IsPrincipalTriple (toAlg b) (toAlg a) (toAlg c) := fun h => hnotP <| by
      obtain ⟨g, sa, sb, sc, ra, rb, rc, h1, h2, h3, h4⟩ := h
      exact ⟨g, sb, sa, sc, rb, ra, rc, h2, h1, h3, by rw [← h4]; ring⟩
    refine zDistance_le_half_card_of_single_block_zero_twoGroup he hnotP' hbq (fun hmem => hnot ?_)
    have hmem' : ofBlks (rev q) (rev 0) (rev 0) ∈ (groupCode b a c).C_Z := by
      simpa [rev_zero] using hmem
    obtain ⟨u, v, w, h0, h1, h2⟩ := (ofBlks_rev_mem_C_Z _ _ _).1 hmem'
    have hres : ofBlks (rev 0) (rev q) (rev 0) ∈ (groupCode a b c).C_Z := by
      rw [ofBlks_rev_mem_C_Z _ _ _]
      exact ⟨v, u, w, h1, h0, by rw [add_comm]; exact h2⟩
    simpa [rev_zero] using hres
  · rw [← zDistance_groupCode_swap02]
    have hnotP' : ¬ IsPrincipalTriple (toAlg c) (toAlg b) (toAlg a) := fun h => hnotP <| by
      obtain ⟨g, sa, sb, sc, ra, rb, rc, h1, h2, h3, h4⟩ := h
      exact ⟨g, sc, sb, sa, rc, rb, ra, h3, h2, h1, by rw [← h4]; ring⟩
    refine zDistance_le_half_card_of_single_block_zero_twoGroup he hnotP' hcq (fun hmem => hnot ?_)
    have hmem' : ofBlks (rev q) (rev 0) (rev 0) ∈ (groupCode c b a).C_Z := by
      simpa [rev_zero] using hmem
    obtain ⟨u, v, w, h0, h1, h2⟩ := (ofBlks_rev_mem_C_Z _ _ _).1 hmem'
    have hres : ofBlks (rev 0) (rev 0) (rev q) ∈ (groupCode a b c).C_Z := by
      rw [ofBlks_rev_mem_C_Z _ _ _]
      exact ⟨u, w, v, h2, by rw [add_comm]; exact h1, h0⟩
    simpa [rev_zero] using hres

end SingleBlockTrimming

/-! ### Part 2: 2-generated ideal half-order bound (all finite abelian 2-groups) -/

section TwoGeneratedIdeal

variable {G : Type*} [AddCommGroup G] [Fintype G]

private theorem exists_single_block_zero_of_c_mem_ideal_ab [DecidableEq G] {e : ℕ}
    (he : ∀ g : G, (2 ^ e) • g = 0) {a b c : G → F2}
    (hnotP : ¬ IsPrincipalTriple (toAlg a) (toAlg b) (toAlg c))
    {r s : AddMonoidAlgebra F2 G} (hc : toAlg c = r * toAlg a + s * toAlg b) :
    ∃ q : G → F2, toAlg a * toAlg q = 0 ∧ ofBlks (rev q) 0 0 ∉ (groupCode a b c).C_Z := by
  obtain ⟨ha0, hb0, _⟩ := augAlg_eq_zero_of_not_isPrincipalTriple_twoGroup he hnotP
  by_contra hnone
  push Not at hnone
  have hstep : ∀ q : AddMonoidAlgebra F2 G, toAlg a * q = 0 →
      ∃ w' : AddMonoidAlgebra F2 G, toAlg a * w' = 0 ∧ q = toAlg b * w' := by
    intro q haq
    have hmem : ofBlks (rev (toAlg.symm q)) (rev 0) (rev 0) ∈ (groupCode a b c).C_Z := by
      simpa [rev_zero] using hnone (toAlg.symm q) (by simpa using haq)
    obtain ⟨u, v, w, h0, h1, h2⟩ := (ofBlks_rev_mem_C_Z _ _ _).1 hmem
    simp only [toAlg.apply_symm_apply, map_zero] at h0 h1 h2
    refine ⟨r * v + s * u + w, ?_, ?_⟩
    · calc toAlg a * (r * v + s * u + w)
          = (r * toAlg a + s * toAlg b) * v + toAlg a * w + s * (toAlg a * u + toAlg b * v) := by
              have h2s : s * (toAlg b * v) + s * (toAlg b * v) = 0 := add_self_addMonoidAlgebra _
              calc toAlg a * (r * v + s * u + w)
                  = toAlg a * (r * v + s * u + w) + (s * (toAlg b * v) + s * (toAlg b * v)) := by
                      rw [h2s, add_zero]
                _ = (r * toAlg a + s * toAlg b) * v + toAlg a * w +
                      s * (toAlg a * u + toAlg b * v) := by ring
        _ = (toAlg c * v + toAlg a * w) + s * (toAlg a * u + toAlg b * v) := by rw [← hc]
        _ = 0 := by rw [← h1, ← h2, mul_zero, add_zero]
    · calc q = toAlg c * u + toAlg b * w := h0
        _ = (r * toAlg a + s * toAlg b) * u + toAlg b * w := by rw [hc]
        _ = r * (toAlg a * u + toAlg b * v) + toAlg b * (r * v + s * u + w) := by
            have h2r : r * (toAlg b * v) + r * (toAlg b * v) = 0 := add_self_addMonoidAlgebra _
            calc (r * toAlg a + s * toAlg b) * u + toAlg b * w
                = (r * toAlg a + s * toAlg b) * u + toAlg b * w +
                    (r * (toAlg b * v) + r * (toAlg b * v)) := by rw [h2r, add_zero]
              _ = r * (toAlg a * u + toAlg b * v) + toAlg b * (r * v + s * u + w) := by ring
        _ = toAlg b * (r * v + s * u + w) := by rw [← h2, mul_zero, zero_add]
  have hpow : ∀ k : ℕ, ∀ q : AddMonoidAlgebra F2 G, toAlg a * q = 0 →
      ∃ w' : AddMonoidAlgebra F2 G, toAlg a * w' = 0 ∧ q = (toAlg b) ^ k * w' := by
    intro k
    induction k with
    | zero => intro q haq; exact ⟨q, haq, by simp⟩
    | succ k ih =>
      intro q haq
      obtain ⟨w1, haw1, hq1⟩ := ih q haq
      obtain ⟨w2, haw2, hw1⟩ := hstep w1 haw1
      exact ⟨w2, haw2, by rw [hq1, hw1, pow_succ, mul_assoc]⟩
  have hsoc_ann : toAlg a * socleAlg G = 0 := by rw [mul_socleAlg, ha0, zero_smul]
  obtain ⟨w', _, hsoc_eq⟩ := hpow (2 ^ e) (socleAlg G) hsoc_ann
  rw [pow_two_pow_eq_zero_of_augAlg_eq_zero he hb0, zero_mul] at hsoc_eq
  have h10 := congrArg (fun x : AddMonoidAlgebra F2 G => x.coeff (0 : G)) hsoc_eq
  rw [coeff_socleAlg, AddMonoidAlgebra.coeff_zero] at h10
  exact one_ne_zero h10

/-- 2-generated ideal half-order bound (all finite abelian 2-groups `G`):
for every finite abelian 2-group `G` (of arbitrary rank) and *every* non-principal triple
`(a, b, c)` over `𝔽₂[G]` in which one symbol lies in the ideal generated by the other two
(`c ∈ (a, b) ∨ b ∈ (a, c) ∨ a ∈ (b, c)`), `(groupCode a b c).zDistance ≤ |G| / 2`. -/
theorem zDistance_le_half_card_of_mem_ideal_two_twoGroup [DecidableEq G] {e : ℕ}
    (he : ∀ g : G, (2 ^ e) • g = 0) {a b c : G → F2}
    (hnotP : ¬ IsPrincipalTriple (toAlg a) (toAlg b) (toAlg c))
    (hmem2 :
      (∃ r s : AddMonoidAlgebra F2 G, toAlg c = r * toAlg a + s * toAlg b) ∨
      (∃ r s : AddMonoidAlgebra F2 G, toAlg b = r * toAlg a + s * toAlg c) ∨
      (∃ r s : AddMonoidAlgebra F2 G, toAlg a = r * toAlg b + s * toAlg c)) :
    (groupCode a b c).zDistance ≤ (Fintype.card G / 2 : ℕ) := by
  rcases hmem2 with ⟨r, s, hc⟩ | ⟨r, s, hb⟩ | ⟨r, s, ha⟩
  · exact zDistance_le_half_card_of_exists_single_block_twoGroup he hnotP
      (Or.inl (exists_single_block_zero_of_c_mem_ideal_ab he hnotP hc))
  · have hswap : (groupCode c a b).zDistance = (groupCode a b c).zDistance := by
      rw [← zDistance_groupCode_swap02 c a b, zDistance_groupCode_swap01 a b c]
    have hnotP' : ¬ IsPrincipalTriple (toAlg c) (toAlg a) (toAlg b) := fun h => hnotP <| by
      obtain ⟨g, sc, sa, sb, rc, ra, rb, h1, h2, h3, h4⟩ := h
      exact ⟨g, sa, sb, sc, ra, rb, rc, h2, h3, h1, by rw [← h4]; ring⟩
    rw [← hswap]
    have hb' : toAlg b = s * toAlg c + r * toAlg a := by rw [hb, add_comm]
    exact zDistance_le_half_card_of_exists_single_block_twoGroup he hnotP'
      (Or.inl (exists_single_block_zero_of_c_mem_ideal_ab he hnotP' hb'))
  · have hswap : (groupCode c b a).zDistance = (groupCode a b c).zDistance :=
      zDistance_groupCode_swap02 a b c
    rw [← hswap]
    have hnotP' : ¬ IsPrincipalTriple (toAlg c) (toAlg b) (toAlg a) := fun h => hnotP <| by
      obtain ⟨g, sc, sb, sa, rc, rb, ra, h1, h2, h3, h4⟩ := h
      exact ⟨g, sa, sb, sc, ra, rb, rc, h3, h2, h1, by rw [← h4]; ring⟩
    have ha' : toAlg a = s * toAlg c + r * toAlg b := by rw [ha, add_comm]
    exact zDistance_le_half_card_of_exists_single_block_twoGroup he hnotP'
      (Or.inl (exists_single_block_zero_of_c_mem_ideal_ab he hnotP' ha'))

end TwoGeneratedIdeal

/-! ### Part 3: Newton-weight valuation theorem & Half-order bound on `ℤ_{2^r} × ℤ_{2^s}` -/

section TwoGenTwoGroup

private theorem uGen2_pow_eq_zero_of_ge {r s i : ℕ} [NeZero (2 ^ r)] [NeZero (2 ^ s)]
    (hi : 2 ^ r ≤ i) : (uGen F2 r s) ^ i = 0 := by
  rw [← Nat.add_sub_of_le hi, pow_add, uGen_pow_eq_zero (CharTwo.two_eq_zero : (2 : F2) = 0),
    zero_mul]

private theorem vGen2_pow_eq_zero_of_ge {r s j : ℕ} [NeZero (2 ^ r)] [NeZero (2 ^ s)]
    (hj : 2 ^ s ≤ j) : (vGen F2 r s) ^ j = 0 := by
  rw [← Nat.add_sub_of_le hj, pow_add, vGen_pow_eq_zero (CharTwo.two_eq_zero : (2 : F2) = 0),
    zero_mul]

noncomputable def uvEquiv (r s : ℕ) [NeZero (2 ^ r)] [NeZero (2 ^ s)] :
    (Fin (2 ^ r) × Fin (2 ^ s) → F2) ≃ₗ[F2] AddMonoidAlgebra F2 (Pab r s) :=
  LinearEquiv.ofBijective (uvBasisMap F2 r s)
    (uvBasisMap_bijective (CharTwo.two_eq_zero : (2 : F2) = 0) r s)

theorem uvEquiv_mul_eq (r s : ℕ) [NeZero (2 ^ r)] [NeZero (2 ^ s)]
    (f g : Fin (2 ^ r) × Fin (2 ^ s) → F2) :
    uvEquiv r s f * uvEquiv r s g =
      uvEquiv r s (fun p =>
        ∑ q : Fin (2 ^ r) × Fin (2 ^ s),
          if h : q.1.val ≤ p.1.val ∧ q.2.val ≤ p.2.val then
            f q * g (⟨p.1.val - q.1.val, by omega⟩, ⟨p.2.val - q.2.val, by omega⟩)
          else 0) := by
  change (∑ q : Fin (2 ^ r) × Fin (2 ^ s),
    f q • ((uGen F2 r s) ^ q.1.val * (vGen F2 r s) ^ q.2.val)) *
      (∑ t : Fin (2 ^ r) × Fin (2 ^ s), g t • ((uGen F2 r s) ^ t.1.val * (vGen F2 r s) ^ t.2.val)) =
      ∑ p : Fin (2 ^ r) × Fin (2 ^ s),
        (∑ q : Fin (2 ^ r) × Fin (2 ^ s),
          if h : q.1.val ≤ p.1.val ∧ q.2.val ≤ p.2.val then
            f q * g (⟨p.1.val - q.1.val, by omega⟩, ⟨p.2.val - q.2.val, by omega⟩)
          else 0) • ((uGen F2 r s) ^ p.1.val * (vGen F2 r s) ^ p.2.val)
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_smul_comm]
  have hmul_mon : ∀ (q t : Fin (2 ^ r) × Fin (2 ^ s)),
      (uGen F2 r s) ^ q.1.val * (vGen F2 r s) ^ q.2.val *
        ((uGen F2 r s) ^ t.1.val * (vGen F2 r s) ^ t.2.val) =
      (uGen F2 r s) ^ (q.1.val + t.1.val) * (vGen F2 r s) ^ (q.2.val + t.2.val) := fun q t => by
    rw [pow_add, pow_add]; ring
  simp_rw [hmul_mon, Finset.sum_smul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hlhs : ∑ t : Fin (2 ^ r) × Fin (2 ^ s),
      (f q * g t) • ((uGen F2 r s) ^ (q.1.val + t.1.val) * (vGen F2 r s) ^ (q.2.val + t.2.val)) =
      ∑ t ∈ Finset.univ.filter (fun t : Fin (2 ^ r) × Fin (2 ^ s) =>
        q.1.val + t.1.val < 2 ^ r ∧ q.2.val + t.2.val < 2 ^ s),
      (f q * g t) • ((uGen F2 r s) ^ (q.1.val + t.1.val) * (vGen F2 r s) ^ (q.2.val + t.2.val)) :=
        by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun t _ ht => ?_
    rw [Finset.mem_filter] at ht; push Not at ht
    by_cases h1 : q.1.val + t.1.val < 2 ^ r
    · have h2 : 2 ^ s ≤ q.2.val + t.2.val := by have := ht (Finset.mem_univ t) h1; omega
      rw [vGen2_pow_eq_zero_of_ge h2, mul_zero, smul_zero]
    · have h1' : 2 ^ r ≤ q.1.val + t.1.val := by omega
      rw [uGen2_pow_eq_zero_of_ge h1', zero_mul, smul_zero]
  have hrhs : ∑ p : Fin (2 ^ r) × Fin (2 ^ s),
      (if h : q.1.val ≤ p.1.val ∧ q.2.val ≤ p.2.val then
        f q * g (⟨p.1.val - q.1.val, by omega⟩, ⟨p.2.val - q.2.val, by omega⟩)
      else 0) • ((uGen F2 r s) ^ p.1.val * (vGen F2 r s) ^ p.2.val) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin (2 ^ r) × Fin (2 ^ s) =>
        q.1.val ≤ p.1.val ∧ q.2.val ≤ p.2.val),
      (if h : q.1.val ≤ p.1.val ∧ q.2.val ≤ p.2.val then
        f q * g (⟨p.1.val - q.1.val, by omega⟩, ⟨p.2.val - q.2.val, by omega⟩)
      else 0) • ((uGen F2 r s) ^ p.1.val * (vGen F2 r s) ^ p.2.val) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp => ?_
    rw [Finset.mem_filter] at hp
    have hnot : ¬ (q.1.val ≤ p.1.val ∧ q.2.val ≤ p.2.val) := fun h => hp ⟨Finset.mem_univ p, h⟩
    simp only [hnot, ↓reduceDIte, zero_smul]
  rw [hlhs, hrhs]
  refine Finset.sum_bij (fun t ht =>
    (⟨q.1.val + t.1.val, (Finset.mem_filter.1 ht).2.1⟩,
      ⟨q.2.val + t.2.val, (Finset.mem_filter.1 ht).2.2⟩)) ?_ ?_ ?_ ?_
  · intro t ht
    have h := (Finset.mem_filter.1 ht).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    dsimp only; exact ⟨by omega, by omega⟩
  · intro t₁ _ t₂ _ heq
    have h1 := congrArg (fun p : Fin (2 ^ r) × Fin (2 ^ s) => p.1.val) heq
    have h2 := congrArg (fun p : Fin (2 ^ r) × Fin (2 ^ s) => p.2.val) heq
    dsimp only at h1 h2; ext <;> omega
  · intro p hp
    have h := (Finset.mem_filter.1 hp).2
    refine ⟨(⟨p.1.val - q.1.val, by omega⟩, ⟨p.2.val - q.2.val, by omega⟩),
      Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp only; exact ⟨by omega, by omega⟩⟩, ?_⟩
    ext <;> dsimp only <;> omega
  · intro t ht
    have h := (Finset.mem_filter.1 ht).2
    have hcond : q.1.val ≤ q.1.val + t.1.val ∧ q.2.val ≤ q.2.val + t.2.val := ⟨by omega, by omega⟩
    dsimp only
    split_ifs
    have ht_eq : (⟨q.1.val + t.1.val - q.1.val, by omega⟩,
        ⟨q.2.val + t.2.val - q.2.val, by omega⟩) = t := by
      ext <;> dsimp only <;> omega
    rw [ht_eq]

private theorem pow_one_add_two_pow_sub_one {R : Type*} [CommRing R] (h2 : (2 : R) = 0)
    (T : R) (k : ℕ) :
    (1 + T) ^ (2 ^ k - 1) = ∑ i ∈ Finset.range (2 ^ k), T ^ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hexp : 2 ^ (k + 1) - 1 = (2 ^ k - 1) + 2 ^ k := by rw [pow_succ]; omega
    rw [hexp, pow_add, ih, pow_two_pow_add_charTwo h2, one_pow, mul_add, mul_one,
      Finset.sum_mul, pow_succ, mul_two, Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← pow_add, add_comm]

noncomputable def normSnd (r s : ℕ) [NeZero (2 ^ s)] : AddMonoidAlgebra F2 (Pab r s) :=
  ∑ y : ZMod (2 ^ s), AddMonoidAlgebra.single ((0 : ZMod (2 ^ r)), y) (1 : F2)

noncomputable def normFst (r s : ℕ) [NeZero (2 ^ r)] : AddMonoidAlgebra F2 (Pab r s) :=
  ∑ x : ZMod (2 ^ r), AddMonoidAlgebra.single (x, (0 : ZMod (2 ^ s))) (1 : F2)

theorem normSnd_eq_vGen2_pow (r s : ℕ) [NeZero (2 ^ r)] [NeZero (2 ^ s)] :
    normSnd r s = (vGen F2 r s) ^ (2 ^ s - 1) := by
  rw [vGen, pow_one_add_two_pow_sub_one two_eq_zero_addMonoidAlgebra]
  dsimp only [normSnd]
  symm
  refine Finset.sum_bij (fun (i : ℕ) _ => (i : ZMod (2 ^ s))) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro i₁ hi₁ i₂ hi₂ heq
    have h1 := Finset.mem_range.1 hi₁
    have h2 := Finset.mem_range.1 hi₂
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
    exact hv
  · intro y _; exact ⟨y.val, Finset.mem_range.2 y.val_lt, ZMod.natCast_zmod_val y⟩
  · intro i _
    rw [AddMonoidAlgebra.single_pow, one_pow]
    congr 1; ext
    · simp [Prod.smul_mk]
    · simp [Prod.smul_mk, nsmul_eq_mul]

theorem normFst_eq_uGen2_pow (r s : ℕ) [NeZero (2 ^ r)] [NeZero (2 ^ s)] :
    normFst r s = (uGen F2 r s) ^ (2 ^ r - 1) := by
  rw [uGen, pow_one_add_two_pow_sub_one two_eq_zero_addMonoidAlgebra]
  dsimp only [normFst]
  symm
  refine Finset.sum_bij (fun (i : ℕ) _ => (i : ZMod (2 ^ r))) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro i₁ hi₁ i₂ hi₂ heq
    have h1 := Finset.mem_range.1 hi₁
    have h2 := Finset.mem_range.1 hi₂
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
    exact hv
  · intro x _; exact ⟨x.val, Finset.mem_range.2 x.val_lt, ZMod.natCast_zmod_val x⟩
  · intro i _
    rw [AddMonoidAlgebra.single_pow, one_pow]
    congr 1; ext
    · simp [Prod.smul_mk, nsmul_eq_mul]
    · simp [Prod.smul_mk]

theorem normSnd_eq_uvEquiv (r s : ℕ) [NeZero (2 ^ r)] [NeZero (2 ^ s)] :
    normSnd r s = uvEquiv r s (fun p =>
      if p.1.val = 0 ∧ p.2.val = 2 ^ s - 1 then 1 else 0) := by
  have hr0 : 0 < 2 ^ r := Nat.pow_pos (by omega)
  have hs0 : 2 ^ s - 1 < 2 ^ s := Nat.sub_lt (Nat.pow_pos (by omega)) (by omega)
  let p0 : Fin (2 ^ r) × Fin (2 ^ s) := (⟨0, hr0⟩, ⟨2 ^ s - 1, hs0⟩)
  rw [normSnd_eq_vGen2_pow]
  change (vGen F2 r s) ^ (2 ^ s - 1) = ∑ p : Fin (2 ^ r) × Fin (2 ^ s),
    (if p.1.val = 0 ∧ p.2.val = 2 ^ s - 1 then (1 : F2) else 0) •
      ((uGen F2 r s) ^ p.1.val * (vGen F2 r s) ^ p.2.val)
  rw [Finset.sum_eq_single p0]
  · simp [p0]
  · intro p _ hp
    have hnot : ¬ (p.1.val = 0 ∧ p.2.val = 2 ^ s - 1) := fun h =>
      hp (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
    simp only [hnot, ↓reduceIte, zero_smul]
  · simp

theorem augAlg_uvEquiv (r s : ℕ) [NeZero (2 ^ r)] [NeZero (2 ^ s)]
    (f : Fin (2 ^ r) × Fin (2 ^ s) → F2) :
    augAlg (uvEquiv r s f) = f (⟨0, Nat.pow_pos (by omega)⟩, ⟨0, Nat.pow_pos (by omega)⟩) := by
  have haug_u : augAlg (uGen F2 r s) = 0 := by
    rw [uGen, augAlg_add, augAlg_one, augAlg_single]; decide
  have haug_v : augAlg (vGen F2 r s) = 0 := by
    rw [vGen, augAlg_add, augAlg_one, augAlg_single]; decide
  let p0 : Fin (2 ^ r) × Fin (2 ^ s) :=
    (⟨0, Nat.pow_pos (by omega)⟩, ⟨0, Nat.pow_pos (by omega)⟩)
  change augAlg (∑ p : Fin (2 ^ r) × Fin (2 ^ s),
    f p • ((uGen F2 r s) ^ p.1.val * (vGen F2 r s) ^ p.2.val)) = f p0
  rw [augAlg_sum, Finset.sum_eq_single p0]
  · simp only [p0, pow_zero, mul_one, augAlg_smul, augAlg_one, mul_one]
  · intro p _ hp
    have hne : p.1.val ≠ 0 ∨ p.2.val ≠ 0 := by
      by_contra hall; push Not at hall
      exact hp (Prod.ext (Fin.ext hall.1) (Fin.ext hall.2))
    rw [augAlg_smul, augAlg_mul, augAlg_pow, augAlg_pow, haug_u, haug_v]
    rcases hne with h1 | h2
    · rw [zero_pow h1, zero_mul, mul_zero]
    · rw [zero_pow h2, mul_zero, mul_zero]
  · simp

/-- `valFst f` is the smallest `i < 2 ^ r` with `f (i, 0) ≠ 0`, or `2 ^ r` if none exists. -/
noncomputable def valFst {r s : ℕ} (f : Fin (2 ^ r) × Fin (2 ^ s) → F2) : ℕ :=
  let S := Finset.univ.filter fun i : Fin (2 ^ r) =>
    f (i, ⟨0, Nat.pow_pos (by omega)⟩) ≠ 0
  if h : S.Nonempty then (S.image Fin.val).min' (h.image _) else 2 ^ r

/-- `valSnd f` is the smallest `j < 2 ^ s` with `f (0, j) ≠ 0`, or `2 ^ s` if none exists. -/
noncomputable def valSnd {r s : ℕ} (f : Fin (2 ^ r) × Fin (2 ^ s) → F2) : ℕ :=
  let S := Finset.univ.filter fun j : Fin (2 ^ s) =>
    f (⟨0, Nat.pow_pos (by omega)⟩, j) ≠ 0
  if h : S.Nonempty then (S.image Fin.val).min' (h.image _) else 2 ^ s

theorem valFst_le {r s : ℕ} (f : Fin (2 ^ r) × Fin (2 ^ s) → F2) :
    valFst f ≤ 2 ^ r := by
  dsimp only [valFst]
  split_ifs with h
  · obtain ⟨i, _, hi⟩ := Finset.mem_image.1 (Finset.min'_mem _ (h.image Fin.val))
    rw [← hi]; exact le_of_lt i.isLt
  · exact le_rfl

private theorem valFst_le_of_ne_zero {r s : ℕ} {f : Fin (2 ^ r) × Fin (2 ^ s) → F2}
    {i : Fin (2 ^ r)} (hi : f (i, ⟨0, Nat.pow_pos (by omega)⟩) ≠ 0) :
    valFst f ≤ i.val := by
  dsimp only [valFst]
  have hmem : i ∈ Finset.univ.filter (fun i : Fin (2 ^ r) =>
      f (i, ⟨0, Nat.pow_pos (by omega)⟩) ≠ 0) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩
  have hne : (Finset.univ.filter (fun i : Fin (2 ^ r) =>
      f (i, ⟨0, Nat.pow_pos (by omega)⟩) ≠ 0)).Nonempty := ⟨i, hmem⟩
  simp only [hne, ↓reduceDIte]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem Fin.val hmem)

theorem valSnd_le_of_ne_zero {r s : ℕ} {f : Fin (2 ^ r) × Fin (2 ^ s) → F2}
    {j : Fin (2 ^ s)} (hj : f (⟨0, Nat.pow_pos (by omega)⟩, j) ≠ 0) :
    valSnd f ≤ j.val := by
  dsimp only [valSnd]
  have hmem : j ∈ Finset.univ.filter (fun j : Fin (2 ^ s) =>
      f (⟨0, Nat.pow_pos (by omega)⟩, j) ≠ 0) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩
  have hne : (Finset.univ.filter (fun j : Fin (2 ^ s) =>
      f (⟨0, Nat.pow_pos (by omega)⟩, j) ≠ 0)).Nonempty := ⟨j, hmem⟩
  simp only [hne, ↓reduceDIte]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem Fin.val hmem)

theorem valFst_spec {r s : ℕ} {f : Fin (2 ^ r) × Fin (2 ^ s) → F2}
    (hlt : valFst f < 2 ^ r) :
    f (⟨valFst f, hlt⟩, ⟨0, Nat.pow_pos (by omega)⟩) ≠ 0 := by
  dsimp only [valFst] at hlt ⊢
  split_ifs at hlt with h
  · obtain ⟨i, hiS, hi⟩ := Finset.mem_image.1 (Finset.min'_mem _ (h.image Fin.val))
    have hi' : (Finset.image Fin.val (Finset.univ.filter fun i : Fin (2 ^ r) =>
        f (i, ⟨0, Nat.pow_pos (by omega)⟩) ≠ 0)).min' (h.image _) = i.val := hi.symm
    have hfin : (⟨(Finset.image Fin.val (Finset.univ.filter fun i : Fin (2 ^ r) =>
        f (i, ⟨0, Nat.pow_pos (by omega)⟩) ≠ 0)).min' (h.image _), hlt⟩ : Fin (2 ^ r)) = i :=
      Fin.ext hi'
    simp only [h, ↓reduceDIte]
    rw [hfin]
    exact (Finset.mem_filter.1 hiS).2
  · omega

theorem coeff_zero_of_lt_valFst {r s : ℕ} (f : Fin (2 ^ r) × Fin (2 ^ s) → F2)
    {i : Fin (2 ^ r)} (hi : i.val < valFst f) :
    f (i, ⟨0, Nat.pow_pos (by omega)⟩) = 0 := by
  by_contra hne
  have := valFst_le_of_ne_zero hne
  omega

end TwoGenTwoGroup

end Tricycle
