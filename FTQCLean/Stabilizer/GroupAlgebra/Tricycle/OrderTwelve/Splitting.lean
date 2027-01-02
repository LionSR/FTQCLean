/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.Hamming
import FTQCLean.Stabilizer.GroupAlgebra.Tricycle.OrderTwelve.GroupRing

/-!
# Tricycle codes on `V₄ × ℤ₃`: splitting and lifts

The isomorphism `𝔽₂[V₄ × ℤ₃] ≅ 𝔽₂[V₄] × 𝔽₄[V₄]` and explicit low-weight lifts.
-/

open Finset Matrix

namespace Tricycle

/-! ### Part 2: Semisimple splitting `𝔽₂[V₄ × ℤ₃] ≅ 𝔽₂[V₄] × 𝔽₄[V₄]` and block-swap symmetry -/

section RingSplitting

noncomputable def pi0 : AddMonoidAlgebra F2 V4Z3 →+* AddMonoidAlgebra F2 V4 :=
  AddMonoidAlgebra.mapDomainRingHom F2 (AddMonoidHom.fst V4 (ZMod 3))

noncomputable def pi1 : AddMonoidAlgebra F2 V4Z3 →+* AddMonoidAlgebra GF4 V4 where
  toFun r := ∑ p : V4Z3, AddMonoidAlgebra.single p.1 (f2ToF4 (r.coeff p) * omegaPow p.2)
  map_zero' := by simp
  map_one' := by
    rw [AddMonoidAlgebra.one_def]
    rw [Finset.sum_eq_single ((0 : V4), (0 : ZMod 3))]
    · rw [show ((0 : V4), (0 : ZMod 3)) = (0 : V4Z3) from rfl, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply]
      simp only [↓reduceIte, map_one, AddMonoidAlgebra.one_def]
      change AddMonoidAlgebra.single (0 : V4) (1 * omegaPow 0) = AddMonoidAlgebra.single (0 : V4) 1
      rw [omegaPow_zero, mul_one]
    · intro p _ hp
      rw [show (0 : V4Z3) = ((0 : V4), (0 : ZMod 3)) from rfl, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply]
      simp only [Ne.symm hp, ↓reduceIte, map_zero, zero_mul, AddMonoidAlgebra.single_zero]
    · simp
  map_add' r s := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, add_mul,
      AddMonoidAlgebra.single_add]
  map_mul' r s := by
    have hsum : ∀ u : AddMonoidAlgebra F2 V4Z3,
        u = ∑ p : V4Z3, AddMonoidAlgebra.single p (u.coeff p) := fun u => by
      have h := AddMonoidAlgebra.sum_coeff_single u
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp)] at h
      exact h.symm
    have hlin : ∀ t : Finset V4Z3, ∀ f : V4Z3 → AddMonoidAlgebra F2 V4Z3,
        (∑ p : V4Z3, AddMonoidAlgebra.single p.1
            (f2ToF4 ((∑ q ∈ t, f q).coeff p) * omegaPow p.2)) =
          ∑ q ∈ t, ∑ p : V4Z3, AddMonoidAlgebra.single p.1
            (f2ToF4 ((f q).coeff p) * omegaPow p.2) := fun t f => by
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, add_mul,
          AddMonoidAlgebra.single_add]
    have hsing : ∀ (q : V4Z3) (c : F2),
        (∑ p : V4Z3, AddMonoidAlgebra.single p.1
            (f2ToF4 ((AddMonoidAlgebra.single q c).coeff p) * omegaPow p.2)) =
          AddMonoidAlgebra.single q.1 (f2ToF4 c * omegaPow q.2) := fun q c => by
      rw [Finset.sum_eq_single q]
      · simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ↓reduceIte]
      · intro p _ hp
        simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Ne.symm hp, ↓reduceIte,
          map_zero, zero_mul,
          AddMonoidAlgebra.single_zero]
      · simp
    conv_lhs => rw [hsum r, hsum s, Finset.sum_mul]
    rw [hlin]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum, hlin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [AddMonoidAlgebra.single_mul_single, hsing, AddMonoidAlgebra.single_mul_single,
      Prod.fst_add, Prod.snd_add, map_mul, omegaPow_add]
    congr 1; ring

private theorem pi0_single (v : V4) (t : ZMod 3) (c : F2) :
    pi0 (AddMonoidAlgebra.single (v, t) c) = AddMonoidAlgebra.single v c := by
  simp [pi0, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]

private theorem pi1_single (v : V4) (t : ZMod 3) (c : F2) :
    pi1 (AddMonoidAlgebra.single (v, t) c) = AddMonoidAlgebra.single v (f2ToF4 c * omegaPow t) := by
  change ∑ p : V4Z3, AddMonoidAlgebra.single p.1
      (f2ToF4 ((AddMonoidAlgebra.single (v, t) c).coeff p) * omegaPow p.2) = _
  rw [Finset.sum_eq_single (v, t)]
  · simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ↓reduceIte]
  · intro p _ hp
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Ne.symm hp, ↓reduceIte,
      map_zero, zero_mul,
      AddMonoidAlgebra.single_zero]
  · simp

theorem pi0_toAlg_eq_toAlg_projOdd (f : V4Z3 → F2) :
    pi0 (toAlg f) = toAlg (projOdd f) := by
  have hf : toAlg f = ∑ p : V4Z3, AddMonoidAlgebra.single p (f p) := by
    have h := AddMonoidAlgebra.sum_coeff_single (toAlg f)
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)] at h
    conv_lhs => rw [← h]
    refine Finset.sum_congr rfl fun p _ => by rw [coeff_toAlg]
  rw [hf, map_sum]
  ext v
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, coeff_toAlg, projOdd,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single v]
  · refine Finset.sum_congr rfl fun t _ => ?_
    simp only [pi0_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ↓reduceIte]
  · intro u _ huv
    refine Finset.sum_eq_zero fun t _ => ?_
    simp only [pi0_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, huv, ↓reduceIte]
  · simp

theorem coeff_pi0_toAlg (f : V4Z3 → F2) (v : V4) :
    (pi0 (toAlg f)).coeff v = f (v, 0) + f (v, 1) + f (v, 2) := by
  rw [pi0_toAlg_eq_toAlg_projOdd, coeff_toAlg, projOdd, ZMod.sum_univ_three]

theorem coeff_pi1_toAlg (f : V4Z3 → F2) (v : V4) :
    (pi1 (toAlg f)).coeff v =
      f2ToF4 (f (v, 0)) + f2ToF4 (f (v, 1)) * GF4.ω + f2ToF4 (f (v, 2)) * (GF4.ω ^ 2) := by
  have hf : toAlg f = ∑ p : V4Z3, AddMonoidAlgebra.single p (f p) := by
    have h := AddMonoidAlgebra.sum_coeff_single (toAlg f)
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)] at h
    conv_lhs => rw [← h]
    refine Finset.sum_congr rfl fun p _ => by rw [coeff_toAlg]
  rw [hf, map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Fintype.sum_prod_type,
    Finset.sum_eq_single v]
  · rw [ZMod.sum_univ_three]
    simp only [pi1_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ↓reduceIte,
      omegaPow_zero, mul_one]
    rfl
  · intro u _ huv
    refine Finset.sum_eq_zero fun t _ => ?_
    simp only [pi1_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, huv, ↓reduceIte]
  · simp

private theorem f2_triple_eq_of_pi0_pi1 (a0 a1 a2 b0 b1 b2 : F2)
    (h0 : a0 + a1 + a2 = b0 + b1 + b2)
    (h1 : f2ToF4 a0 + f2ToF4 a1 * GF4.ω + f2ToF4 a2 * (GF4.ω ^ 2) =
      f2ToF4 b0 + f2ToF4 b1 * GF4.ω + f2ToF4 b2 * (GF4.ω ^ 2)) :
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 := by
  revert a0 a1 a2 b0 b1 b2; decide

theorem eq_of_pi0_eq_of_pi1_eq {r s : AddMonoidAlgebra F2 V4Z3}
    (h0 : pi0 r = pi0 s) (h1 : pi1 r = pi1 s) : r = s := by
  have hr : r = toAlg (fun p => r.coeff p) := by ext p; rw [coeff_toAlg]
  have hs : s = toAlg (fun p => s.coeff p) := by ext p; rw [coeff_toAlg]
  rw [hr, hs] at h0 h1 ⊢
  congr 1
  ext ⟨v, t⟩
  have c0 := congrArg (fun x => x.coeff v) h0
  have c1 := congrArg (fun x => x.coeff v) h1
  rw [coeff_pi0_toAlg, coeff_pi0_toAlg] at c0
  rw [coeff_pi1_toAlg, coeff_pi1_toAlg] at c1
  obtain ⟨e0, e1, e2⟩ := f2_triple_eq_of_pi0_pi1 _ _ _ _ _ _ c0 c1
  rcases ZMod.eq_zero_or_one_or_two t with rfl | rfl | rfl
  · exact e0
  · exact e1
  · exact e2

noncomputable def e0Alg : AddMonoidAlgebra F2 V4Z3 :=
  AddMonoidAlgebra.single ((0, 0), (0 : ZMod 3)) 1 +
    AddMonoidAlgebra.single ((0, 0), 1) 1 + AddMonoidAlgebra.single ((0, 0), 2) 1

/-- The exponent of a nonzero element of `𝔽₄` to the base `ω`. -/
def gf4Log (c : GF4) : ZMod 3 := if c = 1 then 0 else if c = GF4.ω then 1 else 2

theorem omegaPow_gf4Log {c : GF4} (hc : c ≠ 0) : omegaPow (gf4Log c) = c :=
  (by decide : ∀ c : GF4, c ≠ 0 → omegaPow (gf4Log c) = c) c hc

private noncomputable def f4ToAlg (c : GF4) : AddMonoidAlgebra F2 V4Z3 :=
  if c = 0 then 0 else AddMonoidAlgebra.single ((0, 0), gf4Log c + 1) 1 +
    AddMonoidAlgebra.single ((0, 0), gf4Log c + 2) 1

theorem pi0_e0Alg : pi0 e0Alg = 1 := by
  rw [e0Alg, map_add, map_add, pi0_single, pi0_single, pi0_single, add_self_addMonoidAlgebra,
    zero_add, Prod.mk_zero_zero, AddMonoidAlgebra.one_def]

theorem pi1_e0Alg : pi1 e0Alg = 0 := by
  rw [e0Alg, map_add, map_add, pi1_single, pi1_single, pi1_single,
    ← AddMonoidAlgebra.single_add, ← AddMonoidAlgebra.single_add]
  exact (congrArg _ (by decide)).trans (AddMonoidAlgebra.single_zero _)

private theorem pi0_f4ToAlg (c : GF4) : pi0 (f4ToAlg c) = 0 := by
  rw [f4ToAlg]
  split_ifs
  · exact map_zero _
  · rw [map_add, pi0_single, pi0_single, add_self_addMonoidAlgebra]

private theorem pi1_f4ToAlg (c : GF4) :
    pi1 (f4ToAlg c) = AddMonoidAlgebra.single (0, 0) c := by
  rw [f4ToAlg]
  split_ifs with hc
  · rw [map_zero, hc, AddMonoidAlgebra.single_zero]
  · rw [map_add, pi1_single, pi1_single, ← AddMonoidAlgebra.single_add]
    exact congrArg _ ((by decide : ∀ c : GF4, c ≠ 0 →
      f2ToF4 1 * omegaPow (gf4Log c + 1) + f2ToF4 1 * omegaPow (gf4Log c + 2) = c) c hc)

noncomputable def combineAlg (r0 : AddMonoidAlgebra F2 V4)
    (r1 : AddMonoidAlgebra GF4 V4) : AddMonoidAlgebra F2 V4Z3 :=
  (∑ v : V4, AddMonoidAlgebra.single (v, (0 : ZMod 3)) (r0.coeff v)) * e0Alg +
    ∑ v : V4, AddMonoidAlgebra.single (v, (0 : ZMod 3)) 1 * f4ToAlg (r1.coeff v)

theorem pi0_combineAlg (r0 : AddMonoidAlgebra F2 V4) (r1 : AddMonoidAlgebra GF4 V4) :
    pi0 (combineAlg r0 r1) = r0 := by
  dsimp only [combineAlg]
  rw [map_add, map_mul, map_sum, map_sum, pi0_e0Alg, mul_one]
  have h1 : (∑ v : V4, pi0 (AddMonoidAlgebra.single (v, (0 : ZMod 3)) 1 *
      f4ToAlg (r1.coeff v))) = 0 :=
    Finset.sum_eq_zero fun v _ => by rw [map_mul, pi0_f4ToAlg, mul_zero]
  rw [h1, add_zero]
  have hr : r0 = ∑ v : V4, AddMonoidAlgebra.single v (r0.coeff v) := by
    have h := AddMonoidAlgebra.sum_coeff_single r0
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)] at h
    exact h.symm
  conv_rhs => rw [hr]
  exact Finset.sum_congr rfl fun v _ => pi0_single v 0 (r0.coeff v)

theorem pi1_combineAlg (r0 : AddMonoidAlgebra F2 V4) (r1 : AddMonoidAlgebra GF4 V4) :
    pi1 (combineAlg r0 r1) = r1 := by
  dsimp only [combineAlg]
  rw [map_add, map_mul, pi1_e0Alg, mul_zero, zero_add, map_sum]
  have hr : r1 = ∑ v : V4, AddMonoidAlgebra.single v (r1.coeff v) := by
    have h := AddMonoidAlgebra.sum_coeff_single r1
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)] at h
    exact h.symm
  conv_rhs => rw [hr]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [map_mul, pi1_single, pi1_f4ToAlg, AddMonoidAlgebra.single_mul_single, Prod.mk_zero_zero,
    add_zero,
    show f2ToF4 1 = 1 from rfl, omegaPow_zero, mul_one, one_mul]

theorem isPrincipalTriple_of_pi0_of_pi1 {a b c : AddMonoidAlgebra F2 V4Z3}
    (h0 : IsPrincipalTriple (pi0 a) (pi0 b) (pi0 c))
    (h1 : IsPrincipalTriple (pi1 a) (pi1 b) (pi1 c)) :
    IsPrincipalTriple a b c := by
  obtain ⟨g0, a0', b0', c0', u0, v0, w0, ha0, hb0, hc0, hbez0⟩ := h0
  obtain ⟨g1, a1', b1', c1', u1, v1, w1, ha1, hb1, hc1, hbez1⟩ := h1
  refine ⟨combineAlg g0 g1, combineAlg a0' a1', combineAlg b0' b1', combineAlg c0' c1',
    combineAlg u0 u1, combineAlg v0 v1, combineAlg w0 w1, ?_, ?_, ?_, ?_⟩
  · apply eq_of_pi0_eq_of_pi1_eq
    · rw [map_mul, pi0_combineAlg, pi0_combineAlg, ha0]
    · rw [map_mul, pi1_combineAlg, pi1_combineAlg, ha1]
  · apply eq_of_pi0_eq_of_pi1_eq
    · rw [map_mul, pi0_combineAlg, pi0_combineAlg, hb0]
    · rw [map_mul, pi1_combineAlg, pi1_combineAlg, hb1]
  · apply eq_of_pi0_eq_of_pi1_eq
    · rw [map_mul, pi0_combineAlg, pi0_combineAlg, hc0]
    · rw [map_mul, pi1_combineAlg, pi1_combineAlg, hc1]
  · apply eq_of_pi0_eq_of_pi1_eq
    · simp only [map_add, map_mul, pi0_combineAlg, hbez0]
    · simp only [map_add, map_mul, pi1_combineAlg, hbez1]

private theorem mem_C_X_dual_ofBlks_rev_v4z3 {a b c q0 q1 q2 : V4Z3 → F2}
    (h0 : pi0 (toAlg a) * pi0 (toAlg q0) + pi0 (toAlg b) * pi0 (toAlg q1) +
      pi0 (toAlg c) * pi0 (toAlg q2) = 0)
    (h1 : pi1 (toAlg a) * pi1 (toAlg q0) + pi1 (toAlg b) * pi1 (toAlg q1) +
      pi1 (toAlg c) * pi1 (toAlg q2) = 0) :
    ofBlks (rev q0) (rev q1) (rev q2) ∈ (groupCode a b c).C_X.dual :=
  (ofBlks_rev_mem_C_X_dual a b c).2 (eq_of_pi0_eq_of_pi1_eq (by simpa using h0) (by simpa using h1))

theorem mem_im_hZ_pi0_of_mem_C_Z {a b c q0 q1 q2 : V4Z3 → F2}
    (hmem : ofBlks (rev q0) (rev q1) (rev q2) ∈ (groupCode a b c).C_Z) :
    ∃ u v w : AddMonoidAlgebra F2 V4,
      pi0 (toAlg q0) = pi0 (toAlg c) * u + pi0 (toAlg b) * w ∧
      pi0 (toAlg q1) = pi0 (toAlg c) * v + pi0 (toAlg a) * w ∧
      pi0 (toAlg q2) = pi0 (toAlg a) * u + pi0 (toAlg b) * v := by
  obtain ⟨u, v, w, h0, h1, h2⟩ := (ofBlks_rev_mem_C_Z a b c).1 hmem
  exact ⟨pi0 u, pi0 v, pi0 w, by simp [h0], by simp [h1], by simp [h2]⟩

theorem mem_im_hZ_pi1_of_mem_C_Z {a b c q0 q1 q2 : V4Z3 → F2}
    (hmem : ofBlks (rev q0) (rev q1) (rev q2) ∈ (groupCode a b c).C_Z) :
    ∃ u v w : AddMonoidAlgebra GF4 V4,
      pi1 (toAlg q0) = pi1 (toAlg c) * u + pi1 (toAlg b) * w ∧
      pi1 (toAlg q1) = pi1 (toAlg c) * v + pi1 (toAlg a) * w ∧
      pi1 (toAlg q2) = pi1 (toAlg a) * u + pi1 (toAlg b) * v := by
  obtain ⟨u, v, w, h0, h1, h2⟩ := (ofBlks_rev_mem_C_Z a b c).1 hmem
  exact ⟨pi1 u, pi1 v, pi1 w, by simp [h0], by simp [h1], by simp [h2]⟩

theorem zDistance_le_of_witness_v4z3 {a b c q0 q1 q2 : V4Z3 → F2}
    (h0 : pi0 (toAlg a) * pi0 (toAlg q0) + pi0 (toAlg b) * pi0 (toAlg q1) +
      pi0 (toAlg c) * pi0 (toAlg q2) = 0)
    (h1 : pi1 (toAlg a) * pi1 (toAlg q0) + pi1 (toAlg b) * pi1 (toAlg q1) +
      pi1 (toAlg c) * pi1 (toAlg q2) = 0)
    (hnot : ofBlks (rev q0) (rev q1) (rev q2) ∉ (groupCode a b c).C_Z)
    {m : ℕ} (hwt : hammingNorm q0 + hammingNorm q1 + hammingNorm q2 ≤ m) :
    (groupCode a b c).zDistance ≤ (m : ℕ∞) := by
  have hzX := mem_C_X_dual_ofBlks_rev_v4z3 h0 h1
  have hle := CSSCode.zDistance_le hzX hnot
  have hnorm : hammingNorm (ofBlks (rev q0) (rev q1) (rev q2)) =
      hammingNorm q0 + hammingNorm q1 + hammingNorm q2 := by
    rw [hammingNorm_ofBlks, hammingNorm_rev, hammingNorm_rev, hammingNorm_rev]
  rw [hnorm] at hle
  exact hle.trans (by exact_mod_cast hwt)

end RingSplitting

/-! ### Part 3: Explicit low-weight lift helpers in `𝔽₂[V₄ × ℤ₃]` -/

section LiftHelpers

def ptVec (v : V4) (t : ZMod 3) : V4Z3 → F2 :=
  fun p => if p = (v, t) then 1 else 0

def pairVec (v : V4) (c : GF4) : V4Z3 → F2 :=
  if c = 0 then 0 else fun p => if p = (v, gf4Log c + 1) ∨ p = (v, gf4Log c + 2) then 1 else 0

def unitLiftVec (v : V4) (c : GF4) : V4Z3 → F2 :=
  if c = 0 then 0 else ptVec v (gf4Log c)

theorem toAlg_ptVec (v : V4) (t : ZMod 3) :
    toAlg (ptVec v t) = AddMonoidAlgebra.single (v, t) 1 := by
  ext p
  rw [coeff_toAlg, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  dsimp only [ptVec]
  by_cases h : p = (v, t)
  · subst h; simp only [↓reduceIte]
  · simp only [h, Ne.symm h, ↓reduceIte]

theorem pi0_ptVec (v : V4) (t : ZMod 3) :
    pi0 (toAlg (ptVec v t)) = AddMonoidAlgebra.single v 1 := by
  rw [toAlg_ptVec, pi0_single]

theorem pi1_ptVec (v : V4) (t : ZMod 3) :
    pi1 (toAlg (ptVec v t)) = AddMonoidAlgebra.single v (omegaPow t) := by
  rw [toAlg_ptVec, pi1_single, show f2ToF4 1 = 1 from rfl, one_mul]

theorem hammingNorm_ptVec (v : V4) (t : ZMod 3) :
    hammingNorm (ptVec v t) = 1 := by
  rw [hammingNorm]
  have heq : (Finset.univ.filter fun p : V4Z3 => ptVec v t p ≠ 0) = {(v, t)} := by
    ext p
    rw [Finset.mem_filter, Finset.mem_singleton]
    dsimp only [ptVec]
    by_cases h : p = (v, t)
    · subst h; simp
    · simp [h]
  rw [heq, Finset.card_singleton]

private theorem toAlg_pairVec (v : V4) (c : GF4) :
    toAlg (pairVec v c) = AddMonoidAlgebra.single (v, (0 : ZMod 3)) 1 * f4ToAlg c := by
  have haux : ∀ t1 t2 : ZMod 3, t1 ≠ t2 →
      toAlg (fun p : V4Z3 => if p = (v, t1) ∨ p = (v, t2) then (1 : F2) else 0) =
        AddMonoidAlgebra.single (v, (0 : ZMod 3)) 1 *
          (AddMonoidAlgebra.single ((0, 0), t1) 1 + AddMonoidAlgebra.single ((0, 0), t2) 1) := by
    intro t1 t2 hne
    rw [mul_add, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single]
    ext ⟨u, t⟩
    rw [coeff_toAlg, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    simp only [Prod.mk_add_mk, Prod.mk_zero_zero, add_zero, zero_add, mul_one]
    by_cases h1 : (v, t1) = (u, t)
    · have h2 : (v, t2) ≠ (v, t1) := fun h => hne (congrArg Prod.snd h).symm
      rw [← h1]; simp only [true_or, ↓reduceIte, h2, add_zero]
    · by_cases h2 : (v, t2) = (u, t)
      · have h1' : (v, t1) ≠ (v, t2) := fun h => hne (congrArg Prod.snd h)
        rw [← h2]; simp only [or_true, ↓reduceIte, h1', zero_add]
      · have hnot : ¬((u, t) = (v, t1) ∨ (u, t) = (v, t2)) :=
          fun hc => hc.elim (fun ha => h1 ha.symm) (fun hb => h2 hb.symm)
        simp only [hnot, h1, h2, ↓reduceIte, add_zero]
  rw [pairVec, f4ToAlg]
  split_ifs
  · rw [map_zero, mul_zero]
  · exact haux _ _ ((by decide : ∀ k : ZMod 3, k + 1 ≠ k + 2) _)

theorem pi0_pairVec (v : V4) (c : GF4) : pi0 (toAlg (pairVec v c)) = 0 := by
  rw [toAlg_pairVec, map_mul, pi0_f4ToAlg, mul_zero]

theorem pi1_pairVec (v : V4) (c : GF4) :
    pi1 (toAlg (pairVec v c)) = AddMonoidAlgebra.single v c := by
  rw [toAlg_pairVec, map_mul, pi1_single, pi1_f4ToAlg, AddMonoidAlgebra.single_mul_single,
    Prod.mk_zero_zero, add_zero, show f2ToF4 1 = 1 from rfl, omegaPow_zero, mul_one, one_mul]

theorem hammingNorm_pairVec_le (v : V4) (c : GF4) :
    hammingNorm (pairVec v c) ≤ if c = 0 then 0 else 2 := by
  have h2 : ∀ t1 t2 : ZMod 3,
      hammingNorm (fun p : V4Z3 => if p = (v, t1) ∨ p = (v, t2) then (1 : F2) else 0) ≤ 2 := by
    intro t1 t2
    rw [hammingNorm]
    have hsub : (Finset.univ.filter fun p : V4Z3 =>
        (if p = (v, t1) ∨ p = (v, t2) then (1 : F2) else 0) ≠ 0) ⊆ {(v, t1), (v, t2)} := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton] at hp ⊢
      by_contra h
      push Not at h
      have hnot : ¬(p = (v, t1) ∨ p = (v, t2)) :=
        fun hc => hc.elim (fun ha => h.1 ha) (fun hb => h.2 hb)
      simp only [hnot, ↓reduceIte] at hp
      exact hp rfl
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  rw [pairVec]
  split_ifs
  · simp [hammingNorm]
  · exact h2 _ _

theorem pi0_unitLiftVec (v : V4) (c : GF4) :
    pi0 (toAlg (unitLiftVec v c)) = if c = 0 then 0 else AddMonoidAlgebra.single v 1 := by
  rw [unitLiftVec]
  split_ifs
  · rw [map_zero, map_zero]
  · exact pi0_ptVec _ _

theorem pi1_unitLiftVec (v : V4) (c : GF4) :
    pi1 (toAlg (unitLiftVec v c)) = AddMonoidAlgebra.single v c := by
  rw [unitLiftVec]
  split_ifs with hc
  · rw [map_zero, map_zero, hc, AddMonoidAlgebra.single_zero]
  · rw [pi1_ptVec, omegaPow_gf4Log hc]

theorem hammingNorm_unitLiftVec_le (v : V4) (c : GF4) :
    hammingNorm (unitLiftVec v c) ≤ if c = 0 then 0 else 1 := by
  rw [unitLiftVec]
  split_ifs
  · simp [hammingNorm]
  · exact (hammingNorm_ptVec _ _).le

/-- For `r ∈ m₁` with vanishing identity coefficient and the other three nonzero, and any
direction `d ≠ 0`, there is a lift `q` of weight `≤ 4` with `pi1 q = r` and `pi0 q ∈ m₀` of
direction `d`. -/
theorem exists_lift_three {r : AddMonoidAlgebra GF4 V4} (hc00 : r.coeff (0, 0) = 0)
    (hnz : r.coeff (1, 0) ≠ 0 ∧ r.coeff (0, 1) ≠ 0 ∧ r.coeff (1, 1) ≠ 0)
    (d : V4) (hd : d ≠ (0, 0)) :
    ∃ q : V4Z3 → F2, hammingNorm q ≤ 4 ∧ augHom (pi0 (toAlg q)) = 0 ∧
      coordV4 (pi0 (toAlg q)) = d ∧ pi1 (toAlg q) = r := by
  have key : ∀ v u w : V4, r = AddMonoidAlgebra.single v (r.coeff v) +
        AddMonoidAlgebra.single u (r.coeff u) + AddMonoidAlgebra.single w (r.coeff w) →
      r.coeff u ≠ 0 → r.coeff w ≠ 0 →
      coordV4 (AddMonoidAlgebra.single u 1 + AddMonoidAlgebra.single w (1 : F2)) = d →
      ∃ q : V4Z3 → F2, hammingNorm q ≤ 4 ∧ augHom (pi0 (toAlg q)) = 0 ∧
        coordV4 (pi0 (toAlg q)) = d ∧ pi1 (toAlg q) = r := by
    intro v u w hr hu hw hdir
    refine ⟨pairVec v (r.coeff v) + unitLiftVec u (r.coeff u) + unitLiftVec w (r.coeff w),
      ?_, ?_⟩
    · have h1 := hammingNorm_add_le (pairVec v (r.coeff v) + unitLiftVec u (r.coeff u))
        (unitLiftVec w (r.coeff w))
      have h2 := hammingNorm_add_le (pairVec v (r.coeff v)) (unitLiftVec u (r.coeff u))
      have n1 := hammingNorm_pairVec_le v (r.coeff v)
      have n2 := hammingNorm_unitLiftVec_le u (r.coeff u)
      have n3 := hammingNorm_unitLiftVec_le w (r.coeff w)
      split_ifs at n1 n2 n3 <;> omega
    · have hpi0 : pi0 (toAlg (pairVec v (r.coeff v) + unitLiftVec u (r.coeff u) +
          unitLiftVec w (r.coeff w))) =
          AddMonoidAlgebra.single u 1 + AddMonoidAlgebra.single w 1 := by
        simp only [map_add, pi0_pairVec, pi0_unitLiftVec, hu, hw, ↓reduceIte, zero_add]
      refine ⟨?_, by rw [hpi0, hdir], ?_⟩
      · rw [hpi0, map_add, augHom_single, augHom_single]; decide
      · conv_rhs => rw [hr]
        simp only [map_add, pi1_pairVec, pi1_unitLiftVec]
  have hr : r = AddMonoidAlgebra.single (1, 0) (r.coeff (1, 0)) +
      AddMonoidAlgebra.single (0, 1) (r.coeff (0, 1)) +
      AddMonoidAlgebra.single (1, 1) (r.coeff (1, 1)) := by
    conv_lhs => rw [← v4Alg_coeffs r, hc00]
    simp [v4Alg]
  rcases v4_cases d with rfl | rfl | rfl | rfl
  · exact absurd rfl hd
  · refine key (1, 0) (0, 1) (1, 1) hr hnz.2.1 hnz.2.2 ?_
    rw [coordV4_add, coordV4_single_01, coordV4_single_11]
    ext <;> decide
  · refine key (0, 1) (1, 0) (1, 1) (hr.trans (by abel)) hnz.1 hnz.2.2 ?_
    rw [coordV4_add, coordV4_single_10, coordV4_single_11]
    ext <;> decide
  · refine key (1, 1) (1, 0) (0, 1) (hr.trans (by abel)) hnz.1 hnz.2.1 ?_
    rw [coordV4_add, coordV4_single_10, coordV4_single_01]
    ext <;> decide

/-- Every `r ∈ m₁` differs from a multiple of the socle by an element of `m₁` with the same
direction and vanishing identity coefficient. -/
theorem exists_shift_coeff_zero {r : AddMonoidAlgebra GF4 V4} (hr : augHom r = 0) :
    ∃ r' : AddMonoidAlgebra GF4 V4, augHom r' = 0 ∧ coordV4 r' = coordV4 r ∧
      r'.coeff (0, 0) = 0 ∧ r = r' + r.coeff (0, 0) • socleV4 GF4 := by
  refine ⟨r + r.coeff (0, 0) • socleV4 GF4, ?_, ?_, ?_, ?_⟩
  · rw [map_add, hr, zero_add, map_smul, augHom_socleV4 (CharTwo.two_eq_zero : (2 : GF4) = 0),
      smul_zero]
  · rw [coordV4_add, coordV4_smul, coordV4_socleV4 (CharTwo.two_eq_zero : (2 : GF4) = 0)]
    ext <;> simp
  · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_smul,
      Finsupp.smul_apply, smul_eq_mul, coeff_socleV4, mul_one,
      add_self_of_two_eq_zero (CharTwo.two_eq_zero : (2 : GF4) = 0)]
  · ext1
    refine Finsupp.ext fun v => ?_
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      add_assoc, add_self_of_two_eq_zero (CharTwo.two_eq_zero : (2 : GF4) = 0), add_zero]

/-- Key lift lemma for Theorem A (Subcases A1/A2): for any `r1 ∈ m₁ \ (𝔽₄ • J₁)` and any
`a0 ∈ m₀`, there exists `q : V4Z3 → F2` of weight `≤ 4` such that `a0 * pi0 q = 0`,
`r1 * pi1 q = 0`, and `coordV4 (pi1 q) = coordV4 r1`. -/
theorem exists_lift_m1_ann {a0 : AddMonoidAlgebra F2 V4} (ha0 : augHom a0 = 0)
    {r1 : AddMonoidAlgebra GF4 V4} (hr1 : augHom r1 = 0) :
    ∃ q : V4Z3 → F2, hammingNorm q ≤ 4 ∧
      a0 * pi0 (toAlg q) = 0 ∧ r1 * pi1 (toAlg q) = 0 ∧
      coordV4 (pi1 (toAlg q)) = coordV4 r1 := by
  obtain ⟨r1', hr1'_aug, hr1'_coord, hc00, -⟩ := exists_shift_coeff_zero hr1
  have hwt_count : (Finset.univ.filter fun v : V4 => r1'.coeff v ≠ 0).card ≤ 2 ∨
      (Finset.univ.filter fun v : V4 => r1'.coeff v ≠ 0).card = 3 := by
    have hsub : (Finset.univ.filter fun v : V4 => r1'.coeff v ≠ 0) ⊆
        Finset.univ.erase ((0 : ZMod 2), (0 : ZMod 2)) := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hv ⊢
      refine ⟨fun h => hv (h ▸ hc00), trivial⟩
    have hle3 : (Finset.univ.filter fun v : V4 => r1'.coeff v ≠ 0).card ≤ 3 := by
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hcard
      have hv4 : Fintype.card V4 = 4 := by decide
      omega
    omega
  rcases hwt_count with hle2 | heq3
  · let q : V4Z3 → F2 :=
      pairVec (0, 0) (r1'.coeff (0, 0)) + pairVec (1, 0) (r1'.coeff (1, 0)) +
      pairVec (0, 1) (r1'.coeff (0, 1)) + pairVec (1, 1) (r1'.coeff (1, 1))
    have hpi0 : pi0 (toAlg q) = 0 := by
      simp only [q, map_add, pi0_pairVec, add_zero]
    have hpi1 : pi1 (toAlg q) = r1' := by
      simp only [q, map_add, pi1_pairVec]
      conv_rhs => rw [← v4Alg_coeffs r1']
      simp [v4Alg]
    have hwt : hammingNorm q ≤ 4 := by
      have hle : hammingNorm q ≤
          (if r1'.coeff (0, 0) = 0 then 0 else 2) +
          (if r1'.coeff (1, 0) = 0 then 0 else 2) +
          (if r1'.coeff (0, 1) = 0 then 0 else 2) +
          (if r1'.coeff (1, 1) = 0 then 0 else 2) := by
        have h1 := hammingNorm_add_le (pairVec (0, 0) (r1'.coeff (0, 0)) +
            pairVec (1, 0) (r1'.coeff (1, 0)) + pairVec (0, 1) (r1'.coeff (0, 1)))
            (pairVec (1, 1) (r1'.coeff (1, 1)))
        have h2 := hammingNorm_add_le (pairVec (0, 0) (r1'.coeff (0, 0)) +
            pairVec (1, 0) (r1'.coeff (1, 0))) (pairVec (0, 1) (r1'.coeff (0, 1)))
        have h3 := hammingNorm_add_le (pairVec (0, 0) (r1'.coeff (0, 0)))
            (pairVec (1, 0) (r1'.coeff (1, 0)))
        have n0 := hammingNorm_pairVec_le (0, 0) (r1'.coeff (0, 0))
        have n1 := hammingNorm_pairVec_le (1, 0) (r1'.coeff (1, 0))
        have n2 := hammingNorm_pairVec_le (0, 1) (r1'.coeff (0, 1))
        have n3 := hammingNorm_pairVec_le (1, 1) (r1'.coeff (1, 1))
        dsimp only [q]; omega
      have hcard : (Finset.univ.filter fun v : V4 => r1'.coeff v ≠ 0).card =
          (if r1'.coeff (0, 0) = 0 then 0 else 1) +
          (if r1'.coeff (1, 0) = 0 then 0 else 1) +
          (if r1'.coeff (0, 1) = 0 then 0 else 1) +
          (if r1'.coeff (1, 1) = 0 then 0 else 1) := by
        rw [Finset.card_filter, sum_v4]
        simp only [ne_eq, ite_not]
      have h2sum : (if r1'.coeff (0, 0) = 0 then 0 else 2) +
          (if r1'.coeff (1, 0) = 0 then 0 else 2) +
          (if r1'.coeff (0, 1) = 0 then 0 else 2) +
          (if r1'.coeff (1, 1) = 0 then 0 else 2) =
          2 * (Finset.univ.filter fun v : V4 => r1'.coeff v ≠ 0).card := by
        rw [hcard]
        split_ifs <;> omega
      omega
    refine ⟨q, hwt, by rw [hpi0, mul_zero], ?_, by rw [hpi1, hr1'_coord]⟩
    rw [hpi1, mul_eq_det_smul_socleV4 (CharTwo.two_eq_zero : (2 : GF4) = 0) hr1 hr1'_aug,
      hr1'_coord,
      det2_self (CharTwo.two_eq_zero : (2 : GF4) = 0), zero_smul]
  · have hnz : r1'.coeff (1, 0) ≠ 0 ∧ r1'.coeff (0, 1) ≠ 0 ∧ r1'.coeff (1, 1) ≠ 0 := by
      have hcard : (Finset.univ.filter fun v : V4 => r1'.coeff v ≠ 0).card =
          (if r1'.coeff (0, 0) = 0 then 0 else 1) +
          (if r1'.coeff (1, 0) = 0 then 0 else 1) +
          (if r1'.coeff (0, 1) = 0 then 0 else 1) +
          (if r1'.coeff (1, 1) = 0 then 0 else 1) := by
        rw [Finset.card_filter, sum_v4]; simp only [ne_eq, ite_not]
      rw [heq3] at hcard
      simp only [hc00, ↓reduceIte] at hcard
      refine ⟨?_, ?_, ?_⟩ <;>
        (intro h; simp only [h, ↓reduceIte] at hcard; split_ifs at hcard <;> omega)
    obtain ⟨d, hd, had⟩ : ∃ d : V4, d ≠ (0, 0) ∧ det2 (coordV4 a0) d = 0 := by
      by_cases h : coordV4 a0 = (0, 0)
      · exact ⟨(1, 0), by decide, by rw [h]; simp [det2]⟩
      · exact ⟨coordV4 a0, h, det2_self (CharTwo.two_eq_zero : (2 : F2) = 0) _⟩
    obtain ⟨q, hwt, haug, hdir, hpi1⟩ := exists_lift_three hc00 hnz d hd
    refine ⟨q, hwt, ?_, ?_, by rw [hpi1, hr1'_coord]⟩
    · rw [mul_eq_det_smul_socleV4 (CharTwo.two_eq_zero : (2 : F2) = 0) ha0 haug, hdir, had,
        zero_smul]
    · rw [hpi1, mul_eq_det_smul_socleV4 (CharTwo.two_eq_zero : (2 : GF4) = 0) hr1 hr1'_aug,
        hr1'_coord,
        det2_self (CharTwo.two_eq_zero : (2 : GF4) = 0), zero_smul]

end LiftHelpers

end Tricycle
