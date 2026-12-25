/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.SelfDual24Order23Check

/-!
# Self-dual additive codes of length 24 with a permutation automorphism of order 23

Calderbank, Rains, Shor and Sloane (quant-ph/9608006, Section 6 and Table III) ask whether there
is a self-dual additive `(24, 2^24, 10)` code over `GF(4)`, that is a qubit `[[24,0,10]]`
stabilizer state. The question is still open. This file proves that no such code, and no
self-dual one of minimum weight at least 9, has a permutation of the coordinates of order 23 as
an automorphism.

## Main statements

* `SelfDual24.exists_weight_le_eight`: a self-dual subspace of `Symp (Fin 24) F2` invariant under
  the shift `Sh 1` of the first 23 sites contains a nonzero vector of weight at most 8.
* `SelfDual24.exists_weight_le_eight_of_perm`: the same for invariance under relabelling the sites
  along any permutation of order 23.

## Method

Write `R = F2[x]/(x^23 - 1)`, acting on `C` through the shifts (`act`). The idempotents `e₁`
(`e1N`) and `e₂` (`e2N`) of the two 11-dimensional components of `R` are swapped by `x ↦ x⁻¹`, so
`act e2N` is adjoint to `act e1N` (`form_act_e2N`). Hence a vector `v` with `act e2N v = v` lies
in the self-dual code `C` as soon as it is orthogonal to `K = act e1N C` (`mem_of_perp`). The
image of `act e1N` is `F × F` with `F` a field of 2048 elements (`Good`, `good_act`), and `K` is
an `F`-subspace. There are three cases.

* `K = 0`: a fixed word of weight 8 with `act e2N v = v` lies in `C`.
* `K` contains `(0 | a)` with `a ≠ 0`: multiplying by `a⁻¹` and by a fixed polynomial gives a
  word `(0 | c₈)` of weight 8 in `C`.
* Otherwise `K` is the graph `{(b | b λ)}` of multiplication by some `λ ∈ F` (`hgraph`). The row
  of `witnessTable` for `λ` gives a word of weight at most 8 of the form `act p (u | λ) + v` with
  `v` orthogonal to `K`.

The kernel checks all 2048 rows (`SelfDual24Order23Check`). The permutation case follows by
conjugating to the standard 23-cycle (`Equiv.Perm.isConj_iff_cycleType_eq`).

## Not proved here

* The general automorphisms of an additive code also act on each coordinate by an element of
  `GL(2, F2)` (the permutations of `{1, ω, ω²}` combined with conjugation). The standard
  reduction of an automorphism of odd prime order `p` to a pure permutation, by conjugating with
  local maps (`docs/research/selfdual24-automorphisms.md`), is not formalized here.
* Automorphisms of the other prime orders. Orders 5, 7, 11 are excluded only by computer
  (`docs/research/selfdual24-automorphisms.md`); orders 2 and 3 are open here.
* The existence question itself.
-/

namespace SelfDual24

open Symp

theorem rowOK_of_lt {c : ℕ} (hc : c < 2048) : ∃ q p wx wz, rowOK (c, q, p, wx, wz) = true := by
  have key : ∀ k, ∀ (L : List (ℕ × ℕ × ℕ × ℕ × ℕ)), L.all rowOK = true →
      L.map (·.1) = List.range' (128 * k) 128 → 128 * k ≤ c → c < 128 * k + 128 →
      ∃ q p wx wz, rowOK (c, q, p, wx, wz) = true := by
    intro k L hL hmap h1 h2
    have hmem : c ∈ L.map (·.1) := by
      rw [hmap, List.mem_range']; exact ⟨c - 128 * k, by omega, by omega⟩
    obtain ⟨⟨c', q, p, wx, wz⟩, hr, hc'⟩ := List.mem_map.mp hmem
    simp only at hc'
    subst hc'
    exact ⟨q, p, wx, wz, List.all_eq_true.mp hL _ hr⟩
  have hk : c / 128 < 16 := by omega
  have h1 : 128 * (c / 128) ≤ c := Nat.mul_div_le c 128
  have h2 : c < 128 * (c / 128) + 128 := by omega
  generalize c / 128 = k at hk h1 h2
  interval_cases k
  · exact key _ _ chunk0_ok chunk0_fst h1 h2
  · exact key _ _ chunk1_ok chunk1_fst h1 h2
  · exact key _ _ chunk2_ok chunk2_fst h1 h2
  · exact key _ _ chunk3_ok chunk3_fst h1 h2
  · exact key _ _ chunk4_ok chunk4_fst h1 h2
  · exact key _ _ chunk5_ok chunk5_fst h1 h2
  · exact key _ _ chunk6_ok chunk6_fst h1 h2
  · exact key _ _ chunk7_ok chunk7_fst h1 h2
  · exact key _ _ chunk8_ok chunk8_fst h1 h2
  · exact key _ _ chunk9_ok chunk9_fst h1 h2
  · exact key _ _ chunk10_ok chunk10_fst h1 h2
  · exact key _ _ chunk11_ok chunk11_fst h1 h2
  · exact key _ _ chunk12_ok chunk12_fst h1 h2
  · exact key _ _ chunk13_ok chunk13_fst h1 h2
  · exact key _ _ chunk14_ok chunk14_fst h1 h2
  · exact key _ _ chunk15_ok chunk15_fst h1 h2

/-- The facts about `a = combN c` checked in the table. -/
theorem combN_facts {c : ℕ} (hc : c < 2048) :
    (c ≠ 0 → ∃ q, cmulN q (combN c) = e2N) ∧ cmulN (revN (combN c)) e2N = combN c ∧
      (c ≠ 0 → popAux (combN c ||| 0) 24 ≠ 0) := by
  obtain ⟨q, p, wx, wz, h⟩ := rowOK_of_lt hc
  simp only [rowOK, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hinv, hunit⟩, hnz⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  exact ⟨fun h0 => ⟨q, hinv.resolve_left h0⟩, hunit, fun h0 => hnz.resolve_left h0⟩

theorem eq_zero_of_bf_combN {c : ℕ} (hc : c < 2048) (h : bf (combN c) = 0) : c = 0 := by
  by_contra h0
  apply (combN_facts hc).2.2 h0
  rw [← weight_vec, Symp.weight_eq_zero]
  simp [vec, h, bf_zero]

/-! ### Adjointness and the main theorem -/

theorem supp_e2N_image : (supp 23 e2N).image (fun j => (23 - j) % 23) = supp 23 e1N := by
  decide +kernel

theorem supp_e2N_injOn : Set.InjOn (fun j => (23 - j) % 23) (supp 23 e2N : Set ℕ) := by
  intro a ha b hb hab
  have ha' : a < 23 := (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
  have hb' : b < 23 := (Finset.mem_range.mp (Finset.mem_filter.mp hb).1)
  simp only at hab
  omega

/-- `act e2N` is adjoint to `act e1N`. -/
theorem form_act_e2N (v w : V) : form (act e2N v) w = form v (act e1N w) := by
  rw [act_apply, act_apply, map_sum, LinearMap.sum_apply, map_sum, ← supp_e2N_image,
    Finset.sum_image supp_e2N_injOn]
  refine Finset.sum_congr rfl fun j hj => ?_
  exact form_Sh_left j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) v w

theorem mem_of_perp {C : Submodule F2 V} (hC : IsSelfDual C) {v : V} (hv : act e2N v = v)
    (h : ∀ y ∈ C, form v (act e1N y) = 0) : v ∈ C := by
  rw [← isSelfDual_iff.mp hC, mem_dual']
  intro y hy
  calc form v y = form (act e2N v) y := by rw [hv]
    _ = form v (act e1N y) := form_act_e2N v y
    _ = 0 := h y hy

theorem ne_zero_of_pop {a b : ℕ} (h : popAux (a ||| b) 24 ≠ 0) : vec a b ≠ 0 := by
  intro h0
  apply h
  rw [← weight_vec, h0, Symp.weight_zero]

/-- **No `[[24,0,d ≥ 9]]` code is invariant under the cyclic shift of 23 sites.** A self-dual
subspace of the symplectic space of 24 qubits that is invariant under the permutation of the
sites shifting the first 23 cyclically and fixing the last contains a nonzero vector of weight
at most 8. In particular no self-dual additive `(24, 2^24, d)` code over `GF(4)` with `d ≥ 9`
(Calderbank–Rains–Shor–Sloane, quant-ph/9608006, Section 6) has this permutation as an
automorphism. -/
theorem exists_weight_le_eight (C : Submodule F2 V) (hC : IsSelfDual C)
    (hS : ∀ v ∈ C, Sh 1 v ∈ C) : ∃ w ∈ C, w ≠ 0 ∧ weight w ≤ 8 := by
  have hact : ∀ p, ∀ v ∈ C, act p v ∈ C := fun p v hv => act_mem hS p hv
  by_cases hA : ∀ y ∈ C, act e1N y = 0
  · -- `e₁ C = 0`: every vector of the image of `e₂` lies in `C`.
    refine ⟨vec 3277418 0, mem_of_perp hC ?_ fun y hy => ?_, ne_zero_of_pop (by decide), ?_⟩
    · rw [act_vec, cmulN_zero, show cmulN e2N 3277418 = 3277418 by decide +kernel]
    · rw [hA y hy, map_zero]
    · rw [weight_vec]; decide
  push Not at hA
  obtain ⟨y0, hy0, hy0ne⟩ := hA
  by_cases hB : ∃ y ∈ C, ∃ cz < 2048, cz ≠ 0 ∧ act e1N y = vec 0 (combN cz)
  · -- `e₁ C` meets `0 × F`: it contains `(0 | u)`, hence `(0 | c8)`.
    obtain ⟨y, hy, cz, hcz, hcz0, hyeq⟩ := hB
    obtain ⟨q, hq⟩ := (combN_facts hcz).1 hcz0
    refine ⟨act 2506829 (act q (act e1N y)), hact _ _ (hact _ _ (hact _ _ hy)), ?_⟩
    rw [hyeq, act_vec, act_vec, cmulN_zero, cmulN_zero, hq,
      show cmulN 2506829 e2N = 3277413 by decide +kernel]
    exact ⟨ne_zero_of_pop (by decide), by rw [weight_vec]; decide⟩
  push Not at hB
  -- `e₁ C` is the graph of multiplication by some `λ`.
  obtain ⟨cx, hcx, cz, hcz, hy0eq⟩ := good_act y0
  have hcx0 : cx ≠ 0 := by
    rintro rfl
    rw [combN_zero] at hy0eq
    by_cases hcz0 : cz = 0
    · apply hy0ne; rw [hy0eq, hcz0, combN_zero, vec_zero]
    · exact hB y0 hy0 cz hcz hcz0 hy0eq
  obtain ⟨q, hq⟩ := (combN_facts hcx).1 hcx0
  obtain ⟨gx, hgx, gz, hgz, hgeq⟩ := good_act (act q y0)
  have hg : act e1N (act q y0) = vec e2N (combN gz) := by
    have h1 : act e1N (act q y0) = vec e2N (cmulN q (combN cz)) := by
      rw [act_comm, hy0eq, act_vec, hq]
    rw [hgeq] at h1 ⊢
    exact vec_congr (congrArg Symp.x h1) rfl
  have hgC : act e1N (act q y0) ∈ C := hact _ _ (hact _ _ hy0)
  -- every element of `e₁ C` is a multiple of `g = (u | λ)`
  have hgraph : ∀ y ∈ C, ∃ a, act e1N y = act a (act e1N (act q y0)) := by
    intro y hy
    obtain ⟨yx, hyx, yz, hyz, hyeq⟩ := good_act y
    refine ⟨revN (combN yx), ?_⟩
    set y' := y - act (revN (combN yx)) (act q y0) with hy'
    have hy'C : y' ∈ C := C.sub_mem hy (hact _ _ (hact _ _ hy0))
    have hh : act e1N y' = vec (combN yx ^^^ combN yx) (combN yz ^^^
        cmulN (revN (combN yx)) (combN gz)) := by
      rw [hy', map_sub, act_comm e1N, hg, hyeq, act_vec, (combN_facts hyx).2.1, V_sub_eq_add,
        vec_add]
    obtain ⟨hx, hhx, hz, hhz, hheq⟩ := good_act y'
    have hx0 : hx = 0 := by
      refine eq_zero_of_bf_combN hhx ?_
      have := congrArg Symp.x (hheq.symm.trans hh)
      simp only [vec, x_mk] at this
      rw [this, Nat.xor_self, bf_zero]
    have hz0 : hz = 0 := by
      by_contra hz0
      exact hB y' hy'C hz hhz hz0 (by rw [hheq, hx0, combN_zero])
    have : act e1N y' = 0 := by rw [hheq, hx0, hz0, combN_zero, vec_zero]
    rw [hy', map_sub, sub_eq_zero, act_comm e1N] at this
    exact this
  -- the witness row for `λ`
  obtain ⟨q', p, wx, wz, hrow⟩ := rowOK_of_lt hgz
  simp only [rowOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    Bool.not_eq_true', decide_eq_true_eq, bne_iff_ne, ne_eq] at hrow
  obtain ⟨⟨⟨⟨⟨-, hvx⟩, hvz⟩, horth⟩, hle⟩, hne⟩ := hrow
  set vx := wx ^^^ cmulN p e2N
  set vz := wz ^^^ cmulN p (combN gz)
  have hv : vec vx vz ∈ C := by
    refine mem_of_perp hC (by rw [act_vec, hvx, hvz]) fun y hy => ?_
    obtain ⟨a, ha⟩ := hgraph y hy
    rw [ha, hg, act_apply, map_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj23 : j < 23 := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    rw [Sh_vec _ _ _ hj23, form_vec, horth j hj23]
    rfl
  have hP : vec (cmulN p e2N) (cmulN p (combN gz)) ∈ C := by
    rw [← act_vec, ← hg]; exact hact _ _ hgC
  refine ⟨vec wx wz, ?_, ne_zero_of_pop hne, by rw [weight_vec]; exact hle⟩
  have hsum := C.add_mem hv hP
  rwa [vec_add, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.xor_assoc, Nat.xor_self,
    Nat.xor_zero] at hsum

/-! ### Permutations of order 23 -/

/-- The cyclic shift `rot 1` as a permutation of the sites. -/
def sigma0 : Equiv.Perm (Fin 24) where
  toFun := rot 1
  invFun := rot 22
  left_inv i := by
    show rot 22 (rot 1 i) = i
    rw [rot_rot, rot_congr (b := 0) (by norm_num), rot_zero]
  right_inv i := by
    show rot 1 (rot 22 i) = i
    rw [rot_rot, rot_congr (b := 0) (by norm_num), rot_zero]

theorem sigma0_pow_apply (n : ℕ) (i : Fin 24) : (sigma0 ^ n) i = rot n i := by
  induction n with
  | zero => simp [rot_zero]
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    change rot 1 (rot n i) = rot (n + 1) i
    rw [rot_rot]

theorem orderOf_sigma0 : orderOf sigma0 = 23 := by
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  refine orderOf_eq_prime ?_ ?_
  · ext i
    rw [sigma0_pow_apply, rot_congr (b := 0) (by norm_num), rot_zero]
    rfl
  · intro h
    have := congrArg (fun f : Equiv.Perm (Fin 24) => f 0) h
    exact absurd this (by decide)

/-- A permutation of the 24 sites of order 23 is a 23-cycle. -/
theorem cycleType_of_orderOf {π : Equiv.Perm (Fin 24)} (hπ : orderOf π = 23) :
    π.cycleType = {23} := by
  obtain ⟨n, hn⟩ := Equiv.Perm.cycleType_prime_order (hπ ▸ (by decide : Nat.Prime 23))
  have hle := Equiv.Perm.sum_cycleType_le π
  rw [hn, Multiset.sum_replicate, hπ, Fintype.card_fin, smul_eq_mul] at hle
  have : n = 0 := by omega
  rw [hn, this, hπ]
  rfl

theorem isSelfDual_map_reindex {C : Submodule F2 V} (hC : IsSelfDual C) (e : Equiv.Perm (Fin 24)) :
    IsSelfDual (C.map ((reindex e : V ≃ₗ[F2] V) : V →ₗ[F2] V)) := by
  rw [isSelfDual_iff]
  ext w
  rw [mem_dual', Submodule.mem_map_equiv]
  conv_rhs => rw [← isSelfDual_iff.mp hC, mem_dual']
  set L : V ≃ₗ[F2] V := reindex e
  constructor
  · intro h v hv
    calc form (L.symm w) v = form (L (L.symm w)) (L v) := (form_reindex e _ _).symm
      _ = form w (L v) := by rw [LinearEquiv.apply_symm_apply]
      _ = 0 := h _ (Submodule.mem_map_of_mem hv)
  · intro h u hu
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hu
    calc form w (L v) = form (L (L.symm w)) (L v) := by rw [LinearEquiv.apply_symm_apply]
      _ = form (L.symm w) v := form_reindex e _ _
      _ = 0 := h v hv

/-- **No `[[24,0,d ≥ 9]]` code has a permutation automorphism of order 23.** If a self-dual
subspace of the symplectic space of 24 qubits is invariant under relabelling the sites along a
permutation of order 23, it contains a nonzero vector of weight at most 8. -/
theorem exists_weight_le_eight_of_perm (C : Submodule F2 V) (hC : IsSelfDual C)
    (π : Equiv.Perm (Fin 24)) (hπ : orderOf π = 23) (hinv : ∀ v ∈ C, reindex π v ∈ C) :
    ∃ w ∈ C, w ≠ 0 ∧ weight w ≤ 8 := by
  have hconj : IsConj π⁻¹ sigma0 := by
    rw [Equiv.Perm.isConj_iff_cycleType_eq, Equiv.Perm.cycleType_inv,
      cycleType_of_orderOf hπ, cycleType_of_orderOf orderOf_sigma0]
  obtain ⟨c, hc⟩ := isConj_iff.mp hconj
  set C' := C.map ((reindex c : V ≃ₗ[F2] V) : V →ₗ[F2] V) with hC'
  have hS : ∀ w ∈ C', Sh 1 w ∈ C' := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hw
    refine Submodule.mem_map.mpr ⟨reindex π v, hinv v hv, ?_⟩
    have key : ∀ j, π.symm (c.symm j) = c.symm (rot 1 j) := by
      intro j
      change _ = c.symm (sigma0 j)
      rw [← hc]
      simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
    funext s
    rcases s with j | j <;> simp [key]
  obtain ⟨w, hw, hw0, hwt⟩ := exists_weight_le_eight C' (isSelfDual_map_reindex hC c) hS
  obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hw
  refine ⟨v, hv, fun h => hw0 (by simp [h]), ?_⟩
  simpa [weight_reindex] using hwt

end SelfDual24
