/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CodeFamilies.SelfDual24Order23

/-!
# Monomial automorphisms of order 23 of self-dual codes of length 24

An additive code over `GF(4)` is a subspace of `Symp ι F2`. Its equivalences permute the
coordinates and act at each coordinate by an `F2`-linear bijection of `GF(4) = F2²`, an element
of `GL(2, F2)`. These are the multiplications by `ω` and the conjugation, which together permute
`{1, ω, ω²}` (Calderbank–Rains–Shor–Sloane, quant-ph/9608006, Section 4). Every element of
`GL(2, F2)` has determinant 1, so such a map preserves the symplectic form and the weight. Here
`mono π h` is the map that sends the vector at site `i`, transformed by `h i`, to site `π i`.

This file extends `SelfDual24.exists_weight_le_eight_of_perm` from permutations to these maps:
a self-dual `(24, 2^24)` additive code with a monomial automorphism of order 23 has minimum weight
at most 8. The proof conjugates the automorphism to a permutation by a local map `loc k`: the
product of the local parts around the 23-cycle is trivial, and the fixed site carries the
identity.

## Main statements

* `SelfDual24.exists_weight_le_eight_of_monomial`: a self-dual subspace of `Symp (Fin 24) F2`
  invariant under a map `mono π h` of order 23, with every `h i` invertible, contains a nonzero
  vector of weight at most 8. So no self-dual additive `(24, 2^24, d)` code with `d ≥ 9`, in
  particular no `[[24,0,10]]` stabilizer state, has an automorphism of order 23.
-/

namespace SelfDual24

open Symp

/-- Local 2 × 2 matrices on the 24 sites. -/
abbrev Loc : Type := Fin 24 → Matrix (Fin 2) (Fin 2) F2

/-- The local map: at each site `i`, the matrix `g i` acts on `(x_i, z_i)`. -/
def locFun (g : Loc) (v : V) : V
  | Sum.inl i => g i 0 0 * v (Sum.inl i) + g i 0 1 * v (Sum.inr i)
  | Sum.inr i => g i 1 0 * v (Sum.inl i) + g i 1 1 * v (Sum.inr i)

/-- The local map as a linear map. -/
def loc (g : Loc) : V →ₗ[F2] V where
  toFun := locFun g
  map_add' v w := by
    funext s
    rcases s with i | i <;> simp only [locFun, Pi.add_apply] <;> ring
  map_smul' a v := by
    funext s
    rcases s with i | i <;> simp only [locFun, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] <;>
      ring

@[simp] theorem loc_inl (g : Loc) (v : V) (i : Fin 24) :
    loc g v (Sum.inl i) = g i 0 0 * v (Sum.inl i) + g i 0 1 * v (Sum.inr i) := rfl

@[simp] theorem loc_inr (g : Loc) (v : V) (i : Fin 24) :
    loc g v (Sum.inr i) = g i 1 0 * v (Sum.inl i) + g i 1 1 * v (Sum.inr i) := rfl

theorem loc_loc (g g' : Loc) (v : V) : loc g (loc g' v) = loc (g * g') v := by
  funext s
  rcases s with i | i <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem loc_one (v : V) : loc 1 v = v := by
  funext s
  rcases s with i | i <;> simp

theorem loc_reindex (g : Loc) (σ : Equiv.Perm (Fin 24)) (v : V) :
    loc g (reindex σ v) = reindex σ (loc (g ∘ σ) v) := by
  funext s
  rcases s with i | i <;> simp

theorem reindex_mul (σ τ : Equiv.Perm (Fin 24)) (v : V) :
    reindex (σ * τ) v = reindex σ (reindex τ v) := by
  funext s
  rcases s with i | i <;> simp [Equiv.Perm.mul_def]

theorem reindex_one (v : V) : reindex (1 : Equiv.Perm (Fin 24)) v = v := by
  funext s
  rcases s with i | i <;> rfl

/-- The monomial map: the vector at site `i`, transformed by `h i`, goes to site `π i`. -/
def mono (π : Equiv.Perm (Fin 24)) (h : Loc) : Module.End F2 V :=
  (reindex π : V ≃ₗ[F2] V).toLinearMap ∘ₗ loc h

theorem mono_apply (π : Equiv.Perm (Fin 24)) (h : Loc) (v : V) :
    mono π h v = reindex π (loc h v) := rfl

/-- The local part of the `n`-th power of `mono π h`. -/
def Hpow (π : Equiv.Perm (Fin 24)) (h : Loc) : ℕ → Loc
  | 0 => 1
  | n + 1 => fun i => h ((π ^ n) i) * Hpow π h n i

theorem mono_pow (π : Equiv.Perm (Fin 24)) (h : Loc) (n : ℕ) :
    mono π h ^ n = mono (π ^ n) (Hpow π h n) := by
  induction n with
  | zero =>
    refine LinearMap.ext fun v => ?_
    rw [pow_zero, mono_apply]
    exact (congrArg (reindex 1) (loc_one v)).trans (reindex_one v) |>.symm
  | succ n ih =>
    refine LinearMap.ext fun v => ?_
    rw [pow_succ', mul_apply_eq_comp, ih, mono_apply, mono_apply, mono_apply, loc_reindex,
      loc_loc, ← reindex_mul, ← pow_succ']
    rfl

/-- A monomial map is the identity only if its permutation and its local parts are. -/
theorem eq_one_of_mono_eq_one {σ : Equiv.Perm (Fin 24)} {g : Loc} (h : mono σ g = 1) :
    σ = 1 ∧ ∀ i, g i = 1 := by
  have hval : ∀ (s : Fin 24 ⊕ Fin 24) (t : Fin 24 ⊕ Fin 24),
      mono σ g (Pi.single s 1) t = (Pi.single s 1 : V) t := by
    intro s t
    rw [h]
    rfl
  have hfix : ∀ i, σ.symm i = i := by
    intro i
    by_contra hne
    have := hval (Sum.inl i) (Sum.inl i)
    simp [mono_apply, hne] at this
  refine ⟨Equiv.ext fun i => ?_, fun i => ?_⟩
  · have := hfix i
    rw [Equiv.Perm.one_apply]
    conv_lhs => rw [← this]
    simp
  · have h00 := hval (Sum.inl i) (Sum.inl i)
    have h10 := hval (Sum.inl i) (Sum.inr i)
    have h01 := hval (Sum.inr i) (Sum.inl i)
    have h11 := hval (Sum.inr i) (Sum.inr i)
    simp [mono_apply, hfix i] at h00 h10 h01 h11
    ext a b
    fin_cases a <;> fin_cases b <;> simp [h00, h10, h01, h11]

theorem matrix_eq_one_of_pow (M : Matrix (Fin 2) (Fin 2) F2) (h : M ^ 23 = 1) : M = 1 := by
  revert M
  decide +kernel

theorem site_form (m00 m01 m10 m11 a0 a1 b0 b1 : F2) (h : m00 * m11 - m01 * m10 = 1) :
    (m00 * a0 + m01 * a1) * (m10 * b0 + m11 * b1) +
      (m00 * b0 + m01 * b1) * (m10 * a0 + m11 * a1) = a0 * b1 + b0 * a1 := by
  revert m00 m01 m10 m11 a0 a1 b0 b1
  decide

theorem site_ne_zero (m00 m01 m10 m11 a0 a1 : F2) (h : m00 * m11 - m01 * m10 = 1) :
    (m00 * a0 + m01 * a1 ≠ 0 ∨ m10 * a0 + m11 * a1 ≠ 0) ↔ (a0 ≠ 0 ∨ a1 ≠ 0) := by
  revert m00 m01 m10 m11 a0 a1
  decide

theorem form_loc {g : Loc} (hg : ∀ i, (g i).det = 1) (v w : V) :
    form (loc g v) (loc g w) = form v w := by
  rw [form_eq_add, form_eq_add]
  simp only [dotProduct, x_apply, z_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := hg i
  rw [Matrix.det_fin_two] at this
  simp only [loc_inl, loc_inr]
  exact site_form _ _ _ _ _ _ _ _ this

theorem weight_loc {g : Loc} (hg : ∀ i, (g i).det = 1) (v : V) : weight (loc g v) = weight v := by
  unfold weight support
  congr 1
  refine Finset.filter_congr fun i _ => ?_
  have := hg i
  rw [Matrix.det_fin_two] at this
  simp only [loc_inl, loc_inr]
  exact site_ne_zero _ _ _ _ _ _ this

theorem isSelfDual_map_of_form {C : Submodule F2 V} (hC : IsSelfDual C) (L : V ≃ₗ[F2] V)
    (hL : ∀ v w, form (L v) (L w) = form v w) : IsSelfDual (C.map (L : V →ₗ[F2] V)) := by
  rw [isSelfDual_iff]
  ext w
  rw [mem_dual', Submodule.mem_map_equiv]
  conv_rhs => rw [← isSelfDual_iff.mp hC, mem_dual']
  constructor
  · intro h v hv
    calc form (L.symm w) v = form (L (L.symm w)) (L v) := (hL _ _).symm
      _ = form w (L v) := by rw [LinearEquiv.apply_symm_apply]
      _ = 0 := h _ (Submodule.mem_map_of_mem hv)
  · intro h u hu
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hu
    calc form w (L v) = form (L (L.symm w)) (L v) := by rw [LinearEquiv.apply_symm_apply]
      _ = form (L.symm w) v := hL _ _
      _ = 0 := h v hv

theorem det_Hpow {π : Equiv.Perm (Fin 24)} {h : Loc} (hh : ∀ i, (h i).det ≠ 0) :
    ∀ n i, (Hpow π h n i).det = 1
  | 0, i => by simp [Hpow]
  | n + 1, i => by
    simp only [Hpow, Matrix.det_mul, det_Hpow hh n i, mul_one]
    exact F2.eq_one_of_ne_zero (hh _)

theorem Hpow_of_fixed {π : Equiv.Perm (Fin 24)} {h : Loc} {i : Fin 24} (hi : π i = i) :
    ∀ n, Hpow π h n i = h i ^ n
  | 0 => by simp [Hpow]
  | n + 1 => by
    simp only [Hpow, Hpow_of_fixed hi n, Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hi,
      pow_succ']

/-- **No `[[24,0,d ≥ 9]]` code has an automorphism of order 23.** A self-dual subspace of the
symplectic space of 24 qubits that is invariant under a monomial map `mono π h` of order 23
(a permutation of the sites combined with invertible local maps) contains a nonzero vector of
weight at most 8. In particular no self-dual additive `(24, 2^24, 10)` code over `GF(4)`
(Calderbank–Rains–Shor–Sloane, quant-ph/9608006, Section 6) has an automorphism of order 23. -/
theorem exists_weight_le_eight_of_monomial (C : Submodule F2 V) (hC : IsSelfDual C)
    (π : Equiv.Perm (Fin 24)) (h : Loc) (hh : ∀ i, (h i).det ≠ 0)
    (hT : orderOf (mono π h) = 23) (hinv : ∀ v ∈ C, mono π h v ∈ C) :
    ∃ w ∈ C, w ≠ 0 ∧ weight w ≤ 8 := by
  have hp : Nat.Prime 23 := by decide
  have hT23 : mono π h ^ 23 = 1 := hT ▸ pow_orderOf_eq_one _
  have hT1 : mono π h ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hT
    omega
  rw [mono_pow] at hT23
  obtain ⟨hπ23, hH23⟩ := eq_one_of_mono_eq_one hT23
  -- the fixed sites carry the identity
  have hfixed : ∀ i, π i = i → h i = 1 := fun i hi =>
    matrix_eq_one_of_pow _ (by rw [← Hpow_of_fixed hi]; exact hH23 i)
  rcases hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hπ23) with hπ | hπ
  · -- the permutation is trivial, so `mono π h` is the identity
    exfalso
    apply hT1
    have hπ1 : π = 1 := orderOf_eq_one_iff.mp hπ
    have hh1 : h = 1 := funext fun i => hfixed i (by rw [hπ1]; rfl)
    refine LinearMap.ext fun v => ?_
    rw [mono_apply, hπ1, hh1, loc_one, reindex_one]
    rfl
  -- the permutation is a 23-cycle
  have hcyc : π.IsCycle := by
    rw [← Equiv.Perm.card_cycleType_eq_one, cycleType_of_orderOf hπ]
    rfl
  obtain ⟨j0, hj0⟩ : ∃ j0, π j0 ≠ j0 := by
    by_contra hne
    push Not at hne
    have : π = 1 := Equiv.ext hne
    rw [this, orderOf_one] at hπ
    omega
  have horb : ∀ i, π i ≠ i → ∃ m, m < 23 ∧ (π ^ m) j0 = i := by
    intro i hi
    obtain ⟨n, hn⟩ := hcyc.exists_pow_eq hj0 hi
    refine ⟨n % 23, Nat.mod_lt _ (by norm_num), ?_⟩
    rw [← hπ, pow_mod_orderOf, hn]
  have huniq : ∀ a b, a < 23 → b < 23 → (π ^ a) j0 = (π ^ b) j0 → a = b := by
    intro a b ha hb hab
    wlog hle : a ≤ b generalizing a b
    · exact (this b a hb ha hab.symm (by omega)).symm
    have hsplit : (π ^ b) j0 = (π ^ a) ((π ^ (b - a)) j0) := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hle]
    rw [hsplit] at hab
    have hfix : (π ^ (b - a)) j0 = j0 := ((π ^ a).injective hab).symm
    have h1 : π ^ (b - a) = 1 := (hcyc.pow_eq_one_iff' hj0).mpr hfix
    have hdvd := orderOf_dvd_of_pow_eq_one h1
    rw [hπ] at hdvd
    omega
  classical
  let H := Hpow π h
  let logm : Fin 24 → ℕ := fun i => if hi : π i ≠ i then Nat.find (horb i hi) else 0
  have hlog : ∀ i, π i ≠ i → logm i < 23 ∧ (π ^ logm i) j0 = i := by
    intro i hi
    simp only [logm]
    rw [dite_eq_left_of_eq_true (eq_true hi)]
    exact Nat.find_spec (horb i hi)
  let k : Loc := fun i => if π i = i then 1 else H (logm i) j0
  have hk : ∀ i, k (π i) = h i * k i := by
    intro i
    by_cases hi : π i = i
    · simp only [k, hi, ↓reduceIte, hfixed i hi, mul_one]
    · have hpi : π (π i) ≠ π i := fun h' => hi (π.injective h')
      obtain ⟨hm23, hm⟩ := hlog i hi
      obtain ⟨hm23', hm'⟩ := hlog (π i) hpi
      have hlogpi : logm (π i) = (logm i + 1) % 23 := by
        refine huniq _ _ hm23' (Nat.mod_lt _ (by norm_num)) ?_
        rw [hm', ← hπ, pow_mod_orderOf, pow_succ', Equiv.Perm.mul_apply, hm]
      simp only [k, hpi, hi, ↓reduceIte, hlogpi]
      by_cases hlt : logm i + 1 < 23
      · rw [Nat.mod_eq_of_lt hlt]
        simp only [H, Hpow, hm]
      · have h22 : logm i = 22 := by omega
        have h23 : h ((π ^ 22) j0) * Hpow π h 22 j0 = 1 := hH23 j0
        rw [← h22, hm] at h23
        rw [show (logm i + 1) % 23 = 0 by omega]
        exact h23.symm
  have hkdet : ∀ i, (k i).det = 1 := by
    intro i
    simp only [k]
    split_ifs
    · exact Matrix.det_one
    · exact det_Hpow hh _ _
  let kinv : Loc := fun i => (k i).adjugate
  have hkk : k * kinv = 1 := funext fun i => by
    simp [kinv, Matrix.mul_adjugate, hkdet i]
  have hkk' : kinv * k = 1 := funext fun i => by
    simp [kinv, Matrix.adjugate_mul, hkdet i]
  let Lk : V ≃ₗ[F2] V := LinearEquiv.ofLinearMap (loc k) (loc kinv)
    (LinearMap.ext fun v => by simp [loc_loc, hkk, loc_one])
    (LinearMap.ext fun v => by simp [loc_loc, hkk', loc_one])
  have hLk : ∀ v, Lk v = loc k v := fun v => rfl
  have hLform : ∀ v w, form (Lk.symm v) (Lk.symm w) = form v w := by
    intro v w
    rw [← form_loc hkdet (Lk.symm v) (Lk.symm w), ← hLk, ← hLk, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
  set C' := C.map (Lk.symm : V →ₗ[F2] V) with hC'
  have hinv' : ∀ v ∈ C', reindex π v ∈ C' := by
    intro v hv
    rw [hC', Submodule.mem_map_equiv, LinearEquiv.symm_symm] at hv ⊢
    have hkπ : k ∘ π = h * k := funext hk
    rw [hLk, loc_reindex, hkπ, ← loc_loc, ← hLk]
    exact hinv _ hv
  obtain ⟨w', hw', hw0, hwt⟩ :=
    exists_weight_le_eight_of_perm C' (isSelfDual_map_of_form hC Lk.symm hLform) π hπ hinv'
  obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hw'
  refine ⟨w, hw, fun h0 => hw0 (by simp [h0]), ?_⟩
  have := weight_loc hkdet (Lk.symm w)
  rw [← hLk, LinearEquiv.apply_symm_apply] at this
  rw [this]
  exact hwt

end SelfDual24
