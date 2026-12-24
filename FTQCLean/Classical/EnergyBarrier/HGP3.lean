/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.EnergyBarrier.CombTensor

/-!
# Energy barriers of 3D hypergraph product codes

G. Zhao (arXiv:2506.19219, Sec. IV, after Theorem 16) states that if Conjecture 12 holds, the
Z logical operators of the 3D hypergraph product code of classical codes `δ_a, δ_b, δ_c` have
energy barrier `Δ(L_Z) ≥ min {d_ℓ E_m : ℓ ≠ m}`, and that this bound is tight. We show that this
bound fails for LDPC codes: for the comb code `A` of `Comb` (with its empty checks removed,
`nz`), the 3D hypergraph product of `A, A, A` has `Δ(L_Z) ≤ 4N` while `d E ≥ (m + 1) N`
(`zBarrier_hgp3_comb_lt`).

## Definitions

* A CSS code is given by its X checks `HX` and Z checks `HZ`, as sets of qubits. A Z-type error
  is a set of qubits; its energy is the number of X checks it anticommutes with (`energy HX`).
* `IsZStabilizer HZ T`: `T` is a product of Z checks, i.e. the symmetric difference of some of
  them (`T` lies in the `𝔽₂`-span of the Z checks).
* `ZBarrierLE HX HZ e`: some walk of Z-type errors from the identity to a nontrivial Z logical
  operator (commuting with all X checks, not a Z stabilizer) stays at energy at most `e`;
  `zBarrier` is the least such `e`. Zhao's `Δ(L_Z)` (Definition 1) also allows walks through
  errors with X components, so `Δ(L_Z) ≤ zBarrier`: upper bounds on `zBarrier` bound `Δ(L_Z)`.
* `hgp3 Ha Hb Hc`: the 3D hypergraph product (Zhao, Eqs. (delta0), (delta1); Zeng–Pryadko):
  qubits `C₁ = (r_a × n_b × n_c) ⊕ (n_a × r_b × n_c) ⊕ (n_a × n_b × r_c)`, X checks the rows
  of `∂₁`, Z checks the columns of `∂₀`.

## Proof

A Z error `e_v ⊗ X` supported on the slice `v` of the first block (`slice`) anticommutes
exactly with the X checks `(v, r_b, z)` and `(v, y, r_c)` that see `X` as a violated check of
the tensor product code `δ_b ⊗ δ_c` (`energy_slice`). So a walk of the tensor product code is a
walk of Z errors of the same energy. If `v` lies in a cycle `U` of `δ_a` (every bit of `δ_a`
in an even number of checks of `U`), then `e_v ⊗ X` is not a Z stabilizer: it has odd overlap
with `U ⊗ e_p ⊗ e_q`, which has even overlap with every Z check (`not_isZStabilizer`).
-/

open Finset

namespace EnergyBarrier

/-! ### Removing empty checks -/

section NZ

variable {α ι : Type*} [DecidableEq α] [Fintype ι]

/-- The code with its empty checks removed. -/
def nz (H : ι → Finset α) : {i : ι // H i ≠ ∅} → Finset α := fun i => H i

theorem energy_nz (H : ι → Finset α) (S : Finset α) : energy (nz H) S = energy H S := by
  unfold energy
  rw [← card_map (Function.Embedding.subtype _)]
  congr 1
  ext i
  simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact hj
  · intro hi
    refine ⟨⟨i, fun h => ?_⟩, hi, rfl⟩
    rw [h] at hi
    simp at hi

omit [Fintype ι] in
theorem isCodeword_nz_iff {H : ι → Finset α} {S : Finset α} :
    IsCodeword (nz H) S ↔ IsCodeword H S := by
  constructor
  · intro h i
    by_cases hi : H i = ∅
    · simp [hi]
    · exact h ⟨i, hi⟩
  · exact fun h i => h i.val

/-- Codes with the same energy function have the same walks of bounded energy. -/
theorem barrierLE_congr {ι' : Type*} [Fintype ι'] {H : ι → Finset α} {H' : ι' → Finset α}
    (h : ∀ S, energy H S = energy H' S) {e : ℕ} : BarrierLE H e ↔ BarrierLE H' e := by
  have hc : ∀ S, IsCodeword H S ↔ IsCodeword H' S := fun S => by
    rw [isCodeword_iff_energy_eq_zero, isCodeword_iff_energy_eq_zero, h]
  constructor
  · rintro ⟨p, N, h0, hw, hne, hcw, hen⟩
    exact ⟨p, N, h0, hw, hne, (hc _).1 hcw, fun t ht => (h _).symm ▸ hen t ht⟩
  · rintro ⟨p, N, h0, hw, hne, hcw, hen⟩
    exact ⟨p, N, h0, hw, hne, (hc _).2 hcw, fun t ht => (h _) ▸ hen t ht⟩

theorem barrier_nz (H : ι → Finset α) : barrier (nz H) = barrier H := by
  unfold barrier
  congr 1
  ext e
  exact barrierLE_congr (energy_nz H)

omit [Fintype ι] in
theorem distance_nz (H : ι → Finset α) : distance (nz H) = distance H := by
  unfold distance
  congr 1
  ext c
  simp only [isCodeword_nz_iff]

theorem barrier_tensor_nz {β κ : Type*} [Fintype α] [Fintype β] [DecidableEq β] [Fintype κ]
    (Ha : ι → Finset α) (Hb : κ → Finset β) :
    barrier (tensor (nz Ha) (nz Hb)) = barrier (tensor Ha Hb) := by
  unfold barrier
  congr 1
  ext e
  exact barrierLE_congr fun S => by simp only [energy_tensor, energy_nz]

end NZ

/-! ### CSS codes and the energy barrier of Z logical operators -/

section CSS

variable {Q ι κ : Type*} [DecidableEq Q] [Fintype ι] [Fintype κ]

/-- `T` is a product of Z checks: a qubit lies in `T` iff it lies in an odd number of the checks
of some set `s` (the `𝔽₂`-span of the Z checks). -/
def IsZStabilizer (HZ : κ → Finset Q) (T : Finset Q) : Prop :=
  ∃ s : Finset κ, ∀ q, q ∈ T ↔ Odd (s.filter fun k => q ∈ HZ k).card

/-- Some walk of Z-type errors from the identity to a nontrivial Z logical operator (commuting
with every X check, not a Z stabilizer) stays at energy at most `e`. -/
def ZBarrierLE (HX : ι → Finset Q) (HZ : κ → Finset Q) (e : ℕ) : Prop :=
  ∃ (p : ℕ → Finset Q) (N : ℕ), p 0 = ∅ ∧ IsWalk p N ∧ IsCodeword HX (p N) ∧
    ¬ IsZStabilizer HZ (p N) ∧ ∀ t ≤ N, energy HX (p t) ≤ e

/-- The energy barrier of the Z logical operators along walks of Z-type errors. It is at least
Zhao's `Δ(L_Z)` (arXiv:2506.19219, Definition 1), which also allows walks through errors with
X components. -/
noncomputable def zBarrier (HX : ι → Finset Q) (HZ : κ → Finset Q) : ℕ :=
  sInf {e | ZBarrierLE HX HZ e}

omit [Fintype ι] [Fintype κ] in
/-- A set with even overlap with every Z check has even overlap with every Z stabilizer. -/
theorem not_isZStabilizer {HZ : κ → Finset Q} {T w : Finset Q}
    (hw : ∀ k, Even (HZ k ∩ w).card) (hT : Odd (T ∩ w).card) : ¬ IsZStabilizer HZ T := by
  rintro ⟨s, hs⟩
  have hcard : ∀ A : Finset Q, ((A ∩ w).card : ZMod 2) = ∑ q ∈ w, if q ∈ A then 1 else 0 := by
    intro A
    rw [inter_comm, ← filter_mem_eq_inter, card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hcnt : ∀ q, ((s.filter fun k => q ∈ HZ k).card : ZMod 2) =
      ∑ k ∈ s, if q ∈ HZ k then 1 else 0 := by
    intro q
    rw [card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have key : ((T ∩ w).card : ZMod 2) = ∑ k ∈ s, ((HZ k ∩ w).card : ZMod 2) := by
    rw [hcard]
    simp_rw [hcard]
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [← hcnt q]
    by_cases h : q ∈ T
    · simp only [h, ↓reduceIte]
      exact ((ZMod.natCast_eq_one_iff_odd).2 ((hs q).1 h)).symm
    · simp only [h, ↓reduceIte]
      exact ((ZMod.natCast_eq_zero_iff_even).2
        (Nat.not_odd_iff_even.1 fun ho => h ((hs q).2 ho))).symm
  have h0 : ∑ k ∈ s, ((HZ k ∩ w).card : ZMod 2) = 0 :=
    sum_eq_zero fun k _ => (ZMod.natCast_eq_zero_iff_even).2 (hw k)
  rw [h0, ZMod.natCast_eq_zero_iff_even] at key
  exact Nat.not_even_iff_odd.2 hT key

end CSS

/-! ### The 3D hypergraph product -/

section HGP3

variable {α β γ ιa ιb ιc : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  [DecidableEq ιa] [DecidableEq ιb] [DecidableEq ιc]

/-- The qubits of the 3D hypergraph product: `C₁ = (r_a × n_b × n_c) ⊕ (n_a × r_b × n_c) ⊕
(n_a × n_b × r_c)`. -/
abbrev Qubit3 (α β γ ιa ιb ιc : Type*) := (ιa × β × γ) ⊕ (α × ιb × γ) ⊕ (α × β × ιc)

instance : DecidableEq (Qubit3 α β γ ιa ιb ιc) :=
  inferInstanceAs (DecidableEq ((ιa × β × γ) ⊕ (α × ιb × γ) ⊕ (α × β × ιc)))

/-- The X checks of the 3D hypergraph product: the rows of `∂₁` (Zhao, Eq. (delta1)). -/
def hgp3X (Ha : ιa → Finset α) (Hb : ιb → Finset β) (Hc : ιc → Finset γ) :
    (ιa × ιb × γ) ⊕ (ιa × β × ιc) ⊕ (α × ιb × ιc) → Finset (Qubit3 α β γ ιa ιb ιc)
  | .inl (ra, rb, z) =>
    (Hb rb).image (fun y => .inl (ra, y, z)) ∪ (Ha ra).image (fun x => .inr (.inl (x, rb, z)))
  | .inr (.inl (ra, y, rc)) =>
    (Hc rc).image (fun z => .inl (ra, y, z)) ∪ (Ha ra).image (fun x => .inr (.inr (x, y, rc)))
  | .inr (.inr (x, rb, rc)) =>
    (Hc rc).image (fun z => .inr (.inl (x, rb, z))) ∪
      (Hb rb).image (fun y => .inr (.inr (x, y, rc)))

variable [Fintype ιa] [Fintype ιb] [Fintype ιc]

/-- The Z checks of the 3D hypergraph product: the columns of `∂₀` (Zhao, Eq. (delta0)). -/
def hgp3Z (Ha : ιa → Finset α) (Hb : ιb → Finset β) (Hc : ιc → Finset γ) :
    α × β × γ → Finset (Qubit3 α β γ ιa ιb ιc)
  | (x, y, z) =>
    (univ.filter fun r => x ∈ Ha r).image (fun r => .inl (r, y, z)) ∪
      (univ.filter fun r => y ∈ Hb r).image (fun r => .inr (.inl (x, r, z))) ∪
      (univ.filter fun r => z ∈ Hc r).image (fun r => .inr (.inr (x, y, r)))

omit [DecidableEq α] [DecidableEq ιb] [DecidableEq ιc] [Fintype ιa] [Fintype ιb] [Fintype ιc] in
/-- The Z error `e_v ⊗ X` on the first block. -/
def slice (v : ιa) (X : Finset (β × γ)) : Finset (Qubit3 α β γ ιa ιb ιc) :=
  X.image fun q => .inl (v, q.1, q.2)

end HGP3


section Slice

variable {α β γ ιa ιb ιc : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  [DecidableEq ιa] [DecidableEq ιb] [DecidableEq ιc]
  {Ha : ιa → Finset α} {Hb : ιb → Finset β} {Hc : ιc → Finset γ}

theorem inter_slice_1 (v ra : ιa) (rb : ιb) (z : γ) (X : Finset (β × γ)) :
    hgp3X Ha Hb Hc (.inl (ra, rb, z)) ∩ slice v X =
      if ra = v then slice v ((Hb rb ×ˢ {z}) ∩ X) else ∅ := by
  ext q
  rcases q with ⟨r, y, z'⟩ | q <;> split_ifs with h <;> simp only [hgp3X, slice, Prod.mk.eta,
      mem_inter, mem_union, mem_image, Sum.inl.injEq, Prod.mk.injEq, ↓existsAndEq, true_and,
      reduceCtorEq, and_false, exists_false, or_false, exists_eq_right_right, product_singleton,
      mem_map, Function.Embedding.sectL_apply, notMem_empty, iff_false, not_and, and_imp,
      Sum.inr.injEq, false_or]
  · subst_vars; tauto
  · rintro _ rfl _ _ rfl; exact h rfl

theorem inter_slice_2 (v ra : ιa) (y : β) (rc : ιc) (X : Finset (β × γ)) :
    hgp3X Ha Hb Hc (.inr (.inl (ra, y, rc))) ∩ slice v X =
      if ra = v then slice v (({y} ×ˢ Hc rc) ∩ X) else ∅ := by
  ext q
  rcases q with ⟨r, y', z⟩ | q <;> split_ifs with h <;> simp only [hgp3X, slice, Prod.mk.eta,
      mem_inter, mem_union, mem_image, Sum.inl.injEq, Prod.mk.injEq, ↓existsAndEq, and_true,
      reduceCtorEq, and_false, exists_false, or_false, exists_eq_right_right, singleton_product,
      mem_map, Function.Embedding.sectR_apply, notMem_empty, iff_false, not_and, and_imp,
      Sum.inr.injEq, false_or]
  · subst_vars; tauto
  · rintro _ rfl rfl _ rfl; exact h rfl

theorem inter_slice_3 (v : ιa) (x : α) (rb : ιb) (rc : ιc) (X : Finset (β × γ)) :
    hgp3X Ha Hb Hc (.inr (.inr (x, rb, rc))) ∩ slice v X = ∅ := by
  ext q
  rcases q with ⟨r, y', z⟩ | q <;> simp only [hgp3X, slice, Prod.mk.eta, mem_inter, mem_union,
      mem_image, reduceCtorEq, and_false, exists_false, or_self, Sum.inl.injEq, Prod.mk.injEq,
      exists_eq_right_right, false_and, notMem_empty, Sum.inr.injEq]

theorem card_slice (v : ιa) (X : Finset (β × γ)) :
    (slice (α := α) (ιb := ιb) (ιc := ιc) v X).card = X.card :=
  card_image_of_injective _ fun a b h => by simpa [Prod.ext_iff] using h

variable [Fintype α] [Fintype β] [Fintype γ] [Fintype ιa] [Fintype ιb] [Fintype ιc]

/-- The Z error `e_v ⊗ X` has the energy of `X` in the tensor product code `δ_b ⊗ δ_c`. -/
theorem energy_slice (v : ιa) (X : Finset (β × γ)) :
    energy (hgp3X Ha Hb Hc) (slice v X) = energy (tensor Hb Hc) X := by
  let j : ιb × γ ⊕ β × ιc → (ιa × ιb × γ) ⊕ (ιa × β × ιc) ⊕ (α × ιb × ιc)
    | .inl (rb, z) => .inl (v, rb, z)
    | .inr (y, rc) => .inr (.inl (v, y, rc))
  have hj : Function.Injective j := by
    rintro (⟨rb, z⟩ | ⟨y, rc⟩) (⟨rb', z'⟩ | ⟨y', rc'⟩) h <;> simp_all [j]
  unfold energy
  rw [← card_image_of_injective _ hj]
  congr 1
  ext c
  rcases c with ⟨ra, rb, z⟩ | ⟨ra, y, rc⟩ | ⟨x, rb, rc⟩
  · simp only [mem_filter, mem_univ, true_and, inter_slice_1, mem_image]
    constructor
    · intro h
      split_ifs at h with hv
      · subst hv
        rw [card_slice] at h
        exact ⟨.inl (rb, z), h, rfl⟩
      · simp at h
    · rintro ⟨(⟨rb', z'⟩ | ⟨y', rc'⟩), ht, hjt⟩
      · simp only [j, Sum.inl.injEq, Prod.mk.injEq] at hjt
        obtain ⟨rfl, rfl, rfl⟩ := hjt
        simp only [↓reduceIte, card_slice]
        exact ht
      · simp [j] at hjt
  · simp only [mem_filter, mem_univ, true_and, inter_slice_2, mem_image]
    constructor
    · intro h
      split_ifs at h with hv
      · subst hv
        rw [card_slice] at h
        exact ⟨.inr (y, rc), h, rfl⟩
      · simp at h
    · rintro ⟨(⟨rb', z'⟩ | ⟨y', rc'⟩), ht, hjt⟩
      · simp [j] at hjt
      · simp only [j, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at hjt
        obtain ⟨rfl, rfl, rfl⟩ := hjt
        simp only [↓reduceIte, card_slice]
        exact ht
  · simp only [mem_filter, mem_univ, true_and, inter_slice_3, mem_image, card_empty]
    simp [j]

end Slice

section Reduction

variable {α β γ ιa ιb ιc : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  [DecidableEq ιa] [DecidableEq ιb] [DecidableEq ιc]
  [Fintype α] [Fintype β] [Fintype γ] [Fintype ιa] [Fintype ιb] [Fintype ιc]
  {Ha : ιa → Finset α} {Hb : ιb → Finset β} {Hc : ιc → Finset γ}

/-- A walk of the tensor product code `δ_b ⊗ δ_c` gives a walk of Z errors of the 3D hypergraph
product, of the same energy, to a nontrivial Z logical operator, provided the slice `v` lies in a
cycle `U` of `δ_a` (a set of checks meeting every bit an even number of times). -/
theorem zBarrierLE_hgp3 {U : Finset ιa} {v : ιa} (hv : v ∈ U)
    (hU : ∀ x, Even (U.filter fun r => x ∈ Ha r).card) {e : ℕ}
    (h : BarrierLE (tensor Hb Hc) e) : ZBarrierLE (hgp3X Ha Hb Hc) (hgp3Z Ha Hb Hc) e := by
  obtain ⟨p, N, h0, hw, hne, hcw, hen⟩ := h
  obtain ⟨⟨y0, z0⟩, hyz⟩ := ne_empty_iff_nonempty.1 hne
  have hinj : Function.Injective
      (fun q : β × γ => (Sum.inl (v, q.1, q.2) : Qubit3 α β γ ιa ιb ιc)) :=
    fun a b h => by simpa [Prod.ext_iff] using h
  refine ⟨fun t => slice v (p t), N, ?_, ?_, ?_, ?_, fun t ht => ?_⟩
  · simp [h0, slice]
  · intro t ht
    simp only [slice]
    rw [← image_symmDiff _ _ hinj]
    exact card_image_le.trans (hw t ht)
  · rw [isCodeword_iff_energy_eq_zero, energy_slice, ← isCodeword_iff_energy_eq_zero]
    exact hcw
  · let w : Finset (Qubit3 α β γ ιa ιb ιc) := U.image fun r => .inl (r, y0, z0)
    have hwinj : Function.Injective
        (fun r : ιa => (Sum.inl (r, y0, z0) : Qubit3 α β γ ιa ιb ιc)) :=
      fun a b h => by simpa using h
    apply not_isZStabilizer (w := w)
    · rintro ⟨x, y, z⟩
      have hZ : hgp3Z Ha Hb Hc (x, y, z) ∩ w = if y = y0 ∧ z = z0 then
          (U.filter fun r => x ∈ Ha r).image fun r => .inl (r, y0, z0) else ∅ := by
        ext q
        rcases q with ⟨r, y', z'⟩ | q <;> split_ifs with hc <;> simp only [hgp3Z, union_assoc,
            mem_inter, mem_union, mem_image, mem_filter, mem_univ, true_and, Sum.inl.injEq,
            Prod.mk.injEq, ↓existsAndEq, reduceCtorEq, and_false, exists_false, or_self, or_false,
            w, notMem_empty, iff_false, not_and, and_imp, Sum.inr.injEq, false_or]
        · obtain ⟨rfl, rfl⟩ := hc
          tauto
        · rintro _ rfl rfl _ rfl rfl
          exact hc ⟨rfl, rfl⟩
      rw [hZ]
      split_ifs
      · rw [card_image_of_injective _ hwinj]
        exact hU x
      · simp
    · have hT : slice v (p N) ∩ w = {.inl (v, y0, z0)} := by
        ext q
        rcases q with ⟨r, y', z'⟩ | q <;> simp only [slice, Prod.mk.eta, mem_inter, mem_image,
            Sum.inl.injEq, Prod.mk.injEq, exists_eq_right_right, ↓existsAndEq, true_and,
            mem_singleton, w, reduceCtorEq, and_false, exists_false, and_self]
        constructor
        · rintro ⟨⟨hX, rfl⟩, -, rfl, rfl⟩
          exact ⟨rfl, rfl, rfl⟩
        · rintro ⟨rfl, rfl, rfl⟩
          exact ⟨⟨hyz, rfl⟩, hv, rfl, rfl⟩
      rw [hT, card_singleton]
      exact odd_one
  · rw [energy_slice]
    exact hen t ht

/-- The energy barrier of the Z logical operators of the 3D hypergraph product is at most the
energy barrier of the tensor product code `δ_b ⊗ δ_c`, if `δ_a` has a cycle and `δ_b ⊗ δ_c` has a
nonzero codeword. -/
theorem zBarrier_hgp3_le {U : Finset ιa} {v : ιa} (hv : v ∈ U)
    (hU : ∀ x, Even (U.filter fun r => x ∈ Ha r).card) (hcw : HasCodeword (tensor Hb Hc)) :
    zBarrier (hgp3X Ha Hb Hc) (hgp3Z Ha Hb Hc) ≤ barrier (tensor Hb Hc) := by
  obtain ⟨T, hT, hc⟩ := hcw
  have hmem : BarrierLE (tensor Hb Hc) (barrier (tensor Hb Hc)) :=
    Nat.sInf_mem (s := {e | BarrierLE (tensor Hb Hc) e}) ⟨_, barrierLE_of_isCodeword hT hc⟩
  exact Nat.sInf_le (zBarrierLE_hgp3 hv hU hmem)

end Reduction

section NZSubtype

variable {α ι : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem card_filter_subtype_nz (H : ι → Finset α) (U0 : Finset ι) (x : α) :
    ((U0.subtype fun c => H c ≠ ∅).filter fun r => x ∈ nz H r).card =
      (U0.filter fun c => x ∈ H c).card := by
  refine card_bij' (fun r _ => r.val) (fun c hc => ⟨c, ne_empty_of_mem (mem_filter.1 hc).2⟩)
    ?_ ?_ ?_ ?_
  · intro r hr
    rw [mem_filter] at hr ⊢
    exact ⟨mem_subtype.1 hr.1, hr.2⟩
  · intro c hc
    rw [mem_filter] at hc ⊢
    exact ⟨mem_subtype.2 hc.1, hc.2⟩
  · intro r _
    rfl
  · intro c _
    rfl

omit [Fintype ι] [DecidableEq ι] in
theorem hasCodeword_nz {H : ι → Finset α} (h : HasCodeword H) : HasCodeword (nz H) := by
  obtain ⟨S, hS, hc⟩ := h
  exact ⟨S, hS, isCodeword_nz_iff.2 hc⟩

end NZSubtype

namespace Comb

variable {ℓ m S : ℕ}

theorem mem_checks_false {u : Fin (ℓ + S)}
    (hc : (u : ℕ) + 1 < ℓ + S ∧ ((u : ℕ) < ℓ ∨ ((u : ℕ) - ℓ) % (m + 1) ≠ m)) (x : Fin (ℓ + S)) :
    x ∈ checks ℓ m S (u, false) ↔ (x : ℕ) = u ∨ (x : ℕ) = u + 1 := by
  simp only [checks]
  rw [dite_eq_left_of_eq_true (eq_true hc)]
  simp [Fin.ext_iff]

theorem mem_checks_true {u : Fin (ℓ + S)} (hc : ℓ ≤ (u : ℕ) ∧ (u : ℕ) + (m + 1) < ℓ + S)
    (x : Fin (ℓ + S)) :
    x ∈ checks ℓ m S (u, true) ↔ (x : ℕ) = u ∨ (x : ℕ) = u + (m + 1) := by
  simp only [checks]
  rw [dite_eq_left_of_eq_true (eq_true hc)]
  simp [Fin.ext_iff]

/-- The four edges around the first square of the grid. -/
def square (hS : S = (m + 1) * (m + 1)) (hm : 1 ≤ m) : Finset (Fin (ℓ + S) × Bool) :=
  have h : m + 3 ≤ S := by rw [hS]; nlinarith
  {(⟨ℓ, by omega⟩, false), (⟨ℓ, by omega⟩, true), (⟨ℓ + 1, by omega⟩, true),
    (⟨ℓ + (m + 1), by omega⟩, false)}

/-- Every bit lies in an even number of the edges around the square. -/
theorem even_card_square (hS : S = (m + 1) * (m + 1)) (hm : 1 ≤ m) (x : Fin (ℓ + S)) :
    Even ((square hS hm).filter fun c => x ∈ checks ℓ m S c).card := by
  have h : m + 3 ≤ S := by rw [hS]; nlinarith
  have hm' : (m + 1) % (m + 1) = 0 := Nat.mod_self _
  have h1 := mem_checks_false (ℓ := ℓ) (m := m) (S := S) (u := ⟨ℓ, by omega⟩)
    (by simp; omega) x
  have h2 := mem_checks_true (ℓ := ℓ) (m := m) (S := S) (u := ⟨ℓ, by omega⟩)
    (by simp; omega) x
  have h3 := mem_checks_true (ℓ := ℓ) (m := m) (S := S) (u := ⟨ℓ + 1, by omega⟩)
    (by simp; omega) x
  have h4 := mem_checks_false (ℓ := ℓ) (m := m) (S := S) (u := ⟨ℓ + (m + 1), by omega⟩)
    (by simp only [add_tsub_cancel_left]; rw [hm']; omega) x
  rw [card_filter, square, sum_insert (by simp [Fin.ext_iff]), sum_insert (by simp [Fin.ext_iff]),
    sum_insert (by simp [Fin.ext_iff]), sum_singleton]
  simp only [h1, h2, h3, h4]
  split_ifs <;> simp only [Nat.even_iff] <;> omega

theorem nonempty_square (hS : S = (m + 1) * (m + 1)) (hm : 1 ≤ m) :
    checks ℓ m S (⟨ℓ, by rw [hS]; nlinarith⟩, false) ≠ ∅ := by
  have h : m + 3 ≤ S := by rw [hS]; nlinarith
  intro he
  have := (mem_checks_false (ℓ := ℓ) (m := m) (S := S) (u := ⟨ℓ, by omega⟩)
    (by simp; omega) ⟨ℓ, by omega⟩).2 (Or.inl rfl)
  rw [he] at this
  simp at this

/-- **The conditional energy barrier of 3D hypergraph product codes fails** (Zhao,
arXiv:2506.19219, Sec. IV, the bound `Δ(L_Z) ≥ min {d_ℓ E_m : ℓ ≠ m}` stated after Theorem 16 under
Conjecture 12). For `m ≥ 3` let `A` be the comb code with a path of `(m+1)³` vertices and an
`(m+1) × (m+1)` grid, with its empty checks removed (checks of weight 2, every bit in at most 4
checks, `N = (m+1)³ + (m+1)²` bits). The 3D hypergraph product of `A, A, A` has Z logical
operators of energy barrier at most `4N`, while `d_ℓ E_m = d E ≥ (m + 1) N` for all `ℓ ≠ m`. -/
theorem zBarrier_hgp3_comb_lt (hm : 3 ≤ m) :
    let A := nz (checks ((m + 1) * (m + 1) * (m + 1)) m ((m + 1) * (m + 1)))
    let N := (m + 1) * (m + 1) * (m + 1) + (m + 1) * (m + 1)
    zBarrier (hgp3X A A A) (hgp3Z A A A) ≤ 4 * N ∧ (m + 1) * N ≤ distance A * barrier A ∧
      zBarrier (hgp3X A A A) (hgp3Z A A A) < distance A * barrier A ∧
      ∃ e, ZBarrierLE (hgp3X A A A) (hgp3Z A A A) e := by
  intro A N
  have hS : (m + 1) * (m + 1) = (m + 1) * (m + 1) := rfl
  have hm1 : 1 ≤ m := by omega
  obtain ⟨hup, hlow, hlt⟩ := barrier_tensor_lt hm
  have hcA : HasCodeword A := hasCodeword_nz (hasCodeword (by positivity))
  set U := (square (ℓ := (m + 1) * (m + 1) * (m + 1)) hS hm1).subtype
    fun c => checks ((m + 1) * (m + 1) * (m + 1)) m ((m + 1) * (m + 1)) c ≠ ∅
  have hv : (⟨_, nonempty_square (ℓ := (m + 1) * (m + 1) * (m + 1)) hS hm1⟩ :
      {c // checks ((m + 1) * (m + 1) * (m + 1)) m ((m + 1) * (m + 1)) c ≠ ∅}) ∈ U := by
    simp [U, square]
  have hU : ∀ x, Even (U.filter fun r => x ∈ A r).card := fun x => by
    rw [card_filter_subtype_nz]
    exact even_card_square hS hm1 x
  have hz := zBarrier_hgp3_le (Hb := A) (Hc := A) hv hU (hasCodeword_tensor hcA hcA)
  rw [barrier_tensor_nz] at hz
  have hdE : distance A * barrier A = distance (checks ((m + 1) * (m + 1) * (m + 1)) m
      ((m + 1) * (m + 1))) * barrier (checks ((m + 1) * (m + 1) * (m + 1)) m
      ((m + 1) * (m + 1))) := by
    simp only [A, distance_nz, barrier_nz]
  have hmin := min_le_left (distance (checks ((m + 1) * (m + 1) * (m + 1)) m ((m + 1) * (m + 1))) *
    barrier (checks ((m + 1) * (m + 1) * (m + 1)) m ((m + 1) * (m + 1))))
    (barrier (checks ((m + 1) * (m + 1) * (m + 1)) m ((m + 1) * (m + 1))) *
    distance (checks ((m + 1) * (m + 1) * (m + 1)) m ((m + 1) * (m + 1))))
  obtain ⟨T, hT, hTc⟩ := hasCodeword_tensor hcA hcA
  rw [hdE]
  exact ⟨hz.trans hup, hlow.trans hmin, hz.trans_lt (hlt.trans_le hmin),
    _, zBarrierLE_hgp3 hv hU (barrierLE_of_isCodeword hT hTc)⟩

end Comb

end EnergyBarrier
