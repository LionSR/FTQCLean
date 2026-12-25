/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CodeCounting
import FTQCLean.Stabilizer.Distance
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Gottesman's `[[2^m, 2^m - m - 2, 3]]` codes

For every `m ≥ 3` there is a qubit stabilizer code with parameters `[[2^m, 2^m - m - 2, 3]]`
(Gottesman 1996). These distance-three codes have the largest possible number of logical qubits
for their length (up to the rounding in the quantum Hamming bound `2^{n-k} ≥ 1 + 3n`).

**Construction.** Label the qubits by the vectors `a` of an `m`-dimensional `𝔽₂`-space `V` and fix
a linear map `A : V → V` such that `A` and `A - 1` are injective (multiplication by
`ω ∈ 𝔽_{2^m} \ 𝔽₂`). The stabilizer is spanned by `X^{⊗n}`, `Z^{⊗n}` and, for every linear
functional `φ` on `V`, the operator with `X`-part `a ↦ φ(a)` and `Z`-part `a ↦ φ(A a)`. These
`m + 2` generators are independent.

* **Commutation.** Every symplectic product is a sum over `V` of a function
  `(c + f(a)) (d + g(a))` with `f, g` linear. For `m ≥ 3` some `t ≠ 0` lies in `ker f ∩ ker g`, so
  the function is invariant under `a ↦ a + t` and its sum over `V` is even.
* **Distance.** A Pauli operator `(x | z)` commuting with all generators satisfies `∑ x_a = 0`,
  `∑ z_a = 0` and `∑_a (x_a A a - z_a a) = 0`. If its support has at most two points,
  the first two equations force it to be `ε` on the `X` part and `η` on the `Z` part of two
  points `p ≠ q`, and the third becomes `(ε A - η)(p + q) = 0`, so `ε = η = 0`.

## Main results

* `StabCode.Gottesman.isIsotropic`, `StabCode.Gottesman.finrank_W`,
  `StabCode.Gottesman.eq_zero_of_mem_dual`: the three properties above.
* `StabCode.Gottesman.exists_code`: the code for an abstract pair `(V, A)`.
* `StabCode.Gottesman.exists_gottesman`: a `[[2^m, 2^m - m - 2, 3]]` qubit code on the qubits
  `𝔽_{2^m}` for every `m ≥ 3`.

## References

* D. Gottesman, *Class of quantum error-correcting codes saturating the quantum Hamming bound*,
  Phys. Rev. A 54, 1862 (1996).
* A. R. Calderbank, E. M. Rains, P. W. Shor, N. J. A. Sloane, *Quantum error correction via codes
  over GF(4)*, IEEE Trans. Inf. Theory 44 (1998).
-/

open Finset Module

namespace StabCode.Gottesman

variable {V : Type*} [AddCommGroup V] [Module F2 V]

theorem add_self_eq_zero (t : V) : t + t = 0 := by
  rw [← two_smul F2 t, show (2 : F2) = 0 from rfl, zero_smul]

theorem neg_eq_self (t : V) : -t = t := by
  rw [← neg_one_smul F2 t, show (-1 : F2) = 1 from rfl, one_smul]

section Fintype

variable [Fintype V]

/-- A function `V → 𝔽₂` invariant under a nonzero translation has even total. -/
theorem sum_eq_zero_of_invariant {h : V → F2} {t : V} (ht : t ≠ 0)
    (hh : ∀ a, h (a + t) = h a) : ∑ a, h a = 0 := by
  refine Finset.sum_involution (fun a _ => a + t) (fun a _ => ?_) (fun a _ _ => ?_)
    (fun a _ => Finset.mem_univ _) (fun a _ => ?_)
  · rw [hh]
    rcases F2.eq_zero_or_eq_one (h a) with h0 | h0 <;> rw [h0] <;> rfl
  · intro hat
    exact ht (by simpa using congrArg (· - a) hat)
  · rw [add_assoc, add_self_eq_zero, add_zero]

end Fintype

/-- For `dim V ≥ 3`, two linear functionals have a common nonzero kernel vector. -/
theorem exists_ker [Module.Finite F2 V] (hm : 3 ≤ finrank F2 V) (f g : V →ₗ[F2] F2) :
    ∃ t : V, t ≠ 0 ∧ f t = 0 ∧ g t = 0 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (f.prod g)
  have h2 : finrank F2 (LinearMap.range (f.prod g)) ≤ 2 := by
    refine (Submodule.finrank_le _).trans ?_
    simp
  have h3 : LinearMap.ker (f.prod g) ≠ ⊥ := fun h => by
    rw [h, finrank_bot] at h1
    omega
  obtain ⟨t, ht, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h3
  rw [LinearMap.mem_ker, LinearMap.prod_apply, Prod.mk_eq_zero] at ht
  exact ⟨t, ht0, ht.1, ht.2⟩

/-- For `dim V ≥ 3` and linear `f, g`, `∑_a (c + f a)(d + g a) = 0` in `𝔽₂`. -/
theorem sum_affine_mul [Fintype V] (hm : 3 ≤ finrank F2 V) (f g : V →ₗ[F2] F2) (c d : F2) :
    ∑ a, (c + f a) * (d + g a) = 0 := by
  obtain ⟨t, ht, hf, hg⟩ := exists_ker hm f g
  exact sum_eq_zero_of_invariant ht fun a => by rw [map_add, map_add, hf, hg, add_zero, add_zero]

variable (A : V →ₗ[F2] V)

/-- The generator map `(c₁, c₂, φ) ↦ (c₁ + φ | c₂ + φ ∘ A)`. -/
def G : F2 × F2 × Module.Dual F2 V →ₗ[F2] Symp V F2 where
  toFun p := Symp.mk (fun a => p.1 + p.2.2 a) (fun a => p.2.1 + p.2.2 (A a))
  map_add' p q := by
    funext j
    cases j <;> simp [Symp.mk] <;> ring
  map_smul' c p := by
    funext j
    cases j <;> simp [Symp.mk] <;> ring

/-- The symplectic classes of the stabilizer. -/
def W : Submodule F2 (Symp V F2) := LinearMap.range (G A)

@[simp] theorem G_inl (p : F2 × F2 × Module.Dual F2 V) (a : V) :
    G A p (Sum.inl a) = p.1 + p.2.2 a := rfl

@[simp] theorem G_inr (p : F2 × F2 × Module.Dual F2 V) (a : V) :
    G A p (Sum.inr a) = p.2.1 + p.2.2 (A a) := rfl

theorem G_injective : Function.Injective (G A) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨c₁, c₂, φ⟩ h
  have h1 := congrFun h (Sum.inl 0)
  have h2 := congrFun h (Sum.inr 0)
  simp only [G_inl, G_inr, map_zero, add_zero, Pi.zero_apply] at h1 h2
  subst h1 h2
  have hφ : φ = 0 := LinearMap.ext fun a => by
    simpa using congrFun h (Sum.inl a)
  subst hφ
  rfl

theorem finrank_W [Module.Finite F2 V] : finrank F2 (W A) = finrank F2 V + 2 := by
  rw [W, LinearMap.finrank_range_of_inj (G_injective A)]
  simp only [Module.finrank_prod, Module.finrank_self, Subspace.dual_finrank_eq]
  ring

variable [Fintype V]

theorem isIsotropic (hm : 3 ≤ finrank F2 V) : Symp.IsIsotropic (W A) := by
  rw [Symp.isIsotropic_iff]
  rintro _ ⟨⟨c₁, c₂, φ⟩, rfl⟩ _ ⟨⟨d₁, d₂, ψ⟩, rfl⟩
  rw [Symp.form_apply]
  simp only [dotProduct, Symp.x_apply, Symp.z_apply, G_inl, G_inr]
  have e1 := sum_affine_mul hm (φ ∘ₗ A) ψ c₂ d₁
  have e2 := sum_affine_mul hm φ (ψ ∘ₗ A) c₁ d₂
  simp only [LinearMap.coe_comp, Function.comp_apply] at e1 e2
  rw [e1, e2, sub_zero]

/-- **Distance three.** A vector of weight at most two in the symplectic dual of `W A` is zero. -/
theorem eq_zero_of_mem_dual (hA : ∀ a, A a = 0 → a = 0) (hA1 : ∀ a, A a - a = 0 → a = 0)
    {v : Symp V F2} (hv : v ∈ Symp.dual (W A)) (hw : Symp.weight v < 3) : v = 0 := by
  classical
  have hgen : ∀ p : F2 × F2 × Module.Dual F2 V, ∑ a, ((p.2.1 + p.2.2 (A a)) * v (Sum.inl a) -
      (p.1 + p.2.2 a) * v (Sum.inr a)) = 0 := fun p => by
    have := Symp.mem_dual.1 hv _ ⟨p, rfl⟩
    rw [Symp.form_apply] at this
    simpa only [dotProduct, Symp.x_apply, Symp.z_apply, G_inl, G_inr, ← Finset.sum_sub_distrib]
      using this
  have hz : ∑ a, v (Sum.inr a) = 0 := by
    have := hgen (1, 0, 0)
    simpa using this
  have hx : ∑ a, v (Sum.inl a) = 0 := by
    have := hgen (0, 1, 0)
    simpa using this
  have hvec : ∑ a, (v (Sum.inl a) • A a - v (Sum.inr a) • a) = 0 := by
    refine (Module.forall_dual_apply_eq_zero_iff F2 _).1 fun φ => ?_
    have := hgen (0, 0, φ)
    simp only [zero_add] at this
    rw [map_sum, ← this]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, mul_comm (φ a)]
  by_contra hv0
  have hne : (Symp.support v).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    exact fun h => hv0 (Symp.support_eq_empty.1 h)
  have hout : ∀ a, a ∉ Symp.support v → v (Sum.inl a) = 0 ∧ v (Sum.inr a) = 0 :=
    fun a ha => Symp.notMem_support.1 ha
  have hcard : (Symp.support v).card = 1 ∨ (Symp.support v).card = 2 := by
    have := hne.card_pos
    unfold Symp.weight at hw
    omega
  rcases hcard with h1 | h2
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.1 h1
    have hp' : p ∈ Symp.support v := by rw [hp]; exact Finset.mem_singleton_self p
    have hoff : ∀ a, a ≠ p → v (Sum.inl a) = 0 ∧ v (Sum.inr a) = 0 := fun a ha =>
      hout a (by rw [hp]; simpa using ha)
    rw [Fintype.sum_eq_single p fun a ha => (hoff a ha).1] at hx
    rw [Fintype.sum_eq_single p fun a ha => (hoff a ha).2] at hz
    rcases Symp.mem_support.1 hp' with h | h
    · exact h hx
    · exact h hz
  · obtain ⟨p, q, hpq, hpq'⟩ := Finset.card_eq_two.1 h2
    have hp' : p ∈ Symp.support v := by rw [hpq']; simp
    have hoff : ∀ a, a ≠ p ∧ a ≠ q → v (Sum.inl a) = 0 ∧ v (Sum.inr a) = 0 := fun a ha =>
      hout a (by rw [hpq']; simp [ha.1, ha.2])
    rw [Fintype.sum_eq_add p q hpq fun a ha => (hoff a ha).1] at hx
    rw [Fintype.sum_eq_add p q hpq fun a ha => (hoff a ha).2] at hz
    rw [Fintype.sum_eq_add p q hpq fun a ha => by rw [(hoff a ha).1, (hoff a ha).2,
      zero_smul, zero_smul, sub_zero]] at hvec
    have hxq : v (Sum.inl q) = v (Sum.inl p) := by
      rcases F2.eq_zero_or_eq_one (v (Sum.inl p)) with h | h <;>
        rcases F2.eq_zero_or_eq_one (v (Sum.inl q)) with h' | h' <;>
        rw [h, h'] at hx ⊢ <;> exact absurd hx (by decide)
    have hzq : v (Sum.inr q) = v (Sum.inr p) := by
      rcases F2.eq_zero_or_eq_one (v (Sum.inr p)) with h | h <;>
        rcases F2.eq_zero_or_eq_one (v (Sum.inr q)) with h' | h' <;>
        rw [h, h'] at hz ⊢ <;> exact absurd hz (by decide)
    rw [hxq, hzq] at hvec
    have hvec' : v (Sum.inl p) • A (p + q) - v (Sum.inr p) • (p + q) = 0 := by
      rw [← hvec, map_add, smul_add, smul_add]
      abel
    have hsum : p + q ≠ 0 := fun h => hpq (by
      rw [← neg_eq_self q]
      exact eq_neg_of_add_eq_zero_left h)
    rcases Symp.mem_support.1 hp' with hxp | hzp
    · rcases F2.eq_zero_or_eq_one (v (Sum.inl p)) with h | h
      · exact hxp h
      rcases F2.eq_zero_or_eq_one (v (Sum.inr p)) with h' | h' <;> rw [h, h'] at hvec' <;>
        simp only [one_smul, zero_smul, sub_zero] at hvec'
      · exact hsum (hA _ hvec')
      · exact hsum (hA1 _ hvec')
    · rcases F2.eq_zero_or_eq_one (v (Sum.inr p)) with h' | h'
      · exact hzp h'
      rcases F2.eq_zero_or_eq_one (v (Sum.inl p)) with h | h <;> rw [h, h'] at hvec' <;>
        simp only [one_smul, zero_smul, zero_sub, neg_eq_zero] at hvec'
      · exact hsum hvec'
      · exact hsum (hA1 _ hvec')

/-- **Gottesman's codes, abstract version.** For an `𝔽₂`-space `V` of dimension `m ≥ 3` with a
linear map `A` such that `A` and `A - 1` are injective, there is a qubit stabilizer code on the
qubits `V` with `2^m - m - 2` logical qubits and distance at least three. -/
theorem exists_code (hm : 3 ≤ finrank F2 V) (hA : ∀ a, A a = 0 → a = 0)
    (hA1 : ∀ a, A a - a = 0 → a = 0) :
    ∃ S : StabCode V, S.numLogical + finrank F2 V + 2 = Fintype.card V ∧ S.DistGE 3 := by
  let S := ofSigns (isIsotropic A hm) fun _ => true
  have hS : S.hat = W A := hat_ofSigns _ _
  refine ⟨S, ?_, ?_⟩
  · have h := S.rank_add_numLogical
    rw [rank, hS, finrank_W] at h
    omega
  · rw [distGE_iff_symp, hS]
    intro v hv hw
    rw [eq_zero_of_mem_dual A hA hA1 hv hw]
    exact Submodule.zero_mem _

end StabCode.Gottesman

namespace StabCode.Gottesman

/-- The Galois field as a finite type, to label qubits. -/
noncomputable local instance (m : ℕ) : Fintype (GaloisField 2 m) := Fintype.ofFinite _

/-- **Gottesman's `[[2^m, 2^m - m - 2, 3]]` codes.** For every `m ≥ 3` there is a qubit
stabilizer code on the `2^m` qubits labelled by `𝔽_{2^m}` with `2^m - m - 2` logical qubits and
distance at least three. -/
theorem exists_gottesman {m : ℕ} (hm : 3 ≤ m) :
    ∃ S : StabCode (GaloisField 2 m), S.numLogical = 2 ^ m - m - 2 ∧ S.DistGE 3 := by
  classical
  have hm0 : m ≠ 0 := by omega
  have hcard : Fintype.card (GaloisField 2 m) = 2 ^ m := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 m hm0]
  have hfin : finrank F2 (GaloisField 2 m) = m := GaloisField.finrank 2 hm0
  obtain ⟨ω, hω0, hω1⟩ : ∃ ω : GaloisField 2 m, ω ≠ 0 ∧ ω ≠ 1 := by
    by_contra h
    push Not at h
    have hsub : (Finset.univ : Finset (GaloisField 2 m)) ⊆ {0, 1} := fun a _ => by
      by_cases ha : a = 0
      · simp [ha]
      · simp [h a ha]
    have := Finset.card_le_card hsub
    rw [Finset.card_univ, hcard] at this
    have h8 : 2 ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    have := Finset.card_le_two (a := (0 : GaloisField 2 m)) (b := 1)
    omega
  obtain ⟨S, h1, h2⟩ := exists_code (V := GaloisField 2 m) (LinearMap.mulLeft F2 ω)
    (by rw [hfin]; exact hm) (fun a ha => (mul_eq_zero.1 ha).resolve_left hω0)
    (fun a ha => by
      rw [LinearMap.mulLeft_apply, ← sub_one_mul] at ha
      exact (mul_eq_zero.1 ha).resolve_left (sub_ne_zero.2 hω1))
  refine ⟨S, ?_, h2⟩
  rw [hfin, hcard] at h1
  omega

end StabCode.Gottesman
