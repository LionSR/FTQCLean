/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CSS
import Mathlib.Data.Nat.Choose.Sum

/-!
# Quantum key distribution: the CSS-code reduction of Shor and Preskill

Shor and Preskill proved the security of BB84 by a chain of reductions starting from the
entanglement-distillation protocol of Lo and Chau. In the intermediate *CSS protocol* Alice
encodes a random key in the CSS code `CSS(C₁, C₂)` (`C₂ ≤ C₁` binary linear codes), shifted by a
random bit-flip syndrome `x` and phase-flip syndrome `z`: she sends the coset state

`|ψ_{x,z}⟩ = ∑_{w ∈ C₂} (-1)^{z · (x + w)} |x + w⟩`,

announces `x` and `z`, and Bob corrects bit flips with `C₁` and phase flips with `C₂^⊥` before
measuring the key `x + C₂ ∈ C₁ / C₂`. The algebraic facts that turn this into BB84 are proved
here.

* **Phase errors only shift the phase syndrome**: `Z^e |ψ_{x,z}⟩ = |ψ_{x,z+e}⟩`, and bit errors
  shift the coset, `X^e |ψ_{x,z}⟩ = ± |ψ_{x+e,z}⟩`.
* **The Z-basis measurement ignores phases**: the outcome of measuring `|ψ_{x,z}⟩` in the
  computational basis is uniformly distributed on the coset `x + C₂`, whatever `z`, and the
  distribution of a Z-basis measurement is unchanged by any phase error. Hence Bob need not
  correct phase errors, and every outcome determines the key `x + C₂` (*privacy amplification*:
  the key is the class of the raw string modulo `C₂`).
* **Alice need not announce `z`**: averaged over the uniformly random `z`, the state she sends is
  `∑_z |ψ_{x,z}⟩⟨ψ_{x,z}| = 2^n ∑_{w ∈ C₂} |x + w⟩⟨x + w|`, the uniform classical mixture of the
  words of the coset in the computational basis, which is what Alice sends in BB84.
* **Bit-error correction is classical**: if Bob's measured string is a word of the coset plus
  an error that the classical decoder of `C₁` corrects, his key equals Alice's.
* **The key is uniform**: a uniformly random codeword of `C₁` has a uniformly random class in
  `C₁ / C₂`; there are `|C₁| / |C₂|` keys.
* The coset states are orthogonal unless their labels agree modulo `C₂` and `C₂^⊥`, each of
  squared norm `|C₂|`.
* **Parameter estimation by random sampling**: if `m` of the `N` positions are chosen uniformly
  at random to be tested, the expected fraction of errors among the tested positions equals the
  expected fraction among the untested ones (the identity behind the estimate of the phase-error
  rate from the test bits), and the error rates on the tested and on the untested positions
  differ by at least `δ` with probability at most `w (N - w) / ((N - 1) m (N - m) δ²)`, `w` being
  the number of errors (Chebyshev's inequality for the hypergeometric distribution).

The asymptotic statement, a key rate `1 - 2 H(δ)` from CSS codes meeting the Gilbert-Varshamov
bound, is not formalized here.

Sources:
* P. W. Shor, J. Preskill, *Simple proof of security of the BB84 quantum key distribution
  protocol*, Phys. Rev. Lett. 85, 441 (2000).
* H.-K. Lo, H. F. Chau, *Unconditional security of quantum key distribution over arbitrarily long
  distances*, Science 283, 2050 (1999).
* Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 21.1 (title only);
  Section 5.1 (CSS codes, eqs. (5.4)-(5.6)).

## Main definitions

* `ShorPreskill.sign z v`: the sign `(-1)^{z · v}`.
* `ShorPreskill.cssState C₂ x z`: the coset state `|ψ_{x,z}⟩`.
* `ShorPreskill.keyOf C₁ C₂`: the key map `C₁ → C₁ / C₂`.
* `ShorPreskill.testSets α m`: the sets of `m` tested positions among the positions `α`.

## Main statements

* `ShorPreskill.sum_sign`, `ShorPreskill.sum_sign_mem`: character sums over all words and over
  a linear code.
* `ShorPreskill.toMatrix_ofZ_mulVec_cssState`, `ShorPreskill.toMatrix_ofX_mulVec_cssState`:
  the action of phase and bit errors.
* `ShorPreskill.normSq_cssState`, `ShorPreskill.normSq_toMatrix_ofZ_mulVec`: Z-basis statistics.
* `ShorPreskill.sum_vecMulVec_cssState`: **the average over the phase syndrome is a classical
  mixture of the coset**.
* `ShorPreskill.star_cssState_dotProduct`: inner products of coset states.
* `ShorPreskill.keyOf_decode_eq`: Bob's key equals Alice's after classical error correction.
* `ShorPreskill.card_keyOf_fiber`, `ShorPreskill.card_key_mul_card`: uniformity and number of
  keys.
* `ShorPreskill.sum_card_sdiff`, `ShorPreskill.sum_card_inter_add_sum_card_sdiff`,
  `ShorPreskill.sampled_unbiased`: the first moments of random sampling.
* `ShorPreskill.sum_card_sdiff_sq`, `ShorPreskill.sum_sq_deviation`,
  `ShorPreskill.card_deviation_le`: the second moment, the hypergeometric variance and the
  Chebyshev bound; `ShorPreskill.card_rate_deviation_le`: **the tested error rate estimates the
  untested one**.
-/

open Matrix Finset

namespace ShorPreskill

section Coset

variable {ι : Type}

/-! ### Signs and character sums -/

/-- In characteristic two every word is its own negative. -/
theorem neg_word (a : ι → F2) : -a = a :=
  funext fun i ↦ ZMod.neg_eq_self_mod_two (a i)

/-- In characteristic two `a + a = 0`. -/
theorem add_self_word (a : ι → F2) : a + a = 0 :=
  funext fun i ↦ CharTwo.add_self_eq_zero (a i)

/-- In characteristic two `a + b = 0` exactly when `a = b`. -/
theorem add_eq_zero_word {a b : ι → F2} : a + b = 0 ↔ a = b := by
  rw [add_eq_zero_iff_eq_neg, neg_word]

/-- The sign `(-1)^a` of a bit is a character. -/
theorem neg_one_pow_val_add (a b : F2) :
    (-1 : ℂ) ^ (a + b).val = (-1) ^ a.val * (-1) ^ b.val := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [show (1 : F2) + 1 = 0 from rfl, show (1 : ZMod 2).val = 1 from rfl]

variable [Fintype ι]

/-- The sign `(-1)^{z · v}` of the phase `Z^z` on the basis state `|v⟩`. -/
noncomputable def sign (z v : ι → F2) : ℂ := (-1) ^ (z ⬝ᵥ v).val

theorem sign_add_left (z z' v : ι → F2) : sign (z + z') v = sign z v * sign z' v := by
  rw [sign, add_dotProduct, neg_one_pow_val_add]
  rfl

theorem sign_add_right (z v v' : ι → F2) : sign z (v + v') = sign z v * sign z v' := by
  rw [sign, dotProduct_add, neg_one_pow_val_add]
  rfl

theorem sign_comm (z v : ι → F2) : sign z v = sign v z := by
  rw [sign, sign, dotProduct_comm]

theorem sign_zero_left (v : ι → F2) : sign 0 v = 1 := by
  simp [sign]

theorem sign_zero_right (z : ι → F2) : sign z 0 = 1 := by
  simp [sign]

theorem sign_eq_one_or (z v : ι → F2) : sign z v = 1 ∨ sign z v = -1 := by
  rcases F2.eq_zero_or_eq_one (z ⬝ᵥ v) with h | h <;> simp [sign, h,
    show (1 : ZMod 2).val = 1 from rfl]

theorem sign_mul_self (z v : ι → F2) : sign z v * sign z v = 1 := by
  rcases sign_eq_one_or z v with h | h <;> rw [h] <;> norm_num

theorem star_sign (z v : ι → F2) : star (sign z v) = sign z v := by
  rcases sign_eq_one_or z v with h | h <;> rw [h] <;> simp

theorem sign_of_dotProduct_eq_one {z v : ι → F2} (h : z ⬝ᵥ v = 1) : sign z v = -1 := by
  simp [sign, h, show (1 : ZMod 2).val = 1 from rfl]

variable [DecidableEq ι]

/-- **The character sum over all words**: `∑_z (-1)^{z · y} = 2^n` if `y = 0` and `0`
otherwise. -/
theorem sum_sign (y : ι → F2) :
    ∑ z : ι → F2, sign z y = if y = 0 then (2 : ℂ) ^ Fintype.card ι else 0 := by
  classical
  split_ifs with hy
  · subst hy
    simp [sign_zero_right]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    have hyi : y i = 1 := F2.eq_one_of_ne_zero hi
    have hd : Pi.single i 1 ⬝ᵥ y = 1 := by rw [single_dotProduct, one_mul, hyi]
    set S := ∑ z : ι → F2, sign z y
    have hS : S = -S := by
      calc S = ∑ z : ι → F2, sign (z + Pi.single i 1) y :=
            (Fintype.sum_equiv (Equiv.addRight (Pi.single i 1)) _ _ fun _ ↦ rfl).symm
        _ = -S := by
          simp only [sign_add_left, sign_of_dotProduct_eq_one hd, mul_neg_one,
            Finset.sum_neg_distrib, S]
    have : (2 : ℂ) * S = 0 := by linear_combination hS
    simpa using this

open scoped Classical in
/-- **The character sum over a linear code**: `∑_{w ∈ C} (-1)^{z · w} = |C|` if `z ∈ C^⊥` and `0`
otherwise. -/
theorem sum_sign_mem (C : LinearCode F2 ι) (z : ι → F2) :
    ∑ w : ι → F2, (if w ∈ C then sign z w else 0) =
      if z ∈ C.dual then (Nat.card C : ℂ) else 0 := by
  split_ifs with hz
  · have h1 : ∀ w : ι → F2, (if w ∈ C then sign z w else 0) = if w ∈ C then 1 else 0 := by
      intro w
      split_ifs with hw
      · rw [sign, dotProduct_comm, LinearCode.mem_dual.mp hz w hw]
        simp
      · rfl
    simp only [h1, Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
  · obtain ⟨w₀, hw₀, hne⟩ : ∃ w₀ ∈ C, w₀ ⬝ᵥ z ≠ 0 := by
      by_contra h
      push Not at h
      exact hz (LinearCode.mem_dual.mpr h)
    have hd : z ⬝ᵥ w₀ = 1 := by rw [dotProduct_comm]; exact F2.eq_one_of_ne_zero hne
    set S := ∑ w : ι → F2, (if w ∈ C then sign z w else 0)
    have hS : S = -S := by
      calc S = ∑ w : ι → F2, (if w + w₀ ∈ C then sign z (w + w₀) else 0) :=
            (Fintype.sum_equiv (Equiv.addRight w₀) _ _ fun _ ↦ rfl).symm
        _ = -S := by
          simp only [S, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [show (w + w₀ ∈ C ↔ w ∈ C) from ⟨fun h ↦ by simpa using C.sub_mem h hw₀,
            fun h ↦ C.add_mem h hw₀⟩, sign_add_right, sign_of_dotProduct_eq_one hd]
          split_ifs <;> simp
    have : (2 : ℂ) * S = 0 := by linear_combination hS
    simpa using this

/-! ### Phase and bit errors on basis states -/

/-- The phase error `Z^b` multiplies the amplitude of `|v⟩` by `(-1)^{b · v}`. -/
theorem toMatrix_ofZ_mulVec (b : ι → F2) (ψ : (ι → F2) → ℂ) :
    Pauli.toMatrix (Pauli.ofZ b) *ᵥ ψ = fun v ↦ sign b v * ψ v := by
  ext t
  simp only [mulVec, dotProduct, Pauli.toMatrix_apply, GenPauli.ofZ_x, GenPauli.ofZ_z,
    GenPauli.ofZ_phase, add_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, show (0 : ZMod 4).val = 0 from rfl, pow_zero, one_mul]
  rfl

/-- The bit error `X^a` sends the amplitude of `|v⟩` to `|v + a⟩`. -/
theorem toMatrix_ofX_mulVec (a : ι → F2) (ψ : (ι → F2) → ℂ) :
    Pauli.toMatrix (Pauli.ofX a) *ᵥ ψ = fun v ↦ ψ (v + a) := by
  ext t
  simp only [mulVec, dotProduct]
  rw [Finset.sum_eq_single (t + a)]
  · rw [Pauli.toMatrix_apply, GenPauli.ofX_x, GenPauli.ofX_z, GenPauli.ofX_phase, add_assoc,
      add_self_word, add_zero, ite_eq_left rfl, zero_dotProduct]
    simp [show (0 : ZMod 4).val = 0 from rfl, show (0 : F2).val = 0 from rfl]
  · intro s _ hs
    rw [Pauli.toMatrix_apply, GenPauli.ofX_x, ite_eq_right, zero_mul]
    intro hts
    exact hs (by rw [hts, add_assoc, add_self_word, add_zero])
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem


/-! ### The coset states of Shor and Preskill -/

open scoped Classical in
/-- The (unnormalized) **coset state** `|ψ_{x,z}⟩ = ∑_{w ∈ C₂} (-1)^{z · (x + w)} |x + w⟩` of the
CSS code shifted by the bit-flip syndrome `x` and the phase-flip syndrome `z` (Shor-Preskill
2000, the states `|ψ_{v,z}⟩`; with the global phase `(-1)^{z · x}` absorbed). -/
noncomputable def cssState (C₂ : LinearCode F2 ι) (x z : ι → F2) : (ι → F2) → ℂ :=
  fun v ↦ if v - x ∈ C₂ then sign z v else 0

omit [DecidableEq ι] in
open scoped Classical in
theorem cssState_apply (C₂ : LinearCode F2 ι) (x z v : ι → F2) :
    cssState C₂ x z v = if v - x ∈ C₂ then sign z v else 0 :=
  rfl

omit [DecidableEq ι] in
/-- The coset state depends on `x` only through its class modulo `C₂`. -/
theorem cssState_eq_of_sub_mem {C₂ : LinearCode F2 ι} {x x' : ι → F2} (h : x - x' ∈ C₂)
    (z : ι → F2) : cssState C₂ x z = cssState C₂ x' z := by
  classical
  funext v
  simp only [cssState_apply]
  have : v - x ∈ C₂ ↔ v - x' ∈ C₂ := by
    constructor
    · intro hv
      simpa [sub_add_sub_cancel'] using C₂.add_mem hv h
    · intro hv
      have := C₂.sub_mem hv h
      rwa [sub_sub_sub_cancel_right] at this
  simp only [this]

/-- **Phase errors shift the phase syndrome**: `Z^e |ψ_{x,z}⟩ = |ψ_{x,z+e}⟩`. -/
theorem toMatrix_ofZ_mulVec_cssState (C₂ : LinearCode F2 ι) (x z e : ι → F2) :
    Pauli.toMatrix (Pauli.ofZ e) *ᵥ cssState C₂ x z = cssState C₂ x (z + e) := by
  classical
  rw [toMatrix_ofZ_mulVec]
  funext v
  simp only [cssState_apply, mul_ite, mul_zero, sign_add_left]
  split_ifs <;> ring

/-- **Bit errors shift the coset**: `X^e |ψ_{x,z}⟩ = (-1)^{z · e} |ψ_{x+e,z}⟩`. -/
theorem toMatrix_ofX_mulVec_cssState (C₂ : LinearCode F2 ι) (x z e : ι → F2) :
    Pauli.toMatrix (Pauli.ofX e) *ᵥ cssState C₂ x z = sign z e • cssState C₂ (x + e) z := by
  classical
  rw [toMatrix_ofX_mulVec]
  funext v
  have hsub : v + e - x = v - (x + e) := by
    rw [sub_add_eq_sub_sub, sub_eq_add_neg (v - x), neg_word e]
    abel
  simp only [cssState_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_zero, hsub,
    sign_add_right]
  split_ifs <;> ring

omit [DecidableEq ι] in
open scoped Classical in
/-- **Z-basis statistics of a coset state**: the probability weight `|ψ_{x,z}(v)|²` is `1` on the
coset `x + C₂` and `0` elsewhere, whatever the phase syndrome `z`. -/
theorem normSq_cssState (C₂ : LinearCode F2 ι) (x z v : ι → F2) :
    Complex.normSq (cssState C₂ x z v) = if v - x ∈ C₂ then 1 else 0 := by
  rw [cssState_apply]
  split_ifs
  · rcases sign_eq_one_or z v with h | h <;> rw [h] <;> simp
  · simp

/-- **Phase errors do not change Z-basis statistics**: for every state `ψ` and every phase error
`Z^e`, measuring in the computational basis gives the same distribution. Hence Bob's key does
not depend on whether phase errors were corrected. -/
theorem normSq_toMatrix_ofZ_mulVec (e : ι → F2) (ψ : (ι → F2) → ℂ) (v : ι → F2) :
    Complex.normSq ((Pauli.toMatrix (Pauli.ofZ e) *ᵥ ψ) v) = Complex.normSq (ψ v) := by
  rw [toMatrix_ofZ_mulVec, Complex.normSq_mul]
  rcases sign_eq_one_or e v with h | h <;> rw [h] <;> simp

/-- The squared norm of a coset state is `|C₂|`. -/
theorem star_cssState_dotProduct_self (C₂ : LinearCode F2 ι) (x z : ι → F2) :
    star (cssState C₂ x z) ⬝ᵥ cssState C₂ x z = (Nat.card C₂ : ℂ) := by
  classical
  have h : ∀ v, star (cssState C₂ x z v) * cssState C₂ x z v = if v - x ∈ C₂ then 1 else 0 := by
    intro v
    simp only [cssState_apply]
    split_ifs
    · rw [star_sign, sign_mul_self]
    · simp
  simp only [dotProduct, Pi.star_apply, h]
  rw [show (∑ v : ι → F2, if v - x ∈ C₂ then (1 : ℂ) else 0) =
      ∑ w : ι → F2, if w ∈ C₂ then (1 : ℂ) else 0 from
    Fintype.sum_equiv (Equiv.subRight x) _ _ fun _ ↦ rfl, Finset.sum_boole,
    Nat.card_eq_fintype_card, Fintype.card_subtype]

open scoped Classical in
/-- **Inner products of coset states**: `⟨ψ_{x,z}, ψ_{x',z'}⟩` vanishes unless `x - x' ∈ C₂` and
`z + z' ∈ C₂^⊥`, in which case it is `(-1)^{(z + z') · x} |C₂|`. The coset states with labels
in `C₁ / C₂ × (ι → F2) / C₂^⊥` form an orthogonal basis of the space. -/
theorem star_cssState_dotProduct (C₂ : LinearCode F2 ι) (x x' z z' : ι → F2) :
    star (cssState C₂ x z) ⬝ᵥ cssState C₂ x' z' =
      if x - x' ∈ C₂ ∧ z + z' ∈ C₂.dual then sign (z + z') x * Nat.card C₂ else 0 := by
  by_cases hx : x - x' ∈ C₂
  · rw [cssState_eq_of_sub_mem (C₂ := C₂) (x := x') (x' := x) (by simpa using C₂.neg_mem hx)]
    have h : ∀ v, star (cssState C₂ x z v) * cssState C₂ x z' v =
        if v - x ∈ C₂ then sign (z + z') v else 0 := by
      intro v
      simp only [cssState_apply, sign_add_left]
      split_ifs
      · rw [star_sign]
      · simp
    simp only [dotProduct, Pi.star_apply, h]
    rw [Fintype.sum_equiv (Equiv.subRight x) _
      (fun w ↦ if w ∈ C₂ then sign (z + z') (w + x) else 0) fun v ↦ by simp]
    have hw : ∀ w : ι → F2, (if w ∈ C₂ then sign (z + z') (w + x) else 0) =
        (if w ∈ C₂ then sign (z + z') w else 0) * sign (z + z') x := by
      intro w
      rw [sign_add_right, ite_zero_mul]
    rw [Finset.sum_congr rfl fun w _ ↦ hw w, ← Finset.sum_mul, sum_sign_mem]
    simp only [hx, true_and]
    split_ifs <;> ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hx)]
    simp only [dotProduct, Pi.star_apply, cssState_apply]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    split_ifs with h1 h2
    · exact absurd (by simpa using C₂.sub_mem h2 h1) hx
    · simp
    · simp
    · simp

open scoped Classical in
/-- **Alice need not announce the phase syndrome** (Shor-Preskill 2000): averaged over the
uniformly random phase syndrome `z`, the coset state is the uniform classical mixture of the
words of the coset `x + C₂` in the computational basis:
`∑_z |ψ_{x,z}⟩⟨ψ_{x,z}| = 2^n ∑_{w ∈ C₂} |x + w⟩⟨x + w|`. This is the state Alice sends in BB84
when she sends the bits of a random word of `x + C₂` in the computational basis. -/
theorem sum_vecMulVec_cssState (C₂ : LinearCode F2 ι) (x : ι → F2) :
    ∑ z : ι → F2, vecMulVec (cssState C₂ x z) (star (cssState C₂ x z)) =
      (2 : ℂ) ^ Fintype.card ι • diagonal (fun v ↦ if v - x ∈ C₂ then (1 : ℂ) else 0) := by
  ext u v
  rw [Matrix.sum_apply]
  simp only [vecMulVec_apply, Pi.star_apply, cssState_apply, Matrix.smul_apply, diagonal_apply,
    smul_eq_mul]
  by_cases hu : u - x ∈ C₂
  · by_cases hv : v - x ∈ C₂
    · simp only [hu, hv, ite_true, star_sign]
      have : ∀ z : ι → F2, sign z u * sign z v = sign z (u + v) := fun z ↦
        (sign_add_right z u v).symm
      simp only [this]
      rw [sum_sign]
      by_cases huv : u = v
      · subst huv
        simp [add_self_word]
      · have : u + v ≠ 0 := fun h ↦ huv (add_eq_zero_word.mp h)
        simp [this, huv]
    · have huv : u ≠ v := fun h ↦ hv (h ▸ hu)
      simp [hv, huv]
  · simp [hu]

end Coset

/-! ### The key -/

section Key

variable {ι : Type}

/-- The **key map** of the CSS protocol: a codeword of `C₁` is mapped to its class in `C₁ / C₂`
(Shor-Preskill 2000: the key is `v + C₂`). -/
def keyOf (C₁ C₂ : LinearCode F2 ι) : C₁ →ₗ[F2] C₁ ⧸ C₂.comap C₁.subtype :=
  (C₂.comap C₁.subtype).mkQ

/-- Two codewords of `C₁` give the same key exactly when they differ by a word of `C₂`. -/
theorem keyOf_eq_keyOf_iff {C₁ C₂ : LinearCode F2 ι} {v w : C₁} :
    keyOf C₁ C₂ v = keyOf C₁ C₂ w ↔ (v : ι → F2) - w ∈ C₂ := by
  rw [keyOf, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
    Submodule.mem_comap]
  rfl

/-- **Every Z-basis outcome determines the key**: when `x ∈ C₁` and `C₂ ≤ C₁`, every word `v` in
the support of `|ψ_{x,z}⟩` lies in `C₁` and has the key of `x`. -/
theorem keyOf_eq_of_mem_support {C₁ C₂ : LinearCode F2 ι} (h : C₂ ≤ C₁) {x v : ι → F2}
    (hx : x ∈ C₁) (hv : v - x ∈ C₂) :
    ∃ hv1 : v ∈ C₁, keyOf C₁ C₂ ⟨v, hv1⟩ = keyOf C₁ C₂ ⟨x, hx⟩ := by
  have hv1 : v ∈ C₁ := by simpa using C₁.add_mem (h hv) hx
  exact ⟨hv1, keyOf_eq_keyOf_iff.mpr hv⟩

/-- **Bob's key equals Alice's after classical error correction** (Shor-Preskill 2000): if
`dec` corrects the bit errors in a set `E` for the code `C₁`, Alice's coset state has bit-flip
syndrome `x ∈ C₁`, Bob's computational-basis outcome is `v` with `v - x ∈ C₂` (any phase errors
and any phase syndrome are irrelevant, `normSq_cssState`), and the bit error is `e ∈ E`, then the
key of `dec (v + e)` is the key of `x`. -/
theorem keyOf_decode_eq {C₁ C₂ : LinearCode F2 ι} (h : C₂ ≤ C₁) {E : Set (ι → F2)}
    {dec : (ι → F2) → (ι → F2)} (hdec : ∀ c ∈ C₁, ∀ e ∈ E, dec (c + e) = c) {x v e : ι → F2}
    (hx : x ∈ C₁) (hv : v - x ∈ C₂) (he : e ∈ E) :
    ∃ hd : dec (v + e) ∈ C₁, keyOf C₁ C₂ ⟨dec (v + e), hd⟩ = keyOf C₁ C₂ ⟨x, hx⟩ := by
  obtain ⟨hv1, hkey⟩ := keyOf_eq_of_mem_support h hx hv
  rw [hdec v hv1 e he]
  exact ⟨hv1, hkey⟩

/-- **The key is uniform**: every key class has exactly `|C₂|` preimages in `C₁`, so a uniformly
random codeword of `C₁` gives a uniformly random key. -/
theorem card_keyOf_fiber (C₁ C₂ : LinearCode F2 ι) (h : C₂ ≤ C₁) (κ : C₁ ⧸ C₂.comap C₁.subtype) :
    Nat.card {v : C₁ // keyOf C₁ C₂ v = κ} = Nat.card C₂ := by
  obtain ⟨v₀, rfl⟩ := (C₂.comap C₁.subtype).mkQ_surjective κ
  refine Nat.card_congr
    { toFun := fun v ↦ ⟨(v.val : ι → F2) - v₀, keyOf_eq_keyOf_iff.mp v.property⟩
      invFun := fun w ↦ ⟨⟨w.val + v₀, C₁.add_mem (h w.property) v₀.property⟩,
        keyOf_eq_keyOf_iff.mpr (by simp [w.property])⟩
      left_inv := fun v ↦ by ext; simp
      right_inv := fun w ↦ by ext; simp }

/-- **The number of keys**: `|C₁ / C₂| |C₂| = |C₁|`; the key has `dim C₁ - dim C₂` bits. -/
theorem card_key_mul_card (C₁ C₂ : LinearCode F2 ι) (h : C₂ ≤ C₁) :
    Nat.card (C₁ ⧸ C₂.comap C₁.subtype) * Nat.card C₂ = Nat.card C₁ := by
  have e : C₂.comap C₁.subtype ≃ C₂ :=
    { toFun := fun w ↦ ⟨w.val.val, w.property⟩
      invFun := fun w ↦ ⟨⟨w.val, h w.property⟩, w.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Nat.card_congr e, mul_comm, ← Submodule.card_eq_card_quotient_mul_card]

end Key

/-! ### Parameter estimation by random sampling

Of the `N` transmitted qubits, `m` positions chosen uniformly at random are tested, and the error
rate observed on them is used to estimate the error rate on the untested positions, which carry
the key. With `E` the set of positions in error, `w = |E|`, the number of errors among the
untested positions `X_T = |E \ T|` is hypergeometric: its mean is `w (N - m) / N` and its
variance `(N - m) m w (N - w) / (N² (N - 1))`. -/

section Sampling

variable {α : Type} [Fintype α] [DecidableEq α]

variable (α) in
/-- The possible sets of `m` tested positions, each chosen with the same probability. -/
def testSets (m : ℕ) : Finset (Finset α) :=
  powersetCard m univ

omit [DecidableEq α] in
theorem card_testSets (m : ℕ) : #(testSets α m) = (Fintype.card α).choose m := by
  rw [testSets, card_powersetCard, card_univ]

/-- The test sets avoiding a set `S` of positions are the subsets of its complement. -/
theorem filter_disjoint_testSets (m : ℕ) (S : Finset α) :
    (testSets α m).filter (fun T ↦ Disjoint T S) = powersetCard m Sᶜ := by
  ext T
  simp [testSets, mem_powersetCard, subset_compl_iff_disjoint_right, and_comm]

/-- The number of test sets avoiding `S` is `(N - |S|) choose m`. -/
theorem card_filter_disjoint_testSets (m : ℕ) (S : Finset α) :
    #((testSets α m).filter (fun T ↦ Disjoint T S)) = (Fintype.card α - #S).choose m := by
  rw [filter_disjoint_testSets, card_powersetCard, card_compl]

omit [Fintype α] in
/-- The untested errors as a sum of indicators. -/
theorem card_sdiff_eq_sum (E T : Finset α) :
    (#(E \ T) : ℝ) = ∑ i ∈ E, if Disjoint T {i} then (1 : ℝ) else 0 := by
  rw [sdiff_eq_filter, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  simp [disjoint_singleton_right]

/-- **The first moment**: summed over the test sets, the number of untested errors is
`w ((N - 1) choose m)`. -/
theorem sum_card_sdiff (m : ℕ) (E : Finset α) :
    ∑ T ∈ testSets α m, (#(E \ T) : ℝ) = #E * ((Fintype.card α - 1).choose m : ℕ) := by
  simp only [card_sdiff_eq_sum]
  rw [sum_comm]
  have h : ∀ i ∈ E, ∑ T ∈ testSets α m, (if Disjoint T {i} then (1 : ℝ) else 0) =
      ((Fintype.card α - 1).choose m : ℕ) := by
    intro i _
    rw [sum_boole, card_filter_disjoint_testSets, card_singleton]
  rw [sum_congr rfl h, sum_const, nsmul_eq_mul]

/-- The sampled and untested errors add up to all the errors. -/
theorem sum_card_inter_add_sum_card_sdiff (m : ℕ) (E : Finset α) :
    ∑ T ∈ testSets α m, (#(E ∩ T) : ℝ) + ∑ T ∈ testSets α m, (#(E \ T) : ℝ) =
      #E * ((Fintype.card α).choose m : ℕ) := by
  rw [← sum_add_distrib]
  have h : ∀ T ∈ testSets α m, (#(E ∩ T) : ℝ) + #(E \ T) = #E := fun T _ ↦ by
    rw [← Nat.cast_add, card_inter_add_card_sdiff]
  rw [sum_congr rfl h, sum_const, card_testSets, nsmul_eq_mul, mul_comm]

/-- `C(N - 1, m) N = C(N, m) (N - m)` in the reals. -/
theorem choose_pred_mul (N m : ℕ) (hN : 1 ≤ N) :
    ((N - 1).choose m : ℝ) * N = (N.choose m : ℝ) * ((N : ℝ) - m) := by
  have h := Nat.choose_mul_succ_eq (N - 1) m
  rw [Nat.sub_add_cancel hN] at h
  rcases le_or_gt m N with hm | hm
  · rw [show ((N : ℝ) - m) = ((N - m : ℕ) : ℝ) by push_cast [hm]; ring]
    exact_mod_cast h
  · rw [Nat.choose_eq_zero_of_lt hm, Nat.choose_eq_zero_of_lt (by omega)]
    simp

/-- **Random sampling is unbiased** (the estimate behind Shor-Preskill's parameter estimation):
the expected fraction of errors among the `m` tested positions equals the expected fraction
among the `N - m` untested ones,
`(N - m) ∑_T |E ∩ T| = m ∑_T |E \ T|`. -/
theorem sampled_unbiased (m : ℕ) (E : Finset α) :
    ((Fintype.card α : ℝ) - m) * ∑ T ∈ testSets α m, (#(E ∩ T) : ℝ) =
      m * ∑ T ∈ testSets α m, (#(E \ T) : ℝ) := by
  set N := Fintype.card α
  have h1 := sum_card_inter_add_sum_card_sdiff m E
  have h2 := sum_card_sdiff m E
  rcases Nat.eq_zero_or_pos N with hN | hN
  · have : #E = 0 := by
      have := card_le_univ E
      omega
    have hE : ∑ T ∈ testSets α m, (#(E ∩ T) : ℝ) = 0 := by
      refine sum_eq_zero fun T _ ↦ ?_
      have : #(E ∩ T) ≤ #E := card_le_card inter_subset_left
      simp only [Nat.cast_eq_zero]
      omega
    rw [hE, h2, this]
    simp
  have h3 := choose_pred_mul N m hN
  rw [h2] at h1 ⊢
  have hS : ∑ T ∈ testSets α m, (#(E ∩ T) : ℝ) =
      #E * (N.choose m : ℕ) - #E * ((N - 1).choose m : ℕ) := by linarith
  rw [hS]
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hb : ((N - 1).choose m : ℝ) = (N.choose m : ℝ) * ((N : ℝ) - m) / N := by
    rw [eq_div_iff hNr, h3]
  rw [hb]
  field_simp
  ring

omit [Fintype α] in
/-- The square of the number of untested errors as a double sum of indicators. -/
theorem card_sdiff_sq_eq_sum (E T : Finset α) :
    (#(E \ T) : ℝ) ^ 2 = ∑ i ∈ E, ∑ j ∈ E, if Disjoint T {i, j} then (1 : ℝ) else 0 := by
  rw [sq, card_sdiff_eq_sum, sum_mul_sum]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  have : Disjoint T {i, j} ↔ Disjoint T {i} ∧ Disjoint T {j} := by
    rw [show ({i, j} : Finset α) = {i} ∪ {j} from rfl, disjoint_union_right]
  by_cases hi : Disjoint T {i} <;> by_cases hj : Disjoint T {j} <;> simp [this, hi, hj]

/-- **The second moment**: `∑_T |E \ T|² = w C(N - 1, m) + w (w - 1) C(N - 2, m)`. -/
theorem sum_card_sdiff_sq (m : ℕ) (E : Finset α) :
    ∑ T ∈ testSets α m, (#(E \ T) : ℝ) ^ 2 =
      #E * ((Fintype.card α - 1).choose m : ℕ) +
        #E * ((#E : ℝ) - 1) * ((Fintype.card α - 2).choose m : ℕ) := by
  simp only [card_sdiff_sq_eq_sum]
  rw [sum_comm]
  simp_rw [sum_comm (s := testSets α m) (t := E)]
  have hpair : ∀ i j : α, ∑ T ∈ testSets α m, (if Disjoint T {i, j} then (1 : ℝ) else 0) =
      if i = j then (((Fintype.card α - 1).choose m : ℕ) : ℝ)
      else (((Fintype.card α - 2).choose m : ℕ) : ℝ) := by
    intro i j
    rw [sum_boole, card_filter_disjoint_testSets]
    split_ifs with hij
    · subst hij
      simp
    · rw [card_pair hij]
  simp_rw [hpair]
  have hrow : ∀ i ∈ E, ∑ j ∈ E, (if i = j then (((Fintype.card α - 1).choose m : ℕ) : ℝ) else
      (((Fintype.card α - 2).choose m : ℕ) : ℝ)) =
      ((Fintype.card α - 1).choose m : ℕ) +
        ((#E : ℝ) - 1) * ((Fintype.card α - 2).choose m : ℕ) := by
    intro i hi
    rw [sum_ite, filter_eq E i, filter_ne E i]
    simp only [hi, ↓reduceIte, sum_const, nsmul_eq_mul, card_erase_of_mem hi, card_singleton,
      Nat.cast_one, one_mul]
    rw [Nat.cast_sub (one_le_card.mpr ⟨i, hi⟩), Nat.cast_one]
  rw [sum_congr rfl hrow, sum_const, nsmul_eq_mul]
  ring

/-- **The variance of the number of untested errors** (hypergeometric distribution): with
`μ = w (N - m) / N`,
`∑_T (|E \ T| - μ)² = C(N, m) (N - m) m w (N - w) / (N² (N - 1))`. -/
theorem sum_sq_deviation (m : ℕ) (E : Finset α) (hN : 2 ≤ Fintype.card α) :
    ∑ T ∈ testSets α m, ((#(E \ T) : ℝ) - #E * ((Fintype.card α : ℝ) - m) / Fintype.card α) ^ 2 =
      ((Fintype.card α).choose m : ℕ) * (((Fintype.card α : ℝ) - m) * m * #E *
        ((Fintype.card α : ℝ) - #E)) / ((Fintype.card α : ℝ) ^ 2 * ((Fintype.card α : ℝ) - 1)) := by
  set N := Fintype.card α
  set μ : ℝ := #E * ((N : ℝ) - m) / N
  have hexp : ∀ T ∈ testSets α m, ((#(E \ T) : ℝ) - μ) ^ 2 =
      (#(E \ T) : ℝ) ^ 2 - 2 * μ * (#(E \ T) : ℝ) + μ ^ 2 := fun T _ ↦ by ring
  rw [sum_congr rfl hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_testSets,
    nsmul_eq_mul, sum_card_sdiff_sq, sum_card_sdiff,
    show (Fintype.card α).choose m = N.choose m from rfl]
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hb : ((N - 1).choose m : ℝ) = (N.choose m : ℝ) * ((N : ℝ) - m) / N := by
    rw [eq_div_iff hNr, choose_pred_mul N m (by omega)]
  have hc : ((N - 2).choose m : ℝ) =
      ((N - 1).choose m : ℝ) * ((N : ℝ) - 1 - m) / ((N : ℝ) - 1) := by
    rw [eq_div_iff hN1]
    have h := choose_pred_mul (N - 1) m (by omega)
    rw [show N - 1 - 1 = N - 2 by omega, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at h
    rw [h]
  rw [hc, hb]
  simp only [μ]
  field_simp
  ring

/-- **Chebyshev's inequality for random sampling**: the number of test sets for which the
number of untested errors deviates from its mean by at least `t > 0` is at most
`C(N, m) (N - m) m w (N - w) / (N² (N - 1) t²)`. -/
theorem card_deviation_le (m : ℕ) (E : Finset α) (hN : 2 ≤ Fintype.card α) {t : ℝ} (ht : 0 < t) :
    (#((testSets α m).filter fun T ↦
        t ≤ |(#(E \ T) : ℝ) - #E * ((Fintype.card α : ℝ) - m) / Fintype.card α|) : ℝ) ≤
      ((Fintype.card α).choose m : ℕ) * (((Fintype.card α : ℝ) - m) * m * #E *
        ((Fintype.card α : ℝ) - #E)) / ((Fintype.card α : ℝ) ^ 2 * ((Fintype.card α : ℝ) - 1)) /
        t ^ 2 := by
  rw [le_div_iff₀ (by positivity), ← sum_sq_deviation m E hN]
  set f : Finset α → ℝ := fun T ↦ (#(E \ T) : ℝ) - #E * ((Fintype.card α : ℝ) - m) /
    Fintype.card α
  calc (#((testSets α m).filter fun T ↦ t ≤ |f T|) : ℝ) * t ^ 2
      = ∑ T ∈ (testSets α m).filter (fun T ↦ t ≤ |f T|), t ^ 2 := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ T ∈ (testSets α m).filter (fun T ↦ t ≤ |f T|), f T ^ 2 := by
        refine sum_le_sum fun T hT ↦ ?_
        have := (mem_filter.mp hT).2
        rw [← sq_abs (f T)]
        exact pow_le_pow_left₀ ht.le this 2
    _ ≤ ∑ T ∈ testSets α m, f T ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun T _ _ ↦ sq_nonneg _

/-- **The sampled error rate estimates the untested one** (Shor-Preskill 2000, parameter
estimation): for `0 < m < N` tested positions and `δ > 0`, the fraction of test sets for which the
error rate on the tested positions differs from the error rate on the untested positions by at
least `δ` is at most `w (N - w) / ((N - 1) m (N - m) δ²) ≤ N² / (4 (N - 1) m (N - m) δ²)`. -/
theorem card_rate_deviation_le (E : Finset α) {m : ℕ} (hm : 0 < m) (hmN : m < Fintype.card α)
    {δ : ℝ} (hδ : 0 < δ) :
    (#((testSets α m).filter fun T ↦
        δ ≤ |(#(E ∩ T) : ℝ) / m - (#(E \ T) : ℝ) / ((Fintype.card α : ℝ) - m)|) : ℝ) ≤
      ((Fintype.card α).choose m : ℕ) * ((#E : ℝ) * ((Fintype.card α : ℝ) - #E)) /
        (((Fintype.card α : ℝ) - 1) * m * ((Fintype.card α : ℝ) - m) * δ ^ 2) := by
  have hN : 2 ≤ Fintype.card α := by omega
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hNm : (0 : ℝ) < (Fintype.card α : ℝ) - m := by
    have : (m : ℝ) < Fintype.card α := by exact_mod_cast hmN
    linarith
  have hNr : (0 : ℝ) < Fintype.card α := by exact_mod_cast (show 0 < Fintype.card α by omega)
  have hN1 : (0 : ℝ) < (Fintype.card α : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast hN
    linarith
  set t : ℝ := δ * m * ((Fintype.card α : ℝ) - m) / Fintype.card α
  have ht : 0 < t := by positivity
  have hsub : (testSets α m).filter (fun T ↦
        δ ≤ |(#(E ∩ T) : ℝ) / m - (#(E \ T) : ℝ) / ((Fintype.card α : ℝ) - m)|) =
      (testSets α m).filter (fun T ↦
        t ≤ |(#(E \ T) : ℝ) - #E * ((Fintype.card α : ℝ) - m) / Fintype.card α|) := by
    refine filter_congr fun T _ ↦ ?_
    have hcard : (#(E ∩ T) : ℝ) = #E - #(E \ T) := by
      rw [eq_sub_iff_add_eq, ← Nat.cast_add, card_inter_add_card_sdiff]
    have hid : (#(E ∩ T) : ℝ) / m - (#(E \ T) : ℝ) / ((Fintype.card α : ℝ) - m) =
        -(Fintype.card α / (m * ((Fintype.card α : ℝ) - m))) *
          ((#(E \ T) : ℝ) - #E * ((Fintype.card α : ℝ) - m) / Fintype.card α) := by
      rw [hcard]
      field_simp
      ring
    rw [hid, abs_mul, abs_neg, abs_of_pos (by positivity), ← div_le_iff₀' (by positivity)]
    constructor <;> intro h <;> convert h using 1 <;> simp only [t] <;> field_simp
  rw [hsub]
  refine (card_deviation_le m E hN ht).trans (le_of_eq ?_)
  simp only [t]
  field_simp

end Sampling

end ShorPreskill
