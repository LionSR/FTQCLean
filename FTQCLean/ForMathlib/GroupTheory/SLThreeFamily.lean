/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.GroupTheory.CayleyFamily
import FTQCLean.ForMathlib.GroupTheory.SLThreeCard
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Families of Cayley graphs of `SL₃(𝔽_p)` with an arbitrarily small spectral ratio

`SLThree.gen p` is the family of the identity and the twelve elementary matrices `E_ij(±1)`,
`i ≠ j`, in `SL₃(𝔽_p)`. It has `13` labels and is closed under inverses, and for odd `p` it has
no repetitions.

Suppose that these families have one spectral bound `L < 13²` for all odd primes `p`. Then for
every `c > 0` and every large `k`, the words of length `k` are families of `Δ = 13 ^ k` labels
whose left and right operators have norm at most `c Δ` on mean-zero functions, for all odd `p`
(`SLThree.exists_length_words`, `SLThree.exists_labelled_families`). The uniform bound is a
hypothesis of these theorems and is not proved in this file.
-/

open Matrix CayleyFamily

namespace SLThree

/-- The labels: the identity, and `(i, j, ±)` with `i ≠ j`. -/
abbrev Label : Type := Option ({q : Fin 3 × Fin 3 // q.1 ≠ q.2} × Bool)

theorem card_label : Fintype.card Label = 13 := by decide

/-- The sign of a label. -/
def sign (p : ℕ) (b : Bool) : ZMod p := if b then 1 else -1

/-- The identity and the elementary matrices `E_ij(±1)`. -/
def gen (p : ℕ) : Label → SpecialLinearGroup (Fin 3) (ZMod p)
  | none => 1
  | some (q, b) =>
    ⟨transvection q.val.1 q.val.2 (sign p b), det_transvection_of_ne _ _ q.property _⟩

/-- The label of the inverse. -/
def invLabel : Label ≃ Label :=
  Equiv.optionCongr (Equiv.prodCongr (Equiv.refl _) ⟨not, not, Bool.not_not, Bool.not_not⟩)

theorem gen_inv (p : ℕ) (l : Label) : (gen p l)⁻¹ = gen p (invLabel l) := by
  rcases l with _ | ⟨q, b⟩
  · simp [gen, invLabel]
  · rw [inv_eq_iff_mul_eq_one]
    apply Subtype.ext
    change transvection q.val.1 q.val.2 (sign p b) * transvection q.val.1 q.val.2 (sign p (!b)) = 1
    rw [transvection_mul_transvection_same _ _ q.property]
    cases b <;> simp [sign]

variable (p : ℕ) [Fact p.Prime]

theorem gen_injective (hp : p % 2 = 1) : Function.Injective (gen p) := by
  have h2 : (2 : ZMod p) ≠ 0 := fun h => by
    have := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) this
    have := (Fact.out : p.Prime).two_le
    have : p = 2 := by omega
    omega
  have hs : ∀ b, sign p b ≠ 0 := fun b => by cases b <;> simp [sign]
  have hsi : Function.Injective (sign p) := by
    have h1 : (1 : ZMod p) ≠ -1 := fun h => h2 (by
      rw [← one_add_one_eq_two]; exact eq_neg_iff_add_eq_zero.1 h)
    intro b b' h
    cases b <;> cases b' <;> simp_all [sign]
  -- the off-diagonal entries determine the label
  have entry : ∀ (q r : {q : Fin 3 × Fin 3 // q.1 ≠ q.2}) (b : Bool),
      (gen p (some (q, b))).val r.val.1 r.val.2 = if q = r then sign p b else 0 := by
    rintro ⟨⟨i, j⟩, h⟩ ⟨⟨k, l⟩, h'⟩ b
    change ((1 : Matrix (Fin 3) (Fin 3) (ZMod p)) + single i j (sign p b)) k l = _
    rw [Matrix.add_apply, one_apply_ne h', zero_add, single_apply]
    simp only [Subtype.mk.injEq, Prod.mk.injEq]
  have entry1 : ∀ r : {q : Fin 3 × Fin 3 // q.1 ≠ q.2}, (gen p none).val r.val.1 r.val.2 = 0 :=
    fun r => one_apply_ne r.property
  rintro (_ | ⟨q, b⟩) (_ | ⟨r, c⟩) h
  · rfl
  · have := entry r r c
    rw [← h, entry1, ite_eq_left rfl] at this
    exact absurd this.symm (hs c)
  · have := entry q q b
    rw [h, entry1, ite_eq_left rfl] at this
    exact absurd this.symm (hs b)
  · have e := entry q q b
    rw [h, entry, ite_eq_left rfl] at e
    by_cases hqr : r = q
    · subst hqr
      rw [ite_eq_left rfl] at e
      rw [hsi e]
    · rw [ite_eq_right hqr] at e
      exact absurd e.symm (hs b)

omit [Fact p.Prime] in
/-- **An arbitrarily small spectral ratio, with one degree for all primes.** If the generators
have one spectral bound `L < 13²` for all odd primes, then for every `c > 0` and every large `k`
the words of length `k`, which have `Δ = 13 ^ k` labels, have left and right operators of norm at
most `c Δ` on mean-zero functions, for all odd primes. -/
theorem exists_length_words {L : ℝ} (hL : 0 ≤ L) (hL13 : L < 13 ^ 2)
    (h : ∀ (p : ℕ) [Fact p.Prime], p % 2 = 1 → SpectralBound (gen p) L) {c : ℝ} (hc : 0 < c) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, Fintype.card (Fin k → Label) = 13 ^ k ∧
      ∀ (p : ℕ) [Fact p.Prime], p % 2 = 1 →
        SpectralBound (word (gen p) k) ((c * 13 ^ k) ^ 2) ∧
          LeftSpectralBound (word (gen p) k) ((c * 13 ^ k) ^ 2) := by
  obtain ⟨k₀, h1, hk⟩ := exists_length (by norm_num : (0 : ℝ) < 13) hL hL13 hc
  refine ⟨k₀, h1, fun k hkk => ⟨by rw [Fintype.card_fun, card_label, Fintype.card_fin],
    fun p _ hp => ?_⟩⟩
  have hw : SpectralBound (word (gen p) k) ((c * 13 ^ k) ^ 2) := fun w hw =>
    ((h p hp).words hL k w hw).trans
      (mul_le_mul_of_nonneg_right (hk k hkk) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  exact ⟨hw, hw.left _ (word_symm invLabel (gen_inv p) k)⟩

omit [Fact p.Prime] in
/-- **Labelled Cayley families of one degree and growing order.** If the generators have one
spectral bound `L < 13²` for all odd primes, then for every `c > 0` and every large `k` there are
finite groups `G 0, G 1, …` with `Δ = 13 ^ k` labelled elements each, such that the left and right
operators have norm at most `c Δ` on mean-zero functions, the labels are closed under inverses,
and the orders strictly increase, by a factor of at most `512` at each step. -/
theorem exists_labelled_families {L : ℝ} (hL : 0 ≤ L) (hL13 : L < 13 ^ 2)
    (h : ∀ (p : ℕ) [Fact p.Prime], p % 2 = 1 → SpectralBound (gen p) L) {c : ℝ} (hc : 0 < c) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∃ (G : ℕ → Type) (_ : ∀ m, Group (G m))
      (_ : ∀ m, Fintype (G m)) (a : ∀ m, Fin (13 ^ k) → G m) (e : Fin (13 ^ k) ≃ Fin (13 ^ k)),
      (∀ m, SpectralBound (a m) ((c * (13 ^ k : ℕ)) ^ 2)) ∧
      (∀ m, LeftSpectralBound (a m) ((c * (13 ^ k : ℕ)) ^ 2)) ∧
      (∀ m i, (a m i)⁻¹ = a m (e i)) ∧
      StrictMono (fun m => Fintype.card (G m)) ∧
      ∀ m, Fintype.card (G (m + 1)) ≤ 512 * Fintype.card (G m) := by
  obtain ⟨k₀, h1, hk⟩ := exists_length_words hL hL13 h hc
  obtain ⟨q, hq, hmono, hratio⟩ := exists_prime_seq
  have (m : ℕ) : Fact (q m).Prime := ⟨(hq m).1⟩
  refine ⟨k₀, h1, fun k hkk => ?_⟩
  obtain ⟨hcard, hb⟩ := hk k hkk
  let φ : Fin (13 ^ k) ≃ (Fin k → Label) := (Fintype.equivFinOfCardEq hcard).symm
  let σ : (Fin k → Label) ≃ (Fin k → Label) := Equiv.arrowCongr Fin.revPerm invLabel
  have hinv : ∀ m i, (word (gen (q m)) k (φ i))⁻¹ =
      word (gen (q m)) k (φ ((φ.trans σ).trans φ.symm i)) := fun m i => by
    rw [word_symm invLabel (gen_inv (q m)) k]
    simp [σ]
  have hB : ∀ m, SpectralBound (fun i => word (gen (q m)) k (φ i))
      ((c * (13 ^ k : ℕ)) ^ 2) := fun m => by
    push_cast
    exact (hb (q m) (hq m).2).1.of_equiv φ fun _ => rfl
  refine ⟨fun m => SpecialLinearGroup (Fin 3) (ZMod (q m)), fun m => inferInstance,
    fun m => inferInstance, fun m i => word (gen (q m)) k (φ i), (φ.trans σ).trans φ.symm, hB,
    fun m => (hB m).left _ (hinv m), hinv, strictMono_nat_of_lt_succ fun m => ?_, fun m => ?_⟩
  · simpa only [Nat.card_eq_fintype_card] using
      card_lt_card (q m) (q := q (m + 1)) (hmono (Nat.lt_succ_self m))
  · simpa only [Nat.card_eq_fintype_card] using
      card_le_mul_card (q m) (q := q (m + 1)) (hratio m)

end SLThree
