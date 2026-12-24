/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.F2
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Group.AddChar
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The collision probability of random degree-2 IQP circuits

arXiv:2404.19005, App. *Statistical model for second moment quantities of IQP circuits*,
Corollary `cor:bremner anticoncentration` (Bremner, Montanaro and Shepherd, *Achieving quantum
supremacy with sparse and noisy commuting quantum computations*, Quantum 1, 8 (2017), Lemma 11 in
App. F).

A degree-2 IQP circuit on `n` qubits is `H^{⊗n} D_f H^{⊗n}` with the diagonal phase
`D_f |z⟩ = (-1)^{f(z)} |z⟩` of a degree-2 polynomial
`f(z) = ∑_{k,l} b_{kl} z_k z_l + ∑_k a_k z_k` over `F₂`. Its output amplitude on `|0^n⟩` is
`⟨x| H^{⊗n} D_f H^{⊗n} |0^n⟩ = 2^{-n} ∑_z (-1)^{f(z) + x·z}` (`IQP.amp`). Averaging the collision
probability `∑_x p_f(x)²` over uniformly random `a ∈ F₂^n` and `b ∈ F₂^{n×n}` gives

* `IQP.avgCollision_eq`: `E_f ∑_x p_f(x)² = 3·2^{-n} − 2^{-2n+1}`.

The proof follows the source: after the character sums over `x`, `a` and `b`, the average counts
the quadruples `(z₁, …, z₄)` with `∑ z_i = 0` and `∑_i z_{ik} z_{il} = 0` for all `k, l`
(`IQP.card_goodQuad_add`). Bitwise, the columns `(z_{1k}, …, z_{4k})` are even and pairwise
orthogonal, which forces all of them into one of the three planes `z₁ = z₂, z₃ = z₄`;
`z₁ = z₄, z₂ = z₃`; `z₁ = z₃, z₂ = z₄` (the source's constraints `(𝟙)`, `(𝕊)`, `(ℙ)`), and
inclusion–exclusion gives `3·4^n − 2·2^n` quadruples.
-/

open Finset

namespace IQP

/-! ### The sign character and character sums -/

/-- The sign `u ↦ (-1)^u` of a bit, as a real additive character of `F₂`. -/
def sgn : AddChar F2 ℝ where
  toFun u := if u = 0 then 1 else -1
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by
    intro u v
    rcases F2.eq_zero_or_eq_one u with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one v with rfl | rfl <;> simp [show (1 : F2) + 1 = 0 from rfl]

theorem sgn_apply (u : F2) : sgn u = if u = 0 then 1 else -1 := rfl

theorem sgn_sum {κ : Type*} (s : Finset κ) (g : κ → F2) :
    sgn (∑ i ∈ s, g i) = ∏ i ∈ s, sgn (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, AddChar.map_add_eq_mul, ih]

/-- **Character sum**: `∑_a (-1)^{a·w} = 2^{|ι|}` if `w = 0` and `0` otherwise. -/
theorem sum_sgn_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → F2) :
    ∑ a : ι → F2, sgn (a ⬝ᵥ w) = if w = 0 then (2 : ℝ) ^ Fintype.card ι else 0 := by
  split_ifs with hw
  · subst hw
    simp [ZMod.card]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hw
    have h1 : Pi.single i (1 : F2) ⬝ᵥ w = 1 := by
      rw [single_dotProduct, one_mul]; exact F2.eq_one_of_ne_zero hi
    set T := ∑ a : ι → F2, sgn (a ⬝ᵥ w)
    have hT : T = -T := by
      calc T = ∑ a : ι → F2, sgn ((a + Pi.single i 1) ⬝ᵥ w) :=
            (Fintype.sum_equiv (Equiv.addRight (Pi.single i 1)) _ _ fun _ => rfl).symm
        _ = -T := by
          simp only [add_dotProduct, AddChar.map_add_eq_mul, h1, sgn_apply, one_ne_zero,
            ite_false, mul_neg_one, Finset.sum_neg_distrib, T]
    linarith

/-! ### Degree-2 IQP circuits -/

variable {n : ℕ}

/-- The degree-2 monomials `z_k z_l` of `z`. -/
def quad (z : Fin n → F2) : Fin n × Fin n → F2 := fun p => z p.1 * z p.2

/-- The degree-2 polynomial `f(z) = ∑_{k,l} b_{kl} z_k z_l + ∑_k a_k z_k`
(arXiv:2404.19005, eq. `average phase state coefficient`). -/
def phase (a : Fin n → F2) (b : Fin n × Fin n → F2) (z : Fin n → F2) : F2 :=
  b ⬝ᵥ quad z + a ⬝ᵥ z

/-- The amplitude `⟨x| H^{⊗n} D_f H^{⊗n} |0^n⟩ = 2^{-n} ∑_z (-1)^{f(z) + x·z}` of the IQP circuit
with phase polynomial `f = phase a b`. -/
noncomputable def amp (a : Fin n → F2) (b : Fin n × Fin n → F2) (x : Fin n → F2) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * ∑ z : Fin n → F2, sgn (phase a b z + x ⬝ᵥ z)

/-- The output probability `p_f(x) = |⟨x| H^{⊗n} D_f H^{⊗n} |0^n⟩|²`. -/
noncomputable def prob (a : Fin n → F2) (b : Fin n × Fin n → F2) (x : Fin n → F2) : ℝ :=
  amp a b x ^ 2

/-- The average collision probability `E_f ∑_x p_f(x)²` over uniformly random degree-2 IQP
circuits, `a ∈ F₂^n` and `b ∈ F₂^{n×n}` (arXiv:2404.19005, eq. `collision second moment`). -/
noncomputable def avgCollision (n : ℕ) : ℝ :=
  ((2 : ℝ) ^ n * 2 ^ (n * n))⁻¹ *
    ∑ a : Fin n → F2, ∑ b : Fin n × Fin n → F2, ∑ x : Fin n → F2, prob a b x ^ 2

/-! ### Counting the surviving quadruples -/

/-- A quadruple `(z₁, …, z₄)` survives the average: `∑ z_i = 0` and `∑_i z_{ik} z_{il} = 0`. -/
def GoodQuad (Z : Fin 4 → Fin n → F2) : Prop :=
  ∑ i, Z i = 0 ∧ ∑ i, quad (Z i) = 0

instance : DecidablePred (GoodQuad (n := n)) := fun Z => by
  unfold GoodQuad; infer_instance

/-- Bit columns in the plane `(𝟙)`: `z₁ = z₂` and `z₃ = z₄`. -/
def P1 (u : Fin 4 → F2) : Prop := u 0 = u 1 ∧ u 2 = u 3
/-- Bit columns in the plane `(𝕊)`: `z₁ = z₄` and `z₂ = z₃`. -/
def P2 (u : Fin 4 → F2) : Prop := u 0 = u 3 ∧ u 1 = u 2
/-- Bit columns in the plane `(ℙ)`: `z₁ = z₃` and `z₂ = z₄`. -/
def P3 (u : Fin 4 → F2) : Prop := u 0 = u 2 ∧ u 1 = u 3
/-- Constant bit columns, the intersection of any two of the planes. -/
def PD (u : Fin 4 → F2) : Prop := u 0 = u 1 ∧ u 1 = u 2 ∧ u 2 = u 3

instance : DecidablePred P1 := fun u => by unfold P1; infer_instance
instance : DecidablePred P2 := fun u => by unfold P2; infer_instance
instance : DecidablePred P3 := fun u => by unfold P3; infer_instance
instance : DecidablePred PD := fun u => by unfold PD; infer_instance

/-- Evenness of a bit column. -/
def Ev (u : Fin 4 → F2) : Prop := ∑ i, u i = 0

/-- Orthogonality of two bit columns. -/
def Orth (u v : Fin 4 → F2) : Prop := ∑ i, u i * v i = 0

instance : DecidablePred Ev := fun u => by unfold Ev; infer_instance
instance (u : Fin 4 → F2) : DecidablePred (Orth u) := fun v => by unfold Orth; infer_instance

private theorem ev_cases : ∀ u, Ev u → P1 u ∨ P2 u ∨ P3 u := by decide
private theorem p1_prop : ∀ u v, P1 u → ¬ PD u → Ev v → Orth u v → P1 v := by decide
private theorem p2_prop : ∀ u v, P2 u → ¬ PD u → Ev v → Orth u v → P2 v := by decide
private theorem p3_prop : ∀ u v, P3 u → ¬ PD u → Ev v → Orth u v → P3 v := by decide
private theorem pd_p1 : ∀ u, PD u → P1 u := by decide
private theorem p1_good : ∀ u v, P1 u → P1 v → Ev u ∧ Orth u v := by decide
private theorem p2_good : ∀ u v, P2 u → P2 v → Ev u ∧ Orth u v := by decide
private theorem p3_good : ∀ u v, P3 u → P3 v → Ev u ∧ Orth u v := by decide
private theorem p12 : ∀ u, (P1 u ∧ P2 u) ↔ PD u := by decide
private theorem p123 : ∀ u, ((P1 u ∨ P2 u) ∧ P3 u) ↔ PD u := by decide
private theorem card_p1 : (univ.filter P1).card = 4 := by decide
private theorem card_p2 : (univ.filter P2).card = 4 := by decide
private theorem card_p3 : (univ.filter P3).card = 4 := by decide
private theorem card_pd : (univ.filter PD).card = 2 := by decide

/-- The bitwise form of `GoodQuad`: every column is even and any two columns are orthogonal. -/
theorem goodQuad_iff (Z : Fin 4 → Fin n → F2) :
    GoodQuad Z ↔ (∀ k, Ev (fun i => Z i k)) ∧ ∀ k l, Orth (fun i => Z i k) (fun i => Z i l) := by
  unfold GoodQuad Ev Orth
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun k => ?_, fun k l => ?_⟩
    · have := congrFun h1 k; simpa [Finset.sum_apply] using this
    · have := congrFun h2 (k, l); simpa [Finset.sum_apply, quad] using this
  · rintro ⟨h1, h2⟩
    refine ⟨funext fun k => ?_, funext fun p => ?_⟩
    · simpa [Finset.sum_apply] using h1 k
    · simpa [Finset.sum_apply, quad] using h2 p.1 p.2

/-- The surviving quadruples are exactly those whose bit columns all lie in one plane. -/
theorem goodQuad_iff_planes (Z : Fin 4 → Fin n → F2) :
    GoodQuad Z ↔ (∀ k, P1 (fun i => Z i k)) ∨ (∀ k, P2 (fun i => Z i k)) ∨
      (∀ k, P3 (fun i => Z i k)) := by
  rw [goodQuad_iff]
  constructor
  · rintro ⟨hev, horth⟩
    by_cases hD : ∀ k, PD (fun i => Z i k)
    · exact Or.inl fun k => pd_p1 _ (hD k)
    · push Not at hD
      obtain ⟨k₀, hk₀⟩ := hD
      rcases ev_cases _ (hev k₀) with h | h | h
      · exact Or.inl fun l => p1_prop _ _ h hk₀ (hev l) (horth k₀ l)
      · exact Or.inr (Or.inl fun l => p2_prop _ _ h hk₀ (hev l) (horth k₀ l))
      · exact Or.inr (Or.inr fun l => p3_prop _ _ h hk₀ (hev l) (horth k₀ l))
  · rintro (h | h | h)
    · exact ⟨fun k => (p1_good _ _ (h k) (h k)).1, fun k l => (p1_good _ _ (h k) (h l)).2⟩
    · exact ⟨fun k => (p2_good _ _ (h k) (h k)).1, fun k l => (p2_good _ _ (h k) (h l)).2⟩
    · exact ⟨fun k => (p3_good _ _ (h k) (h k)).1, fun k l => (p3_good _ _ (h k) (h l)).2⟩

private theorem card_planes (P : (Fin 4 → F2) → Prop) [DecidablePred P] (m : ℕ)
    (hP : (univ.filter P).card = m) :
    (univ.filter fun Z : Fin 4 → Fin n → F2 => ∀ k, P (fun i => Z i k)).card = m ^ n := by
  have he : (univ.filter fun Z : Fin 4 → Fin n → F2 => ∀ k, P (fun i => Z i k)) =
      (Fintype.piFinset fun _ : Fin n => univ.filter P).map
        (Equiv.piComm fun (_ : Fin n) (_ : Fin 4) => F2).toEmbedding := by
    ext Z
    simp only [mem_filter, mem_univ, true_and, mem_map_equiv, Fintype.mem_piFinset]
    rfl
  rw [he, card_map, Fintype.card_piFinset, hP, prod_const, card_univ, Fintype.card_fin]

/-- **The number of surviving quadruples** (arXiv:2404.19005, proof of
Lemma `lem:global iqp proj`): `|{(z₁,…,z₄) : ∑ z_i = 0, ∑_i z_{ik} z_{il} = 0}| = 3·4^n − 2·2^n`,
stated without subtraction. -/
theorem card_goodQuad_add (n : ℕ) :
    (univ.filter (GoodQuad (n := n))).card + 2 * 2 ^ n = 3 * 4 ^ n := by
  set S1 := univ.filter fun Z : Fin 4 → Fin n → F2 => ∀ k, P1 (fun i => Z i k)
  set S2 := univ.filter fun Z : Fin 4 → Fin n → F2 => ∀ k, P2 (fun i => Z i k)
  set S3 := univ.filter fun Z : Fin 4 → Fin n → F2 => ∀ k, P3 (fun i => Z i k)
  set SD := univ.filter fun Z : Fin 4 → Fin n → F2 => ∀ k, PD (fun i => Z i k)
  have hG : univ.filter (GoodQuad (n := n)) = (S1 ∪ S2) ∪ S3 := by
    ext Z
    simp only [mem_filter, mem_univ, true_and, mem_union, S1, S2, S3, goodQuad_iff_planes]
    tauto
  have h12 : S1 ∩ S2 = SD := by
    ext Z
    simp only [mem_filter, mem_univ, true_and, mem_inter, S1, S2, SD, ← p12]
    exact ⟨fun h k => ⟨h.1 k, h.2 k⟩, fun h => ⟨fun k => (h k).1, fun k => (h k).2⟩⟩
  have h123 : (S1 ∪ S2) ∩ S3 = SD := by
    ext Z
    simp only [mem_filter, mem_univ, true_and, mem_inter, mem_union, S1, S2, S3, SD, ← p123]
    constructor
    · rintro ⟨h | h, h3⟩ k
      · exact ⟨Or.inl (h k), h3 k⟩
      · exact ⟨Or.inr (h k), h3 k⟩
    · intro h
      exact ⟨Or.inl fun k => pd_p1 _ ((p123 _).1 (h k)), fun k => (h k).2⟩
  have c1 : S1.card = 4 ^ n := card_planes P1 4 card_p1
  have c2 : S2.card = 4 ^ n := card_planes P2 4 card_p2
  have c3 : S3.card = 4 ^ n := card_planes P3 4 card_p3
  have cD : SD.card = 2 ^ n := card_planes PD 2 card_pd
  have u1 := card_union_add_card_inter S1 S2
  have u2 := card_union_add_card_inter (S1 ∪ S2) S3
  rw [h12] at u1
  rw [h123] at u2
  rw [hG]
  omega

/-! ### The average collision probability -/

private theorem sum_phase (a : Fin n → F2) (b : Fin n × Fin n → F2) (x : Fin n → F2)
    (Z : Fin 4 → Fin n → F2) :
    ∑ i, (phase a b (Z i) + x ⬝ᵥ Z i) =
      b ⬝ᵥ (∑ i, quad (Z i)) + a ⬝ᵥ (∑ i, Z i) + x ⬝ᵥ (∑ i, Z i) := by
  simp only [phase, dotProduct_sum, Finset.sum_add_distrib]

/-- **Average collision probability of random degree-2 IQP circuits** (arXiv:2404.19005,
Corollary `cor:bremner anticoncentration`; Bremner–Montanaro–Shepherd, Lemma 11):
`E_f ∑_x p_f(x)² = 3·2^{-n} − 2^{-2n+1}`. -/
theorem avgCollision_eq (n : ℕ) :
    avgCollision n = 3 / 2 ^ n - 2 / 2 ^ (2 * n) := by
  classical
  -- expand the fourth power of the amplitude
  have hx4 : ∀ (a : Fin n → F2) (b : Fin n × Fin n → F2) (x : Fin n → F2),
      prob a b x ^ 2 = ((2 : ℝ) ^ n)⁻¹ ^ 4 *
      ∑ Z : Fin 4 → Fin n → F2, sgn (b ⬝ᵥ (∑ i, quad (Z i))) * sgn (a ⬝ᵥ (∑ i, Z i)) *
        sgn (x ⬝ᵥ (∑ i, Z i)) := by
    intro a b x
    rw [prob, amp, ← pow_mul, mul_pow, sum_pow', Fintype.piFinset_univ]
    congr 1
    refine Finset.sum_congr rfl fun Z _ => ?_
    rw [← sgn_sum, sum_phase, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
  -- the character sum over `x`
  have hsx : ∀ (a : Fin n → F2) (b : Fin n × Fin n → F2),
      ∑ x : Fin n → F2, ∑ Z : Fin 4 → Fin n → F2, sgn (b ⬝ᵥ (∑ i, quad (Z i))) *
        sgn (a ⬝ᵥ (∑ i, Z i)) * sgn (x ⬝ᵥ (∑ i, Z i)) =
      ∑ Z : Fin 4 → Fin n → F2, sgn (a ⬝ᵥ (∑ i, Z i)) * (sgn (b ⬝ᵥ (∑ i, quad (Z i))) *
        (if ∑ i, Z i = 0 then (2 : ℝ) ^ n else 0)) := by
    intro a b
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Z _ => ?_
    rw [← Finset.mul_sum, sum_sgn_dotProduct, Fintype.card_fin]
    ring
  -- the character sum over `b`
  have hsb : ∀ a : Fin n → F2,
      ∑ b : Fin n × Fin n → F2, ∑ Z : Fin 4 → Fin n → F2, sgn (a ⬝ᵥ (∑ i, Z i)) *
        (sgn (b ⬝ᵥ (∑ i, quad (Z i))) * (if ∑ i, Z i = 0 then (2 : ℝ) ^ n else 0)) =
      ∑ Z : Fin 4 → Fin n → F2, sgn (a ⬝ᵥ (∑ i, Z i)) *
        ((if ∑ i, quad (Z i) = 0 then (2 : ℝ) ^ (n * n) else 0) *
          (if ∑ i, Z i = 0 then (2 : ℝ) ^ n else 0)) := by
    intro a
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Z _ => ?_
    rw [← Finset.mul_sum, ← Finset.sum_mul, sum_sgn_dotProduct, Fintype.card_prod,
      Fintype.card_fin]
  -- the character sum over `a`
  have hsa : ∑ a : Fin n → F2, ∑ Z : Fin 4 → Fin n → F2, sgn (a ⬝ᵥ (∑ i, Z i)) *
        ((if ∑ i, quad (Z i) = 0 then (2 : ℝ) ^ (n * n) else 0) *
          (if ∑ i, Z i = 0 then (2 : ℝ) ^ n else 0)) =
      ∑ Z : Fin 4 → Fin n → F2,
        if GoodQuad Z then (2 : ℝ) ^ n * (2 ^ (n * n) * 2 ^ n) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Z _ => ?_
    rw [← Finset.sum_mul, sum_sgn_dotProduct, Fintype.card_fin]
    unfold GoodQuad
    split_ifs <;> simp_all
  have hcard := card_goodQuad_add n
  have hcard' : ((univ.filter (GoodQuad (n := n))).card : ℝ) = 3 * 4 ^ n - 2 * 2 ^ n := by
    have : ((univ.filter (GoodQuad (n := n))).card : ℝ) + 2 * 2 ^ n = 3 * 4 ^ n := by
      exact_mod_cast hcard
    linarith
  have h4 : (4 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h2n : (2 : ℝ) ^ (2 * n) = ((2 : ℝ) ^ n) ^ 2 := by
    rw [← pow_mul, mul_comm]
  rw [avgCollision]
  simp_rw [hx4, ← Finset.mul_sum, hsx, hsb]
  rw [hsa, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    hcard', h4, h2n]
  have ht : (0 : ℝ) < 2 ^ n := by positivity
  have hs : (0 : ℝ) < 2 ^ (n * n) := by positivity
  field_simp

end IQP
