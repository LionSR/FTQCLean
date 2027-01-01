/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Limits.NoiseThreshold.ArbitraryGateThreshold

/-!
# Noisy circuits of `k`-qubit gates that remember a bit

`ArbitraryGates.abs_sub_le_of_fanIn` shows that circuits of arbitrary gates of fan-in `k` forget
their input when the depolarizing strength `q` satisfies `1 - q ≤ 1 / √(3 k)`. This file proves
the converse up to a constant factor, in the same circuit model
(`ArbitraryGates.exists_circuit_of_sixteen_le`): when `1 - q ≥ 4 / √k`, for every depth `T` there
is a circuit that keeps a bit with advantage at least `1 / 2`.

Together, the largest noise at which circuits of arbitrary `k`-qubit operations can avoid
forgetting their input is `1 - Θ(1 / √k)`. Kempe, Regev, Unger and de Wolf (arXiv:0802.1464,
Section 1) write that this "probably represents the correct asymptotic behavior"; the upper bound
for arbitrary gates was `1 - 1 / k` (Razborov, arXiv:quant-ph/0310136).

The circuit is von Neumann's tree of majority gates. The `k ^ T` qubits are indexed by
`Fin T → Fin k`, and in the step `t` the gates act on the lines in the direction `t`. A gate
measures its `k` qubits, writes the majority on one of them and resets the others. On inputs of
independent bits the state remains a product of independent bits (`MajorityTree.gate_map_bitState`,
`MajorityTree.noise_bitState`), and Chebyshev's inequality keeps the error of the active bits at
most `1 / 4` (`MajorityTree.expect_majority_wrong_le`). The construction is classical and known;
only its formal statement in this model is new.

## Not proved

* The constants `1 / √3` and `4` are not optimal.
* The circuit keeps a classical bit. It does not protect quantum information or compute.
-/

open Matrix Finset FreshAncilla UpperBounds
open scoped ComplexOrder MatrixOrder

namespace ArbitraryGates

namespace MajorityTree

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## Independent bits -/

section Independent

/-- The probability of the value `c` for a bit that differs from `v` with probability `e`. -/
def bitProb (v : ZMod 2) (e : ℝ) (c : ZMod 2) : ℝ := if c = v then 1 - e else e

theorem sum_bitProb_mul (v : ZMod 2) (e : ℝ) (g : ZMod 2 → ℝ) :
    ∑ c, bitProb v e c * g c = (1 - e) * g v + e * g (v + 1) := by
  have h (f : ZMod 2 → ℝ) : ∑ c, f c = f 0 + f 1 := Fin.sum_univ_two f
  rw [h]
  rcases F2.eq_zero_or_eq_one v with rfl | rfl <;>
    simp [bitProb, show (1 : ZMod 2) + 1 = 0 from rfl, add_comm]

theorem sum_bitProb (v : ZMod 2) (e : ℝ) : ∑ c, bitProb v e c = 1 := by
  simpa using sum_bitProb_mul v e fun _ => 1

theorem bitProb_nonneg {v : ZMod 2} {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1) (c : ZMod 2) :
    0 ≤ bitProb v e c := by
  unfold bitProb
  split_ifs <;> linarith

/-- The probability of `x` when the bit `i` differs from `v` with probability `e i`,
independently. -/
def prob (v : ZMod 2) (e : ι → ℝ) (x : ι → ZMod 2) : ℝ := ∏ i, bitProb v (e i) (x i)

/-- The expectation for independent bits. -/
def expect (v : ZMod 2) (e : ι → ℝ) (f : (ι → ZMod 2) → ℝ) : ℝ := ∑ x, prob v e x * f x

omit [DecidableEq ι] in
theorem prob_nonneg {v : ZMod 2} {e : ι → ℝ} (h0 : ∀ i, 0 ≤ e i) (h1 : ∀ i, e i ≤ 1)
    (x : ι → ZMod 2) : 0 ≤ prob v e x :=
  prod_nonneg fun i _ => bitProb_nonneg (h0 i) (h1 i) _

theorem expect_mono {v : ZMod 2} {e : ι → ℝ} (h0 : ∀ i, 0 ≤ e i) (h1 : ∀ i, e i ≤ 1)
    {f g : (ι → ZMod 2) → ℝ} (h : ∀ x, f x ≤ g x) : expect v e f ≤ expect v e g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (prob_nonneg h0 h1 x)

/-- A product of functions of the single bits has the product of the expectations. -/
theorem expect_prod (v : ZMod 2) (e : ι → ℝ) (g : ι → ZMod 2 → ℝ) :
    expect v e (fun x => ∏ i, g i (x i)) = ∏ i, ∑ c, bitProb v (e i) c * g i c := by
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun x _ => prod_mul_distrib.symm

/-- **Independence of disjoint sets of bits.** -/
theorem expect_mul (v : ZMod 2) (e : ι → ℝ) (B : Finset ι) {f g : (ι → ZMod 2) → ℝ}
    (hf : ∀ x y, (∀ i ∈ B, x i = y i) → f x = f y) (hg : ∀ x y, (∀ i ∉ B, x i = y i) → g x = g y) :
    expect v e (fun x => f x * g x) = expect v e f * expect v e g := by
  -- average over pairs, exchanging the bits outside `B`
  set mix : (ι → ZMod 2) × (ι → ZMod 2) → (ι → ZMod 2) × (ι → ZMod 2) := fun p =>
    (fun i => if i ∈ B then p.1 i else p.2 i, fun i => if i ∈ B then p.2 i else p.1 i) with hmix
  have hinv : Function.Involutive mix := by
    rintro ⟨x, y⟩
    simp only [hmix, Prod.mk.injEq]
    constructor <;> funext i <;> by_cases hi : i ∈ B <;> simp [hi]
  have h1 : expect v e (fun _ => 1) = 1 := by
    have := expect_prod v e fun _ _ => (1 : ℝ)
    simpa [sum_bitProb] using this
  have hL : expect v e (fun x => f x * g x) =
      ∑ p : (ι → ZMod 2) × (ι → ZMod 2), prob v e p.1 * prob v e p.2 * (f p.1 * g p.1) := by
    rw [Fintype.sum_prod_type]
    calc _ = expect v e (fun x => f x * g x) * expect v e (fun _ => 1) := by rw [h1, mul_one]
      _ = _ := by
        rw [expect, expect, sum_mul_sum]
        exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  have hR : expect v e f * expect v e g =
      ∑ p : (ι → ZMod 2) × (ι → ZMod 2), prob v e p.1 * prob v e p.2 * (f p.1 * g p.2) := by
    rw [Fintype.sum_prod_type, expect, expect, sum_mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  rw [hL, hR]
  refine Fintype.sum_equiv hinv.toPerm _ _ fun p => ?_
  have hp : prob v e (mix p).1 * prob v e (mix p).2 = prob v e p.1 * prob v e p.2 := by
    simp only [prob, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ B <;> simp [hmix, hi, mul_comm]
  have hf' : f (mix p).1 = f p.1 := hf _ _ fun i hi => by simp [hmix, hi]
  have hg' : g (mix p).2 = g p.1 := hg _ _ fun i hi => by simp [hmix, hi]
  change _ = prob v e (mix p).1 * prob v e (mix p).2 * (f (mix p).1 * g (mix p).2)
  rw [hp, hf', hg']

theorem expect_single (v : ZMod 2) (e : ι → ℝ) (i : ι) (g : ZMod 2 → ℝ) :
    expect v e (fun x => g (x i)) = (1 - e i) * g v + e i * g (v + 1) := by
  have h := expect_prod v e fun j c => if j = i then g c else 1
  have h1 (x : ι → ZMod 2) : ∏ j, (if j = i then g (x j) else 1) = g (x i) := by simp
  simp_rw [h1] at h
  rw [h, prod_eq_single i]
  · simp only [ite_true]
    exact sum_bitProb_mul v (e i) g
  · intro j _ hj
    simp [hj, sum_bitProb]
  · simp

/-- The number of bits of `B` that differ from `v`. -/
def wrong (v : ZMod 2) (B : Finset ι) (x : ι → ZMod 2) : ℕ := (B.filter fun i => x i ≠ v).card

/-- **Chebyshev's inequality for the majority.** If each of the `k` bits of `B` is wrong with
probability at most `1 / 2 - l / 4` and `16 ≤ k l²`, then at least half of them are wrong with
probability at most `1 / 4`. -/
theorem expect_majority_wrong_le {v : ZMod 2} {e : ι → ℝ} (h0 : ∀ i, 0 ≤ e i) (h1 : ∀ i, e i ≤ 1)
    {B : Finset ι} {l : ℝ} (hl : 0 < l) (he : ∀ i ∈ B, e i ≤ 1 / 2 - l / 4)
    (hk : 16 ≤ B.card * l ^ 2) :
    expect v e (fun x => if B.card ≤ 2 * wrong v B x then 1 else 0) ≤ 1 / 4 := by
  set k : ℝ := (B.card : ℝ) with hkdef
  have hk0 : 0 < k := by
    by_contra h
    have : k = 0 := le_antisymm (not_lt.1 h) (by positivity)
    rw [this] at hk
    norm_num at hk
  set d : ι → ZMod 2 → ℝ := fun i c => (if c ≠ v then 1 else 0) - e i with hd
  have hv1 : v + 1 ≠ v := by simp
  have hmean (i : ι) : expect v e (fun x => d i (x i)) = 0 := by
    rw [expect_single v e i (d i)]
    simp only [hd, ne_eq, not_true_eq_false, ite_false, hv1, not_false_eq_true, ite_true]
    ring
  have hvar (i : ι) : expect v e (fun x => d i (x i) * d i (x i)) = e i * (1 - e i) := by
    rw [expect_single v e i fun c => d i c * d i c]
    simp only [hd, ne_eq, not_true_eq_false, ite_false, hv1, not_false_eq_true, ite_true]
    ring
  have hcov (i j : ι) (hij : i ≠ j) : expect v e (fun x => d i (x i) * d j (x j)) = 0 := by
    rw [expect_mul v e {i} (f := fun x => d i (x i)) (g := fun x => d j (x j))
      (fun x y h => by rw [h i (by simp)]) (fun x y h => by rw [h j (by simp [hij.symm])]),
      hmean, zero_mul]
  have hsq : expect v e (fun x => (∑ i ∈ B, d i (x i)) ^ 2) ≤ k / 4 := by
    have e1 : expect v e (fun x => (∑ i ∈ B, d i (x i)) ^ 2) =
        ∑ i ∈ B, ∑ j ∈ B, expect v e (fun x => d i (x i) * d j (x j)) := by
      have hx (x : ι → ZMod 2) : (∑ i ∈ B, d i (x i)) ^ 2 =
          ∑ i ∈ B, ∑ j ∈ B, d i (x i) * d j (x j) := by rw [sq, sum_mul_sum]
      simp only [expect, hx, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_comm
    rw [e1]
    calc ∑ i ∈ B, ∑ j ∈ B, expect v e (fun x => d i (x i) * d j (x j))
        = ∑ i ∈ B, e i * (1 - e i) := by
          refine sum_congr rfl fun i hi => ?_
          rw [sum_eq_single i (fun j _ hj => hcov i j hj.symm) (fun h => absurd hi h), hvar]
      _ ≤ ∑ _i ∈ B, (1 / 4 : ℝ) := sum_le_sum fun i _ => by nlinarith [sq_nonneg (e i - 1 / 2)]
      _ = k / 4 := by rw [sum_const, nsmul_eq_mul]; ring
  have hpt (x : ι → ZMod 2) : (if B.card ≤ 2 * wrong v B x then (1 : ℝ) else 0) ≤
      (16 / (k ^ 2 * l ^ 2)) * (∑ i ∈ B, d i (x i)) ^ 2 := by
    split_ifs with h
    · have hN : ∑ i ∈ B, d i (x i) = wrong v B x - ∑ i ∈ B, e i := by
        simp only [hd, sum_sub_distrib, wrong, card_filter]
        push_cast
        rfl
      have hE : ∑ i ∈ B, e i ≤ k * (1 / 2 - l / 4) := by
        calc ∑ i ∈ B, e i ≤ ∑ _i ∈ B, (1 / 2 - l / 4) := sum_le_sum he
          _ = _ := by rw [sum_const, nsmul_eq_mul]
      have hW : k ≤ 2 * (wrong v B x : ℝ) := by rw [hkdef]; exact_mod_cast h
      have hge : k * l / 4 ≤ ∑ i ∈ B, d i (x i) := by
        rw [hN]
        nlinarith
      have h2 : (k * l / 4) ^ 2 ≤ (∑ i ∈ B, d i (x i)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hge 2
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    · positivity
  calc _ ≤ expect v e (fun x => (16 / (k ^ 2 * l ^ 2)) * (∑ i ∈ B, d i (x i)) ^ 2) :=
        expect_mono h0 h1 hpt
    _ = (16 / (k ^ 2 * l ^ 2)) * expect v e (fun x => (∑ i ∈ B, d i (x i)) ^ 2) := by
        rw [expect, expect, mul_sum]
        exact sum_congr rfl fun x _ => by ring
    _ ≤ (16 / (k ^ 2 * l ^ 2)) * (k / 4) := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ ≤ 1 / 4 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith

end Independent

/-! ## The majority gate -/

section Gate

/-- The majority of the bits of `B`, with the value `0` for a tie. -/
def maj (B : Finset ι) (y : ι → ZMod 2) : ZMod 2 :=
  if B.card < 2 * (B.filter fun i => y i = 1).card then 1 else 0

omit [Fintype ι] [DecidableEq ι] in
theorem maj_congr {B : Finset ι} {x y : ι → ZMod 2} (h : ∀ i ∈ B, x i = y i) :
    maj B x = maj B y := by
  have : (B.filter fun i => x i = 1) = B.filter fun i => y i = 1 :=
    filter_congr fun i hi => by rw [h i hi]
  rw [maj, maj, this]

omit [Fintype ι] [DecidableEq ι] in
theorem card_le_of_maj_ne {v : ZMod 2} {B : Finset ι} {y : ι → ZMod 2} (h : maj B y ≠ v) :
    B.card ≤ 2 * wrong v B y := by
  have hcard := card_filter_add_card_filter_not (s := B) (fun i => y i = 1)
  have hne (i : ι) : y i ≠ 0 ↔ y i = 1 := by
    rcases F2.eq_zero_or_eq_one (y i) with h | h <;> simp [h]
  unfold maj at h
  unfold wrong
  rcases F2.eq_zero_or_eq_one v with rfl | rfl
  · simp only [hne]
    by_contra hc
    exact h (by rw [ite_eq_right (by omega)])
  · simp only [ne_eq]
    by_contra hc
    exact h (by rw [ite_eq_left (by omega)])

/-- The classical action of the gate: the majority of `B` is written on the qubit `b` and the
other qubits of `B` are reset to `0`. -/
def out (B : Finset ι) (b : ι) (y : ι → ZMod 2) : ι → ZMod 2 := fun i =>
  if i ∈ B then (if i = b then maj B y else 0) else y i

/-- The Kraus operator of the majority gate for the measurement result `z`. -/
def gateOp (B : Finset ι) (b : ι) (z : ι → ZMod 2) : QubitOp ι := Matrix.of fun x y =>
  if z = (fun i => if i ∈ B then y i else 0) ∧ x = out B b y then 1 else 0

theorem gateOp_apply (B : Finset ι) (b : ι) (z x y : ι → ZMod 2) :
    gateOp B b z x y =
      if z = (fun i => if i ∈ B then y i else 0) ∧ x = out B b y then 1 else 0 := rfl

/-- The majority gate as a quantum channel: measure the qubits of `B`, write the majority on `b`
and reset the others. -/
def gate (B : Finset ι) (b : ι) : KrausFamily (ι → ZMod 2) (ι → ZMod 2) :=
  ⟨ι → ZMod 2, gateOp B b⟩

theorem isLocal_gateOp (B : Finset ι) (b : ι) (z : ι → ZMod 2) : IsLocal B (gateOp B b z) := by
  intro j hj
  rw [twirl_eq_self_iff]
  intro x y
  simp only [gateOp_apply]
  have hmaj : maj B (Function.update y j 0) = maj B y :=
    maj_congr fun i hi => Function.update_of_ne (fun e : i = j => hj (e ▸ hi)) _ _
  have h1 : (fun i => if i ∈ B then Function.update y j 0 i else 0) =
      fun i => if i ∈ B then y i else 0 := by
    funext i
    by_cases hi : i ∈ B
    · simp [hi, Function.update_of_ne (fun e : i = j => hj (e ▸ hi))]
    · simp [hi]
  have h2 : out B b (Function.update y j 0) = Function.update (out B b y) j 0 := by
    funext i
    by_cases hij : i = j
    · subst hij
      simp [out, hj]
    · simp [out, hij, hmaj]
  rw [h1, h2]
  by_cases h : x j = y j
  · rw [ite_eq_left h]
    refine if_congr (and_congr_right fun _ => ⟨fun e => by rw [e], fun e => ?_⟩) rfl rfl
    funext i
    by_cases hij : i = j
    · subst hij
      simp [out, hj, h]
    · simpa [hij] using congrFun e i
  · rw [ite_eq_right h, ite_eq_right]
    rintro ⟨-, e⟩
    exact h (by rw [e]; simp [out, hj])

theorem isGate_gate (B : Finset ι) (b : ι) : IsGate B B (gate B b) := by
  refine isGate_self ?_ (isLocal_gateOp B b)
  · rw [KrausFamily.isTP_iff_effect_eq_one]
    ext y y'
    rw [KrausFamily.effect, Matrix.sum_apply, Matrix.one_apply]
    change ∑ z : ι → ZMod 2, ((gateOp B b z)ᴴ * gateOp B b z) y y' = _
    simp only [Matrix.mul_apply, conjTranspose_apply, gateOp_apply]
    rw [sum_eq_single (fun i => if i ∈ B then y i else 0), sum_eq_single (out B b y)]
    · simp only [and_self, ite_true, star_one, one_mul]
      refine if_congr ⟨fun h => ?_, fun h => by subst h; exact ⟨rfl, rfl⟩⟩ rfl rfl
      funext i
      by_cases hi : i ∈ B
      · simpa [hi] using congrFun h.1 i
      · simpa [out, hi] using congrFun h.2 i
    · intro x _ hx
      simp [hx]
    · simp
    · intro z _ hz
      simp [hz]
    · simp

/-- The diagonal state of independent bits. -/
noncomputable def bitState (v : ZMod 2) (e : ι → ℝ) : QubitOp ι :=
  diagonal fun x => ((prob v e x : ℝ) : ℂ)

theorem gate_map_diagonal (B : Finset ι) (b : ι) (p : (ι → ZMod 2) → ℝ) :
    (gate B b).map (diagonal fun x => ((p x : ℝ) : ℂ)) =
      diagonal fun x => ((∑ y, if x = out B b y then p y else 0 : ℝ) : ℂ) := by
  ext x x'
  rw [KrausFamily.map_apply, Matrix.sum_apply]
  set D : QubitOp ι := diagonal fun x => ((p x : ℝ) : ℂ) with hD
  change ∑ z : ι → ZMod 2, (gateOp B b z * D * (gateOp B b z)ᴴ) x x' = _
  have hz (z : ι → ZMod 2) : (gateOp B b z * D * (gateOp B b z)ᴴ) x x' =
      ∑ y, gateOp B b z x y * ((p y : ℝ) : ℂ) * star (gateOp B b z x' y) := by
    rw [Matrix.mul_apply]
    exact sum_congr rfl fun y _ => by rw [hD, mul_diagonal, conjTranspose_apply]
  simp_rw [hz]
  rw [sum_comm]
  have h (y : ι → ZMod 2) : ∑ z : ι → ZMod 2,
      gateOp B b z x y * ((p y : ℝ) : ℂ) * star (gateOp B b z x' y) =
      if x = out B b y ∧ x' = out B b y then ((p y : ℝ) : ℂ) else 0 := by
    simp only [gateOp_apply]
    rw [sum_eq_single (fun i => if i ∈ B then y i else 0)]
    · by_cases h1 : x = out B b y <;> by_cases h2 : x' = out B b y <;> simp [h1, h2]
    · intro z _ hz
      simp [hz]
    · simp
  simp only [h, diagonal_apply]
  by_cases hx : x = x'
  · subst hx
    simp only [and_self, ite_true]
    push_cast
    exact sum_congr rfl fun y _ => by split_ifs <;> simp
  · rw [ite_eq_right hx]
    exact sum_eq_zero fun y _ => ite_eq_right fun h => hx (h.1.trans h.2.symm)

/-- The probability that the majority of the bits of `B` is wrong. -/
def majError (v : ZMod 2) (e : ι → ℝ) (B : Finset ι) : ℝ :=
  expect v e fun x => if maj B x ≠ v then 1 else 0

theorem expect_one (v : ZMod 2) (e : ι → ℝ) : expect v e (fun _ => 1) = 1 := by
  have := expect_prod v e fun _ _ => (1 : ℝ)
  simpa [sum_bitProb] using this

theorem expect_maj_eq (v : ZMod 2) (e : ι → ℝ) (B : Finset ι) (c : ZMod 2) :
    expect v e (fun x => if maj B x = c then 1 else 0) = bitProb v (majError v e B) c := by
  by_cases hc : c = v
  · subst hc
    rw [bitProb, ite_eq_left rfl, eq_sub_iff_add_eq]
    refine Eq.trans ?_ (expect_one c e)
    rw [majError, expect, expect, expect, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by by_cases h : maj B x = c <;> simp [h]
  · rw [bitProb, ite_eq_right hc, majError]
    refine sum_congr rfl fun x _ => ?_
    have : maj B x = c ↔ maj B x ≠ v := by
      rcases F2.eq_zero_or_eq_one c with rfl | rfl <;> rcases F2.eq_zero_or_eq_one v with rfl | rfl
        <;>
        rcases F2.eq_zero_or_eq_one (maj B x) with h | h <;> simp_all
    simp only [this]

/-- The error probabilities after a majority gate. -/
def newError (v : ZMod 2) (e : ι → ℝ) (B : Finset ι) (b : ι) : ι → ℝ := fun i =>
  if i ∈ B then (if i = b then majError v e B else if v = 0 then 0 else 1) else e i

/-- **The majority gate maps independent bits to independent bits.** -/
theorem gate_map_bitState (v : ZMod 2) (e : ι → ℝ) {B : Finset ι} {b : ι} (hb : b ∈ B) :
    (gate B b).map (bitState v e) = bitState v (newError v e B b) := by
  rw [bitState, gate_map_diagonal, bitState]
  congr 1
  funext x
  congr 1
  by_cases hx : ∀ i ∈ B, i ≠ b → x i = 0
  · have hiff (y : ι → ZMod 2) : x = out B b y ↔ maj B y = x b ∧ ∀ i, i ∉ B → y i = x i := by
      constructor
      · rintro rfl
        exact ⟨by simp [out, hb], fun i hi => by simp [out, hi]⟩
      · rintro ⟨h1, h2⟩
        funext i
        by_cases hi : i ∈ B
        · by_cases hib : i = b
          · simp [out, hib, hb, h1]
          · simp [out, hi, hib, hx i hi hib]
        · simp [out, hi, h2 i hi]
    have h1 : ∑ y, (if x = out B b y then prob v e y else 0) =
        expect v e (fun y => (if maj B y = x b then 1 else 0) *
          ∏ i, if i ∈ B then 1 else if y i = x i then 1 else 0) := by
      refine sum_congr rfl fun y _ => ?_
      have hprod : (∏ i, if i ∈ B then (1 : ℝ) else if y i = x i then 1 else 0) =
          if ∀ i, i ∉ B → y i = x i then 1 else 0 := by
        split_ifs with h
        · exact prod_eq_one fun i _ => by
            by_cases hi : i ∈ B <;> simp [hi, h i]
        · push Not at h
          obtain ⟨i, hi, hne⟩ := h
          exact prod_eq_zero (mem_univ i) (by simp [hi, hne])
      beta_reduce
      rw [hprod]
      by_cases ha : maj B y = x b <;> by_cases hc : ∀ i, i ∉ B → y i = x i
      · rw [ite_eq_left ((hiff y).2 ⟨ha, hc⟩), ite_eq_left ha, ite_eq_left hc]
        ring
      · rw [ite_eq_right fun h => hc ((hiff y).1 h).2, ite_eq_right hc]
        ring
      · rw [ite_eq_right fun h => ha ((hiff y).1 h).1, ite_eq_right ha]
        ring
      · rw [ite_eq_right fun h => ha ((hiff y).1 h).1, ite_eq_right ha]
        ring
    rw [h1, expect_mul v e B (f := fun y => if maj B y = x b then 1 else 0)
      (g := fun y => ∏ i, if i ∈ B then (1 : ℝ) else if y i = x i then 1 else 0)
      (fun y y' h => by rw [maj_congr h])
      (fun y y' h => prod_congr rfl fun i _ => by
        by_cases hi : i ∈ B
        · simp [hi]
        · simp [hi, h i hi]),
      expect_maj_eq, expect_prod v e fun i c => if i ∈ B then 1 else if c = x i then 1 else 0,
      prob, ← mul_prod_erase univ _ (mem_univ b),
      ← mul_prod_erase univ (fun i => bitProb v (newError v e B b i) (x i)) (mem_univ b)]
    have hb1 : ∑ c, bitProb v (e b) c * (if b ∈ B then 1 else if c = x b then 1 else 0) = 1 := by
      simp [hb, sum_bitProb]
    have hb2 : newError v e B b b = majError v e B := by simp [newError, hb]
    rw [hb1, hb2, one_mul]
    congr 1
    refine prod_congr rfl fun i hi => ?_
    have hib : i ≠ b := ne_of_mem_erase hi
    by_cases hiB : i ∈ B
    · have hxi : x i = 0 := hx i hiB hib
      simp only [hiB, ite_true, mul_one, sum_bitProb, newError, hib, ite_false, hxi]
      rcases F2.eq_zero_or_eq_one v with rfl | rfl <;> simp [bitProb]
    · simp [hiB, newError]
  · push Not at hx
    obtain ⟨i, hi, hib, hxi⟩ := hx
    have hxi1 : x i = 1 := (F2.eq_zero_or_eq_one (x i)).resolve_left hxi
    rw [prob, prod_eq_zero (mem_univ i), sum_eq_zero]
    · intro y _
      refine ite_eq_right fun h => hxi ?_
      rw [h]
      simp [out, hi, hib]
    · simp only [newError, hi, hib, ite_true, ite_false, hxi1]
      rcases F2.eq_zero_or_eq_one v with rfl | rfl <;> simp [bitProb]

theorem majError_le {v : ZMod 2} {e : ι → ℝ} (h0 : ∀ i, 0 ≤ e i) (h1 : ∀ i, e i ≤ 1)
    {B : Finset ι} {l : ℝ} (hl : 0 < l) (he : ∀ i ∈ B, e i ≤ 1 / 2 - l / 4)
    (hk : 16 ≤ B.card * l ^ 2) : majError v e B ≤ 1 / 4 := by
  refine (expect_mono h0 h1 fun x => ?_).trans (expect_majority_wrong_le h0 h1 hl he hk)
  by_cases h : maj B x = v
  · rw [ite_eq_right (not_not.2 h)]
    split_ifs <;> norm_num
  · rw [ite_eq_left h, ite_eq_left (card_le_of_maj_ne h)]

theorem newError_mem {v : ZMod 2} {e : ι → ℝ} (h0 : ∀ i, 0 ≤ e i) (h1 : ∀ i, e i ≤ 1)
    (B : Finset ι) (b i : ι) : 0 ≤ newError v e B b i ∧ newError v e B b i ≤ 1 := by
  have hm0 : 0 ≤ majError v e B :=
    sum_nonneg fun x _ => mul_nonneg (prob_nonneg h0 h1 x) (by beta_reduce; split_ifs <;> norm_num)
  have hm1 : majError v e B ≤ 1 := by
    rw [← expect_one v e]
    exact expect_mono h0 h1 fun x => by split_ifs <;> norm_num
  unfold newError
  split_ifs <;> first | exact ⟨hm0, hm1⟩ | exact ⟨h0 i, h1 i⟩ | norm_num

end Gate

/-! ## Noise on independent bits -/

section NoiseBits

theorem prob_update (v : ZMod 2) (e : ι → ℝ) (i : ι) (x : ι → ZMod 2) (c : ZMod 2) (r : ℝ) :
    prob v (Function.update e i r) (Function.update x i c) =
      bitProb v r c * ∏ j ∈ univ.erase i, bitProb v (e j) (x j) := by
  rw [prob, ← mul_prod_erase univ _ (mem_univ i)]
  simp only [Function.update_self]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  have hji := ne_of_mem_erase hj
  rw [Function.update_of_ne hji, Function.update_of_ne hji]

/-- Depolarizing the bit `i` with strength `q` changes its error probability `e` into
`(1 - q) e + q / 2`. -/
theorem depolSite_bitState (v : ZMod 2) (e : ι → ℝ) (q : ℝ) (i : ι) :
    depolSite q i (bitState v e) =
      bitState v (Function.update e i ((1 - q) * e i + q / 2)) := by
  ext x y
  rw [depolSite_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, twirl_apply]
  by_cases hxy : x = y
  · subst hxy
    have h1 (c : ZMod 2) : prob v e (Function.update x i c) =
        bitProb v (e i) c * ∏ j ∈ univ.erase i, bitProb v (e j) (x j) := by
      have := prob_update v e i x c (e i)
      rwa [Function.update_eq_self] at this
    have h2 : prob v e x = bitProb v (e i) (x i) * ∏ j ∈ univ.erase i, bitProb v (e j) (x j) := by
      have := h1 (x i)
      rwa [Function.update_eq_self] at this
    have h3 : prob v (Function.update e i ((1 - q) * e i + q / 2)) x =
        bitProb v ((1 - q) * e i + q / 2) (x i) *
          ∏ j ∈ univ.erase i, bitProb v (e j) (x j) := by
      have := prob_update v e i x (x i) ((1 - q) * e i + q / 2)
      rwa [Function.update_eq_self] at this
    have h4 (r : ℝ) : bitProb v r 0 + bitProb v r 1 = 1 := by
      have := sum_bitProb v r
      rwa [show ∑ c, bitProb v r c = bitProb v r 0 + bitProb v r 1 from Fin.sum_univ_two _] at this
    simp only [bitState, diagonal_apply_eq, ite_true, avg, sum_zmod_two, h1, h3, smul_eq_mul]
    rw [h2]
    set P := ∏ j ∈ univ.erase i, bitProb v (e j) (x j)
    have h5 : (1 - q) * (bitProb v (e i) (x i) * P) +
        q * (2⁻¹ * (bitProb v (e i) 0 * P + bitProb v (e i) 1 * P)) =
          bitProb v ((1 - q) * e i + q / 2) (x i) * P := by
      rw [← add_mul, h4]
      unfold bitProb
      split_ifs <;> ring
    have h6 := congrArg (fun r : ℝ => (r : ℂ)) h5
    push_cast at h6 ⊢
    linear_combination h6
  · have h1 : bitState v e x y = 0 := diagonal_apply_ne _ hxy
    have h2 (e' : ι → ℝ) : bitState v e' x y = 0 := diagonal_apply_ne _ hxy
    rw [h1, h2, smul_zero, zero_add]
    split_ifs with hi
    · have h3 (c : ZMod 2) : bitState v e (Function.update x i c) (Function.update y i c) = 0 := by
        refine diagonal_apply_ne _ fun h => hxy (funext fun j => ?_)
        by_cases hj : j = i
        · rw [hj, hi]
        · simpa [Function.update_of_ne hj] using congrFun h j
      simp [avg, h3]
    · simp

theorem noise_bitState (v : ZMod 2) (q : ℝ) : ∀ (l : List ι), l.Nodup → ∀ e : ι → ℝ,
    noise (fun _ => q) l (bitState v e) =
      bitState v fun i => if i ∈ l then (1 - q) * e i + q / 2 else e i
  | [], _, e => by simp [noise]
  | i :: l, hnd, e => by
    have hil : i ∉ l := (List.nodup_cons.1 hnd).1
    rw [noise, LinearMap.comp_apply, depolSite_bitState,
      noise_bitState v q l (List.nodup_cons.1 hnd).2]
    congr 1
    funext j
    by_cases hji : j = i
    · subst hji
      simp [hil]
    · simp [hji]

end NoiseBits

/-! ## The tree -/

section Tree

variable {v : ZMod 2} {blk : ι → ι}

/-- The gate of the block `b`: the majority gate when `b` represents its block, else nothing. -/
def treeGate (blk : ι → ι) (b : ι) : KrausFamily (ι → ZMod 2) (ι → ZMod 2) :=
  if blk b = b then gate (blockSet blk b) b else idKraus

theorem isGate_treeGate (blk : ι → ι) (b : ι) :
    IsGate (blockSet blk b) (blockSet blk b) (treeGate blk b) := by
  unfold treeGate
  split_ifs
  · exact isGate_gate _ _
  · refine isGate_self ?_ fun _ => isLocal_one _
    rw [KrausFamily.isTP_iff_effect_eq_one, idKraus, KrausFamily.effect_single]
    simp

/-- A layer of majority gates on independent bits. -/
theorem layer_bitState {l : ℝ} (hl : 0 < l) : ∀ (L : List ι), L.Nodup → ∀ {e : ι → ℝ},
    (∀ i, 0 ≤ e i) → (∀ i, e i ≤ 1) → ∃ e' : ι → ℝ, (∀ i, 0 ≤ e' i) ∧ (∀ i, e' i ≤ 1) ∧
      (layer (treeGate blk) L).map (bitState v e) = bitState v e' ∧
      (∀ i, blk i ∉ L → e' i = e i) ∧
      ∀ b ∈ L, blk b = b → (∀ i ∈ blockSet blk b, e i ≤ 1 / 2 - l / 4) →
        16 ≤ (blockSet blk b).card * l ^ 2 → e' b ≤ 1 / 4
  | [], _, e, h0, h1 => ⟨e, h0, h1, by simp [layer, idKraus, KrausFamily.map_single], by simp,
      by simp⟩
  | b :: L, hnd, e, h0, h1 => by
    have hbL : b ∉ L := (List.nodup_cons.1 hnd).1
    -- the first gate
    obtain ⟨e₁, h10, h11, hmap, hoff, hon⟩ : ∃ e₁ : ι → ℝ, (∀ i, 0 ≤ e₁ i) ∧ (∀ i, e₁ i ≤ 1) ∧
        (treeGate blk b).map (bitState v e) = bitState v e₁ ∧ (∀ i, blk i ≠ b → e₁ i = e i) ∧
        (blk b = b → (∀ i ∈ blockSet blk b, e i ≤ 1 / 2 - l / 4) →
          16 ≤ (blockSet blk b).card * l ^ 2 → e₁ b ≤ 1 / 4) := by
      by_cases hb : blk b = b
      · have hbB : b ∈ blockSet blk b := by simp [blockSet, hb]
        refine ⟨newError v e (blockSet blk b) b, fun i => (newError_mem h0 h1 _ _ i).1,
          fun i => (newError_mem h0 h1 _ _ i).2, ?_, fun i hi => ?_, fun _ he hk => ?_⟩
        · rw [treeGate, ite_eq_left hb, gate_map_bitState v e hbB]
        · simp [newError, blockSet, hi]
        · simpa [newError, hbB] using majError_le h0 h1 hl he hk
      · refine ⟨e, h0, h1, ?_, fun _ _ => rfl, fun h => absurd h hb⟩
        rw [treeGate, ite_eq_right hb, idKraus, KrausFamily.map_single]
        simp
    obtain ⟨e₂, h20, h21, hmap2, hoff2, hon2⟩ :=
      layer_bitState hl L (List.nodup_cons.1 hnd).2 h10 h11
    refine ⟨e₂, h20, h21, ?_, fun i hi => ?_, fun b' hb' hbb he hk => ?_⟩
    · rw [layer, KrausFamily.map_comp, hmap, hmap2]
    · rw [hoff2 i fun h => hi (List.mem_cons_of_mem _ h),
        hoff i fun h => hi (h ▸ List.mem_cons_self)]
    · rcases List.mem_cons.1 hb' with rfl | hbL'
      · rw [hoff2 b' (by rwa [hbb])]
        exact hon hbb he hk
      · refine hon2 b' hbL' hbb (fun i hi => ?_) hk
        have hib : blk i = b' := by simpa [blockSet] using hi
        rw [hoff i (by rw [hib]; rintro rfl; exact hbL hbL')]
        exact he i hi

end Tree

/-! ## A circuit of any depth that remembers its input -/

section Persistence

variable {k T : ℕ} [NeZero k]

/-- In the step `t` the qubits of the tree that differ only in the coordinate `t` form a block. -/
def treeBlk (k T : ℕ) [NeZero k] (t : ℕ) (x : Fin T → Fin k) : Fin T → Fin k :=
  if h : t < T then Function.update x ⟨t, h⟩ 0 else x

theorem card_blockSet_treeBlk_le (t : ℕ) (b : Fin T → Fin k) :
    (blockSet (treeBlk k T t) b).card ≤ k := by
  by_cases h : t < T
  · have hsub : blockSet (treeBlk k T t) b ⊆
        univ.image fun c : Fin k => Function.update b ⟨t, h⟩ c := by
      intro x hx
      simp only [blockSet, treeBlk, h, dite_true, mem_filter, mem_univ, true_and] at hx
      exact mem_image.2 ⟨x ⟨t, h⟩, mem_univ _, by rw [← hx]; simp⟩
    exact (card_le_card hsub).trans (card_image_le.trans (by simp))
  · have : blockSet (treeBlk k T t) b = {b} := by
      ext x
      simp [blockSet, treeBlk, h]
    rw [this, card_singleton]
    exact NeZero.one_le

theorem card_blockSet_treeBlk {t : ℕ} (h : t < T) {b : Fin T → Fin k} (hb : b ⟨t, h⟩ = 0) :
    (blockSet (treeBlk k T t) b).card = k := by
  refine le_antisymm (card_blockSet_treeBlk_le t b) ?_
  have hinj : Function.Injective fun c : Fin k => Function.update b ⟨t, h⟩ c :=
    Function.update_injective b _
  have hsub : (univ.image fun c : Fin k => Function.update b ⟨t, h⟩ c) ⊆
      blockSet (treeBlk k T t) b := by
    intro x hx
    obtain ⟨c, -, rfl⟩ := mem_image.1 hx
    simp only [blockSet, treeBlk, h, dite_true, mem_filter, mem_univ, true_and,
      Function.update_idem]
    rw [← hb, Function.update_eq_self]
  calc k = (univ.image fun c : Fin k => Function.update b ⟨t, h⟩ c).card := by
        rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
    _ ≤ _ := card_le_card hsub

/-- **The invariant**: after `t` steps the qubits are independent bits, and those with coordinates
`0` below `t` are wrong with probability at most `1 / 4`. -/
theorem exists_run_eq_bitState {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hk : 16 ≤ k * (1 - q) ^ 2)
    (v : ZMod 2) : ∀ t ≤ T, ∃ e : (Fin T → Fin k) → ℝ, (∀ i, 0 ≤ e i) ∧ (∀ i, e i ≤ 1) ∧
      run (fun _ _ => q) (fun t => layer (treeGate (treeBlk k T t)) univ.toList)
        (bitState v fun _ => 0) t = bitState v e ∧
      ∀ x : Fin T → Fin k, (∀ i : Fin T, (i : ℕ) < t → x i = 0) → e x ≤ 1 / 4
  | 0, _ => ⟨fun _ => 0, by simp, by simp, rfl, fun _ _ => by norm_num⟩
  | t + 1, ht => by
    have h : t < T := ht
    have hl : 0 < 1 - q := sub_pos.2 hq1
    obtain ⟨e, h0, h1, hrun, he⟩ := exists_run_eq_bitState hq0 hq1 hk v t h.le
    set e₁ : (Fin T → Fin k) → ℝ := fun i => (1 - q) * e i + q / 2 with he₁
    have h10 (i) : 0 ≤ e₁ i := by
      have := mul_nonneg hl.le (h0 i)
      simp only [he₁]
      linarith
    have h11 (i) : e₁ i ≤ 1 := by
      have := mul_le_mul_of_nonneg_left (h1 i) hl.le
      simp only [he₁]
      linarith
    obtain ⟨e₂, h20, h21, hmap, -, hon⟩ := layer_bitState (v := v) (blk := treeBlk k T t) hl
      univ.toList (nodup_toList _) h10 h11
    refine ⟨e₂, h20, h21, ?_, fun x hx => ?_⟩
    · rw [run, hrun, noise_bitState v q (Fintype.univList _) (nodup_toList _)]
      simpa [Fintype.mem_univList, he₁] using hmap
    · have hxt : x ⟨t, h⟩ = 0 := hx ⟨t, h⟩ (Nat.lt_succ_self t)
      have hxx : treeBlk k T t x = x := by
        rw [treeBlk, dite_eq_left h, ← hxt, Function.update_eq_self]
      refine hon x (by simp) hxx (fun y hy => ?_) ?_
      · have hy' : Function.update y ⟨t, h⟩ 0 = x := by
          simpa [blockSet, treeBlk, h] using hy
        have h4 : e y ≤ 1 / 4 := he y fun i hi => by
          have hne : i ≠ ⟨t, h⟩ := fun e => by
            rw [e] at hi
            exact lt_irrefl _ hi
          have := hx i (hi.trans (Nat.lt_succ_self t))
          rw [← hy', Function.update_of_ne hne] at this
          exact this
        have := mul_le_mul_of_nonneg_left h4 hl.le
        simp only [he₁]
        linarith
      · rw [card_blockSet_treeBlk h hxt]
        exact hk

omit [DecidableEq ι] in
theorem isEffect_zero (i : ι) :
    IsEffect (diagonal fun x : ι → ZMod 2 => if x i = 0 then (1 : ℂ) else 0) :=
  isEffect_diagonal_indicator fun x => x i = 0

theorem trace_zero_mul_bitState (v : ZMod 2) (e : ι → ℝ) (i : ι) :
    ((diagonal fun x : ι → ZMod 2 => if x i = 0 then (1 : ℂ) else 0) * bitState v e).trace.re =
      bitProb v (e i) 0 := by
  have h : ((diagonal fun x : ι → ZMod 2 => if x i = 0 then (1 : ℂ) else 0) *
      bitState v e).trace.re = expect v e fun x => if x i = 0 then 1 else 0 := by
    rw [bitState, diagonal_mul_diagonal, trace_diagonal, Complex.re_sum]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x i = 0 <;> simp [hx]
  rw [h, expect_single v e i fun c => if c = 0 then 1 else 0]
  rcases F2.eq_zero_or_eq_one v with rfl | rfl <;>
    simp [bitProb, show (1 : ZMod 2) + 1 = 0 from rfl]

omit [DecidableEq ι] in
theorem posSemidef_bitState {v : ZMod 2} {e : ι → ℝ} (h0 : ∀ i, 0 ≤ e i) (h1 : ∀ i, e i ≤ 1) :
    (bitState v e).PosSemidef :=
  PosSemidef.diagonal fun x => by
    simpa using prob_nonneg h0 h1 x

theorem trace_bitState (v : ZMod 2) (e : ι → ℝ) : (bitState v e).trace = 1 := by
  have h := expect_one v e
  simp only [expect, mul_one] at h
  rw [bitState, trace_diagonal]
  exact_mod_cast h

end Persistence

end MajorityTree

open MajorityTree in
/-- **Below `1 - 4 / √k` a noisy circuit can remember a bit for ever.** If `16 ≤ k (1 - q)²`, then
for every depth `T` there is a circuit of gates of fan-in at most `k` with depolarizing noise of
strength `q` on every input of every gate, two input states and a test on one qubit whose
probabilities after `T` steps differ by at least `1 / 2`. The circuit is the tree of majority
gates on `k ^ T` qubits (von Neumann's construction). -/
theorem exists_circuit_of_sixteen_le {k : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hk : 16 ≤ k * (1 - q) ^ 2) (T : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (blk : ℕ → ι → ι)
      (G : ℕ → ι → KrausFamily (ι → ZMod 2) (ι → ZMod 2)) (ρ σ E : QubitOp ι) (i : ι),
      (∀ t b, IsGate (blockSet (blk t) b) (blockSet (blk t) b) (G t b)) ∧
      (∀ t b, (blockSet (blk t) b).card ≤ k) ∧
      ρ.PosSemidef ∧ ρ.trace = 1 ∧ σ.PosSemidef ∧ σ.trace = 1 ∧ IsLocal {i} E ∧ IsEffect E ∧
      1 / 2 ≤ |(E * run (fun _ _ => q) (fun t => layer (G t) univ.toList) ρ T).trace.re -
        (E * run (fun _ _ => q) (fun t => layer (G t) univ.toList) σ T).trace.re| := by
  have hk0 : k ≠ 0 := by
    rintro rfl
    norm_num at hk
  have : NeZero k := ⟨hk0⟩
  obtain ⟨e, h0, h1, hrun, he⟩ := exists_run_eq_bitState (T := T) hq0 hq1 hk 0 T le_rfl
  obtain ⟨e', h0', h1', hrun', he'⟩ := exists_run_eq_bitState (T := T) hq0 hq1 hk 1 T le_rfl
  refine ⟨Fin T → Fin k, inferInstance, inferInstance, treeBlk k T,
    fun t => treeGate (treeBlk k T t), bitState 0 fun _ => 0, bitState 1 fun _ => 0,
    diagonal fun x => if x (fun _ => 0) = 0 then (1 : ℂ) else 0, fun _ => 0,
    fun t b => isGate_treeGate _ b, card_blockSet_treeBlk_le,
    posSemidef_bitState (by simp) (by simp), trace_bitState _ _,
    posSemidef_bitState (by simp) (by simp), trace_bitState _ _, ?_, isEffect_zero _, ?_⟩
  · exact isLocal_diagonal fun x y hxy => by rw [hxy _ (mem_singleton_self _)]
  · rw [hrun, hrun', trace_zero_mul_bitState, trace_zero_mul_bitState]
    have h2 := he (fun _ => 0) fun _ _ => rfl
    have h3 := he' (fun _ => 0) fun _ _ => rfl
    simp only [bitProb, ite_true, zero_ne_one, ite_false]
    exact le_abs.2 (Or.inl (by linarith))

end ArbitraryGates
