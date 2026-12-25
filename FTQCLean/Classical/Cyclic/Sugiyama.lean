/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Cyclic.KeyEquation

/-!
# The Sugiyama (Euclidean) decoder for BCH and Reed–Solomon codes

Sugiyama, Kasahara, Hirasawa and Namekawa (*A method for solving key equation for decoding Goppa
codes*, Inform. Control 27 (1975)) solve the key equation `Λ S ≡ Ω (mod x^{2t})` by running the
extended Euclidean algorithm on `r₋₁ = x^{2t}` and `r₀ = S`. They stop at the first remainder of
degree `< t`. Each state keeps

* `rⱼ = uⱼ x^{2t} + vⱼ S` (Bézout),
* `u₀ v₁ - u₁ v₀ = ±1` (the determinant of the transition matrices),
* `deg v₁ + deg r₀ = 2t` and `deg v₀ < deg v₁` (degree bookkeeping),
* `deg r₁ < deg r₀` and `deg r₀ ≥ t`.

At the stopping state, `(v₁, r₁)` solves the key equation with `deg v₁ ≤ t` and `deg r₁ < t`. So
by the uniqueness results of `CyclicCode.KeyEq` it is `h · (Λ, Ω)` for some polynomial `h`.
Moreover `h` divides `u₁` as well as `v₁`, hence divides the determinant `±1`. So `h` is a nonzero
constant (`Sugiyama.sugiyama_eq`). The error locations are therefore the inverse roots of the
first output (`Sugiyama.eval_sugiyama_eq_zero_iff`), and normalizing by its constant term gives
`Λ` (`Sugiyama.locator_eq`).

## Main definitions

* `Sugiyama.State`, `Sugiyama.State.step`: one division step of the extended Euclidean
  algorithm.
* `Sugiyama.sugiyama t S`: the pair `(v, r)` computed from the syndrome polynomial `S`.

## Main statements

* `Sugiyama.spec`: for every `S` of degree `< 2t`, the output solves the key equation with the
  degree constraints, and the Bézout determinant stays a unit.
* `Sugiyama.sugiyama_eq`: if at most `t` errors occurred, the output is `c · (Λ, Ω)`, `c ≠ 0`.
* `Sugiyama.eval_sugiyama_received_eq_zero_iff`, `Sugiyama.error_value_received`: the complete
  decoder for a cyclic code with zeros `α, …, α^{2t}` (BCH, Reed–Solomon). From the received word
  `y = c + e` with at most `t` errors alone, the roots of the first output locate the errors and
  Forney's formula on the outputs gives their values.
* `Sugiyama.decode_eq`: the explicit decoder `Sugiyama.decode` (received word minus the estimated
  error pattern `Sugiyama.errorEstimate`) returns the transmitted codeword whenever at most `t`
  errors occurred.
-/

open Polynomial Finset

namespace CyclicCode.Sugiyama

variable {L : Type*} [Field L]

/-- A state of the extended Euclidean algorithm: two consecutive remainders and their Bézout
coefficients. -/
structure State (L : Type*) [Field L] where
  /-- The previous remainder. -/
  r₀ : L[X]
  /-- The current remainder. -/
  r₁ : L[X]
  /-- The coefficient of `x^{2t}` in `r₀`. -/
  u₀ : L[X]
  /-- The coefficient of `x^{2t}` in `r₁`. -/
  u₁ : L[X]
  /-- The coefficient of `S` in `r₀`. -/
  v₀ : L[X]
  /-- The coefficient of `S` in `r₁`. -/
  v₁ : L[X]

/-- One division step: `r₀ = q r₁ + r₂` with `q = r₀ / r₁`. -/
noncomputable def State.step (s : State L) : State L :=
  ⟨s.r₁, s.r₀ % s.r₁, s.u₁, s.u₀ - s.r₀ / s.r₁ * s.u₁, s.v₁, s.v₀ - s.r₀ / s.r₁ * s.v₁⟩

/-- The algorithm continues while the current remainder is nonzero of degree at least `t`. -/
def Continue (t : ℕ) (s : State L) : Prop := s.r₁ ≠ 0 ∧ t ≤ s.r₁.natDegree

open Classical in
/-- Run at most `n` steps. -/
noncomputable def loop (t : ℕ) : ℕ → State L → State L
  | 0, s => s
  | n + 1, s => if Continue t s then loop t n s.step else s

/-- The initial state `r₋₁ = x^{2t}`, `r₀ = S`. -/
noncomputable def init (t : ℕ) (S : L[X]) : State L := ⟨X ^ (2 * t), S, 1, 0, 0, 1⟩

/-- **Sugiyama's algorithm**: the pair `(v, r)` at the first remainder of degree `< t`. -/
noncomputable def sugiyama (t : ℕ) (S : L[X]) : L[X] × L[X] :=
  let s := loop t (2 * t) (init t S)
  (s.v₁, s.r₁)

/-- The loop invariant. -/
structure Inv (t : ℕ) (S : L[X]) (s : State L) : Prop where
  eq₀ : s.r₀ = s.u₀ * X ^ (2 * t) + s.v₀ * S
  eq₁ : s.r₁ = s.u₁ * X ^ (2 * t) + s.v₁ * S
  det : IsUnit (s.u₀ * s.v₁ - s.u₁ * s.v₀)
  r₀_ne : s.r₀ ≠ 0
  le_r₀ : t ≤ s.r₀.natDegree
  deg_lt : s.r₁.degree < s.r₀.degree
  v₁_ne : s.v₁ ≠ 0
  deg_sum : s.v₁.natDegree + s.r₀.natDegree = 2 * t
  deg_v : s.v₀.degree < s.v₁.degree

theorem inv_init {t : ℕ} {S : L[X]} (hS : S.degree < ↑(2 * t)) : Inv t S (init t S) where
  eq₀ := by simp [init]
  eq₁ := by simp [init]
  det := by simp [init]
  r₀_ne := pow_ne_zero _ X_ne_zero
  le_r₀ := by simp [init]; omega
  deg_lt := by simpa [init] using hS
  v₁_ne := one_ne_zero
  deg_sum := by simp [init]
  deg_v := by simp [init]

theorem inv_step {t : ℕ} {S : L[X]} {s : State L} (h : Inv t S s) (hc : Continue t s) :
    Inv t S s.step := by
  obtain ⟨hr₁, ht⟩ := hc
  obtain ⟨q, hq_def⟩ : ∃ q, q = s.r₀ / s.r₁ := ⟨_, rfl⟩
  have hq0 : q ≠ 0 := fun h0 => by
    rw [hq_def] at h0
    exact absurd ((Polynomial.div_eq_zero_iff hr₁).1 h0) (not_lt.2 h.deg_lt.le)
  have hdeg : s.r₁.natDegree + q.natDegree = s.r₀.natDegree := by
    have := degree_add_div hr₁ h.deg_lt.le
    rw [← hq_def, degree_eq_natDegree hr₁, degree_eq_natDegree hq0,
      degree_eq_natDegree h.r₀_ne] at this
    exact_mod_cast this
  have hlt : s.r₁.natDegree < s.r₀.natDegree := natDegree_lt_natDegree hr₁ h.deg_lt
  have hqv0 : q * s.v₁ ≠ 0 := mul_ne_zero hq0 h.v₁_ne
  have hqv : (q * s.v₁).natDegree = q.natDegree + s.v₁.natDegree := natDegree_mul hq0 h.v₁_ne
  have hdv : s.v₀.degree < (q * s.v₁).degree :=
    h.deg_v.trans_le ((degree_le_mul_left _ hq0).trans_eq (by rw [mul_comm]))
  have hsub : (s.v₀ - q * s.v₁).degree = (q * s.v₁).degree := degree_sub_eq_right_of_degree_lt hdv
  have hsub0 : s.v₀ - q * s.v₁ ≠ 0 := fun h0 => by
    rw [h0, degree_zero, eq_comm, degree_eq_bot] at hsub
    exact hqv0 hsub
  have hsubn : (s.v₀ - q * s.v₁).natDegree = q.natDegree + s.v₁.natDegree := by
    rw [natDegree_eq_of_degree_eq hsub, hqv]
  have hmod : s.r₀ % s.r₁ = s.r₀ - q * s.r₁ := by
    have := EuclideanDomain.div_add_mod s.r₀ s.r₁
    rw [← hq_def] at this
    linear_combination this
  have e1 : s.step.r₀ = s.r₁ := rfl
  have e2 : s.step.r₁ = s.r₀ % s.r₁ := rfl
  have e3 : s.step.u₀ = s.u₁ := rfl
  have e4 : s.step.u₁ = s.u₀ - q * s.u₁ := by rw [hq_def]; rfl
  have e5 : s.step.v₀ = s.v₁ := rfl
  have e6 : s.step.v₁ = s.v₀ - q * s.v₁ := by rw [hq_def]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e1, e3, e5]
    exact h.eq₁
  · rw [e2, e4, e6, hmod, h.eq₀, h.eq₁]
    ring
  · rw [e3, e4, e5, e6]
    have : s.u₁ * (s.v₀ - q * s.v₁) - (s.u₀ - q * s.u₁) * s.v₁ =
        -(s.u₀ * s.v₁ - s.u₁ * s.v₀) := by ring
    rw [this]
    exact h.det.neg
  · rw [e1]
    exact hr₁
  · rw [e1]
    exact ht
  · rw [e1, e2]
    exact degree_mod_lt _ hr₁
  · rw [e6]
    exact hsub0
  · rw [e6, e1]
    have := h.deg_sum
    omega
  · rw [e5, e6, degree_eq_natDegree h.v₁_ne, degree_eq_natDegree hsub0, hsubn]
    exact_mod_cast (by omega : s.v₁.natDegree < q.natDegree + s.v₁.natDegree)

open Classical in
/-- The termination measure. -/
noncomputable def measure (s : State L) : ℕ := if s.r₁ = 0 then 0 else s.r₁.natDegree + 1

theorem measure_step_lt {s : State L} (hc : s.r₁ ≠ 0) : measure s.step < measure s := by
  have e2 : s.step.r₁ = s.r₀ % s.r₁ := rfl
  unfold measure
  simp only [hc, ↓reduceIte]
  split_ifs with h0
  · omega
  · rw [e2] at h0 ⊢
    have := natDegree_lt_natDegree h0 (degree_mod_lt s.r₀ hc)
    omega

theorem loop_spec {t : ℕ} {S : L[X]} :
    ∀ (n : ℕ) (s : State L), Inv t S s → measure s ≤ n →
      Inv t S (loop t n s) ∧ ¬Continue t (loop t n s)
  | 0, s, h, hm => by
    refine ⟨h, fun hc => ?_⟩
    unfold measure at hm
    simp only [loop] at hc ⊢
    split_ifs at hm with h0
    · exact hc.1 h0
    · omega
  | n + 1, s, h, hm => by
    by_cases hc : Continue t s
    · have h1 : loop t (n + 1) s = loop t n s.step := by simp [loop, hc]
      rw [h1]
      exact loop_spec n _ (inv_step h hc) (by have := measure_step_lt hc.1; omega)
    · have h1 : loop t (n + 1) s = s := by simp [loop, hc]
      rw [h1]
      exact ⟨h, hc⟩

theorem measure_init_le {t : ℕ} {S : L[X]} (hS : S.degree < ↑(2 * t)) :
    measure (init t S) ≤ 2 * t := by
  unfold measure init
  dsimp only
  split_ifs with h0
  · omega
  · have := (natDegree_lt_iff_degree_lt h0).2 hS
    omega

/-- The final state satisfies the invariant and the stopping condition. -/
theorem final_spec {t : ℕ} {S : L[X]} (hS : S.degree < ↑(2 * t)) :
    Inv t S (loop t (2 * t) (init t S)) ∧ ¬Continue t (loop t (2 * t) (init t S)) :=
  loop_spec _ _ (inv_init hS) (measure_init_le hS)

/-- **Specification of Sugiyama's algorithm.** For a syndrome polynomial of degree `< 2t` with
`t ≥ 1`, the output `(v, r)` solves the key equation `v S ≡ r (mod x^{2t})` with `v ≠ 0`,
`deg v ≤ t` and `deg r < t`. -/
theorem spec {t : ℕ} (ht : 0 < t) {S : L[X]} (hS : S.degree < ↑(2 * t)) :
    X ^ (2 * t) ∣ (sugiyama t S).1 * S - (sugiyama t S).2 ∧ (sugiyama t S).1 ≠ 0 ∧
      (sugiyama t S).1.natDegree ≤ t ∧ (sugiyama t S).2.natDegree < t := by
  obtain ⟨h, hstop⟩ := final_spec hS
  have hsug : sugiyama t S = ((loop t (2 * t) (init t S)).v₁, (loop t (2 * t) (init t S)).r₁) :=
    rfl
  rw [hsug]
  dsimp only
  refine ⟨⟨-(loop t (2 * t) (init t S)).u₁, ?_⟩, h.v₁_ne, ?_, ?_⟩
  · rw [h.eq₁]
    ring
  · have := h.deg_sum
    have := h.le_r₀
    omega
  · unfold Continue at hstop
    by_cases h0 : (loop t (2 * t) (init t S)).r₁ = 0
    · rw [h0, natDegree_zero]
      exact ht
    · push Not at hstop
      exact hstop h0

/-! ### Decoding -/

open KeyEq

variable {ι : Type*} [DecidableEq ι] {T : Finset ι} {X Y : ι → L}

omit [DecidableEq ι] in
theorem degree_syndrome_lt {t : ℕ} : (syndrome T X Y (2 * t)).degree < ↑(2 * t) := by
  unfold syndrome
  refine (degree_sum_le _ _).trans_lt ?_
  rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
  intro j hj
  refine (degree_C_mul_X_pow_le _ _).trans_lt ?_
  exact_mod_cast Finset.mem_range.1 hj

/-- **Correctness of Sugiyama's decoder.** If at most `t ≥ 1` errors occurred, at distinct
nonzero locators and with nonzero values, the algorithm returns a nonzero constant multiple of
the error locator and the error evaluator. -/
theorem sugiyama_eq (hX : ∀ i ∈ T, X i ≠ 0) (hY : ∀ i ∈ T, Y i ≠ 0) (hinj : Set.InjOn X T)
    {t : ℕ} (ht : 0 < t) (hT : #T ≤ t) :
    ∃ c : L, c ≠ 0 ∧ (sugiyama t (syndrome T X Y (2 * t))).1 = C c * locator T X ∧
      (sugiyama t (syndrome T X Y (2 * t))).2 = C c * evaluator T X Y := by
  set S := syndrome T X Y (2 * t)
  obtain ⟨h, -⟩ := final_spec (degree_syndrome_lt (T := T) (X := X) (Y := Y) (t := t))
  obtain ⟨hdvd, -, hv, hr⟩ := spec ht (degree_syndrome_lt (T := T) (X := X) (Y := Y) (t := t))
  set s := loop t (2 * t) (init t S)
  change Polynomial.X ^ (2 * t) ∣ s.v₁ * S - s.r₁ at hdvd
  change s.v₁.natDegree ≤ t at hv
  change s.r₁.natDegree < t at hr
  obtain ⟨g, hg⟩ := locator_dvd hX hY hinj hT hdvd hv hr
  have hmul := locator_mul_eq T X Y hT hdvd hv hr
  have hr₁ : s.r₁ = g * evaluator T X Y := by
    refine mul_left_cancel₀ (locator_ne_zero (T := T) (X := X)) ?_
    rw [hmul, hg]
    ring
  obtain ⟨w, hw⟩ := key_equation T X Y (2 * t)
  have hu : s.u₁ = -(g * w) := by
    have h1 := h.eq₁
    rw [hr₁, hg] at h1
    have h2 : Polynomial.X ^ (2 * t) * (s.u₁ + g * w) = 0 := by
      linear_combination (-1 : L[X]) * h1 - g * hw
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd h3 (pow_ne_zero _ X_ne_zero)
    · linear_combination h3
  have hgu : IsUnit g := by
    refine isUnit_of_dvd_unit ⟨s.u₀ * locator T X + w * s.v₀, ?_⟩ h.det
    rw [hu, hg]
    ring
  obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.1 hgu
  refine ⟨c, hc.ne_zero, ?_, ?_⟩
  · change s.v₁ = _
    rw [hg, mul_comm]
  · exact hr₁

omit [DecidableEq ι] in
/-- The error locations are exactly the inverse roots of the first output. -/
theorem eval_sugiyama_eq_zero_iff (hX : ∀ i ∈ T, X i ≠ 0) (hY : ∀ i ∈ T, Y i ≠ 0)
    (hinj : Set.InjOn X T) {t : ℕ} (ht : 0 < t) (hT : #T ≤ t) {z : L} :
    (sugiyama t (syndrome T X Y (2 * t))).1.eval z = 0 ↔ ∃ i ∈ T, z = (X i)⁻¹ := by
  classical
  obtain ⟨c, hc, h1, -⟩ := sugiyama_eq hX hY hinj ht hT
  rw [h1, eval_mul, eval_C, mul_eq_zero, locator, eval_prod, Finset.prod_eq_zero_iff]
  simp only [hc, false_or, eval_sub, eval_one, eval_mul, eval_C, eval_X, sub_eq_zero]
  refine exists_congr fun i => and_congr_right fun hi => ?_
  constructor
  · intro h
    exact eq_inv_of_mul_eq_one_left (by rw [mul_comm, ← h])
  · rintro rfl
    rw [mul_inv_cancel₀ (hX i hi)]

omit [DecidableEq ι] in
/-- Normalizing the first output by its constant term recovers the error locator. -/
theorem locator_eq (hX : ∀ i ∈ T, X i ≠ 0) (hY : ∀ i ∈ T, Y i ≠ 0) (hinj : Set.InjOn X T)
    {t : ℕ} (ht : 0 < t) (hT : #T ≤ t) :
    locator T X = C ((sugiyama t (syndrome T X Y (2 * t))).1.eval 0)⁻¹ *
      (sugiyama t (syndrome T X Y (2 * t))).1 := by
  classical
  obtain ⟨c, hc, h1, -⟩ := sugiyama_eq hX hY hinj ht hT
  rw [h1, eval_mul, eval_C, eval_zero_locator, mul_one, ← mul_assoc, ← C_mul,
    inv_mul_cancel₀ hc, C_1, one_mul]

/-! ### Decoding a received word -/

section Received

variable {K : Type*} [Field K] [Algebra K L] {n : ℕ} [NeZero n] [DecidableEq K]

/-- The syndrome polynomial `∑_{j < m} y(α^{j+1}) x^j` computed from a received word `y`. -/
noncomputable def recvSyndrome (α : L) (m : ℕ) (y : ZMod n → K) : L[X] :=
  ∑ j ∈ range m, C (aeval (α ^ (j + 1)) (toPoly K y)) * Polynomial.X ^ j

variable {α : L} {g : K[X]} {t : ℕ} {c e : ZMod n → K}

private theorem received_aux (hα : IsPrimitiveRoot α n) :
    (∀ i ∈ univ.filter (fun i => e i ≠ 0), (fun i : ZMod n => α ^ i.val) i ≠ 0) ∧
      (∀ i ∈ univ.filter (fun i => e i ≠ 0), (fun i => algebraMap K L (e i)) i ≠ 0) ∧
      Set.InjOn (fun i : ZMod n => α ^ i.val) (univ.filter (fun i => e i ≠ 0)) := by
  have hα0 : α ≠ 0 := hα.ne_zero (NeZero.ne n)
  exact ⟨fun i _ => pow_ne_zero _ hα0, fun i hi => by simpa using (mem_filter.1 hi).2,
    fun i _ i' _ h => ZMod.val_injective n (hα.pow_inj (ZMod.val_lt i) (ZMod.val_lt i') h)⟩

/-- **Error locations from the received word.** Let `g` vanish at `α, …, α^{2t}`, with `α` a
primitive `n`-th root of unity, and let `y = c + e` with `c ∈ gen g` and at most `t ≥ 1` errors.
The first output of Sugiyama's algorithm on the syndrome polynomial of `y` vanishes exactly at
the inverses `α^{-i}` of the error positions. -/
theorem eval_sugiyama_received_eq_zero_iff (hα : IsPrimitiveRoot α n)
    (hroots : ∀ j < 2 * t, aeval (α ^ (j + 1)) g = 0) (hc : c ∈ gen n g)
    (he : hammingNorm e ≤ t) (ht : 0 < t) {z : L} :
    (sugiyama t (recvSyndrome α (2 * t) (c + e))).1.eval z = 0 ↔
      ∃ i, e i ≠ 0 ∧ z = (α ^ i.val)⁻¹ := by
  obtain ⟨hX, hY, hinj⟩ := received_aux (e := e) (K := K) hα
  rw [recvSyndrome, syndrome_received hα hroots hc e,
    eval_sugiyama_eq_zero_iff hX hY hinj ht he]
  simp

/-- **Error values from the received word (Forney).** In the situation of
`eval_sugiyama_received_eq_zero_iff`, at an error position `i` the formal derivative of the first
output does not vanish at `α^{-i}`, and the error value is `e_i = -r(α^{-i}) / v'(α^{-i})`, where
`(v, r)` is the output of Sugiyama's algorithm. -/
theorem error_value_received (hα : IsPrimitiveRoot α n)
    (hroots : ∀ j < 2 * t, aeval (α ^ (j + 1)) g = 0) (hc : c ∈ gen n g)
    (he : hammingNorm e ≤ t) (ht : 0 < t) {i : ZMod n} (hi : e i ≠ 0) :
    (derivative (sugiyama t (recvSyndrome α (2 * t) (c + e))).1).eval (α ^ i.val)⁻¹ ≠ 0 ∧
      algebraMap K L (e i) =
        -(sugiyama t (recvSyndrome α (2 * t) (c + e))).2.eval (α ^ i.val)⁻¹ /
          (derivative (sugiyama t (recvSyndrome α (2 * t) (c + e))).1).eval (α ^ i.val)⁻¹ := by
  obtain ⟨hX, hY, hinj⟩ := received_aux (e := e) (K := K) hα
  have hiT : i ∈ univ.filter (fun i => e i ≠ 0) := by simpa using hi
  rw [recvSyndrome, syndrome_received hα hroots hc e]
  obtain ⟨c', hc', h1, h2⟩ := sugiyama_eq hX hY hinj ht he
  obtain ⟨hd, hf⟩ := forney (Y := fun i => algebraMap K L (e i)) hX hinj hiT
  rw [h1, h2, derivative_C_mul, eval_mul, eval_mul, eval_C]
  refine ⟨mul_ne_zero hc' hd, ?_⟩
  rw [hf, eq_div_iff (mul_ne_zero hc' hd)]
  ring

open Classical in
/-- The error pattern estimated from a received word: at positions `i` whose inverse locator
`α^{-i}` is a root of the first output `v` of Sugiyama's algorithm, the Forney value
`-r(α^{-i}) / v'(α^{-i})`, and `0` elsewhere. -/
noncomputable def errorEstimate (α : L) (t : ℕ) (y : ZMod n → K) (i : ZMod n) : L :=
  if (sugiyama t (recvSyndrome α (2 * t) y)).1.eval (α ^ i.val)⁻¹ = 0 then
    -(sugiyama t (recvSyndrome α (2 * t) y)).2.eval (α ^ i.val)⁻¹ /
      (derivative (sugiyama t (recvSyndrome α (2 * t) y)).1).eval (α ^ i.val)⁻¹
  else 0

/-- The decoded word: the received word minus the estimated error pattern. -/
noncomputable def decode (α : L) (t : ℕ) (y : ZMod n → K) (i : ZMod n) : L :=
  algebraMap K L (y i) - errorEstimate α t y i

/-- **The error estimate is the error pattern** when at most `t ≥ 1` errors occurred. -/
theorem errorEstimate_eq (hα : IsPrimitiveRoot α n)
    (hroots : ∀ j < 2 * t, aeval (α ^ (j + 1)) g = 0) (hc : c ∈ gen n g)
    (he : hammingNorm e ≤ t) (ht : 0 < t) :
    errorEstimate α t (c + e) = fun i => algebraMap K L (e i) := by
  funext i
  have hiff := fun z => eval_sugiyama_received_eq_zero_iff (z := z) hα hroots hc he ht
  have hα0 : α ≠ 0 := hα.ne_zero (NeZero.ne n)
  unfold errorEstimate
  by_cases hi : e i = 0
  · have hne : (sugiyama t (recvSyndrome α (2 * t) (c + e))).1.eval (α ^ i.val)⁻¹ ≠ 0 := by
      rw [ne_eq, hiff]
      rintro ⟨j, hj, hij⟩
      have h1 : α ^ i.val = α ^ j.val := inv_injective hij
      have h2 : i = j := ZMod.val_injective n (hα.pow_inj (ZMod.val_lt i) (ZMod.val_lt j) h1)
      exact hj (h2 ▸ hi)
    simp only [hne, ↓reduceIte, hi, map_zero]
  · have h0 := (hiff ((α ^ i.val)⁻¹)).2 ⟨i, hi, rfl⟩
    simp only [h0, ↓reduceIte]
    exact (error_value_received hα hroots hc he ht hi).2.symm

/-- **Correctness of the decoder.** For a cyclic code whose generator vanishes at
`α, …, α^{2t}` (`α` a primitive `n`-th root of unity, `t ≥ 1`), the decoder recovers every
codeword from any received word with at most `t` errors. -/
theorem decode_eq (hα : IsPrimitiveRoot α n)
    (hroots : ∀ j < 2 * t, aeval (α ^ (j + 1)) g = 0) (hc : c ∈ gen n g)
    (he : hammingNorm e ≤ t) (ht : 0 < t) :
    decode α t (c + e) = fun i => algebraMap K L (c i) := by
  funext i
  unfold decode
  rw [errorEstimate_eq hα hroots hc he ht, Pi.add_apply, map_add, add_sub_cancel_right]

end Received

end CyclicCode.Sugiyama
