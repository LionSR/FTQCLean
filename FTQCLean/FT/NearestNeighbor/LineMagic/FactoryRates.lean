/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.NearestNeighbor.LineMagic.FactoryFront
import FTQCLean.FT.NearestNeighbor.LineMagic.FactoryStochastic
import FTQCLean.FT.NearestNeighbor.LineMagic.FactoryTries
import FTQCLean.FT.Threshold.Fibonacci.EncodedLevel

/-!
# Distillation from raw states of the rate `5.8 %` under local stochastic noise

Rounds of distillation with repeated attempts are put in front of a circuit with magic slots
(`BS5Fac.FCirc.retry`): a round makes the states `|Y⟩`, or the states `|A⟩`, or both, with at most
`M` attempts each. If the bad raw states are local stochastic with the rate `29/500`, two rounds for
`|Y⟩` and three rounds for `|A⟩` leave bad states of rate at most `1/500`, from where the rounds
that correct one bad input converge (`BS5Fac.magRate_le`).

The recursion for `|A⟩` is `a ↦ (35 a³ + 168 a⁵) / (1 - 15 a)`, the undetected words over the
probability that an attempt is accepted. Its fixed point is at `5.86 %`. For independent bad states
the exact recursion has its fixed point at `14.1 %`; under local stochastic noise of the rate `1/15`
it can happen that no attempt is ever accepted (`BS5Fac.exists_isLocalStochastic_syn`).

## Main definitions

* `BS5Fac.FCirc.retry M F`: one round in front of the slots of `F`, with at most `M k` attempts at
  the states of the kind `k`.
* `BS5Fac.FCirc.Reaches F P p δ`: under local stochastic noise of the rates `p` on the slots, the
  circuit `F` has the outcome distribution `P` except with probability `δ`.
* `BS5Fac.FCirc.purified`: the five rounds.

## Main statements

* `BS5Fac.sum_le_of_setCov`: domination gives a bound of the probability.
* `BS5Fac.FCirc.Reaches.front`: one round.
* `BS5Fac.FCirc.reaches_purified`: from raw states of the rate `29/500`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 13.4 and 14.1; P. Aliferis and J. Preskill, *Fault-tolerant quantum
computation against biased noise*, arXiv:0710.1301, Section V.
-/

open Finset
open scoped ENNReal
open WeightedCover

namespace BS5Fac

/-! ### From domination to probability -/

/-- **An event of a random set under local stochastic noise**: an event dominated with the weight
`v` has probability at most `v`. -/
theorem sum_le_of_setCov {α : Type} [Fintype α] [DecidableEq α] {w : Finset α → ℝ} {p : α → ℝ}
    (h : IsLocalStochastic w p) {E : Finset α → Prop} [DecidablePred E] {v : ℝ} (hv : 0 ≤ v)
    (hE : SetCov (fun a => ENNReal.ofReal (p a)) E (ENNReal.ofReal v)) :
    ∑ Φ with E Φ, w Φ ≤ v := by
  classical
  have h1 := FibonacciScheme.sum_le_of_dom (B := Sites fun a => {B : Finset α | a ∈ B}) h.nonneg id
    (fun W => by
      rw [← ENNReal.ofReal_prod_of_nonneg fun a _ => h.rate_nonneg a]
      refine ENNReal.ofReal_le_ofReal (le_of_eq_of_le ?_ (h.sum_superset_le W))
      exact sum_congr (filter_congr fun Φ _ => Iff.rfl) fun _ _ => rfl) hv hE
  convert h1
  rfl

namespace FCirc

variable {Out : Type} {F : FCirc Out}

/-- **The bad slots of the consumer are local stochastic** when the new slots are: the slot `s` is
bad with the weight of its circuit. -/
theorem isLocalStochastic_fbad {G : F.S → FCirc (Bool × Bool)} {o : ∀ s, (G s).Q}
    {bad rej : ∀ s : F.S, Finset (G s).S → Prop} {p p' : Bool → ℝ} (hp' : ∀ k, 0 ≤ p' k)
    (h : ∀ s, SetCov (slotRates (fun k => ENNReal.ofReal (p k)) (G s))
      (fun B => bad s B ∨ rej s B) (ENNReal.ofReal (p' (F.kind s))))
    {w : Finset (F.FY G ⊕ F.FA G) → ℝ}
    (hw : IsLocalStochastic w fun x => p ((F.front G o).kind x)) :
    IsLocalStochastic (fun Ψ => ∑ Φ with fbad bad rej Φ = Ψ, w Φ) fun s => p' (F.kind s) := by
  classical
  refine isLocalStochastic_image hw _ fun S => ?_
  have e : ∀ s, (fun x => ENNReal.ofReal (p ((F.front G o).kind x))) ∘ F.fslot G s =
      slotRates (fun k => ENNReal.ofReal (p k)) (G s) := fun s => funext fun t => by
    rcases t with t | t <;> rfl
  have h1 := SetCov.forall_mem (p := fun x => ENNReal.ofReal (p ((F.front G o).kind x)))
    (F.fslot G) (fun s => Sum.map_injective.mpr ⟨fun _ _ h => by simpa using h, fun _ _ h => by
      simpa using h⟩) (fun s s' t t' h => by
        rcases t with t | t <;> rcases t' with t' | t'
        · exact (Sigma.mk.inj (Sum.inl_injective h)).1
        · exact absurd h Sum.inl_ne_inr
        · exact absurd h Sum.inr_ne_inl
        · exact (Sigma.mk.inj (Sum.inr_injective h)).1) (fun s => (e s).symm ▸ h s) S
  rw [← ENNReal.ofReal_prod_of_nonneg fun s _ => hp' _] at h1
  refine sum_le_of_setCov hw (prod_nonneg fun s _ => hp' _) (h1.mono (fun B hB s hs => ?_) le_rfl)
  exact (mem_filter.mp (hB hs)).2

/-! ### Circuits that reach an outcome distribution -/

open Classical in
/-- **The circuit has the outcome distribution `P` except with probability `δ`**, when the states
`|Y⟩` and `|A⟩` on its slots are bad with the local stochastic rates `p false` and `p true`. -/
def Reaches [DecidableEq Out] (F : FCirc Out) (P : Out → ℝ) (p : Bool → ℝ) (δ : ℝ) : Prop :=
  F.WF ∧ ∃ 𝔅 : Finset F.S → Prop, F.Tol 𝔅 P ∧
    ∀ w : Finset F.S → ℝ, IsLocalStochastic w (fun s => p (F.kind s)) → ∑ B with ¬ 𝔅 B, w B ≤ δ

theorem Reaches.mono [DecidableEq Out] {P : Out → ℝ} {p p' : Bool → ℝ} {δ : ℝ}
    (h : F.Reaches P p' δ) (hp : ∀ k, p k ≤ p' k) : F.Reaches P p δ :=
  ⟨h.1, h.2.imp fun _ h => ⟨h.1, fun w hw => h.2 w (hw.mono fun _ => hp _)⟩⟩

/-- **The base of the recursion**: a circuit that tolerates no bad slot, behind `5 + r` rounds of
distillation that correct one bad input, for raw states of the rate `1/250`. -/
theorem reaches_rounds [DecidableEq Out] {P : Out → ℝ} (hF : F.WF)
    (hT : F.Tol (fun B => B = ∅) P) (r : ℕ) : (rounds (5 + r) F).Reaches P (fun _ => 1 / 250)
      (Fintype.card F.S * (1 / 450 * (1 / 2) ^ 2 ^ r)) :=
  ⟨WF.rounds (5 + r) hF, _, Tol.rounds (5 + r) hT, fun w hw => by
    have h1 := sum_badR_le (by norm_num) le_rfl r F hw
    convert h1⟩

/-! ### One round -/

/-- **One round**: if the circuits in front of the slots supply states of the rates `p' k` from
states of the rates `p`, the round brings the rates `p` to the rates `p'`. -/
theorem Reaches.front [DecidableEq Out] {P : Out → ℝ} {p p' : Bool → ℝ} {δ : ℝ}
    (h : F.Reaches P p' δ) (G : F.S → FCirc (Bool × Bool)) (o : ∀ s, (G s).Q)
    (hp' : ∀ k, 0 ≤ p' k) (hM : ∀ s, Supplies (fun k => ENNReal.ofReal (p k)) (F.kind s) (G s) (o s)
      (ENNReal.ofReal (p' (F.kind s)))) : (F.front G o).Reaches P p δ := by
  obtain ⟨hW, 𝔅, hT, hw⟩ := h
  choose h1 h2 z bad rej h3 h4 using hM
  refine ⟨hW.front h1 h2, _, hT.front h1 h3, fun (w : Finset (F.FY G ⊕ F.FA G) → ℝ) hl => ?_⟩
  have h5 := hw _ (isLocalStochastic_fbad hp' h4 hl)
  rw [sum_fiberwise_eq_sum_filter] at h5
  have h6 : ∀ [DecidablePred fun B : Finset (F.FY G ⊕ F.FA G) => ¬ 𝔅 (fbad bad rej B)],
      ∑ B with ¬ 𝔅 (fbad bad rej B), w B ≤ δ :=
    le_of_eq_of_le (sum_congr (filter_congr fun Φ _ => by simp) fun _ _ => rfl) h5
  exact @h6 fun _ => @instDecidableNot _ (Classical.propDecidable _)

/-- **The circuit that makes a state of the kind `k`**: at most `M k` attempts, or the slot itself
when `M k` is `none`. -/
def maker (M : Bool → Option ℕ) (k : Bool) : Σ G : FCirc (Bool × Bool), G.Q :=
  match M k, k with
  | none, k => ⟨pass k, ()⟩
  | some n, false => tries yAttempt none n
  | some n, true => tries aAttempt none n

/-- **One round of distillation with repeated attempts** in front of the slots. -/
noncomputable def retry (M : Bool → Option ℕ) (F : FCirc Out) : FCirc Out :=
  F.front (fun s => (maker M (F.kind s)).1) fun s => (maker M (F.kind s)).2

/-! ### The rates -/

/-- The sum over the attempts. -/
theorem sum_attempts_le {r W t : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (hW : 0 ≤ W) {M : ℕ}
    (h : W + r ^ M * (1 - r) ≤ t * (1 - r)) : ∑ i ∈ range M, r ^ i * W + r ^ M ≤ t := by
  have h1 : (∑ i ∈ range M, r ^ i) * (1 - r) = 1 - r ^ M := by
    have := geom_sum_mul r M
    linear_combination -this
  refine le_of_mul_le_mul_right ?_ (sub_pos.mpr hr1)
  rw [← sum_mul, add_mul, mul_right_comm, h1]
  nlinarith [pow_nonneg hr M, mul_nonneg (pow_nonneg hr M) hW]

/-- The sum over the attempts, in the extended nonnegative numbers. -/
theorem sum_attempts_ofReal_le {r W t : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (hW : 0 ≤ W) {M : ℕ}
    (h : W + r ^ M * (1 - r) ≤ t * (1 - r)) :
    ∑ i ∈ range M, ENNReal.ofReal r ^ i * ENNReal.ofReal W + ENNReal.ofReal r ^ M ≤
      ENNReal.ofReal t := by
  refine le_of_eq_of_le ?_ (ENNReal.ofReal_le_ofReal (sum_attempts_le hr hr1 hW h))
  rw [ENNReal.ofReal_add (sum_nonneg fun i _ => by positivity) (by positivity),
    ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity, ENNReal.ofReal_pow hr]
  congr 1
  exact sum_congr rfl fun i _ => by rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hr]

/-- **At most `n` attempts at `|Y⟩`** from states of the rate `y`. -/
theorem supplies_y {n : ℕ} {p : Bool → ℝ} {t : ℝ} (hp : 0 ≤ p false) (hy : 7 * p false < 1)
    (h : 7 * p false ^ 3 + (7 * p false) ^ n * (1 - 7 * p false) ≤ t * (1 - 7 * p false)) :
    Supplies (fun k => ENNReal.ofReal (p k)) false (tries yAttempt none n).1
      (tries yAttempt none n).2 (ENNReal.ofReal t) := by
  refine (supplies_tries_y _ n).mono ?_
  have h7 : 7 * ENNReal.ofReal (p false) = ENNReal.ofReal (7 * p false) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  have hW : 7 * ENNReal.ofReal (p false) ^ 3 = ENNReal.ofReal (7 * p false ^ 3) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_pow hp]
  rw [h7, hW]
  exact sum_attempts_ofReal_le (by positivity) hy (by positivity) h

/-- **At most `n` attempts at `|A⟩`** from states whose two rates have the sum `η`. -/
theorem supplies_a {n : ℕ} {p : Bool → ℝ} {η t : ℝ} (hp : ∀ k, 0 ≤ p k)
    (hη : p false + p true = η) (hy : 15 * η < 1)
    (h : 35 * η ^ 3 + 168 * η ^ 5 + (15 * η) ^ n * (1 - 15 * η) ≤ t * (1 - 15 * η)) :
    Supplies (fun k => ENNReal.ofReal (p k)) true (tries aAttempt none n).1
      (tries aAttempt none n).2 (ENNReal.ofReal t) := by
  have h0 : 0 ≤ η := hη ▸ add_nonneg (hp _) (hp _)
  refine (supplies_tries_a _ (η := ENNReal.ofReal η)
    (by rw [← hη, ENNReal.ofReal_add (hp _) (hp _)]) n).mono ?_
  have h15 : 15 * ENNReal.ofReal η = ENNReal.ofReal (15 * η) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  have hW : 35 * ENNReal.ofReal η ^ 3 + 168 * ENNReal.ofReal η ^ 5 =
      ENNReal.ofReal (35 * η ^ 3 + 168 * η ^ 5) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat,
      ENNReal.ofReal_pow h0, ENNReal.ofReal_pow h0]
  rw [h15, hW]
  exact sum_attempts_ofReal_le (by positivity) hy (by positivity) h

/-- The rates `y` for `|Y⟩` and `a` for `|A⟩`. -/
def rates (y a : ℝ) (k : Bool) : ℝ := if k then a else y

/-- The rounds that make only the states `|Y⟩`, with at most `64` attempts. -/
def onlyY : Bool → Option ℕ := fun k => if k then none else some 64

/-- The rounds that make only the states `|A⟩`, with at most `64` attempts. -/
def onlyA : Bool → Option ℕ := fun k => if k then some 64 else none

/-- **A round for `|Y⟩`** brings the rate `y` to the rate `t`, and keeps the rate `a`. -/
theorem Reaches.onlyY [DecidableEq Out] {P : Out → ℝ} {δ y a t : ℝ} (h : F.Reaches P (rates t a) δ)
    (hy : 0 ≤ y) (ha : 0 ≤ a) (ht : 0 ≤ t) (hy1 : 7 * y < 1)
    (hr : 7 * y ^ 3 + (7 * y) ^ 64 * (1 - 7 * y) ≤ t * (1 - 7 * y)) :
    (F.retry onlyY).Reaches P (rates y a) δ := by
  refine h.front _ _ (fun k => by cases k; exacts [ht, ha]) fun s => ?_
  generalize F.kind s = k
  cases k
  · exact supplies_y (p := rates y a) hy hy1 hr
  · exact supplies_pass _ _

/-- **A round for `|A⟩`** brings the rate `a` to the rate `t`, and keeps the rate `y`. -/
theorem Reaches.onlyA [DecidableEq Out] {P : Out → ℝ} {δ y a t : ℝ} (h : F.Reaches P (rates y t) δ)
    (hy : 0 ≤ y) (ha : 0 ≤ a) (ht : 0 ≤ t) (hy1 : 15 * (y + a) < 1)
    (hr : 35 * (y + a) ^ 3 + 168 * (y + a) ^ 5 + (15 * (y + a)) ^ 64 * (1 - 15 * (y + a)) ≤
      t * (1 - 15 * (y + a))) :
    (F.retry onlyA).Reaches P (rates y a) δ := by
  refine h.front _ _ (fun k => by cases k; exacts [hy, ht]) fun s => ?_
  generalize F.kind s = k
  cases k
  · exact supplies_pass _ _
  · exact supplies_a (p := rates y a) (fun k => by cases k; exacts [hy, ha]) rfl hy1 hr

/-! ### Five rounds -/

/-- **Five rounds of distillation with repeated attempts**, two for `|Y⟩` and then three for
`|A⟩`. -/
noncomputable def purified (F : FCirc Out) : FCirc Out :=
  ((((F.retry FCirc.onlyA).retry FCirc.onlyA).retry FCirc.onlyA).retry FCirc.onlyY).retry
    FCirc.onlyY

/-- **From raw states of the rate `29/500` to states of the rate `1/500`**, for bad states with
adversarial local stochastic noise. -/
theorem Reaches.purified [DecidableEq Out] {P : Out → ℝ} {δ : ℝ}
    (h : F.Reaches P (fun _ => 1 / 250) δ) : F.purified.Reaches P (fun _ => 29 / 500) δ := by
  have h1 : F.Reaches P (rates (1 / 10 ^ 6) (1 / 250)) δ := h.mono fun k => by
    cases k <;> norm_num [rates]
  have h2 := h1.onlyA (a := 3 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have h3 := h2.onlyA (a := 54 / 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have h4 := h3.onlyA (a := 29 / 500) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have h5 := h4.onlyY (y := 1 / 400) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have h6 := h5.onlyY (y := 29 / 500) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  exact h6.mono fun k => by cases k <;> exact le_rfl

/-- **Distillation from raw states of the rate `29/500`.** A well-formed circuit that has the
outcome distribution `P` with exact magic states has it, behind `5 + r` rounds that correct one bad
input and five rounds with repeated attempts, except with probability at most
`|S| / 450 · 2^{-2^r}`, if the bad raw states are local stochastic of rate `29/500`. -/
theorem reaches_purified [DecidableEq Out] {P : Out → ℝ} (hF : F.WF)
    (hT : F.Tol (fun B => B = ∅) P) (r : ℕ) :
    (rounds (5 + r) F).purified.Reaches P (fun _ => 29 / 500)
      (Fintype.card F.S * (1 / 450 * (1 / 2) ^ 2 ^ r)) :=
  (reaches_rounds hF hT r).purified

end FCirc

end BS5Fac
