/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.LocalStochastic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global postselection under local stochastic noise: a no-go and its converse

Aliferis, Gottesman and Preskill (*Accuracy threshold for postselected quantum computation*,
quant-ph/0703264) prove their threshold for independent noise and remark (abstract, Sections
3 and 4.1-4.2) that "a postselected computation is vulnerable to highly adversarial correlated
noise": in their Section 4.1 an adversary acting on independently chosen faulty locations
raises the failure probability conditioned on global acceptance to `ε² / (ε² + (1 - ε) ^ L₀)`,
above `1 / 2` once the circuit has `L₀ ≥ (2 / ε) ln (1 / ε)` locations.

This file makes the statement exact for the local stochastic model of the library
(`IsLocalStochastic`, Gottesman Definition 14.1), and gives the matching converse.

## The model

A run is described by its fault path `Φ : Finset Loc` and two predicates on fault paths:
`accept Φ` (every detector of the run reports no error) and `bad Φ` (the output is wrong). The
predicates are arbitrary; a no-go for deterministic predicates is a no-go for every richer
model, since an adversary may always use the deterministic behaviour.

## Main statements

* `isLocalStochastic_pointMix`: a finite mixture of point masses is local stochastic as soon as
  its superset sums are bounded.
* `globalPostselection_nogo` (**exact no-go**): if some fault path `B` is accepted and bad, and
  every single fault in a set `R` of locations is rejected, then for every `lam ≤ p ^ #B` with
  `lam + (1 - lam) / #R ≤ p` there is a local stochastic law of rate `p` under which the run is
  accepted with probability exactly `lam` and every accepted run is bad: the conditional error
  is `1`.
* `globalPostselection_nogo_of_card` (**K detection gadgets**): with `#B ≥ 2`, `0 < p < 1`, it
  suffices that `p (1 - p) #R ≥ 1`; for `K` gadgets each detecting every single fault, `#R ≥ K`,
  so `K ≥ 1 / (p (1 - p))` gadgets are enough, with no logarithmic factor (compare AGP,
  Section 4.1, `L₀ ≥ (2 / ε) ln (1 / ε)` for conditional error above `1 / 2`).
* `postselection_amplification` (**amplification of any background law**): for every local
  stochastic law `w₂` of rate `p / 2`, the law `lam δ_B + (1 - lam) w₂` with `lam = p ^ #B / 2` is
  local stochastic of rate `p`, and its conditional error given acceptance is at least
  `lam / (lam + a)`, `a` the acceptance probability under `w₂`. With `w₂` independent noise at rate
  `p / 2`, `a` decays exponentially in the number of gadgets.
* `accept_ge_of_safe` (**safe postselection needs non-negligible acceptance**, toward Knill's
  question, quant-ph/0410199): if the conditional error is at most `ε` under every local
  stochastic law of rate `p`, every local stochastic law of rate `p / 2` accepts with
  probability at least `(1 - ε) p ^ #B / (2 ε)`.
* `globalPostselection_upper` (**converse**): if every rejection is witnessed by a fault in `R`
  and every accepted bad run by a member of `𝒮`, then under every local stochastic law the run
  is accepted with probability at least `1 - ∑_{l ∈ R} p l`, and is accepted and bad with
  probability at most `∑_{S ∈ 𝒮} ∏_{l ∈ S} p l`. Global postselection is safe exactly in the
  regime `#R p < 1`, and the no-go above shows the scale `#R ≈ 1 / p` is sharp.
-/

open Finset

namespace FTQCLean.Postselection

variable {Loc : Type*} [Fintype Loc] [DecidableEq Loc]

/-! ### Finite mixtures of point masses -/

/-- The mixture `∑ i, c i δ_{Φ i}` of point masses on fault paths. -/
noncomputable def pointMix {ι : Type*} [Fintype ι] (c : ι → ℝ) (Φ : ι → Finset Loc) :
    Finset Loc → ℝ :=
  fun F => ∑ i, if Φ i = F then c i else 0

theorem sum_filter_pointMix {ι : Type*} [Fintype ι] (c : ι → ℝ) (Φ : ι → Finset Loc)
    (P : Finset Loc → Prop) [DecidablePred P] :
    ∑ F with P F, pointMix c Φ F = ∑ i with P (Φ i), c i := by
  unfold pointMix
  rw [sum_comm, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_filter]
  rw [Finset.sum_eq_single (Φ i)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

/-- A mixture of point masses with nonnegative weights summing to one is local stochastic with
rates `p` as soon as, for every `S`, the weight of the paths containing `S` is at most
`∏ l ∈ S, p l`. -/
theorem isLocalStochastic_pointMix {ι : Type*} [Fintype ι] {c : ι → ℝ} {Φ : ι → Finset Loc}
    {p : Loc → ℝ} (hc : ∀ i, 0 ≤ c i) (hc1 : ∑ i, c i = 1)
    (hS : ∀ S : Finset Loc, ∑ i with S ⊆ Φ i, c i ≤ ∏ l ∈ S, p l) :
    IsLocalStochastic (pointMix c Φ) p where
  nonneg F := sum_nonneg fun i _ => by split_ifs <;> simp [hc i]
  sum_eq_one := by
    have h := sum_filter_pointMix c Φ (fun _ => True)
    simp only [filter_true] at h
    rw [h, hc1]
  sum_superset_le S := (sum_filter_pointMix c Φ (S ⊆ ·)).trans_le (hS S)

/-! ### The no-go -/

/-- The adversarial law of the no-go: the accepted bad path `B` with probability `lam`, and
otherwise one fault at a uniformly random location of `R`. -/
noncomputable def nogoLaw (B R : Finset Loc) (lam : ℝ) : Finset Loc → ℝ :=
  pointMix (ι := Option Loc)
    (fun i => match i with
      | none => lam
      | some l => if l ∈ R then (1 - lam) / #R else 0)
    (fun i => match i with
      | none => B
      | some l => {l})

omit [DecidableEq Loc] in
private theorem sum_option_filter {P : Option Loc → Prop} [DecidablePred P] (f : Option Loc → ℝ) :
    ∑ i with P i, f i = (if P none then f none else 0) + ∑ l with P (some l), f (some l) := by
  rw [sum_filter, Fintype.sum_option, sum_filter]

theorem isLocalStochastic_nogoLaw {B R : Finset Loc} (hR : R.Nonempty) {lam p : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hp1 : p ≤ 1) (hlamB : lam ≤ p ^ #B)
    (hsingle : lam + (1 - lam) / #R ≤ p) :
    IsLocalStochastic (nogoLaw B R lam) (fun _ => p) := by
  have hRpos : (0 : ℝ) < #R := by exact_mod_cast hR.card_pos
  have hq0 : 0 ≤ (1 - lam) / #R := div_nonneg (by linarith) hRpos.le
  have hp0 : 0 ≤ p := le_trans (by linarith) hsingle
  have hRsum : ∑ l, (if l ∈ R then (1 - lam) / #R else 0) = 1 - lam := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
    field_simp
  refine isLocalStochastic_pointMix ?_ ?_ ?_
  · rintro (_ | l)
    · exact hlam0
    · dsimp only
      split_ifs
      · exact hq0
      · exact le_rfl
  · rw [Fintype.sum_option]
    dsimp only
    rw [hRsum]
    ring
  · intro S
    rw [sum_option_filter]
    dsimp only
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp only [empty_subset, ↓reduceIte, prod_empty, filter_true]
      rw [hRsum]
      linarith
    -- the singleton part
    have hsing : ∑ l with S ⊆ ({l} : Finset Loc), (if l ∈ R then (1 - lam) / #R else 0) ≤
        (1 - lam) / #R := by
      obtain ⟨x, hx⟩ := hne
      calc ∑ l with S ⊆ ({l} : Finset Loc), (if l ∈ R then (1 - lam) / #R else 0)
          ≤ ∑ l ∈ ({x} : Finset Loc), (if l ∈ R then (1 - lam) / #R else 0) := by
            refine sum_le_sum_of_subset_of_nonneg ?_ fun l _ _ => by split_ifs <;> simp [hq0]
            intro l hl
            have := (mem_filter.mp hl).2 hx
            simpa [eq_comm] using this
        _ ≤ (1 - lam) / #R := by
            rw [sum_singleton]
            split_ifs <;> simp [hq0]
    have hz (h2 : 1 < #S) :
        ∑ l with S ⊆ ({l} : Finset Loc), (if l ∈ R then (1 - lam) / #R else 0) = 0 := by
      refine sum_eq_zero fun l hl => ?_
      have := card_le_card (mem_filter.mp hl).2
      simp at this
      omega
    rw [prod_const]
    rcases Nat.lt_or_ge 1 #S with h2 | h1
    · rw [hz h2, add_zero]
      split_ifs with hSB
      · exact hlamB.trans (pow_le_pow_of_le_one hp0 hp1 (card_le_card hSB))
      · exact pow_nonneg hp0 _
    · have hS1 : #S = 1 := le_antisymm h1 (card_pos.mpr hne)
      rw [hS1, pow_one]
      split_ifs
      · linarith
      · linarith

/-- **Exact no-go for global postselection under local stochastic noise** (answers the remark
of Aliferis-Gottesman-Preskill, quant-ph/0703264, abstract and Section 4.2, that their proof
"applies to independent stochastic noise but not to strongly-correlated adversarial noise").
Suppose a fault path `B` is accepted with a wrong output, and every single fault at a location
of `R` is rejected. For every `lam ∈ [0, 1]` with `lam ≤ p ^ #B` and `lam + (1 - lam) / #R ≤ p`
the law `nogoLaw B R lam` is local stochastic with rate `p`, the run is accepted with
probability exactly `lam`, and the accepted runs that are not bad have probability `0`: the
error probability conditioned on acceptance is `1`. -/
theorem globalPostselection_nogo (accept bad : Finset Loc → Prop) [DecidablePred accept]
    [DecidablePred bad] {B R : Finset Loc} (hB : accept B ∧ bad B) (hR : R.Nonempty)
    (hrej : ∀ l ∈ R, ¬ accept {l}) {lam p : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hp1 : p ≤ 1) (hlamB : lam ≤ p ^ #B) (hsingle : lam + (1 - lam) / #R ≤ p) :
    IsLocalStochastic (nogoLaw B R lam) (fun _ => p) ∧
      ∑ Φ with accept Φ, nogoLaw B R lam Φ = lam ∧
      ∑ Φ with accept Φ ∧ ¬ bad Φ, nogoLaw B R lam Φ = 0 := by
  refine ⟨isLocalStochastic_nogoLaw hR hlam0 hlam1 hp1 hlamB hsingle, ?_, ?_⟩
  · unfold nogoLaw
    rw [sum_filter_pointMix, sum_option_filter]
    dsimp only
    rw [ite_eq_left hB.1]
    have hz : ∑ l with accept ({l} : Finset Loc), (if l ∈ R then (1 - lam) / #R else 0) = 0 :=
      sum_eq_zero fun l hl => ite_eq_right fun hlR => hrej l hlR (mem_filter.mp hl).2
    rw [hz, add_zero]
  · unfold nogoLaw
    rw [sum_filter_pointMix, sum_option_filter]
    dsimp only
    rw [ite_eq_right (fun h => h.2 hB.2), zero_add]
    exact sum_eq_zero fun l hl => ite_eq_right fun hlR => hrej l hlR (mem_filter.mp hl).2.1

/-- **The no-go for `K` detection gadgets.** If an accepted bad fault path has at least two
faults, `0 < p < 1`, and the set `R` of locations whose single faults are detected has
`p (1 - p) #R ≥ 1` (for `K` gadgets each detecting every single fault, `#R ≥ K`, so
`K ≥ 1 / (p (1 - p))` suffices), then some local stochastic law of rate `p` accepts with
probability `p ^ #B > 0` and every accepted run is bad. -/
theorem globalPostselection_nogo_of_card (accept bad : Finset Loc → Prop) [DecidablePred accept]
    [DecidablePred bad] {B R : Finset Loc} (hB : accept B ∧ bad B) (hB2 : 2 ≤ #B)
    (hrej : ∀ l ∈ R, ¬ accept {l}) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hR : 1 ≤ p * (1 - p) * #R) :
    ∃ w : Finset Loc → ℝ, IsLocalStochastic w (fun _ => p) ∧
      ∑ Φ with accept Φ, w Φ = p ^ #B ∧ ∑ Φ with accept Φ ∧ ¬ bad Φ, w Φ = 0 := by
  have hRpos : (0 : ℝ) < #R := by
    by_contra h
    have : (#R : ℝ) = 0 := le_antisymm (not_lt.mp h) (Nat.cast_nonneg _)
    rw [this, mul_zero] at hR
    linarith
  have hRne : R.Nonempty := card_pos.mp (by exact_mod_cast hRpos)
  have hk : p ^ #B ≤ p ^ 2 := pow_le_pow_of_le_one hp0.le hp1.le hB2
  have hk1 : p ^ #B ≤ 1 := pow_le_one₀ hp0.le hp1.le
  have hdiv : (1 - p ^ #B) / #R ≤ p * (1 - p) := by
    rw [div_le_iff₀ hRpos]
    nlinarith [pow_nonneg hp0.le #B]
  refine ⟨nogoLaw B R (p ^ #B),
    globalPostselection_nogo accept bad hB hRne hrej (pow_nonneg hp0.le _) hk1 hp1.le le_rfl ?_⟩
  nlinarith

/-! ### Amplification of an arbitrary background law -/

/-- A background law `w₂` with a rare burst: the path `B` with probability `lam`, otherwise a
sample of `w₂`. -/
noncomputable def burstLaw (B : Finset Loc) (lam : ℝ) (w₂ : Finset Loc → ℝ) :
    Finset Loc → ℝ :=
  fun Φ => (if Φ = B then lam else 0) + (1 - lam) * w₂ Φ

theorem sum_filter_burstLaw (B : Finset Loc) (lam : ℝ) (w₂ : Finset Loc → ℝ)
    (P : Finset Loc → Prop) [DecidablePred P] :
    ∑ Φ with P Φ, burstLaw B lam w₂ Φ =
      (if P B then lam else 0) + (1 - lam) * ∑ Φ with P Φ, w₂ Φ := by
  unfold burstLaw
  rw [sum_add_distrib, ← mul_sum, sum_ite_eq']
  simp

/-- The burst law built on a local stochastic background law of rate `p / 2`, with burst
probability `p ^ #B / 2`, is local stochastic with rate `p`. -/
theorem isLocalStochastic_burstLaw {w₂ : Finset Loc → ℝ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h₂ : IsLocalStochastic w₂ (fun _ => p / 2)) (B : Finset Loc) :
    IsLocalStochastic (burstLaw B (p ^ #B / 2) w₂) (fun _ => p) := by
  have hl0 : 0 ≤ p ^ #B / 2 := by positivity
  have hl1 : p ^ #B / 2 ≤ 1 / 2 := by
    have := pow_le_one₀ hp0 hp1 (n := #B)
    linarith
  refine ⟨fun Φ => ?_, ?_, fun S => ?_⟩
  · unfold burstLaw
    have := h₂.nonneg Φ
    split_ifs <;> nlinarith
  · have h := sum_filter_burstLaw B (p ^ #B / 2) w₂ (fun _ => True)
    simp only [filter_true, ite_true] at h
    rw [h, h₂.sum_eq_one]
    ring
  · rw [sum_filter_burstLaw, prod_const]
    have hw := h₂.sum_superset_le S
    rw [prod_const] at hw
    have hw' : (1 - p ^ #B / 2) * ∑ Φ with S ⊆ Φ, w₂ Φ ≤ (1 - p ^ #B / 2) * (p / 2) ^ #S :=
      mul_le_mul_of_nonneg_left hw (by linarith)
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp only [empty_subset, ite_true, card_empty, pow_zero] at hw' ⊢
      linarith
    · have hn : 1 ≤ #S := card_pos.mpr hne
      have hhalf : (p / 2) ^ #S ≤ p ^ #S / 2 := by
        rw [div_pow]
        have h2 : (2 : ℝ) ≤ 2 ^ #S := by
          calc (2 : ℝ) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ #S := pow_le_pow_right₀ (by norm_num) hn
        exact div_le_div_of_nonneg_left (pow_nonneg hp0 _) (by norm_num) h2
      have hpos : 0 ≤ p ^ #S := pow_nonneg hp0 _
      split_ifs with hSB
      · have hk : p ^ #B / 2 ≤ p ^ #S / 2 := by
          have := pow_le_pow_of_le_one hp0 hp1 (card_le_card hSB)
          linarith
        nlinarith
      · nlinarith

/-- **Amplification of any background law** (sharpening AGP, quant-ph/0703264, Section 4.1, Eq.
(1), where the background is the fault-free path of independent noise). Let `B` be an accepted
bad fault path and `w₂` any local stochastic law of rate `p / 2`, accepting with probability
`a`. The burst law `burstLaw B lam w₂`, `lam = p ^ #B / 2`, is local stochastic with rate `p`, is
accepted and bad with probability at least `lam`, is accepted and good with probability at
most `a`, and hence `lam * Pr(accept) ≤ (lam + a) * Pr(accept ∧ bad)`: the error probability
conditioned on acceptance is at least `lam / (lam + a)`. -/
theorem postselection_amplification (accept bad : Finset Loc → Prop) [DecidablePred accept]
    [DecidablePred bad] {B : Finset Loc} (hB : accept B ∧ bad B) {w₂ : Finset Loc → ℝ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h₂ : IsLocalStochastic w₂ (fun _ => p / 2)) :
    let lam := p ^ #B / 2
    let w := burstLaw B lam w₂
    let a := ∑ Φ with accept Φ, w₂ Φ
    IsLocalStochastic w (fun _ => p) ∧
      lam ≤ ∑ Φ with accept Φ ∧ bad Φ, w Φ ∧
      ∑ Φ with accept Φ ∧ ¬ bad Φ, w Φ ≤ a ∧
      lam * ∑ Φ with accept Φ, w Φ ≤ (lam + a) * ∑ Φ with accept Φ ∧ bad Φ, w Φ := by
  intro lam w a
  have hl0 : 0 ≤ lam := by positivity
  have hl1 : lam ≤ 1 / 2 := by
    have := pow_le_one₀ hp0 hp1 (n := #B)
    change p ^ #B / 2 ≤ 1 / 2
    linarith
  have hX : lam ≤ ∑ Φ with accept Φ ∧ bad Φ, w Φ := by
    change lam ≤ ∑ Φ with accept Φ ∧ bad Φ, burstLaw B lam w₂ Φ
    rw [sum_filter_burstLaw, ite_eq_left hB]
    have := sum_nonneg fun Φ (_ : Φ ∈ univ.filter fun Φ => accept Φ ∧ bad Φ) => h₂.nonneg Φ
    nlinarith
  have hY : ∑ Φ with accept Φ ∧ ¬ bad Φ, w Φ ≤ a := by
    change ∑ Φ with accept Φ ∧ ¬ bad Φ, burstLaw B lam w₂ Φ ≤ a
    rw [sum_filter_burstLaw, ite_eq_right (fun h => h.2 hB.2), zero_add]
    have hsub : ∑ Φ with accept Φ ∧ ¬ bad Φ, w₂ Φ ≤ a :=
      sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => mem_filter.mpr
        ⟨mem_univ _, (mem_filter.mp hΦ).2.1⟩) fun Φ _ _ => h₂.nonneg Φ
    have h0 : 0 ≤ ∑ Φ with accept Φ ∧ ¬ bad Φ, w₂ Φ := sum_nonneg fun Φ _ => h₂.nonneg Φ
    nlinarith
  have hsplit : ∑ Φ with accept Φ, w Φ =
      ∑ Φ with accept Φ ∧ bad Φ, w Φ + ∑ Φ with accept Φ ∧ ¬ bad Φ, w Φ := by
    rw [← filter_filter, ← filter_filter, sum_filter_add_sum_filter_not]
  have ha : 0 ≤ a := sum_nonneg fun Φ _ => h₂.nonneg Φ
  refine ⟨isLocalStochastic_burstLaw hp0 hp1 h₂ B, hX, hY, ?_⟩
  rw [hsplit]
  nlinarith

/-- **Safe postselection needs non-negligible acceptance** (toward Knill's question,
quant-ph/0410199, Discussion: "Are thresholds for postselected computing strictly higher than
thresholds for scalable standard quantum computing?"). If a postselected run has conditional
error at most `ε` under every local stochastic law of rate `p > 0`, and some accepted bad fault
path `B` exists, then **every** local stochastic law of rate `p / 2` (for instance independent
noise at rate `p / 2`) accepts with probability at least `(1 - ε) p ^ #B / (2 ε)`, stated as
`p ^ #B / 2 * (1 - ε) ≤ ε * Pr(accept)`. Postselection with exponentially small acceptance, as
in the concatenated schemes of Knill and of Aliferis-Gottesman-Preskill, is therefore not
safe under local stochastic noise. -/
theorem accept_ge_of_safe (accept bad : Finset Loc → Prop) [DecidablePred accept]
    [DecidablePred bad] {B : Finset Loc} (hB : accept B ∧ bad B) {p ε : ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1)
    (hsafe : ∀ w : Finset Loc → ℝ, IsLocalStochastic w (fun _ => p) →
      ∑ Φ with accept Φ ∧ bad Φ, w Φ ≤ ε * ∑ Φ with accept Φ, w Φ)
    {w₂ : Finset Loc → ℝ} (h₂ : IsLocalStochastic w₂ (fun _ => p / 2)) :
    p ^ #B / 2 * (1 - ε) ≤ ε * ∑ Φ with accept Φ, w₂ Φ := by
  obtain ⟨hls, hX, -, hamp⟩ := postselection_amplification accept bad hB hp0.le hp1 h₂
  set lam := p ^ #B / 2
  set w := burstLaw B lam w₂
  set a := ∑ Φ with accept Φ, w₂ Φ
  have hlam : 0 < lam := by positivity
  have hS := hsafe w hls
  have hAX : ∑ Φ with accept Φ ∧ bad Φ, w Φ ≤ ∑ Φ with accept Φ, w Φ :=
    sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => mem_filter.mpr
      ⟨mem_univ _, (mem_filter.mp hΦ).2.1⟩) fun Φ _ _ => hls.nonneg Φ
  have hA : 0 < ∑ Φ with accept Φ, w Φ := lt_of_lt_of_le hlam (hX.trans hAX)
  have ha : 0 ≤ a := sum_nonneg fun Φ _ => h₂.nonneg Φ
  have hX0 : 0 ≤ ∑ Φ with accept Φ ∧ bad Φ, w Φ := le_trans hlam.le hX
  have h1 : lam * ∑ Φ with accept Φ, w Φ ≤ (lam + a) * ε * ∑ Φ with accept Φ, w Φ := by
    calc lam * ∑ Φ with accept Φ, w Φ ≤ (lam + a) * ∑ Φ with accept Φ ∧ bad Φ, w Φ := hamp
      _ ≤ (lam + a) * (ε * ∑ Φ with accept Φ, w Φ) :=
          mul_le_mul_of_nonneg_left hS (by linarith)
      _ = (lam + a) * ε * ∑ Φ with accept Φ, w Φ := by ring
  have h2 : lam ≤ (lam + a) * ε := le_of_mul_le_mul_right h1 hA
  linarith

/-! ### The converse: global postselection with cheap rejections is safe while `#R p < 1` -/

/-- **Converse to the no-go.** Under any local stochastic law with rates `p`: if every rejected
fault path has a fault in `R`, the run is accepted with probability at least
`1 - ∑ l ∈ R, p l`; if every accepted bad path contains a member of `𝒮`, it is accepted and bad
with probability at most `∑ S ∈ 𝒮, ∏ l ∈ S, p l`. This is the Bayes-rule estimate of Ng and
Preskill (arXiv:0810.4953, Section on postselection) for many gadgets at once. -/
theorem globalPostselection_upper {w : Finset Loc → ℝ} {p : Loc → ℝ} (h : IsLocalStochastic w p)
    (accept bad : Finset Loc → Prop) [DecidablePred accept] [DecidablePred bad]
    (R : Finset Loc) (𝒮 : Finset (Finset Loc))
    (hrej : ∀ Φ, ¬ accept Φ → ∃ l ∈ R, l ∈ Φ)
    (hbad : ∀ Φ, accept Φ → bad Φ → ∃ S ∈ 𝒮, S ⊆ Φ) :
    1 - ∑ l ∈ R, p l ≤ ∑ Φ with accept Φ, w Φ ∧
      ∑ Φ with accept Φ ∧ bad Φ, w Φ ≤ ∑ S ∈ 𝒮, ∏ l ∈ S, p l := by
  constructor
  · have hr := h.sum_le_sum_of_exists_subset (fun Φ => ¬ accept Φ) (R.image fun l => {l})
      (fun Φ hΦ => by
        obtain ⟨l, hl, hlΦ⟩ := hrej Φ hΦ
        exact ⟨{l}, mem_image_of_mem _ hl, singleton_subset_iff.mpr hlΦ⟩)
    rw [sum_image (fun _ _ _ _ hxy => singleton_injective hxy)] at hr
    simp only [prod_singleton] at hr
    have hs := sum_filter_add_sum_filter_not univ accept w
    rw [h.sum_eq_one] at hs
    linarith
  · exact h.sum_le_sum_of_exists_subset _ 𝒮 fun Φ hΦ => hbad Φ hΦ.1 hΦ.2

end FTQCLean.Postselection
