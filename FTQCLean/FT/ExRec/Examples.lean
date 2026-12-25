/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.MalignantRefined
import FTQCLean.Codes.Quantum.Small

/-!
# Examples and non-examples of Chapter 14

This file formalizes the examples with which Gottesman motivates the definitions of Chapter 14.

* **Section 14.1.2, the global-`X` non-example** (p. 247): an error model in which all `N`
  locations fail together with probability `δ` is adversarial local stochastic with rate `p`
  exactly when `δ ≤ p ^ N` (`globalWeight_isLocalStochastic_iff`); for every rate `p < 1` it fails
  to be one once the computer is large enough (`not_isLocalStochastic_globalWeight`), so the
  threshold theorem says nothing about it.
* **Figure 14.5** (p. 254): with overlapping (untruncated) exRecs, `m (t + 1)` faults can make
  `2 m` exRecs bad (`StripExRec.exists_many_bad_untruncated`), while Procedure 14.1 (truncation)
  never marks more than `#Φ / (t + 1)` exRecs bad (`StripExRec.card_bad_mul_le`).
* **Section 14.6.3** (p. 268): badness of adjacent exRecs is anticorrelated under Procedure 14.1:
  faults in the EC shared by two exRecs make the later one bad and the earlier one good
  (`StripExRec.anticorrelated`), and two adjacent bad exRecs need `2 (t + 1)` faults
  (`StripExRec.card_le_of_mem_bad_of_mem_bad`), although `t + 1` faults make both untruncated
  exRecs bad.
* **Figure 14.6** (pp. 254–255): a bad Steane wait exRec of the 7-qubit code whose logical error
  depends on the error entering it: with the same faults (`Y₁` in the bit-flip step of the leading
  EC, `Z₃` in the wait) and two incoming errors `X₂`, `Z₅` that both decode to the same logical
  state, the ideal decoder after the exRec gives the logical `Y` in one case and `Z` in the other
  (`SteaneFrame.fig_14_6`).
* **Eq. (14.15) fails for the Steane code**: the frame `X₁ Z₂` is not within one error of the
  normalizer (`SteaneFrame.not_passesFilter_far`), so the twisted EC gadget of
  `FTQCLean.FT.ExRec.MalignantRefined` gives a protocol for the 7-qubit code with every gadget
  property of Definitions 10.13–10.18 for which eq. (14.15) fails
  (`SteaneFrame.not_hasIdealFaultFreeEC`).
* **A random ideal outcome** (`SteaneFrame.not_isDeterministic_plus`,
  `SteaneFrame.plus_statDist_out_le`): preparing the logical `|+⟩` of the 7-qubit code and
  measuring `Z̄` has no deterministic ideal outcome, and the level reduction for full outcome
  distributions of `FTQCLean.FT.ExRec.OutcomeDistribution` applies to it.

## The Steane frame model

The 7-qubit code is `Steane713.code` with the parity checks of Table 5.1 (and eq. (4.6)), in the
qubit order of the book (qubit `q` of the book is the index `q - 1`). A Steane EC step corrects
the phase errors from the syndrome of the `z` part of the frame and then the bit flips from the
syndrome of the `x` part, each with the single-error decoder `Hamming743.decoder`. The faulty
leading EC of Figure 14.6 has a fault on the first data qubit in its bit-flip step, which leaves
`Y₁`: the `X₁` part enters the bit-flip syndrome, the `Z₁` part is left on the data (this is the
order of the two steps that the book's computation of the example uses).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 14.1.2, eq. (14.15), Section 14.4.1 (Figures 14.5 and 14.6),
Procedure 14.1, Section 14.6.3, Table 5.1.
-/

open Finset

/-! ### Section 14.1.2: global errors are not local stochastic -/

namespace GlobalNoise

variable {N : ℕ}

/-- The global-`X` error model on `N` locations: with probability `δ` every location is faulty,
otherwise none is. -/
noncomputable def globalWeight (δ : ℝ) (Φ : Finset (Fin N)) : ℝ :=
  if Φ = univ then δ else if Φ = ∅ then 1 - δ else 0

/-- **The global-`X` error model is local stochastic with rate `p` exactly when `δ ≤ p ^ N`**
(Gottesman, Section 14.1.2, p. 247), for `N ≥ 1` locations, `0 ≤ δ ≤ 1` and `0 ≤ p ≤ 1`. -/
theorem globalWeight_isLocalStochastic_iff (hN : 0 < N) {δ p : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsLocalStochastic (globalWeight (N := N) δ) (fun _ => p) ↔ δ ≤ p ^ N := by
  have hne : (univ : Finset (Fin N)) ≠ ∅ := by
    rw [ne_empty_iff_nonempty]
    exact univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩
  have hsum : ∀ S : Finset (Fin N), S.Nonempty →
      ∑ Φ with S ⊆ Φ, globalWeight δ Φ = δ := by
    intro S hS
    rw [sum_filter]
    rw [sum_eq_single univ]
    · simp [globalWeight, subset_univ]
    · intro Φ _ hΦ
      by_cases hS' : S ⊆ Φ
      · have hΦ0 : Φ ≠ ∅ := fun h => by
          rw [h, subset_empty] at hS'
          exact hS.ne_empty hS'
        simp [globalWeight, hΦ, hΦ0]
      · simp [hS']
    · simp
  have htot : ∑ Φ, globalWeight (N := N) δ Φ = 1 := by
    rw [Finset.sum_eq_add (univ : Finset (Fin N)) ∅ hne
      (fun c _ hc => by simp [globalWeight, hc.1, hc.2]) (by simp) (by simp)]
    simp only [globalWeight, ite_true, hne.symm, ite_false]
    ring
  constructor
  · intro h
    have := h.sum_superset_le univ
    rw [hsum univ (univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩), prod_const, card_univ,
      Fintype.card_fin] at this
    exact this
  · intro h
    refine ⟨fun Φ => ?_, htot, fun S => ?_⟩
    · unfold globalWeight
      split_ifs <;> linarith
    · rcases S.eq_empty_or_nonempty with rfl | hS
      · rw [filter_true_of_mem (fun Φ _ => empty_subset Φ), htot, prod_empty]
      · rw [hsum S hS, prod_const]
        exact h.trans (pow_le_pow_of_le_one hp0 hp1 (card_le_univ S |>.trans_eq
          (Fintype.card_fin N)))

/-- **The global-`X` model is not usefully local stochastic** (Gottesman, Section 14.1.2): for
every rate `p < 1` and every `δ > 0`, it is not local stochastic with rate `p` on any computer
with enough locations. The rate needed, `δ ^ (1 / N)`, tends to `1`. -/
theorem not_isLocalStochastic_globalWeight {δ p : ℝ} (hδ : 0 < δ) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ¬ IsLocalStochastic (globalWeight (N := N) δ) (fun _ => p) := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ hp1
  refine ⟨k, fun N hN h => ?_⟩
  have := h.sum_superset_le univ
  have hsum : ∑ Φ with (univ : Finset (Fin N)) ⊆ Φ, globalWeight δ Φ = δ := by
    rw [sum_filter, sum_eq_single univ]
    · simp [globalWeight]
    · intro Φ _ hΦ
      simp [univ_subset_iff, hΦ]
    · simp
  rw [hsum, prod_const, card_univ, Fintype.card_fin] at this
  have := this.trans (pow_le_pow_of_le_one hp0 hp1.le hN)
  linarith

end GlobalNoise

/-! ### Figure 14.5 and Section 14.6.3: overlapping exRecs and truncation -/

namespace StripExRec

variable {n : ℕ} {Le Lp Lm : Type*} {Lg : Fin n → Type*}

/-- **Procedure 14.1 separates the bad exRecs** (Section 14.4.1): each bad exRec contains `t + 1`
faults of the fault path of its own, so at most `#Φ / (t + 1)` exRecs are bad. -/
theorem card_bad_mul_le {t : ℕ} (Φ : Finset (Site n Le Lp Lm Lg)) :
    (bad t Φ).card * (t + 1) ≤ Φ.card := by
  classical
  calc (bad t Φ).card * (t + 1) = ∑ _j ∈ bad t Φ, (t + 1) := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ j ∈ bad t Φ, (faultsIn Φ j (cutOf t Φ j)).card :=
        sum_le_sum fun j hj => mem_bad_iff.mp hj
    _ = ((bad t Φ).biUnion fun j => faultsIn Φ j (cutOf t Φ j)).card := by
        rw [card_biUnion]
        intro j hj j' hj' hne
        exact disjoint_faultsIn_of_mem_bad hj hj' hne
    _ ≤ Φ.card := card_le_card (biUnion_subset.mpr fun j _ => faultsIn_subset _ _ _)

/-- Two adjacent bad exRecs need `2 (t + 1)` faults (Section 14.6.3). -/
theorem card_le_of_mem_bad_of_mem_bad {t : ℕ} {Φ : Finset (Site n Le Lp Lm Lg)} {j j' : Fin (n + 2)}
    (hj : j ∈ bad t Φ) (hj' : j' ∈ bad t Φ) (hne : j ≠ j') : 2 * (t + 1) ≤ Φ.card := by
  have h := card_bad_mul_le (t := t) Φ
  have h2 : 2 ≤ (bad t Φ).card := by
    have := card_le_card (insert_subset hj (singleton_subset_iff.mpr hj'))
    rwa [card_pair hne] at this
  nlinarith

open scoped Classical in
/-- The fault path of Figure 14.5: the `t + 1` locations `A` of the EC gadget on each of the links
`0, 2, …, 2 (m - 1)`. -/
noncomputable def fig145Path (A : Finset Le) (m : ℕ) (hm : 2 * m ≤ n + 1) :
    Finset (Site n Le Lp Lm Lg) :=
  (univ : Finset (Fin m)).biUnion fun l =>
    A.map (ecEmb (Lp := Lp) (Lm := Lm) (Lg := Lg) ⟨2 * l.val, by omega⟩)

/-- **Figure 14.5** (Gottesman, Section 14.4.1, p. 254): `m (t + 1)` faults, `t + 1` in each of the
ECs on the links `0, 2, …, 2 (m - 1)`, make `2 m` untruncated exRecs bad (each such EC is the
trailing EC of one exRec and the leading EC of the next), while Procedure 14.1 marks at most `m`
exRecs bad. Replacing every bad untruncated exRec by a faulty location would turn `r (t + 1) / 2`
faults into `r` faulty locations, the scaling `O(p ^ (r (t + 1) / 2))` of the book. -/
theorem exists_many_bad_untruncated {t : ℕ} (A : Finset Le) (hA : A.card = t + 1)
    (m : ℕ) (hm : 2 * m ≤ n + 1) :
    ∃ Φ : Finset (Site n Le Lp Lm Lg), Φ.card = m * (t + 1) ∧
      2 * m ≤ (univ.filter fun j : Fin (n + 2) => t + 1 ≤ (faultsIn Φ j false).card).card ∧
      (bad t Φ).card ≤ m := by
  classical
  set Φ := fig145Path (Lp := Lp) (Lm := Lm) (Lg := Lg) A m hm with hΦ
  have hcard : Φ.card = m * (t + 1) := by
    rw [hΦ, fig145Path, card_biUnion]
    · simp [hA]
    · intro l _ l' _ hne
      refine disjoint_left.mpr fun x hx hx' => ?_
      obtain ⟨a, -, rfl⟩ := mem_map.mp hx
      obtain ⟨a', -, he⟩ := mem_map.mp hx'
      have := (Prod.ext_iff.mp (Sum.inl_injective he)).1
      simp only [Fin.mk.injEq] at this
      exact hne (Fin.ext (by omega))
  refine ⟨Φ, hcard, ?_, ?_⟩
  · have hsub : (univ.filter fun j : Fin (n + 2) => j.val < 2 * m) ⊆
        univ.filter fun j : Fin (n + 2) => t + 1 ≤ (faultsIn Φ j false).card := by
      intro j hj
      have hj2 : j.val < 2 * m := (mem_filter.mp hj).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have hl : j.val / 2 < m := by omega
      have hsub' : A.map (ecEmb (Lp := Lp) (Lm := Lm) (Lg := Lg) ⟨2 * (j.val / 2), by omega⟩) ⊆
          faultsIn Φ j false := by
        intro x hx
        refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨⟨j.val / 2, hl⟩, mem_univ _, hx⟩, ?_⟩
        obtain ⟨a, -, rfl⟩ := mem_map.mp hx
        change inExRec j false (Site.ec _ a) = true
        rw [inExRec_ec]
        by_cases hpar : j.val % 2 = 0
        · exact Or.inr ⟨by simp only; omega, rfl⟩
        · exact Or.inl (by simp only; omega)
      have := card_le_card hsub'
      rwa [card_map, hA] at this
    refine le_trans ?_ (card_le_card hsub)
    have hle : 2 * m ≤ n + 2 := by omega
    have himg : (univ : Finset (Fin (2 * m))).map (Fin.castLEEmb hle) ⊆
        univ.filter fun j : Fin (n + 2) => j.val < 2 * m := by
      intro j hj
      obtain ⟨y, -, rfl⟩ := mem_map.mp hj
      exact mem_filter.mpr ⟨mem_univ _, by simp⟩
    have := card_le_card himg
    rwa [card_map, card_univ, Fintype.card_fin] at this
  · have h := card_bad_mul_le (t := t) Φ
    rw [hcard] at h
    exact Nat.le_of_mul_le_mul_right h (Nat.succ_pos t)

/-- **Section 14.6.3, anticorrelation of bad exRecs** (Gottesman, p. 268): with `t + 1` faults in
the EC between the exRecs of `k` and `k + 1` (and no other fault), the untruncated exRecs of both
contain `t + 1` faults, but Procedure 14.1 marks only `k + 1` bad: the exRec of `k` is truncated
and good. Badness of adjacent exRecs is not independent. -/
theorem anticorrelated {t : ℕ} (A : Finset Le) (hA : A.card = t + 1)
    (k : Fin (n + 1)) :
    let Φ : Finset (Site n Le Lp Lm Lg) := A.map (ecEmb k)
    t + 1 ≤ (faultsIn Φ k.castSucc false).card ∧ t + 1 ≤ (faultsIn Φ k.succ false).card ∧
      k.succ ∈ bad t Φ ∧ k.castSucc ∉ bad t Φ := by
  classical
  intro Φ
  have hall : ∀ j : Fin (n + 2), (j.val = k.val ∨ j.val = k.val + 1) → faultsIn Φ j false = Φ := by
    intro j hj
    refine filter_true_of_mem fun x hx => ?_
    obtain ⟨a, -, rfl⟩ := mem_map.mp hx
    change inExRec j false (Site.ec k a) = true
    rw [inExRec_ec]
    rcases hj with h | h
    · exact Or.inr ⟨h, rfl⟩
    · exact Or.inl h
  have hΦ : Φ.card = t + 1 := by simp [Φ, hA]
  -- the exRec of `k + 1` is bad
  have hsucc : k.succ ∈ bad t Φ := by
    rw [mem_bad_iff]
    have hsub : Φ ⊆ faultsIn Φ k.succ (cutOf t Φ k.succ) := by
      intro x hx
      refine mem_filter.mpr ⟨hx, ?_⟩
      obtain ⟨a, -, rfl⟩ := mem_map.mp hx
      change inExRec k.succ _ (Site.ec k a) = true
      rw [inExRec_ec]
      exact Or.inl (by simp)
    exact hΦ ▸ card_le_card hsub
  refine ⟨by rw [hall _ (Or.inl rfl), hΦ], by rw [hall _ (Or.inr (by simp)), hΦ], hsucc, ?_⟩
  -- so the exRec of `k` is truncated and has no fault
  intro hk
  have hcut : cutOf t Φ k.castSucc = true := by
    rw [cutOf_eq_true_iff (j := k.castSucc) (by simp only [Fin.val_castSucc]; omega)]
    convert hsucc using 1
    exact Fin.ext (by simp)
  have hempty : faultsIn Φ k.castSucc (cutOf t Φ k.castSucc) = ∅ := by
    refine filter_false_of_mem fun x hx => ?_
    obtain ⟨a, -, rfl⟩ := mem_map.mp hx
    rw [hcut]
    change ¬ inExRec k.castSucc true (Site.ec k a) = true
    rw [inExRec_ec]
    simp
  have := mem_bad_iff.mp hk
  rw [hempty, card_empty] at this
  omega

end StripExRec

/-! ### Figure 14.6 and eq. (14.15) for the 7-qubit code -/

namespace PauliFrame

namespace SteaneFrame

open Matrix Hamming743

/-- Congruence modulo `V` is transitive. -/
theorem add_mem_trans {a b c : Symp (Fin 7) F2} {W : Submodule F2 (Symp (Fin 7) F2)}
    (h₁ : a + b ∈ W) (h₂ : b + c ∈ W) : a + c ∈ W := by
  have := W.add_mem h₁ h₂
  rwa [show a + b + (b + c) = a + c by f2_abel] at this

/-- The stabilizer space of the 7-qubit code (Table 5.1). -/
abbrev V : Submodule F2 (Symp (Fin 7) F2) :=
  Steane713.code.hat

theorem mem_V {v : Symp (Fin 7) F2} :
    v ∈ V ↔ Symp.x v ∈ LinearCode.ofGenerator checkMatrix ∧
      Symp.z v ∈ LinearCode.ofGenerator checkMatrix := by
  change v ∈ Steane713.css.toStabCode.hat ↔ _
  rw [CSSCode.mem_hat_toStabCode, ← dual_code]
  rfl

theorem mem_dual_V {v : Symp (Fin 7) F2} :
    v ∈ Symp.dual V ↔ checkMatrix *ᵥ Symp.x v = 0 ∧ checkMatrix *ᵥ Symp.z v = 0 := by
  change v ∈ Symp.dual Steane713.css.toStabCode.hat ↔ _
  rw [CSSCode.mem_dual_hat_toStabCode]
  change Symp.x v ∈ code.dual.dual ∧ Symp.z v ∈ code.dual.dual ↔ _
  rw [LinearCode.dual_dual, Hamming743.code, LinearCode.mem_ofCheck, LinearCode.mem_ofCheck]

theorem iso : V ≤ Symp.dual V :=
  Steane713.code.hat_le_dual

theorem dist : DistGE V (2 * 1 + 1) :=
  StabCode.distGE_iff_frame.1 Steane713.distGE_code

/-- The phase-error correction step of a fault-free Steane EC: the single-error decoder applied
to the syndrome of the `z` part. -/
def corrZ (v : Symp (Fin 7) F2) : Symp (Fin 7) F2 :=
  v + Symp.mk 0 (decoder (checkMatrix *ᵥ Symp.z v))

/-- The bit-flip correction step of a fault-free Steane EC. -/
def corrX (v : Symp (Fin 7) F2) : Symp (Fin 7) F2 :=
  v + Symp.mk (decoder (checkMatrix *ᵥ Symp.x v)) 0

/-- A fault-free Steane EC: phase-error correction, then bit-flip correction. -/
def steaneEC (v : Symp (Fin 7) F2) : Symp (Fin 7) F2 :=
  corrX (corrZ v)

/-- The single-qubit frames of the example. -/
def xAt (i : Fin 7) : Symp (Fin 7) F2 := Symp.mk (Pi.single i 1) 0

/-- A phase error on the qubit `i`. -/
def zAt (i : Fin 7) : Symp (Fin 7) F2 := Symp.mk 0 (Pi.single i 1)

/-- The leading EC of Figure 14.6 with its fault: a `Y` error on the first data qubit in the
bit-flip step, whose `X` part enters the bit-flip syndrome and whose `Z` part stays on the data. -/
def faultyLeadEC (v : Symp (Fin 7) F2) : Symp (Fin 7) F2 :=
  corrX (corrZ v + xAt 0) + zAt 0

/-- The Steane wait exRec of Figure 14.6: the faulty leading EC, the transversal wait with a fault
`Z₃`, and a fault-free trailing EC. -/
def waitExRec (e : Symp (Fin 7) F2) : Symp (Fin 7) F2 :=
  steaneEC (faultyLeadEC e + zAt 2)

/-- The logical `X̄ = X^{⊗7}`. -/
def xBar : Symp (Fin 7) F2 := Symp.mk 1 0

/-- The logical `Z̄ = Z^{⊗7}`. -/
def zBar : Symp (Fin 7) F2 := Symp.mk 0 1

/-- The case `E = X₂` of Figure 14.6: the frame after the exRec is `X₁ X₂ X₇ Z₁ Z₃ Z₆`. -/
theorem waitExRec_x :
    waitExRec (xAt 1) = Symp.mk ![1, 1, 0, 0, 0, 0, 1] ![1, 0, 1, 0, 0, 1, 0] := by
  decide

/-- The case `E = Z₅` of Figure 14.6: the frame after the exRec is `Z₁ Z₃ Z₆`. -/
theorem waitExRec_z : waitExRec (zAt 4) = Symp.mk 0 ![1, 0, 1, 0, 0, 1, 0] := by
  decide

/-- **Figure 14.6** (Gottesman, Section 14.4.1, pp. 254–255): the logical error of a bad exRec
depends on the error entering it. The incoming errors `X₂` and `Z₅` are single-qubit errors, both
decoded to the same logical state; the faults inside the wait exRec are the same; yet the ideal
decoder after the exRec gives the logical `Y = X̄ Z̄` for `E = X₂` and the logical `Z̄` for
`E = Z₅`, which differ by the nontrivial logical `X̄`. No noisy logical wait location determined
by the decoded input and the faults inside the exRec simulates both. -/
theorem fig_14_6 :
    vDec V (xAt 1) ∈ V ∧ vDec V (zAt 4) ∈ V ∧
      vDec V (waitExRec (xAt 1)) + (xBar + zBar) ∈ V ∧
      vDec V (waitExRec (zAt 4)) + zBar ∈ V ∧
      vDec V (waitExRec (xAt 1)) + vDec V (waitExRec (zAt 4)) ∉ V := by
  have hD : DecoderSpec (Subtype.val : V → Symp (Fin 7) F2)
      (minWeightSympDecoder Subtype.val) V 1 :=
    ⟨iso, span_range_subtype_val V, dist, isSympDecoder_minWeightSympDecoder _ 1⟩
  have hdec : ∀ e : Symp (Fin 7) F2, Symp.weight e ≤ 1 → vDec V e ∈ V := fun e he => by
    have := hD.idealDec_add_mem le_rfl (Symp.dual V).zero_mem
      (⟨e, he, by rw [f2_add_self, add_zero]; exact V.zero_mem⟩ : Decodes V 1 e 0)
    rwa [add_zero] at this
  have hwx : Symp.weight (xAt 1) ≤ 1 := by decide
  have hwz : Symp.weight (zAt 4) ≤ 1 := by decide
  have ha : waitExRec (xAt 1) ∈ Symp.dual V := by
    rw [waitExRec_x, mem_dual_V]
    decide
  have hb : waitExRec (zAt 4) ∈ Symp.dual V := by
    rw [waitExRec_z, mem_dual_V]
    decide
  have hva := vDec_add_self_mem dist ha
  have hvb := vDec_add_self_mem dist hb
  have hY : waitExRec (xAt 1) + (xBar + zBar) ∈ V := by
    rw [waitExRec_x, mem_V, LinearCode.mem_ofGenerator, LinearCode.mem_ofGenerator]
    exact ⟨⟨![1, 1, 0], by decide⟩, ⟨![1, 0, 1], by decide⟩⟩
  have hZ : waitExRec (zAt 4) + zBar ∈ V := by
    rw [waitExRec_z, mem_V, LinearCode.mem_ofGenerator, LinearCode.mem_ofGenerator]
    exact ⟨⟨0, by decide⟩, ⟨![1, 0, 1], by decide⟩⟩
  have hX : waitExRec (xAt 1) + waitExRec (zAt 4) ∉ V := by
    rw [waitExRec_x, waitExRec_z, mem_V, LinearCode.mem_ofGenerator]
    rintro ⟨⟨c, hc⟩, -⟩
    revert c
    decide
  refine ⟨hdec _ hwx, hdec _ hwz, add_mem_trans hva hY,
    add_mem_trans hvb hZ, fun h => hX ?_⟩
  have := V.add_mem (V.add_mem hva hvb) h
  rwa [show vDec V (waitExRec (xAt 1)) + waitExRec (xAt 1) +
      (vDec V (waitExRec (zAt 4)) + waitExRec (zAt 4)) +
      (vDec V (waitExRec (xAt 1)) + vDec V (waitExRec (zAt 4))) =
      waitExRec (xAt 1) + waitExRec (zAt 4) by f2_abel] at this

/-! #### Eq. (14.15) fails for the 7-qubit code -/

theorem xBar_mem_dual : xBar ∈ Symp.dual V := by
  rw [mem_dual_V]
  decide

theorem xBar_notMem : xBar ∉ V := by
  rw [mem_V, LinearCode.mem_ofGenerator]
  rintro ⟨⟨c, hc⟩, -⟩
  revert c
  decide

theorem zBar_mem_dual : zBar ∈ Symp.dual V := by
  rw [mem_dual_V]
  decide

/-- **A frame two errors away from the 7-qubit code**: `X₁ Z₂` is not within one error of the
normalizer (the code is not perfect for errors of both types), so eq. (14.15) is not implied by
ECCP for it. -/
theorem not_passesFilter_far : ¬ PassesFilter V 1 (Symp.mk (Pi.single 0 1) (Pi.single 1 1)) := by
  rintro ⟨f, hf, hmem⟩
  rw [mem_dual_V] at hmem
  obtain ⟨i, hi⟩ : ∃ i : Fin 7, ∀ j, j ≠ i → f (Sum.inl j) = 0 ∧ f (Sum.inr j) = 0 := by
    rcases (Symp.support f).eq_empty_or_nonempty with h | ⟨i, hi⟩
    · exact ⟨0, fun j _ => x_z_eq_zero_of_notMem (by simp [h])⟩
    · exact ⟨i, fun j hj => x_z_eq_zero_of_notMem fun hjs => hj (card_le_one.mp hf j hjs i hi)⟩
  have hx : Symp.x f = Pi.single i (f (Sum.inl i)) := by
    funext j
    by_cases hj : j = i
    · subst hj
      rw [Pi.single_eq_same]
      rfl
    · rw [Pi.single_eq_of_ne hj]
      exact (hi j hj).1
  have hz : Symp.z f = Pi.single i (f (Sum.inr i)) := by
    funext j
    by_cases hj : j = i
    · subst hj
      rw [Pi.single_eq_same]
      rfl
    · rw [Pi.single_eq_of_ne hj]
      exact (hi j hj).2
  have key : ∀ (i : Fin 7) (a b : F2),
      ¬ (checkMatrix *ᵥ (Pi.single 0 1 + Pi.single i a) = 0 ∧
        checkMatrix *ᵥ (Pi.single 1 1 + Pi.single i b) = 0) := by
    decide
  apply key i (f (Sum.inl i)) (f (Sum.inr i))
  rw [← hx, ← hz]
  simpa only [map_add, Symp.x_mk, Symp.z_mk] using hmem

/-- **Eq. (14.15) is not a consequence of the gadget properties, for the 7-qubit code**: the
protocol `twistedProtocol` for the 7-qubit code (`t = 1`, twist `X̄`) has EC, preparation, gate and
measurement gadgets with ECRP, ECCP, PPP, PCP, GPP, GCP and MCP, and violates eq. (14.15). -/
theorem not_hasIdealFaultFreeEC {Gt : Type} (act : Gt → (Symp (Fin 7) F2 →+ Symp (Fin 7) F2))
    (hact : ∀ g, IsFrameAction V (act g)) {P : Symp (Fin 7) F2} (hP : P ∈ Symp.dual V) :
    ¬ (twistedProtocol iso dist xBar_mem_dual act hact hP).HasIdealFaultFreeEC :=
  not_hasIdealFaultFreeEC_twistedProtocol iso dist xBar_mem_dual xBar_notMem act hact hP
    ⟨_, not_passesFilter_far⟩

/-! #### A random ideal outcome: `|+⟩` measured in the `Z̄` basis -/

/-- The stabilizer space of the logical `|+⟩` of the 7-qubit code. -/
def plusTarget : Submodule F2 (Symp (Fin 7) F2) :=
  V ⊔ Submodule.span F2 {xBar}

theorem plusTarget_le_dual : plusTarget ≤ Symp.dual V :=
  sup_le iso (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr xBar_mem_dual))

/-- The ideal multi-block protocol of the 7-qubit code preparing `|+⟩` and measuring `Z̄`, with no
gates. -/
noncomputable def plusProtocol :
    MBProtocol (Fin 7) V 1 Empty Empty (Fin 7) (Fin 7) (Fin (2 * 1 + 1)) (fun _ => Fin 7)
      (fun _ => Fin 7 ⊕ Fin 7) :=
  idealMBProtocolOn iso dist plusTarget le_sup_left plusTarget_le_dual Empty.elim
    (fun g => g.elim) Empty.elim (fun g => g.elim) zBar_mem_dual

/-- The circuit `C`: prepare `|+⟩` on one block and measure `Z̄`. -/
def plusCircuit : Fin 0 → MBGate 1 Empty Empty :=
  Fin.elim0

/-- **The ideal outcome of measuring `Z̄` on `|+⟩` is not deterministic**, so the flip comparison
of `MBProtocol.ftCircuit` does not apply, and no point distribution is an ideal outcome
distribution. -/
theorem not_isDeterministic_plus : ¬ plusProtocol.IsDeterministic plusCircuit := by
  rw [plusProtocol.isDeterministic_iff_of_opAct_eq_id plusCircuit (fun i => i.elim0)]
  intro h
  have hx : xBar ∈ plusProtocol.prepTarget :=
    Submodule.mem_sup_right (Submodule.subset_span rfl)
  have := h xBar hx
  revert this
  change Symp.form (Symp.mk 1 0) (Symp.mk 0 1) ≠ 0
  rw [Symp.form_mk]
  decide

theorem not_isIdealDist_pointDistOn_plus (a : Fin 1 → F2) :
    ¬ plusProtocol.IsIdealDist plusCircuit (pointDistOn a) := fun h =>
  not_isDeterministic_plus ((plusProtocol.isIdealDist_pointDistOn_iff plusCircuit a).mp h)

/-- **One level of fault tolerance for a random outcome** (`|+⟩` of the 7-qubit code measured in
the `Z̄` basis): under adversarial local stochastic noise of rate `q` on `FT(C)`, the distribution
of the measured bit is within `2 * A.choose 2 * q ^ 2` of the ideal (uniform on the coset of the
shift group) distribution: `2 * A.choose 2 * q ^ 2` with `A = 42`, that is `1722 * q ^ 2`. -/
theorem plus_statDist_out_le {I : Type*} [Fintype I] {q : ℝ} (hq : 0 ≤ q)
    (ν : AdvNoise (plusProtocol.ftCircuitDist plusCircuit (plusProtocol.uniformDist plusCircuit 0)
      (plusProtocol.isIdealDist_uniformDist plusCircuit 0)) I) (hν : ∀ l, ν.rate l ≤ q) :
    totalVariationDistance ν.out (plusProtocol.uniformDist plusCircuit 0) ≤ 1722 * q ^ 2 := by
  have h := idealMBProtocolOn_statDist_out_le iso dist plusTarget le_sup_left plusTarget_le_dual
    Empty.elim (fun g => g.elim) Empty.elim (fun g => g.elim) zBar_mem_dual plusCircuit _ _ hq ν hν
  have hc : (max (6 * Fintype.card (Fin 7)) (Fintype.card (Fin 7) + (2 * 1 + 1))).choose (1 + 1) =
      861 := by
    simp only [Fintype.card_fin]
    decide
  rw [hc] at h
  refine h.trans (le_of_eq ?_)
  push_cast
  ring

end SteaneFrame

end PauliFrame
