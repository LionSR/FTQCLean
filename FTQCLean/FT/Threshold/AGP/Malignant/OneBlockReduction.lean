/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Malignant.OneBlockMeasCert
import FTQCLean.FT.Threshold.AGP.Malignant.OneBlockPrepCert
import FTQCLean.FT.Threshold.AGP.Malignant.OneBlockRestCert
import FTQCLean.FT.Threshold.AGP.Malignant.PostSelectReduction

/-!
# Level reduction of the one-block AGP exRecs with post-selected ancillas

This file proves the level reduction of the rest, measurement and preparation exRecs of the
`[[7, 1, 3]]` simulation of Aliferis, Gottesman and Preskill (AGP, arXiv:quant-ph/0504218, §8)
with their verified ancillas post-selected (`N` attempts each), in the Pauli-frame model, under
adversarial local stochastic noise.

1. **Certificates** (`AGP.OneBlock.Cert`): for a one-block exRec (`AGP.OneBlock.Spec`), the
   ancillas with the verifier field that checks each, the slot of every location, and the
   kernel-checked facts: the count certificate, and the locality of every verifier field.
2. **The exRec with post-selection** (`AGP.OneBlock.Cert.toPS`): a `PostSelect.ExRec` whose
   outcome records whether the rectangle is incorrect in each picture.
3. **Level reduction** (`AGP.OneBlock.Cert.levelReduces`): noise of rate `q < 1 / 50` is simulated
   by noise of rate `(K q² + C(n, 3) q³) / (1 - 50 q)^m + m (50 q)^N` on one location, for an exRec
   with `n` locations, `K` malignant pairs and `m` ancillas of `50` locations each.
4. **The AGP exRecs.** For `N ≥ 3` and `q ≤ 1 / 36600` the rates are at most `11500 q²` for a
   rest (`AGP.OneBlock.levelReduces_rest`), `600 q²` for a measurement
   (`AGP.OneBlock.levelReduces_measZ`, `AGP.OneBlock.levelReduces_measX`) and `2700 q²` for a
   preparation (`AGP.OneBlock.levelReduces_prep0`, `AGP.OneBlock.levelReduces_prepP`), all below
   the rate `36600 q²` of the `CNOT` exRec (`AGP.levelReduces_three`). This is AGP's assumption
   that the `CNOT` exRec dominates (§8.3), for CSS circuits.

Each level reduction is proved for one exRec and the one location it simulates, in the Pauli-frame
model, for the gadgets of CSS circuits; the ancillas have `N` fixed attempt slots, and the rests of
an ancilla during its verification are performed once, after its selection. See
`FTQCLean.FT.Threshold.AGP.Malignant.PostSelectReduction` for the attempt model. These are steps of
the tower `AGP.Compile.towerSel`, with every exRec type at every level, whose threshold
`AGP.Compile.threshold_ge` bounds.

## Main statements

* `AGP.OneBlock.Cert.levelReduces`, `AGP.OneBlock.rate_le`.
* `AGP.OneBlock.levelReduces_rest`, `AGP.OneBlock.levelReduces_measZ`,
  `AGP.OneBlock.levelReduces_measX`, `AGP.OneBlock.levelReduces_prep0`,
  `AGP.OneBlock.levelReduces_prepP`.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §5 (Theorem 2),
§§8.1–8.3; D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 14.5.2 (eq. (14.33)), Lemma 14.5, Theorem 14.6, Definition 14.7, §14.7.4.
-/

namespace AGP

open Finset FrameCircuit

namespace OneBlock

/-! ### Signatures of the zero state -/

/-- The signature of the zero state is `0`. -/
theorem fsig_zero (fs : List Feat) : fsig fs 0 = 0 := by
  have h := fsig_xor fs 0 0
  rw [Nat.xor_self, Nat.xor_self] at h
  exact h

/-- Every feature of the zero signature is `0`. -/
theorem valAt_zero (fs : List Feat) (i : ℕ) : valAt fs i 0 = 0 := by
  have h := valAt_xor fs i 0 0
  rw [Nat.xor_self, Nat.xor_self] at h
  exact h

/-! ### Certificates of the ancillas -/

/-- **A certificate of the ancillas of a one-block exRec**: the verifier field that checks each
ancilla, the slot of every location, and the kernel-checked facts behind the level reduction. -/
structure Cert (D : Spec) (α : Type*) [DecidableEq α] where
  /-- The picture in which the ancilla is checked and the index of its verifier field. -/
  anc : α → Pic × ℕ
  /-- The ancilla whose preparation and verification contain a location, if any. -/
  slot : ℕ → Option α
  /-- The list of the signatures of the `X` picture. -/
  KX : List ℕ
  /-- The list of the signatures of the `Z` picture. -/
  KZ : List ℕ
  /-- The number of malignant pairs. -/
  K : ℕ
  /-- The structural facts of the frame circuits. -/
  struct : D.Struct
  /-- The count certificate. -/
  check : D.check KX KZ K = true
  /-- The slots contain locations of the exRec. -/
  slot_lt : ∀ l a, slot l = some a → l < D.n
  /-- Every verifier field checks an ancilla. -/
  anc_surj : ∀ p, ∀ i < D.nacc p, ∃ a, anc a = (p, i)
  /-- The verifier field of an ancilla depends only on the locations of its slot. -/
  isLocal : ∀ a, D.localOK (anc a).1 (anc a).2 (fun l => decide (slot l = some a)) = true

namespace Spec

variable (D : Spec)

/-- The fault components of the faults `ψ` in the picture `p`, on the locations numbered by
`ℕ`. -/
def comps (p : Pic) (ψ : Fin D.n → ℕ × ℕ) (l : ℕ) : ℕ :=
  if h : l < D.n then p.comp (ψ ⟨l, h⟩) else 0

/-- Incorrectness of the rectangle is decidable. -/
instance (p : Pic) (s : ℕ) : Decidable (D.Fails p s) :=
  inferInstanceAs (Decidable (_ = true))

/-- Without faults every fault component vanishes. -/
theorem comps_zero (p : Pic) : D.comps p 0 = fun _ => 0 := by
  funext l
  unfold comps
  split_ifs <;> cases p <;> rfl

open scoped Classical in
/-- **The witness family** of a one-block exRec: its malignant pairs and all its sets of three
locations (AGP §8.3). -/
noncomputable def witnesses : Finset (Finset (Fin D.n)) :=
  ((univ : Finset (Fin D.n)).powersetCard 2).filter
    (fun S => D.IsMalignant (S.map Fin.valEmbedding)) ∪ univ.powersetCard 3

end Spec

namespace Cert

variable {D : Spec} {α : Type*} [DecidableEq α] (c : Cert D α)

/-- **The one-block exRec with one attempt per ancilla** as an exRec with post-selected ancillas:
the faults at a location are an `X` and a `Z` component; the ancilla `a` is accepted when its
verifier field vanishes; the outcome on input errors `u` of the data bits records whether the
rectangle is incorrect in each picture (a logical `X` or `Z` error). -/
def toPS : PostSelect.ExRec D.n α (Fin (2 ^ D.w) × Fin (2 ^ D.w)) (ℕ × ℕ) (Bool × Bool) where
  slot l := c.slot l
  acc a ψ := valAt (D.feats (c.anc a).1) (c.anc a).2
    (fsig (D.feats (c.anc a).1) (D.final (c.anc a).1 (D.comps (c.anc a).1 ψ) 0)) = 0
  out u ψ := (decide (D.Fails .X (D.final .X (D.comps .X ψ) u.1)),
    decide (D.Fails .Z (D.final .Z (D.comps .Z ψ) u.2)))
  ideal := (false, false)
  acc_congr a ψ ψ' h := by
    refine Eq.congr_left (Spec.valAt_final_congr c.struct c.check (c.isLocal a)
      (fun l hl => ?_) (Nat.two_pow_pos _) (Nat.two_pow_pos _))
    have hs : c.slot l = some a := of_decide_eq_true hl
    have hlt := c.slot_lt l a hs
    simp only [Spec.comps, hlt, ↓reduceDIte]
    rw [h ⟨l, hlt⟩ hs]
  acc_zero a := by
    rw [Spec.comps_zero, Spec.final_zero, fsig_zero, valAt_zero]
  out_zero u := by
    rw [Spec.comps_zero, Spec.comps_zero,
      decide_eq_false (Spec.not_fails_zero c.struct c.check .X u.1.isLt),
      decide_eq_false (Spec.not_fails_zero c.struct c.check .Z u.2.isLt)]

/-- An accepted and incorrect exRec with one attempt per ancilla: the locations of its faults are
malignant. -/
theorem isMalignant_support {u : Fin (2 ^ D.w) × Fin (2 ^ D.w)} {ψ : Fin D.n → ℕ × ℕ}
    (hacc : ∀ a, c.toPS.acc a ψ) (hout : c.toPS.out u ψ ≠ c.toPS.ideal) :
    D.IsMalignant ((univ.filter fun l => ψ l ≠ 0).map Fin.valEmbedding) := by
  have key : ∀ (p : Pic) (v : ℕ), v < 2 ^ D.w → D.Fails p (D.final p (D.comps p ψ) v) →
      D.IsMalignant ((univ.filter fun l => ψ l ≠ 0).map Fin.valEmbedding) := by
    intro p v hv hFp
    refine ⟨p, v, hv, D.comps p ψ, fun l hl => ?_, fun i hi => ?_, hFp⟩
    · unfold Spec.comps
      split_ifs with h
      · have h0 : ψ ⟨l, h⟩ = 0 := by
          by_contra hne
          exact hl (mem_map.mpr ⟨⟨l, h⟩, mem_filter.mpr ⟨mem_univ _, hne⟩, rfl⟩)
        rw [h0]
        cases p <;> rfl
      · rfl
    · obtain ⟨a, ha⟩ := c.anc_surj p i hi
      have h := hacc a
      have hl := c.isLocal a
      change valAt (D.feats (c.anc a).1) (c.anc a).2 (fsig (D.feats (c.anc a).1)
        (D.final (c.anc a).1 (D.comps (c.anc a).1 ψ) 0)) = 0 at h
      rw [ha] at h hl
      exact (Spec.valAt_final_congr c.struct c.check hl (fun _ _ => rfl) hv
        (Nat.two_pow_pos _)).trans h
  by_cases hX : D.Fails .X (D.final .X (D.comps .X ψ) u.1)
  · exact key .X u.1 u.1.isLt hX
  by_cases hZ : D.Fails .Z (D.final .Z (D.comps .Z ψ) u.2)
  · exact key .Z u.2 u.2.isLt hZ
  exact absurd (by simp only [toPS, decide_eq_false hX, decide_eq_false hZ]) hout

/-- **Witness property** (Definition 14.7; AGP §8.2): an accepted and incorrect exRec with one
attempt per ancilla has faults at all locations of a member of the witness family. -/
theorem exists_witness (u : Fin (2 ^ D.w) × Fin (2 ^ D.w)) (ψ : Fin D.n → ℕ × ℕ)
    (hacc : ∀ a, c.toPS.acc a ψ) (hout : c.toPS.out u ψ ≠ c.toPS.ideal) :
    ∃ S ∈ D.witnesses, ∀ l ∈ S, ψ l ≠ 0 := by
  classical
  unfold Spec.witnesses
  have hm := c.isMalignant_support hacc hout
  rcases (Spec.two_le_card_of_isMalignant c.struct c.check le_rfl hm).eq_or_lt with h2 | h3
  · refine ⟨_, mem_union_left _ (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, h2.symm⟩,
      hm⟩), fun l hl => (mem_filter.mp hl).2⟩
  · obtain ⟨T, hT, hc⟩ := exists_subset_card_eq (Nat.succ_le_of_lt h3)
    exact ⟨T, mem_union_right _ (mem_powersetCard.mpr ⟨subset_univ _, hc⟩),
      fun l hl => (mem_filter.mp (hT hl)).2⟩

/-- **The enumerator of the witness family** (eq. (14.32)): `K q² + C(n, 3) q³`. -/
theorem sum_witnesses (q : ℝ) :
    ∑ S ∈ D.witnesses, q ^ #S = c.K * q ^ 2 + (Nat.choose D.n 3 : ℝ) * q ^ 3 := by
  classical
  unfold Spec.witnesses
  rw [sum_union (disjoint_left.mpr fun S h1 h2 => by
    have c2 := (mem_powersetCard.mp (mem_filter.mp h1).1).2
    have c3 := (mem_powersetCard.mp h2).2
    omega)]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [sum_congr rfl fun S hS => by rw [(mem_powersetCard.mp (mem_filter.mp hS).1).2],
      sum_const, nsmul_eq_mul, card_filter_powersetCard_fin D.n 2 D.IsMalignant,
      ← card_filter_lt_eq_card_powersetCard, Spec.card_malignantPairs c.struct c.check]
  · rw [sum_congr rfl fun S hS => by rw [(mem_powersetCard.mp hS).2], sum_const, nsmul_eq_mul,
      card_powersetCard, card_univ, Fintype.card_fin]

/-- **Level reduction for a one-block exRec with `N` attempts per ancilla** (AGP Theorem 2 for one
exRec, with rejected ancillas; Gottesman, Theorem 14.6 with eq. (14.33)): adversarial local
stochastic noise of rates at most `q < 1 / 50` on the exRec, whose ancillas have at most `50`
locations each, is simulated by noise of rate at most
`(K q² + C(n, 3) q³) / (1 - 50 q)^m + m (50 q)^N` on one location. -/
theorem levelReduces [Fintype α] (I : Type*) [Fintype I] (N : ℕ) [NeZero N] {q : ℝ}
    (hq0 : 0 ≤ q) (hslot : ∀ a, #(univ.filter fun l : Fin D.n => c.slot l = some a) ≤ 50)
    (hq : 50 * q < 1) :
    LevelReduces I (c.toPS.toNoisy N) (PostSelect.ExRec.logical c.toPS.ideal) q
      ((c.K * q ^ 2 + (Nat.choose D.n 3 : ℝ) * q ^ 3) / (1 - 50 * q) ^ Fintype.card α +
        Fintype.card α * (50 * q) ^ N) := by
  have h := c.toPS.levelReduces_div (N := N) I D.witnesses c.exists_witness hq0
    (c.sum_witnesses q).le (C := 50) hslot (by push_cast; exact hq)
  refine h.mono_right (le_of_eq ?_)
  rw [Nat.cast_ofNat]

end Cert

/-! ### The numerical bound -/

/-- **The rate of a one-block exRec is at most `B q²`** for `N ≥ 3` and `0 ≤ q ≤ 1 / 36600`, when
`K + C / 36600 + 125000 m / 36600 ≤ B (1 - 50 m / 36600)`. -/
theorem rate_le {K Cn B : ℝ} {m N : ℕ} (hN : 3 ≤ N) {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 36600)
    (hK : 0 ≤ K) (hCn : 0 ≤ Cn) (hm : m ≤ 8)
    (hB : K + Cn / 36600 + 125000 * m / 36600 ≤ B * (1 - 50 * m / 36600)) :
    (K * q ^ 2 + Cn * q ^ 3) / (1 - 50 * q) ^ m + m * (50 * q) ^ N ≤ B * q ^ 2 := by
  have hm' : (m : ℝ) ≤ 8 := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hd0 : 0 < 1 - 50 * (m : ℝ) / 36600 := by linarith
  have hd01 : 1 - 50 * (m : ℝ) / 36600 ≤ 1 := by linarith
  have hbern : 1 - 50 * (m : ℝ) * q ≤ (1 - 50 * q) ^ m := by
    have h := one_add_mul_le_pow (a := -(50 * q)) (by linarith) m
    rw [← sub_eq_add_neg] at h
    linarith
  have hmq : 50 * (m : ℝ) * q ≤ 50 * m / 36600 := by
    calc 50 * (m : ℝ) * q ≤ 50 * m * (1 / 36600) :=
          mul_le_mul_of_nonneg_left hq (by positivity)
      _ = 50 * m / 36600 := by ring
  have hd : 1 - 50 * (m : ℝ) / 36600 ≤ (1 - 50 * q) ^ m := by linarith
  have hq2 : 0 ≤ q ^ 2 := by positivity
  have hnum : K * q ^ 2 + Cn * q ^ 3 ≤ (K + Cn / 36600) * q ^ 2 := by
    have h : Cn * q ≤ Cn / 36600 := by
      calc Cn * q ≤ Cn * (1 / 36600) := mul_le_mul_of_nonneg_left hq hCn
        _ = Cn / 36600 := by ring
    have h' : Cn * q ^ 3 ≤ Cn / 36600 * q ^ 2 := by
      calc Cn * q ^ 3 = Cn * q * q ^ 2 := by ring
        _ ≤ Cn / 36600 * q ^ 2 := mul_le_mul_of_nonneg_right h hq2
    linarith
  have h1 : (K * q ^ 2 + Cn * q ^ 3) / (1 - 50 * q) ^ m ≤
      (K + Cn / 36600) * q ^ 2 / (1 - 50 * (m : ℝ) / 36600) :=
    div_le_div₀ (by positivity) hnum hd0 hd
  have h2 : (m : ℝ) * (50 * q) ^ N ≤ 125000 * m / 36600 * q ^ 2 := by
    have hp : (50 * q) ^ N ≤ (50 * q) ^ 3 :=
      pow_le_pow_of_le_one (by positivity) (by linarith) hN
    have hq3 : (50 * q) ^ 3 ≤ 125000 / 36600 * q ^ 2 := by
      calc (50 * q) ^ 3 = 125000 * q * q ^ 2 := by ring
        _ ≤ 125000 * (1 / 36600) * q ^ 2 := by gcongr
        _ = 125000 / 36600 * q ^ 2 := by ring
    calc (m : ℝ) * (50 * q) ^ N ≤ m * (125000 / 36600 * q ^ 2) :=
          mul_le_mul_of_nonneg_left (hp.trans hq3) hm0
      _ = 125000 * m / 36600 * q ^ 2 := by ring
  have h3 : (K + Cn / 36600) * q ^ 2 / (1 - 50 * (m : ℝ) / 36600) +
      125000 * m / 36600 * q ^ 2 ≤ B * q ^ 2 := by
    rw [div_add' _ _ _ hd0.ne', div_le_iff₀ hd0]
    have e1 := mul_le_mul_of_nonneg_right hB hq2
    have e2 := mul_le_mul_of_nonneg_left hd01 (show 0 ≤ 125000 * (m : ℝ) / 36600 * q ^ 2 by
      positivity)
    nlinarith
  linarith

/-- `C(291, 3) = 4 064 785`. -/
theorem choose_291_three : Nat.choose 291 3 = 4064785 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  rfl

/-- `C(149, 3) = 540 274`. -/
theorem choose_149_three : Nat.choose 149 3 = 540274 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  rfl

/-- `C(199, 3) = 1 293 699`. -/
theorem choose_199_three : Nat.choose 199 3 = 1293699 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  rfl

/-! ### The rest exRec -/

/-- The ancilla of a location of the rest exRec, if any: `(p, k)` for the ancilla of the EC gadget
`k` checked in the picture `p` (the gadgets start at `0` and `149`). -/
def restSlot (l : ℕ) : Option (Pic × Fin 2) :=
  if l < 142 then (kindOf l).map fun p => (p, 0)
  else if 149 ≤ l ∧ l < 291 then (kindOf (l - 149)).map fun p => (p, 1) else none

/-- **The certificate of the rest exRec**: its four ancillas, two per EC gadget. -/
def restCert : Cert restSpec (Pic × Fin 2) where
  anc a := (a.1, a.2.val)
  slot := restSlot
  KX := restSigsX
  KZ := restSigsZ
  K := 11219
  struct := struct_rest
  check := check_rest
  slot_lt l a h := by
    rw [n_restSpec]
    unfold restSlot at h
    split_ifs at h with h1 h2 <;> omega
  anc_surj p i hi := ⟨(p, ⟨i, hi⟩), rfl⟩
  isLocal := by decide +kernel

/-- **Level reduction for the AGP rest exRec** with `N ≥ 3` attempts per ancilla: for
`0 ≤ q ≤ 1 / 36600` the rate `q` becomes at most `11500 q²` on the simulated rest. -/
theorem levelReduces_rest (I : Type*) [Fintype I] {N : ℕ} [NeZero N] (hN : 3 ≤ N) {q : ℝ}
    (hq0 : 0 ≤ q) (hq : q ≤ 1 / 36600) :
    LevelReduces I (restCert.toPS.toNoisy N) (PostSelect.ExRec.logical restCert.toPS.ideal) q
      (11500 * q ^ 2) := by
  have h := restCert.levelReduces I N hq0 (by decide +kernel) (by linarith)
  refine h.mono_right ?_
  have hK : restCert.K = 11219 := rfl
  have hα : Fintype.card (Pic × Fin 2) = 4 := rfl
  rw [hK, n_restSpec, choose_291_three, hα]
  exact rate_le hN hq0 hq (by positivity) (by positivity) (by norm_num) (by norm_num)

/-! ### The measurement exRecs -/

/-- The ancilla of a location of a measurement exRec, if any: the ancilla of the leading EC
gadget checked in the picture `p`. -/
def measSlot (l : ℕ) : Option Pic :=
  if l < 142 then kindOf l else none

/-- **The certificate of a measurement exRec**: the two ancillas of its leading EC gadget. -/
def measCert (x : Bool) {KX KZ : List ℕ} {K : ℕ} (hc : (measSpec x).check KX KZ K = true) :
    Cert (measSpec x) Pic where
  anc p := (p, 0)
  slot := measSlot
  KX := KX
  KZ := KZ
  K := K
  struct := struct_meas x
  check := hc
  slot_lt l a h := by
    rw [n_measSpec]
    unfold measSlot at h
    split_ifs at h with h1
    omega
  anc_surj p i hi := ⟨p, by rw [Nat.lt_one_iff.mp hi]⟩
  isLocal := by cases x <;> decide +kernel

/-- Each ancilla of a measurement exRec has `50` locations (kernel computation). -/
theorem slots_meas (x : Bool) {KX KZ : List ℕ} {K : ℕ} (hc : (measSpec x).check KX KZ K = true)
    (a : Pic) : #(univ.filter fun l : Fin (measSpec x).n => (measCert x hc).slot l = some a) ≤
      50 := by
  change #(univ.filter fun l : Fin (measSpec x).n => measSlot l = some a) ≤ 50
  cases x <;> revert a <;> decide +kernel

/-- **Level reduction for the AGP `Z`-measurement exRec** with `N ≥ 3` attempts per ancilla: for
`0 ≤ q ≤ 1 / 36600` the rate `q` becomes at most `600 q²` on the simulated measurement. -/
theorem levelReduces_measZ (I : Type*) [Fintype I] {N : ℕ} [NeZero N] (hN : 3 ≤ N) {q : ℝ}
    (hq0 : 0 ≤ q) (hq : q ≤ 1 / 36600) :
    LevelReduces I ((measCert false check_measZ).toPS.toNoisy N)
      (PostSelect.ExRec.logical (measCert false check_measZ).toPS.ideal) q (600 * q ^ 2) := by
  have h := (measCert false check_measZ).levelReduces I N hq0 (slots_meas false check_measZ)
    (by linarith)
  refine h.mono_right ?_
  have hK : (measCert false check_measZ).K = 367 := rfl
  have hα : Fintype.card Pic = 2 := rfl
  rw [hK, n_measSpec, choose_149_three, hα]
  exact rate_le hN hq0 hq (by positivity) (by positivity) (by norm_num) (by norm_num)

/-- **Level reduction for the AGP `X`-measurement exRec** with `N ≥ 3` attempts per ancilla: for
`0 ≤ q ≤ 1 / 36600` the rate `q` becomes at most `600 q²` on the simulated measurement. -/
theorem levelReduces_measX (I : Type*) [Fintype I] {N : ℕ} [NeZero N] (hN : 3 ≤ N) {q : ℝ}
    (hq0 : 0 ≤ q) (hq : q ≤ 1 / 36600) :
    LevelReduces I ((measCert true check_measX).toPS.toNoisy N)
      (PostSelect.ExRec.logical (measCert true check_measX).toPS.ideal) q (600 * q ^ 2) := by
  have h := (measCert true check_measX).levelReduces I N hq0 (slots_meas true check_measX)
    (by linarith)
  refine h.mono_right ?_
  have hK : (measCert true check_measX).K = 493 := rfl
  have hα : Fintype.card Pic = 2 := rfl
  rw [hK, n_measSpec, choose_149_three, hα]
  exact rate_le hN hq0 hq (by positivity) (by positivity) (by norm_num) (by norm_num)

/-! ### The preparation exRecs -/

/-- The ancillas of a preparation exRec: the prepared block, checked by its verifier in the picture
of the preparation, and the two ancillas of the trailing EC gadget. -/
def prepAnc (plus : Bool) : Fin 3 → Pic × ℕ :=
  ![(AGP.Compile.readPic plus, 0), (AGP.Compile.readPic plus, 1), (AGP.Compile.readPic (!plus), 0)]

/-- The ancilla of a location of a preparation exRec, if any: the prepared block for the
encoders, the verifying `CNOT`s and the measurement of the verifier (locations `0, …, 49`), and
the ancillas of the trailing EC gadget (from location `57`). -/
def prepSlot (plus : Bool) (l : ℕ) : Option (Fin 3) :=
  if l < 50 then some 0
  else if 57 ≤ l ∧ l < 199 then (kindOf (l - 57)).map fun p =>
    if p = AGP.Compile.readPic plus then 1 else 2
  else none

/-- **The certificate of a preparation exRec**. -/
def prepCert (plus : Bool) {KX KZ : List ℕ} {K : ℕ}
    (hc : (prepSpec plus).check KX KZ K = true) : Cert (prepSpec plus) (Fin 3) where
  anc := prepAnc plus
  slot := prepSlot plus
  KX := KX
  KZ := KZ
  K := K
  struct := struct_prep plus
  check := hc
  slot_lt l a h := by
    rw [n_prepSpec]
    unfold prepSlot at h
    split_ifs at h with h1 h2 <;> omega
  anc_surj := by cases plus <;> decide +kernel
  isLocal := by cases plus <;> decide +kernel

/-- Each ancilla of a preparation exRec has at most `50` locations (kernel computation). -/
theorem slots_prep (plus : Bool) {KX KZ : List ℕ} {K : ℕ}
    (hc : (prepSpec plus).check KX KZ K = true) (a : Fin 3) :
    #(univ.filter fun l : Fin (prepSpec plus).n => (prepCert plus hc).slot l = some a) ≤ 50 := by
  change #(univ.filter fun l : Fin (prepSpec plus).n => prepSlot plus l = some a) ≤ 50
  cases plus <;> revert a <;> decide +kernel

/-- **Level reduction for the AGP `|0̄⟩`-preparation exRec** with `N ≥ 3` attempts per ancilla:
for `0 ≤ q ≤ 1 / 36600` the rate `q` becomes at most `2700 q²` on the simulated preparation. -/
theorem levelReduces_prep0 (I : Type*) [Fintype I] {N : ℕ} [NeZero N] (hN : 3 ≤ N) {q : ℝ}
    (hq0 : 0 ≤ q) (hq : q ≤ 1 / 36600) :
    LevelReduces I ((prepCert false check_prep0).toPS.toNoisy N)
      (PostSelect.ExRec.logical (prepCert false check_prep0).toPS.ideal) q (2700 * q ^ 2) := by
  have h := (prepCert false check_prep0).levelReduces I N hq0 (slots_prep false check_prep0)
    (by linarith)
  refine h.mono_right ?_
  have hK : (prepCert false check_prep0).K = 2620 := rfl
  have hα : Fintype.card (Fin 3) = 3 := rfl
  rw [hK, n_prepSpec, choose_199_three, hα]
  exact rate_le hN hq0 hq (by positivity) (by positivity) (by norm_num) (by norm_num)

/-- **Level reduction for the AGP `|+̄⟩`-preparation exRec** with `N ≥ 3` attempts per ancilla:
for `0 ≤ q ≤ 1 / 36600` the rate `q` becomes at most `2700 q²` on the simulated preparation. -/
theorem levelReduces_prepP (I : Type*) [Fintype I] {N : ℕ} [NeZero N] (hN : 3 ≤ N) {q : ℝ}
    (hq0 : 0 ≤ q) (hq : q ≤ 1 / 36600) :
    LevelReduces I ((prepCert true check_prepP).toPS.toNoisy N)
      (PostSelect.ExRec.logical (prepCert true check_prepP).toPS.ideal) q (2700 * q ^ 2) := by
  have h := (prepCert true check_prepP).levelReduces I N hq0 (slots_prep true check_prepP)
    (by linarith)
  refine h.mono_right ?_
  have hK : (prepCert true check_prepP).K = 2368 := rfl
  have hα : Fintype.card (Fin 3) = 3 := rfl
  rw [hK, n_prepSpec, choose_199_three, hα]
  exact rate_le hN hq0 hq (by positivity) (by positivity) (by norm_num) (by norm_num)

end OneBlock

end AGP
