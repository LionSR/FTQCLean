/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.AncillaSlots
import FTQCLean.FT.Threshold.AGP.Threshold
import FTQCLean.FT.Threshold.PostSelectExRec

/-!
# Level reduction of the AGP `CNOT` exRec with post-selected ancillas

This file proves the level reduction of the `CNOT` exRec of Aliferis, Gottesman and Preskill
(AGP, arXiv:quant-ph/0504218, §8) with its `8` verified ancillas post-selected, in the Pauli-frame
model, under adversarial local stochastic noise, and the corrected threshold bound that follows.

1. **The exRec** (`AGP.exRecPS`): the `575` locations of `AGP.exRec`, the slots of the ancillas
   (`AGP.slotOf`), acceptance of each ancilla by its verifier in its picture, and the logical error
   of the rectangle in both pictures (`AGP.logErr`) on input errors of the two data blocks. With
   `N` attempts per ancilla it is the noisy circuit `AGP.exRecPS.toNoisy N`
   (`PostSelect.ExRec.toNoisy`): the first accepted attempt of each ancilla is used, the last one
   if none is accepted.
2. **Witnesses** (`AGP.exists_witness`): an accepted and incorrect exRec with one attempt per
   ancilla has faults on a malignant pair (`AGP.IsMalignant`) or on three locations.
3. **Level reduction** (`AGP.levelReduces_attempts`): adversarial local stochastic noise of rates
   at most `q < 1 / 50` on the exRec with `N` attempts per ancilla is simulated by noise of rate
   at most `bound q + 8 (50 q)^N` on one `CNOT` location, where `AGP.bound q =
   (35235 q² + C(575, 3) q³) / (1 - 50 q)⁸` is AGP's bound with the Bayes factor of §8.3.
4. **The corrected threshold.** For `N ≥ 3` the rate is at most `36600 q²` when
   `q ≤ 1 / 36600` (`AGP.levelReduces_three`), so one level lowers every rate below
   `1 / 36600 ≈ 2.7322 × 10⁻⁵` (`AGP.exists_levelReduces_lt`), above AGP's `2.73 × 10⁻⁵`. A family
   of protocols whose levels reduce the rate by `bound q + 8 (50 q)^N` with `N ≥ 3` has
   threshold at least `1 / 36600` (`AGP.threshold_ge_attempts`, `AGP.threshold_gt_attempts`).

## The Bayes factor and the term `8 (50 q)^N`

AGP repeat the preparation of an ancilla until it is accepted and bound the failure probability
of the exRec conditioned on acceptance by Bayes' rule, dividing by `(1 - 50 ε)⁸` (§8.3); the
conditioning uses that the noise is independent. Here the attempts are fixed slots, the noise is
adversarial and nothing is conditioned. The factor `(1 - 50 q)⁻⁸` comes from the rejected
attempts before the used ones (`PostSelect.ExRec.sum_bad_le`), and the case where all `N`
attempts of an ancilla are rejected adds `8 (50 q)^N`, which AGP's bound does not contain. The
fixed point of `bound q + 8 (50 q)^N` is about `1.784 × 10⁻⁵` for `N = 2`,
`2.7380 × 10⁻⁵` for `N = 3` and `2.7400 × 10⁻⁵` for `N = 4`. So AGP's value `2.73 × 10⁻⁵`
holds with three attempts per ancilla, and not with two.

**Scope restriction (one exRec):** the level reduction is proved for one `CNOT` exRec and the one
location it simulates, not for a tower of concatenated circuits. `AGP.threshold_ge_attempts` and
`AGP.threshold_gt_attempts` keep the level reductions of the tower as a hypothesis, in the form
that `AGP.levelReduces_attempts` proves for one exRec. A tower would need every exRec type of the
AGP protocol at every level and the overlapping exRecs of Procedure 14.1 with post-selection.

## Main statements

* `AGP.exists_witness`, `AGP.sum_witnesses`: the witness family and its enumerator.
* `AGP.levelReduces_attempts`, `AGP.levelReduces_three`, `AGP.exists_levelReduces_lt`.
* `AGP.threshold_ge_attempts`, `AGP.threshold_gt_attempts`.

Source: P. Aliferis, D. Gottesman and J. Preskill, *Quantum accuracy threshold for concatenated
distance-3 codes*, arXiv:quant-ph/0504218, §5 (Theorem 2), §8.3 and Theorem 3; D. Gottesman,
*Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026), Section 14.5.2
(eq. (14.33)), Lemma 14.5, Theorem 14.6, Definition 14.10, §14.7.4.
-/

universe u v w x

namespace AGP

open Finset FrameCircuit

/-! ### The exRec with one attempt per ancilla -/

/-- The component of a Pauli fault read in the picture `p`: the `X` component in the `X` picture,
the `Z` component in the `Z` picture. -/
def Pic.comp : Pic → ℕ × ℕ → ℕ
  | .X, f => f.1
  | .Z, f => f.2

/-- The fault components of the faults `ψ` in the picture `p`, on the locations numbered by
`ℕ`. -/
def comps (p : Pic) (ψ : Fin 575 → ℕ × ℕ) (l : ℕ) : ℕ :=
  if h : l < 575 then p.comp (ψ ⟨l, h⟩) else 0

/-- Without faults every fault component vanishes. -/
theorem comps_zero (p : Pic) : comps p 0 = fun _ => 0 := by
  funext l
  unfold comps
  split_ifs <;> cases p <;> rfl

/-- **The logical error of the rectangle** in the picture `p`: for the source block and for the
other block, whether the decoded output differs from the `CNOT` of the decoded input (the two
conditions of `AGP.Fails`). -/
def logErr (p : Pic) (s : ℕ) : Bool × Bool :=
  let j := src p
  let i := 1 - j
  let inS := blk s (126 + 7 * j) ^^^ corr (sigma p s j)
  let inK := blk s (126 + 7 * i) ^^^ corr (sigma p s i)
  let fS := corr (sigma p s j)
  let fK := corr (sigma p s i) ^^^ corr (sigma p s j)
  let outS := blk s (7 * j) ^^^ fS ^^^ corr (sigma p s (j + 2) ^^^ syn fS)
  let outK := blk s (7 * i) ^^^ fK ^^^ corr (sigma p s (i + 2) ^^^ syn fK)
  (decide (dec outS ≠ dec inS), decide (dec outK ≠ dec inK ^^^ dec inS))

/-- The rectangle fails exactly when its logical error is nonzero. -/
theorem fails_iff_logErr (p : Pic) (s : ℕ) : Fails p s ↔ logErr p s ≠ (false, false) := by
  simp only [Fails, logErr, ne_eq, Prod.mk.injEq, decide_eq_false_iff_not, not_and_or, not_not]

/-- Without faults the rectangle is correct, whatever the input errors of the data blocks. -/
theorem not_fails_zero (p : Pic) {v : ℕ} (hv : v < 2 ^ 14) :
    ¬ Fails p (final p (fun _ => 0) v) := by
  intro hF
  have hacc : Accepts p (final p (fun _ => 0) v) :=
    (accepts_final_iff p _ hv).mpr fun k => by rw [final_zero, vf_zero]
  have hacc₀ : ∀ p' : Pic, Accepts p' (final p' (fun _ => 0) 0) := fun p' => by
    rw [final_zero]
    exact accepts_zero p'
  refine not_isMalignant_empty ?_
  cases p
  · exact ⟨v, 0, fun _ => 0, fun _ => 0, hv, Nat.two_pow_pos 14, fun _ _ => ⟨rfl, rfl⟩, hacc,
      hacc₀ .Z, Or.inl hF⟩
  · exact ⟨0, v, fun _ => 0, fun _ => 0, Nat.two_pow_pos 14, hv, fun _ _ => ⟨rfl, rfl⟩,
      hacc₀ .X, hacc, Or.inr hF⟩

/-- Without faults the logical error vanishes, whatever the input errors. -/
theorem logErr_zero (p : Pic) {v : ℕ} (hv : v < 2 ^ 14) :
    logErr p (final p (fun _ => 0) v) = (false, false) := by
  by_contra h
  exact not_fails_zero p hv ((fails_iff_logErr _ _).mpr h)

/-- **The AGP `CNOT` exRec with one attempt per ancilla** (AGP Fig. 11, §8.3) in the Pauli-frame
model: the faults at a location are an `X` and a `Z` component; the ancilla `(p, k)` (the one of
the EC gadget `k` checked in the picture `p`) is accepted when its verifier field vanishes; the
outcome on input errors `u` of the two data blocks is the logical error of the rectangle in the
two pictures. -/
def exRecPS : PostSelect.ExRec 575 (Pic × Fin 4) (Fin (2 ^ 14) × Fin (2 ^ 14)) (ℕ × ℕ)
    ((Bool × Bool) × (Bool × Bool)) where
  slot l := slotOf l
  acc a ψ := vf a.1 (final a.1 (comps a.1 ψ) 0) a.2 = 0
  out u ψ := (logErr .X (final .X (comps .X ψ) u.1), logErr .Z (final .Z (comps .Z ψ) u.2))
  ideal := ((false, false), (false, false))
  acc_congr a ψ ψ' h := by
    refine Eq.congr_left (vf_final_congr a.1 a.2 (φ' := comps a.1 ψ') (fun l hl => ?_)
      (Nat.two_pow_pos 14) (Nat.two_pow_pos 14))
    have hlt := lt_of_slotOf_eq_some hl
    simp only [comps, hlt, ↓reduceDIte]
    rw [h ⟨l, hlt⟩ hl]
  acc_zero a := by
    rw [comps_zero, final_zero, vf_zero]
  out_zero u := by
    rw [comps_zero, comps_zero, logErr_zero .X u.1.isLt, logErr_zero .Z u.2.isLt]

/-! ### Witnesses of failure -/

/-- An accepted and incorrect exRec with one attempt per ancilla: the locations of its faults are
malignant. -/
theorem isMalignant_support {u : Fin (2 ^ 14) × Fin (2 ^ 14)} {ψ : Fin 575 → ℕ × ℕ}
    (hacc : ∀ a, exRecPS.acc a ψ) (hout : exRecPS.out u ψ ≠ exRecPS.ideal) :
    IsMalignant ((univ.filter fun l => ψ l ≠ 0).map Fin.valEmbedding) := by
  refine ⟨u.1, u.2, comps .X ψ, comps .Z ψ, u.1.isLt, u.2.isLt, fun l hl => ?_,
    (accepts_final_iff .X _ u.1.isLt).mpr fun k => hacc (.X, k),
    (accepts_final_iff .Z _ u.2.isLt).mpr fun k => hacc (.Z, k), ?_⟩
  · unfold comps
    split_ifs with h
    · have h0 : ψ ⟨l, h⟩ = 0 := by
        by_contra hne
        exact hl (mem_map.mpr ⟨⟨l, h⟩, mem_filter.mpr ⟨mem_univ _, hne⟩, rfl⟩)
      rw [h0]
      exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  · by_contra h
    push Not at h
    refine hout ?_
    change (logErr .X _, logErr .Z _) = ((false, false), (false, false))
    rw [Prod.mk.injEq]
    exact ⟨not_not.mp (mt (fails_iff_logErr _ _).mpr h.1),
      not_not.mp (mt (fails_iff_logErr _ _).mpr h.2)⟩

open scoped Classical in
/-- **The witness family** of the AGP `CNOT` exRec: its `35 235` malignant pairs and all its sets
of three locations (AGP §8.3: the pairs counted exactly, every triple counted as malignant). -/
noncomputable def witnesses : Finset (Finset (Fin 575)) :=
  ((univ : Finset (Fin 575)).powersetCard 2).filter (fun S => IsMalignant (S.map Fin.valEmbedding))
    ∪ univ.powersetCard 3

/-- **Witness property** (Definition 14.7; AGP §8.2): an accepted and incorrect exRec with one
attempt per ancilla has faults at all locations of a member of the witness family. -/
theorem exists_witness (u : Fin (2 ^ 14) × Fin (2 ^ 14)) (ψ : Fin 575 → ℕ × ℕ)
    (hacc : ∀ a, exRecPS.acc a ψ) (hout : exRecPS.out u ψ ≠ exRecPS.ideal) :
    ∃ S ∈ witnesses, ∀ l ∈ S, ψ l ≠ 0 := by
  classical
  unfold witnesses
  have hm := isMalignant_support hacc hout
  rcases (two_le_card_of_isMalignant le_rfl hm).eq_or_lt with h2 | h3
  · refine ⟨_, mem_union_left _ (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, h2.symm⟩,
      hm⟩), fun l hl => (mem_filter.mp hl).2⟩
  · obtain ⟨T, hT, hc⟩ := exists_subset_card_eq (Nat.succ_le_of_lt h3)
    exact ⟨T, mem_union_right _ (mem_powersetCard.mpr ⟨subset_univ _, hc⟩),
      fun l hl => (mem_filter.mp (hT hl)).2⟩

/-- **The enumerator of the witness family** (eq. (14.32) for the AGP `CNOT` exRec):
`35235 q² + C(575, 3) q³`. -/
theorem sum_witnesses (q : ℝ) :
    ∑ S ∈ witnesses, q ^ #S = 35235 * q ^ 2 + (Nat.choose 575 3 : ℝ) * q ^ 3 := by
  classical
  unfold witnesses
  rw [sum_union (disjoint_left.mpr fun S h1 h2 => by
    have c2 := (mem_powersetCard.mp (mem_filter.mp h1).1).2
    have c3 := (mem_powersetCard.mp h2).2
    omega)]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [sum_congr rfl fun S hS => by rw [(mem_powersetCard.mp (mem_filter.mp hS).1).2],
      sum_const, nsmul_eq_mul, card_filter_powersetCard_fin 575 2 IsMalignant,
      card_malignantPairs_powersetCard, Nat.cast_ofNat]
  · rw [sum_congr rfl fun S hS => by rw [(mem_powersetCard.mp hS).2], sum_const, nsmul_eq_mul,
      card_powersetCard, card_univ, Fintype.card_fin]

/-! ### Level reduction -/

/-- The exRec has `8` post-selected ancillas. -/
theorem card_ancillas : Fintype.card (Pic × Fin 4) = 8 := rfl

/-- **Level reduction for the AGP `CNOT` exRec with `N` attempts per ancilla** (AGP Theorem 2 for
one exRec, with rejected ancillas; Gottesman, Theorem 14.6 with eq. (14.33)): adversarial local
stochastic noise of rates at most `q < 1 / 50` on the exRec is simulated by adversarial local
stochastic noise of rate at most `bound q + 8 (50 q)^N` on one `CNOT` location. -/
theorem levelReduces_attempts (I : Type*) [Fintype I] (N : ℕ) [NeZero N] {q : ℝ} (hq0 : 0 ≤ q)
    (hq : q < 1 / 50) :
    LevelReduces I (exRecPS.toNoisy N) (PostSelect.ExRec.logical exRecPS.ideal) q
      (bound q + 8 * (50 * q) ^ N) := by
  have h := exRecPS.levelReduces_div (N := N) I witnesses exists_witness hq0
    (sum_witnesses q).le (C := 50) (fun a => (card_slot a).le) (by push_cast; linarith)
  rw [card_ancillas] at h
  refine h.mono_right (le_of_eq ?_)
  rw [bound, Nat.cast_ofNat, Nat.cast_ofNat]

/-- `bound q + 8 (50 q)^N ≤ 36600 q²` for `N ≥ 3` and `0 ≤ q ≤ 1 / 36600`. -/
theorem bound_add_le {N : ℕ} (hN : 3 ≤ N) {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 36600) :
    bound q + 8 * (50 * q) ^ N ≤ 36600 * q ^ 2 := by
  have hb := one_sub_le_pow (q := q) (by linarith)
  have hpos : 0 < (1 - 50 * q) ^ 8 := by linarith
  have hD1 : (1 - 50 * q) ^ 8 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hpow : (50 * q) ^ N ≤ (50 * q) ^ 3 :=
    pow_le_pow_of_le_one (by positivity) (by linarith) hN
  have hq2 : 0 ≤ q ^ 2 := by positivity
  have hq3 : 0 ≤ q ^ 3 := by positivity
  have h1 : (35235 + 31519775 * q + 1000000 * q) * q ^ 2 ≤ 36600 * (1 - 400 * q) * q ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) hq2
  have h2 : 1000000 * q ^ 3 * (1 - 50 * q) ^ 8 ≤ 1000000 * q ^ 3 :=
    mul_le_of_le_one_right (by positivity) hD1
  have h3 : 36600 * (1 - 400 * q) * q ^ 2 ≤ 36600 * q ^ 2 * (1 - 50 * q) ^ 8 := by nlinarith
  calc bound q + 8 * (50 * q) ^ N ≤ bound q + 1000000 * q ^ 3 := by nlinarith
    _ ≤ 36600 * q ^ 2 := by
      rw [bound, choose_575_three, Nat.cast_ofNat, div_add' _ _ _ hpos.ne', div_le_iff₀ hpos]
      nlinarith

/-- **Level reduction with three attempts per ancilla**: for `N ≥ 3` and `0 ≤ q ≤ 1 / 36600`,
the rate `q` on the AGP `CNOT` exRec becomes at most `36600 q²` on the simulated location. -/
theorem levelReduces_three (I : Type*) [Fintype I] {N : ℕ} [NeZero N] (hN : 3 ≤ N) {q : ℝ}
    (hq0 : 0 ≤ q) (hq : q ≤ 1 / 36600) :
    LevelReduces I (exRecPS.toNoisy N) (PostSelect.ExRec.logical exRecPS.ideal) q
      (36600 * q ^ 2) :=
  (levelReduces_attempts I N hq0 (by linarith)).mono_right (bound_add_le hN hq0 hq)

/-- **One level lowers every rate below `1 / 36600 ≈ 2.7322 × 10⁻⁵`** (the one-exRec form of
AGP Theorem 3, `ε₀ ≥ 2.73 × 10⁻⁵`): with at least three attempts per ancilla, noise of rate `q`
on the AGP `CNOT` exRec is simulated by noise of a smaller rate on the simulated location. -/
theorem exists_levelReduces_lt (I : Type*) [Fintype I] {N : ℕ} [NeZero N] (hN : 3 ≤ N) {q : ℝ}
    (hq0 : 0 < q) (hq : q < 1 / 36600) :
    ∃ q' < q, LevelReduces I (exRecPS.toNoisy N) (PostSelect.ExRec.logical exRecPS.ideal) q q' :=
  ⟨36600 * q ^ 2, by nlinarith, levelReduces_three I hN hq0.le hq.le⟩

/-! ### The threshold with the corrected bound -/

/-- **`p_T ≥ 1 / 36600` for levels with three attempts per ancilla** (Definition 14.10; AGP
Theorem 3 with the term `8 (50 q)^N` for all attempts rejected): a family of protocols each of
whose levels reduces the rate `q` to `bound q + 8 (50 q)^N` with `N ≥ 3`, the rate that
`AGP.levelReduces_attempts` proves for one exRec, and multiplies the number of locations by a
bounded factor, has threshold at least `1 / 36600`.

**Scope restriction (one exRec):** the level reductions of the tower are a hypothesis; see the
module docstring. -/
theorem threshold_ge_attempts (F : ProtocolFamily.{u, v, w, x}) {N : ℕ} (hN : 3 ≤ N)
    (hred : ∀ (I : Type) [Fintype I] (C : F.Circ) k q, 0 ≤ q → q < 1 / 36600 →
      LevelReduces I (F.tower C (k + 1)) (F.tower C k) q (bound q + 8 * (50 * q) ^ N))
    {B : ℕ} (hB1 : 1 ≤ B)
    (hB : ∀ C k, Fintype.card (F.Loc C (k + 1)) ≤ B * Fintype.card (F.Loc C k)) :
    1 / 36600 ≤ F.threshold := by
  have h := F.min_one_inv_le_threshold (c := 36600) (by norm_num)
    (fun I _ C k q hq hq' => (hred I C k q hq hq').mono_right (bound_add_le hN hq hq'.le))
    hB1 hB
  rwa [min_eq_right (by norm_num)] at h

/-- **`p_T > 2.73 × 10⁻⁵` for levels with three attempts per ancilla** (AGP §8.3, Theorem 3;
Gottesman §14.7.4 and Table 14.1), with the term `8 (50 q)^N` for all attempts rejected.

**Scope restriction (one exRec):** the level reductions of the tower are a hypothesis; see the
module docstring. -/
theorem threshold_gt_attempts (F : ProtocolFamily.{u, v, w, x}) {N : ℕ} (hN : 3 ≤ N)
    (hred : ∀ (I : Type) [Fintype I] (C : F.Circ) k q, 0 ≤ q → q < 1 / 36600 →
      LevelReduces I (F.tower C (k + 1)) (F.tower C k) q (bound q + 8 * (50 * q) ^ N))
    {B : ℕ} (hB1 : 1 ≤ B)
    (hB : ∀ C k, Fintype.card (F.Loc C (k + 1)) ≤ B * Fintype.card (F.Loc C k)) :
    273 / 10000000 < F.threshold :=
  lt_of_lt_of_le (by norm_num) (threshold_ge_attempts F hN hred hB1 hB)

end AGP
