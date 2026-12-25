/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Lemma135General
import FTQCLean.FT.CliffordMeasurement

/-!
# Lemma 13.5 for Clifford operators of order `r`: encoded qudit cat states

`FTQCLean.FT.HilbertCliffordMeasurement` and `FTQCLean.FT.Lemma135General` prove Gottesman's
Lemma 13.5 for logical **involutions** (eigenvalues `±1`), measured with qubit cat states.
`FTQCLean.FT.CliffordMeasurement` proves the unencoded identities of the qudit cat-state
measurement of an operator of order `r` (eq. (13.19), "replace the qubit cat state with a qudit
cat state", the gates `C−W_a`, the inverse Fourier transform). This file lifts the latter to the
encoded, fault-tolerant setting: the repeated qudit cat-state measurement of a logical operator
`Ū` with `Ū^r = 1` is a fault-tolerant measurement of `Ū` and gives a fault-tolerant
preparation of its eigenstates.

## The argument

* **One round** (`QCode.IsQuditRound`, `QuditCat.round_isQuditRound`). The Kraus operator of a
  round with `s` faults reporting `o ∈ ℤ/r` is `∑_b F_b U^b`, with errors `F_b` on at most `s`
  sites, and `F_b = ω^{-o b} F_0` without faults. Expanding the qudit cat state
  `∑_b |b…b⟩` in its branches, a fault-free site `i` contributes `⟨m_i|F†|b⟩ W_i^b`.
* **On an eigenspace** (`QCode.IdealDecoder.IsLogicalOrder.round_step`). If `U` maps corrupted
  encoders `G enc` to corrupted encoders `G' enc Ū` with `G'` no heavier than `G`, then on the
  spectral projector `Π̄_c` of `Ū` the round acts as `G'' enc Π̄_c`, and a reliable round
  reporting `o ≠ c` annihilates the eigenspace: `∑_b ω^{b (c - o)} = 0`.
* **Plurality** (`QCode.qmaj`, `QCode.qmaj_spec`). The reported value is one that occurs at
  least `t + 1` times among the `2 t + 1` rounds, when there is one. For every other value `c`
  at least `t + 1` rounds report something else, so a reliable round kills the eigenspace `c`.
* The MCP and the post-selected and deterministic preparations then follow as in the qubit case,
  through `QCode.IdealDecoder.measCorrect_of_forall` and
  `QCode.IdealDecoder.isFTPrep_of_forall_mul_enc`.

## Main results

* `QCode.IdealDecoder.IsLogicalOrder`: a physical `U` implementing a logical `Ū` with
  `Ū^r = 1` and pushing corrupted encoders through (`U G enc = G' enc Ū`, `wt G' ≤ wt G`).
  It holds for every fault-free fault-tolerant gate gadget
  (`QCode.IdealDecoder.IsLogicalOrder.of_isFTGate`, so transversality is not needed) and for
  transversal `⨂ W_i` with `W_i^r = 1` (`QCode.IdealDecoder.isLogicalOrder_piKron`).
* `QCode.IdealDecoder.IsLogicalOrder.repProdQ_mul_enc`, `repProdQ_isFTMeas`,
  `repProdQ_isFTPrep`, `repProdQ_correct_isFTPrep`: Lemma 13.5 for one operator of order `r`
  (measurement, post-selected preparation, deterministic preparation with a correction).
* `QCode.IdealDecoder.measBlocksQ_isFTMeas`, `measBlocksQ_isFTPrep`,
  `measBlocksQ_correct_isFTPrep`: several operators `U_1, …, U_k` of orders `r`.
* `QuditCat.round_isQuditRound`: the concrete Hilbert-space round with a qudit cat state passing
  the `s`-filter of the qudit cat code, the gates `C−W_i` of eq. (13.19), arbitrary faults on
  the gates and on the cat qudits, and the inverse Fourier transform before the readout.
* `StabCode.Frame.catRoundsQ_isFTMeas`, `StabCode.Frame.catRoundsQ_isFTPrep`: Lemma 13.5 for
  every stabilizer code and every transversal `⨂ W_i` with `W_i^r = 1`.
* `SteaneQuditCat.sCat_isFTMeas`, `SteaneQuditCat.sCat_zero_isFTPrep`: the instance `r = 4`
  of the transversal `S^⊗7 = S̄†` of the Steane code, and a deterministic preparation of `|0̄⟩`
  (correction `X^⊗7` for the outcomes `c ≠ 0`).

## Model and restrictions

Faults are arbitrary operators on the pair (data qubit, cat qudit) of each faulty gate and on
each faulty cat qudit before its readout. The cat state is any state passing the `s`-filter of
the code `ℂ ∑_b |b…b⟩` (a verified qudit cat; the verification circuit itself is not
formalized for `r > 2`). The data blocks are qubits. The physical `W_i` must satisfy
`W_i^r = 1`; for a Clifford with `U^r = c · 1` one first rephases it
(`CliffordMeasurement.exists_rephase_pow_eq_one`).

## References

* Gottesman, *Surviving as a Quantum Computer in a Classical World*, Lemma 13.5 and its proof
  (eq. (13.19)), Theorem 12.1, Definitions 10.13–10.15, Section 11.3.
-/

open Finset Matrix
open CliffordMeasurement (ω eigProj zpowMod zpowMod_add zpowMod_zero zpowMod_mul_eigProj
  eigProj_mul_eigProj sum_eigProj sum_mulShift_ω)
open PauliFrame.CatMeasCircuit (repProd)
open VerifiedCatChain (descProd)

namespace QCode

/-! ### Rounds of the measurement of an operator of order `r` -/

section Round

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)] {r : ℕ} [NeZero r]

/-- **A round of the measurement of an operator `U` of order `r`** with `s` faults reporting
`o ∈ ℤ/r`: the Kraus operator is `∑_b F_b U^b` with errors `F_b` on at most `s` sites, and
without faults `F_b = ω^{-o b} F_0`, so that it is a multiple of the spectral projector of `U`
for the eigenvalue `ω^o`. For `r = 2` this is `QCode.IsCliffRound`. -/
def IsQuditRound (U : Matrix (∀ i, X i) (∀ i, X i) ℂ) (s : ℕ) (o : ZMod r)
    (K : Matrix (∀ i, X i) (∀ i, X i) ℂ) : Prop :=
  ∃ F : ZMod r → Matrix (∀ i, X i) (∀ i, X i) ℂ, (∀ b, F b ∈ ManyBody.weightAtMostOperators X s) ∧
    K = ∑ b, F b * zpowMod U b ∧ (s = 0 → ∀ b, F b = ω (-(o * b)) • F 0)

/-- The rounds with `s` faults reporting `o` form a subspace. -/
def quditRoundSpace (U : Matrix (∀ i, X i) (∀ i, X i) ℂ) (s : ℕ) (o : ZMod r) :
    Submodule ℂ (Matrix (∀ i, X i) (∀ i, X i) ℂ) where
  carrier := {K | IsQuditRound U s o K}
  add_mem' := by
    rintro _ _ ⟨F, hF, rfl, h⟩ ⟨G, hG, rfl, h'⟩
    refine ⟨F + G, fun b => add_mem (hF b) (hG b), ?_, fun hs b => ?_⟩
    · simp only [Pi.add_apply, Matrix.add_mul, Finset.sum_add_distrib]
    · simp only [Pi.add_apply, h hs b, h' hs b, smul_add]
  zero_mem' := ⟨0, fun _ => zero_mem _, by simp, fun _ _ => by simp⟩
  smul_mem' := by
    rintro c _ ⟨F, hF, rfl, h⟩
    refine ⟨c • F, fun b => Submodule.smul_mem _ _ (hF b), ?_, fun hs b => ?_⟩
    · simp only [Pi.smul_apply, Matrix.smul_mul, Finset.smul_sum]
    · simp only [Pi.smul_apply, h hs b, smul_comm c]

theorem mem_quditRoundSpace {U : Matrix (∀ i, X i) (∀ i, X i) ℂ} {s : ℕ} {o : ZMod r}
    {K : Matrix (∀ i, X i) (∀ i, X i) ℂ} : K ∈ quditRoundSpace U s o ↔ IsQuditRound U s o K :=
  Iff.rfl

theorem IsQuditRound.mono {U K : Matrix (∀ i, X i) (∀ i, X i) ℂ} {s s' : ℕ} {o : ZMod r}
    (h : IsQuditRound U s o K) (hs : s ≤ s') : IsQuditRound U s' o K := by
  obtain ⟨F, hF, hK, h0⟩ := h
  exact ⟨F, fun b => ManyBody.weightAtMostOperators_mono hs (hF b), hK, fun hs' => h0 (by omega)⟩

end Round

/-! ### The plurality of `2 t + 1` values in `ℤ/r` -/

section Plurality

variable {r : ℕ} [NeZero r]

/-- **The reported value of `2 t + 1` rounds**: a value occurring at least `t + 1` times among
`o 0, …, o (2 t)` if there is one (it is then unique), and `0` otherwise. For `r = 2` this is the
majority. -/
noncomputable def qmaj (t : ℕ) (o : ℕ → ZMod r) : ZMod r :=
  if h : ∃ c, t + 1 ≤ ((range (2 * t + 1)).filter fun i => o i = c).card then h.choose else 0

/-- **Every value other than the reported one is contradicted by at least `t + 1` rounds.** -/
theorem qmaj_spec (t : ℕ) (o : ℕ → ZMod r) {c : ZMod r} (hc : c ≠ qmaj t o) :
    t + 1 ≤ ((range (2 * t + 1)).filter fun i => o i ≠ c).card := by
  unfold qmaj at hc
  split_ifs at hc with h
  · refine h.choose_spec.trans (Finset.card_le_card fun i hi => ?_)
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, fun h' => hc (h'.symm.trans hi.2)⟩
  · push Not at h
    have htot := Finset.card_filter_add_card_filter_not (s := range (2 * t + 1))
      (fun i => o i = c)
    rw [card_range] at htot
    have := h c
    simp only [ne_eq]
    omega

end Plurality

/-! ### Logical operators of order `r` -/

section OrderR

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)] {C : QCode (∀ i, X i)} {t : ℕ} {L : Type} [Fintype L] [DecidableEq L]
  {r : ℕ} [NeZero r]

namespace IdealDecoder

variable (D : IdealDecoder C t L)

/-- **A physical implementation `U` of a logical operator `Ū` of order `r`** for the ideal
decoder `D`: `Ū^r = 1`, `U enc = enc Ū`, and `U` pushes every corrupted encoder `G enc` with
`G` on at most `w ≤ t` sites to a corrupted encoder `G' enc Ū` with `G'` on at most `w` sites.
The last property is the error-propagation property of a fault-free gate gadget
(`IsLogicalOrder.of_isFTGate`); it holds for transversal operators
(`isLogicalOrder_piKron`) but does not require transversality. -/
structure IsLogicalOrder (r : ℕ) (U : Matrix (∀ i, X i) (∀ i, X i) ℂ) (Ubar : Matrix L L ℂ) :
    Prop where
  pow_eq_one : Ubar ^ r = 1
  mul_enc : U * D.enc.toMatrix = D.enc.toMatrix * Ubar
  push : ∀ w ≤ t, ∀ G ∈ ManyBody.weightAtMostOperators X w, ∃ G' ∈ ManyBody.weightAtMostOperators X
      w,
    U * G * D.enc.toMatrix = G' * D.enc.toMatrix * Ubar

variable {D}

omit [NeZero r] in
/-- **A fault-free fault-tolerant gate gadget is a logical operator in this sense**: the
non-transversal case of Lemma 13.5 needs only the gate gadget properties of `U`. -/
theorem IsLogicalOrder.of_isFTGate [Nonempty L] {U : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    {Ubar : Matrix L L ℂ} (hU : D.IsFTGate Ubar U 0)
    (henc : U * D.enc.toMatrix = D.enc.toMatrix * Ubar) (hr : Ubar ^ r = 1) :
    D.IsLogicalOrder r U Ubar where
  pow_eq_one := hr
  mul_enc := henc
  push w hw G hG := by
    obtain ⟨G', hG', h⟩ := hU.exists_mul_enc D (by omega) hG
    exact ⟨G', by simpa using hG', h⟩

omit [NeZero r] in
/-- Powers of `U` push corrupted encoders through: `U^k G enc = G' enc Ū^k`. -/
theorem IsLogicalOrder.push_pow {U : Matrix (∀ i, X i) (∀ i, X i) ℂ} {Ubar : Matrix L L ℂ}
    (hU : D.IsLogicalOrder r U Ubar) {w : ℕ} (hw : w ≤ t) {G : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    (hG : G ∈ ManyBody.weightAtMostOperators X w) (k : ℕ) :
    ∃ G' ∈ ManyBody.weightAtMostOperators X w, U ^ k * G * D.enc.toMatrix = G' * D.enc.toMatrix *
        Ubar ^ k := by
  induction k with
  | zero => exact ⟨G, hG, by simp⟩
  | succ k ih =>
    obtain ⟨G₁, hG₁, h₁⟩ := ih
    obtain ⟨G₂, hG₂, h₂⟩ := hU.push w hw G₁ hG₁
    refine ⟨G₂, hG₂, ?_⟩
    calc U ^ (k + 1) * G * D.enc.toMatrix = U * (U ^ k * G * D.enc.toMatrix) := by
          rw [pow_succ']; simp only [Matrix.mul_assoc]
      _ = U * G₁ * D.enc.toMatrix * Ubar ^ k := by rw [h₁]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [h₂, pow_succ']; simp only [Matrix.mul_assoc]
omit [NeZero r] in
theorem IsLogicalOrder.pow_mul_enc {U : Matrix (∀ i, X i) (∀ i, X i) ℂ} {Ubar : Matrix L L ℂ}
    (hU : D.IsLogicalOrder r U Ubar) (k : ℕ) :
    U ^ k * D.enc.toMatrix = D.enc.toMatrix * Ubar ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, hU.mul_enc, Matrix.mul_assoc,
      ← pow_succ']

/-- **One round on a corrupted encoder, in a fixed eigenspace.** Let `K` be a round of the
measurement of `U` with `s` faults reporting `o`, and `G` an error on at most `w ≤ t` sites. On
the eigenspace `ω^c` of `Ū`, `K G enc Π̄_c = G' enc Π̄_c` for an error `G'` on at most `s + w`
sites; when the round is reliable (`s = w = 0`) and reports `o ≠ c`, `G' = 0`. -/
theorem IsLogicalOrder.round_step {U : Matrix (∀ i, X i) (∀ i, X i) ℂ} {Ubar : Matrix L L ℂ}
    (hU : D.IsLogicalOrder r U Ubar) {s w : ℕ} {o : ZMod r}
    {K : Matrix (∀ i, X i) (∀ i, X i) ℂ} (hK : IsQuditRound U s o K)
    {G : Matrix (∀ i, X i) (∀ i, X i) ℂ} (hG : G ∈ ManyBody.weightAtMostOperators X w) (hw : w ≤ t)
        (c : ZMod r) :
    ∃ G' ∈ ManyBody.weightAtMostOperators X (s + w), K * G * D.enc.toMatrix * eigProj Ubar c =
      G' * D.enc.toMatrix * eigProj Ubar c ∧ (s = 0 → w = 0 → o ≠ c → G' = 0) := by
  obtain ⟨F, hF, rfl, h0⟩ := hK
  have hP : ∀ b : ZMod r, zpowMod Ubar b * eigProj Ubar c = ω (b * c) • eigProj Ubar c :=
    fun b => zpowMod_mul_eigProj hU.pow_eq_one b c
  by_cases hsw : s = 0 ∧ w = 0
  · obtain ⟨rfl, rfl⟩ := hsw
    obtain ⟨l, rfl⟩ := exists_eq_smul_one_of_mem_siteErrors_zero hG
    refine ⟨((∑ b : ZMod r, ω (b * (c - o))) * l) • F 0,
      Submodule.smul_mem _ _ (hF 0), ?_, fun _ _ hoc => ?_⟩
    · have hb : ∀ b : ZMod r, F b * zpowMod U b * (l • (1 : Matrix (∀ i, X i) (∀ i, X i) ℂ)) *
          D.enc.toMatrix * eigProj Ubar c =
          (ω (b * (c - o)) * l) • (F 0 * D.enc.toMatrix * eigProj Ubar c) := by
        intro b
        have e1 : F b * zpowMod U b * (l • (1 : Matrix (∀ i, X i) (∀ i, X i) ℂ)) *
            D.enc.toMatrix * eigProj Ubar c =
            (ω (-(o * b)) * l) • (F 0 * (zpowMod U b * D.enc.toMatrix) * eigProj Ubar c) := by
          rw [h0 rfl b]
          simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_assoc,
            smul_smul]
          congr 1
          ring
        have e2 : F 0 * (zpowMod U b * D.enc.toMatrix) * eigProj Ubar c =
            ω (b * c) • (F 0 * D.enc.toMatrix * eigProj Ubar c) := by
          rw [zpowMod, hU.pow_mul_enc, ← zpowMod, Matrix.mul_assoc, Matrix.mul_assoc, hP b,
            Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_assoc]
        rw [e1, e2, smul_smul]
        congr 1
        rw [mul_right_comm, ← AddChar.map_add_eq_mul]
        congr 2
        ring
      simp only [Finset.sum_mul, Matrix.sum_mul, hb, ← Finset.sum_smul, Matrix.smul_mul]
    · simp [sum_mulShift_ω, sub_ne_zero.2 (Ne.symm hoc)]
  · choose G' hG' hGU using fun b : ZMod r => hU.push_pow hw hG b.val
    refine ⟨∑ b, ω (b * c) • (F b * G' b),
      Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (ManyBody.mul_mem_weightAtMostOperators
          (hF b) (hG' b)),
      ?_, fun hs hw' => absurd ⟨hs, hw'⟩ hsw⟩
    have hb : ∀ b : ZMod r, F b * zpowMod U b * G * D.enc.toMatrix * eigProj Ubar c =
        ω (b * c) • (F b * G' b) * D.enc.toMatrix * eigProj Ubar c := by
      intro b
      calc F b * zpowMod U b * G * D.enc.toMatrix * eigProj Ubar c
          = F b * (U ^ b.val * G * D.enc.toMatrix) * eigProj Ubar c := by
            rw [zpowMod]; simp only [Matrix.mul_assoc]
        _ = F b * G' b * D.enc.toMatrix * (zpowMod Ubar b * eigProj Ubar c) := by
            rw [hGU b, zpowMod]; simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [hP b, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
    simp only [Finset.sum_mul, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun b _ => hb b

open QCode.IdealDecoder (roundInput) in
/-- **The repeated measurement in a fixed eigenspace** (the induction of Theorem 12.1, for an
operator of order `r`): on the eigenspace `ω^c` of `Ū` the product of the first `n + 1` rounds
and `n` EC branches applied to `E enc` is a corrupted encoder `G enc Π̄_c`, and it vanishes if a
reliable round (no fault, no input error) reported `o ≠ c`. -/
theorem IsLogicalOrder.repProdQ_chain [Nonempty L] {U : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    {Ubar : Matrix L L ℂ} (hU : D.IsLogicalOrder r U Ubar)
    {A B : ℕ → Matrix (∀ i, X i) (∀ i, X i) ℂ} {sA sB : ℕ → ℕ} {oA : ℕ → ZMod r} {w₀ : ℕ}
    {E : Matrix (∀ i, X i) (∀ i, X i) ℂ} (hE : E ∈ ManyBody.weightAtMostOperators X w₀) (hw₀ : w₀ ≤
        t) (c : ZMod r)
    (n : ℕ) (hA : ∀ i ≤ n, IsQuditRound U (sA i) (oA i) (A i))
    (hB : ∀ j < n, D.IsFTEC (B j) (sB j))
    (hw : ∀ j < n, roundInput w₀ sB j + sA j + sB j ≤ t) :
    (∃ G ∈ ManyBody.weightAtMostOperators X (sA n + roundInput w₀ sB n),
      repProd A B n * E * D.enc.toMatrix * eigProj Ubar c =
        G * D.enc.toMatrix * eigProj Ubar c) ∧
      ((∃ i ≤ n, sA i = 0 ∧ roundInput w₀ sB i = 0 ∧ oA i ≠ c) →
        repProd A B n * E * D.enc.toMatrix * eigProj Ubar c = 0) := by
  induction n with
  | zero =>
    obtain ⟨G', hG', heq, hrel⟩ := hU.round_step (hA 0 le_rfl) hE hw₀ c
    refine ⟨⟨G', hG', heq⟩, fun ⟨i, hi, h1, h2, h3⟩ => ?_⟩
    obtain rfl : i = 0 := Nat.le_zero.1 hi
    change A 0 * E * D.enc.toMatrix * eigProj Ubar c = 0
    rw [heq, hrel h1 h2 h3]
    simp
  | succ n ih =>
    obtain ⟨⟨G, hG, hY⟩, hY0⟩ := ih (fun i hi => hA i (by omega)) (fun j hj => hB j (by omega))
      (fun j hj => hw j (by omega))
    obtain ⟨G'', hG'', hec⟩ := D.exists_ec_mul_enc (hB n (by omega)) hG
      (by have := hw n (by omega); omega)
    obtain ⟨G''', hG''', heq, hrel⟩ := hU.round_step (hA (n + 1) le_rfl) hG''
      (by have := hw n (by omega); omega) c
    have hsplit : repProd A B (n + 1) * E * D.enc.toMatrix * eigProj Ubar c =
        A (n + 1) * (B n * (repProd A B n * E * D.enc.toMatrix * eigProj Ubar c)) := by
      change A (n + 1) * B n * repProd A B n * E * D.enc.toMatrix * eigProj Ubar c = _
      simp only [Matrix.mul_assoc]
    have hval : repProd A B (n + 1) * E * D.enc.toMatrix * eigProj Ubar c =
        G''' * D.enc.toMatrix * eigProj Ubar c := by
      rw [hsplit, hY, ← heq]
      calc A (n + 1) * (B n * (G * D.enc.toMatrix * eigProj Ubar c))
          = A (n + 1) * (B n * G * D.enc.toMatrix) * eigProj Ubar c := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hec]; simp only [Matrix.mul_assoc]
    refine ⟨⟨G''', hG''', hval⟩, fun ⟨i, hi, h1, h2, h3⟩ => ?_⟩
    rcases Nat.lt_or_ge i (n + 1) with hlt | hge
    · rw [hsplit, hY0 ⟨i, by omega, h1, h2, h3⟩]
      simp
    · obtain rfl : i = n + 1 := by omega
      rw [hval, hrel h1 h2 h3]
      simp

open QCode.IdealDecoder (roundInput add_le_sum_range) in
/-- **The repeated measurement of a logical operator of order `r` is a corrupted encoder
followed by the spectral projector of the reported value** (Lemma 13.5 with a qudit cat state).
Let `A i` (`i ≤ 2 t`) be rounds of the measurement of `U` with `sA i` faults reporting `oA i`,
`B j` (`j < 2 t`) EC branches with `sB j` faults, and `E` an error on at most `w₀` sites, with
`w₀ + ∑ sA + ∑ sB ≤ t`. Then `K E enc = G enc Π̄_c` for the reported value `c = qmaj t oA` and an
error `G` on at most `w₀ + ∑ sA + ∑ sB` sites. -/
theorem IsLogicalOrder.repProdQ_mul_enc [Nonempty L] {U : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    {Ubar : Matrix L L ℂ} (hU : D.IsLogicalOrder r U Ubar)
    {A B : ℕ → Matrix (∀ i, X i) (∀ i, X i) ℂ} {sA sB : ℕ → ℕ} {oA : ℕ → ZMod r} {w₀ : ℕ}
    (hA : ∀ i ≤ 2 * t, IsQuditRound U (sA i) (oA i) (A i))
    (hB : ∀ j < 2 * t, D.IsFTEC (B j) (sB j))
    (hrs : w₀ + (∑ i ∈ range (2 * t + 1), sA i + ∑ j ∈ range (2 * t), sB j) ≤ t)
    {E : Matrix (∀ i, X i) (∀ i, X i) ℂ} (hE : E ∈ ManyBody.weightAtMostOperators X w₀) :
    ∃ G ∈ ManyBody.weightAtMostOperators X (w₀ + (∑ i ∈ range (2 * t + 1), sA i + ∑ j ∈ range (2 *
        t), sB j)),
      repProd A B (2 * t) * E * D.enc.toMatrix = G * D.enc.toMatrix * eigProj Ubar (qmaj t oA) := by
  have hw : ∀ j < 2 * t, roundInput w₀ sB j + sA j + sB j ≤ t := by
    intro j hj
    have hsA : sA j ≤ ∑ i ∈ range (2 * t + 1), sA i :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
    rcases j with _ | k
    · have hsB : sB 0 ≤ ∑ j ∈ range (2 * t), sB j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hj)
      change w₀ + sA 0 + sB 0 ≤ t
      omega
    · have hsB := add_le_sum_range (f := sB) hj
      change sB k + sA (k + 1) + sB (k + 1) ≤ t
      omega
  set b := qmaj t oA
  -- every eigenspace other than the reported one is killed by a reliable round
  have hkill : ∀ c ≠ b, repProd A B (2 * t) * E * D.enc.toMatrix * eigProj Ubar c = 0 := by
    intro c hc
    refine (hU.repProdQ_chain hE (by omega) c (2 * t) hA hB hw).2 ?_
    by_contra hcon
    push Not at hcon
    have hsub : ((range (2 * t + 1)).filter fun i => oA i ≠ c) ⊆
        (range (2 * t + 1)).filter fun i => sA i + roundInput w₀ sB i ≠ 0 := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨hi.1, fun h0 => hi.2 ?_⟩
      exact hcon i (by have := Finset.mem_range.1 hi.1; omega) (by omega) (by omega)
    have hcard := (Finset.card_le_card hsub).trans
      (PauliFrame.card_filter_ne_zero_le_sum (range (2 * t + 1))
        (fun i => sA i + roundInput w₀ sB i))
    have hin : ∑ i ∈ range (2 * t + 1), roundInput w₀ sB i =
        w₀ + ∑ j ∈ range (2 * t), sB j := by
      rw [Finset.sum_range_succ', add_comm]
      rfl
    rw [Finset.sum_add_distrib, hin] at hcard
    have := qmaj_spec t oA hc
    omega
  obtain ⟨⟨G, hG, hY⟩, -⟩ := hU.repProdQ_chain hE (by omega) b (2 * t) hA hB hw
  have hle : sA (2 * t) + roundInput w₀ sB (2 * t) ≤
      w₀ + (∑ i ∈ range (2 * t + 1), sA i + ∑ j ∈ range (2 * t), sB j) := by
    have hsA : sA (2 * t) ≤ ∑ i ∈ range (2 * t + 1), sA i :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
    rcases Nat.eq_zero_or_pos t with ht | ht
    · subst ht
      simp only [Nat.mul_zero, zero_add, Finset.sum_range_one, Finset.sum_range_zero, add_zero]
      change sA 0 + w₀ ≤ w₀ + sA 0
      omega
    · obtain ⟨k, hk⟩ : ∃ k, 2 * t = k + 1 := ⟨2 * t - 1, by omega⟩
      have hsB : sB k ≤ ∑ j ∈ range (2 * t), sB j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
      have hin : roundInput w₀ sB (2 * t) = sB k := by rw [hk]; rfl
      rw [hin]
      omega
  refine ⟨G, ManyBody.weightAtMostOperators_mono hle hG, ?_⟩
  calc repProd A B (2 * t) * E * D.enc.toMatrix
      = repProd A B (2 * t) * E * D.enc.toMatrix * ∑ c : ZMod r, eigProj Ubar c := by
        rw [sum_eigProj, Matrix.mul_one]
    _ = repProd A B (2 * t) * E * D.enc.toMatrix * eigProj Ubar b := by
        rw [Matrix.mul_sum, Finset.sum_eq_single b (fun c _ hc => hkill c hc)
          (fun h => absurd (Finset.mem_univ b) h)]
    _ = _ := hY

/-- The spectral projectors of `Ū` are idempotent. -/
theorem IsLogicalOrder.eigProj_mul_self {U : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    {Ubar : Matrix L L ℂ} (hU : D.IsLogicalOrder r U Ubar) (c : ZMod r) :
    eigProj Ubar c * eigProj Ubar c = eigProj Ubar c := by
  rw [eigProj_mul_eigProj hU.pow_eq_one]
  simp

/-- **The MCP for the repeated measurement of a logical operator of order `r`** (Lemma 13.5 with
a qudit cat state, Definition 10.15): the Kraus operator of `2 t + 1` rounds interleaved with
`2 t` EC branches, reporting `qmaj t oA`, satisfies the MCP for the spectral projector of `Ū` for
the eigenvalue `ω^{qmaj t oA}`, with the total number of faults. -/
theorem IsLogicalOrder.repProdQ_isFTMeas [Nonempty L] {U : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    {Ubar : Matrix L L ℂ} (hU : D.IsLogicalOrder r U Ubar)
    {A B : ℕ → Matrix (∀ i, X i) (∀ i, X i) ℂ} {sA sB : ℕ → ℕ} {oA : ℕ → ZMod r}
    (hA : ∀ i ≤ 2 * t, IsQuditRound U (sA i) (oA i) (A i))
    (hB : ∀ j < 2 * t, D.IsFTEC (B j) (sB j)) :
    D.IsFTMeas (eigProj Ubar (qmaj t oA)) (repProd A B (2 * t))
      (∑ i ∈ range (2 * t + 1), sA i + ∑ j ∈ range (2 * t), sB j) := by
  intro w hw
  refine D.measCorrect_of_forall (by omega) fun E hE => ?_
  obtain ⟨G, -, hY⟩ := hU.repProdQ_mul_enc hA hB hw hE
  rw [hY, Matrix.mul_assoc, hU.eigProj_mul_self]

/-- **Lemma 13.5, post-selected, for a logical operator of order `r`.** Let `v` span the
eigenspace `ω^c` of `Ū` (`Π̄_c y ∈ ℂ v`). An EC branch on **any** input, then `2 t + 1` qudit
cat-state rounds interleaved with `2 t` EC branches, kept when the reported value is `c`, prepare
`v` fault-tolerantly (PPP and PCP) with the total number of faults. -/
theorem IsLogicalOrder.repProdQ_isFTPrep [Nonempty L] {U : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    {Ubar : Matrix L L ℂ} (hU : D.IsLogicalOrder r U Ubar)
    {A B : ℕ → Matrix (∀ i, X i) (∀ i, X i) ℂ} {sA sB : ℕ → ℕ} {oA : ℕ → ZMod r}
    (hA : ∀ i ≤ 2 * t, IsQuditRound U (sA i) (oA i) (A i))
    (hB : ∀ j < 2 * t, D.IsFTEC (B j) (sB j)) {B₀ : Matrix (∀ i, X i) (∀ i, X i) ℂ} {f₀ : ℕ}
    (hB₀ : D.IsFTEC B₀ f₀) {v : L → ℂ}
    (hv : ∀ y, ∃ a : ℂ, eigProj Ubar (qmaj t oA) *ᵥ y = a • v) (ψ : (∀ i, X i) → ℂ) :
    D.IsFTPrep v (repProd A B (2 * t) *ᵥ (B₀ *ᵥ ψ))
      (f₀ + (∑ i ∈ range (2 * t + 1), sA i + ∑ j ∈ range (2 * t), sB j)) :=
  isFTPrep_of_forall_mul_enc (fun hs _ hE => hU.repProdQ_mul_enc hA hB hs hE) hv hB₀ ψ

/-- **Lemma 13.5, deterministic, for a logical operator of order `r`**: if the logical
correction `U_c` maps the eigenspace of the reported value into `ℂ v`, then an EC branch, the
rounds and a fault-tolerant gate branch for `U_c` prepare `v`, whatever the outcomes. -/
theorem IsLogicalOrder.repProdQ_correct_isFTPrep [Nonempty L]
    {U : Matrix (∀ i, X i) (∀ i, X i) ℂ} {Ubar : Matrix L L ℂ} (hU : D.IsLogicalOrder r U Ubar)
    {A B : ℕ → Matrix (∀ i, X i) (∀ i, X i) ℂ} {sA sB : ℕ → ℕ} {oA : ℕ → ZMod r}
    (hA : ∀ i ≤ 2 * t, IsQuditRound U (sA i) (oA i) (A i))
    (hB : ∀ j < 2 * t, D.IsFTEC (B j) (sB j)) {Uc : Matrix L L ℂ}
    {Cop : Matrix (∀ i, X i) (∀ i, X i) ℂ} {sC : ℕ} (hC : D.IsFTGate Uc Cop sC)
    {B₀ : Matrix (∀ i, X i) (∀ i, X i) ℂ} {f₀ : ℕ} (hB₀ : D.IsFTEC B₀ f₀) {v : L → ℂ}
    (hv : ∀ y, ∃ a : ℂ, Uc *ᵥ (eigProj Ubar (qmaj t oA) *ᵥ y) = a • v) (ψ : (∀ i, X i) → ℂ) :
    D.IsFTPrep v (Cop *ᵥ (repProd A B (2 * t) *ᵥ (B₀ *ᵥ ψ)))
      (f₀ + ((∑ i ∈ range (2 * t + 1), sA i + ∑ j ∈ range (2 * t), sB j) + sC)) := by
  rw [Matrix.mulVec_mulVec]
  refine isFTPrep_of_forall_mul_enc (P := Uc * eigProj Ubar (qmaj t oA)) (fun hs E hE => ?_)
    (fun y => by rw [← Matrix.mulVec_mulVec]; exact hv y) hB₀ ψ
  obtain ⟨G, hG, hY⟩ := hU.repProdQ_mul_enc hA hB (by omega) hE
  obtain ⟨G', hG', hY'⟩ := hC.exists_mul_enc D (by omega) hG
  refine ⟨G', by rw [← add_assoc]; exact hG', ?_⟩
  calc Cop * repProd A B (2 * t) * E * D.enc.toMatrix
      = Cop * (repProd A B (2 * t) * E * D.enc.toMatrix) := by simp only [Matrix.mul_assoc]
    _ = Cop * G * D.enc.toMatrix * eigProj Ubar (qmaj t oA) := by
        rw [hY]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hY']; simp only [Matrix.mul_assoc]

end IdealDecoder

end OrderR

end QCode

/-! ### Several operators of orders `r` in sequence -/

namespace QCode

namespace IdealDecoder

section BlocksQ

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)] {C : QCode (∀ i, X i)} {t : ℕ} {L : Type} [Fintype L] [DecidableEq L]
  {D : IdealDecoder C t L} {r : ℕ} [NeZero r]

variable (oA : ℕ → ℕ → ZMod r) (Ubar : ℕ → Matrix L L ℂ)

/-- The logical projector onto the reported values of the first `k` blocks of qudit cat-state
measurements: `Π̄_{k-1} ⋯ Π̄_0`, `Π̄_a` the spectral projector of `Ū_a` for `ω^{qmaj t (oA a)}`. -/
noncomputable def blockProjQ (t k : ℕ) : Matrix L L ℂ :=
  descProd (fun a => eigProj (Ubar a) (qmaj t (oA a))) k

variable {oA Ubar}

/-- **The repeated measurements of several logical operators of order `r` in sequence are a
corrupted encoder followed by the product of the spectral projectors** (Lemma 13.5 for a state
fixed by several Clifford operators of order `r`). The blocks are those of
`QCode.IdealDecoder.measBlocks`. -/
theorem measBlocksQ_mul_enc [Nonempty L] {A B : ℕ → ℕ → Matrix (∀ i, X i) (∀ i, X i) ℂ}
    {sA sB : ℕ → ℕ → ℕ} {U : ℕ → Matrix (∀ i, X i) (∀ i, X i) ℂ} {k : ℕ}
    (hU : ∀ a < k, D.IsLogicalOrder r (U a) (Ubar a))
    (hA : ∀ a < k, ∀ i ≤ 2 * t, IsQuditRound (U a) (sA a i) (oA a i) (A a i))
    (hB : ∀ a < k, ∀ j < 2 * t, D.IsFTEC (B a j) (sB a j)) {w₀ : ℕ}
    (hrs : w₀ + blockFaults sA sB t k ≤ t) {E : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    (hE : E ∈ ManyBody.weightAtMostOperators X w₀) :
    ∃ G ∈ ManyBody.weightAtMostOperators X (w₀ + blockFaults sA sB t k),
      measBlocks A B t k * E * D.enc.toMatrix = G * D.enc.toMatrix * blockProjQ oA Ubar t k := by
  induction k with
  | zero =>
    refine ⟨E, by simpa [blockFaults] using hE, ?_⟩
    simp [measBlocks, blockProjQ, descProd]
  | succ k ih =>
    have hsplit : blockFaults sA sB t (k + 1) = blockFaults sA sB t k +
        (∑ i ∈ range (2 * t + 1), sA k i + ∑ j ∈ range (2 * t), sB k j) := by
      simp [blockFaults, Finset.sum_range_succ]
    obtain ⟨G, hG, hY⟩ := ih (fun a ha => hU a (by omega)) (fun a ha => hA a (by omega))
      (fun a ha => hB a (by omega)) (by omega)
    obtain ⟨G', hG', hY'⟩ := (hU k (by omega)).repProdQ_mul_enc (hA k (by omega))
      (hB k (by omega)) (by omega) hG
    refine ⟨G', by rw [hsplit, ← add_assoc]; exact hG', ?_⟩
    change repProd (A k) (B k) (2 * t) * measBlocks A B t k * E * D.enc.toMatrix =
      G' * D.enc.toMatrix * (eigProj (Ubar k) (qmaj t (oA k)) * blockProjQ oA Ubar t k)
    calc repProd (A k) (B k) (2 * t) * measBlocks A B t k * E * D.enc.toMatrix
        = repProd (A k) (B k) (2 * t) * (measBlocks A B t k * E * D.enc.toMatrix) := by
          simp only [Matrix.mul_assoc]
      _ = repProd (A k) (B k) (2 * t) * G * D.enc.toMatrix * blockProjQ oA Ubar t k := by
          rw [hY]
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hY']
          simp only [Matrix.mul_assoc]

/-- The spectral projectors of commuting operators commute. -/
theorem eigProj_comm {P Q : Matrix L L ℂ} (h : P * Q = Q * P) (b c : ZMod r) :
    eigProj P b * eigProj Q c = eigProj Q c * eigProj P b := by
  have hc : Commute P Q := h
  rw [eigProj, eigProj]
  have hpq : ∀ x y : ZMod r, Commute (zpowMod P x) (zpowMod Q y) := fun x y => hc.pow_pow _ _
  exact (Commute.smul_left (Commute.smul_right (Commute.sum_left _ _ _ fun x _ =>
    Commute.sum_right _ _ _ fun y _ => ((hpq x y).smul_left _).smul_right _) _) _).eq

/-- **The MCP for the measurements of several commuting logical operators of order `r` in
sequence**, with the total number of faults. -/
theorem measBlocksQ_isFTMeas [Nonempty L] {A B : ℕ → ℕ → Matrix (∀ i, X i) (∀ i, X i) ℂ}
    {sA sB : ℕ → ℕ → ℕ} {U : ℕ → Matrix (∀ i, X i) (∀ i, X i) ℂ} {k : ℕ}
    (hU : ∀ a < k, D.IsLogicalOrder r (U a) (Ubar a))
    (hcomm : ∀ a < k, ∀ b < k, Ubar a * Ubar b = Ubar b * Ubar a)
    (hA : ∀ a < k, ∀ i ≤ 2 * t, IsQuditRound (U a) (sA a i) (oA a i) (A a i))
    (hB : ∀ a < k, ∀ j < 2 * t, D.IsFTEC (B a j) (sB a j)) :
    D.IsFTMeas (blockProjQ oA Ubar t k) (measBlocks A B t k) (blockFaults sA sB t k) := by
  have hidem : blockProjQ oA Ubar t k * blockProjQ oA Ubar t k = blockProjQ oA Ubar t k :=
    descProd_idem (fun a ha => (hU a ha).eigProj_mul_self _)
      fun a ha b hb => eigProj_comm (hcomm a ha b hb) _ _
  intro w hw
  refine D.measCorrect_of_forall (by omega) fun E hE => ?_
  obtain ⟨G, -, hY⟩ := measBlocksQ_mul_enc hU hA hB hw hE
  rw [hY, Matrix.mul_assoc, hidem]

/-- **Lemma 13.5, post-selected, for a state fixed by several Clifford operators of orders
`r`**: if `v` spans the joint eigenspace of the reported values, an EC branch on any input
followed by the blocks prepares `v` fault-tolerantly. -/
theorem measBlocksQ_isFTPrep [Nonempty L] {A B : ℕ → ℕ → Matrix (∀ i, X i) (∀ i, X i) ℂ}
    {sA sB : ℕ → ℕ → ℕ} {U : ℕ → Matrix (∀ i, X i) (∀ i, X i) ℂ} {k : ℕ}
    (hU : ∀ a < k, D.IsLogicalOrder r (U a) (Ubar a))
    (hA : ∀ a < k, ∀ i ≤ 2 * t, IsQuditRound (U a) (sA a i) (oA a i) (A a i))
    (hB : ∀ a < k, ∀ j < 2 * t, D.IsFTEC (B a j) (sB a j))
    {B₀ : Matrix (∀ i, X i) (∀ i, X i) ℂ} {f₀ : ℕ} (hB₀ : D.IsFTEC B₀ f₀) {v : L → ℂ}
    (hv : ∀ y, ∃ a : ℂ, blockProjQ oA Ubar t k *ᵥ y = a • v) (ψ : (∀ i, X i) → ℂ) :
    D.IsFTPrep v (measBlocks A B t k *ᵥ (B₀ *ᵥ ψ)) (f₀ + blockFaults sA sB t k) :=
  isFTPrep_of_forall_mul_enc (fun hs _ hE => measBlocksQ_mul_enc hU hA hB hs hE) hv hB₀ ψ

/-- **Lemma 13.5, deterministic, for several Clifford operators of orders `r`**: a logical
correction `U_c` mapping the joint eigenspace of the reported values into `ℂ v`, implemented by
a fault-tolerant gate branch, makes the gadget prepare `v` whatever the outcomes. -/
theorem measBlocksQ_correct_isFTPrep [Nonempty L]
    {A B : ℕ → ℕ → Matrix (∀ i, X i) (∀ i, X i) ℂ} {sA sB : ℕ → ℕ → ℕ}
    {U : ℕ → Matrix (∀ i, X i) (∀ i, X i) ℂ} {k : ℕ}
    (hU : ∀ a < k, D.IsLogicalOrder r (U a) (Ubar a))
    (hA : ∀ a < k, ∀ i ≤ 2 * t, IsQuditRound (U a) (sA a i) (oA a i) (A a i))
    (hB : ∀ a < k, ∀ j < 2 * t, D.IsFTEC (B a j) (sB a j)) {Uc : Matrix L L ℂ}
    {Cop : Matrix (∀ i, X i) (∀ i, X i) ℂ} {sC : ℕ} (hC : D.IsFTGate Uc Cop sC)
    {B₀ : Matrix (∀ i, X i) (∀ i, X i) ℂ} {f₀ : ℕ} (hB₀ : D.IsFTEC B₀ f₀) {v : L → ℂ}
    (hv : ∀ y, ∃ a : ℂ, Uc *ᵥ (blockProjQ oA Ubar t k *ᵥ y) = a • v) (ψ : (∀ i, X i) → ℂ) :
    D.IsFTPrep v (Cop *ᵥ (measBlocks A B t k *ᵥ (B₀ *ᵥ ψ)))
      (f₀ + (blockFaults sA sB t k + sC)) := by
  rw [Matrix.mulVec_mulVec]
  refine isFTPrep_of_forall_mul_enc (P := Uc * blockProjQ oA Ubar t k) (fun hs E hE => ?_)
    (fun y => by rw [← Matrix.mulVec_mulVec]; exact hv y) hB₀ ψ
  obtain ⟨G, hG, hY⟩ := measBlocksQ_mul_enc hU hA hB (by omega) hE
  obtain ⟨G', hG', hY'⟩ := hC.exists_mul_enc D (by omega) hG
  refine ⟨G', by rw [← add_assoc]; exact hG', ?_⟩
  calc Cop * measBlocks A B t k * E * D.enc.toMatrix
      = Cop * (measBlocks A B t k * E * D.enc.toMatrix) := by simp only [Matrix.mul_assoc]
    _ = Cop * G * D.enc.toMatrix * blockProjQ oA Ubar t k := by
        rw [hY]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hY']; simp only [Matrix.mul_assoc]

end BlocksQ

end IdealDecoder

end QCode

/-! ### The qudit cat-state round as a Hilbert-space circuit -/

namespace QuditCat

open QCode

variable {r : ℕ} [NeZero r]

/-- The amplitude `⟨μ| F† |c⟩ = ω^{-μ c} / √r` of the readout of a cat qudit after the inverse
Fourier transform. -/
noncomputable def qAmp (μ c : ZMod r) : ℂ := ((Real.sqrt r : ℝ) : ℂ)⁻¹ * ω (-(μ * c))

variable (r) in
/-- **The controlled gate `C−W` of eq. (13.19)** on a data qubit and a cat qudit (the pair
`(data, cat)`): `|x⟩ ⊗ |c⟩ ↦ W^c |x⟩ ⊗ |c⟩`. -/
def ctrlW (w : Matrix F2 F2 ℂ) : Matrix (F2 × ZMod r) (F2 × ZMod r) ℂ :=
  Matrix.of fun p q => if p.2 = q.2 then zpowMod w q.2 p.1 q.1 else 0

/-- Bringing in a cat qudit in the state `v` next to a data qubit: `|x⟩ ↦ |x⟩ ⊗ v`. -/
def catIn (v : ZMod r → ℂ) : Matrix (F2 × ZMod r) F2 ℂ :=
  Matrix.of fun p y => if p.1 = y then v p.2 else 0

/-- **The readout of a cat qudit** with result `μ` after the inverse Fourier transform, the data
qubit untouched: `|x⟩ ⊗ |c⟩ ↦ ⟨μ|F†|c⟩ |x⟩`. -/
noncomputable def catOut (μ : ZMod r) : Matrix F2 (F2 × ZMod r) ℂ :=
  Matrix.of fun y p => if p.1 = y then qAmp μ p.2 else 0

/-- An operator `M` on the cat qudit of a pair. -/
def onCat (M : Matrix (ZMod r) (ZMod r) ℂ) : Matrix (F2 × ZMod r) (F2 × ZMod r) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then M p.2 q.2 else 0

omit [NeZero r] in
theorem onCat_one : onCat (1 : Matrix (ZMod r) (ZMod r) ℂ) = 1 := by
  ext p q
  simp only [onCat, Matrix.of_apply, Matrix.one_apply, Prod.ext_iff]
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;> simp [h1, h2]

/-- **An undisturbed site**: the readout after `C−W` on the cat basis state `|b⟩` acts on the
data qubit as `⟨μ|F†|b⟩ W^b`. -/
theorem catOut_ctrlW_catIn (μ b : ZMod r) (w : Matrix F2 F2 ℂ) :
    catOut μ * ctrlW r w * catIn (Pi.single b 1) = qAmp μ b • zpowMod w b := by
  ext y y'
  simp only [Matrix.mul_apply, catOut, ctrlW, catIn, Matrix.of_apply, Fintype.sum_prod_type,
    Matrix.smul_apply, smul_eq_mul, Pi.single_apply]
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Finset.sum_ite_irrel, Finset.sum_const_zero]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Bringing in the cat register in the state `γ` next to the data block. -/
def catEmbed (γ : (ι → ZMod r) → ℂ) : Matrix (ι → F2 × ZMod r) (ι → F2) ℂ :=
  Matrix.of fun σ x => if (fun i => (σ i).1) = x then γ (fun i => (σ i).2) else 0

omit [NeZero r] [DecidableEq ι] in
theorem catEmbed_add (γ γ' : (ι → ZMod r) → ℂ) :
    catEmbed (γ + γ') = catEmbed γ + catEmbed γ' := by
  ext σ x
  simp only [catEmbed, Matrix.of_apply, Matrix.add_apply, Pi.add_apply]
  split_ifs <;> simp

omit [NeZero r] [DecidableEq ι] in
theorem catEmbed_smul (c : ℂ) (γ : (ι → ZMod r) → ℂ) : catEmbed (c • γ) = c • catEmbed γ := by
  ext σ x
  simp only [catEmbed, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply]
  split_ifs <;> simp

omit [NeZero r] [DecidableEq ι] in
/-- A product cat state is brought in site by site. -/
theorem catEmbed_blockVec (v : ι → ZMod r → ℂ) :
    catEmbed (blockVec v) = Matrix.piKronecker fun i => catIn (v i) := by
  ext σ x
  simp only [catEmbed, catIn, Matrix.of_apply, Matrix.piKronecker_apply, blockVec_apply]
  by_cases h : (fun i => (σ i).1) = x
  · simp only [h, ↓reduceIte]
    exact Finset.prod_congr rfl fun i _ => by simp [← congrFun h i]
  · simp only [h, ↓reduceIte]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm

variable (ι r) in
/-- **The qudit cat state** `∑_b |b b … b⟩` (unnormalized). -/
noncomputable def catVec : (ι → ZMod r) → ℂ := ∑ b : ZMod r, Pi.single (fun _ => b) 1

variable (ι r) in
/-- The code of the qudit cat state: its multiples. Its `s`-filter consists of the cat states
with errors on at most `s` cat qudits (a verified cat prepared with at most `s` faults). -/
noncomputable def catCode : QCode (ι → ZMod r) :=
  Submodule.span ℂ {catVec r ι}

omit [DecidableEq ι] in
theorem catVec_eq_sum_blockVec :
    catVec r ι = ∑ b : ZMod r, blockVec (fun _ : ι => (Pi.single b 1 : ZMod r → ℂ)) := by
  simp only [catVec, blockVec_single]

/-- **The Kraus operator of one round of the qudit cat-state measurement of `⨂ W i`**
(Gottesman, Lemma 13.5, eq. (13.19)), for the record `m` of the cat readouts: the cat register in
the state `γ` is brought in, the gate `C−W_i` acts on data qubit `i` and cat qudit `i`, followed
by a fault operator `G i` on these two systems, then a fault operator `M i` on cat qudit `i`,
then the inverse Fourier transform and the readout with result `m i`. The reported value is
`∑ m`. A fault-free location carries the identity. -/
noncomputable def round (W : ι → Matrix F2 F2 ℂ) (γ : (ι → ZMod r) → ℂ)
    (G : ι → Matrix (F2 × ZMod r) (F2 × ZMod r) ℂ) (M : ι → Matrix (ZMod r) (ZMod r) ℂ)
    (m : ι → ZMod r) : Matrix (ι → F2) (ι → F2) ℂ :=
  Matrix.piKronecker (fun i => catOut (m i)) * Matrix.piKronecker (fun i => onCat (M i)) *
    Matrix.piKronecker G * Matrix.piKronecker (fun i => ctrlW r (W i)) * catEmbed γ

/-- The round as a linear function of the cat state. -/
noncomputable def roundLin (W : ι → Matrix F2 F2 ℂ) (G : ι → Matrix (F2 × ZMod r) (F2 × ZMod r) ℂ)
    (M : ι → Matrix (ZMod r) (ZMod r) ℂ) (m : ι → ZMod r) :
    ((ι → ZMod r) → ℂ) →ₗ[ℂ] Matrix (ι → F2) (ι → F2) ℂ where
  toFun γ := round W γ G M m
  map_add' γ γ' := by rw [round, round, round, catEmbed_add, Matrix.mul_add]
  map_smul' c γ := by rw [round, round, catEmbed_smul, Matrix.mul_smul]; rfl

/-- `W^{-b} W^b = 1` for `W^r = 1`. -/
theorem zpowMod_neg_mul {w : Matrix F2 F2 ℂ} (hw : w ^ r = 1) (b : ZMod r) :
    zpowMod w (-b) * zpowMod w b = 1 := by
  rw [← zpowMod_add hw, neg_add_cancel, zpowMod_zero]

/-- **The algebra of a round**: a sum over the cat value `b` of product operators which, off a
set `T` of sites, are `h b i • W i ^ b`, is `∑_b F_b (⨂ W)^b` with `F_b` supported on `T`. -/
theorem sum_piKron_eq {W : ι → Matrix F2 F2 ℂ} (hW : ∀ i, W i ^ r = 1)
    (A : ZMod r → ι → Matrix F2 F2 ℂ) (h : ZMod r → ι → ℂ) (T : Finset ι)
    (hA : ∀ b, ∀ i ∉ T, A b i = h b i • zpowMod (W i) b) :
    ∑ b, Matrix.piKronecker (A b) =
      ∑ b, Matrix.piKronecker (fun i => if i ∈ T then A b i * zpowMod (W i) (-b) else h b i • 1) *
        zpowMod (Matrix.piKronecker W) b := by
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [zpowMod, ← CliffordMeasurement.piKron_pow, Matrix.piKronecker_mul]
  congr 1
  funext i
  split_ifs with hi
  · rw [Matrix.mul_assoc, ← zpowMod, zpowMod_neg_mul (hW i), Matrix.mul_one]
  · rw [Matrix.smul_mul, Matrix.one_mul, hA b i hi, zpowMod]

/-- **One round with a cat state having errors on the sites `S`** (a product operator `⨂ N i`,
`N i = 1` off `S`, applied to the qudit cat state), gate faults on the sites `T` and cat faults
on the sites `T'`, is a round of the measurement of `⨂ W i` with `#S + #T + #T'` faults reporting
`∑ m`. -/
theorem round_piKron_catVec {W : ι → Matrix F2 F2 ℂ} (hW : ∀ i, W i ^ r = 1) (m : ι → ZMod r)
    {S : Finset ι} (N : ι → Matrix (ZMod r) (ZMod r) ℂ) (hN : ∀ i ∉ S, N i = 1) {T : Finset ι}
    {G : ι → Matrix (F2 × ZMod r) (F2 × ZMod r) ℂ} (hG : ∀ i ∉ T, G i = 1) {T' : Finset ι}
    {M : ι → Matrix (ZMod r) (ZMod r) ℂ} (hM : ∀ i ∉ T', M i = 1) :
    IsQuditRound (Matrix.piKronecker W) (S.card + T.card + T'.card) (∑ i, m i)
      (round W (Matrix.piKronecker N *ᵥ catVec r ι) G M m) := by
  set T₀ := S ∪ T ∪ T'
  set A : ZMod r → ι → Matrix F2 F2 ℂ := fun b i =>
    catOut (m i) * onCat (M i) * G i * ctrlW r (W i) * catIn (N i *ᵥ Pi.single b 1)
  have hround : round W (Matrix.piKronecker N *ᵥ catVec r ι) G M m = ∑ b, Matrix.piKronecker
      (A b) := by
    rw [catVec_eq_sum_blockVec, Matrix.mulVec_sum]
    change roundLin W G M m _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    change round W _ G M m = _
    rw [piKron_mulVec_blockVec, round, catEmbed_blockVec, Matrix.piKronecker_mul,
        Matrix.piKronecker_mul,
      Matrix.piKronecker_mul, Matrix.piKronecker_mul]
  have hA : ∀ b, ∀ i ∉ T₀, A b i = qAmp (m i) b • zpowMod (W i) b := by
    intro b i hi
    have hiS : i ∉ S := fun h => hi (by simp [T₀, h])
    have hiT : i ∉ T := fun h => hi (by simp [T₀, h])
    have hiT' : i ∉ T' := fun h => hi (by simp [T₀, h])
    simp only [A, hN i hiS, hG i hiT, hM i hiT', onCat_one, Matrix.mul_one, Matrix.one_mulVec]
    exact catOut_ctrlW_catIn (m i) b (W i)
  have hcard : T₀.card ≤ S.card + T.card + T'.card :=
    (Finset.card_union_le _ _).trans (by have := Finset.card_union_le S T; omega)
  rw [hround, sum_piKron_eq hW A (fun b i => qAmp (m i) b) T₀ hA]
  refine ⟨_, fun b => ManyBody.weightAtMostOperators_mono hcard
      (CliffordCat.piKron_ite_smul_mem_siteErrors _ _ _),
    rfl, fun h0 b => ?_⟩
  have hT₀ : T₀ = ∅ := by
    rw [← Finset.card_eq_zero]
    omega
  simp only [hT₀, Finset.notMem_empty, ↓reduceIte]
  rw [piKronecker_smul_one, piKronecker_smul_one, smul_smul]
  congr 1
  simp only [qAmp, mul_zero, neg_zero, AddChar.map_zero_eq_one, mul_one, Finset.prod_mul_distrib,
    ← AddChar.map_sum_eq_prod, Finset.sum_mul, Finset.sum_neg_distrib]
  ring

/-- **One round with a qudit cat state passing the `s`-filter of the cat code** (for example a
verified cat with `s` faults), gate faults on the sites `T` and cat faults on the sites `T'`, is
a round of the measurement of `⨂ W i` with `s + #T + #T'` faults reporting `∑ m`. -/
theorem round_isQuditRound {W : ι → Matrix F2 F2 ℂ} (hW : ∀ i, W i ^ r = 1) (m : ι → ZMod r)
    {s : ℕ} {γ : (ι → ZMod r) → ℂ}
    (hγ : γ ∈ filterSpace (X := fun _ : ι => ZMod r) (catCode r ι) s)
    {T : Finset ι} {G : ι → Matrix (F2 × ZMod r) (F2 × ZMod r) ℂ} (hG : ∀ i ∉ T, G i = 1)
    {T' : Finset ι} {M : ι → Matrix (ZMod r) (ZMod r) ℂ} (hM : ∀ i ∉ T', M i = 1) :
    IsQuditRound (Matrix.piKronecker W) (s + T.card + T'.card) (∑ i, m i) (round W γ G M m) := by
  set P := (quditRoundSpace (X := fun _ : ι => F2) (Matrix.piKronecker W) (s + T.card + T'.card)
    (∑ i, m i)).comap (roundLin W G M m)
  let ev : Matrix (ι → ZMod r) (ι → ZMod r) ℂ →ₗ[ℂ] ((ι → ZMod r) → ℂ) :=
    { toFun := fun E => E *ᵥ catVec r ι
      map_add' := fun E E' => Matrix.add_mulVec E E' _
      map_smul' := fun c E => Matrix.smul_mulVec c E _ }
  have hgen : ManyBody.weightAtMostOperators (fun _ : ι => ZMod r) s ≤ P.comap ev := by
    refine iSup_le fun S => ?_
    rw [ManyBody.supportedOperators_toSubmodule_eq_span, Submodule.span_le]
    rintro _ ⟨B, hB, rfl⟩
    rw [show B = fun i => if i ∈ S.val then B i else 1 from
      funext fun i => (ite_eq_left_iff.2 fun hi => (hB i hi).symm).symm]
    exact (round_piKron_catVec hW m (S := S.val) (fun i => if i ∈ S.val then B i else 1)
      (fun i hi => by simp [hi]) hG hM).mono (s' := s + T.card + T'.card)
      (by have := S.property; omega)
  have hle : filterSpace (X := fun _ : ι => ZMod r) (catCode r ι) s ≤ P := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨E, hE, ψ, hψ, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hψ
    rw [Matrix.mulVec_smul]
    exact P.smul_mem a (hgen hE)
  exact hle hγ

/-- The fault-free qudit cat state passes the `0`-filter of the cat code. -/
theorem catVec_mem_filterSpace :
    catVec r ι ∈ filterSpace (X := fun _ : ι => ZMod r) (catCode r ι) 0 := by
  have h : catVec r ι = (1 : Matrix (ι → ZMod r) (ι → ZMod r) ℂ) *ᵥ catVec r ι := by simp
  rw [h]
  exact mulVec_mem_filterSpace (ManyBody.one_mem_weightAtMostOperators 0) (Submodule.subset_span
      rfl)

end QuditCat

/-! ### Transversal operators of order `r` -/

section Transversal

open QCode

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **A product operator `⨂ P_i` followed by `⨂ Q_i` with `P_i Q_i = 1` conjugates errors into
errors of the same support.** -/
theorem piKron_mul_mul_piKron_mem_siteErrors {P Q : ι → Matrix F2 F2 ℂ}
    (hPQ : ∀ i, P i * Q i = 1) {w : ℕ} {E : Matrix (ι → F2) (ι → F2) ℂ}
    (hE : E ∈ ManyBody.weightAtMostOperators (fun _ : ι => F2) w) :
    Matrix.piKronecker P * E * Matrix.piKronecker Q ∈ ManyBody.weightAtMostOperators (fun _ : ι =>
        F2) w := by
  let φ : Matrix (ι → F2) (ι → F2) ℂ →ₗ[ℂ] Matrix (ι → F2) (ι → F2) ℂ :=
    { toFun := fun E => Matrix.piKronecker P * E * Matrix.piKronecker Q
      map_add' := fun E F => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c E => by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }
  have h : ManyBody.weightAtMostOperators (fun _ : ι => F2) w ≤ (ManyBody.weightAtMostOperators
      (fun _ : ι => F2) w).comap φ := by
    refine iSup_le fun S => ?_
    rw [ManyBody.supportedOperators_toSubmodule_eq_span, Submodule.span_le]
    rintro _ ⟨B, hB, rfl⟩
    rw [show B = fun i => if i ∈ S.val then B i else 1 from
      funext fun i => (ite_eq_left_iff.2 fun hi => (hB i hi).symm).symm]
    change Matrix.piKronecker P * Matrix.piKronecker (fun i => if i ∈ S.val then B i else 1) *
      Matrix.piKronecker Q ∈ ManyBody.weightAtMostOperators (fun _ : ι => F2) w
    rw [Matrix.piKronecker_mul, Matrix.piKronecker_mul]
    have he : (fun i => P i * (if i ∈ S.val then B i else 1) * Q i) =
        fun i => if i ∈ S.val then P i * B i * Q i else 1 := by
      funext i
      split_ifs
      · rfl
      · rw [Matrix.mul_one, hPQ]
    rw [he]
    exact ((show ManyBody.IsSupportedOn (piKronecker fun i ↦ if i ∈ S.val then _ else 1) S.val from
        ManyBody.piKronecker_mem_supportedOperators fun _ hi ↦ ite_eq_right
            hi)).mem_weightAtMostOperators
            S.property
  exact h hE

variable {r : ℕ} [NeZero r] {C : QCode (ι → F2)} {t : ℕ} {L : Type} [Fintype L] [DecidableEq L]

/-- **A transversal operator `⨂ W_i` with `W_i^r = 1` implementing a logical operator `Ū` is a
logical operator of order `r`** for every ideal decoder (in particular `Ū^r = 1`). -/
theorem QCode.IdealDecoder.isLogicalOrder_piKron {D : IdealDecoder C t L}
    {W : ι → Matrix F2 F2 ℂ} (hW : ∀ i, W i ^ r = 1) {Ubar : Matrix L L ℂ}
    (hU : Matrix.piKronecker W * D.enc.toMatrix = D.enc.toMatrix * Ubar) :
    D.IsLogicalOrder r (Matrix.piKronecker W) Ubar := by
  have hpow : ∀ k : ℕ, Matrix.piKronecker W ^ k * D.enc.toMatrix = D.enc.toMatrix * Ubar ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, hU, Matrix.mul_assoc, ← pow_succ']
  have hr1 : Matrix.piKronecker W ^ r = 1 := by
    rw [← CliffordMeasurement.piKron_pow]
    simp only [hW]
    exact Matrix.piKronecker_one
  have hr : r - 1 + 1 = r := Nat.sub_add_cancel (NeZero.one_le)
  have hinv : ∀ i, W i * W i ^ (r - 1) = 1 := fun i => by rw [← pow_succ', hr, hW]
  have hinv' : Matrix.piKronecker (fun i => W i ^ (r - 1)) * Matrix.piKronecker W = 1 := by
    rw [Matrix.piKronecker_mul]
    simp only [← pow_succ, hr, hW]
    exact Matrix.piKronecker_one
  refine ⟨?_, hU, fun w _ G hG => ?_⟩
  · have h := hpow r
    rw [hr1, Matrix.one_mul] at h
    calc Ubar ^ r = D.enc.toMatrixᴴ * (D.enc.toMatrix * Ubar ^ r) := by
          rw [← Matrix.mul_assoc, D.enc.isometry, Matrix.one_mul]
      _ = 1 := by rw [← h, D.enc.isometry]
  · refine ⟨Matrix.piKronecker W * G * Matrix.piKronecker (fun i => W i ^ (r - 1)),
      piKron_mul_mul_piKron_mem_siteErrors hinv hG, ?_⟩
    calc Matrix.piKronecker W * G * D.enc.toMatrix
        = Matrix.piKronecker W * G * (Matrix.piKronecker (fun i => W i ^ (r - 1)) *
            Matrix.piKronecker W) *
            D.enc.toMatrix := by rw [hinv', Matrix.mul_one]
      _ = Matrix.piKronecker W * G * Matrix.piKronecker (fun i => W i ^ (r - 1)) *
            (Matrix.piKronecker W * D.enc.toMatrix) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU]; simp only [Matrix.mul_assoc]

end Transversal

/-! ### Lemma 13.5 with qudit cat states for stabilizer codes -/

section Stabilizer

open QCode QuditCat

variable {ι lam κ : Type} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  [Fintype κ] [DecidableEq κ] {r : ℕ} [NeZero r]

/-- **Lemma 13.5 (measurement form) for a Clifford operator of order `r` of a stabilizer code.**
Let `⨂ W i` (`W i^r = 1`) be a transversal operator of a stabilizer code of distance at least
`2 t + 1` implementing the logical `Ū`. Run `2 t + 1` rounds of the qudit cat-state measurement
of `⨂ W i` (round `i`: a qudit cat state passing the `sc i`-filter, the gates `C−W_j`, arbitrary
operators `G i j` on the gates of the sites `T i` and `M i j` on the cat qudits of the sites
`T' i`, the inverse Fourier transforms, readout record `m i`), interleaved with `2 t` EC branches
`B j` with `sB j` faults, and report the plurality `qmaj` of the sums `∑ m i`. Every Kraus
operator satisfies the MCP for the spectral projector of `Ū` for `ω^{qmaj}`, with the total
number of faults. -/
theorem StabCode.Frame.catRoundsQ_isFTMeas {S : StabCode ι} (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) {t : ℕ}
    (hd : S.DistGE (2 * t + 1)) {W : ι → Matrix F2 F2 ℂ} (hW : ∀ i, W i ^ r = 1)
    {Ubar : Matrix (lam → F2) (lam → F2) ℂ}
    (hU : Matrix.piKronecker W * F.encoderMatrix z = F.encoderMatrix z * Ubar)
    {γ : ℕ → (ι → ZMod r) → ℂ} {sc : ℕ → ℕ}
    (hγ : ∀ i, γ i ∈ filterSpace (X := fun _ : ι => ZMod r) (catCode r ι) (sc i))
    {T T' : ℕ → Finset ι} {G : ℕ → ι → Matrix (F2 × ZMod r) (F2 × ZMod r) ℂ}
    (hG : ∀ i, ∀ j ∉ T i, G i j = 1) {M : ℕ → ι → Matrix (ZMod r) (ZMod r) ℂ}
    (hM : ∀ i, ∀ j ∉ T' i, M i j = 1) (m : ℕ → ι → ZMod r)
    {B : ℕ → Matrix (ι → F2) (ι → F2) ℂ} {sB : ℕ → ℕ}
    (hB : ∀ j < 2 * t, (F.toIdealDecoder z hMin hd).IsFTEC (B j) (sB j)) :
    (F.toIdealDecoder z hMin hd).IsFTMeas (eigProj Ubar (qmaj t fun i => ∑ j, m i j))
      (repProd (fun i => round W (γ i) (G i) (M i) (m i)) B (2 * t))
      (∑ i ∈ range (2 * t + 1), (sc i + (T i).card + (T' i).card) +
        ∑ j ∈ range (2 * t), sB j) :=
  (IdealDecoder.isLogicalOrder_piKron (D := F.toIdealDecoder z hMin hd) hW hU).repProdQ_isFTMeas
    (fun i _ => round_isQuditRound hW (m i) (hγ i) (hG i) (hM i)) hB

/-- **Lemma 13.5 (preparation form) for a Clifford operator of order `r` of a stabilizer code**:
an EC branch on any input, then the rounds of `StabCode.Frame.catRoundsQ_isFTMeas`, kept when the
reported value is `c` with `Π̄_c y ∈ ℂ v`, prepare `v` fault-tolerantly. -/
theorem StabCode.Frame.catRoundsQ_isFTPrep {S : StabCode ι} (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) {t : ℕ}
    (hd : S.DistGE (2 * t + 1)) {W : ι → Matrix F2 F2 ℂ} (hW : ∀ i, W i ^ r = 1)
    {Ubar : Matrix (lam → F2) (lam → F2) ℂ}
    (hU : Matrix.piKronecker W * F.encoderMatrix z = F.encoderMatrix z * Ubar)
    {γ : ℕ → (ι → ZMod r) → ℂ} {sc : ℕ → ℕ}
    (hγ : ∀ i, γ i ∈ filterSpace (X := fun _ : ι => ZMod r) (catCode r ι) (sc i))
    {T T' : ℕ → Finset ι} {G : ℕ → ι → Matrix (F2 × ZMod r) (F2 × ZMod r) ℂ}
    (hG : ∀ i, ∀ j ∉ T i, G i j = 1) {M : ℕ → ι → Matrix (ZMod r) (ZMod r) ℂ}
    (hM : ∀ i, ∀ j ∉ T' i, M i j = 1) (m : ℕ → ι → ZMod r)
    {B : ℕ → Matrix (ι → F2) (ι → F2) ℂ} {sB : ℕ → ℕ}
    (hB : ∀ j < 2 * t, (F.toIdealDecoder z hMin hd).IsFTEC (B j) (sB j))
    {B₀ : Matrix (ι → F2) (ι → F2) ℂ} {f₀ : ℕ} (hB₀ : (F.toIdealDecoder z hMin hd).IsFTEC B₀ f₀)
    {v : (lam → F2) → ℂ}
    (hv : ∀ y, ∃ a : ℂ, eigProj Ubar (qmaj t fun i => ∑ j, m i j) *ᵥ y = a • v)
    (ψ : (ι → F2) → ℂ) :
    (F.toIdealDecoder z hMin hd).IsFTPrep v
      (repProd (fun i => round W (γ i) (G i) (M i) (m i)) B (2 * t) *ᵥ (B₀ *ᵥ ψ))
      (f₀ + (∑ i ∈ range (2 * t + 1), (sc i + (T i).card + (T' i).card) +
        ∑ j ∈ range (2 * t), sB j)) :=
  (IdealDecoder.isLogicalOrder_piKron (D := F.toIdealDecoder z hMin hd) hW hU).repProdQ_isFTPrep
    (fun i _ => round_isQuditRound hW (m i) (hγ i) (hG i) (hM i)) hB hB₀ hv ψ

end Stabilizer

/-! ### Example: the transversal `S` of the Steane code, an operator of order `4` -/

namespace SteaneQuditCat

open QCode QuditCat SteaneMagicT SteaneMagicDet

/-- A geometric sum over `ℤ/r`: `∑_b x^b = 0` for `x^r = 1`, `x ≠ 1`. -/
theorem sum_pow_val_eq_zero {r : ℕ} [NeZero r] {x : ℂ} (hx : x ^ r = 1) (hx1 : x ≠ 1) :
    ∑ b : ZMod r, x ^ b.val = 0 := by
  have h : ∑ b : ZMod r, x ^ b.val = ∑ k ∈ range r, x ^ k := by
    refine Finset.sum_nbij (fun b : ZMod r => b.val) (fun b _ => Finset.mem_range.2 (ZMod.val_lt b))
      (fun a _ b _ hab => ZMod.val_injective r hab) (fun k hk => ?_) (fun _ _ => rfl)
    exact ⟨(k : ZMod r), Finset.mem_coe.2 (Finset.mem_univ _),
      ZMod.val_cast_of_lt (Finset.mem_range.1 hk)⟩
  rw [h, geom_sum_eq hx1, hx, sub_self, zero_div]

theorem phOne_pow (c : ℂ) (k : ℕ) : phOne c ^ k = phOne (c ^ k) := by
  rw [phOne, Matrix.diagonal_pow, phOne]
  congr 1
  funext b
  by_cases h : b = 0 <;> simp [h]

theorem phL_pow (c : ℂ) (k : ℕ) : phL c ^ k = phL (c ^ k) := by
  rw [phL, Matrix.diagonal_pow, phL]
  congr 1
  funext b
  by_cases h : b 0 = 0 <;> simp [h]

/-- The one-qubit `S = diag(1, i)` has order `4`. -/
theorem sOne_pow_four : phOne Complex.I ^ 4 = 1 := by
  rw [phOne_pow, Complex.I_pow_four, phOne_one]

/-- The logical `|0̄⟩` of one encoded qubit. -/
def zeroVec : (Fin 1 → F2) → ℂ := fun s => if s 0 = 0 then 1 else 0

/-- **The spectral projectors of `S̄† = diag(1, -i)`**, entrywise. -/
theorem eigProj_sDag_mulVec_apply (c : ZMod 4) (y : (Fin 1 → F2) → ℂ) (s : Fin 1 → F2) :
    (eigProj (phL (Complex.I ^ 3)) c *ᵥ y) s =
      (4 : ℂ)⁻¹ * (∑ b : ZMod 4, ω (-(c * b)) *
        (if s 0 = 0 then 1 else (Complex.I ^ 3) ^ b.val)) * y s := by
  simp only [eigProj, Matrix.smul_mulVec, Matrix.sum_mulVec, zpowMod, phL_pow, Pi.smul_apply,
    Finset.sum_apply, phL_mulVec_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

theorem iCube_pow_four : (Complex.I ^ 3) ^ 4 = 1 := by
  rw [← pow_mul, show 3 * 4 = 4 * 3 by rfl, pow_mul, Complex.I_pow_four, one_pow]

theorem iCube_ne_one : Complex.I ^ 3 ≠ 1 := by
  rw [show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring]
  intro h
  simpa using congrArg Complex.im h

/-- **The outcome `0` of the measurement of `S̄†` projects onto `|0̄⟩`.** -/
theorem eigProj_sDag_zero (y : (Fin 1 → F2) → ℂ) :
    eigProj (phL (Complex.I ^ 3)) (0 : ZMod 4) *ᵥ y = y (fun _ => 0) • zeroVec := by
  funext s
  rw [eigProj_sDag_mulVec_apply]
  simp only [zero_mul, neg_zero, AddChar.map_zero_eq_one, one_mul, Pi.smul_apply, zeroVec,
    smul_eq_mul]
  by_cases hs : s 0 = 0
  · have : s = fun _ => 0 := fin1_ext.2 hs
    subst this
    simp
  · simp only [hs, ↓reduceIte, sum_pow_val_eq_zero iCube_pow_four iCube_ne_one]
    ring

/-- **The outcomes `c ≠ 0` project onto `|1̄⟩`, which `X̄` maps to `|0̄⟩`.** -/
theorem xL_eigProj_sDag {c : ZMod 4} (hc : c ≠ 0) (y : (Fin 1 → F2) → ℂ) :
    xL *ᵥ (eigProj (phL (Complex.I ^ 3)) c *ᵥ y) =
      (eigProj (phL (Complex.I ^ 3)) c *ᵥ y) (fun _ => 1) • zeroVec := by
  have h11 : (1 : F2) + 1 = 0 := rfl
  funext s
  rw [xL_mulVec_apply]
  simp only [Pi.smul_apply, zeroVec, smul_eq_mul]
  rcases F2.eq_zero_or_eq_one (s 0) with hs | hs
  · simp only [hs, zero_add, ↓reduceIte, mul_one]
  · simp only [hs, h11, show (1 : F2) ≠ 0 by decide, ↓reduceIte, mul_zero]
    rw [eigProj_sDag_mulVec_apply]
    simp only [↓reduceIte, mul_one]
    have hsum : ∑ b : ZMod 4, ω (-(c * b)) = 0 := by
      have := sum_mulShift_ω (r := 4) (-c)
      simp only [neg_eq_zero, hc, ↓reduceIte] at this
      rw [← this]
      exact Finset.sum_congr rfl fun b _ => by ring_nf
    rw [hsum]
    ring

/-- The one-qubit `X` is unitary. -/
theorem xOne_mem_unitaryGroup : xOne ∈ Matrix.unitaryGroup F2 ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  have h11 : (1 : F2) + 1 = 0 := rfl
  have h01 : (0 : F2) ≠ 1 := by decide
  have hx : xOneᴴ = xOne := by
    ext a b
    simp only [Matrix.conjTranspose_apply, xOne, Matrix.of_apply]
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one b with rfl | rfl <;> simp [h11, h01, h01.symm]
  rw [hx]
  ext a b
  rw [Matrix.mul_apply, show (Finset.univ : Finset F2) = {0, 1} by decide,
    Finset.sum_pair (by decide)]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;> simp [xOne, h11]

variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Steane713.code.Frame (Fin 1) κ}
  {z : F.toLogicalFrame.ZeroState}

variable (hZ : F.zbar 0 = Steane713.logicalZ) (hX : F.xbar 0 = Steane713.logicalX)

omit [Fintype κ] [DecidableEq κ] in
include hZ hX in
/-- The transversal `S^⊗7` is the logical `S̄† = diag(1, i³)` of the Steane code. -/
theorem hU_sOne : Matrix.piKronecker (fun _ : Fin 7 => phOne Complex.I) * F.encoderMatrix z =
    F.encoderMatrix z * phL (Complex.I ^ 3) := by
  have h := transversal1_phOne_mul_encoderMatrix (z := z) hZ hX (c := Complex.I)
    Complex.I_pow_four
  rwa [FT.transversal1] at h

variable (F z) (hMin : F.IsMinWeight)

include hZ hX in
/-- **Lemma 13.5 with an order-`4` qudit cat state: the fault-tolerant measurement of the
logical `S̄†` of the Steane code** through the transversal `S^⊗7` (`S⁴ = 1`). Three rounds of the
qudit cat-state measurement (cat states passing the `sc i`-filter of the `4`-dimensional cat code,
arbitrary gate and cat faults) interleaved with two EC branches satisfy the MCP for the spectral
projector of `S̄†` for the reported value `qmaj`. -/
theorem sCat_isFTMeas {γ : ℕ → (Fin 7 → ZMod 4) → ℂ} {sc : ℕ → ℕ}
    (hγ : ∀ i, γ i ∈ filterSpace (X := fun _ : Fin 7 => ZMod 4) (catCode 4 (Fin 7)) (sc i))
    {T T' : ℕ → Finset (Fin 7)} {G : ℕ → Fin 7 → Matrix (F2 × ZMod 4) (F2 × ZMod 4) ℂ}
    (hG : ∀ i, ∀ j ∉ T i, G i j = 1) {M : ℕ → Fin 7 → Matrix (ZMod 4) (ZMod 4) ℂ}
    (hM : ∀ i, ∀ j ∉ T' i, M i j = 1) (m : ℕ → Fin 7 → ZMod 4)
    {B : ℕ → Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ} {sB : ℕ → ℕ}
    (hB : ∀ j < 2 * 1, (F.toIdealDecoder z hMin steane_distGE).IsFTEC (B j) (sB j)) :
    (F.toIdealDecoder z hMin steane_distGE).IsFTMeas
      (eigProj (phL (Complex.I ^ 3)) (qmaj 1 fun i => ∑ j, m i j))
      (repProd (fun i => round (fun _ => phOne Complex.I) (γ i) (G i) (M i) (m i)) B (2 * 1))
      (∑ i ∈ range (2 * 1 + 1), (sc i + (T i).card + (T' i).card) +
        ∑ j ∈ range (2 * 1), sB j) :=
  F.catRoundsQ_isFTMeas z hMin steane_distGE (fun _ => sOne_pow_four) (hU_sOne hZ hX) hγ hG hM m
    hB

include hZ hX in
/-- **A deterministic fault-tolerant preparation of `|0̄⟩` of the Steane code from the order-`4`
measurement of `S̄†`**: an EC branch on any input, three qudit cat-state rounds of `S^⊗7`, two EC
branches, then the transversal `X^⊗7` when the reported value is not `0` (followed by any error
on `s` qubits). The outcome `0` projects onto `|0̄⟩` and the outcomes `c ≠ 0` onto `|1̄⟩`. -/
theorem sCat_zero_isFTPrep {γ : ℕ → (Fin 7 → ZMod 4) → ℂ} {sc : ℕ → ℕ}
    (hγ : ∀ i, γ i ∈ filterSpace (X := fun _ : Fin 7 => ZMod 4) (catCode 4 (Fin 7)) (sc i))
    {T T' : ℕ → Finset (Fin 7)} {G : ℕ → Fin 7 → Matrix (F2 × ZMod 4) (F2 × ZMod 4) ℂ}
    (hG : ∀ i, ∀ j ∉ T i, G i j = 1) {M : ℕ → Fin 7 → Matrix (ZMod 4) (ZMod 4) ℂ}
    (hM : ∀ i, ∀ j ∉ T' i, M i j = 1) (m : ℕ → Fin 7 → ZMod 4)
    {B : ℕ → Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ} {sB : ℕ → ℕ}
    (hB : ∀ j < 2 * 1, (F.toIdealDecoder z hMin steane_distGE).IsFTEC (B j) (sB j))
    {B₀ : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ} {f₀ : ℕ}
    (hB₀ : (F.toIdealDecoder z hMin steane_distGE).IsFTEC B₀ f₀)
    {E : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ} {s : ℕ}
    (hE : E ∈ ManyBody.weightAtMostOperators (fun _ : Fin 7 => F2) s) (ψ : (Fin 7 → F2) → ℂ) :
    (F.toIdealDecoder z hMin steane_distGE).IsFTPrep zeroVec
      ((E * FT.transversal1 (fun _ => if qmaj 1 (fun i => ∑ j, m i j) = 0 then 1 else xOne)) *ᵥ
        (repProd (fun i => round (fun _ => phOne Complex.I) (γ i) (G i) (M i) (m i)) B (2 * 1) *ᵥ
          (B₀ *ᵥ ψ)))
      (f₀ + ((∑ i ∈ range (2 * 1 + 1), (sc i + (T i).card + (T' i).card) +
        ∑ j ∈ range (2 * 1), sB j) + s)) := by
  set c := qmaj 1 (fun i => ∑ j, m i j)
  have hL := IdealDecoder.isLogicalOrder_piKron (D := F.toIdealDecoder z hMin steane_distGE)
    (fun _ : Fin 7 => sOne_pow_four) (hU_sOne hZ hX)
  have hA := fun i (_ : i ≤ 2 * 1) => round_isQuditRound (fun _ : Fin 7 => sOne_pow_four) (m i)
    (hγ i) (hG i) (hM i)
  by_cases hc : c = 0
  · have hC : (F.toIdealDecoder z hMin steane_distGE).IsFTGate 1
        (E * FT.transversal1 (fun _ => if c = 0 then 1 else xOne)) s := by
      simp only [hc, ↓reduceIte]
      refine F.transversal1_isFTGate z hMin steane_distGE (fun _ => one_mem _) ?_ hE
      rw [FT.transversal1, Matrix.piKronecker_one, Matrix.one_mul, Matrix.mul_one]
    refine hL.repProdQ_correct_isFTPrep hA hB hC hB₀ (fun y => ?_) ψ
    rw [Matrix.one_mulVec, show qmaj 1 (fun i => ∑ j, m i j) = 0 from hc, eigProj_sDag_zero]
    exact ⟨_, rfl⟩
  · have hC : (F.toIdealDecoder z hMin steane_distGE).IsFTGate xL
        (E * FT.transversal1 (fun _ => if c = 0 then 1 else xOne)) s := by
      simp only [hc, ↓reduceIte]
      refine F.transversal1_isFTGate z hMin steane_distGE (fun _ => xOne_mem_unitaryGroup) ?_ hE
      rw [FT.transversal1]
      exact hU_xOne hZ hX
    exact hL.repProdQ_correct_isFTPrep hA hB hC hB₀ (fun y => ⟨_, xL_eigProj_sDag hc y⟩) ψ

end SteaneQuditCat
