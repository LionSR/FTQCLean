/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.Cat.EncodedQuditCat

/-!
# Rounds of a measurement described by their action on corrupted encoders

A round of the cat-state measurement of a transversal operator `U` is a sum `∑_b F_b U^b` with
errors `F_b` on few sites (`QCode.IsQuditRound`). A round built from a fault-tolerant gadget that
is not transversal (Gottesman, proof of Lemma 13.5, last part) has no such form: a fault inside
the gadget is not an error of small weight times a power of `U`. What the proof of Lemma 13.5
uses of a round is weaker, and is the definition of this file.

* `QCode.IdealDecoder.IsMeasRound`: on every eigenspace of the logical operator `Ū`, a round with
  `s` faults maps a corrupted encoder with `w` errors to a corrupted encoder with `s + w` errors
  (when `s + w ≤ t`), and a round without faults annihilates the eigenspaces of the values it does
  not report.
* `IsLogicalOrder.isMeasRound`: the rounds of `QCode.IsQuditRound` are rounds in this sense.
* `IsMeasRound.repProd_mul_enc`: `2 t + 1` rounds interleaved with error correction act on a
  corrupted encoder as the spectral projector of the reported value followed by an error whose
  weight is at most the number of faults; `IsMeasRound.repProd_isFTMeas`,
  `IsMeasRound.repProd_isFTPrep`, `IsMeasRound.repProd_correct_isFTPrep` are the measurement,
  the post-selected preparation and the deterministic preparation of Lemma 13.5.
* `measBlocks_mul_enc_of_isMeasRound` and its three consequences: several operators in sequence.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 13.5 and its proof, Theorem 12.1, Definitions 10.12 and 10.15.
-/

open Finset Matrix
open CliffordMeasurement (eigProj zpowMod eigProj_mul_eigProj)

local notation "ω" => ZMod.stdAddChar
open PauliFrame.CatMeasCircuit (repProd)
open VerifiedCatChain (descProd)

namespace QCode

namespace IdealDecoder

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)] {C : QCode (∀ i, X i)} {t : ℕ} {L : Type} [Fintype L] [DecidableEq L]
  {r : ℕ} [NeZero r]

section Round

variable (D : IdealDecoder C t L)

/-- **A round of the measurement of the logical operator `Ū` with `s` faults reporting
`o ∈ ℤ/r`**, described by its action on corrupted encoders (proof of Lemma 13.5). On the
eigenspace `ω^c` of `Ū`, the Kraus operator `K` maps an encoder corrupted on at most `w` sites to
an encoder corrupted on at most `s + w` sites, whenever `s + w ≤ t`; and a round without faults
annihilates the eigenspace `ω^c` for every `c` other than the reported value. -/
structure IsMeasRound (Ubar : Matrix L L ℂ) (s : ℕ) (o : ZMod r)
    (K : Matrix (∀ i, X i) (∀ i, X i) ℂ) : Prop where
  push : ∀ w, s + w ≤ t → ∀ G ∈ siteErrors X w, ∀ c : ZMod r,
    ∃ G' ∈ siteErrors X (s + w), K * G * D.enc.toMatrix * eigProj Ubar c =
      G' * D.enc.toMatrix * eigProj Ubar c
  kill : s = 0 → ∀ c : ZMod r, o ≠ c → K * D.enc.toMatrix * eigProj Ubar c = 0

/-- The rounds with `s` faults reporting `o` form a subspace. -/
def measRoundSpace (Ubar : Matrix L L ℂ) (s : ℕ) (o : ZMod r) :
    Submodule ℂ (Matrix (∀ i, X i) (∀ i, X i) ℂ) where
  carrier := {K | D.IsMeasRound Ubar s o K}
  add_mem' := by
    rintro K K' h h'
    refine ⟨fun w hw G hG c => ?_, fun hs c hc => ?_⟩
    · obtain ⟨G₁, hG₁, e₁⟩ := h.push w hw G hG c
      obtain ⟨G₂, hG₂, e₂⟩ := h'.push w hw G hG c
      exact ⟨G₁ + G₂, add_mem hG₁ hG₂, by simp only [Matrix.add_mul, e₁, e₂]⟩
    · simp only [Matrix.add_mul, h.kill hs c hc, h'.kill hs c hc, add_zero]
  zero_mem' := ⟨fun w _ G _ c => ⟨0, zero_mem _, by simp⟩, fun _ c _ => by simp⟩
  smul_mem' := by
    rintro a K h
    refine ⟨fun w hw G hG c => ?_, fun hs c hc => ?_⟩
    · obtain ⟨G₁, hG₁, e₁⟩ := h.push w hw G hG c
      exact ⟨a • G₁, Submodule.smul_mem _ _ hG₁, by simp only [Matrix.smul_mul, e₁]⟩
    · simp only [Matrix.smul_mul, h.kill hs c hc, smul_zero]

variable {D}

theorem mem_measRoundSpace {Ubar : Matrix L L ℂ} {s : ℕ} {o : ZMod r}
    {K : Matrix (∀ i, X i) (∀ i, X i) ℂ} :
    K ∈ D.measRoundSpace Ubar s o ↔ D.IsMeasRound Ubar s o K :=
  Iff.rfl

/-- A round with `s` faults is a round with more faults. -/
theorem IsMeasRound.mono {Ubar : Matrix L L ℂ} {s s' : ℕ} {o : ZMod r}
    {K : Matrix (∀ i, X i) (∀ i, X i) ℂ} (h : D.IsMeasRound Ubar s o K) (hs : s ≤ s') :
    D.IsMeasRound Ubar s' o K := by
  refine ⟨fun w hw G hG c => ?_, fun hs' c hc => h.kill (by omega) c hc⟩
  obtain ⟨G', hG', e⟩ := h.push w (by omega) G hG c
  exact ⟨G', siteErrors_mono (by omega) hG', e⟩

/-- **A round `∑_b F_b U^b` of the measurement of an implementation `U` of `Ū` is a round in the
sense of `IsMeasRound`** (`IsLogicalOrder.round_step`). -/
theorem IsLogicalOrder.isMeasRound {U : Matrix (∀ i, X i) (∀ i, X i) ℂ} {Ubar : Matrix L L ℂ}
    (hU : D.IsLogicalOrder r U Ubar) {s : ℕ} {o : ZMod r}
    {K : Matrix (∀ i, X i) (∀ i, X i) ℂ} (hK : IsQuditRound U s o K) :
    D.IsMeasRound Ubar s o K := by
  refine ⟨fun w hw G hG c => ?_, fun hs c hc => ?_⟩
  · obtain ⟨G', hG', h, -⟩ := hU.round_step hK hG (by omega) c
    exact ⟨G', hG', h⟩
  · obtain ⟨G', -, h, h0⟩ := hU.round_step hK (one_mem_siteErrors 0) (Nat.zero_le t) c
    rw [Matrix.mul_one] at h
    rw [h, h0 hs rfl hc]
    simp

end Round

/-! ### One operator -/

section One

variable {D : IdealDecoder C t L}

/-- **A reliable round kills the eigenspaces it does not report, also after an error on no
site**: a round without faults reporting `o ≠ c`, applied to `G enc` with `G` on no site,
vanishes on the eigenspace `ω^c` of `Ū`. -/
theorem IsMeasRound.mul_enc_eigProj_eq_zero {Ubar : Matrix L L ℂ} {o c : ZMod r}
    {K G : Matrix (∀ i, X i) (∀ i, X i) ℂ} (hK : D.IsMeasRound Ubar 0 o K)
    (hG : G ∈ siteErrors X 0) (hoc : o ≠ c) :
    K * G * D.enc.toMatrix * eigProj Ubar c = 0 := by
  obtain ⟨l, rfl⟩ := exists_eq_smul_one_of_mem_siteErrors_zero hG
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul, hK.kill rfl c hoc,
    smul_zero]

open QCode.IdealDecoder (roundInput) in
/-- **The repeated measurement in a fixed eigenspace** (the induction of Theorem 12.1, for
rounds described on corrupted encoders): on the eigenspace `ω^c` of `Ū` the product of the first
`n + 1` rounds and `n` EC branches applied to `E enc` is a corrupted encoder `G enc Π̄_c`, and it
vanishes if a reliable round (no fault, no input error) reported `o ≠ c`. -/
theorem IsMeasRound.repProd_chain [Nonempty L] {Ubar : Matrix L L ℂ}
    {A B : ℕ → Matrix (∀ i, X i) (∀ i, X i) ℂ} {sA sB : ℕ → ℕ} {oA : ℕ → ZMod r} {w₀ : ℕ}
    {E : Matrix (∀ i, X i) (∀ i, X i) ℂ} (hE : E ∈ siteErrors X w₀) (c : ZMod r)
    (n : ℕ) (hA : ∀ i ≤ n, D.IsMeasRound Ubar (sA i) (oA i) (A i))
    (hB : ∀ j < n, D.IsFTEC (B j) (sB j))
    (hw : ∀ j < n, roundInput w₀ sB j + sA j + sB j ≤ t)
    (hwA : ∀ i ≤ n, sA i + roundInput w₀ sB i ≤ t) :
    (∃ G ∈ siteErrors X (sA n + roundInput w₀ sB n),
      repProd A B n * E * D.enc.toMatrix * eigProj Ubar c =
        G * D.enc.toMatrix * eigProj Ubar c) ∧
      ((∃ i ≤ n, sA i = 0 ∧ roundInput w₀ sB i = 0 ∧ oA i ≠ c) →
        repProd A B n * E * D.enc.toMatrix * eigProj Ubar c = 0) := by
  induction n with
  | zero =>
    obtain ⟨G', hG', heq⟩ := (hA 0 le_rfl).push w₀ (hwA 0 le_rfl) E hE c
    refine ⟨⟨G', hG', heq⟩, fun ⟨i, hi, h1, h2, h3⟩ => ?_⟩
    obtain rfl : i = 0 := Nat.le_zero.1 hi
    change A 0 * E * D.enc.toMatrix * eigProj Ubar c = 0
    have h2' : w₀ = 0 := h2
    subst h2'
    exact (h1 ▸ hA 0 le_rfl).mul_enc_eigProj_eq_zero hE h3
  | succ n ih =>
    obtain ⟨⟨G, hG, hY⟩, hY0⟩ := ih (fun i hi => hA i (by omega)) (fun j hj => hB j (by omega))
      (fun j hj => hw j (by omega)) (fun i hi => hwA i (by omega))
    obtain ⟨G'', hG'', hec⟩ := D.exists_ec_mul_enc (hB n (by omega)) hG
      (by have := hw n (by omega); omega)
    obtain ⟨G''', hG''', heq⟩ := (hA (n + 1) le_rfl).push (sB n) (hwA (n + 1) le_rfl) G'' hG'' c
    have hsplit : repProd A B (n + 1) * E * D.enc.toMatrix * eigProj Ubar c =
        A (n + 1) * (B n * (repProd A B n * E * D.enc.toMatrix * eigProj Ubar c)) := by
      change A (n + 1) * B n * repProd A B n * E * D.enc.toMatrix * eigProj Ubar c = _
      simp only [Matrix.mul_assoc]
    have hstep : repProd A B (n + 1) * E * D.enc.toMatrix * eigProj Ubar c =
        A (n + 1) * G'' * D.enc.toMatrix * eigProj Ubar c := by
      rw [hsplit, hY]
      calc A (n + 1) * (B n * (G * D.enc.toMatrix * eigProj Ubar c))
          = A (n + 1) * (B n * G * D.enc.toMatrix) * eigProj Ubar c := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hec]; simp only [Matrix.mul_assoc]
    refine ⟨⟨G''', hG''', hstep.trans heq⟩, fun ⟨i, hi, h1, h2, h3⟩ => ?_⟩
    rcases Nat.lt_or_ge i (n + 1) with hlt | hge
    · rw [hsplit, hY0 ⟨i, by omega, h1, h2, h3⟩]
      simp
    · obtain rfl : i = n + 1 := by omega
      have h2' : sB n = 0 := h2
      rw [hstep]
      exact (h1 ▸ hA (n + 1) le_rfl).mul_enc_eigProj_eq_zero (h2' ▸ hG'') h3

-- The identity holds without `Ū^r = 1`: the spectral projectors always sum to `1`.
set_option linter.unusedVariables false in
open QCode.IdealDecoder (roundInput add_le_sum_range) in
/-- **The repeated measurement is a corrupted encoder followed by the spectral projector of the
reported value** (Lemma 13.5; the induction of Theorem 12.1). Let `A i` (`i ≤ 2 t`) be rounds of
the measurement of `Ū` (`Ū^r = 1`) with `sA i` faults reporting `oA i`, `B j` (`j < 2 t`) EC
branches with `sB j` faults, and `E` an error on at most `w₀` sites, with
`w₀ + ∑ sA + ∑ sB ≤ t`. Then `K E enc = G enc Π̄_c` for the reported value `c = qmaj t oA` and an
error `G` on at most `w₀ + ∑ sA + ∑ sB` sites. -/
theorem IsMeasRound.repProd_mul_enc [Nonempty L] {Ubar : Matrix L L ℂ} (hpow : Ubar ^ r = 1)
    {A B : ℕ → Matrix (∀ i, X i) (∀ i, X i) ℂ} {sA sB : ℕ → ℕ} {oA : ℕ → ZMod r} {w₀ : ℕ}
    (hA : ∀ i ≤ 2 * t, D.IsMeasRound Ubar (sA i) (oA i) (A i))
    (hB : ∀ j < 2 * t, D.IsFTEC (B j) (sB j))
    (hrs : w₀ + (∑ i ∈ range (2 * t + 1), sA i + ∑ j ∈ range (2 * t), sB j) ≤ t)
    {E : Matrix (∀ i, X i) (∀ i, X i) ℂ} (hE : E ∈ siteErrors X w₀) :
    ∃ G ∈ siteErrors X (w₀ + (∑ i ∈ range (2 * t + 1), sA i + ∑ j ∈ range (2 * t), sB j)),
      repProd A B (2 * t) * E * D.enc.toMatrix =
        G * D.enc.toMatrix * eigProj Ubar (qmaj t oA) := by
  have hsA : ∀ i ≤ 2 * t, sA i ≤ ∑ i ∈ range (2 * t + 1), sA i := fun i hi =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
  have hsB : ∀ j < 2 * t, sB j ≤ ∑ j ∈ range (2 * t), sB j := fun j hj =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hj)
  have hw : ∀ j < 2 * t, roundInput w₀ sB j + sA j + sB j ≤ t := by
    intro j hj
    have := hsA j (by omega)
    rcases j with _ | k
    · have := hsB 0 hj
      change w₀ + sA 0 + sB 0 ≤ t
      omega
    · have := add_le_sum_range (f := sB) hj
      change sB k + sA (k + 1) + sB (k + 1) ≤ t
      omega
  have hwA : ∀ i ≤ 2 * t, sA i + roundInput w₀ sB i ≤
      w₀ + (∑ i ∈ range (2 * t + 1), sA i + ∑ j ∈ range (2 * t), sB j) := by
    intro i hi
    have := hsA i hi
    rcases i with _ | k
    · change sA 0 + w₀ ≤ _
      omega
    · have := hsB k (by omega)
      change sA (k + 1) + sB k ≤ _
      omega
  set b := qmaj t oA
  have hkill : ∀ c ≠ b, repProd A B (2 * t) * E * D.enc.toMatrix * eigProj Ubar c = 0 := by
    intro c hc
    refine (IsMeasRound.repProd_chain hE c (2 * t) hA hB hw
      fun i hi => (hwA i hi).trans hrs).2 ?_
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
  obtain ⟨⟨G, hG, hY⟩, -⟩ := IsMeasRound.repProd_chain hE b (2 * t) hA hB hw
    fun i hi => (hwA i hi).trans hrs
  refine ⟨G, siteErrors_mono (hwA (2 * t) le_rfl) hG, ?_⟩
  calc repProd A B (2 * t) * E * D.enc.toMatrix
      = repProd A B (2 * t) * E * D.enc.toMatrix * ∑ c : ZMod r, eigProj Ubar c := by
        rw [CliffordMeasurement.sum_eigProj, Matrix.mul_one]
    _ = repProd A B (2 * t) * E * D.enc.toMatrix * eigProj Ubar b := by
        rw [Matrix.mul_sum, Finset.sum_eq_single b (fun c _ hc => hkill c hc)
          (fun h => absurd (Finset.mem_univ b) h)]
    _ = _ := hY

/-- The spectral projectors of an operator of order `r` are idempotent. -/
theorem eigProj_mul_self_of_pow {Ubar : Matrix L L ℂ} (hpow : Ubar ^ r = 1) (c : ZMod r) :
    eigProj Ubar c * eigProj Ubar c = eigProj Ubar c := by
  rw [eigProj_mul_eigProj hpow]
  simp

/-- **The MCP for the repeated measurement** (Lemma 13.5, Definition 10.15): the Kraus operator of
`2 t + 1` rounds interleaved with `2 t` EC branches, reporting `qmaj t oA`, satisfies the MCP
for the spectral projector of `Ū` for the eigenvalue `ω^{qmaj t oA}`, with the total number of
faults. -/
theorem IsMeasRound.repProd_isFTMeas [Nonempty L] {Ubar : Matrix L L ℂ} (hpow : Ubar ^ r = 1)
    {A B : ℕ → Matrix (∀ i, X i) (∀ i, X i) ℂ} {sA sB : ℕ → ℕ} {oA : ℕ → ZMod r}
    (hA : ∀ i ≤ 2 * t, D.IsMeasRound Ubar (sA i) (oA i) (A i))
    (hB : ∀ j < 2 * t, D.IsFTEC (B j) (sB j)) :
    D.IsFTMeas (eigProj Ubar (qmaj t oA)) (repProd A B (2 * t))
      (∑ i ∈ range (2 * t + 1), sA i + ∑ j ∈ range (2 * t), sB j) := by
  intro w hw
  refine D.measCorrect_of_forall (by omega) fun E hE => ?_
  obtain ⟨G, -, hY⟩ := IsMeasRound.repProd_mul_enc hpow hA hB hw hE
  rw [hY, Matrix.mul_assoc, eigProj_mul_self_of_pow hpow]

/-- **Lemma 13.5, post-selected.** Let `v` span the eigenspace of `Ū` for the reported value. An
EC branch on any input, then `2 t + 1` rounds interleaved with `2 t` EC branches prepare `v`
fault-tolerantly (PPP and PCP) with the total number of faults. -/
theorem IsMeasRound.repProd_isFTPrep [Nonempty L] {Ubar : Matrix L L ℂ} (hpow : Ubar ^ r = 1)
    {A B : ℕ → Matrix (∀ i, X i) (∀ i, X i) ℂ} {sA sB : ℕ → ℕ} {oA : ℕ → ZMod r}
    (hA : ∀ i ≤ 2 * t, D.IsMeasRound Ubar (sA i) (oA i) (A i))
    (hB : ∀ j < 2 * t, D.IsFTEC (B j) (sB j)) {B₀ : Matrix (∀ i, X i) (∀ i, X i) ℂ} {f₀ : ℕ}
    (hB₀ : D.IsFTEC B₀ f₀) {v : L → ℂ}
    (hv : ∀ y, ∃ a : ℂ, eigProj Ubar (qmaj t oA) *ᵥ y = a • v) (ψ : (∀ i, X i) → ℂ) :
    D.IsFTPrep v (repProd A B (2 * t) *ᵥ (B₀ *ᵥ ψ))
      (f₀ + (∑ i ∈ range (2 * t + 1), sA i + ∑ j ∈ range (2 * t), sB j)) :=
  isFTPrep_of_forall_mul_enc
    (fun hs _ hE => IsMeasRound.repProd_mul_enc hpow hA hB hs hE) hv hB₀ ψ

/-- **Lemma 13.5, deterministic**: if the logical correction `U_c` maps the eigenspace of the
reported value into `ℂ v`, then an EC branch, the rounds and a fault-tolerant gate branch for
`U_c` prepare `v`, whatever the outcomes. -/
theorem IsMeasRound.repProd_correct_isFTPrep [Nonempty L] {Ubar : Matrix L L ℂ}
    (hpow : Ubar ^ r = 1) {A B : ℕ → Matrix (∀ i, X i) (∀ i, X i) ℂ} {sA sB : ℕ → ℕ}
    {oA : ℕ → ZMod r} (hA : ∀ i ≤ 2 * t, D.IsMeasRound Ubar (sA i) (oA i) (A i))
    (hB : ∀ j < 2 * t, D.IsFTEC (B j) (sB j)) {Uc : Matrix L L ℂ}
    {Cop : Matrix (∀ i, X i) (∀ i, X i) ℂ} {sC : ℕ} (hC : D.IsFTGate Uc Cop sC)
    {B₀ : Matrix (∀ i, X i) (∀ i, X i) ℂ} {f₀ : ℕ} (hB₀ : D.IsFTEC B₀ f₀) {v : L → ℂ}
    (hv : ∀ y, ∃ a : ℂ, Uc *ᵥ (eigProj Ubar (qmaj t oA) *ᵥ y) = a • v) (ψ : (∀ i, X i) → ℂ) :
    D.IsFTPrep v (Cop *ᵥ (repProd A B (2 * t) *ᵥ (B₀ *ᵥ ψ)))
      (f₀ + ((∑ i ∈ range (2 * t + 1), sA i + ∑ j ∈ range (2 * t), sB j) + sC)) := by
  rw [Matrix.mulVec_mulVec]
  refine isFTPrep_of_forall_mul_enc (P := Uc * eigProj Ubar (qmaj t oA)) (fun hs E hE => ?_)
    (fun y => by rw [← Matrix.mulVec_mulVec]; exact hv y) hB₀ ψ
  obtain ⟨G, hG, hY⟩ := IsMeasRound.repProd_mul_enc hpow hA hB (by omega) hE
  obtain ⟨G', hG', hY'⟩ := hC.exists_mul_enc D (by omega) hG
  refine ⟨G', by rw [← add_assoc]; exact hG', ?_⟩
  calc Cop * repProd A B (2 * t) * E * D.enc.toMatrix
      = Cop * (repProd A B (2 * t) * E * D.enc.toMatrix) := by simp only [Matrix.mul_assoc]
    _ = Cop * G * D.enc.toMatrix * eigProj Ubar (qmaj t oA) := by
        rw [hY]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hY']; simp only [Matrix.mul_assoc]

end One

/-! ### Several operators in sequence -/

section Blocks

variable {D : IdealDecoder C t L} {oA : ℕ → ℕ → ZMod r} {Ubar : ℕ → Matrix L L ℂ}

/-- **The repeated measurements of several logical operators of order `r` in sequence are a
corrupted encoder followed by the product of the spectral projectors** (Lemma 13.5 for a state
fixed by several operators). The blocks are those of `QCode.IdealDecoder.measBlocks`. -/
theorem measBlocks_mul_enc_of_isMeasRound [Nonempty L]
    {A B : ℕ → ℕ → Matrix (∀ i, X i) (∀ i, X i) ℂ} {sA sB : ℕ → ℕ → ℕ} {k : ℕ}
    (hpow : ∀ a < k, Ubar a ^ r = 1)
    (hA : ∀ a < k, ∀ i ≤ 2 * t, D.IsMeasRound (Ubar a) (sA a i) (oA a i) (A a i))
    (hB : ∀ a < k, ∀ j < 2 * t, D.IsFTEC (B a j) (sB a j)) {w₀ : ℕ}
    (hrs : w₀ + blockFaults sA sB t k ≤ t) {E : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    (hE : E ∈ siteErrors X w₀) :
    ∃ G ∈ siteErrors X (w₀ + blockFaults sA sB t k),
      measBlocks A B t k * E * D.enc.toMatrix = G * D.enc.toMatrix * blockProjQ oA Ubar t k := by
  induction k with
  | zero =>
    refine ⟨E, by simpa [blockFaults] using hE, ?_⟩
    simp [measBlocks, blockProjQ, VerifiedCatChain.descProd]
  | succ k ih =>
    have hsplit : blockFaults sA sB t (k + 1) = blockFaults sA sB t k +
        (∑ i ∈ range (2 * t + 1), sA k i + ∑ j ∈ range (2 * t), sB k j) := by
      simp [blockFaults, Finset.sum_range_succ]
    obtain ⟨G, hG, hY⟩ := ih (fun a ha => hpow a (by omega)) (fun a ha => hA a (by omega))
      (fun a ha => hB a (by omega)) (by omega)
    obtain ⟨G', hG', hY'⟩ := IsMeasRound.repProd_mul_enc (hpow k (by omega)) (hA k (by omega))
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

/-- **The MCP for the measurements of several commuting logical operators of order `r` in
sequence**, with the total number of faults. -/
theorem measBlocks_isFTMeas_of_isMeasRound [Nonempty L]
    {A B : ℕ → ℕ → Matrix (∀ i, X i) (∀ i, X i) ℂ} {sA sB : ℕ → ℕ → ℕ} {k : ℕ}
    (hpow : ∀ a < k, Ubar a ^ r = 1)
    (hcomm : ∀ a < k, ∀ b < k, Ubar a * Ubar b = Ubar b * Ubar a)
    (hA : ∀ a < k, ∀ i ≤ 2 * t, D.IsMeasRound (Ubar a) (sA a i) (oA a i) (A a i))
    (hB : ∀ a < k, ∀ j < 2 * t, D.IsFTEC (B a j) (sB a j)) :
    D.IsFTMeas (blockProjQ oA Ubar t k) (measBlocks A B t k) (blockFaults sA sB t k) := by
  have hidem : blockProjQ oA Ubar t k * blockProjQ oA Ubar t k = blockProjQ oA Ubar t k :=
    descProd_idem (fun a ha => eigProj_mul_self_of_pow (hpow a ha) _)
      fun a ha b hb => eigProj_comm (hcomm a ha b hb) _ _
  intro w hw
  refine D.measCorrect_of_forall (by omega) fun E hE => ?_
  obtain ⟨G, -, hY⟩ := measBlocks_mul_enc_of_isMeasRound hpow hA hB hw hE
  rw [hY, Matrix.mul_assoc, hidem]

/-- **Lemma 13.5, post-selected, for a state fixed by several operators**: if `v` spans the joint
eigenspace of the reported values, an EC branch on any input followed by the blocks prepares
`v` fault-tolerantly. -/
theorem measBlocks_isFTPrep_of_isMeasRound [Nonempty L]
    {A B : ℕ → ℕ → Matrix (∀ i, X i) (∀ i, X i) ℂ} {sA sB : ℕ → ℕ → ℕ} {k : ℕ}
    (hpow : ∀ a < k, Ubar a ^ r = 1)
    (hA : ∀ a < k, ∀ i ≤ 2 * t, D.IsMeasRound (Ubar a) (sA a i) (oA a i) (A a i))
    (hB : ∀ a < k, ∀ j < 2 * t, D.IsFTEC (B a j) (sB a j))
    {B₀ : Matrix (∀ i, X i) (∀ i, X i) ℂ} {f₀ : ℕ} (hB₀ : D.IsFTEC B₀ f₀) {v : L → ℂ}
    (hv : ∀ y, ∃ a : ℂ, blockProjQ oA Ubar t k *ᵥ y = a • v) (ψ : (∀ i, X i) → ℂ) :
    D.IsFTPrep v (measBlocks A B t k *ᵥ (B₀ *ᵥ ψ)) (f₀ + blockFaults sA sB t k) :=
  isFTPrep_of_forall_mul_enc
    (fun hs _ hE => measBlocks_mul_enc_of_isMeasRound hpow hA hB hs hE) hv hB₀ ψ

/-- **Lemma 13.5, deterministic, for several operators**: a logical correction `U_c` mapping the
joint eigenspace of the reported values into `ℂ v`, implemented by a fault-tolerant gate branch,
makes the gadget prepare `v` whatever the outcomes. -/
theorem measBlocks_correct_isFTPrep_of_isMeasRound [Nonempty L]
    {A B : ℕ → ℕ → Matrix (∀ i, X i) (∀ i, X i) ℂ} {sA sB : ℕ → ℕ → ℕ} {k : ℕ}
    (hpow : ∀ a < k, Ubar a ^ r = 1)
    (hA : ∀ a < k, ∀ i ≤ 2 * t, D.IsMeasRound (Ubar a) (sA a i) (oA a i) (A a i))
    (hB : ∀ a < k, ∀ j < 2 * t, D.IsFTEC (B a j) (sB a j)) {Uc : Matrix L L ℂ}
    {Cop : Matrix (∀ i, X i) (∀ i, X i) ℂ} {sC : ℕ} (hC : D.IsFTGate Uc Cop sC)
    {B₀ : Matrix (∀ i, X i) (∀ i, X i) ℂ} {f₀ : ℕ} (hB₀ : D.IsFTEC B₀ f₀) {v : L → ℂ}
    (hv : ∀ y, ∃ a : ℂ, Uc *ᵥ (blockProjQ oA Ubar t k *ᵥ y) = a • v) (ψ : (∀ i, X i) → ℂ) :
    D.IsFTPrep v (Cop *ᵥ (measBlocks A B t k *ᵥ (B₀ *ᵥ ψ)))
      (f₀ + (blockFaults sA sB t k + sC)) := by
  rw [Matrix.mulVec_mulVec]
  refine isFTPrep_of_forall_mul_enc (P := Uc * blockProjQ oA Ubar t k) (fun hs E hE => ?_)
    (fun y => by rw [← Matrix.mulVec_mulVec]; exact hv y) hB₀ ψ
  obtain ⟨G, hG, hY⟩ := measBlocks_mul_enc_of_isMeasRound hpow hA hB (by omega) hE
  obtain ⟨G', hG', hY'⟩ := hC.exists_mul_enc D (by omega) hG
  refine ⟨G', by rw [← add_assoc]; exact hG', ?_⟩
  calc Cop * measBlocks A B t k * E * D.enc.toMatrix
      = Cop * (measBlocks A B t k * E * D.enc.toMatrix) := by simp only [Matrix.mul_assoc]
    _ = Cop * G * D.enc.toMatrix * blockProjQ oA Ubar t k := by
        rw [hY]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hY']; simp only [Matrix.mul_assoc]

end Blocks

end IdealDecoder

end QCode
