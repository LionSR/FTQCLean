/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.VerifiedCatChain
import FTQCLean.FT.SteaneMagicTGadget

/-!
# Lemma 13.5: several Clifford operators, and the deterministic correction

`FTQCLean.FT.HilbertCliffordMeasurement` proves Lemma 13.5 for **one** logical involution `Ū`
with post-selection. It uses `2 t + 1` cat-state rounds interleaved with EC, kept when the majority
is the wanted eigenvalue. Gottesman's Lemma 13.5 covers a state fixed by several Clifford
operators `U_1, …, U_k`. Its proof also says the preparation "can be done without post-selection"
by a correction depending on the outcomes. This file proves both forms for the ideal decoder of
any code, and for the transversal cat-state rounds of any stabilizer code.

## The model

* `QCode.IdealDecoder.measBlocks`: the blocks of repeated measurements in sequence. Block `a` has
  `2 t + 1` rounds `A a i` (each an `IsCliffRound` of the involution `U a`) interleaved with
  `2 t` EC branches.
* `QCode.IdealDecoder.blockProj`: the product of the logical projectors onto the majorities of
  the blocks. `QCode.IdealDecoder.blockFaults` is the total number of faults.
* The deterministic form appends a fault-tolerant gate branch for a logical correction `U_c`,
  chosen from the observed majorities.

## Main results

* `QCode.IdealDecoder.measBlocks_mul_enc`: the blocks map a corrupted encoder to a corrupted
  encoder followed by the product of the projectors. The output error has weight at most the
  input weight plus the faults.
* `QCode.IdealDecoder.measBlocks_isFTMeas`: for commuting `Ū_a`, the blocks satisfy the MCP for
  the product of the projectors.
* `QCode.IdealDecoder.measBlocks_isFTPrep`: **Lemma 13.5, post-selected, several Clifford
  operators.**
* `QCode.IdealDecoder.measBlocks_correct_isFTPrep`: **Lemma 13.5, deterministic.** For any
  outcome, the correction `U_c` with `U_c Π̄ y ∈ ℂ v` makes the gadget prepare `v`.
* `QCode.IdealDecoder.isFTPrep_of_forall_mul_enc`: a corrupted-encoder identity gives PPP and
  PCP after an EC branch on an arbitrary input.
* `StabCode.Frame.catBlocks_isFTPrep`, `StabCode.Frame.catBlocks_correct_isFTPrep`: both forms for
  every stabilizer code with transversal involutions `⨂ W a i`, measured with cat states.
* `SteaneMagicDet.hU_wOne`: for the Steane code, `W^⊗7` with `W = e^{iπ/4} S† X` (`W² = 1`) is
  the logical `T̄ X̄ T̄† = e^{-iπ/4} S̄ X̄`, whose `+1` eigenvector is `T|+⟩`.
* `SteaneMagicDet.phL_logProj_tBar`: `Z̄^b Π̄_b y ∈ ℂ T|+⟩` for both outcomes `b`.
* `SteaneMagicDet.tPlus_isFTPrep`: **a deterministic fault-tolerant preparation of the encoded
  `T|+⟩` of the Steane code.** It uses three rounds of `W^⊗7` with verified cat states
  (`VerifiedCatChain.VerCat`, any faults), fault-tolerant EC branches, and the transversal
  correction `Z^⊗7` after the majority `1`, with no post-selection.

## Restrictions

* The measured operators are logical involutions (`Ū² = 1`) implemented by transversal products
  of one-qubit involutions, one cat qubit per data qubit. The non-transversal variant (a cat
  qubit per gate of a circuit for `U`) and Clifford operators of order `r > 2` (qudit cat states)
  are not formalized.
* For several blocks, the correction `U_c` and the spanning condition are hypotheses on the
  logical operators (`hv`). The theorems do not construct `U_c` from a stabilizer formalism for
  the state.

## References

* Gottesman, *Surviving as a Quantum Computer in a Classical World*, Lemma 13.5 and its proof,
  Section 13.3 (magic states), Section 11.3 (transversal gates of the 7-qubit code),
  Definitions 10.13–10.14.
-/

open Finset Matrix QCode CliffordCat
open PauliFrame (majority)
open PauliFrame.CatMeasCircuit (repProd)
open VerifiedCatChain (descProd)

namespace QCode

namespace IdealDecoder

section Blocks

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)] {C : QCode (∀ i, X i)} {t : ℕ} {L : Type} [Fintype L] [DecidableEq L]
  {D : IdealDecoder C t L}

/-- **The output error of a repeated measurement** is bounded by the input error and the faults
of the measurement: in `QCode.IdealDecoder.IsLogicalInvolution.repProd_mul_enc` the output error
lies on at most `r + ∑ sA + ∑ sB` sites. -/
theorem IsLogicalInvolution.repProd_mul_enc' [Nonempty L] {U : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    {Ubar : Matrix L L ℂ} (hU : D.IsLogicalInvolution U Ubar)
    {A B : ℕ → Matrix (∀ i, X i) (∀ i, X i) ℂ} {sA sB : ℕ → ℕ} {oA : ℕ → F2} {r : ℕ}
    (hA : ∀ i ≤ 2 * t, IsCliffRound U (sA i) (oA i) (A i))
    (hB : ∀ j < 2 * t, D.IsFTEC (B j) (sB j))
    (hrs : r + (∑ i ∈ range (2 * t + 1), sA i + ∑ j ∈ range (2 * t), sB j) ≤ t)
    {E : Matrix (∀ i, X i) (∀ i, X i) ℂ} (hE : E ∈ ManyBody.weightAtMostOperators X r) :
    ∃ G ∈ ManyBody.weightAtMostOperators X (r + (∑ i ∈ range (2 * t + 1), sA i + ∑ j ∈ range (2 *
        t), sB j)),
      repProd A B (2 * t) * E * D.enc.toMatrix =
        G * D.enc.toMatrix * logProj Ubar (majority (2 * t + 1) oA) := by
  obtain ⟨G, hG, hY⟩ := hU.repProd_mul_enc hA hB hrs hE
  refine ⟨G, ManyBody.weightAtMostOperators_mono ?_ hG, hY⟩
  have hsA : sA (2 * t) ≤ ∑ i ∈ range (2 * t + 1), sA i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
  rcases Nat.eq_zero_or_pos t with ht | ht
  · subst ht
    simp only [Nat.mul_zero, zero_add, Finset.sum_range_one, Finset.sum_range_zero, add_zero]
    change sA 0 + r ≤ r + sA 0
    omega
  · obtain ⟨k, hk⟩ : ∃ k, 2 * t = k + 1 := ⟨2 * t - 1, by omega⟩
    have hsB : sB k ≤ ∑ j ∈ range (2 * t), sB j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
    have hin : roundInput r sB (2 * t) = sB k := by rw [hk]; rfl
    rw [hin]
    omega

/-- **Fault-tolerant preparation from a corrupted-encoder identity.** If an operator `K` maps
every corrupted encoder `E enc` (`E` on at most `f₀` sites) to a corrupted encoder `G enc P`
(`G` on at most `f₀ + s` sites) whenever `f₀ + s ≤ t`, and the logical operator `P` has range in
`ℂ v`, then `K` applied after an EC branch with `f₀` faults to **any** input prepares `v`
(Definitions 10.13–10.14) with `f₀ + s` faults. -/
theorem isFTPrep_of_forall_mul_enc [Nonempty L] {K : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    {P : Matrix L L ℂ} {s f₀ : ℕ}
    (hK : f₀ + s ≤ t → ∀ E ∈ ManyBody.weightAtMostOperators X f₀, ∃ G ∈
        ManyBody.weightAtMostOperators X (f₀ + s),
      K * E * D.enc.toMatrix = G * D.enc.toMatrix * P)
    {v : L → ℂ} (hv : ∀ y, ∃ a : ℂ, P *ᵥ y = a • v) {B₀ : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    (hB₀ : D.IsFTEC B₀ f₀) (ψ : (∀ i, X i) → ℂ) :
    D.IsFTPrep v (K *ᵥ (B₀ *ᵥ ψ)) (f₀ + s) := by
  have key : ∀ w ∈ filterSpace C f₀, f₀ + s ≤ t →
      K *ᵥ w ∈ filterSpace C (f₀ + s) ∧ ∀ k, ∃ a : ℂ, D.dec.op k *ᵥ (K *ᵥ w) = a • v := by
    intro w hw hs
    rw [filterSpace_eq_errorRange D.enc] at hw
    induction hw using Submodule.span_induction with
    | mem φ hφ =>
      obtain ⟨E, hE, x, rfl⟩ := hφ
      obtain ⟨G, hG, hY⟩ := hK hs E hE
      obtain ⟨a, ha⟩ := hv x
      have hval : K *ᵥ (E *ᵥ (D.enc.toMatrix *ᵥ x)) = a • (G *ᵥ (D.enc.toMatrix *ᵥ v)) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hY, ← Matrix.mulVec_mulVec, ha,
          Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      refine ⟨?_, fun k => ?_⟩
      · rw [hval]
        exact Submodule.smul_mem _ _ (mulVec_mem_filterSpace hG (D.enc.mulVec_mem v))
      · obtain ⟨b, hb⟩ := D.exists_scalar_of_le hs hG k
        refine ⟨a * b, ?_⟩
        rw [hval, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hb,
          Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]
    | zero => exact ⟨by simp, fun k => ⟨0, by simp⟩⟩
    | add v₁ v₂ _ _ h₁ h₂ =>
      refine ⟨by rw [Matrix.mulVec_add]; exact add_mem h₁.1 h₂.1, fun k => ?_⟩
      obtain ⟨a, ha⟩ := h₁.2 k
      obtain ⟨b, hb⟩ := h₂.2 k
      exact ⟨a + b, by rw [Matrix.mulVec_add, Matrix.mulVec_add, ha, hb, add_smul]⟩
    | smul c v₁ _ h₁ =>
      refine ⟨by rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ _ h₁.1, fun k => ?_⟩
      obtain ⟨a, ha⟩ := h₁.2 k
      exact ⟨c * a, by rw [Matrix.mulVec_smul, Matrix.mulVec_smul, ha, smul_smul]⟩
  have hin : ∀ hs : f₀ + s ≤ t, B₀ *ᵥ ψ ∈ filterSpace C f₀ := fun hs => hB₀.ecrp (by omega) ψ
  exact ⟨fun hs => (key _ (hin hs) hs).1, fun hs => (key _ (hin hs) hs).2⟩

/-! ### Measuring several logical involutions in sequence -/

variable (A B : ℕ → ℕ → Matrix (∀ i, X i) (∀ i, X i) ℂ) (sA sB : ℕ → ℕ → ℕ) (oA : ℕ → ℕ → F2)
  (Ubar : ℕ → Matrix L L ℂ)

/-- The Kraus operator of the repeated measurements of `k` operators in sequence: block `a` is
`2 t + 1` rounds `A a i` interleaved with `2 t` EC branches `B a j`; block `0` acts first. -/
noncomputable def measBlocks (t k : ℕ) : Matrix (∀ i, X i) (∀ i, X i) ℂ :=
  descProd (fun a => repProd (A a) (B a) (2 * t)) k

/-- The number of faults of the first `k` blocks. -/
def blockFaults (t k : ℕ) : ℕ :=
  ∑ a ∈ range k, (∑ i ∈ range (2 * t + 1), sA a i + ∑ j ∈ range (2 * t), sB a j)

/-- The logical projector onto the majorities `maj a` of the first `k` blocks:
`Π̄_{k-1} ⋯ Π̄_0`, `Π̄_a = (1 + (-1)^{maj a} Ū_a) / 2`. -/
noncomputable def blockProj (t k : ℕ) : Matrix L L ℂ :=
  descProd (fun a => logProj (Ubar a) (majority (2 * t + 1) (oA a))) k

variable {A B sA sB oA Ubar}

/-- **The repeated measurements of several logical involutions in sequence are a corrupted
encoder followed by the product of the projectors onto the majorities** (Lemma 13.5 for a state
fixed by several Clifford operators `U_1, …, U_k`). -/
theorem measBlocks_mul_enc [Nonempty L] {U : ℕ → Matrix (∀ i, X i) (∀ i, X i) ℂ} {k : ℕ}
    (hU : ∀ a < k, D.IsLogicalInvolution (U a) (Ubar a))
    (hA : ∀ a < k, ∀ i ≤ 2 * t, IsCliffRound (U a) (sA a i) (oA a i) (A a i))
    (hB : ∀ a < k, ∀ j < 2 * t, D.IsFTEC (B a j) (sB a j)) {r : ℕ}
    (hrs : r + blockFaults sA sB t k ≤ t) {E : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    (hE : E ∈ ManyBody.weightAtMostOperators X r) :
    ∃ G ∈ ManyBody.weightAtMostOperators X (r + blockFaults sA sB t k),
      measBlocks A B t k * E * D.enc.toMatrix = G * D.enc.toMatrix * blockProj oA Ubar t k := by
  induction k with
  | zero =>
    refine ⟨E, by simpa [blockFaults] using hE, ?_⟩
    simp [measBlocks, blockProj, descProd]
  | succ k ih =>
    have hsplit : blockFaults sA sB t (k + 1) = blockFaults sA sB t k +
        (∑ i ∈ range (2 * t + 1), sA k i + ∑ j ∈ range (2 * t), sB k j) := by
      simp [blockFaults, Finset.sum_range_succ]
    obtain ⟨G, hG, hY⟩ := ih (fun a ha => hU a (by omega)) (fun a ha => hA a (by omega))
      (fun a ha => hB a (by omega)) (by omega)
    obtain ⟨G', hG', hY'⟩ := (hU k (by omega)).repProd_mul_enc' (hA k (by omega))
      (hB k (by omega)) (by omega) hG
    refine ⟨G', by rw [hsplit, ← add_assoc]; exact hG', ?_⟩
    change repProd (A k) (B k) (2 * t) * measBlocks A B t k * E * D.enc.toMatrix =
      G' * D.enc.toMatrix * (logProj (Ubar k) (majority (2 * t + 1) (oA k)) *
        blockProj oA Ubar t k)
    calc repProd (A k) (B k) (2 * t) * measBlocks A B t k * E * D.enc.toMatrix
        = repProd (A k) (B k) (2 * t) * (measBlocks A B t k * E * D.enc.toMatrix) := by
          simp only [Matrix.mul_assoc]
      _ = repProd (A k) (B k) (2 * t) * G * D.enc.toMatrix * blockProj oA Ubar t k := by
          rw [hY]
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hY']
          simp only [Matrix.mul_assoc]

/-- A product commutes with every element its factors commute with. -/
theorem descProd_comm {M : Type*} [Monoid M] {P : ℕ → M} {k : ℕ} {Q : M}
    (h : ∀ a < k, P a * Q = Q * P a) : descProd P k * Q = Q * descProd P k := by
  induction k with
  | zero => simp [descProd]
  | succ k ih =>
    change P k * descProd P k * Q = Q * (P k * descProd P k)
    rw [mul_assoc, ih fun a ha => h a (by omega), ← mul_assoc, h k (by omega), mul_assoc]

/-- Products of commuting idempotents are idempotent. -/
theorem descProd_idem {M : Type*} [Monoid M] {P : ℕ → M} {k : ℕ}
    (hidem : ∀ a < k, P a * P a = P a) (hcomm : ∀ a < k, ∀ b < k, P a * P b = P b * P a) :
    descProd P k * descProd P k = descProd P k := by
  induction k with
  | zero => simp [descProd]
  | succ k ih =>
    change P k * descProd P k * (P k * descProd P k) = P k * descProd P k
    have hc : descProd P k * P k = P k * descProd P k :=
      descProd_comm fun a ha => hcomm a (by omega) k (by omega)
    rw [mul_assoc, ← mul_assoc (descProd P k), hc, mul_assoc, ← mul_assoc,
      hidem k (by omega), ih (fun a ha => hidem a (by omega))
        fun a ha b hb => hcomm a (by omega) b (by omega)]

/-- The projectors of commuting operators commute. -/
theorem logProj_comm {U V : Matrix L L ℂ} (h : U * V = V * U) (b c : F2) :
    logProj U b * logProj V c = logProj V c * logProj U b := by
  simp only [logProj, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one, smul_smul, h]
  module

/-- **The MCP for the measurements of several commuting logical involutions in sequence**
(Lemma 13.5, measurement form, for a state fixed by several Clifford operators): the Kraus
operator of the blocks satisfies the MCP for the product of the projectors onto the majorities
of the blocks, with the total number of faults. -/
theorem measBlocks_isFTMeas [Nonempty L] {U : ℕ → Matrix (∀ i, X i) (∀ i, X i) ℂ} {k : ℕ}
    (hU : ∀ a < k, D.IsLogicalInvolution (U a) (Ubar a))
    (hcomm : ∀ a < k, ∀ b < k, Ubar a * Ubar b = Ubar b * Ubar a)
    (hA : ∀ a < k, ∀ i ≤ 2 * t, IsCliffRound (U a) (sA a i) (oA a i) (A a i))
    (hB : ∀ a < k, ∀ j < 2 * t, D.IsFTEC (B a j) (sB a j)) :
    D.IsFTMeas (blockProj oA Ubar t k) (measBlocks A B t k) (blockFaults sA sB t k) := by
  have hidem : blockProj oA Ubar t k * blockProj oA Ubar t k = blockProj oA Ubar t k :=
    descProd_idem (fun a ha => logProj_mul_self (hU a ha).ubar_mul_self _)
      fun a ha b hb => logProj_comm (hcomm a ha b hb) _ _
  intro r hr
  refine D.measCorrect_of_forall (by omega) fun E hE => ?_
  obtain ⟨G, -, hY⟩ := measBlocks_mul_enc hU hA hB hr hE
  rw [hY, Matrix.mul_assoc, hidem]

/-- **Lemma 13.5, post-selected version, for a state fixed by several Clifford operators.** Let
`v` span the joint eigenspace of the logical involutions `Ū_a` for the eigenvalues `(-1)^{maj a}`
(`Π̄_{k-1} ⋯ Π̄_0 y ∈ ℂ v`). An EC branch on **any** input, then the repeated measurements of
`U_0, …, U_{k-1}` in sequence, kept when the majorities are `maj a`, prepare `v` fault-tolerantly
(PPP and PCP) with the total number of faults. -/
theorem measBlocks_isFTPrep [Nonempty L] {U : ℕ → Matrix (∀ i, X i) (∀ i, X i) ℂ} {k : ℕ}
    (hU : ∀ a < k, D.IsLogicalInvolution (U a) (Ubar a))
    (hA : ∀ a < k, ∀ i ≤ 2 * t, IsCliffRound (U a) (sA a i) (oA a i) (A a i))
    (hB : ∀ a < k, ∀ j < 2 * t, D.IsFTEC (B a j) (sB a j)) {B₀ : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    {f₀ : ℕ} (hB₀ : D.IsFTEC B₀ f₀) {v : L → ℂ}
    (hv : ∀ y, ∃ a : ℂ, blockProj oA Ubar t k *ᵥ y = a • v) (ψ : (∀ i, X i) → ℂ) :
    D.IsFTPrep v (measBlocks A B t k *ᵥ (B₀ *ᵥ ψ)) (f₀ + blockFaults sA sB t k) :=
  isFTPrep_of_forall_mul_enc (fun hs _ hE => measBlocks_mul_enc hU hA hB hs hE) hv hB₀ ψ

/-- **Lemma 13.5, deterministic version** ("the gadget can be done without post-selection"): if
for the observed majorities the logical operator `U_c` maps the joint eigenspace into `ℂ v`
(`U_c Π̄_{k-1} ⋯ Π̄_0 y ∈ ℂ v`, e.g. `U_c = V Q(s) V†` for `U_a = V P_a V†` and a Pauli `Q(s)` of
syndrome `s`), then an EC branch, the measurements and a fault-tolerant gate branch for `U_c`
prepare `v` fault-tolerantly, whatever the outcomes. -/
theorem measBlocks_correct_isFTPrep [Nonempty L] {U : ℕ → Matrix (∀ i, X i) (∀ i, X i) ℂ}
    {k : ℕ} (hU : ∀ a < k, D.IsLogicalInvolution (U a) (Ubar a))
    (hA : ∀ a < k, ∀ i ≤ 2 * t, IsCliffRound (U a) (sA a i) (oA a i) (A a i))
    (hB : ∀ a < k, ∀ j < 2 * t, D.IsFTEC (B a j) (sB a j)) {Uc : Matrix L L ℂ}
    {Cop : Matrix (∀ i, X i) (∀ i, X i) ℂ} {sC : ℕ} (hC : D.IsFTGate Uc Cop sC)
    {B₀ : Matrix (∀ i, X i) (∀ i, X i) ℂ} {f₀ : ℕ} (hB₀ : D.IsFTEC B₀ f₀) {v : L → ℂ}
    (hv : ∀ y, ∃ a : ℂ, Uc *ᵥ (blockProj oA Ubar t k *ᵥ y) = a • v) (ψ : (∀ i, X i) → ℂ) :
    D.IsFTPrep v (Cop *ᵥ (measBlocks A B t k *ᵥ (B₀ *ᵥ ψ)))
      (f₀ + (blockFaults sA sB t k + sC)) := by
  rw [Matrix.mulVec_mulVec]
  refine isFTPrep_of_forall_mul_enc (P := Uc * blockProj oA Ubar t k) (fun hs E hE => ?_)
    (fun y => by rw [← Matrix.mulVec_mulVec]; exact hv y) hB₀ ψ
  obtain ⟨G, hG, hY⟩ := measBlocks_mul_enc hU hA hB (by omega) hE
  obtain ⟨G', hG', hY'⟩ := hC.exists_mul_enc D (by omega) hG
  refine ⟨G', by rw [← add_assoc]; exact hG', ?_⟩
  calc Cop * measBlocks A B t k * E * D.enc.toMatrix
      = Cop * (measBlocks A B t k * E * D.enc.toMatrix) := by simp only [Matrix.mul_assoc]
    _ = Cop * G * D.enc.toMatrix * blockProj oA Ubar t k := by
        rw [hY]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hY']; simp only [Matrix.mul_assoc]

end Blocks

end IdealDecoder

end QCode

/-! ### Lemma 13.5 for several transversal involutions of a stabilizer code -/

section Stabilizer

open PauliFrame.CatMeasCircuit

variable {ι lam κ : Type} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  [Fintype κ] [DecidableEq κ]

/-- The bits reported by the rounds: round `i` of block `a` reports `∑ⱼ mm a i j`. -/
def roundSums (mm : ℕ → ℕ → ι → F2) : ℕ → ℕ → F2 := fun a i => ∑ j, mm a i j

/-- **Lemma 13.5 (post-selected), several transversal involutions, any stabilizer code.** Block
`a` measures `⨂ W a i` (`W a i² = 1`, implementing the logical `Ū_a`) by `2 t + 1` cat-state
rounds (cat states passing the `sc a i`-filter, arbitrary gate and readout faults) interleaved with
EC branches. If the product of the projectors onto the observed majorities has range `ℂ v`, the
output of an EC branch on any input followed by the blocks, kept for these majorities, is a
fault-tolerant preparation of `v`. -/
theorem StabCode.Frame.catBlocks_isFTPrep {S : StabCode ι} (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) {t k : ℕ}
    (hd : S.DistGE (2 * t + 1)) {W : ℕ → ι → Matrix F2 F2 ℂ} (hW : ∀ a i, W a i * W a i = 1)
    {Ubar : ℕ → Matrix (lam → F2) (lam → F2) ℂ}
    (hU : ∀ a, Matrix.piKronecker (W a) * F.encoderMatrix z = F.encoderMatrix z * Ubar a)
    {γ : ℕ → ℕ → (ι → F2) → ℂ} {sc : ℕ → ℕ → ℕ}
    (hγ : ∀ a i, γ a i ∈ filterSpace (X := fun _ : ι => F2) (catCode ι) (sc a i))
    {T T' : ℕ → ℕ → Finset ι} {G : ℕ → ℕ → ι → Matrix (F2 × F2) (F2 × F2) ℂ}
    (hG : ∀ a i, ∀ j ∉ T a i, G a i j = 1) {M : ℕ → ℕ → ι → Matrix F2 F2 ℂ}
    (hM : ∀ a i, ∀ j ∉ T' a i, M a i j = 1) (mm : ℕ → ℕ → ι → F2)
    {B : ℕ → ℕ → Matrix (ι → F2) (ι → F2) ℂ} {sB : ℕ → ℕ → ℕ}
    (hB : ∀ a, ∀ j < 2 * t, (F.toIdealDecoder z hMin hd).IsFTEC (B a j) (sB a j))
    {B₀ : Matrix (ι → F2) (ι → F2) ℂ} {f₀ : ℕ} (hB₀ : (F.toIdealDecoder z hMin hd).IsFTEC B₀ f₀)
    {v : (lam → F2) → ℂ}
    (hv : ∀ y, ∃ c : ℂ, IdealDecoder.blockProj (roundSums mm) Ubar t k *ᵥ y = c • v)
    (ψ : (ι → F2) → ℂ) :
    (F.toIdealDecoder z hMin hd).IsFTPrep v
      (IdealDecoder.measBlocks (fun a i => round (W a) (γ a i) (G a i) (M a i) (mm a i)) B t k *ᵥ
        (B₀ *ᵥ ψ))
      (f₀ + IdealDecoder.blockFaults (fun a i => sc a i + (T a i).card + (T' a i).card) sB t k) :=
  IdealDecoder.measBlocks_isFTPrep
    (fun a _ => F.piKron_isLogicalInvolution z hMin hd (hW a) (hU a))
    (fun a _ i _ => round_isCliffRound (hW a) (mm a i) (hγ a i) (hG a i) (hM a i))
    (fun a _ j hj => hB a j hj) hB₀ hv ψ

/-- **Lemma 13.5, deterministic version, several transversal involutions, any stabilizer code**:
as `StabCode.Frame.catBlocks_isFTPrep`, but instead of post-selecting, apply a fault-tolerant
gate branch for a logical correction `U_c` mapping the joint eigenspace of the observed
majorities into `ℂ v`. -/
theorem StabCode.Frame.catBlocks_correct_isFTPrep {S : StabCode ι} (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) {t k : ℕ}
    (hd : S.DistGE (2 * t + 1)) {W : ℕ → ι → Matrix F2 F2 ℂ} (hW : ∀ a i, W a i * W a i = 1)
    {Ubar : ℕ → Matrix (lam → F2) (lam → F2) ℂ}
    (hU : ∀ a, Matrix.piKronecker (W a) * F.encoderMatrix z = F.encoderMatrix z * Ubar a)
    {γ : ℕ → ℕ → (ι → F2) → ℂ} {sc : ℕ → ℕ → ℕ}
    (hγ : ∀ a i, γ a i ∈ filterSpace (X := fun _ : ι => F2) (catCode ι) (sc a i))
    {T T' : ℕ → ℕ → Finset ι} {G : ℕ → ℕ → ι → Matrix (F2 × F2) (F2 × F2) ℂ}
    (hG : ∀ a i, ∀ j ∉ T a i, G a i j = 1) {M : ℕ → ℕ → ι → Matrix F2 F2 ℂ}
    (hM : ∀ a i, ∀ j ∉ T' a i, M a i j = 1) (mm : ℕ → ℕ → ι → F2)
    {B : ℕ → ℕ → Matrix (ι → F2) (ι → F2) ℂ} {sB : ℕ → ℕ → ℕ}
    (hB : ∀ a, ∀ j < 2 * t, (F.toIdealDecoder z hMin hd).IsFTEC (B a j) (sB a j))
    {Uc : Matrix (lam → F2) (lam → F2) ℂ} {Cop : Matrix (ι → F2) (ι → F2) ℂ} {sC : ℕ}
    (hC : (F.toIdealDecoder z hMin hd).IsFTGate Uc Cop sC)
    {B₀ : Matrix (ι → F2) (ι → F2) ℂ} {f₀ : ℕ} (hB₀ : (F.toIdealDecoder z hMin hd).IsFTEC B₀ f₀)
    {v : (lam → F2) → ℂ}
    (hv : ∀ y, ∃ c : ℂ, Uc *ᵥ (IdealDecoder.blockProj (roundSums mm) Ubar t k *ᵥ y) = c • v)
    (ψ : (ι → F2) → ℂ) :
    (F.toIdealDecoder z hMin hd).IsFTPrep v
      (Cop *ᵥ (IdealDecoder.measBlocks (fun a i => round (W a) (γ a i) (G a i) (M a i) (mm a i))
        B t k *ᵥ (B₀ *ᵥ ψ)))
      (f₀ + (IdealDecoder.blockFaults (fun a i => sc a i + (T a i).card + (T' a i).card) sB t k +
        sC)) :=
  IdealDecoder.measBlocks_correct_isFTPrep
    (fun a _ => F.piKron_isLogicalInvolution z hMin hd (hW a) (hU a))
    (fun a _ i _ => round_isCliffRound (hW a) (mm a i) (hγ a i) (hG a i) (hM a i))
    (fun a _ j hj => hB a j hj) hC hB₀ hv ψ

end Stabilizer

/-! ### Example: the deterministic preparation of the encoded `T|+⟩` of the Steane code -/

namespace SteaneMagicDet

open PauliFrame PauliFrame.ECCircuit HilbertStrip.CodeSim SteaneMagicT VerifiedCatChain
open SteaneFTProtocol
open PauliFrame.TInjection (omega8)

/-- The one-qubit `X`. -/
def xOne : Matrix F2 F2 ℂ := Matrix.of fun a b => if a = b + 1 then 1 else 0

/-- **The transversal factor `W = e^{iπ/4} S† X`**: `W² = 1`, and `W^{⊗7}` is the logical
`T̄ X̄ T̄† = e^{-iπ/4} S̄ X̄` of the Steane code (`hU_wOne`). -/
noncomputable def wOne : Matrix F2 F2 ℂ := omega8 • (phOne (-Complex.I) * xOne)

private theorem sum_F2' (f : F2 → ℂ) : ∑ b, f b = f 0 + f 1 := by
  rw [show (Finset.univ : Finset F2) = {0, 1} by decide, Finset.sum_pair (by decide)]

theorem wOne_mul_self : wOne * wOne = 1 := by
  have h2 := omega8_sq
  have h11 : (1 : F2) + 1 = 0 := rfl
  ext a b
  rw [Matrix.mul_apply, sum_F2']
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [wOne, xOne, phOne, Matrix.mul_apply, Matrix.diagonal_apply, h11] <;>
    linear_combination (-Complex.I) * h2 - Complex.I_sq

theorem hadOne_zOne_hadOne : hadOne * zOne * hadOne = xOne := by
  have h := qinv_mul_self
  have h11 : (1 : F2) + 1 = 0 := rfl
  have h1 : (1 : F2) * 1 = 1 := rfl
  ext a b
  rw [Matrix.mul_apply, sum_F2']
  simp only [zOne, phOne, Matrix.mul_diagonal, hadOne, hAmp, Matrix.of_apply, xOne]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [h11, h1, sgn_one] <;>
    linear_combination 2 * h

/-- The logical `X̄ = H̄ Z̄ H̄` of one encoded qubit. -/
noncomputable abbrev xL : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ := hBar * zL * hBar

theorem xL_mulVec_apply (v : (Fin 1 → F2) → ℂ) (s : Fin 1 → F2) :
    (xL *ᵥ v) s = v (fun _ => s 0 + 1) := by
  have h := qinv_mul_self
  have h11 : (1 : F2) + 1 = 0 := rfl
  obtain ⟨b, rfl⟩ : ∃ b, s = fun _ => b := ⟨s 0, funext fun i => by rw [Fin.fin_one_eq_zero i]⟩
  rw [xL, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  simp only [hBar_mulVec_apply, phL_mulVec_apply, sgn_zero, sgn_one]
  simp only [show (1 : F2) ≠ 0 by decide, ↓reduceIte]
  rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp only [sgn_zero, sgn_one, zero_add, h11] <;>
    first
    | linear_combination 2 * v (fun _ => 1) * h
    | linear_combination 2 * v (fun _ => 0) * h

/-- **The logical operator `T̄ X̄ T̄† = e^{-iπ/4} S̄ X̄`** of one encoded qubit
(`S̄ = diag(1, i)`). -/
noncomputable def tBar : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ :=
  omega8 ^ 7 • (phL Complex.I * xL)

/-- `T|+⟩` up to normalization: `|0⟩ + e^{iπ/4} |1⟩`. -/
noncomputable def tPlus : (Fin 1 → F2) → ℂ := fun s => if s 0 = 0 then 1 else omega8

theorem tPlus_ne_zero : tPlus ≠ 0 := fun h => by
  simpa [tPlus] using congrFun h (fun _ => 0)

theorem omega8_pow_eight : omega8 ^ 8 = 1 := by
  rw [show omega8 ^ 8 = (omega8 * omega8) ^ 4 by ring, omega8_sq, Complex.I_pow_four]

theorem omega8_pow_seven_mul_I : omega8 ^ 7 * Complex.I = omega8 := by
  rw [← omega8_sq, show omega8 ^ 7 * (omega8 * omega8) = omega8 ^ 8 * omega8 by ring,
    omega8_pow_eight, one_mul]

theorem tBar_mulVec_apply (v : (Fin 1 → F2) → ℂ) (s : Fin 1 → F2) :
    (tBar *ᵥ v) s =
      omega8 ^ 7 * ((if s 0 = 0 then 1 else Complex.I) * v (fun _ => s 0 + 1)) := by
  rw [tBar, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Pi.smul_apply, phL_mulVec_apply,
    xL_mulVec_apply, smul_eq_mul]

/-- **The measured projectors of `T̄ X̄ T̄†`, followed by the correction `Z̄^b`, land on
`T|+⟩`**: for the outcome `b`, `Z̄^b Π̄_b y ∈ ℂ T|+⟩` (the `-1` eigenvector `Z̄ T|+⟩` is rotated
back by `Z̄`). -/
theorem phL_logProj_tBar (b : F2) (y : (Fin 1 → F2) → ℂ) :
    ∃ c : ℂ, phL (sgn b ^ 3) *ᵥ (logProj tBar b *ᵥ y) = c • tPlus := by
  have h8 := omega8_pow_eight
  have h9 := omega8_pow_seven_mul_I
  have h11 : (1 : F2) + 1 = 0 := rfl
  refine ⟨(1 / 2) * (y (fun _ => 0) + sgn b * omega8 ^ 7 * y (fun _ => 1)), funext fun s => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, s = fun _ => d := ⟨s 0, funext fun i => by rw [Fin.fin_one_eq_zero i]⟩
  simp only [logProj, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
    phL_mulVec_apply, Pi.smul_apply, Pi.add_apply, tBar_mulVec_apply, smul_eq_mul, tPlus]
  rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one d with rfl | rfl <;>
    simp only [sgn_zero, sgn_one, zero_add, h11, ↓reduceIte,
      show (1 : F2) ≠ 0 by decide] <;>
    first
    | ring1
    | linear_combination (y (fun _ => 0) / 2) * h9 - (y (fun _ => 1) / 2) * h8
    | linear_combination (y (fun _ => 0) / 2) * h9 + (y (fun _ => 1) / 2) * h8

variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Steane713.code.Frame (Fin 1) κ}
  {z : F.toLogicalFrame.ZeroState}

variable (hZ : F.zbar 0 = Steane713.logicalZ) (hX : F.xbar 0 = Steane713.logicalX)

omit [Fintype κ] [DecidableEq κ] in
include hZ hX in
/-- The transversal `X^⊗7` is the logical `X̄` of the Steane code. -/
theorem hU_xOne : Matrix.piKronecker (fun _ : Fin 7 => xOne) * F.encoderMatrix z =
    F.encoderMatrix z * xL := by
  have hh := hU_hadOne (z := z) hZ hX
  have hz := hU_zOne (z := z) hZ hX
  rw [FT.transversal1] at hh
  have hsplit : Matrix.piKronecker (fun _ : Fin 7 => xOne) =
      Matrix.piKronecker (fun _ : Fin 7 => hadOne) * Matrix.piKronecker (fun _ : Fin 7 => zOne) *
        Matrix.piKronecker (fun _ : Fin 7 => hadOne) := by
    simp only [Matrix.piKronecker_mul, hadOne_zOne_hadOne]
  rw [hsplit, Matrix.mul_assoc, hh, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (F.encoderMatrix z),
    hz, ← Matrix.mul_assoc, hh]
  simp only [xL, Matrix.mul_assoc]

omit [Fintype κ] [DecidableEq κ] in
include hZ hX in
/-- **The transversal `W^⊗7`, `W = e^{iπ/4} S† X`, is the logical `T̄ X̄ T̄†` of the Steane
code**, a logical involution whose `+1` eigenvector is the magic state `T|+⟩`. -/
theorem hU_wOne : Matrix.piKronecker (fun _ : Fin 7 => wOne) * F.encoderMatrix z =
    F.encoderMatrix z * tBar := by
  have hp := transversal1_phOne_mul_encoderMatrix (z := z) hZ hX (c := -Complex.I)
    (by rw [neg_pow, Complex.I_pow_four]; norm_num)
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  rw [show (-Complex.I) ^ 3 = Complex.I by rw [neg_pow, hI3]; ring] at hp
  rw [FT.transversal1] at hp
  have hx := hU_xOne (z := z) hZ hX
  have hsplit : Matrix.piKronecker (fun _ : Fin 7 => wOne) = omega8 ^ 7 •
      (Matrix.piKronecker (fun _ : Fin 7 => phOne (-Complex.I)) *
        Matrix.piKronecker (fun _ : Fin 7 => xOne)) := by
    rw [Matrix.piKronecker_mul]
    ext a b
    simp [wOne, Matrix.piKronecker_apply, Finset.prod_mul_distrib]
  rw [hsplit, Matrix.smul_mul, Matrix.mul_assoc, hx, ← Matrix.mul_assoc, hp, tBar,
    Matrix.mul_smul, Matrix.mul_assoc]

variable (F z) (hMin : F.IsMinWeight)

include hZ hX in
/-- **Lemma 13.5 for the Steane code: a deterministic fault-tolerant preparation of the magic
state `T|+⟩`, with verified cat states** (Gottesman, Lemma 13.5 and Section 13.3). An EC branch
on **any** input, then three rounds measuring the transversal involution `W^⊗7 = T̄ X̄ T̄†`
(`W = e^{iπ/4} S† X`) with cat states from Kraus branches `cb i` of the verified preparation
(encoder, then a parity check, arbitrary faults) and arbitrary gate and readout faults,
interleaved with two EC branches, then the transversal correction `Z^⊗7` when the majority is
`1` (followed by any error on `s` qubits): the result is a fault-tolerant preparation of
`T|+⟩` (PPP and PCP), whatever the outcomes. No post-selection. -/
theorem tPlus_isFTPrep (cb : ℕ → VerCat 6) {T T' : ℕ → Finset (Fin 7)}
    {G : ℕ → Fin 7 → Matrix (F2 × F2) (F2 × F2) ℂ} (hG : ∀ i, ∀ j ∉ T i, G i j = 1)
    {M : ℕ → Fin 7 → Matrix F2 F2 ℂ} (hM : ∀ i, ∀ j ∉ T' i, M i j = 1) (mm : ℕ → Fin 7 → F2)
    {B : ℕ → Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ} {sB : ℕ → ℕ}
    (hB : ∀ j < 2, (F.toIdealDecoder z hMin steane_distGE).IsFTEC (B j) (sB j))
    {B₀ : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ} {f₀ : ℕ}
    (hB₀ : (F.toIdealDecoder z hMin steane_distGE).IsFTEC B₀ f₀)
    {E : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ} {s : ℕ} (hE : E ∈ ManyBody.weightAtMostOperators (fun _
        : Fin 7 => F2) s)
    (ψ : (Fin 7 → F2) → ℂ) :
    (F.toIdealDecoder z hMin steane_distGE).IsFTPrep tPlus
      ((E * FT.transversal1 (fun _ => phOne (sgn (majority (2 * 1 + 1) fun i => ∑ j, mm i j)))) *ᵥ
        (IdealDecoder.measBlocks
          (fun _ i => round (fun _ => wOne) ((cb i).state 1) (G i) (M i) (mm i)) (fun _ => B) 1 1 *ᵥ
          (B₀ *ᵥ ψ)))
      (f₀ + (IdealDecoder.blockFaults (fun _ i => (cb i).faults 1 + (T i).card + (T' i).card)
        (fun _ => sB) 1 1 + s)) := by
  have hσ : sgn (majority (2 * 1 + 1) fun i => ∑ j, mm i j) ^ 4 = 1 := by
    rcases F2.eq_zero_or_eq_one (majority (2 * 1 + 1) fun i => ∑ j, mm i j) with h | h <;>
      rw [h] <;> norm_num [sgn_one]
  have hC : (F.toIdealDecoder z hMin steane_distGE).IsFTGate
      (phL (sgn (majority (2 * 1 + 1) fun i => ∑ j, mm i j) ^ 3))
      (E * FT.transversal1 (fun _ => phOne (sgn (majority (2 * 1 + 1) fun i => ∑ j, mm i j))))
      s :=
    F.transversal1_isFTGate z hMin steane_distGE
      (fun _ => phOne_unitary (c := sgn (majority (2 * 1 + 1) fun i => ∑ j, mm i j)) (by
        rcases F2.eq_zero_or_eq_one (majority (2 * 1 + 1) fun i => ∑ j, mm i j) with h | h <;>
          rw [h] <;> simp [sgn_one]))
      (transversal1_phOne_mul_encoderMatrix (z := z)
        (c := sgn (majority (2 * 1 + 1) fun i => ∑ j, mm i j)) hZ hX hσ) hE
  refine F.catBlocks_correct_isFTPrep z hMin steane_distGE (t := 1) (k := 1)
    (W := fun _ _ => wOne) (fun _ _ => wOne_mul_self) (Ubar := fun _ => tBar)
    (fun _ => hU_wOne hZ hX) (γ := fun _ i => (cb i).state 1) (sc := fun _ i => (cb i).faults 1)
    (fun _ i => (cb i).mem_filterSpace 1) (T := fun _ => T) (T' := fun _ => T')
    (G := fun _ => G) (fun _ => hG) (M := fun _ => M) (fun _ => hM) (fun _ => mm)
    (B := fun _ => B) (sB := fun _ => sB) (fun _ => hB)
    (Uc := phL (sgn (majority (2 * 1 + 1) fun i => ∑ j, mm i j) ^ 3)) hC hB₀ (fun y => ?_) ψ
  simp only [IdealDecoder.blockProj, descProd, Matrix.mul_one]
  exact phL_logProj_tBar _ y

end SteaneMagicDet
