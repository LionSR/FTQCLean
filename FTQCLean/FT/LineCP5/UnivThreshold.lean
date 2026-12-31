/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CoherentPrefixRuns
import FTQCLean.FT.LineCP5.UnivNoise
import FTQCLean.FT.LineCP5.UnivPaths
import FTQCLean.FT.Tower.CoherentInputGram

/-!
# Universal circuits on a single line under coherent noise (Theorem 15.5, distance-5 code)

Gottesman, Section 15.2.2 (p. 284): a fault-tolerant quantum computer on a single line of
qubits, with a distance-5 code. This file proves the threshold of the universal `[[25, 1, 5]]`
line tower (`BS5Tower.ultower`: CSS gadgets on neighbours of the line, measurement and
preparation bases chosen by a classical controller on the decoded logical record, the
non-Clifford resources in an encoded input) for the noise of Theorem 15.5: coherent
non-Markovian noise with a shared bath and feed-forward (`BS5Tower.UNoise`). It is the form for
completely positive or coherent noise of `BS5Tower.uline_localize_toleratesRate`.

## Main statements

* `BS5Tower.recDistI_pos_of_pathOp_ne_zero` (**Lemma 14.5 in Hilbert space, the support form,
  on an input**).
* `BS5Tower.wrongRecU_le` (**Theorem 15.5 for universal circuits on a single line, the
  bound**): for amplitudes `q ≤ 10⁻⁶⁰` the logical records of ideal probability `0` have
  probability at most `((1 + q / 2 ^ m) ^ T - 1)²` at the level `m`.
* `BS5Tower.wrongProbU_le`, `BS5Tower.exists_level_wrongProbU`: the same for the outcomes, and
  the threshold.
* `BS5Tower.exists_level_statDistU_det`: a statistical distance for a deterministic outcome.
* `BS5Tower.exists_level_wrongProbU_loc`, `BS5Tower.exists_level_statDistU_loc_det`: every
  universal circuit, laid out on the line by SWAP gates.

## Restrictions

* The non-Clifford resources are a noiseless input encoded once more per level, a pure state.
* The statistical distance is proved for deterministic outcomes; the general statement is on
  impossible outcomes (the Gram form of Lemma 14.5 for `t = 2` is not available).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2 (p. 284), Section 15.8.3 (Theorem 15.5, Lemmas 15.6 and 15.7), Section 13.2.
-/

open Finset Matrix QCoh CoherentTower BS5Line CSSLine
open CSSTower (Circuit Op Fault)
open CSSInput (recDistI bornLawI rebase)

namespace BS5Tower

/-! ### Lemma 14.5 in Hilbert space on an input -/

section Support

variable {O : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Lemma 14.5 in Hilbert space, the support form, on an input.** If the fault-path operator
of `Φ` of a coherent noise on a CSS circuit maps `|0⟩ ⊗ φ ⊗ h₀` to a vector with a nonzero
component at the register `s`, then the circuit with some Pauli fault pattern confined to `Φ`
gives the record read from `s` a positive Born probability on the input `|φ⟩⟨φ|`. -/
theorem recDistI_pos_of_pathOp_ne_zero (C : Circuit O) {q : ℝ} (N : QNoise (BS5Line.toS C) H q)
    (Φ : Finset C.L) (φ : (C.Q → F2) → ℂ) (h₀ : H) (p : Cfg C.L C.Q)
    (hp : N.pathOp Φ (vec 0 φ h₀) p ≠ 0) :
    ∃ F : C.L → Fault, (∀ l, l ∉ Φ → F l = 0) ∧
      0 < recDistI C (vecMulVec φ (star φ)) F (regRec C.prog p.1) := by
  have hmem := QIn.mem_span_gensI_prod (β := (BS5Line.toS C).basis) (had := (BS5Line.toS C).had)
    (ph := (BS5Line.toS C).ph) (dg := (BS5Line.toS C).dg) (φ₀ := φ) Φ h₀ (BS5Line.toS C).prog
        (BS5Line.toS C).nodup
    (Φ.piecewise (fun l => N.V l - N.G l) N.G) fun x hx =>
      ⟨fun h => by
        rw [Finset.piecewise_eq_of_notMem _ _ _ h]
        exact N.ideal x hx, fun h => by
        rw [Finset.piecewise_eq_of_mem _ _ _ h]
        exact N.local_fault x hx⟩
  rw [QNoise.pathOp, evolS_apply] at hp
  obtain ⟨F, m, hF, hrec, hu⟩ := QIn.exists_branch_of_mem_spanI hmem p hp
  refine ⟨F, hF, ?_⟩
  rw [← PhaseCausal.recDistI_css (BS5Line.toS C) (BS5Line.isCSS_toS C), QIn.recDistI_pure]
  have hrec' : (BS5Line.toS C).qrecord F m = regRec C.prog p.1 := hrec
  refine Finset.sum_pos' (fun m' _ => ?_) ⟨m, Finset.mem_univ _, ?_⟩
  · split_ifs
    · positivity
    · exact le_rfl
  · simp only [hrec', ↓reduceIte]
    exact Finset.sum_pos' (fun _ _ => by positivity)
      ⟨p.2, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr hu) 2⟩

end Support

/-! ### The threshold -/

section Threshold

variable {Out : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]

/-- **Theorem 15.5 for universal circuits on a single line, the bound** (Gottesman,
Section 15.2.2 with Theorem 15.5). Let `A` be a universal circuit with `T` locations (a CSS
circuit with causal adaptive bases) whose `CNOT`s act on neighbours of a line, on the pure input
`ψ`, and let the level `m` of its `[[25, 1, 5]]` line tower undergo coherent non-Markovian noise
with a shared bath and feed-forward, of amplitude `q ≤ 10⁻⁶⁰` per location. From
`|0⟩ ⊗ enc_m ψ ⊗ h₀`, the final state gives a decoded logical record of ideal probability `0`
with probability at most `(((1 + q_m) ^ T - 1) ‖h₀‖) ^ 2`, `q_m = cohRate q m ≤ q / 2 ^ m`.
Nothing is assumed of the levels: a fault of a SWAP location is any operator on its two
qubits. -/
theorem wrongRecU_le (A : UCirc Out) {N₀ : ℕ} (e₀ : A.C.Q ≃ Fin N₀)
    (h0 : LineNN e₀ A.C.prog) {ψ : (A.C.Q → F2) → ℂ} (hψ : A.ρ = vecMulVec ψ (star ψ)) (m : ℕ)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 10 ^ 60) (N : UNoise (ultower A e₀ m).lv H q) (h₀ : H) :
    ∑ p with A.recLaw ((ultower A e₀ m).lv.dec (regRec (ultower A e₀ m).lv.B.prog p.1)) = 0,
        ‖N.evolution (vec 0 (encU A e₀ m ψ) h₀) p‖ ^ 2 ≤
      (((1 + cohRate q m) ^ Fintype.card A.C.L - 1) * ‖h₀‖) ^ 2 := by
  have hg := ugood_ultower e₀ m
  obtain ⟨hsum, hW⟩ := N.sum_pathOp_and_isLocallyBounded hg
  set v : StateSp (Cfg (ultower A e₀ m).lv.B.L (ultower A e₀ m).lv.B.Q) H :=
    vec 0 (encU A e₀ m ψ) h₀
  set good := ∑ Φ with cbadU A e₀ h0 m Φ = ∅, N.pathOp Φ with hgooddef
  set bad := ∑ Φ with ¬ cbadU A e₀ h0 m Φ = ∅, N.pathOp Φ
  have hev : N.evolution = good + bad := by
    rw [← hsum]
    exact (sum_filter_add_sum_filter_not _ _ _).symm
  have hbad : ‖bad‖ ≤ (1 + cohRate q m) ^ Fintype.card A.C.L - 1 :=
    norm_sum_cbadU_ne_le A e₀ h0 hq hq' m N.pathOp hW
  have hgood : ∀ p, A.recLaw ((ultower A e₀ m).lv.dec
      (regRec (ultower A e₀ m).lv.B.prog p.1)) = 0 → good v p = 0 := by
    intro p hp
    rw [hgooddef, FunLike.coe_sum, Finset.sum_apply, QCoh.sum_apply']
    refine sum_eq_zero fun Φ hΦ => ?_
    by_contra hne
    rw [UNoise.pathOp_apply N hg] at hne
    obtain ⟨F, hF, hpos⟩ := recDistI_pos_of_pathOp_ne_zero _ (N.N _) Φ _ h₀ p hne
    rw [← inp_ultower_eq e₀ hψ m] at hpos
    have h := recLaw_pos_of_recDistI_pos A e₀ h0 m Φ F hF (mem_filter.mp hΦ).2
      (regRec (ultower A e₀ m).lv.B.prog p.1) hpos
    rw [hp] at h
    exact lt_irrefl _ h
  have hnv : ‖v‖ = ‖h₀‖ := by
    have h := QRead.norm_vec_zero (L := (ultower A e₀ m).lv.B.L) (encU A e₀ m ψ) h₀
    rw [sum_norm_encU, A.sum_norm_of_pure hψ, one_mul] at h
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h
  rw [hev]
  calc ∑ p with A.recLaw ((ultower A e₀ m).lv.dec (regRec (ultower A e₀ m).lv.B.prog p.1)) = 0,
        ‖(good + bad) v p‖ ^ 2
        = ∑ p with A.recLaw ((ultower A e₀ m).lv.dec
            (regRec (ultower A e₀ m).lv.B.prog p.1)) = 0, ‖bad v p‖ ^ 2 := by
        refine sum_congr rfl fun p hp => ?_
        rw [_root_.add_apply, PiLp.add_apply, hgood p (mem_filter.mp hp).2, zero_add]
    _ ≤ ∑ p, ‖bad v p‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ = ‖bad v‖ ^ 2 := (PiLp.norm_sq_eq_of_L2 _ _).symm
    _ ≤ (‖bad‖ * ‖v‖) ^ 2 := by
        gcongr
        exact bad.le_opNorm v
    _ ≤ _ := by
        rw [hnv]
        gcongr

variable [DecidableEq Out]

/-- **The outcome of a level**: the readout of the logical record that the controller decodes
from the register. -/
noncomputable def ULevel.readU {A : UCirc Out} (lv : ULevel A) (p : Cfg lv.B.L lv.B.Q) : Out :=
  A.C.readout (lv.dec (regRec lv.B.prog p.1))

/-- **Theorem 15.5 for universal circuits on a single line, on the outcomes**: the outcomes that
the ideal circuit never produces have probability at most `(((1 + q_m) ^ T - 1) ‖h₀‖) ^ 2`. -/
theorem wrongProbU_le (A : UCirc Out) {N₀ : ℕ} (e₀ : A.C.Q ≃ Fin N₀)
    (h0 : LineNN e₀ A.C.prog) {ψ : (A.C.Q → F2) → ℂ} (hψ : A.ρ = vecMulVec ψ (star ψ)) (m : ℕ)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 10 ^ 60) (N : UNoise (ultower A e₀ m).lv H q) (h₀ : H) :
    ∑ p with A.bornLaw ((ultower A e₀ m).lv.readU p) = 0,
        ‖N.evolution (vec 0 (encU A e₀ m ψ) h₀) p‖ ^ 2 ≤
      (((1 + cohRate q m) ^ Fintype.card A.C.L - 1) * ‖h₀‖) ^ 2 := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun _ _ _ => by positivity)
    (wrongRecU_le A e₀ h0 hψ m hq hq' N h₀)
  rw [mem_filter] at hp ⊢
  exact ⟨hp.1, A.recLaw_eq_zero_of_bornLaw hp.2⟩

/-- **Theorem 15.5 for universal circuits on a single line, the threshold**: for every amplitude
`q ≤ 10⁻⁶⁰` and every `ε > 0`, from some level on, the universal line tower under every coherent
non-Markovian noise with feed-forward of amplitude `q` gives an impossible outcome with
probability at most `ε ^ 2 ‖h₀‖ ^ 2`. -/
theorem exists_level_wrongProbU (A : UCirc Out) {N₀ : ℕ} (e₀ : A.C.Q ≃ Fin N₀)
    (h0 : LineNN e₀ A.C.prog) {ψ : (A.C.Q → F2) → ℂ} (hψ : A.ρ = vecMulVec ψ (star ψ))
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 10 ^ 60) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ (N : UNoise (ultower A e₀ m).lv H q) (h₀ : H),
      ∑ p with A.bornLaw ((ultower A e₀ m).lv.readU p) = 0,
          ‖N.evolution (vec 0 (encU A e₀ m ψ) h₀) p‖ ^ 2 ≤ ε ^ 2 * ‖h₀‖ ^ 2 := by
  have h0' : Filter.Tendsto (fun m : ℕ => q / 2 ^ m) Filter.atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul q
  have hlim : Filter.Tendsto (fun m : ℕ => (1 + q / 2 ^ m) ^ Fintype.card A.C.L)
      Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0' |>.pow (Fintype.card A.C.L)
  obtain ⟨m₀, hm₀⟩ :=
    Filter.eventually_atTop.mp ((tendsto_order.mp hlim).2 (1 + ε) (by linarith))
  refine ⟨m₀, fun m hm N h₀ => (wrongProbU_le A e₀ h0 hψ m hq hq' N h₀).trans ?_⟩
  have hr := cohRate_nonneg hq m
  have h1 : (1 + cohRate q m) ^ Fintype.card A.C.L ≤ (1 + q / 2 ^ m) ^ Fintype.card A.C.L :=
    pow_le_pow_left₀ (by linarith) (by linarith [cohRate_le hq hq' m]) _
  have h2 : (1 : ℝ) ≤ (1 + cohRate q m) ^ Fintype.card A.C.L := one_le_pow₀ (by linarith)
  rw [← mul_pow]
  gcongr
  linarith [hm₀ m hm]

/-- **Theorem 15.5 for universal circuits on a single line as a statistical distance, for a
deterministic outcome**: if the ideal circuit has one outcome, the outcome distribution of every
high level of the universal line tower, under isometric coherent noise with feed-forward of
amplitude `q ≤ 10⁻⁶⁰`, is within `ε` of it. -/
theorem exists_level_statDistU_det [Fintype Out] (A : UCirc Out) {N₀ : ℕ} (e₀ : A.C.Q ≃ Fin N₀)
    (h0 : LineNN e₀ A.C.prog) {ψ : (A.C.Q → F2) → ℂ} (hψ : A.ρ = vecMulVec ψ (star ψ))
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 10 ^ 60) {o : Out}
    (hdet : ∀ o', o' ≠ o → A.bornLaw o' = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ N : UNoise (ultower A e₀ m).lv H q,
      (∀ κ, (N.N κ).IsIsometric) → ∀ h₀ : H, ‖h₀‖ = 1 →
        statDist (outDistQ (ultower A e₀ m).lv.readU
          (N.evolution (vec 0 (encU A e₀ m ψ) h₀))) A.bornLaw ≤ ε := by
  have hP : IsProbDist A.bornLaw := by
    rw [← unoisy_ultower_zero_ideal e₀]
    exact (unoisy (ultower A e₀ 0).lv (ugood_ultower e₀ 0)).isProbDist_ideal
  have h1 : A.bornLaw o = 1 := by
    have h := hP.sum_eq_one
    rw [Fintype.sum_eq_add_sum_compl o, sum_eq_zero fun o' ho' => hdet o' (by simpa using ho'),
      add_zero] at h
    exact h
  have hpt : A.bornLaw = PauliFrame.pointDistOn o := by
    funext o'
    unfold PauliFrame.pointDistOn
    split_ifs with h
    · rw [h, h1]
    · exact hdet o' h
  obtain ⟨m₀, hm₀⟩ := exists_level_wrongProbU (H := H) A e₀ h0 hψ hq hq' (Real.sqrt_pos.mpr hε)
  refine ⟨m₀, fun m hm N hN h₀ hn₀ => ?_⟩
  have hv : ‖(vec 0 (encU A e₀ m ψ) h₀ :
      StateSp (Cfg (ultower A e₀ m).lv.B.L (ultower A e₀ m).lv.B.Q) H)‖ = 1 := by
    have h := QRead.norm_vec_zero (L := (ultower A e₀ m).lv.B.L) (encU A e₀ m ψ) h₀
    rw [sum_norm_encU, A.sum_norm_of_pure hψ, one_mul, hn₀, one_pow] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h
  have hn : ‖N.evolution (vec 0 (encU A e₀ m ψ) h₀)‖ = 1 := by
    rw [N.norm_evolution (ugood_ultower e₀ m) hN (QRead.vec_zero_clearOff _ _), hv]
  rw [hpt, statDist_outDistQ_point _ hn]
  have h := hm₀ m hm N h₀
  rw [hn₀, one_pow, mul_one, Real.sq_sqrt hε.le] at h
  refine le_trans (le_of_eq (sum_congr ?_ fun _ _ => rfl)) h
  ext p
  simp only [mem_filter, mem_univ, true_and, hpt]
  unfold PauliFrame.pointDistOn
  split_ifs with h' <;> simp [h']

/-! ### Every universal circuit, laid out on the line -/

variable {N₁ : ℕ}

/-- **Fault tolerance on a single line for every universal circuit under coherent noise**
(Gottesman, Section 15.2.2 with Theorem 15.5; the form for coherent noise of
`BS5Tower.uline_localize_toleratesRate`): lay the universal circuit `A` on the pure input `ψ`
out on a line (any enumeration `e` of its qubits, `CNOT`s routed by SWAP gates) and build the
universal line tower on it. For every amplitude `q ≤ 10⁻⁶⁰` and every `ε > 0`, all high enough
levels, under every coherent non-Markovian noise with feed-forward of amplitude `q`, give an
outcome that `A` never produces with probability at most `ε ^ 2 ‖h₀‖ ^ 2`. -/
theorem exists_level_wrongProbU_loc (A : UCirc Out) (e : A.C.Q ≃ Fin N₁)
    {ψ : (A.C.Q → F2) → ℂ} (hψ : A.ρ = vecMulVec ψ (star ψ)) {q : ℝ} (hq : 0 ≤ q)
    (hq' : q ≤ 1 / 10 ^ 60) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ (N : UNoise (ultower (A.loc e) e m).lv H q) (h₀ : H),
      ∑ p with A.bornLaw ((ultower (A.loc e) e m).lv.readU p) = 0,
          ‖N.evolution (vec 0 (encU (A.loc e) e m ψ) h₀) p‖ ^ 2 ≤ ε ^ 2 * ‖h₀‖ ^ 2 := by
  have h := exists_level_wrongProbU (H := H) (A.loc e) e (isNN_lineConv A.C e) (ψ := ψ) hψ hq hq'
    hε
  rwa [UCirc.loc_bornLaw] at h

/-- **Every universal circuit on a single line under coherent noise, deterministic outcome**:
the outcome distribution of every high level is within statistical distance `ε` of the ideal
one. -/
theorem exists_level_statDistU_loc_det [Fintype Out] (A : UCirc Out) (e : A.C.Q ≃ Fin N₁)
    {ψ : (A.C.Q → F2) → ℂ} (hψ : A.ρ = vecMulVec ψ (star ψ)) {q : ℝ} (hq : 0 ≤ q)
    (hq' : q ≤ 1 / 10 ^ 60) {o : Out} (hdet : ∀ o', o' ≠ o → A.bornLaw o' = 0) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ N : UNoise (ultower (A.loc e) e m).lv H q,
      (∀ κ, (N.N κ).IsIsometric) → ∀ h₀ : H, ‖h₀‖ = 1 →
        statDist (outDistQ (ultower (A.loc e) e m).lv.readU
          (N.evolution (vec 0 (encU (A.loc e) e m ψ) h₀))) A.bornLaw ≤ ε := by
  have h := exists_level_statDistU_det (H := H) (A.loc e) e (isNN_lineConv A.C e) (ψ := ψ) hψ hq
    hq' (o := o) (by rwa [UCirc.loc_bornLaw]) hε
  rwa [UCirc.loc_bornLaw] at h

end Threshold

end BS5Tower
