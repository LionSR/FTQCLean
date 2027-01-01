/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.General.Measured.Gadgets
/-!
# The runs of the gadgets without measurement (Section 15.3.1)

Gottesman, Section 15.3.1 (pp. 286–291). The runs of the translations of the programs of a kit
with measurements act on encoded states as the ideal logical operators, up to the errors of the
faults and of the wrong copies of the parameters (`MeasKit.runs_sim`); the EC gadgets satisfy the
ECRP and the ECCP (`MeasKit.ecRunsOK`); waiting qubits and gates on bits are transversal.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–291), Definitions 10.10, 10.11, 10.17, 10.18.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire WRun KitCode

namespace MeasKit

variable {t : ℕ} (K : MeasKit t)

/-- **The EC gadget of a qubit is correct with at most `t` faults** (Gottesman, Definitions 10.17,
10.18, with Section 15.3.1). -/
theorem ecRunsOK : ECRunsOK (Bt := Bt K.L) K.code K.pass t (K.ecL false) := by
  intro s hs z z' hz B hB ρ
  by_cases hB0 : B = 0
  · subst hB0
    rw [Matrix.zero_mul]
    exact ⟨Submodule.zero_mem _, fun _ _ _ => Submodule.zero_mem _⟩
  have ht : 2 * t < K.L + Fintype.card (Fin K.L) := by
    rw [Fintype.card_fin]
    have := K.two_mul_lt
    omega
  obtain ⟨c, B', s', r', rfl, hrun, hcard, -, -, -⟩ := Prog.compileP_sim (w := K.embE)
    (θ := fun b => b.elim) (r := fun _ => 0) ht (Nat.le_succ t) K.ecP (l := 0)
    (by rw [Nat.zero_add]; exact K.ecP_length) (fun i k h => meas_eq h) (fun _ _ => rfl)
    (by rw [K.qw_embE]; exact hz) hs hB0 hB
  have hbad : Prog.bad K.embE (meas K.ecP) (fun b => b.elim) z (fun _ => 0) 0 = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun p hp => ?_
    obtain ⟨-, ⟨i, hi, -⟩ | ⟨-, b, -⟩⟩ := Prog.mem_bad.1 hp
    · exact Nat.not_lt_zero _ hi
    · exact b.elim
  rw [hbad, card_empty] at hcard
  have hs' : s' ≤ s := by omega
  obtain ⟨h1, h2⟩ := K.ec_sim _ s' (hs'.trans hs) r' B' hrun ρ
  have hmono : ∀ 𝓛, outs1 K.code K.pass s' 𝓛 ≤ outs1 K.code K.pass s 𝓛 := fun 𝓛 => by
    refine Submodule.span_mono ?_
    rintro _ ⟨ρ, hρ, M, hM, rfl⟩
    exact ⟨ρ, K.pass_mono _ _ _ hs' hρ, M, hM, rfl⟩
  rw [Matrix.smul_mul]
  exact ⟨Submodule.smul_mem _ _ (hmono _ h1), fun r hr hρ =>
    Submodule.smul_mem _ _ (hmono _ (h2 r (by omega) hρ))⟩

variable {W : Type} [Fintype W] [DecidableEq W]

/-- **The runs of the translation of a gadget** (Gottesman, Section 15.3.1): if the numbers of
errors `r`, of wrong copies of the parameters `θ` before the run, and of faults `s` sum to at most
`t`, the run acts on encoded states as an ideal logical operator with an outcome that all but at
most `s` output processors compute, up to the errors counted by that sum. -/
theorem runs_sim {qs ps : Finset W} {w₀ : W} {k : MLoc {w // w ∈ qs} {w // w ∈ ps}} (hk : k.Ok)
    (hk' : ∀ b, k ≠ .idle b) (hw : k.wires = univ) (θ : {w // w ∈ ps} → F2)
    (r : {w // w ∈ qs} → ℕ) {s d : ℕ} {z z' : W × K.X → F2}
    (hd : ∑ b, wrongW (cpB K.L) z b.val (θ b) ≤ d) (hT : (∃ b, k = .prepT b) → s + d = 0)
    (hsum : ∑ b, r b + (s + d) ≤ t) {ρ : {w // w ∈ qs} → K.Rq} (hρ : ∀ b, K.pass (r b) (ρ b))
    (hz : IsCl (qwB (A := K.A) (Bt K.L) qs) z)
    {B : Matrix ({w // w ∈ qs} × K.A → F2) ({w // w ∈ qs} × K.A → F2) ℂ} (hB0 : B ≠ 0)
    (h : WRun (qwB (Bt K.L) qs) (K.runs qs ps w₀ k) s z z' B) :
    ∃ r' : ℕ → F2, B * encCol K.code ρ ∈ outs K.code K.pass (fun _ => ∑ b, r b + (s + d))
        (k.logSet θ (K.out r')) ∧
      (∀ x, (∀ y, K.emb qs ps w₀ y ≠ x) → z' x = z x) ∧
      (∃ M : Finset (Fin K.L), M.card ≤ s ∧ ∀ (b : {w // w ∈ ps}) m, m ∉ M →
        z' (b.val, .inr (.inl m)) = z (b.val, .inr (.inl m))) ∧
      ∃ N : Finset (Fin K.L), N.card ≤ s + d ∧ ∀ i, i ∉ N →
        Prog.view (K.emb qs ps w₀) (meas (K.prog k)) (.inr i) (K.prog k).length z' = r' := by
  classical
  have ht : 2 * t < K.L + Fintype.card (Fin K.L) := by
    rw [Fintype.card_fin]
    have := K.two_mul_lt
    omega
  obtain ⟨c, B', s', r', rfl, hrun, hcard, hr', hM, hfr⟩ := Prog.compileP_sim
    (w := K.emb qs ps w₀) (θ := θ) (r := fun _ => 0) ht (Nat.le_succ t) (K.prog k) (l := 0)
    (by rw [Nat.zero_add]; exact K.prog_length k) (fun i k h => meas_eq h) (fun _ _ => rfl)
    (by rw [K.qw_emb]; exact hz) (by omega) hB0 h
  have hbad : (Prog.bad (K.emb qs ps w₀) (meas (K.prog k)) θ z (fun _ => 0) 0).card ≤ d := by
    refine le_trans ?_ hd
    have hsub : Prog.bad (K.emb qs ps w₀) (meas (K.prog k)) θ z (fun _ => 0) 0 ⊆
        (univ : Finset {w // w ∈ ps}).biUnion fun b =>
          (univ.filter fun i : Fin K.L => copies (cpB K.L) (fun x => z (b.val, x)) i ≠ θ b).image
            Sum.inl := by
      intro p hp
      obtain ⟨-, ⟨i, hi, -⟩ | ⟨m, b, rfl, hb⟩⟩ := Prog.mem_bad.1 hp
      · exact absurd hi (Nat.not_lt_zero _)
      · exact mem_biUnion.2 ⟨b, mem_univ _, mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hb⟩)⟩
    exact (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun b _ => card_image_le))
  rw [Nat.zero_add] at hcard hr'
  have hs' : s' ≤ s + d := by omega
  refine ⟨r', ?_, hfr, hM, ?_⟩
  · rw [Matrix.smul_mul]
    refine Submodule.smul_mem _ _ (outs_mono K.code (fun b x => K.pass_mono _ _ x
      (Nat.add_le_add_left hs' _)) subset_rfl ?_)
    exact K.sim k hk hk' hw θ r s' (fun hp => by have := hT hp; omega) (by omega) ρ hρ r' B' hrun
  · refine ⟨univ.filter fun i : Fin K.L => .inr i ∈ Prog.bad (K.emb qs ps w₀)
      (meas (K.prog k)) θ z' r' (K.prog k).length, ?_, fun i hi => funext fun j => ?_⟩
    · refine le_trans ?_ ((Nat.le_add_left _ s').trans (hcard.trans (Nat.add_le_add_left hbad s)))
      exact card_le_card_of_injOn Sum.inr (fun i hi => (mem_filter.1 hi).2)
        fun _ _ _ _ h => Sum.inr_injective h
    · rw [Prog.view]
      split_ifs with h1 h2
      · by_contra h3
        exact hi (mem_filter.2 ⟨mem_univ _, Prog.mem_bad.2
          ⟨fun m hm => absurd hm Sum.inr_ne_inl, Or.inl ⟨⟨j, h1⟩, h2.1, h2.2, h3⟩⟩⟩)
      · exact (hr' j h2).symm
      · exact (hr' j fun h2 => h1 (h2.1.trans_le (K.prog_length k))).symm

end MeasKit

end HilbertMB
